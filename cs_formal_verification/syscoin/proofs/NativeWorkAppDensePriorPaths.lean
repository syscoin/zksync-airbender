import NativeWorkAppDensePending

/-!
Relate an actual opening to a prefix of the ordered exposure log.
Only an executed hash can witness an exception. In particular,
duplicate elision and deferred siblings are not charged as hashes.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorPaths
open NC4.Sidecar (Words)
open DenseWhir (Round Stack digest path authenticate Query Context)
open DensePaths (Hit History Compression Uses length)
open DenseLabels (Source matchesLog)
open DenseSavedWidth (Well)
open DensePending (Demand message)
open DensePrior (Log)
attribute [local irreducible] DenseWhir.digest DenseLabels.label
def source (log : Log) (r : Round) (cap : Words) : Source :=
  ⟨log,cap,r.width-4⟩

def performed (r : Round) (i : Nat) (next : Option Nat)
    (s : Stack) (data key : Words) :=
  let multi := decide (r.queries ≥ 32)
  let entry : Stack := ⟨s.c.skip (DensePaths.length r),s.saved,none⟩
  key = data ∨ (¬(multi = true ∧ next = some i) ∧
    ∃ c, Uses multi next (r.width-4) 0 i (digest data) entry c ∧ key = DensePending.message c)

def listed (a : Source) (r : Round) (i : Nat) (next : Option Nat) (s : Stack)
    (data : Words) :=
  ∀ key, performed r i next s data key → matchesLog a key

def Ready (a : Source) (r : Round) (i : Nat) (s : Stack) :=
  (decide (r.queries ≥ 32) = true → Demand a (r.width-4) i 0 s.saved) ∧
  ∀ cached, s.duplicate = some cached → cached = (i,DenseLabels.label a 0 i)

variable {log : Log} {cap data : Words} {r : Round} {i : Nat} {next : Option Nat}
  {s t : Stack}

theorem back (well : Well s) (ok : authenticate r cap i next s = some (data,t))
    (post : ∀ j, next = some j → Ready (source log r cap) r j t)
    (clear : listed (source log r cap) r i next s data) :
    data = DenseLabels.leaves (source log r cap) i ∧ Ready (source log r cap) r i s := by
  let a := source log r cap
  let multi := decide (r.queries ≥ 32)
  let entry : Stack := ⟨s.c.skip (DensePaths.length r),s.saved,none⟩
  have good (eq : digest data = DenseLabels.label a 0 i)
      (keep : multi = true → Demand a (r.width-4) i 0 s.saved)
      (cache : ∀ z, s.duplicate = some z → z = (i,digest data)) :
      data = DenseLabels.leaves a i ∧ Ready a r i s := by
    exact ⟨DenseLabels.leaf (clear data (.inl rfl)) eq,keep,
      fun z h => (cache z h).trans (by rw [eq])⟩
  simp only [authenticate,guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rest⟩ := ok
  have cache : ∀ z, s.duplicate = some z →
      z = (i,digest (s.c.tape.take (DensePaths.length r))) := by
    intro z key
    simp only [key,Option.bind_eq_some_iff] at rest
    obtain ⟨_,test,_⟩ := rest
    by_contra different
    unfold DensePaths.length at different
    rw [ite_eq_right (fun eq => different (beq_iff_eq.mp eq))] at test
    contradiction
  cases h : s.duplicate <;> simp only [h,Option.bind_eq_some_iff] at rest
  case' some z => obtain ⟨_,_,rest⟩ := rest
  all_goals
    split at rest
    · rename_i rep
      simp only [Bool.and_eq_true,beq_iff_eq] at rep
      cases rest
      obtain ⟨need,seen⟩ := post i rep.2
      exact good (Prod.mk.inj (seen _ rfl)).2 need cache
    · rename_i no
      obtain ⟨u,step,result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨label,endState⟩ := Prod.mk.inj (Option.some.inj result)
      subst u
      change s.c.tape.take (DensePaths.length r) = data at label
      rw [label] at cache
      change path cap multi next (r.width-4) 0 i
        (digest (s.c.tape.take (DensePaths.length r))) entry = some t at step
      rw [label] at step
      have safe (c : Compression) (hit : Uses multi next (r.width-4) 0 (i/2^0)
          (digest data) entry c) : matchesLog a (DensePending.message c) := by
        refine clear _ (.inr ⟨fun h => no ?_,c,?_,rfl⟩)
        · simp only [Bool.and_eq_true,beq_iff_eq]; exact h
        · simpa only [pow_zero,Nat.div_one] using hit
      have call : path cap multi next (r.width-4) 0 (i/2^0) (digest data) entry = some t := by
        rw [pow_zero,Nat.div_one]
        exact step
      obtain ⟨eq,keep⟩ := DensePending.back (f := a) (s := entry) rfl
        (Nat.zero_add _) (by simp only [digest,List.length_ofFn]) well
        call (fun j h => (post j h).1) safe
      rw [pow_zero,Nat.div_one] at eq
      exact good eq keep cache

variable {c : Context} {qs : List Query} {hs : List Hit}

def applied (c : Context) (h : Hit) (k : Words) :=
  performed c.r h.q.tree h.next h.before h.data k

theorem history (run : History c qs s t hs) (well : Well s)
    (all : ∀ h ∈ hs, ∀ k, applied c h k → matchesLog (source log c.r c.cap) k) :
    (∀ j, qs.head?.map Query.tree = some j → Ready (source log c.r c.cap) c.r j s) ∧
    ∀ h ∈ hs, h.data = DenseLabels.leaves (source log c.r c.cap) h.q.tree := by
  induction run with
  | nil => simp
  | @cons s u t q qs data hs read _ ih =>
    obtain ⟨post,other⟩ := ih (DenseSavedWidth.authenticated read well)
      (fun x h => all x (List.mem_cons_of_mem _ h))
    obtain ⟨eq,pre⟩ := back well read post (all _ List.mem_cons_self)
    constructor
    · intro j same
      cases Option.some.inj (show some q.tree = some j from same)
      exact pre
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | tail
      · exact eq
      · exact other x tail

def exception (log : Log) (c : Context) (hs : List Hit) :=
  ∃ h ∈ hs, ∃ k, applied c h k ∧ DensePrior.Exception log k

theorem agreement (run : History c qs s t hs) (empty : s.saved = [])
    (fits : DenseDriver.Fits DenseDispatch.concrete log) :
    (∀ h ∈ hs, h.data = DenseLabels.leaves (source log c.r c.cap) h.q.tree) ∨
      exception log c hs := by
  by_cases gap : exception log c hs
  · exact .inr gap
  · refine .inl (history (log := log) run (by simp [Well,empty]) ?_).2
    intro h mem k active
    by_contra diff
    exact gap ⟨h,mem,k,active,DensePrior.explain fits diff⟩

#print axioms back
#print axioms history
#print axioms agreement

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorPaths
