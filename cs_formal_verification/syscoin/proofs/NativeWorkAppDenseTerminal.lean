import NativeWorkAppDenseShift

/-!
Terminal comparison and ordered event inclusion for the standalone
family. All 23 query positions survive sorting. Two different evaluation
points would distinguish unequal affine polynomials. We do not assume
that the points are different or that the received oracle is close.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTerminal
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (model_mul)
open Reduction (model_add model_zero)
open NativeSampler.Layer (interp)
open DenseWhir (Round Query Window Context Stack Term Fold power)
open DenseQuadratic (terms powers truth Wrong)
open DensePaths (History Hit Leaves Bound)
open Polynomial
open scoped Classical
local notation "readExt" => Host.Tower.decode
abbrev Rows := DenseQuadratic.Table
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash NativeSampler.support
noncomputable section

def reported (xs : Words) : L[X] :=
  C (readExt (Ext.get xs 0)) + C (readExt (Ext.get xs 1)) * X

def reference (t : Rows) : L[X] :=
  C (t [false]) + C (t [true] - t [false]) * X

theorem affine (xs : Words) (t : Rows) :
    (reported xs - reference t).natDegree ≤ 1 := by
  have bound (a b : L) : (C a + C b * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  exact (natDegree_sub_le _ _).trans (max_le (bound _ _) (bound _ _))

theorem base (t : Rows) (x : L) : (reference t).eval x = interp t [x] := by
  simp only [reference,eval_add,eval_mul,eval_C,eval_X,interp]
  ring

theorem evaluation (xs : Words) (a : Ext.Elem) :
    (reported xs).eval (readExt a) = readExt (Ext.horner (Ext.group 2 xs) a) := by
  change _ = readExt (Ext.horner [Ext.get xs 0,Ext.get xs 1] a)
  simp only [reported,eval_add,eval_mul,eval_C,eval_X,Ext.horner,List.foldr_cons,List.foldr_nil,
    model_add,model_mul,model_zero,zero_mul,add_zero]

theorem same_word {x y : Ext.Elem} (ok : Ext.equal x y = true) :
    readExt x = readExt y := by
  have same : Ext.toList x = Ext.toList y := beq_iff_eq.mp ok
  exact congrArg (fun ws : Words => Native.point (ws.map BitVec.toNat)) same

theorem all_terms {t : Rows} {xs : Words} (eq : reported xs = reference t)
    (entries : List Term) (a : Ext.Elem) :
    readExt (entries.foldl (fun x h =>
      Ext.add x (Ext.mul (Ext.horner (Ext.group 2 xs) h.base) h.coeff)) a) =
      readExt a + terms t 1 entries := by
  induction entries generalizing a with
  | nil => simp [terms]
  | cons h hs ih =>
    rw [List.foldl_cons,ih,model_add,model_mul,← evaluation,eq,base,terms,add_assoc]
    rfl

theorem unequal {t : Rows} {f : Fold} {xs : Words} {z : Ext.Elem}
    (bad : Wrong t f) (final : f.z = [z])
    (ok : Ext.equal (DenseWhir.expected z f.scale f.entries (Ext.group 2 xs)) f.claim = true) :
    reported xs - reference t ≠ 0 := by
  intro h
  have eq := sub_eq_zero.mp h
  apply bad
  rw [← same_word ok,DenseWhir.expected,all_terms eq,model_mul,← evaluation,eq,base,truth,final]
  rfl

theorem unique {p : L[X]} (nz : p ≠ 0) (deg : p.natDegree ≤ 1)
    {a b : L} (x : p.eval a = 0) (y : p.eval b = 0) : a = b := by
  have small : p.roots.toFinset.card ≤ 1 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans deg)
  exact Finset.card_le_one.mp small _ (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr x))
    _ (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr y))

def context (r : Round) (f : Fold) (as : List Ext.Elem) (data : Words) : Context :=
  ⟨r,f.cap,f.gamma,as,DenseWhir.tensor as,#[],some (Ext.group 2 data)⟩

def point (r : Round) (q : Query) := readExt (power r q.index)

theorem checked {r : Round} {f : Fold} {as : List Ext.Elem} {xs : Words}
    {qs : List Query} {a b : Window}
    (run : DenseWhir.opens (context r f as xs) qs a = some b) :
    ∃ hs, History (context r f as xs) qs a.stack b.stack hs ∧
      ∀ h ∈ hs, (reported xs).eval (point r h.q) =
        readExt (DenseShift.opened r f.gamma as h.q h.data) := by
  induction qs generalizing a with
  | nil =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,eq⟩ := run
    cases eq
    exact ⟨[],.nil,by simp⟩
  | cons q qs ih =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨⟨data,u⟩,read,step⟩ := run
    have h : (context r f as xs).finalCoeffs = some (Ext.group 2 xs) := rfl
    simp only [h,Option.bind_eq_some_iff,guard] at step
    obtain ⟨_,valid,_,eq,rest⟩ := step
    cases eq
    obtain ⟨hs,hist,values⟩ := ih rest
    refine ⟨_,.cons read hist,?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | tail
    · have accepted {b : Bool} {u : Unit} (h : (if b = true then some () else none) = some u) :
          b = true := by
        split at h
        · assumption
        · cases h
      rw [point,evaluation]
      exact same_word (accepted valid)
    · exact values x tail

def Off (t : Rows) (f : Fold) (r : Round) (as : List Ext.Elem) (leaves : Leaves) (q : Query) :=
  readExt (DenseShift.opened r f.gamma as q (leaves q.tree)) ≠ (reference t).eval (point r q)


def lastRound : Round := ⟨3,19,0,17,23,14,13,2,17⟩

theorem last_only {r : Round} (mem : r ∈ DenseWhir.schedule) (h : r.oodBits = 0) :
    r = lastRound := by
  simp only [DenseWhir.schedule,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases h

theorem same_index {q p : Query} (l : q.index < 2^14) (h : p.index < 2^14)
    (eq : point lastRound q = point lastRound p) : q.index = p.index := by
  have leftBound : 4096*q.index < 2^26 := by omega
  have rightBound : 4096*p.index < 2^26 := by omega
  have same := WhirLocal.ShiftLists.domain_injective
    (Finset.mem_range.mpr leftBound) (Finset.mem_range.mpr rightBound) eq
  omega

theorem clustered {ctx : Context} {raw : Words} {hs : List Hit} {s u : Stack}
    (hist : History ctx (DenseWhir.ordered lastRound raw) s u hs)
    (shape : ctx.r = lastRound)
    (one : ∀ h ∈ hs, ∀ k ∈ hs, point lastRound h.q = point lastRound k.q) :
    ∀ i < 23, DenseWhir.query lastRound raw i = DenseWhir.query lastRound raw 0 := by
  have hist' : History ctx (DenseWhir.ordered ctx.r raw) s u hs := by rw [shape]; exact hist
  obtain ⟨perm,_,_,data⟩ := DensePaths.occurrence hist'
  rw [shape] at perm
  have source (i : Nat) (hi : i < 23) :
      ∃ h ∈ hs, h.q.index = DenseWhir.query lastRound raw i := by
    have mem : i ∈ hs.map (fun h => h.q.input) := perm.mem_iff.mpr (List.mem_range.mpr hi)
    obtain ⟨h,m,eq⟩ := List.mem_map.mp mem
    exact ⟨h,m,(data h m).2.1.trans (by rw [shape,eq])⟩
  have small (i : Nat) : DenseWhir.query lastRound raw i < 2^14 :=
    Nat.mod_lt _ (by decide)
  intro i hi
  obtain ⟨h,m,x⟩ := source i hi
  obtain ⟨k,n,y⟩ := source 0 (by decide)
  rw [← x,← y]
  exact same_index (by rw [x]; exact small _) (by rw [y]; exact small _) (one h m k n)

/-- Cardinality of the equal-index subset of the raw vector space.
This is independent of how frequently the transcript visits that set. -/
theorem count (width : Nat) :
    (Finset.univ.filter (fun v : Fin 23 → Fin (2^width) => ∀ i, v i = v 0)).card = 2^width := by
  let lift := fun x : Fin (2^width) => fun _ : Fin 23 => x
  have eq : (Finset.univ.filter (fun v : Fin 23 → Fin (2^width) => ∀ i, v i = v 0)) =
      Finset.univ.image lift := by
    ext v
    rw [Finset.mem_filter,Finset.mem_image]
    constructor
    · exact fun h => ⟨v 0,Finset.mem_univ _,funext fun i => (h.2 i).symm⟩
    · rintro ⟨a,_,rfl⟩
      exact ⟨Finset.mem_univ _,fun _ => rfl⟩
  have inj : Function.Injective lift := fun _ _ e => congrFun e 0
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

def Residual (t : Rows) (f : Fold) (r : Round) (as : List Ext.Elem)
    (leaves : Leaves) (g : Fold) :=
  ∃ xs s raw u z b hs,
    DenseWhir.commit f.s 12 true = some (xs,s) ∧
    DenseWhir.gate s r.queryBits r.blocks = some (raw,u) ∧
    DenseWhir.opens (context r f as xs) (DenseWhir.ordered r raw) ⟨{c := u.c},Ext.zero,[]⟩ = some b ∧
    f.z = [z] ∧ f.entries.length = 576 ∧ g.s.c = b.stack.c ∧
    History (context r f as xs) (DenseWhir.ordered r raw) {c := u.c} b.stack hs ∧
    hs.length = r.queries ∧ (hs.map fun h => h.q.input).Perm (List.range r.queries) ∧
    reported xs - reference t ≠ 0 ∧ (reported xs - reference t).natDegree ≤ 1 ∧
    (¬ Bound leaves (r.width-4) f.cap ∨
      (∃ h ∈ hs, Hit.bad (context r f as xs) leaves h) ∨
      (∃ h ∈ hs, Off t f r as leaves h.q) ∨
      ((∀ h ∈ hs, ∀ k ∈ hs, point r h.q = point r k.q) ∧
        (r = lastRound → ∀ i < 23, DenseWhir.query r raw i = DenseWhir.query r raw 0)))

theorem terminal {t : Rows} {f g : Fold} {r : Round} {as : List Ext.Elem}
    (ok : DenseWhir.finish r f as = some g) (leaves : Leaves) (bad : Wrong t f) :
    Residual t f r as leaves g := by
  obtain ⟨xs,s,raw,u,z,b,commit,gate,opens,shape,len,verify,post⟩ := DenseWhir.fold_equation ok
  have run : DenseWhir.opens (context r f as xs) (DenseWhir.ordered r raw)
      ⟨{c := u.c},Ext.zero,[]⟩ = some b := opens
  obtain ⟨hs,hist,values⟩ := checked run
  have nz := unequal bad shape verify
  obtain ⟨perm,size,_⟩ := DensePaths.occurrence (c := context r f as xs) (raw := raw) hist
  refine ⟨xs,s,raw,u,z,b,hs,commit,gate,run,shape,len,post,hist,size,perm,nz,affine xs t,?_⟩
  by_cases cap : Bound leaves (r.width-4) f.cap
  · rcases DensePaths.agreement (c := context r f as xs) cap hist with same | fault
    · by_cases miss : ∃ h ∈ hs, Off t f r as leaves h.q
      · exact .inr (.inr (.inl miss))
      · have root (h : Hit) (mem : h ∈ hs) :
            (reported xs - reference t).eval (point r h.q) = 0 := by
          rw [eval_sub,values h mem,same h mem,sub_eq_zero]
          exact not_not.mp fun ne => miss ⟨h,mem,ne⟩
        have one : ∀ h ∈ hs, ∀ k ∈ hs, point r h.q = point r k.q :=
          fun h a k b => unique nz (affine xs t) (root h a) (root k b)
        refine .inr (.inr (.inr ⟨one,?_⟩))
        intro last
        subst r
        exact clustered hist rfl one
    · exact .inr (.inl fault)
  · exact .inl cap


abbrev Trees := Round → Leaves

/-- A prefix reaching this round retains the full state. The continuation
uses the actual fold challenges, whether or not a reference tree exists. -/
inductive Event (trees : Trees) : Rows → Fold → List Round → Fold → Prop where
  | hit {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Ext.Elem} :
    DenseWhir.round a r = some b →
    rs.foldlM DenseWhir.round b = some g →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseQuadratic.Loss t r.foldBits a [] (List.range r.folds) f as →
    Event trees t a (r::rs) g
  | shift {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Ext.Elem} :
    r.oodBits ≠ 0 →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseWhir.update r f as = some b → rs.foldlM DenseWhir.round b = some g →
    Wrong (DenseQuadratic.restrict t as) f →
    DenseShift.Loss (DenseQuadratic.restrict t as) r f as (trees r) b →
    Event trees t a (r::rs) g
  | last {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Ext.Elem} :
    r.oodBits = 0 →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseWhir.finish r f as = some b → rs.foldlM DenseWhir.round b = some g →
    Wrong (DenseQuadratic.restrict t as) f →
    Residual (DenseQuadratic.restrict t as) f r as (trees r) b →
    Event trees t a (r::rs) g
  | next {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Ext.Elem} :
    r.oodBits ≠ 0 →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseWhir.update r f as = some b →
    Wrong (DenseQuadratic.restrict t as) f →
    Wrong (DenseQuadratic.restrict t as) b →
    Event trees (DenseQuadratic.restrict t as) b rs g →
    Event trees t a (r::rs) g

theorem through {rs : List Round} {a g : Fold} {t : Rows}
    (ok : rs.foldlM DenseWhir.round a = some g) (bad : Wrong t a)
    (trees : Trees) (last : ∃ r ∈ rs, r.oodBits = 0) :
    Event trees t a rs g := by
  induction rs generalizing a t with
  | nil => simp at last
  | cons r rs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,step,rest⟩ := ok
    have full := step
    simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at step
    obtain ⟨⟨f,as⟩,block,tail⟩ := step
    have run : DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as := block
    rcases DenseQuadratic.block (t := t) run bad with loss | carry
    · exact .hit full rest run loss
    split at tail
    · rename_i endOf
      exact .last endOf run tail rest carry (terminal tail _ carry)
    · rename_i more
      rcases DenseShift.branch tail (trees r) carry with hit | carried
      · exact .shift more run tail rest carry hit
      · obtain ⟨s,mem,h⟩ := last
        rcases List.mem_cons.mp mem with rfl | after
        · exact (more h).elim
        · exact .next more run tail carry carried (ih rest carried ⟨s,after,h⟩)

/-- A link from a physical memory discrepancy to an explicit alternative
on the six-round standalone path. No production sampling law is used. -/
theorem discrepancy {v : View} {e frame tape calls log actions : Words} {u : Fold}
    (ok : DenseWhir.replay v e frame tape calls log actions = some u)
    (top : Masks.TopOK v.tops = true) (d : Masks.Jobs) (trees : Trees)
    (diff : ¬ Weighted.Matches d v.tops e 6 frame) :
    ∃ a b s lo hi f seed,
      DenseGkr.begin? v e frame ⟨0,tape,calls,0,log,actions⟩ = some a ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s ∧
      DenseWhir.front v e frame tape calls log actions = some s ∧
      tape[136]? = some lo ∧ tape[137]? = some hi ∧
      DenseWhir.begin? v e lo hi s = some f ∧ DenseBatch.Batch v e lo hi s f seed ∧
      DenseWhir.schedule.foldlM DenseWhir.round f = some u ∧
      (DenseBatch.Earlier ⟨d,v.tops,e⟩ frame a b s ∨
        DenseBatch.RootHit (DenseBatch.gap d s) 31 seed ∨
        Event trees (DenseBatch.mix d (readExt (DenseBatch.gamma seed))) f DenseWhir.schedule u) := by
  obtain ⟨a,b,s,lo,hi,f,seed,beg,prod,steps,front,x,y,start,gate,run,alt⟩ :=
    DenseBatch.discrepancy ok top d diff
  refine ⟨a,b,s,lo,hi,f,seed,beg,prod,steps,front,x,y,start,gate,run,?_⟩
  rcases alt with early | hit | bad
  · exact .inl early
  · exact .inr (.inl hit)
  · have last : ∃ r ∈ DenseWhir.schedule, r.oodBits = 0 := by
      exact ⟨⟨3,19,0,17,23,14,13,2,17⟩,by simp [DenseWhir.schedule],rfl⟩
    exact .inr (.inr (through run (DenseQuadratic.initial gate bad) trees last))

#print axioms affine
#print axioms base
#print axioms evaluation
#print axioms same_word
#print axioms all_terms
#print axioms unequal
#print axioms unique
#print axioms checked
#print axioms last_only
#print axioms same_index
#print axioms clustered
#print axioms count
#print axioms terminal
#print axioms through
#print axioms discrepancy
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTerminal
