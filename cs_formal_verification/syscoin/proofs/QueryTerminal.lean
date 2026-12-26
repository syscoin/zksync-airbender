import QueryHistory

/-!
SYSCOIN. Once its coins have been fixed, a procedure has just one way
to obtain an oracle answer. Stopping early and spending the full call
budget both pass the last history to a single return function. The
history keeps repetitions, in the order expected by QueryOracle.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Ledger.QueryOracle
open History Finset
open scoped Classical

structure Procedure (K A R : Type) where
  budget : Nat
  next : Strategy K A
  finish : Past K A → R

namespace Procedure
variable {K A R : Type} (ask : Strategy K A) (f : K → A)

def terminal : Nat → Past K A → Past K A
  | 0, h => h
  | n+1, h =>
    match ask h with
    | none => h
    | some i => terminal n ((i,f i) :: h)

def records (g : K → A) (h : Past K A) : Prop := ∀ x ∈ h, g x.1 = x.2

theorem push {g : K → A} {h : Past K A} (valid : records g h) (i : K) :
    records g ((i,g i) :: h) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · rfl
  · exact valid x m

theorem recorded (q : Nat) (h : Past K A) (valid : records f h) :
    records f (terminal ask f q h) := by
  induction q generalizing h with
  | zero => exact valid
  | succ n ih =>
    rw [terminal]
    split
    · exact valid
    · exact ih _ (push valid _)

theorem length_bound (q : Nat) (h : Past K A) :
    (terminal ask f q h).length ≤ q + h.length := by
  induction q generalizing h with
  | zero => simp [terminal]
  | succ n ih =>
    rw [terminal]
    split
    · omega
    · apply le_trans (ih _)
      simp only [List.length_cons]
      omega

variable [DecidableEq K]

theorem keys (q : Nat) (h : Past K A) :
    ((terminal ask f q h).map Prod.fst).toFinset = seen ask f q h ∪ (h.map Prod.fst).toFinset := by
  induction q generalizing h with
  | zero => simp [terminal,seen]
  | succ n ih =>
    cases e : ask h with
    | none => simp [terminal,seen,e]
    | some i =>
      rw [terminal,seen,e]
      simp only [ih,List.map_cons,List.toFinset_cons,union_insert,insert_union]

theorem fixed (g : K → A) (q : Nat) (h : Past K A)
    (ok : ∀ i ∈ seen ask f q h, g i = f i) :
    terminal ask g q h = terminal ask f q h := by
  induction q generalizing h with
  | zero => rfl
  | succ n ih =>
    cases e : ask h with
    | none => simp [terminal,e]
    | some i =>
      simp only [seen,e] at ok
      simp only [terminal,e,ok i (mem_insert_self ..)]
      exact ih _ (fun j hj => ok j (mem_insert_of_mem hj))

theorem initial_records (k : K) (q : Nat) (h : Past K A) (valid : records f h) :
    records f (before ask f k q h) := by
  induction q generalizing h with
  | zero => exact valid
  | succ n ih =>
    rw [before]
    split
    · exact valid
    split
    · exact valid
    · exact ih _ (push valid _)

/-- The first visit leaves precisely the unused part of the common
budget. A repeat before it still consumes one call. -/
theorem restart (k : K) (q : Nat) (h : Past K A) (used : k ∈ seen ask f q h) :
    let b := before ask f k q h
    terminal ask f (q + h.length - b.length) b = terminal ask f q h := by
  induction q generalizing h with
  | zero => simp [seen] at used
  | succ n ih =>
    cases e : ask h with
    | none => simp [seen,e] at used
    | some i =>
      by_cases eq : i = k
      · simp only [before,e,eq,↓reduceIte,Nat.add_sub_cancel]
      have later : k ∈ seen ask f n ((i,f i)::h) := by
        simpa only [seen,e,mem_insert,Ne.symm eq,false_or] using used
      have rate : (n+1) + h.length = n + ((i,f i)::h).length := by
        simp only [List.length_cons]
        omega
      simp only [before,e,eq,↓reduceIte,rate]
      simp only [terminal,e]
      exact ih _ later

/-- Recover the history just before the oldest occurrence, from the
terminal history alone. -/
def cut (k : K) : Past K A → Past K A
  | [] => []
  | (i,a)::h =>
    if k ∈ h.map Prod.fst then cut k h
    else if i = k then h else (i,a)::h

theorem cut_first (k : K) (q : Nat) (h : Past K A) (fresh : k ∉ h.map Prod.fst)
    (used : k ∈ seen ask f q h) :
    cut k (terminal ask f q h) = before ask f k q h := by
  have past (n : Nat) (s : Past K A) (old : k ∈ s.map Prod.fst) :
      cut k (terminal ask f n s) = cut k s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      cases e : ask s with
      | none => simp [terminal,e]
      | some i =>
        simp only [terminal,e]
        rw [ih ((i,f i)::s) (List.mem_cons_of_mem _ old),cut,ite_eq_left old]
  induction q generalizing h with
  | zero => simp [seen] at used
  | succ n ih =>
    cases e : ask h with
    | none => simp [seen,e] at used
    | some i =>
      by_cases eq : i = k
      · subst i
        simp only [terminal,e,before,↓reduceIte]
        rw [past _ _ (by simp),cut,ite_eq_right fresh,ite_eq_left rfl]
      simp only [terminal,e,before,eq,↓reduceIte]
      exact ih _ (by simp [Ne.symm eq,fresh])
        (by simpa only [seen,e,mem_insert,Ne.symm eq,false_or] using used)

variable (p : Procedure K A R)

def transcript := terminal p.next f p.budget []

def result := p.finish (p.transcript f)

theorem observed : (p.transcript f).length ≤ p.budget ∧
    ((p.transcript f).map Prod.fst).toFinset = seen p.next f p.budget [] ∧
    records f (p.transcript f) := by
  refine ⟨?_,?_,recorded _ _ _ _ (by simp [records])⟩
  · simpa only [transcript,List.length_nil,Nat.add_zero] using length_bound p.next f p.budget []
  · simp [transcript,keys]

theorem transcript_iff (g : K → A) :
    p.transcript g = p.transcript f ↔ ∀ i ∈ seen p.next f p.budget [], g i = f i := by
  refine ⟨?_,fixed p.next f g p.budget []⟩
  intro eq i hi
  have hg := (p.observed g).2.2
  rw [eq] at hg
  obtain ⟨_,mem,valid⟩ := p.observed f
  rw [← mem,List.mem_toFinset,List.mem_map] at hi
  obtain ⟨x,hx,rfl⟩ := hi
  exact (hg x hx).trans (valid x hx).symm

theorem result_fixed (g : K → A) (ok : ∀ i ∈ seen p.next f p.budget [], g i = f i) :
    p.result g = p.result f :=
  congrArg p.finish ((p.transcript_iff f g).mpr ok)

#print axioms recorded
#print axioms length_bound
#print axioms keys
#print axioms fixed
#print axioms initial_records
#print axioms restart
#print axioms cut_first
#print axioms observed
#print axioms transcript_iff
#print axioms result_fixed
end Procedure
end Ledger.QueryOracle
end
