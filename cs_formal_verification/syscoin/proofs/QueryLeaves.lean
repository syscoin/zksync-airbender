import QueryTerminal
import MemoryHistory

/-!
SYSCOIN. Enumerate possible terminal histories without inspecting any
complete table. Previously observed answers are forced. A fresh query
can branch, consuming one of the remaining calls on each continuation.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Ledger.QueryOracle.Procedure
open History Finset
open scoped Classical
variable {K A R : Type} [DecidableEq K] (ask : Strategy K A)

private theorem found (f : K → A) {h : Past K A} (valid : records f h)
    {i : K} {a : A} (old : h.lookup i = some a) : f i = a := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp old
  exact valid (i,a) (by rw [eq]; simp)

private theorem new_value (f : K → A) {h : Past K A} (valid : records f h)
    {i : K} (new : h.lookup i = none) (a : A) :
    records (Function.update f i a) ((i,a)::h) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact Function.update_self ..
  have ne : i ≠ x.1 := by simpa using (List.lookup_eq_none_iff.mp new x m)
  exact (Function.update_of_ne (Ne.symm ne) _ _).trans (valid x m)

variable [DecidableEq A] [Fintype A]

def leaves : Nat → Past K A → Finset (Past K A)
  | 0, h => {h}
  | n+1, h =>
    match ask h with
    | none => {h}
    | some i =>
      match h.lookup i with
      | some a => leaves n ((i,a)::h)
      | none => univ.biUnion fun a => leaves n ((i,a)::h)

def depth : Nat → Past K A → Nat
  | 0, _ => 0
  | n+1, h =>
    match ask h with
    | none => 0
    | some i =>
      match h.lookup i with
      | some a => depth n ((i,a)::h)
      | none => (univ.sup fun a => depth n ((i,a)::h)) + 1

omit [DecidableEq A] in
theorem depth_le (q : Nat) (h : Past K A) : depth ask q h ≤ q := by
  induction q generalizing h with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [depth]
    split
    · exact Nat.zero_le _
    split
    · exact (ih _).trans (Nat.le_succ n)
    exact Nat.succ_le_succ (Finset.sup_le fun _ _ => ih _)

theorem size (q : Nat) (h : Past K A) (pos : 0 < Fintype.card A) :
    (leaves ask q h).card ≤ Fintype.card A ^ depth ask q h := by
  induction q generalizing h with
  | zero => simp [leaves,depth]
  | succ n ih =>
    cases e : ask h with
    | none => simp [leaves,depth,e]
    | some i =>
      cases old : h.lookup i with
      | some a => simpa only [leaves,depth,e,old] using ih ((i,a)::h)
      | none =>
        simp only [leaves,depth,e,old]
        let d := fun a : A => depth ask n ((i,a)::h)
        apply card_biUnion_le.trans
        calc
          _ ≤ ∑ _a : A, Fintype.card A ^ univ.sup d := by
            refine sum_le_sum fun a ha => ?_
            exact (ih _).trans (Nat.pow_le_pow_right pos (le_sup (f:=d) ha))
          _ = _ := by rw [sum_const,smul_eq_mul,card_univ,pow_succ,Nat.mul_comm]

theorem member (f : K → A) (q : Nat) (h : Past K A) (valid : records f h) :
    terminal ask f q h ∈ leaves ask q h := by
  induction q generalizing h with
  | zero => exact mem_singleton_self _
  | succ n ih =>
    cases e : ask h with
    | none => simp [terminal,leaves,e]
    | some i =>
      have next := ih _ (push valid i)
      cases old : h.lookup i with
      | some a =>
        have fixed := found f valid old
        subst a
        simpa only [terminal,leaves,e,old] using next
      | none =>
        simp only [terminal,leaves,e,old]
        exact mem_biUnion.mpr ⟨_,mem_univ _,next⟩

/-- Realize each branch by extending the partial table, preserving all
answers already consumed. No discarded branch is required to agree on
an unvisited answer. -/
theorem realize (f : K → A) (q : Nat) (h : Past K A) (valid : records f h)
    {z : Past K A} (hz : z ∈ leaves ask q h) :
    ∃ g : K → A, records g h ∧ terminal ask g q h = z := by
  induction q generalizing f h with
  | zero =>
    simp only [leaves,mem_singleton] at hz
    exact ⟨f,valid,hz.symm⟩
  | succ n ih =>
    cases e : ask h with
    | none =>
      simp only [leaves,e,mem_singleton] at hz
      exact ⟨f,valid,by simp only [terminal,e,hz]⟩
    | some i =>
      have extend (a : A) (base : K → A) (rec : records base ((i,a)::h))
          (mem : z ∈ leaves ask n ((i,a)::h)) :
          ∃ g : K → A, records g h ∧ terminal ask g (n+1) h = z := by
        obtain ⟨g,ok,output⟩ := ih base _ rec mem
        have gives : g i = a := ok (i,a) List.mem_cons_self
        exact ⟨g,fun _ hx => ok _ (List.mem_cons_of_mem _ hx),
          by simp only [terminal,e,gives,output]⟩
      cases old : h.lookup i with
      | some a =>
        have fixed := found f valid old
        subst a
        exact extend _ f (push valid i) (by simpa only [leaves,e,old] using hz)
      | none =>
        simp only [leaves,e,old] at hz
        obtain ⟨a,_,mem⟩ := mem_biUnion.mp hz
        exact extend a _ (new_value f valid old a) mem

variable [Fintype K]

/-- Extend the pre-answer history of a reached first visit. Every leaf
comes from exactly the required bucket of table completions. -/
theorem continuations (q : Nat) (k : K) (h : Past K A)
    (reached : (Block.bucket ask q k h).Nonempty) :
    (Block.bucket ask q k h).image (fun f => terminal ask f q []) =
      leaves ask (q - h.length) h := by
  ext z
  constructor
  · intro mem
    obtain ⟨f,hit,rfl⟩ := mem_image.mp mem
    obtain ⟨used,pre⟩ := mem_filter.mp hit
    have rew := restart ask f k q [] (mem_filter.mp used).2
    simp only [pre,List.length_nil,Nat.add_zero] at rew
    rw [← rew]
    apply member
    rw [← pre]
    exact initial_records _ _ _ _ _ (by simp [records])
  intro mem
  obtain ⟨f,hf⟩ := reached
  obtain ⟨used,pre⟩ := mem_filter.mp hf
  have valid : records f h := by
    rw [← pre]
    exact initial_records _ _ _ _ _ (by simp [records])
  obtain ⟨g,extendsPast,eq⟩ := realize ask f _ h valid mem
  have coincide (i : K) (hi : i ∈ (before ask f k q []).map Prod.fst) : g i = f i := by
    rw [pre] at hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (extendsPast x hx).trans (valid x hx).symm
  obtain ⟨queried,same⟩ := Chain.follows ask f g k q [] (mem_filter.mp used).2 coincide
  have form := same.trans pre
  refine mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,queried⟩,form⟩,?_⟩
  have rew := restart ask g k q [] queried
  simp only [form,List.length_nil,Nat.add_zero] at rew
  exact rew.symm.trans eq

variable (p : Procedure K A R)
theorem from_start [Nonempty A] :
    univ.image (fun f => p.transcript f) = leaves p.next p.budget [] := by
  ext z
  constructor
  · intro mem
    obtain ⟨f,_,rfl⟩ := mem_image.mp mem
    exact member _ _ _ _ (by simp [records])
  intro mem
  obtain ⟨g,_,out⟩ := realize p.next (fun _ => Classical.arbitrary A) p.budget []
    (by simp [records]) mem
  exact mem_image.mpr ⟨g,mem_univ _,out⟩

#print axioms depth_le
#print axioms size
#print axioms member
#print axioms realize
#print axioms continuations
#print axioms from_start
end Ledger.QueryOracle.Procedure
end
