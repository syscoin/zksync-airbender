import QueryLeaves

/-!
SYSCOIN. Count the full tables under one reachable terminal transcript.
A repeated address fixes no additional coordinate. This permits exact
sums of transcript-dependent costs, including on runs that stop early.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Ledger.QueryOracle.Procedure
open Finset History
open scoped Classical
variable {K A R : Type} [DecidableEq K] [DecidableEq A] [Fintype K] [Fintype A]
  (p : Procedure K A R)

def fill (f : K → A) (s : Finset K) (v : {i // i ∉ s} → A) (i : K) :=
  if e : i ∈ s then f i else v ⟨i,e⟩

private theorem free_coordinates (f : K → A) (s : Finset K) :
    (univ.filter (fun g : K → A => ∀ i ∈ s, g i = f i)).card =
      Fintype.card A ^ (Fintype.card K - s.card) := by
  have size : Fintype.card {i // i ∉ s} = Fintype.card K - s.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ s),Fintype.card_coe]
  rw [← size,← Fintype.card_fun,← card_univ]
  refine card_bij' (fun g _ i => g i.val) (fun v _ => fill f s v)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [fill,hi]⟩
  · intro g hg
    funext i
    by_cases hi : i ∈ s
    · simp [fill,hi,(mem_filter.mp hg).2 i hi]
    · simp [fill,hi]
  · intro v _
    funext i
    exact dite_eq_right i.property

def weight (z : Past K A) :=
  Fintype.card A ^ (Fintype.card K - (z.map Prod.fst).toFinset.card)

theorem fiber (f : K → A) :
    (univ.filter fun g => p.transcript g = p.transcript f).card = weight (p.transcript f) := by
  simp only [transcript_iff,weight,(p.observed f).2.1]
  exact free_coordinates _ _

def total (w : Past K A → Nat) :=
  ∑ z ∈ leaves p.next p.budget [], weight z * w z

theorem total_eq [Nonempty A] (w : Past K A → Nat) :
    p.total w = ∑ f : K → A, w (p.transcript f) := by
  let paths := leaves p.next p.budget []
  have reached : Set.MapsTo (fun f => p.transcript f) ↑(univ : Finset (K → A)) ↑paths :=
    fun f _ => member _ _ _ _ (by simp [records])
  rw [← sum_fiberwise_of_maps_to reached]
  refine sum_congr rfl fun z hz => ?_
  have hz' : z ∈ univ.image (fun f => p.transcript f) := by rw [from_start]; exact hz
  obtain ⟨f,_,rfl⟩ := mem_image.mp hz'
  rw [← fiber]
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun g hg => congrArg w (mem_filter.mp hg).2.symm

theorem mass [Nonempty A] (event : R → Prop) :
    (univ.filter fun f => event (p.result f)).card =
      p.total (fun z => if event (p.finish z) then 1 else 0) := by
  rw [total_eq,card_filter]
  rfl

#print axioms fiber
#print axioms total_eq
#print axioms mass
end Ledger.QueryOracle.Procedure
end
