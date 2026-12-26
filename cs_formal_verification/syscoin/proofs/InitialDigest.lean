import DrawLayout
import QueryHistory

/-! SYSCOIN. Recover both 256-bit digest outputs from the exact projection
used by DrawLayout.lookup and the unused three words. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 1024

noncomputable section
namespace NativeSampler.DrawLayout.Paired
open Finset

def sampled (p : Digest × Digest) : Stream
  | 0 => p.1
  | _+1 => p.2

abbrev Remainder := Word × Word × Word

def project (p : Digest × Digest) : Nat × LookupWork.Pair :=
  (work (sampled p), lookup (sampled p))

def partition (p : Digest × Digest) : (Nat × LookupWork.Pair) × Remainder :=
  (project p,p.2 5,p.2 6,p.2 7)

theorem inject : Function.Injective partition := by
  rintro ⟨u,v⟩ ⟨x,y⟩ eq
  simp only [partition,project,work,lookup_words,sampled,Prod.mk.injEq,List.cons.injEq,and_true]
    at eq
  obtain ⟨⟨h0,⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10,h11,h12⟩,h13,h14,h15⟩ := eq
  apply Prod.ext
  · funext i
    apply Fin.ext
    fin_cases i <;> assumption
  · funext i
    have h13' := congrArg Fin.val h13
    have h14' := congrArg Fin.val h14
    have h15' := congrArg Fin.val h15
    apply Fin.ext
    fin_cases i <;> assumption

def covered (bits : Nat) (event : Finset LookupWork.Pair) : Finset (Digest × Digest) :=
  univ.filter fun p => project p ∈ LookupWork.trials bits event

private theorem size₁ (n : Nat) : Fintype.card (Fin 8 → Fin n) = n^8 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem digest_size : Fintype.card Digest = 2^256 := by
  rw [size₁]
  decide +kernel

private theorem size₂ (n : Nat) : Fintype.card (Fin n × Fin n × Fin n) = n*(n*n) := by
  simp only [Fintype.card_prod,Fintype.card_fin]

theorem extra : Fintype.card Remainder = 2^96 := by
  rw [size₂]
  decide +kernel

attribute [local irreducible] limit LookupWork.all LookupWork.trials

theorem covered_mass (bits : Nat) (event : Finset LookupWork.Pair) :
    (covered bits event).card ≤ (LookupWork.trials bits event).card * 2^96 := by
  rw [← extra,← card_univ,← card_product]
  exact card_le_card_of_injOn partition (fun _ h =>
    mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩) inject.injOn

theorem covered_price {bits d : Nat} (hbits : bits ≤ 17) (event : Finset LookupWork.Pair)
    (small : event.card ≤ d * 729 * 2^192) :
    (covered bits event).card ≤
      LookupWork.weight d bits * 2^47 * Fintype.card Digest := by
  apply (covered_mass bits event).trans
  have p := LookupWork.per_trial hbits event small
  rw [LookupWork.domain_count] at p
  apply Nat.le_of_mul_le_mul_right _ (by decide : (0:Nat) < 2^209)
  rw [Nat.mul_right_comm _ (2^96),digest_size]
  exact (Nat.mul_le_mul_right _ p).trans (by
    simp only [Nat.mul_assoc]
    exact le_of_eq (congrArg (LookupWork.weight d bits * ·) (by decide +kernel)))

#print axioms inject
#print axioms digest_size
#print axioms extra
#print axioms covered_mass
#print axioms covered_price
end NativeSampler.DrawLayout.Paired
end
