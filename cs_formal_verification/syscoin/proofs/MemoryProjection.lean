import MemoryCharge
import InitialDigest

/-!
SYSCOIN. Project six digests to the native 19-bit work check and
seven Ext6 challenges. The five trailing words are unused by this
test. Keeping them makes the projection injective.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Memory
open Finset DrawLayout Ledger
open scoped Classical
attribute [local irreducible] limit support LookupWork.accepted

abbrev Batch := Fin 6 → Digest
abbrev Spare := Fin 5 → Word

/-- Only the first six positions of the stream enter this projection. -/
def extend (b : Batch) (i : Nat) : Digest := b ⟨i%6,Nat.mod_lt _ (by decide)⟩

def slot (b : Batch) (i : Nat) : Word :=
  extend b (i/8) ⟨i%8,Nat.mod_lt _ (by decide)⟩

def lanes (b : Batch) : Challenges Lane :=
  (fun i => sample (extend b) i.val,sample (extend b) 6)

def view (b : Batch) : (Nat × Challenges Lane) × Spare :=
  ((work (extend b),lanes b),fun j => slot b (43+j.val))

theorem recover (b : Batch) (i : Fin 6) (j : Fin 8) :
    slot b (8*i.val+j.val) = b i j := by
  unfold slot extend
  congr 2 <;> omega

theorem projection : Function.Injective view := by
  intro b c eq
  obtain ⟨used,unused⟩ := Prod.mk.inj eq
  obtain ⟨first,body⟩ := Prod.mk.inj used
  obtain ⟨lin,last⟩ := Prod.mk.inj body
  have word (k : Nat) (h : k < 48) : slot b k = slot c k := by
    by_cases zero : k = 0
    · subst k
      exact Fin.ext first
    by_cases earlier : k < 43
    · let i := (k-1)/6
      let j : Fin 6 := ⟨(k-1)%6,Nat.mod_lt _ (by decide)⟩
      have same : sample (extend b) i = sample (extend c) i := by
        by_cases active : i < 6
        · exact congrFun lin ⟨i,active⟩
        rw [show i = 6 from by unfold i; omega]
        exact last
      have idx : k = 1 + i*6 + j.val := by unfold i j; simp only; omega
      rw [idx]
      exact congrFun same j
    · let j : Fin 5 := ⟨k-43,by omega⟩
      rw [show k = 43 + j.val from by unfold j; simp only; omega]
      exact congrFun unused j
  funext i j
  rw [← recover b i j,← recover c i j]
  exact word _ (by omega)

def paid (t : Trace) : Finset Batch :=
  univ.filter fun b => (view b).1 ∈ LookupWork.accepted 19 ×ˢ bad t

theorem paid_size (t : Trace) :
    (paid t).card ≤ (LookupWork.accepted 19).card * (bad t).card * Fintype.card Spare := by
  rw [← card_univ,← card_product,← card_product]
  exact card_le_card_of_injOn view (fun _ h =>
    mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩) projection.injOn

private theorem dimensions (A : Type) [Fintype A] :
    Fintype.card (Challenges A) = (Fintype.card A)^6 * Fintype.card A := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

private theorem rem_size (n : Nat) : Fintype.card (Fin 5 → Fin n) = n^5 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

private theorem arithmetic (n lane lst tail digest : Nat) (n₀ : n = 2^32)
    (l₀ : lane = 2^192) (t₀ : lst = lane^6 * lane) (s₀ : tail = n^5)
    (d₀ : digest = 2^256) : n * lst * tail = digest ^ 6 := by
  rw [t₀,s₀,d₀,l₀,n₀]
  decide +kernel

theorem all_words : limit * Fintype.card (Challenges Lane) * Fintype.card Spare =
    Fintype.card Digest ^ 6 :=
  arithmetic _ _ _ _ _ (by unfold limit; rfl) lane_size (dimensions Lane) (rem_size limit)
    Paired.digest_size

theorem paid_price (t : Trace) :
    2 * (paid t).card * 2^209 ≤ program * Fintype.card Digest ^ 6 := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (paid_size t))).trans
  rw [← all_words,← Nat.mul_assoc 2,Nat.mul_right_comm,← Nat.mul_assoc program]
  exact Nat.mul_le_mul_right _ (credited_twice t)

#print axioms recover
#print axioms projection
#print axioms paid_size
#print axioms all_words
#print axioms paid_price
end NativeSampler.Memory
end
