import NativeTableAudit
import DigestTable

/-!
SYSCOIN. Separate a full block of independent digest words into a reply
and the exact unused suffixes. The tag selects which coordinates come
from the active stream. The other coordinates are padding. This bijection
only concerns the independent block experiment.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeSampler NativeSampler.DrawLayout NativeSampler.Memory
open NativeMemoryTrials (Draw space)
open Finset QueryOracle FreshTrials
open scoped Classical
attribute [local irreducible] limit support LookupWork.all space Fintype.card

abbrev Raw := Batch × Digest × Digest
abbrev Tail := Paired.Remainder × Spare

/-- For a lookup, put the first two active digests on the left of
the reply. For memory, use the entire active stream on the right. -/
def arrange (memoryMode : Bool) (x : Raw) : Raw :=
  if memoryMode then x else
    (fun i => if i = 0 then x.2.1 else if i = 1 then x.2.2 else x.1 i,
      x.1 0, x.1 1)

theorem twice (m : Bool) : Function.Involutive (arrange m) := by
  intro x
  cases m
  · refine Prod.ext ?_ rfl
    funext i
    by_cases h : i = 0
    · subst i; rfl
    by_cases k : i = 1
    · subst i; rfl
    simp only [arrange,Bool.false_eq_true,↓reduceIte,h,k]
  · rfl

def output (x : Raw) : Answer space :=
  ⟨(Paired.project x.2, (view x.1).1), by
    rw [draws,mem_product,mem_product,mem_range]
    exact ⟨lookup_trial (Paired.sampled x.2), (x.1 0 0).isLt, by rw [space]; exact mem_univ _⟩⟩

def unpack (x : Raw) : Answer space × Tail :=
  (output x,(Paired.partition x.2).2,(view x.1).2)

theorem lossless : Function.Injective unpack := by
  intro x y eq
  obtain ⟨ans,rest⟩ := Prod.mk.inj eq
  obtain ⟨look,mem⟩ := Prod.mk.inj (congrArg Subtype.val ans)
  obtain ⟨r,s⟩ := Prod.mk.inj rest
  exact Prod.ext (projection (Prod.ext mem s)) (Paired.inject (Prod.ext look r))

private theorem memorySize : Fintype.card Batch =
    NativeSampler.limit * Fintype.card (Challenges Lane) * Fintype.card Spare :=
  (Fintype.card_fun (α := Fin 6) (β := Digest)).trans
    ((congrArg (Fintype.card Digest ^ ·) (Fintype.card_fin 6)).trans all_words.symm)

private theorem lookupSize : Fintype.card (Digest × Digest) =
    LookupWork.all.card * Fintype.card Paired.Remainder := by
  rw [Fintype.card_prod,Paired.digest_size,LookupWork.domain_count,Paired.extra]
  decide +kernel

private theorem ansRaw {A C : Type} (a : Finset A) (n : Nat) (c : Finset C)
    {d : Nat} (eq : c.card = d) :
    Fintype.card ↥(a ×ˢ (range n ×ˢ c)) = a.card * (n * d) := by
  rw [Fintype.card_coe,card_product,card_product,card_range,eq]

private theorem challengeSize : space.card = Fintype.card (Challenges Lane) := by
  rw [space,card_univ]

private theorem answerSize : Fintype.card ↥(LookupWork.all ×ˢ (range limit ×ˢ space)) =
    LookupWork.all.card * (limit * Fintype.card (Challenges Lane)) :=
  ansRaw LookupWork.all limit space challengeSize

private theorem reshape {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] {k n d : Nat}
    (a : Fintype.card A = n * d * Fintype.card E)
    (b : Fintype.card B = k * Fintype.card D)
    (c : Fintype.card C = k * (n * d)) :
    Fintype.card (A × B) = Fintype.card (C × (D × E)) := by
  rw [Fintype.card_prod,Fintype.card_prod C (D × E),Fintype.card_prod D E,a,b,c]
  ac_rfl

private theorem realize {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] {k n d : Nat}
    (a : Fintype.card A = n * d * Fintype.card E)
    (b : Fintype.card B = k * Fintype.card D)
    (c : Fintype.card C = k * (n * d))
    (f : A × B → C × (D × E)) (inj : Function.Injective f) :
    Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,reshape a b c⟩

theorem onto : Function.Bijective unpack := realize memorySize lookupSize answerSize unpack lossless

def decode (m : Bool) : Raw ≃ Answer space × Tail :=
  (Equiv.ofBijective (arrange m) (twice m).bijective).trans
    (Equiv.ofBijective unpack onto)

def reply (m : Bool) (x : Raw) := (decode m x).1

theorem lookup_side (x : Raw) :
    (reply false x).val.1 = Paired.project (x.1 0,x.1 1) := rfl

theorem memory_side (x : Raw) : (reply true x).val.2 = (view x.1).1 := rfl

variable {J : Type} (mode : J → Bool)

def answers (y : J → Raw) : J → Answer space := fun j => reply (mode j) (y j)

def splitTable : (J → Raw) ≃ (J → Answer space) × (J → Tail) :=
  (Equiv.piCongrRight fun j => decode (mode j)).trans
    (Equiv.arrowProdEquivProdArrow J (fun _ => Answer space) (fun _ => Tail))

theorem uniform [Fintype J] (p : (J → Answer space) → Prop) :
    (univ.filter fun y => p (answers mode y)).card =
      ((tables J space).filter p).card * Fintype.card (J → Tail) := by
  rw [← card_univ,← card_product]
  apply card_equiv (splitTable mode)
  intro y
  simp only [tables,mem_filter,mem_product,mem_univ,true_and,and_true]
  rfl

#print axioms twice
#print axioms lossless
#print axioms onto
#print axioms lookup_side
#print axioms memory_side
#print axioms uniform
end Ledger.NativeAdaptiveOracle.Blocks
end
