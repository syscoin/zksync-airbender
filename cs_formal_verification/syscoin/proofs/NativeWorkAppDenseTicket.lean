import NativeWorkAppDenseReturnRate

/-!
Group by the pre-contest prefix. For an unobserved ten-word input,
bound the number of tables whose reply appears among the earlier
eight-word visits. Selecting a winning nonce later requires a union
over all possible low and high words.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTicket
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseDomain (oracle)
open DenseEightLog (Bound)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseHarvest (answer)
open DenseBeforeFresh (pause)
open DenseChainPrice (extend)
open DenseAffineBase (leaves)
open DenseBaseComplete (view)
open DenseSerialFFT (columns)
attribute [local irreducible] DenseOutside.run DenseContest.search DenseDepot.build
attribute [local irreducible] DenseSerialFFT.columns DenseWhir.update Gkr.draw
open DenseExposure (seen)
open DenseCountReply (visit)
open DenseDriver (partialKey)
attribute [local irreducible] DenseJournal.tables
local notation "dec6" => Host.Tower.decode
noncomputable section
abbrev Pair := Fin (2^32) × Fin (2^32)

def key (s : Seed) (xy : Pair) : Words :=
  List.ofFn s ++ [BitVec.ofFin xy.1,BitVec.ofFin xy.2]

def fresh (q : DenseJournal.Entry (Option Seed)) (H : Oracle) (xy : Pair) :=
  ∃ s, q.value = some s ∧ Disjoint (seen q.log) (visit (key s xy)) ∧
    List.ofFn (H (key s xy)) ∈ keys q.log

def trials (m : Nat) (p : DenseHop.Path) (xy : Pair) :=
  univ.filter fun t : Blocks.Table m => fresh (p (oracle t)) (oracle t) xy

variable {p : DenseHop.Path} {m n : Nat}

theorem nonce (s : Seed) (i : Nat) :
    ∃ xy : Pair, key s xy = DenseDispatch.key (DenseRace.spec s) i :=
  ⟨((DenseDispatch.low i).toFin,(DenseDispatch.high i).toFin),rfl⟩

theorem part (ok : Checked m p) (bound : Bound n p) (H : Oracle) (xy : Pair) :
    ((trials m p xy).filter fun t => p (oracle t) = p H).card * (2^32)^8 ≤
      n * DenseJournal.weight m (p H) := by
  let bucket := (trials m p xy).filter fun t => p (oracle t) = p H
  change bucket.card * _ ≤ _
  by_cases occurs : bucket.Nonempty
  · obtain ⟨u,mem⟩ := occurs
    obtain ⟨hit,eq⟩ := mem_filter.mp mem
    have h : fresh (p (oracle u)) (oracle u) xy := (mem_filter.mp hit).2
    rw [eq] at h
    obtain ⟨s,start,miss,_⟩ := h
    let B := (keys (p H).log).toFinset
    have cap : B.card ≤ n := (List.toFinset_card_le _).trans (DenseEightKeys.length (bound H))
    have incl : bucket ⊆ (DenseJournal.tables m p H).filter
        fun t => List.ofFn (oracle t (key s xy)) ∈ B := by
      intro t ht
      obtain ⟨event,e⟩ := mem_filter.mp ht
      have pass : fresh (p (oracle t)) (oracle t) xy := (mem_filter.mp event).2
      rw [e] at pass
      obtain ⟨d,state,_,found⟩ := pass
      have same := Option.some.inj (state.symm.trans start)
      subst d
      exact mem_filter.mpr ⟨by unfold DenseJournal.tables; exact mem_filter.mpr ⟨mem_univ _,e⟩,
        List.mem_toFinset.mpr found⟩
    rw [← DenseJournal.free ok H]
    exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans
      ((DenseCountReply.bound ok H (by simp [key]) miss B).trans (Nat.mul_le_mul_right _ cap))
  · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

theorem total (ok : Checked m p) (bound : Bound n p) (xy : Pair) :
    (trials m p xy).card * (2^32)^8 ≤ n * Fintype.card (Blocks.Table m) := by
  have paths : (trials m p xy).filter (fun t => p (oracle t) ∈ DenseJournal.paths m p) =
      trials m p xy := by
    ext t
    exact mem_filter.trans ⟨And.left,fun h => ⟨h,mem_image_of_mem _ (mem_univ t)⟩⟩
  rw [← paths,← DenseJournal.conservation ok,← sum_card_fiberwise_eq_card_filter,
    Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  exact part ok bound (oracle t) xy

def any (m : Nat) (p : DenseHop.Path) :=
  (univ : Finset Pair).biUnion (trials m p)

theorem union (ok : Checked m p) (bound : Bound n p) :
    (any m p).card * (2^32)^8 ≤ 2^64 * (n * Fintype.card (Blocks.Table m)) := by
  have count : (univ : Finset Pair).card = 2^64 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    decide
  unfold any
  apply (Nat.mul_le_mul_right _ (card_biUnion_le ..)).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ (univ : Finset Pair), n * Fintype.card (Blocks.Table m) :=
      sum_le_sum fun xy _ => total ok bound xy
    _ = _ := by rw [sum_const,smul_eq_mul,count]
#print axioms nonce
#print axioms part
#print axioms total
#print axioms union

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTicket
