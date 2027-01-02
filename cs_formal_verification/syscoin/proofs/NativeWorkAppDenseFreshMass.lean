import NativeWorkAppDenseAnswerCut

/-!
Conditional finite-table count for the base correction. Use the
packet actually returned by the modeled caller on each table. The
polynomial selector receives the pre-answer entry only. Any earlier
exposure at the read key reduces the number of new words.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFreshMass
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
open DenseBeforeFresh (Stage pause)
open DenseDispatch (Oracle)
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseDriver (Result)
open DenseJournal (Entry)
open DenseDomain (oracle)
open DenseExposure (seen)
open NativeSampler.Residue.PolynomialMass (hits mass_le)
open Finset Polynomial
open scoped Classical
attribute [local irreducible] NativeSampler.support Fintype.card DenseJournal.tables
attribute [local irreducible] DenseBaseCall.run DenseBeforeFresh.pause DenseWhir.ordered
attribute [local irreducible] Host.Tower.decode
local notation "dec6" => Host.Tower.decode
noncomputable section

abbrev Selector := DenseJournal.Entry Stage → L[X]

def losses (m : Nat) (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words)
    (H : Oracle) (select : Selector) :=
  (DenseJournal.tables m (pause f a j v e) H).filter fun table =>
    let G := oracle table
    ∃ pkt, DenseAnswerCut.issued (DenseBaseCall.run f a j v e G).value = some pkt ∧
      (select (pause f a j v e G)).eval (dec6 pkt.delta) = 0

variable {v : View} {e : Words} {a : Policy} {j : Masks.Job} {f : Leaves} {m : Nat}
  {H : Oracle} {n : Nat} {raw : Words} {last : Seed} {p : DenseOutside.Output} {w : Result}

theorem in_support (G : Oracle) (k : Words) :
    DenseSixCells.value G k ∈ NativeSampler.support NativeSampler.limit := by
  have mem (n : Nat) (x : NativeSampler.Draw n) :
      NativeSampler.words x ∈ NativeSampler.support n := by
    rw [NativeSampler.support]
    exact mem_image_of_mem _ (mem_univ x)
  exact mem NativeSampler.limit (fun i => (G k (DenseSixCells.lane i)).toFin)

theorem classify (ready : (pause f a j v e H).value.query = .ready p w n raw last)
    (m : Nat) (select : Selector) :
    losses m f a j v e H select =
      (DenseJournal.tables m (pause f a j v e) H).filter fun t =>
        DenseSixCells.value (oracle t) (List.ofFn last) ∈ hits (select (pause f a j v e H)) := by
  ext u
  simp only [losses,mem_filter]
  refine and_congr_right fun mem => ?_
  have eq : pause f a j v e (oracle u) = pause f a j v e H := by
    rw [DenseJournal.tables] at mem
    exact (mem_filter.mp mem).2
  have next : (pause f a j v e (oracle u)).value.query = .ready p w n raw last := by rw [eq,ready]
  rw [(DenseAnswerCut.sent next).1,eq,hits,mem_filter,
    and_iff_right (in_support (oracle u) (List.ofFn last))]
  constructor
  · rintro ⟨pkt,eq,hit⟩
    cases Option.some.inj eq
    rw [DenseAnswerCut.draw] at hit
    exact hit
  · intro hit
    exact ⟨_,rfl,by rw [DenseAnswerCut.draw]; exact hit⟩

theorem count_le (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (ready : (pause f a j v e H).value.query = .ready p w n raw last)
    (select : Selector) :
    let q := pause f a j v e
    (losses m f a j v e H select).card *
      (2^32)^(DenseSixCells.extra (List.ofFn last) (seen (q H).log)) ≤
      (hits (select (q H))).card * (DenseJournal.tables m q H).card := by
  dsimp only
  rw [classify ready]
  exact DenseSixCells.multiple (DenseBeforeFresh.checked width room space a j) H
    (by simp) _

theorem price (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (ready : (pause f a j v e H).value.query = .ready p w n raw last)
    (select : Selector) (nz : select (pause f a j v e H) ≠ 0) :
    let q := pause f a j v e
    (losses m f a j v e H select).card *
      (2^32)^(DenseSixCells.extra (List.ofFn last) (seen (q H).log)) ≤
      729 * (select (q H)).natDegree * (DenseJournal.tables m q H).card :=
  (count_le width room space ready select).trans (Nat.mul_le_mul_right _ (mass_le _ nz))

#print axioms in_support
#print axioms classify
#print axioms count_le
#print axioms price

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFreshMass
