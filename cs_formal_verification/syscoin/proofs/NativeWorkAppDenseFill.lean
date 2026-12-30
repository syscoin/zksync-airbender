import NativeWorkAppDenseSlotControls

/-!
Replay a checked call on a table reconstructed from the chronological
record of the call. Unobserved cells use zero. A partial observation
overwrites only its observed word, even if a later full reply exists.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFill
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle)
open DenseDriver (Exposure Fits Answers)
open DenseExposure (Cell seen slots Same)
open DenseJournal (Checked Call)
open Finset
local notation "dec6" => Host.Tower.decode
def restore : List Exposure → Oracle
  | [] => fun _ _ => 0
  | .full k v :: xs => fun a i => if k = a then v i else restore xs a i
  | .partialWord k w :: xs => fun a i =>
      if k = a ∧ i = 0 then w else restore xs a i

variable {H : Oracle} {xs : List Exposure}

theorem cell (ok : Fits H xs) : Same H (restore xs) (seen xs) := by
  induction xs with
  | nil => simp [Same,DenseExposure.empty]
  | cons x xs ih =>
    have head := ok x List.mem_cons_self
    have tail := ih (fun e mem => ok e (List.mem_cons_of_mem _ mem))
    rintro ⟨a,i⟩ mem
    rw [DenseExposure.cons,mem_union] at mem
    cases x with
    | full k v =>
      change H k = v at head
      rw [restore]
      dsimp only
      split
      · next h => subst a; rw [head]
      · next h =>
        apply tail (a,i)
        rcases mem with m|m
        · obtain ⟨j,_,eq⟩ := mem_image.mp m
          exact False.elim (h (Prod.mk.inj eq).1)
        · exact m
    | partialWord k w =>
      change H k 0 = w at head
      rw [restore]
      dsimp only
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; exact head
      · next h =>
        apply tail (a,i)
        rcases mem with m|m
        · rw [slots,mem_singleton] at m
          cases m
          exact False.elim (h ⟨rfl,rfl⟩)
        · exact m

theorem fits (ok : Fits H xs) : Fits (restore xs) xs :=
  (DenseExposure.fits_iff ok).mpr (cell ok)

theorem checked {α : Type} {q : Call α} {m : Nat} (ok : Checked m q) (H : Oracle) :
    q (restore (q H).log) = q H :=
  (ok.replay _ _ (fits (ok.fits H))).symm

theorem unseen {k : Words} {i : Fin 8} (fresh : (k,i) ∉ seen xs) :
    restore xs k i = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [DenseExposure.cons,mem_union,not_or] at fresh
    cases x with
    | full a v =>
      rw [restore]
      dsimp only
      rw [ite_eq_right,ih fresh.2]
      rintro rfl
      exact fresh.1 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    | partialWord a w =>
      rw [restore]
      dsimp only
      rw [ite_eq_right,ih fresh.2]
      rintro ⟨rfl,rfl⟩
      exact fresh.1 (mem_singleton_self _)
#print axioms cell
#print axioms fits
#print axioms checked
#print axioms unseen

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFill
