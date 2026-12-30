import NativeWorkAppDenseHopMass

/-!
Iterate the previous-key count from an arbitrary checked prefix.
The initial repeat count is preserved in full. A halt contributes
no additional events.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseChainPrice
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
open DenseHop (more step)
attribute [local irreducible] DenseHop.cost
local notation "dec6" => Host.Tower.decode
noncomputable section

def extend (p : DenseHop.Path) : Nat → DenseHop.Path
  | 0 => p
  | k+1 => extend (more p) k

def visits (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => n+1 + visits (n+1) k

variable {p : DenseHop.Path} {m n : Nat}

theorem total (ok : Checked m p) (bound : Bound n p) (k : Nat) :
    DenseHop.cost m (extend p k) * (2^32)^8 ≤ DenseHop.cost m p * (2^32)^8 +
      visits n k * Fintype.card (Blocks.Table m) := by
  induction k generalizing n p with
  | zero => simp [extend,visits]
  | succ k ih =>
    rw [extend,visits,Nat.add_mul,← Nat.add_assoc]
    exact (ih (DenseHop.checked ok) (DenseHop.bounded bound)).trans
      (Nat.add_le_add_right (DenseHopMass.advance ok bound) _)

theorem thirty (ok : Checked m p) (bound : Bound 24 p) :
    DenseHop.cost m (extend p 30) * (2^32)^8 ≤ DenseHop.cost m p * (2^32)^8 +
      1185 * Fintype.card (Blocks.Table m) := by
  have count : visits 24 30 = 1185 := by decide
  rw [← count]
  exact total ok bound 30

theorem absent {H : Oracle} (miss : (p H).value = none) (k : Nat) :
    extend p k H = p H := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have eq : more p H = p H := by
      simp only [more,nextCall,miss,DenseHop.step,DenseJournal.fixed,List.append_nil]
      rw [← miss]
    rw [extend,ih (p := more p) (by rw [eq,miss]),eq]

theorem present {H : Oracle} {s : Seed} (hit : (p H).value = some s) (k : Nat) :
    let r := DenseCascade.draw s (k+1) H
    extend p k H = ⟨some r.value.2,(p H).log ++ r.log⟩ := by
  induction k generalizing p s with
  | zero =>
    simp only [extend,DenseCascade.draw,DenseJournal.fixed,List.append_nil]
    rw [← hit]
  | succ k ih =>
    have eq : (more p H).value = some (DenseJournal.read (List.ofFn s) H).value := by
      simp only [more,nextCall,hit,DenseHop.step,DenseJournal.fixed]
    rw [extend,ih eq,DenseCascade.draw]
    simp only [more,nextCall,hit,DenseHop.step,DenseJournal.fixed,List.append_nil,List.append_assoc]
#print axioms total
#print axioms thirty
#print axioms absent
#print axioms present

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseChainPrice
