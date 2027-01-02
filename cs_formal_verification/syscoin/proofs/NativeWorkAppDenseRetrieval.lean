import NativeWorkAppDenseDepot

/-!
Index the logical cache with the physical query address. The same
image supplies the initial 128 words and the later 20 siblings.
The ideal traversal and the concrete cap agree at the concrete hash.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRetrieval
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Leaves sibling)
open DenseWhir (Query)
open DenseSqueeze (Packet)
open DenseDepot (Image build)
open DenseDispatch (Oracle concrete)
open DenseLeaf (Branch)
attribute [local irreducible] DenseBranches.node DenseBranches.forest DensePaths.node
attribute [local irreducible] DenseWhir.digest DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
def read (img : Image) : Nat → Nat → Nat → List Words
  | 0,_,_ => []
  | n+1,l,i => img.atNode l (sibling i) :: read img n (l+1) (i/2)

def get (f : Leaves) (img : Image) (q : Query) : Branch :=
  ⟨f q.tree,read img 20 0 q.tree⟩

theorem neighbor {n i : Nat} (lt : i < 16*2^(n+1)) : sibling i < 16*2^(n+1) := by
  rw [pow_succ,← Nat.mul_assoc] at lt ⊢
  unfold sibling
  split <;> omega

theorem inside {n i l : Nat} (height : l+(n+1)=20) (lt : i < 16*2^(n+1)) :
    DenseDepot.contains l (sibling i) := by
  refine ⟨by omega,?_⟩
  rw [show 20-l=n+1 by omega,Nat.div_lt_iff_lt_mul (by positivity)]
  exact neighbor lt

theorem levels (f : Leaves) (n l i : Nat) (height : l+n=20) (lt : i < 16*2^n) :
    read (DenseDepot.build f concrete).value n l i = DenseSupply.levels f n l i := by
  induction n generalizing l i with
  | zero => rfl
  | succ n ih =>
    have small : i/2 < 16*2^n := by
      rw [pow_succ,← Nat.mul_assoc] at lt
      omega
    rw [read,DenseSupply.levels,ih (l+1) (i/2) (by omega) small]
    simp only [DenseDepot.build,inside height lt,↓reduceIte,DenseBranches.concrete_node]

theorem physical {i : Nat} (lt : i < 2^24) :
    DenseShuffle.leaf i / 2^20 = 8*(i%2)+i/2^21 ∧
    DenseShuffle.leaf i % 2^23 = i/2 := by
  unfold DenseShuffle.leaf
  omega

theorem supplied (f : Leaves) (p : Packet) :
    p.order.map (get f (DenseDepot.build f concrete).value) = p.order.map (DenseSupply.branch f) := by
  apply List.map_congr_left
  intro q mem
  have lt : q.tree < 2^24 := (DenseShuffle.indexed mem).2.2.2.1
  unfold get DenseSupply.branch
  rw [levels f 20 0 _ rfl lt]

theorem verified (f : Leaves) (p : Packet) :
    let v := (DenseDepot.build f concrete).value
    DenseSupply.check v.cap p.order (p.order.map (get f v)) = true := by
  dsimp only
  rw [supplied]
  exact DenseSupply.ordered (DenseDepot.bound f) p

#print axioms neighbor
#print axioms inside
#print axioms levels
#print axioms physical
#print axioms supplied
#print axioms verified

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRetrieval
