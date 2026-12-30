import NativeWorkAppDensePrior

/-!
Project only previously recorded full answers reachable from a
particular cap. The projection is total, including for caps with no
complete tree in the log. Its use for an actual opening will require
agreement at each message used, or an explicit exception.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLabels
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePrior (Log recorded)
open DensePaths (pair sibling)
attribute [local irreducible] DenseWhir.digest
local notation "dec6" => Host.Tower.decode
structure Source where
  log : Log
  cap : Words
  depth : Nat

def row (a : Source) : Nat → Nat → Words
  | 0,i => (a.cap.drop (8*i)).take 8
  | n+1,i =>
    let both := (DensePrior.recorded (row a n (i/2)) a.log).getD []
    if i%2 = 0 then both.take 8 else both.drop 8

def label (a : Source) (l i : Nat) := row a (a.depth-l) i

def leaves (a : Source) (i : Nat) := (DensePrior.recorded (label a 0 i) a.log).getD []

def matchesLog (a : Source) (m : Words) :=
  DensePrior.recorded (DenseWhir.digest m) a.log = some m

variable {a : Source} {l i : Nat} {v w : Words}

theorem top (a : Source) (i : Nat) :
    label a a.depth i = (a.cap.drop (8*i)).take 8 := by
  rw [label,Nat.sub_self,row]

theorem leaf (h : matchesLog a v) (eq : DenseWhir.digest v = label a 0 i) :
    v = leaves a i := by
  rw [leaves,← eq,show DensePrior.recorded _ _ = some v from h]
  rfl

theorem children (height : l < a.depth) (len : v.length = 8)
    (eq : DenseWhir.digest (DensePaths.pair i v w) = label a (l+1) (i/2))
    (ok : matchesLog a (DensePaths.pair i v w)) (width : w.length = 8) :
    v = label a l i ∧ w = label a l (sibling i) := by
  have step (j : Nat) :
      label a l j =
        let both := (DensePrior.recorded (label a (l+1) (j/2)) a.log).getD []
        if j%2 = 0 then both.take 8 else both.drop 8 := by
    unfold label
    rw [show a.depth-l = (a.depth-(l+1))+1 by omega,row]
  have data : DensePrior.recorded (label a (l+1) (i/2)) a.log = some (DensePaths.pair i v w) := by rw [← eq]; exact ok
  rw [step,step (sibling i)]
  by_cases even : i%2 = 0
  · have side : sibling i = i+1 := by simp [sibling,even]
    rw [side,show (i+1)/2 = i/2 by omega,data]
    simp [DensePaths.pair,even,show (i+1)%2 = 1 by omega,← len]
  · have side : sibling i = i-1 := by simp [sibling,even]
    rw [side,show (i-1)/2 = i/2 by omega,data]
    simp [DensePaths.pair,even,show (i-1)%2 = 0 by omega,← width]

#print axioms top
#print axioms leaf
#print axioms children

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLabels
