import NativeWorkAppDensePrefixProject
import NativeWorkAppDenseLaunch

/-!
Decode the coefficient words emitted by both successful producers.
Each step has 24 words. The surviving point in a standard step
also carries the already accumulated coordinates.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenPoints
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
open DenseDispatch (concrete)
open DensePrefixOnly (run points width layer recover)
open DenseGkr (Kind)
open DenseStages (advance)
open DenseVectors (Gate)
attribute [local irreducible] DenseGkr.splitPair Gkr.step Gkr.draw
attribute [local irreducible] DenseCubic.msg DenseStandardSteps.packet DenseChildren.pack
attribute [local irreducible] DensePackets.pack DenseGkr.start
local notation "dec6" => Host.Tower.decode
variable {h : Hashes} {b : Elem} {s : Seed} {q : Gkr.Request} {ps z : List Elem}

theorem cons (h : Hashes) (p : Elem) (s : Seed) (n : Nat) (xs ys : Words)
    (len : xs.length = 24) :
    let u := Gkr.step h s p xs
    let v := DensePrefixOnly.points h n u.1 ys
    DensePrefixOnly.points h (n+1) s (xs ++ ys) = (v.1,u.2.1 :: v.2) := by
  have fst : (xs ++ ys).take 24 = xs := by rw [← len,List.take_left]
  have snd : (xs ++ ys).drop 24 = ys := by rw [← len,List.drop_left]
  simp only [DensePrefixOnly.points,fst,snd,Gkr.step]

theorem product {r : DenseSteps.Report} {v : DenseChildren.Quad}
    (tr : DenseSteps.Trace h b ps s q r) (done : r.result = .done v) :
    DensePrefixOnly.points h ps.length s r.sent = (r.seed,r.draws) := by
  induction tr with
  | done => rfl
  | stopped => cases done
  | step s q p ps w a _ len _ _ ih =>
    have eq := ih done
    simp only [DenseSteps.Report.prepend,List.length_cons,cons h p s ps.length w a.sent len,eq]

theorem standard {gs : List Gate} {r : DenseStandardSteps.Report}
    (tr : DenseStandardSteps.Trace h gs b ps s q z r) (done : r.stop = none) :
    let a := DensePrefixOnly.points h ps.length s r.sent
    a.1 = r.seed ∧ z ++ a.2 = r.point := by
  induction tr with
  | done => exact ⟨rfl,List.append_nil _⟩
  | stopped => cases done
  | step s q p ps z r _ _ _ ih =>
    have eq := ih done
    dsimp only at eq
    have one := cons h p s ps.length (DenseStandardSteps.packet gs b p z ps)
      r.sent (DenseStandardSteps.size gs b p z ps)
    simp only [DenseStandardSteps.Report.prepend,List.length_cons,one]
    rw [List.append_assoc,List.singleton_append] at eq
    exact eq
#print axioms cons
#print axioms product
#print axioms standard

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenPoints
