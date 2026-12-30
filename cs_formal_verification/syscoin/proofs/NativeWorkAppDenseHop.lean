import NativeWorkAppDenseCountReply

/-!
One optional chained read. An absent start leaves a halted branch
untouched. A return to a previous key is tested against the earlier
journal enlarged by the current query, including a self-loop.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHop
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
local notation "dec6" => Host.Tower.decode
noncomputable section
abbrev Path := Call (Option Seed)

def step : Option Seed → Path
  | none => DenseJournal.fixed none
  | some s => nextCall (DenseJournal.read (List.ofFn s)) fun d => DenseJournal.fixed (some d)

def more (p : Path) := nextCall p step

def repeatAt (p : Path) (H : Oracle) :=
  ∃ s, (p H).value = some s ∧ List.ofFn s ∈ keys (p H).log

def cost (m : Nat) (p : Path) :=
  (univ.filter fun t : Blocks.Table m => repeatAt p (oracle t)).card

def first (p : Path) (H : Oracle) :=
  repeatAt (more p) H ∧ ¬ repeatAt p H

variable {p : Path} {m n : Nat} {H : Oracle}

theorem checked (h : Checked m p) : Checked m (more p) := by
  apply DenseJournal.compose h
  intro s
  cases s with
  | none => exact DenseJournal.constant ..
  | some s =>
    exact DenseJournal.compose (DenseJournal.ordinary (by simp)) (fun _ => DenseJournal.constant ..)

theorem bounded (h : Bound n p) : Bound (n+1) (more p) := by
  apply DenseEightLog.bind h
  intro s
  cases s with
  | none => exact DenseEightLog.fixed 1 _
  | some s =>
    exact DenseEightLog.bind (DenseEightLog.read _) (fun _ => DenseEightLog.fixed 0 _)

theorem stopped (miss : (p H).value = none) : ¬ first p H := by
  rintro ⟨⟨s,eq,_⟩,_⟩
  simp only [more,nextCall,miss,step,DenseJournal.fixed] at eq
  contradiction

theorem hit {s : Seed} (ready : (p H).value = some s) (f : first p H) :
    List.ofFn s ∉ keys (p H).log ∧
    List.ofFn (H (List.ofFn s)) ∈ keys (p H).log ++ [List.ofFn s] := by
  refine ⟨fun h => f.2 ⟨s,ready,h⟩,?_⟩
  obtain ⟨d,eq,mem⟩ := f.1
  simp only [more,nextCall,ready,step,DenseJournal.fixed,Option.some.injEq] at eq mem
  subst d
  have lane : (DenseJournal.read (List.ofFn s) H).value.get = H (List.ofFn s) :=
    DenseCascade.lanes ..
  rw [lane] at mem
  simpa only [DenseEightKeys.keys,DenseEightLog.keep,List.append_nil,DenseJournal.read,
    List.filter_append,List.map_append,List.filter_cons,DenseDriver.partialKey,List.length_ofFn,
    beq_self_eq_true,ite_true,List.filter_nil,List.map_cons,List.map_nil] using mem
#print axioms checked
#print axioms bounded
#print axioms stopped
#print axioms hit

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHop
