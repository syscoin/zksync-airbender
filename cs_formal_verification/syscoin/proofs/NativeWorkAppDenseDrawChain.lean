import NativeWorkAppDenseDrawTree

/-!
Continue a work digest using public replies. This construction takes
the public digest and width. Only its evaluator receives the table.
Repeated keys retain their full occurrence order.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawChain
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDispatch (Oracle)
open DenseDrawTree (Tree evalTree offer answers)
open DenseLinks (links path)
attribute [local irreducible] DenseDrawTree.evalTree DenseDrawTree.block

def build (seed : Words) : Nat → Tree
  | 0 => .done
  | n+1 =>
    if len : seed.length = 8 then
      .ask seed len (fun d => build (List.ofFn d) n)
    else .done

theorem reply (H : Oracle) (k : Words) :
    List.ofFn (DenseJournal.read k H).value.get = List.ofFn (H k) := by
  rw [← DenseCascade.lanes H k]
  rfl

theorem walk (H : Oracle) (k : Words) (start n : Nat) :
    evalTree H (build (path H k (start+1)) n) =
      (List.range n).map (fun i => path H k (start+i+1)) := by
  induction n generalizing start with
  | zero => rw [build,evalTree];rfl
  | succ n ih =>
    have size : (path H k (start+1)).length = 8 := by rw [path,List.length_ofFn]
    rw [build,dite_eq_left size,evalTree,reply]
    have eq : List.ofFn (H (path H k (start+1))) = path H k (start+1+1) := by exact rfl
    rw [eq,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply,show start+1+a = start+(a+1) by omega]

theorem ordered (H : Oracle) (k : Words) (n : Nat) :
    evalTree H (build (List.ofFn (H k)) n) = links H k n := by
  have e := walk H k 0 n
  simpa only [path,Nat.zero_add,links] using e

theorem online (H : Oracle) (k : Words) (n i : Nat) :
    offer (build (List.ofFn (H k)) n) (answers H ((links H k n).take i)) =
      (links H k n)[i]? := by
  rw [← ordered,DenseDrawTree.next]

#print axioms reply
#print axioms walk
#print axioms ordered
#print axioms online

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawChain
