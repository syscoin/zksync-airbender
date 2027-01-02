import NativeWorkAppDenseDrawProof

/-!
An executable caller for the regular block immediately after the first
report. It consumes the public lookup digest and asks for one reply at a
time. Only evaluation supplies an oracle. No answer table is stored in
the program or consulted to choose a branch ahead of its reply.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawTree
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDispatch (Oracle)
open DenseAbsorbs (Op Frame)
open DenseDriver (partialKey)
open DenseJournal (nextCall)
attribute [local irreducible] DenseCascade.program DenseCascade.draw DenseAbsorbs.plan
attribute [local irreducible] DenseGkr.incoming DenseWhir.replay

inductive Tree where
  | done
  | ask (k : Words) (size : k.length = 8) (next : Seed → Tree)

def evalTree (H : Oracle) : Tree → List Words
  | .done => []
  | .ask k _ next => k :: evalTree H (next (DenseJournal.read k H).value)

def block (finish : Seed → Tree) (s : Seed) : Nat → Tree
  | 0 => finish s
  | 1 => finish s
  | n+2 => .ask (List.ofFn s) List.length_ofFn (fun d => block finish d (n+1))

def compile (s : Frame) : List Op → Tree
  | [] => .done
  | k::ks =>
    let d := Blake.hashes.chain s.seed (s.tape.take k.size)
    block (fun z => compile ⟨z,s.tape.drop k.size,s.prior+k.blocks⟩ ks) d k.blocks

def beginDraws (tape first : Words) : Tree :=
  if h : first.length = 8 then
    .ask first h (fun d => compile ⟨d,tape.drop 138,3⟩ DenseAbsorbs.plan)
  else .done

theorem block_eval (H : Oracle) (finish : Seed → Tree) (s : Seed) (n : Nat) :
    evalTree H (block finish s n) =
      (DenseCascade.draw s n H).log.map partialKey ++
        evalTree H (finish (DenseCascade.draw s n H).value.2) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [block,DenseCascade.draw]; rfl
  | one => rw [block,DenseCascade.draw]; rfl
  | more n _ ih =>
    rw [block,evalTree,ih,DenseCascade.draw]
    simp only [nextCall,DenseJournal.fixed,DenseJournal.read,List.append_nil,
      List.map_cons,List.nil_append,List.cons_append,partialKey]

theorem compile_eval (H : Oracle) (s : Frame) (ks : List Op) :
    evalTree H (compile s ks) = (DenseCascade.program s ks H).log.map partialKey := by
  induction ks generalizing s with
  | nil => rw [compile,DenseCascade.program]; rfl
  | cons k ks ih =>
    rw [compile,block_eval,ih,DenseCascade.program]
    simp only [DenseCascade.absorb,nextCall,DenseJournal.fixed,List.append_nil,List.map_append]

theorem stage (tape : Words) (w : DenseWhir.Work) (H : Oracle) :
    evalTree H (beginDraws tape (List.ofFn (H (DenseDrawPlan.root w)))) =
    DenseDrawPlan.stage w tape H := by
  rw [beginDraws,dite_eq_left List.length_ofFn,evalTree,compile_eval]
  rfl


def request : Tree → Option Words
  | .done => none
  | .ask k _ _ => some k

def resume : Tree → List Seed → Option Tree
  | q, [] => some q
  | .done, _::_ => none
  | .ask _ _ next, d::ds => resume (next d) ds

def offer (q : Tree) (history : List Seed) : Option Words :=
  (resume q history).bind request

def answers (H : Oracle) (ks : List Words) := ks.map fun k => (DenseJournal.read k H).value

theorem wellSized (q : Tree) (hist : List Seed) {k : Words} (ok : offer q hist = some k) :
    k.length = 8 := by
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp ok
  cases r with
  | done => cases h
  | ask w len _ => cases Option.some.inj h; exact len

theorem next (q : Tree) (H : Oracle) (n : Nat) :
    offer q (answers H ((evalTree H q).take n)) = (evalTree H q)[n]? := by
  induction n generalizing q with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | done => rfl
    | ask k _ more =>
      rw [evalTree,List.take_succ_cons,List.getElem?_cons_succ,answers,List.map_cons,
        offer,resume]
      exact ih _

theorem causal (q : Tree) (H G : Oracle) (n : Nat)
    (same : answers H ((evalTree H q).take n) = answers G ((evalTree G q).take n)) :
    (evalTree H q)[n]? = (evalTree G q)[n]? := by
  rw [← next,← next q G,same]

theorem fixed_reply (H : Oracle) (tape first : Words) (len : first.length = 8) :
    (evalTree H (beginDraws tape first)).length = 24 := by
  rw [beginDraws,dite_eq_left len,evalTree,compile_eval,List.length_cons,List.length_map]
  rw [(DenseCascade.transcript _ H).2.1]


theorem completed (q : Tree) (H : Oracle) :
    offer q (answers H (evalTree H q)) = none := by
  simpa using next q H (evalTree H q).length

theorem replay (H : Oracle) (tape : Words) (w : DenseWhir.Work) (i : Nat) :
    let first := List.ofFn (H (DenseDrawPlan.root w))
    let ks := DenseDrawPlan.stage w tape H
    offer (beginDraws tape first) (answers H (ks.take i)) = ks[i]? := by
  dsimp only
  rw [← stage, next]

theorem halt (H : Oracle) (tape first : Words) (len : first.length = 8) :
    let q := beginDraws tape first
    ∀ i, (offer q (answers H ((evalTree H q).take i))).isSome = true ↔ i < 24 := by
  intro q i
  rw [next]
  have size : (evalTree H q).length = 24 := fixed_reply H _ _ len
  by_cases h : i < 24
  · rw [List.getElem?_eq_getElem (by omega)]
    exact iff_of_true rfl h
  · rw [List.getElem?_eq_none (by omega)]
    simp [h]

#print axioms block_eval
#print axioms compile_eval
#print axioms stage
#print axioms wellSized
#print axioms next
#print axioms causal
#print axioms fixed_reply
#print axioms completed
#print axioms replay
#print axioms halt

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawTree
