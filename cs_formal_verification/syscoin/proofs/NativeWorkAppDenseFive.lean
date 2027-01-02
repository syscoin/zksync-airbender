import NativeWorkAppDenseSplice

/-!
Compose a base update with the five messages selected by the next
scheduled round. The search controllers do not get to choose the table,
opening data, verifier result, work bits or evaluation challenges.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFive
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
open DenseWhir (Fold State)
open DenseBoundary (base)
open DenseGkr (Cursor)
open DenseDispatch (concrete)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseHandoff (dest task)
open DenseSqueeze (Packet packet)
open DenseContinuation (Correct relay push)
open DenseSequence (Output generate scan)
open DenseProposal (blank)
open DenseVectors (Col)
attribute [local irreducible] DenseContest.search DenseWhir.update DenseWhir.foldOne
attribute [local irreducible] DenseParabola.fold DenseSequence.generate
attribute [local irreducible] DenseWhir.ordered DenseLeaf.produce DenseSqueeze.packet
local notation "dec6" => Host.Tower.decode
def second : DenseWhir.Round := ⟨5,19,10,18,150,20,2,12,25⟩

theorem scheduled : DenseWhir.schedule.take 2 = [base,second] := by rfl

def run (f : Fold) (r : Elem) : Option (Fold × List Elem) := do
  let z ← DenseWhir.update base f [r]
  (List.range second.folds).foldlM (fun v _ => DenseWhir.foldOne second.foldBits v) (z,[])

noncomputable section

def Arrived (t : Col) (z : Fold) (wire : Words) :=
  z.s.c = {blank with pos := wire.length,prior := 89} ∧ z.z.length = 23 ∧
    z.entries.length = 329 ∧ wire.length ≤ 82926 ∧ Correct t z

def Done (t : Col) (z : Fold) (wire : Words) (o : DenseSequence.Output) :=
  (wire ++ o.front.tape).length = wire.length+100 ∧
    o.last.s.c = {blank with pos := wire.length+100,prior := 99} ∧
    o.last.z.length = 18 ∧ o.last.entries.length = 329 ∧ o.last.cap = z.cap ∧
    o.alphas.length = 5 ∧ o.column = o.alphas.foldl push t ∧ Correct o.column o.last

variable {t v : Col} {z f : Fold} {wire data : Words} {ps : List Policy} {o : DenseSequence.Output}

theorem accepted (start : Arrived t z wire) (size : ps.length = 5)
    (exec : generate z t ps = some o) :
    scan 5 (relay z o.front) [] = some (o.last,o.alphas) ∧ Done t z wire o := by
  obtain ⟨cur,dim,count,bound,claim⟩ := start
  obtain ⟨read,right⟩ := DenseSequence.accepted (ps := ps) claim (by rw [dim,size]; decide)
    (by rw [cur,size]; change wire.length + 20*5 ≤ 2^32; omega) exec []
  rw [size,List.nil_append] at read
  obtain ⟨tape,left,acts,reads,calls,pos,prior,arity,terms,cap,len,col⟩ :=
    DenseSequence.shape exec
  have state : o.last.s.c = {blank with pos := wire.length+100,prior := 99} := by
    generalize oc : o.last.s.c = c at pos prior left acts reads calls ⊢
    cases c
    simp only [cur,size,blank] at pos prior left acts reads calls
    simp only [blank,pos,prior,left,acts,reads,calls]
  refine ⟨read,?_,state,?_,terms.trans count,cap,len.trans size,col,right⟩
  · rw [List.length_append,tape,size,cur]; rfl
  · rw [arity,dim,size]

variable {a : Policy} {i n : Nat} {b u : Seed} {bs : List DenseLeaf.Branch} {r : Elem}

theorem combined (win : answer (task v f.s.seed).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec (dest v f.s i b).seed) a concrete).value =
      some (n,u))
    (ok : DenseShipment.assemble f.cap (packet concrete n u).order bs {} = some data)
    (step : DenseWhir.update base (DenseSplice.enter f v i b (packet concrete n u) u data f.s.c)
      [r] = some z) (start : Arrived t z wire) (size : ps.length = 5)
    (exec : generate z t ps = some o) :
    run (DenseSplice.enter f v i b (packet concrete n u) u data o.front) r = some (o.last,o.alphas) ∧
      Done t z wire o := by
  obtain ⟨read,last⟩ := accepted start size exec
  refine ⟨?_,last⟩
  have next := DenseSplice.append (f := f) win query ok step o.front
  simp only [run,next,Bind.bind,Option.bind_some]
  exact read

#print axioms scheduled
#print axioms accepted
#print axioms combined

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFive
