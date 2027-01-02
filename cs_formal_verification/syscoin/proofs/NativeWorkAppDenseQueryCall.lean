import NativeWorkAppDenseUnpack

/-!
Compose the physical prefix, commitment, outside evaluation, parallel
query and fresh challenge on one ordinary table. Only a complete
outside return supplies a seed. A halted search keeps every observation
and contributes neither a nonce nor an opening.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQueryCall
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
open DenseJournal (Call Checked nextCall)
open DenseHarvest (answer)
open DenseDispatch (Oracle concrete)
open DenseContest (Policy)
open DenseSqueeze (Response Packet send)
open DenseRace (spec)
open DenseBatch (gamma)
open DenseVectors (Col)
open scoped Classical
attribute [local irreducible] DenseOutside.run DenseOutside.value DenseProposal.produce
attribute [local irreducible] DenseContest.search DenseSqueeze.send Gkr.draw
local notation "dec6" => Host.Tower.decode

def seed (t : Col) (s b : Seed) : Seed :=
  Blake.hashes.chain b (Ext.toList (DenseOutside.value t (gamma s) b))

def launch (j : Masks.Job) (p : DenseOutside.Output) : Option Seed := do
  let (_,d) ← p.prior.batch.bind answer
  let (_,s) ← p.prior.fold.bind answer
  let (_,b) ← p.outside.bind answer
  return seed (DenseMixing.mix j (gamma d)) s b

structure Output where
  words : Words
  prior : DenseOutside.Output
  response : Option Response

def suffix (r : Response) := (r.output.map Packet.words).getD []

def proceed (a : Policy) (j : Masks.Job) (p : DenseOutside.Output) : Call Output :=
  match launch j p with
  | none => DenseJournal.fixed ⟨p.words,p,none⟩
  | some s => nextCall (send s a) fun r =>
      DenseJournal.fixed ⟨p.words ++ suffix r,p,some r⟩

def run (a : Policy) (j : Masks.Job) (v : View) (e : Words) :=
  nextCall (DenseOutside.run j v e) (proceed a j)

variable {a : Policy} {j : Masks.Job} {v : View} {e : Words} {m : Nat}
  {s d b u : Seed} {n k i w : Nat} {H : Oracle}

theorem checked (a : Policy) (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10)
    (leaf : 192 ≤ m+10) : Checked m (run a j v e) := by
  apply DenseJournal.compose (DenseOutside.checked j room leaf)
  intro p
  unfold proceed
  split
  · exact DenseJournal.constant ..
  · exact DenseJournal.compose (DenseSqueeze.checked ..) (fun _ => DenseJournal.constant ..)

theorem all_tables (a : Policy) (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10)
    (leaf : 192 ≤ m+10) :
    let q := run a j v e
    (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked a j room leaf)

theorem halted (a : Policy) (miss : launch j (DenseOutside.run j v e H).value = none) :
    let p := DenseOutside.run j v e H
    run a j v e H = ⟨⟨p.value.words,p.value,none⟩,p.log⟩ := by
  simp only [run,nextCall,proceed,miss,DenseJournal.fixed,List.append_nil]

theorem issued (a : Policy) (hit : launch j (DenseOutside.run j v e H).value = some s) :
    let p := DenseOutside.run j v e H
    let q := send s a H
    run a j v e H =
      ⟨⟨p.value.words ++ suffix q.value,p.value,some q.value⟩,p.log ++ q.log⟩ := by
  simp only [run,nextCall,proceed,hit,DenseJournal.fixed,List.append_nil]

theorem stopped (hit : launch j (DenseOutside.run j v e H).value = some s)
    (miss : answer (DenseContest.search (spec s) a H).value = none) :
    let p := DenseOutside.run j v e H
    let q := run a j v e H
    q.value.words = p.value.words ∧
      q.log = p.log ++ (DenseContest.search (spec s) a H).log := by
  simp [issued a hit,DenseSqueeze.no_return miss,suffix]

theorem sent (hit : launch j (DenseOutside.run j v e H).value = some s)
    (win : answer (DenseContest.search (spec s) a H).value = some (n,d)) :
    let p := DenseOutside.run j v e H
    let q := run a j v e H
    let z := DenseContest.search (spec s) a H
    let pkt := DenseSqueeze.packet H n d
    q.value.words = p.value.words ++ pkt.words ∧
      q.value.response = some ⟨z.value,some pkt⟩ ∧
      q.log = p.log ++ (z.log ++ (DenseSqueeze.expand n d H).log) ∧
      q.log.length = p.log.length + (z.log.length + 31) := by
  obtain ⟨eq,obs,len⟩ := DenseSqueeze.success win
  have size := (DenseSqueeze.exact_draw H n d).2.2.2.2
  simp [issued a hit,eq,obs,suffix,size]

def cap (t : Col) (s : Seed) (H : Oracle) :=
  (DenseBranches.make t (gamma s) H).value

def outside (t : Col) (s : Seed) (H : Oracle) :=
  DenseJournal.search (DenseOutside.work s (cap t s H)) H

theorem recovered {p : DenseProposal.Output} {r : DenseDriver.Result}
    (batch : p.batch.bind answer = some (n,d))
    (fold : p.fold.bind answer = some (k,s))
    (win : answer r = some (i,b)) (xs : Words) (j : Masks.Job) :
    launch j ⟨xs,p,some r⟩ = some (seed (DenseMixing.mix j (gamma d)) s b) := by
  simp only [launch,batch,fold,Option.bind_some,Bind.bind,win,pure]

theorem launched
    (batch : (DenseProposal.produce j v e H).value.batch.bind answer = some (n,d))
    (fold : (DenseProposal.produce j v e H).value.fold.bind answer = some (k,s))
    (win : answer (outside (DenseMixing.mix j (gamma d)) s H).value = some (i,b)) :
    let t := DenseMixing.mix j (gamma d)
    launch j (DenseOutside.run j v e H).value = some (seed t s b) := by
  have eq := congrArg (fun q : DenseJournal.Entry DenseOutside.Output => launch j q.value)
    (DenseOutside.issued batch fold)
  exact eq.trans (recovered batch fold win _ j)

#print axioms checked
#print axioms all_tables
#print axioms halted
#print axioms issued
#print axioms stopped
#print axioms sent
#print axioms recovered
#print axioms launched

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQueryCall
