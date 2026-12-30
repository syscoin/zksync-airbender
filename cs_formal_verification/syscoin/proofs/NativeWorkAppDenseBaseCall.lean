import NativeWorkAppDenseLanding
import NativeWorkAppDenseRetrieval
import NativeWorkAppDensePruning

/-!
The commitment supplies the initial cap used by the query caller.
The same image supplies every later full branch. A missing packet
or unbalanced height stack retains all observations. No oracle
access occurs when selecting the wire from retained data.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseCall
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Leaves)
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseSqueeze (Packet)
open DenseContest (Policy)
open DenseDepot (Image)
open Blocks.Concrete
open scoped Classical
attribute [local irreducible] DenseQueryCall.run DenseDepot.build DenseWhir.ordered
attribute [local irreducible] DenseBranches.node DenseBranches.forest DenseWhir.digest
local notation "dec6" => Host.Tower.decode
structure Output where
  prior : DenseQueryCall.Output
  payload : Option Words

def transmitted (r : Output) := r.prior.words ++ r.payload.getD []

def append (f : Leaves) (img : Image) (r : DenseQueryCall.Output) : Output :=
  ⟨r,do
    let resp ← r.response
    let p ← resp.output
    DensePruning.emit p.order (p.order.map (DenseRetrieval.get f img)) []⟩

def input (v : View) (img : Image) : View := {v with init := img.cap.take 128}

def run (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) :=
  nextCall (DenseDepot.build f) fun img =>
  nextCall (DenseQueryCall.run a j (input v img) e) fun r =>
    DenseJournal.fixed (append f img r)

variable {f : Leaves} {a : Policy} {j : Masks.Job} {v : View} {e data : Words}
    {m : Nat} {p : Packet} {H : Oracle}

theorem header (v : View) (e : Words) (f : Leaves) (H : Oracle) :
    DenseLookup.header (input v (DenseDepot.build f H).value) e =
      v.tops ++ e ++ (DenseDepot.build f H).value.cap := by
  simp only [input,DenseLookup.header,List.take_of_length_le (DenseDepot.count f H).1.le]

theorem checked (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) :
    Checked m (run f a j v e) := by
  apply DenseJournal.compose (DenseDepot.checked width (by omega))
  intro img
  refine DenseJournal.compose (DenseQueryCall.checked a j ?_ space)
    (fun _ => DenseJournal.constant ..)
  simp only [DenseLookup.header,input,List.length_append,List.length_take]
  omega

theorem all_tables (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) :
    let q := run f a j v e
    (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked width room space a j)

theorem chronology (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    let img := DenseDepot.build f H
    let q := DenseQueryCall.run a j (input v img.value) e H
    let r := run f a j v e H
    r.value.prior = q.value ∧ r.log = img.log ++ q.log ∧
      r.log.length = 33554416 + q.log.length := by
  simp only [run,nextCall,DenseJournal.fixed,append,List.append_nil,List.length_append,
    (DenseDepot.count f H).2,and_self]

theorem missing (f : Leaves) (img : Image) (r : DenseQueryCall.Output)
    (halt : r.response.bind DenseSqueeze.Response.output = none) :
    transmitted (append f img r) = r.words := by
  cases h : r.response with
  | none => simp [transmitted,append,h]
  | some z =>
    rw [h,Option.bind_some] at halt
    simp [transmitted,append,h,halt]

theorem wire {r : DenseQueryCall.Output}
    (sent : r.response.bind DenseSqueeze.Response.output = some p)
    (ok : DenseShipment.assemble (DenseDepot.build f concrete).value.cap p.order
      (p.order.map (DenseSupply.branch f)) {} = some data) :
    let issued := append f (DenseDepot.build f concrete).value r
    issued.payload = some data ∧ transmitted issued = r.words ++ data := by
  have eq : DensePruning.emit p.order (p.order.map (DenseSupply.branch f)) [] = some data :=
    DensePruning.match_wire ok
  simp only [append,transmitted,Bind.bind,← Option.bind_assoc,sent,Option.bind_some,
    DenseRetrieval.supplied,eq,Option.getD_some,and_self]

#print axioms header
#print axioms checked
#print axioms all_tables
#print axioms chronology
#print axioms missing
#print axioms wire

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseCall
