import NativeWorkAppDensePriorPaths

/-!
Stop the modeled query caller immediately before its last fresh
read. Retain aborts and all worker results. Factor the original call,
including its complete ordered journal, on every ordinary table.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCheckpoint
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
open DenseDispatch (Oracle)
open DenseContest (Policy)
open DenseBaseCall (input)
open DenseDriver (Result)
attribute [local irreducible] DenseOutside.run DenseContest.search DenseQueryCall.launch
attribute [local irreducible] DenseCascade.draw DenseHarvest.answer DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
inductive State where
  | halt (result : DenseQueryCall.Output)
  | ready (prev : DenseOutside.Output) (worker : Result) (nonce : Nat) (raw : Words) (last : Seed)

def stop (p : DenseOutside.Output) (w : Result) : Call State :=
  match DenseHarvest.answer w with
  | none => DenseJournal.fixed (.halt ⟨p.words,p,some ⟨w,none⟩⟩)
  | some (n,d) => nextCall (DenseCascade.draw d 31) fun q =>
      DenseJournal.fixed (.ready p w n q.1 q.2)

def prepare (a : Policy) (j : Masks.Job) (p : DenseOutside.Output) : Call State :=
  match DenseQueryCall.launch j p with
  | none => DenseJournal.fixed (.halt ⟨p.words,p,none⟩)
  | some s => nextCall (DenseContest.search (DenseRace.spec s) a) (stop p)

def packet (p : DenseOutside.Output) (w : Result) (n : Nat) (raw : Words) (last d : Seed) :
    DenseQueryCall.Output :=
  let pkt : DenseSqueeze.Packet := ⟨n,raw,last,d⟩
  ⟨p.words ++ pkt.words,p,some ⟨w,some pkt⟩⟩

def close : State → Call DenseQueryCall.Output
  | .halt r => DenseJournal.fixed r
  | .ready p w n raw last => nextCall (DenseJournal.read (List.ofFn last)) fun d =>
      DenseJournal.fixed (packet p w n raw last d)

def query (a : Policy) (j : Masks.Job) (v : View) (e : Words) :=
  nextCall (DenseOutside.run j v e) (prepare a j)

variable {a : Policy} {j : Masks.Job} {v : View} {e : Words} {m : Nat}

theorem checked (a : Policy) (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10)
    (space : 192 ≤ m+10) : Checked m (query a j v e) := by
  apply DenseJournal.compose (DenseOutside.checked j room space)
  intro p
  unfold prepare
  split
  · exact DenseJournal.constant ..
  · apply DenseJournal.compose (DenseContest.checked ..)
    intro w
    unfold stop
    split
    · exact DenseJournal.constant ..
    · exact DenseJournal.compose (DenseCascade.drawn ..) (fun _ => DenseJournal.constant ..)

theorem proceed (a : Policy) (j : Masks.Job) (p : DenseOutside.Output) :
    nextCall (prepare a j p) close = DenseQueryCall.proceed a j p := by
  funext H
  unfold prepare DenseQueryCall.proceed
  cases DenseQueryCall.launch j p with
  | none => rfl
  | some s =>
    cases ret : DenseHarvest.answer (DenseContest.search (DenseRace.spec s) a H).value with
    | none =>
      simp only [nextCall,DenseSqueeze.send,DenseSqueeze.after,stop,ret,DenseJournal.fixed,
        close,DenseQueryCall.suffix,Option.map_none,Option.getD_none,List.append_nil]
    | some nd =>
      obtain ⟨n,d⟩ := nd
      simp only [nextCall,DenseSqueeze.send,DenseSqueeze.after,stop,ret,DenseJournal.fixed,
        close,DenseQueryCall.suffix,DenseSqueeze.expand,packet,Option.map_some,Option.getD_some,
        List.append_nil,List.append_assoc]

theorem resume (a : Policy) (j : Masks.Job) (v : View) (e : Words) :
    nextCall (query a j v e) close = DenseQueryCall.run a j v e := by
  funext H
  have eq := congrFun (proceed a j (DenseOutside.run j v e H).value) H
  unfold DenseQueryCall.run
  simp only [nextCall,query,← eq,List.append_assoc]

#print axioms checked
#print axioms proceed
#print axioms resume

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCheckpoint
