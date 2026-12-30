import NativeWorkAppDenseFramePath
import NativeWorkAppDenseOccurrence

/-!
Use the proof prefix as the source of the job seed, and absolute
positions as the source of the search and verification records.
Two lanes may contribute passing candidates.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameRecord
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseReceived (Verified Session)
open DensePrefixOnly (recover)
attribute [local irreducible] DenseWhir.commit DenseWhir.gate DenseWhir.front DenseWhir.replay
attribute [local irreducible] DenseWhir.foldOne DenseWhir.quadratic Statement.workSeed Gkr.draw
attribute [local irreducible] DensePrefixOnly.recover DenseWhir.field DenseBatch.gamma
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered DenseWhir.update
open DensePrefixRead (AtCut chunk work absorb)
attribute [local irreducible] DensePrefixRead.work DensePrefixRead.absorb DensePrefixRead.chunk
open DensePrefixFold (batch preFold foldKey)
attribute [local irreducible] DensePrefixFold.batch DensePrefixFold.preFold DensePrefixFold.foldKey
open DensePrefixQuery (outside querySeed)
attribute [local irreducible] DensePrefixQuery.outside DensePrefixQuery.querySeed
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseWhir (Work)
attribute [local irreducible] DenseWhir.recordOK DenseWhir.registered DenseShift.finish
attribute [local irreducible] DenseWhir.begin? DenseWhir.fresh DenseWhir.schedule
attribute [local irreducible] DenseWhir.round DenseWhir.checkedLayer
open DenseFrameSlot (item)
open DenseDispatch (Oracle concrete)
open DenseLinks (rootInput block path)
open Observed (Observation)
open DenseWorkers (Job)
attribute [local irreducible] DenseLinks.path DenseLinks.block DenseFrameSlot.item
attribute [local irreducible] DensePrefixSamples.response DenseShift.sample Statement.advance
open DenseFramePath (request)
open DenseDriver (Fits)
attribute [local irreducible] DenseFramePath.request DenseLinks.reads DenseDriver.Fits
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWorkers.advance
attribute [local irreducible] DenseSixCells.value DenseOccurrence.Bound DenseWhir.finished
local notation "dec6" => Host.Tower.decode
open Observed (Event StartRow)

def nonce (tape : Words) := SuffixWire.nonce (tape[9452]?.getD 0) (tape[9453]?.getD 0)

def Report (v : View) (e tape : Words) (rs : List StartRow) (es : List Event)
    (j : Job) :=
  let seed := List.ofFn (DenseFramePath.pre v e tape)
  rs[4]? = some ⟨seed,21,2,some 8,some 9⟩ ∧
    es[8]? = some (.verification seed (nonce tape) 21) ∧
    es[9]? = some (.search seed 21 j.lengths j.passing (nonce tape)) ∧
    j.lengths.length = 2 ∧ j.passing.length = 2 ∧ some (nonce tape).toNat ∈ j.passing

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}
variable {js : List Job} {st ev : List NC4.Sparse.Byte}

theorem record {j : Job} {rs : List StartRow} {es : List Event}
    (key : j.key = item v e tape) (bound : DenseWorkers.Bound j es 4)
    {r : StartRow} {a b : Event} (row : rs[4]? = some r)
    (left : es[8]? = some a) (right : es[9]? = some b)
    (ok : DenseWhir.recordOK (j.key,r,a,b) 4 = true) :
    Report v e tape rs es j := by
  obtain ⟨_,_,d,n,k,rep⟩ := bound
  have eq := Option.some.inj (right.symm.trans rep)
  subst b
  rw [key,DenseWhir.recordOK,item] at ok
  simp only [decide_eq_true_eq,show ¬ (21:Nat) ≤ 16 by decide,↓reduceIte] at ok
  obtain ⟨rfl,rfl,rfl,rfl,rfl,ln,lp,hit⟩ := ok
  exact ⟨row,left,right,ln,lp,hit⟩

theorem fifth (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    ∃ rs es j, EventWire.checkPair st ev = some (rs,es) ∧
      js[4]? = some j ∧ j.key = item v e tape ∧ Report v e tape rs es j := by
  obtain ⟨_,_,keys,_,rs,es,check,_,_,site⟩ := DenseWorkers.inputs_index plan
  have slot := DenseFrameSlot.fifth h
  rw [← keys,List.getElem?_map,Option.map_eq_some_iff] at slot
  obtain ⟨j,hit,key⟩ := slot
  obtain ⟨bound,_,_,_,r,a,b,ok⟩ := site 4 j hit
  exact ⟨rs,es,j,check,hit,key,record key bound r a b ok⟩
#print axioms record
#print axioms fifth

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameRecord
