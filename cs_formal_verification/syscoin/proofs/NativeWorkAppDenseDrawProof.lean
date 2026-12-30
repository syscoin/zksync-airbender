import NativeWorkAppDenseDrawLedger

/-!
Resolve the mixed prefix against a worker-value pass and a clock pass
over the same bytes. These passes may use different chunk boundaries.
The conclusion separates the projection of recorded calls from the
additional hypothesis that a public policy actually selects them.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawProof
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDrawOrder (Advances before stamp)
open DenseDrawReceipt (tick)
open DenseDrawClock (checked expand)
open DenseWorkers (Job)
open DensePrior (Log)
open DenseDrawLedger (ten)
attribute [local irreducible] DenseMix.boot DenseMix.run DenseWhir.replay
variable {v : View} {e ref tape calls reads actions ws : Words} {f : DenseWhir.Fold}
variable {bs st ev : List NC4.Sparse.Byte} {c : DenseDrawClock.Clock} {ts : List Nat}
variable {s r : ObservationWire.Stream} {ds : Advances} {js : List Job} {u : DenseWorkers.State}
variable {os : List Observation} {pre post : List DenseMixTrace.Row} {j : Job}

theorem couple
    (stream : DenseDrawClock.Trace bs s c) (eof : ObservationWire.finish s = true)
    (ok : checked c s.count = some ts)
    (values : DenseWorkers.Segments js bs r u) (last : ObservationWire.finish r = true)
    (done : DenseWorkers.done u r.count = true) :
    ∃ os, ObservationWire.decode bs = some os ∧
      checked (os.foldl DenseDrawClock.step {}) s.count = some ts ∧
      os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u ∧
      os.length = s.count ∧ os.length = r.count ∧
      u.issued = (DenseWorkers.tickets 0 os).length ∧
      ((DenseWorkers.tickets 0 os).map Prod.fst).Perm (os.flatMap DenseWorkers.finishedAt) ∧
      (os.flatMap DenseWorkers.finishedAt).Nodup := by
  obtain ⟨os,reach,rfl⟩ := DenseDrawClock.trace stream
  have dec := (ObservationWire.finish_iff reach).mp eof
  obtain ⟨ys,wire,steps,time,issued,_,paid,distinct⟩ := DenseWorkers.exact_stream values last done
  cases Option.some.inj (dec.symm.trans wire)
  exact ⟨_,wire,ok,steps,(DenseDrawClock.position ok).1,
    time.symm.trans (DenseWorkers.closed done).2.2.2.1,issued,paid,distinct⟩

structure Bound (js : List Job) (ts : List Nat) (os : List Observation) (ds : Advances)
    (pre post : List DenseMixTrace.Row) (j : Job) : Prop where
  mix : DenseDrawOrder.decode os ds = some (pre ++ post)
  fifth : DenseMixCut.Fifth js pre j
  workerTime : tick ts 8 = (pre.flatMap DenseMixTrace.events).length
  mixedTime : pre.length = tick ts 8 + 24
  digest : ∃ tail, post = .worker (.digest 8 j.digest) :: .worker (.event 9) :: tail
  inputs : stamp 0 pre = ds.take 24
  earlier : ∀ (prior : Log) k, (ten (prior ++ pre.flatMap (DenseMixTrace.bill js))).count k =
      (ten prior).count k + ((js.take 4).map DenseCharges.chosen).count k

theorem resolve {n count : Nat}
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (done : DenseWorkers.done u count = true) (rd : DenseDrawWire.read 77 ws = some ds)
    (clk : DenseDrawWire.offsets 77 ws = expand ts) :
    ∃ pre post j, Bound js ts os ds pre post j := by
  have eq := (DenseDrawWire.ticks rd).symm.trans clk
  obtain ⟨rows,⟨evs,frame⟩,_⟩ := DenseDrawWeave.uniqueStream ok eq
  rw [← evs] at steps
  obtain ⟨pre,post,j,rfl,cut,_,later⟩ := DenseMixCut.extract plan steps done
  have mix := (DenseDrawOrder.corresponds ..).mpr ⟨evs,frame⟩
  obtain ⟨time,_,digest⟩ := DenseDrawJoin.immediate ok mix eq cut later
  obtain ⟨inputs,len⟩ := DenseDrawJoin.visible ok mix eq cut
  exact ⟨pre,post,j,mix,cut,time,len,digest,inputs,fun prior k =>
    DenseDrawLedger.occurrence prior k cut (DenseDrawLedger.sizes rd ok mix eq cut)⟩


theorem combined
    (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (stream : DenseDrawClock.Trace bs s c) (eof : ObservationWire.finish s = true)
    (ok : checked c s.count = some ts)
    (values : DenseWorkers.Segments js bs r u) (last : ObservationWire.finish r = true)
    (done : DenseWorkers.done u r.count = true)
    (acc : DenseDrawWire.demand f tape ws = some ds)
    (clk : DenseDrawWire.offsets 77 ws = expand ts) :
    ∃ os pre post j l h g p seed,
      ObservationWire.decode bs = some os ∧ os.length = s.count ∧ os.length = r.count ∧
      u.issued = (DenseWorkers.tickets 0 os).length ∧
      ((DenseWorkers.tickets 0 os).map Prod.fst).Perm (os.flatMap DenseWorkers.finishedAt) ∧
      (os.flatMap DenseWorkers.finishedAt).Nodup ∧
      Bound js ts os ds pre post j ∧
      DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      (stamp 0 pre).map Prod.snd =
        DenseDrawPlan.stage (DenseGates.header v e l h) tape concrete ∧
      ∀ {m fuel : Nat} (policy : DenseMix.Policy m),
        DenseMixTrace.posted policy js pre DenseMix.boot → tick ts 8 + 24 ≤ fuel →
        let y := DenseMix.run policy fuel DenseMix.boot concrete
        y.value.records = pre.flatMap DenseMixTrace.events ∧
        ten y.log = (js.take 4).map DenseCharges.chosen ∧
        DenseEightKeys.keys y.log = DenseDrawPlan.stage (DenseGates.header v e l h) tape concrete ∧
        (y.log.filterMap DenseCharges.shortKey).length = (DenseWorkers.tickets 0 y.value.records).length := by
  obtain ⟨os,dec,clock,steps,cnt,other,issued,paid,distinct⟩ := couple stream eof ok values last done
  have rd := (DenseDrawWire.accepted acc).1
  have eq := (DenseDrawWire.ticks rd).symm.trans clk
  obtain ⟨pre,post,j,bound⟩ := resolve plan clock steps done rd clk
  obtain ⟨l,h,g,p,seed,start,keys,_⟩ := DenseDrawReceipt.prefixKeys rep acc clock clk
  rw [DenseDrawReceipt.earlier clock eq] at keys
  refine ⟨os,pre,post,j,l,h,g,p,seed,dec,cnt,other,issued,paid,distinct,bound,start,
    by rw [bound.inputs,keys],?_⟩
  intro m fuel policy fit cap
  obtain ⟨evs,full,addresses,counts⟩ :=
    DenseDrawLedger.stopped rd clock bound.mix eq bound.fifth fit cap
  exact ⟨evs,full,addresses.trans keys,counts⟩

#print axioms couple
#print axioms resolve
#print axioms combined

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawProof
