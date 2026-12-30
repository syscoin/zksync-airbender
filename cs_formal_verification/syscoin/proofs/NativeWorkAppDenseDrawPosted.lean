import NativeWorkAppDenseDrawBoot

/-!
Remove the lookup and regular block from the posting obligation.
Only the first launch consults the job list. The regular choices are
reconstructed from the public digest and the successive replies.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPosted

open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job)
open DenseDispatch (concrete Oracle)
open DenseDriver (Controller Cursor Choice Node)
open DenseMix (Frame Policy Instruction)
open DenseLookup (initial root)
open DenseDrawPolicy (signals replies trigger push)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete
attribute [local irreducible] DenseCascade.program DenseAbsorbs.plan DenseMix.run

def firstWorkerPart (s : Seed) : List DenseMixTrace.Row :=
  (DenseDrawBoot.after s concrete).records.map DenseMixTrace.Row.worker

def regularRows (s : Seed) (tape : Words) : List DenseMixTrace.Row :=
  (DenseDrawBoot.keys s tape concrete).map DenseMixTrace.Row.regular

def handoff (s : Seed) (tape : Words) (H : Oracle) : Frame :=
  (DenseDrawBoot.keys s tape H).foldl (push H) (DenseDrawBoot.after s H)

theorem launch_iff (js : List Job) (s : Seed) :
    some (Choice.launch (initial s)) =
      DenseControl.erase (js.map DenseDispatch.input) (.start 0) ↔
    js.head?.map DenseDispatch.input = some (initial s) := by
  cases js with
  | nil => simp [DenseControl.erase]
  | cons j js =>
    change some (Choice.launch (initial s)) = some (Choice.launch (DenseDispatch.input j)) ↔
      some (DenseDispatch.input j) = some (initial s)
    exact ⟨fun h => congrArg some (Choice.launch.inj (Option.some.inj h)).symm,
      fun h => congrArg (fun c => some (Choice.launch c)) (Option.some.inj h).symm⟩

section
variable {m : Nat} {p : Policy m} {js : List Job} {tail : List DenseMixTrace.Row}
variable {f : Frame} {o : Observation} {c : Cursor} {a : Choice} {node : Node}

theorem worker_iff (ready : DenseDriver.next c a = some node)
    (atCursor : f.cursor = c) (cmd : p f.history = .worker a) :
    DenseMixTrace.posted p js (.worker o :: tail) f ↔
      some a = DenseControl.erase (js.map DenseDispatch.input) o ∧
      DenseMixTrace.posted p js tail (DenseDrawBoot.continueWith concrete f node) := by
  have one := DenseSerial.step concrete (ctl := fun _ => some a)
    (pre := []) (cmd := a) rfl ready 0
  have moved : (DenseMix.advance f (.worker a : Instruction m) concrete).value =
      DenseDrawBoot.continueWith concrete f node := by
    change DenseMix.worker f (DenseDriver.run concrete (fun _ => some a) (0+1) f.cursor []) = _
    rw [atCursor,one,DenseDriver.run]
    rfl
  rw [DenseMixTrace.posted,cmd,moved,DenseMixTrace.requests]

theorem worker_ok (ready : DenseDriver.next c a = some node)
    (atCursor : f.cursor = c) (cmd : p f.history = .worker a)
    (fit : some a = DenseControl.erase (js.map DenseDispatch.input) o) :
    DenseMixTrace.posted p js (.worker o :: tail) f ↔
      DenseMixTrace.posted p js tail (DenseDrawBoot.continueWith concrete f node) :=
  (worker_iff (js := js) (tail := tail) (o := o) (p := p) (f := f)
    ready atCursor cmd).trans (and_iff_right fit)

end

theorem six (m : Nat) (s : Seed) (tape : Words) (later : Controller)
    (js : List Job) (tail : List DenseMixTrace.Row) :
    DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js (firstWorkerPart s ++ tail) DenseMix.boot ↔
      js.head?.map DenseDispatch.input = some (initial s) ∧
      DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js tail (DenseDrawBoot.after s concrete) := by
  have bits : (initial s).bits ≤ 16 := by change 0 ≤ 16; decide
  have room : 0 < NativeWorkSchedule.limit := by decide
  let w := concrete (root s) 0
  let d := List.ofFn (concrete (root s))
  change DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js
    (.worker (.start 0) ::
     .worker (.work (.probe 0 (DenseSerial.packet (initial s) 0 w))) ::
     .worker (.work (.complete 1)) :: .worker (.event 0) ::
     .worker (.digest 0 d) :: .worker (.event 1) :: tail) DenseMix.boot ↔ _
  refine Iff.trans (worker_iff (DenseSerial.launch bits 0 0) ?_ ?_) ?_
  · rfl
  · rfl
  refine and_congr (launch_iff js s) ?_
  refine Iff.trans (worker_ok (DenseSerial.reserve bits room 0 1) ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  refine Iff.trans (worker_ok (DenseDrawBoot.deliver s w) ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  refine Iff.trans (worker_ok (DenseSerial.join room (initial s) 0 3) ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  have verify : DenseDriver.next ⟨4,0,.verify (DenseDrawBoot.report s)⟩ .digest =
      some (.verify (root s) (DenseDriver.digest ⟨4,0,.verify (DenseDrawBoot.report s)⟩ (DenseDrawBoot.report s))) := rfl
  refine Iff.trans (worker_ok verify ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  have pub : DenseDriver.next ⟨5,0,.publish (DenseDrawBoot.report s) d⟩ .report =
      some (.skip ⟨⟨6,1,.idle⟩,.report (DenseDrawBoot.report s),.event 1⟩) := rfl
  simp only [DenseDrawBoot.continueWith,Node.run,DenseDrawBoot.digest]
  refine Iff.trans (worker_ok pub ?_ ?_ ?_) ?_ <;> rfl

theorem public_boot (s : Seed) (H : Oracle) :
    signals (DenseDrawBoot.after s H).history =
      [.report (DenseDrawBoot.report s), .digest (List.ofFn (H (root s))), .join 0,
       .worker (.complete 1 0 true), .worker (.issue 0 0), .launch (initial s)] ∧
    trigger (signals (DenseDrawBoot.after s H).history) = some (List.ofFn (H (root s))) ∧
    replies (DenseDrawBoot.after s H).history = [] :=
  ⟨rfl,rfl,rfl⟩

theorem projection (s : Seed) (tape : Words) (H : Oracle) :
    (DenseDrawBoot.keys s tape H).length = 24 ∧
    signals (handoff s tape H).history = signals (DenseDrawBoot.after s H).history ∧
    replies (handoff s tape H).history = DenseDrawTree.answers H (DenseDrawBoot.keys s tape H) ∧
    (handoff s tape H).cursor = ⟨6,1,.idle⟩ ∧
    (handoff s tape H).records = (DenseDrawBoot.after s H).records ∧
    (handoff s tape H).live = true := by
  obtain ⟨sig,ds,cur,recEq,live⟩ := DenseDrawPolicy.pushAll H (DenseDrawBoot.after s H) (DenseDrawBoot.keys s tape H)
  rw [(public_boot s H).2.2,List.nil_append] at ds
  exact ⟨DenseDrawTree.fixed_reply H tape (List.ofFn (H (root s))) List.length_ofFn,
    sig,ds,cur,recEq,live⟩

theorem run_thirty (m : Nat) (s : Seed) (tape : Words) (later : Controller) (H : Oracle) :
    (DenseMix.run (DenseDrawBoot.caller m s tape later) 30 DenseMix.boot H).value = handoff s tape H := by
  have run := DenseDrawPolicy.prefixExecution m (DenseDrawBoot.controller s later) H
    (f := DenseDrawBoot.after s H) (tape := tape) (first := List.ofFn (H (root s)))
    (public_boot s H).2.1 rfl [] (DenseDrawBoot.keys s tape H) []
    (by simp only [DenseDrawBoot.keys,List.nil_append,List.append_nil]) rfl
  rw [(projection s tape H).1] at run
  exact (congrArg DenseJournal.Entry.value (DenseDrawBoot.boot m 24 s tape later H)).trans
    (congrArg DenseJournal.Entry.value run)

theorem regular_iff (m : Nat) (s : Seed) (tape : Words) (later : Controller)
    (js : List Job) (rest : List DenseMixTrace.Row) :
    DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js (regularRows s tape ++ rest) (DenseDrawBoot.after s concrete) ↔
      DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js rest (handoff s tape concrete) :=
  DenseDrawPolicy.append (js := js) (tail := rest) (f := DenseDrawBoot.after s concrete)
    (tape := tape) (first := List.ofFn (concrete (root s))) m (DenseDrawBoot.controller s later)
    (public_boot s concrete).2.1 [] (DenseDrawBoot.keys s tape concrete) rfl (public_boot s concrete).2.2

theorem posted_exact (m : Nat) (s : Seed) (tape : Words) (later : Controller)
    (js : List Job) (rest : List DenseMixTrace.Row) :
    DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js
      (firstWorkerPart s ++ (regularRows s tape ++ rest)) DenseMix.boot ↔
    js.head?.map DenseDispatch.input = some (initial s) ∧
      DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js rest (handoff s tape concrete) :=
  (six m s tape later js (regularRows s tape ++ rest)).trans
    (and_congr Iff.rfl (regular_iff m s tape later js rest))

theorem posted_iff (m : Nat) (s : Seed) (tape : Words) (later : Controller)
    {js : List Job} {j : Job} (head : js.head? = some j)
    (cfg : DenseDispatch.input j = initial s) (rest : List DenseMixTrace.Row) :
    DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js
      ((firstWorkerPart s ++ regularRows s tape) ++ rest) DenseMix.boot ↔
    DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js rest
      (DenseMix.run (DenseDrawBoot.caller m s tape later) 30 DenseMix.boot concrete).value := by
  rw [List.append_assoc,posted_exact,run_thirty]
  exact and_iff_right (by rw [head,Option.map_some,cfg])

theorem posted_thirty (m : Nat) (s : Seed) (tape : Words) (later : Controller)
    {js : List Job} (head : js.head?.map DenseDispatch.input = some (initial s)) :
    DenseMixTrace.posted (DenseDrawBoot.caller m s tape later) js (firstWorkerPart s ++ regularRows s tape) DenseMix.boot := by
  simpa only [List.append_nil] using
    (posted_exact m s tape later js []).mpr ⟨head,True.intro⟩

open DenseDrawOrder (stamp Advances)

theorem row_projection (s : Seed) (tape : Words) (rest : List DenseMixTrace.Row) :
    let xs := firstWorkerPart s ++ (regularRows s tape ++ rest)
    xs.flatMap DenseMixTrace.events =
      (DenseDrawBoot.after s concrete).records ++ rest.flatMap DenseMixTrace.events ∧
    stamp 0 xs = (DenseDrawBoot.keys s tape concrete).map (fun k => (6,k)) ++ stamp 6 rest := by
  intro xs
  have reg (ks : List Words) :
      (ks.map DenseMixTrace.Row.regular ++ rest).flatMap DenseMixTrace.events =
        rest.flatMap DenseMixTrace.events ∧
      stamp 6 (ks.map DenseMixTrace.Row.regular ++ rest) = ks.map (fun k => (6,k)) ++ stamp 6 rest := by
    induction ks with
    | nil => exact ⟨rfl,rfl⟩
    | cons k ks ih =>
      exact ⟨ih.1,congrArg (fun ds : Advances => (6,k) :: ds) ih.2⟩
  obtain ⟨ev,st⟩ := DenseDrawWeave.precede 0 (DenseDrawBoot.after s concrete).records
    (regularRows s tape ++ rest)
  obtain ⟨ev',st'⟩ := reg (DenseDrawBoot.keys s tape concrete)
  exact ⟨ev.trans (congrArg (fun ys => (DenseDrawBoot.after s concrete).records ++ ys) ev'),
    st.trans st'⟩

theorem of_projections (s : Seed) (tape : Words) (pre rest : List DenseMixTrace.Row)
    (ev : pre.flatMap DenseMixTrace.events =
      (DenseDrawBoot.after s concrete).records ++ rest.flatMap DenseMixTrace.events)
    (st : stamp 0 pre = (DenseDrawBoot.keys s tape concrete).map (fun k => (6,k)) ++ stamp 6 rest) :
    pre = firstWorkerPart s ++ (regularRows s tape ++ rest) := by
  obtain ⟨a,b⟩ := row_projection s tape rest
  exact DenseDrawOrder.unique (ev.trans a.symm) (st.trans b.symm)

open DenseDrawReceipt (tick)
open DenseDrawClock (checked expand)
open DenseDrawLedger (ten)
attribute [local irreducible] DenseWhir.replay

variable {v : View} {e ref tape calls reads actions ws : Words} {f : DenseWhir.Fold}
variable {bs st ev : List NC4.Sparse.Byte} {c : DenseDrawClock.Clock} {ts : List Nat}
variable {s r : ObservationWire.Stream} {ds : Advances} {js : List Job} {u : DenseWorkers.State}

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
      DenseDrawProof.Bound js ts os ds pre post j ∧
      DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      (stamp 0 pre).map Prod.snd =
        DenseDrawPlan.stage (DenseGates.header v e l h) tape concrete ∧
      ∀ {m fuel : Nat} (s₀ : Seed) (later : Controller) (rest : List DenseMixTrace.Row),
        js.head?.map DenseDispatch.input = some (initial s₀) →
        pre = firstWorkerPart s₀ ++ (regularRows s₀ tape ++ rest) →
        DenseMixTrace.posted (DenseDrawBoot.caller m s₀ tape later) js rest (handoff s₀ tape concrete) →
        tick ts 8 + 24 ≤ fuel →
        let y := DenseMix.run (DenseDrawBoot.caller m s₀ tape later) fuel DenseMix.boot concrete
        y.value.records = pre.flatMap DenseMixTrace.events ∧
        ten y.log = (js.take 4).map DenseCharges.chosen ∧
        DenseEightKeys.keys y.log = DenseDrawPlan.stage (DenseGates.header v e l h) tape concrete ∧
        (y.log.filterMap DenseCharges.shortKey).length =
          (DenseWorkers.tickets 0 y.value.records).length := by
  obtain ⟨os,pre,post,j,l,h,g,p,seed,dec,cnt,other,issued,paid,distinct,bound,start,ks,result⟩ :=
    DenseDrawProof.combined rep plan stream eof ok values last done acc clk
  refine ⟨os,pre,post,j,l,h,g,p,seed,dec,cnt,other,issued,paid,distinct,bound,start,ks,?_⟩
  intro m fuel s₀ later rest head shape suffix cap
  have fit : DenseMixTrace.posted (DenseDrawBoot.caller m s₀ tape later) js pre DenseMix.boot := by
    rw [shape]
    exact (posted_exact m s₀ tape later js rest).mpr ⟨head,suffix⟩
  exact result (fuel := fuel) (DenseDrawBoot.caller m s₀ tape later) fit cap

#print axioms launch_iff
#print axioms worker_iff
#print axioms worker_ok
#print axioms six
#print axioms public_boot
#print axioms projection
#print axioms run_thirty
#print axioms regular_iff
#print axioms posted_exact
#print axioms posted_iff
#print axioms posted_thirty
#print axioms row_projection
#print axioms of_projections
#print axioms combined

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPosted
