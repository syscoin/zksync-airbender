import NativeWorkStageBinding
import NativeWorkReleaseStream

/-!
FF09 cf8e626 with the R4 checked readers. Recover the first main stage
(generated index 3) for any Unified machine in the NC4 report. Recompute
the batch and all compression layers from the retained prefix. The
positioned reader is built from pre-reply coefficient reads. Its caller
does not provide a layer, offset, expanded message, frame or checkWire
result. The historical report and a registered release remain distinct.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrOrigin
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Counted (Partition Call words explicit_stream)
open NC4.Sidecar (Word Words Event Walk stream run_complete)
open StageBinding (Cut config)
open Statement (iterations Main CompleteSlice Totals)
open V33.NativeRoute.Finalized.Submission (splitAtCall generated_selection)
open V33.NativeRoute.Settlement (cache)
open NativeMemoryTrials (Draw)
open FreshTrials (Reply)
open scoped Classical

abbrev Columns := Nat → List Bool → Syscoin.BabyBear6.E39610A6.L

/-- The caller specifies the number of retained words after the header
for previous Unified machines. It is zero for the first machine.
The reader consumes the explicit batch and the variable-size compression
walk. It obtains the remaining suffix from the interpreter. -/
structure Entry where
  header : Words
  batch : Batch
  compressed : Gkr.Segment
  offset : Nat
  rest : Words

def enter (prior : Nat) (tape : Words) : Option Entry := do
  let hdr := tape.take 271
  let b ← NC4.Sidecar.run V33.Pinned.Anchors.fastTables false
    (start Blake.hashes hdr NC4.Sidecar.Plan.done) (tape.drop (271 + prior))
  let a ← NC4.Sidecar.run V33.Pinned.Anchors.fastTables false
    (Gkr.compression Blake.hashes (b.answer.nextSeed Blake.hashes hdr)
      b.answer.evals NC4.Sidecar.Plan.done) b.rest
  return ⟨hdr,b.answer,a.answer,271 + prior + b.retained.length + a.retained.length,a.rest⟩

variable {hdr : Words} {b : Batch} {first : Gkr.Segment} {comp : List Event}

def lead (header : Words) (previous : List Event) (batch : Batch) (compression : List Event) :=
  header.map Event.explicit ++ previous ++ batch.reads.map Event.explicit ++ compression

/-- No word after compression is required to recover the entry layer. -/
theorem enter_prefix (hlen : hdr.length = 271) (shape : b.shape)
    (work : (b.powSeed Blake.hashes hdr 0).toNat ≤ 134217727)
    (walk : Walk cache (Gkr.compression Blake.hashes (b.nextSeed Blake.hashes hdr)
      b.evals NC4.Sidecar.Plan.done) comp first) (previous : List Event) (suffix : Words) :
    let pre := stream false (lead hdr previous b comp)
    enter (stream false previous).length (pre ++ suffix) =
      some ⟨hdr,b,first,pre.length,suffix⟩ := by
  have ok : b.powOK Blake.hashes hdr = true := decide_eq_true work
  have startW : Walk cache (start Blake.hashes hdr NC4.Sidecar.Plan.done)
      (b.reads.map Event.explicit) b :=
    start_iff.mpr ⟨b,[],shape,ok,(List.append_nil _).symm,.done _⟩
  have init := run_complete startW false (stream false comp ++ suffix)
  rw [explicit_stream] at init
  have endW := run_complete walk false suffix
  have tape : stream false (lead hdr previous b comp) =
      hdr ++ stream false previous ++ b.reads ++ stream false comp := by
    simp only [lead,stream_cat,explicit_stream]
  dsimp only
  rw [tape,enter,V33.Pinned.Anchors.fast_eq]
  have drop : (hdr ++ stream false previous ++ b.reads ++ stream false comp ++ suffix).drop
      (271 + (stream false previous).length) = b.reads ++ (stream false comp ++ suffix) := by
    rw [← hlen,← List.length_append,List.append_assoc (hdr ++ _ ++ _),
      List.append_assoc (hdr ++ _),List.drop_left]
  have take : (hdr ++ stream false previous ++ b.reads ++ stream false comp ++ suffix).take 271 =
      hdr := by
    simp only [List.append_assoc,List.take_left' hlen]
  simp only [drop,take,init,Bind.bind,Option.bind,endW,pure,Option.some.injEq,
    List.length_append,hlen]
  have reads : (NC4.Sidecar.Receipt.mk b (b.reads.map Event.explicit)
      (stream false comp ++ suffix)).retained = b.reads := explicit_stream false _
  rw [reads]
  rfl

/-- A machine position recovered from the checked common replay. The
transcript before this cut includes all earlier calls, including their
omissions. No registered digest is required for this extraction. -/
structure Site (events : List Event) (prior : Nat) where
  header : Words
  batch : Batch
  previous : List Event
  compression : List Event
  result : Gkr.Segment
  cut : Cut cache Blake.hashes (Gkr.Generated.derive header batch) (config 0) events
  headSize : header.length = 271
  prev : (stream false previous).length = prior
  shape : batch.shape
  work : (batch.powSeed Blake.hashes header 0).toNat ≤ 134217727
  reductions : Walk cache (Gkr.compression Blake.hashes (batch.nextSeed Blake.hashes header)
    batch.evals NC4.Sidecar.Plan.done) compression result
  expanded : (stream true compression).length = 8880
  startAt : cut.pre = lead header previous batch compression
  layer : cut.s = result.layer
  continuation : ∃ portion stop final, cut.rest = portion ++ stop ∧
    Gkr.Generated.Chain cache Blake.hashes (Gkr.Generated.derive header batch)
      (Gkr.stages.drop 1) cut.post portion final

variable {wire : V33.Guest.Buf} {files : ReleaseStream.Files} {d : ReleaseStream.Report}

/-- Recover every Unified machine in the report, retaining both the
absolute compact cursor and the corresponding expanded position. -/
theorem sites (ok : ReleaseStream.check wire files = some d) :
    ∃ (sl : CompleteSlice) (us : List (Call Main)) (bs : List (Call Totals)),
      Partition cache iterations sl us bs ∧ d.tr.events = sl.events ∧ 0 < us.length ∧
      ∀ j : Fin us.length,
        ∃ x : Site d.tr.events (words false (us.take j.val)).length,
          x.header = d.a.stream.take 271 ∧
          (stream true x.cut.pre).length = 271 + (words true (us.take j.val)).length +
            1348 + 8880 := by
  obtain ⟨sl,us,bs,_,part,ev,hdrEq,hdrLen,_⟩ := ReleaseStream.inherited ok
  refine ⟨sl,us,bs,part,ev,?_,?_⟩
  · rw [part.machineCount]
    exact (localCounts part.matched.headOK).1
  intro j
  obtain ⟨_,verified,_⟩ := Gkr.Generated.accepted_one
    (v:=Delegation.Complete.join Statement.fixed) (trace:=d.tr)
    generated_selection.1 part ev (splitAtCall us j)
  obtain ⟨batch,front,w,tail,_,_,_,_,_,_,_,_,_,_,read,_,_,_,res,_⟩ := verified
  obtain ⟨compression,portion,after,initial,_,split,red,seq,_,_,_,_,_,size,_⟩ := res.chain
  let left := (us.take j.val).flatMap Call.events
  let right := (us.drop (j.val+1)).flatMap Call.events
  let pre := lead sl.h left batch compression
  let stop := after ++ w ++ tail ++ right ++ [Event.explicit sl.b] ++
    sl.bWalk ++ sl.last.map Event.explicit
  have whole : d.tr.events = pre ++ (portion ++ stop) := by
    have e := congrArg (List.flatMap Call.events) (splitAtCall us j)
    rw [List.flatMap_append,List.flatMap_cons,read.reads,split] at e
    rw [ev,Slice.events,← part.machineEvents,e]
    simp only [pre,lead,left,stop,right,List.append_assoc]
  have width : (stream true pre).length =
      271 + (words true (us.take j.val)).length + 1348 + 8880 := by
    unfold pre lead
    rw [stream_cat,stream_cat,stream_cat,List.length_append,List.length_append,
      List.length_append,explicit_stream,explicit_stream,hdrLen,read_length read.shape,size]
    rfl
  unfold Gkr.stages at seq
  cases seq with
  | @step _ _ front m xs ys post _ rest final gate more =>
    have recEq : d.tr.events =
        pre ++ (front ++ ((xs ++ ys).map Event.explicit ++ (rest ++ stop))) := by
      rw [whole]
      simp only [List.append_assoc]
    exact ⟨⟨sl.h,batch,left,compression,initial,
      ⟨initial.layer,front,m,xs,ys,post,pre,rest ++ stop,recEq,gate⟩,
      hdrLen,rfl,read.shape,read.work,red,size,rfl,rfl,⟨rest,stop,final,rfl,more⟩⟩,hdrEq,width⟩

variable {es : List Event} {prior : Nat}

def Site.pre (x : Site es prior) := stream false x.cut.pre

theorem recover (x : Site es prior) (suffix : Words) :
    enter prior (x.pre ++ suffix) =
      some ⟨x.header,x.batch,x.result,x.pre.length,suffix⟩ := by
  have e := enter_prefix x.headSize x.shape x.work x.reductions x.previous suffix
  rw [x.prev] at e
  unfold Site.pre
  rw [x.startAt]
  exact e

theorem cursor (x : Site es prior) :
    x.pre.length = 271 + prior + 1348 + (stream false x.compression).length := by
  unfold Site.pre
  rw [x.startAt,lead,stream_cat,stream_cat,stream_cat,List.length_append,
    List.length_append,List.length_append,explicit_stream,explicit_stream,
    x.headSize,x.prev,read_length x.shape]

/-- The last 960 batch words are the 160 Ext6 evaluations
consumed by initial. The two words immediately before them form the nonce. -/
theorem batch_slice (x : Site es prior) :
    (x.pre.drop (271 + prior + 386)).take 2 = x.batch.nonce ∧
    (x.pre.drop (271 + prior + 388)).take 960 = x.batch.evals ∧
    x.result.calls.length = 270 ∧
    x.pre.length = 271 + prior + 1348 + Gkr.expense x.result.calls + 2400 := by
  have len : x.batch.evals.length = 960 := x.shape.2.2.1
  have nonce := x.shape.2.1
  have data := read_length x.shape
  rw [Batch.reads,List.length_append,List.length_append,len,nonce] at data
  have leadin : (x.header ++ stream false x.previous ++ x.batch.init.reads).length =
      271 + prior + 386 := by
    rw [List.length_append,List.length_append,x.headSize,x.prev]
    omega
  have head : x.pre = (x.header ++ stream false x.previous ++ x.batch.init.reads) ++
      (x.batch.nonce ++ (x.batch.evals ++ stream false x.compression)) := by
    rw [Site.pre,x.startAt,lead,stream_cat,stream_cat,stream_cat,explicit_stream,explicit_stream]
    simp only [Batch.reads,List.append_assoc]
  obtain ⟨_,_,_,split,count,_,price,_,_,done⟩ := Gkr.compression_width x.reductions
  cases done
  rw [List.append_nil] at split
  rw [← split] at price
  refine ⟨?_,?_,count,?_⟩
  · rw [head,List.drop_left' leadin,List.take_left' nonce]
  · rw [show 271 + prior + 388 = 271 + prior + 386 + 2 by omega,← List.drop_drop,head,
      List.drop_left' leadin,List.drop_left' nonce,List.take_left' len]
  · rw [cursor,price]
    omega

private theorem final_reduction {s : Gkr.Layer} {z : Gkr.Segment}
    {before : List (Nat × Nat)} {k : Gkr.Segment → NC4.Sidecar.Plan Gkr.Segment}
    (pos : ∀ x ∈ before, 0 < x.2)
    (keep : ∀ y, ∀ events, Walk cache (k y) events z → events = [] ∧ z.layer = y.layer)
    (w : Walk cache (Gkr.layers Blake.hashes (before ++ [(4,23)]) s k) es z) :
    ∃ (earlier front : List Event) (l : Gkr.Layer) (m : Gkr.EndRounds) (vals : Words),
      es = earlier ++ front ++ vals.map Event.explicit ∧
      vals.length = 120 ∧ vals.all canonical = true ∧
      Walk cache (Gkr.rounds Blake.hashes l.point l.seed l.request NC4.Sidecar.Plan.done) front m ∧
      m.point.length = 23 ∧ Gkr.finalOK 4 l.base m.req vals = true ∧
      z.layer = Gkr.advanceLayer Blake.hashes m vals := by
  induction before generalizing es s k with
  | nil =>
    rw [List.nil_append,Gkr.layers,Gkr.layer] at w
    obtain ⟨dim,rounds⟩ := splitGuard w
    rw [beq_iff_eq] at dim
    obtain ⟨m,front,_,rfl,trace,fields⟩ := Gkr.Generated.isolate _ _ _ _ rounds
    obtain ⟨_,_,_,_,_,size,_,_,_,done⟩ := Gkr.rounds_width trace
    cases done
    obtain ⟨vals,_,len,can,rfl,guard⟩ := fields_iff.mp fields
    obtain ⟨ok,endWalk⟩ := splitGuard guard
    rw [Gkr.layers] at endWalk
    obtain ⟨rfl,layer⟩ := keep _ _ endWalk
    exact ⟨[],front,s,m,vals,by rw [List.append_nil,List.nil_append],len,can,trace,size.trans dim,ok,layer⟩
  | cons pair rest ih =>
    obtain ⟨i,n⟩ := pair
    rw [List.forall_mem_cons] at pos
    rw [List.cons_append,Gkr.layers] at w
    obtain ⟨front,_,head,rfl,_,_,_,_,later⟩ := Gkr.layer_width pos.1 w
    obtain ⟨earlier,tail,a,m,vals,split,next⟩ :=
      ih (k:=fun r => k ⟨r.layer,head.calls ++ r.calls⟩) pos.2
        (fun r _ h => keep ⟨r.layer,head.calls ++ r.calls⟩ _ h) later
    exact ⟨front ++ earlier,tail,a,m,vals,by simp only [split,List.append_assoc],next⟩

/-- Final compression input at generated index 4, immediately before
the main stage. All ten new claims, the new seed, the 24 coordinates
and the Horner base are computed by advanceLayer from these words. -/
theorem initial_layer (x : Site es prior) :
    let vals := x.pre.drop (x.pre.length - 120)
    ∃ (earlier front : List Event) (l : Gkr.Layer) (m : Gkr.EndRounds),
      x.compression = earlier ++ front ++ vals.map Event.explicit ∧
      vals.length = 120 ∧ vals.all canonical = true ∧
      Walk cache (Gkr.rounds Blake.hashes l.point l.seed l.request NC4.Sidecar.Plan.done) front m ∧
      m.point.length = 23 ∧ Gkr.finalOK 4 l.base m.req vals = true ∧
      x.cut.s = Gkr.advanceLayer Blake.hashes m vals ∧
      (Gkr.select (config 0) x.cut.s).request = x.cut.s.request := by
  have w := x.reductions
  rw [Gkr.compression,show Gkr.schedule = Gkr.schedule.take 19 ++ [(4,23)] by decide +kernel] at w
  have pos : ∀ x ∈ Gkr.schedule.take 19, 0 < x.2 := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
    change 0 < 4 + j
    omega
  obtain ⟨earlier,front,l,m,vals,split,len,good,trace,dim,ok,last⟩ := final_reduction pos
    (fun _ _ h => by cases h; exact ⟨rfl,rfl⟩) w
  have slice : x.pre.drop (x.pre.length - 120) = vals := by
    rw [Site.pre,x.startAt,lead,split,← List.append_assoc,stream_cat,explicit_stream,
      List.length_append,len,Nat.add_sub_cancel,List.drop_left]
  dsimp only
  rw [slice]
  refine ⟨earlier,front,l,m,split,len,good,trace,dim,ok,x.layer.trans last,?_⟩
  have width : x.cut.s.claims.length = 10 := x.cut.gate.inputWidth
  have take : x.cut.s.claims.take (config 0).used = x.cut.s.claims :=
    List.take_of_length_le width.le
  rw [Gkr.select,take]

def Site.suffix (x : Site es prior) :=
  (x.cut.xs ++ x.cut.ys).map Event.explicit ++ x.cut.rest

theorem tape (x : Site d.tr.events prior) (ok : ReleaseStream.check wire files = some d) :
    NC4.Sparse.ManyPilot.decode (wire.drop 4) =
      some (x.pre ++ (stream false x.cut.front ++ stream false x.suffix)) ∧
    d.a.stream = stream true x.cut.pre ++
      (stream true x.cut.front ++ stream true x.suffix) := by
  have v := ReleaseStream.verified ok
  have compact := (NC4.Sparse.ManyPilot.retained v.source.1).1
  change _ = some (stream false d.tr.events) at compact
  have full : d.a.stream = stream true d.tr.events := v.full
  conv_rhs at compact => rw [x.cut.record,stream_cat,stream_cat]
  conv_rhs at full => rw [x.cut.record,stream_cat,stream_cat]
  exact ⟨compact,full⟩

/-- A coefficient read in compact wire order and all eight output words
of the chain call which commits its expanded four coefficients. -/
abbrev Packet := Words × Array Word

structure Replay where
  packets : List Packet
  last : Gkr.EndRounds
  rest : Words

/-- Value projection of the actual rounds, for a checked input. The
generated walk below justifies each take, the inferred tail and state.
This projection alone is not a validity checker. -/
def play : List Ext.Elem → Seed → Gkr.Request → Words → Replay
  | [],d,q,xs => ⟨[],⟨d,q,[],[]⟩,xs⟩
  | p::ps,d,q,xs =>
    let raw := xs.take (Gkr.kept q)
    let a := Gkr.step Blake.hashes d p (StageBinding.expand q raw)
    let later := play ps a.1 a.2.2 (xs.drop (Gkr.kept q))
    ⟨(raw,a.1.words) :: later.packets,
      {later.last with point := a.2.1 :: later.last.point, calls := q :: later.last.calls},
      later.rest⟩

def rounds (s : Gkr.Layer) :=
  play s.point s.seed (Gkr.select (config 0) s).request

theorem play_walk {ps : List Ext.Elem} {seed : Seed} {q : Gkr.Request} {m : Gkr.EndRounds}
    (w : Walk cache (Gkr.rounds Blake.hashes ps seed q NC4.Sidecar.Plan.done) es m)
    (tail : Words) :
    let r := play ps seed q (stream false es ++ tail)
    r.last = m ∧ r.rest = tail ∧ r.packets.length = ps.length ∧
      r.packets.flatMap Prod.fst = stream false es ∧
      r.packets.map (fun z => z.1.length) = m.calls.map Gkr.kept := by
  induction ps generalizing seed q es m with
  | nil =>
    rw [Gkr.rounds] at w
    cases w
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [Gkr.rounds] at w
    obtain ⟨front,_,rfl,len,full,_,next⟩ := StageBinding.coefficient_reads w
    obtain ⟨_,after⟩ := splitGuard next
    obtain ⟨last,part,_,rfl,more,finish⟩ := Gkr.Generated.isolate _ _ _ _ after
    cases finish
    obtain ⟨eq,stop,count,raw,sizes⟩ := ih more
    rw [List.append_nil,stream_cat,List.append_assoc,play,
      List.take_left' len,List.drop_left' len,← full]
    simp only [Gkr.step,List.length_cons,List.map_cons,List.flatMap_cons,len,eq,stop,count,raw,sizes,
      true_and]

def Entry.rounds (a : Entry) := GkrOrigin.rounds a.compressed.layer a.rest

/-- The first generated stage consumes 16 ordinary Ext6 openings, in
order. There are no extra words in this configuration. -/
def transition (r : Replay) : Gkr.Layer :=
  Gkr.finishStage Blake.hashes (config 0) r.last (r.rest.take 96)

def Site.calls (x : Site es prior) :=
  rounds x.cut.s (stream false x.cut.front ++ stream false x.suffix)

theorem replay_stage (x : Site es prior) :
    x.calls.last = x.cut.last ∧ x.calls.packets.length = 24 ∧
    x.calls.packets.flatMap Prod.fst = stream false x.cut.front ∧
    x.calls.packets.map (fun z => z.1.length) = x.cut.last.calls.map Gkr.kept ∧
    x.calls.rest.take 96 = x.cut.xs ∧ x.calls.rest.drop 96 = stream false x.cut.rest ∧
    transition x.calls = x.cut.post := by
  have gate := x.cut.gate
  have sz : x.cut.xs.length = 96 := gate.regular
  have empty : x.cut.ys = [] := List.eq_nil_of_length_eq_zero gate.extra
  obtain ⟨last,stop,count,raw,sizes⟩ := play_walk gate.transcript (stream false x.suffix)
  have rest : x.calls.rest = x.cut.xs ++ stream false x.cut.rest := by
    change x.calls.rest = stream false x.suffix at stop
    rw [stop,Site.suffix,stream_cat,explicit_stream,empty,List.append_nil]
  have take : x.calls.rest.take 96 = x.cut.xs := by rw [rest,List.take_left' sz]
  refine ⟨last,count.trans gate.inputPoint,raw,sizes,take,?_,?_⟩
  · rw [rest,List.drop_left' sz]
  · rw [transition,take,gate.next,empty,List.append_nil,show x.calls.last = _ from last]

/-- The very next stage consumes this reconstructed post-layer, with
all sixteen claims in position. Its 25 evaluations are at its own new
point. They are not the 25 Boolean input tables of the reference fold. -/
theorem next_stage (x : Site es prior) :
    ∃ front m xs post tail,
      x.calls.rest.drop 96 =
        stream false front ++ (xs ++ stream false tail) ∧
      Gkr.Generated.Checked cache Blake.hashes (Gkr.Generated.derive x.header x.batch)
        (config 1) (transition x.calls) front m xs [] post ∧
      xs.length = 150 ∧ (Gkr.select (config 1) (transition x.calls)).claims =
        (List.range 16).map (Ext.get x.cut.xs) := by
  obtain ⟨_,_,_,_,_,drop,finish⟩ := replay_stage x
  obtain ⟨part,stop,final,split,more⟩ := x.continuation
  rw [drop,finish]
  change Gkr.Generated.Chain _ _ _ (config 1 :: Gkr.stages.drop 2) _ _ _ at more
  cases more with
  | @step _ _ front m xs ys post _ rest _ gate _ =>
    have empty : ys = [] := List.eq_nil_of_length_eq_zero gate.extra
    subst ys
    refine ⟨front,m,xs,post,rest ++ stop,?_,gate,gate.regular,?_⟩
    · rw [split,List.append_nil,List.append_assoc,List.append_assoc,stream_cat,
        stream_cat,explicit_stream]
    · have empty₃ : x.cut.ys = [] := List.eq_nil_of_length_eq_zero x.cut.gate.extra
      rw [x.cut.gate.next,empty₃,List.append_nil]
      change ((List.range 16).map (Ext.get x.cut.xs)).take 16 = _
      exact List.take_of_length_le (by simp)

theorem from_wire (x : Site d.tr.events prior) (ok : ReleaseStream.check wire files = some d) :
    ((NC4.Sparse.ManyPilot.decode (wire.drop 4)).bind (enter prior)).map Entry.rounds =
      some x.calls := by
  rw [(tape x ok).1,Option.bind_some,recover,Option.map_some]
  unfold Entry.rounds Site.calls
  rw [x.layer]

/-- First Unified component. No prior cursor or site is supplied.
Keep compact and expanded coordinates separate, including when a
zero weight requires all four coefficients. -/
theorem first_site (ok : ReleaseStream.check wire files = some d) :
    ∃ x : Site d.tr.events 0,
      x.header = d.a.stream.take 271 ∧ (stream true x.cut.pre).length = 10499 ∧
      8879 ≤ x.pre.length ∧ x.pre.length ≤ 10379 ∧
      enter 0 d.tr.retained =
        some ⟨x.header,x.batch,x.result,x.pre.length,
          stream false x.cut.front ++ stream false x.suffix⟩ ∧
      (enter 0 d.tr.retained).map (fun e => e.compressed.layer) = some x.cut.s ∧
      (enter 0 d.tr.retained).map (fun e => transition e.rounds) = some x.cut.post := by
  obtain ⟨_,us,_,_,_,live,all⟩ := sites ok
  obtain ⟨x,hdrEq,width⟩ := all ⟨0,live⟩
  change Site d.tr.events 0 at x
  obtain ⟨_,_,_,split,_,_,_,lo,hi,done⟩ := Gkr.compression_width x.reductions
  cases done
  rw [List.append_nil] at split
  rw [← split] at lo hi
  have len := cursor x
  have compact := Option.some.inj
    ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified ok).source.1).1.symm.trans
      (tape x ok).1)
  refine ⟨x,hdrEq,width,by omega,by omega,?_⟩
  rw [compact,recover,Option.map_some,Option.map_some]
  refine ⟨rfl,congrArg some x.layer.symm,?_⟩
  change some (transition (rounds x.result.layer _)) = _
  rw [← x.layer]
  exact congrArg some (replay_stage x).2.2.2.2.2.2

/-- Bind the 96 retained words and their expanded counterparts on the
actual LE32 input to the same post-layer claim array. -/
theorem claim_positions (x : Site d.tr.events prior)
    (ok : ReleaseStream.check wire files = some d) :
    let raw := (d.tr.retained.drop (x.pre.length + Gkr.expense x.cut.last.calls)).take 96
    let full := (d.a.stream.drop ((stream true x.cut.pre).length + 576)).take 96
    raw = x.cut.xs ∧ full = x.cut.xs ∧
      ∀ i : Fin 16, x.cut.post.claims[i.val]? = some (Ext.get raw i.val) := by
  have gate := x.cut.gate
  obtain ⟨_,_,_,split,_,_,big,small,_,done⟩ := Gkr.rounds_width gate.transcript
  cases done
  rw [List.append_nil] at split
  rw [← split,gate.inputPoint] at big
  rw [← split] at small
  have big' : (stream true x.cut.front).length = 576 := big
  have empty : x.cut.ys = [] := List.eq_nil_of_length_eq_zero gate.extra
  have sz : x.cut.xs.length = 96 := gate.regular
  have compact := Option.some.inj
    ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified ok).source.1).1.symm.trans
      (tape x ok).1)
  dsimp only
  rw [compact,(tape x ok).2,← big',← small,← List.drop_drop,← List.drop_drop,
    List.drop_left,List.drop_left,List.drop_left,List.drop_left,
    Site.suffix,stream_cat,stream_cat,explicit_stream,explicit_stream,empty,List.append_nil,
    List.take_left' sz,List.take_left' sz]
  refine ⟨rfl,rfl,fun i => ?_⟩
  rw [gate.next,empty,List.append_nil]
  change ((List.range 16).map (Ext.get x.cut.xs))[i.val]? = _
  simp [i.isLt]

/- Read placement. The first marker supplies the compact prefix already
consumed. Every marker supplies only the next compact coefficient words.
Both are functions of the older log and the requested key. The columns
for this slot are fixed before its first reply. -/
variable {J : Type}

structure Feed (J : Type) where
  beginTape : Log J → J → Words
  marked : Log J → J → Option Words
  suffix : J → Reply Draw → Fin 2 → Word

structure Visit (J : Type) where
  older : Log J
  key : J
  chunk : Words
  reply : Reply Draw

def visits (u : Feed J) : Log J → List (Visit J)
  | [] => []
  | (k,v)::h =>
    match u.marked h k with
    | none => visits u h
    | some raw => visits u h ++ [⟨h,k,raw,v⟩]

def startOf (u : Feed J) (vs : List (Visit J)) (h : Log J) (k : J) : Words :=
  match vs.head? with
  | none => u.beginTape h k
  | some a => u.beginTape a.older a.key

def terms (s : Gkr.Layer) (cols : Columns) :=
  StageBinding.Opening.firstTerms (Host.Tower.decode s.base) cols

def make (s : Gkr.Layer) (cols : Columns) (pre raw : Words) : StageBinding.Input :=
  ⟨s,terms s cols,pre.length,pre ++ raw⟩

/-- Skip previous machines, replay the header, batch and compression,
then append exactly the marked compact reads up to the current one.
An invalid initialization produces no selection. -/
def reader (prior : Nat) (cols : Columns) (u : Feed J) : StageBinding.Reader J where
  tap h k := do
    let raw ← u.marked h k
    let vs := visits u h
    let pre := startOf u vs h k
    let a ← enter prior pre
    return make a.compressed.layer cols (pre ++ vs.flatMap Visit.chunk) raw
  suffix := u.suffix

def emit (s : Gkr.Layer) (cols : Columns) (pre : Words) (a : Visit J) : StageBinding.Read J :=
  ⟨a.older,a.key,make s cols pre a.chunk,a.reply⟩

def positioned (s : Gkr.Layer) (cols : Columns) : Words → List (Visit J) → List (StageBinding.Read J)
  | _,[] => []
  | pre,a::vs => emit s cols pre a :: positioned s cols (pre ++ a.chunk) vs

private theorem snoc (s : Gkr.Layer) (cols : Columns) (pre : Words)
    (vs : List (Visit J)) (a : Visit J) :
    positioned s cols pre (vs ++ [a]) =
      positioned s cols pre vs ++ [emit s cols (pre ++ vs.flatMap Visit.chunk) a] := by
  induction vs generalizing pre with
  | nil => rw [List.flatMap_nil,List.append_nil]; rfl
  | cons b vs ih =>
    rw [List.cons_append,positioned,positioned,ih,List.cons_append,List.flatMap_cons,
      List.append_assoc]

def Started (u : Feed J) (h : Log J) (pre : Words) : Prop :=
  ∀ a, (visits u h).head? = some a → u.beginTape a.older a.key = pre

/-- The indexed R4 reader really realizes these positions, including
calls skipped by the marker and repeated keys. -/
theorem positioned_reads (u : Feed J) (h : Log J) (cols : Columns) {pre : Words} {a : Entry}
    (startEq : Started u h pre) (entry : enter prior pre = some a) :
    StageBinding.indexed (reader prior cols u) h =
      positioned a.compressed.layer cols pre (visits u h) := by
  induction h with
  | nil => rfl
  | cons pair h ih =>
    obtain ⟨k,v⟩ := pair
    rw [StageBinding.indexed_cons,visits]
    unfold Started at startEq
    cases tag : u.marked h k with
    | none =>
      simp only [visits,tag] at startEq
      rw [ih startEq]
      simp only [reader,tag,Bind.bind,Option.bind,Option.map_none,Option.toList_none,List.append_nil]
    | some raw =>
      simp only [visits,tag] at startEq
      have earlier : Started u h pre := by
        intro x hx
        apply startEq x
        rw [List.head?_append,hx]
        rfl
      have init : startOf u (visits u h) h k = pre := by
        unfold startOf
        cases e : (visits u h).head? with
        | none =>
          exact startEq ⟨h,k,raw,v⟩ (by rw [List.head?_append,e]; rfl)
        | some x => exact earlier x e
      rw [ih earlier,snoc]
      simp only [reader,tag,Bind.bind,Option.bind,init,entry,pure,Option.map_some,Option.toList_some]
      rfl

/-- Raw challenge placement is compared only on the marked calls.
Neither the initial state nor any word offset is part of this list. -/
def observed (u : Feed J) (a : Visit J) : Packet :=
  (a.chunk,Array.ofFn fun i : Fin 8 =>
    if h : i.val < 6 then BitVec.ofFin (a.reply.2.2.2 ⟨i.val,h⟩)
    else u.suffix a.key a.reply ⟨i.val - 6,by omega⟩)

def placed (u : Feed J) (h : Log J) (pre : Words) (expected : List Packet) : Bool :=
  match visits u h with
  | [] => false
  | a::vs => decide (u.beginTape a.older a.key = pre) &&
    decide ((a::vs).map (observed u) = expected)

theorem placed_spec {u : Feed J} {h : Log J} {pre : Words} {expected : List Packet}
    (ok : placed u h pre expected = true) :
    visits u h ≠ [] ∧ Started u h pre ∧ (visits u h).map (observed u) = expected := by
  unfold placed at ok
  unfold Started
  cases e : visits u h with
  | nil => simp [e] at ok
  | cons a vs =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨List.cons_ne_nil _ _,by simpa using ok.1,ok.2⟩

private theorem advance_eq (u : Feed J) (cols : Columns) (s : Gkr.Layer)
    (pre : Words) (prior : Nat) (a : Visit J) (p : Ext.Elem) (ps : List Ext.Elem)
    (seed : Seed) (q : Gkr.Request) (msg : Words)
    (same : StageBinding.message ⟨p::ps,seed,q⟩ (make s cols pre a.chunk) = msg)
    (digest : (observed u a).2 = (Blake.hashes.chain seed msg).words) :
    let out := Gkr.step Blake.hashes seed p msg
    StageBinding.step (reader prior cols u) ⟨p::ps,seed,q⟩ (emit s cols pre a) =
      ⟨ps,out.1,out.2.2⟩ := by
  have reply : (emit s cols pre a).seed (reader prior cols u) = Blake.hashes.chain seed msg :=
    congrArg Seed.mk digest
  have input : (emit s cols pre a).input = make s cols pre a.chunk := rfl
  simp only [StageBinding.step,input,same,reply]
  rfl

/-- The flat observation has no R4 metadata. The walk fixes every
compact width. The induction derives all offsets, expanded messages,
complete chain words, and the remaining state used by the R4 checker. -/
theorem check_reads (u : Feed J) (cols : Columns) (s : Gkr.Layer) (prior : Nat)
    {ps : List Ext.Elem} {seed : Seed} {q : Gkr.Request} {m : Gkr.EndRounds}
    (w : Walk cache (Gkr.rounds Blake.hashes ps seed q NC4.Sidecar.Plan.done) es m)
    (pre tail : Words) (vs : List (Visit J))
    (same : vs.map (observed u) = (play ps seed q (stream false es ++ tail)).packets) :
    StageBinding.check Blake.hashes (reader prior cols u) ⟨ps,seed,q⟩ pre.length
      (stream false es ++ tail) (positioned s cols pre vs) = true := by
  induction ps generalizing seed q es m pre vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons => simp [play] at same
  | cons p ps ih =>
    cases vs with
    | nil => simp [play] at same
    | cons a vs =>
      rw [Gkr.rounds] at w
      obtain ⟨front,_,rfl,len,full,_,next⟩ := StageBinding.coefficient_reads w
      obtain ⟨_,after⟩ := splitGuard next
      obtain ⟨last,part,_,rfl,more,finish⟩ := Gkr.Generated.isolate _ _ _ _ after
      cases finish
      rw [List.append_nil,stream_cat,List.append_assoc,play,List.take_left' len,
        List.drop_left' len,← full,List.map_cons,List.cons.injEq] at same
      have raw : a.chunk = stream false front := congrArg Prod.fst same.1
      have digest : (observed u a).2 = (Blake.hashes.chain seed (stream true front)).words :=
        congrArg Prod.snd same.1
      have chunk : (make s cols pre a.chunk).chunk q = stream false front := by
        simp only [StageBinding.Input.chunk,make,List.drop_left,raw,← len,List.take_length]
      have msg : StageBinding.message ⟨p::ps,seed,q⟩ (make s cols pre a.chunk) =
          stream true front := (congrArg (StageBinding.expand q) chunk).trans full.symm
      have eq := advance_eq u cols s pre prior a p ps seed q _ msg digest
      have rest := ih more (pre ++ a.chunk) vs same.2
      rw [List.length_append,(congrArg List.length raw).trans len] at rest
      rw [List.append_nil,stream_cat,List.append_assoc,positioned,StageBinding.check,
        List.take_left' len,List.drop_left' len,eq]
      have ch : (emit s cols pre a).input.chunk q = stream false front := chunk
      have checked : (emit s cols pre a).words (reader prior cols u) =
          (Blake.hashes.chain seed (StageBinding.message ⟨p::ps,seed,q⟩
            (emit s cols pre a).input)).words := by
        change (observed u a).2 = (Blake.hashes.chain seed
          (StageBinding.message ⟨p::ps,seed,q⟩ (make s cols pre a.chunk))).words
        rw [msg,digest]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨rfl,rfl⟩,ch⟩,checked⟩,rest⟩

variable {u : Feed J} {h : Log J}

theorem origin (x : Site es prior) (cols : Columns)
    (ok : placed u h x.pre x.calls.packets = true) :
    StageBinding.Origin (reader prior cols u) h x.cut.s (terms x.cut.s cols) ∧
    StageBinding.indexed (reader prior cols u) h =
      positioned x.cut.s cols x.pre (visits u h) := by
  obtain ⟨live,beg,_⟩ := placed_spec ok
  have init := recover x []
  rw [List.append_nil] at init
  have idx := positioned_reads u h cols beg init
  change _ = positioned x.result.layer cols x.pre (visits u h) at idx
  rw [← x.layer] at idx
  refine ⟨?_,idx⟩
  unfold StageBinding.Origin
  rw [idx]
  cases e : visits u h with
  | nil => exact (live e).elim
  | cons a vs => exact ⟨_,_,rfl,rfl,rfl⟩

/-- Common readback suffices for the deterministic transport, including
on an unregistered historical input. The only table placement data are
the initial prefix and the ordered compact reads with their raw replies. -/
theorem bind_wire (x : Site d.tr.events prior) (cols : Columns)
    (ok : ReleaseStream.check wire files = some d)
    (seen : placed u h x.pre x.calls.packets = true) :
    StageBinding.Origin (reader prior cols u) h x.cut.s (terms x.cut.s cols) ∧
    StageBinding.checkWire (config 0) x.cut.s (reader prior cols u) h wire x.pre.length = true := by
  obtain ⟨bound,idx⟩ := origin x cols seen
  refine ⟨bound,?_⟩
  simp only [StageBinding.checkWire,(tape x ok).1,List.drop_left,idx]
  exact check_reads u cols x.cut.s prior x.cut.gate.transcript x.pre
    (stream false x.suffix) _ (placed_spec seen).2.2

/-- Executable comparison to the independently decoded wire. Use after
ReleaseStream.check. The header and acceptance checks belong to that
common reader. This comparison is separate from the R4 checker. -/
def checkFeed (u : Feed J) (h : Log J) (prior : Nat) (wire : NC4.Wire.Bytes) : Bool :=
  match NC4.Sparse.ManyPilot.decode (wire.drop 4) with
  | none => false
  | some xs =>
    match enter prior xs with
    | none => false
    | some e => placed u h (xs.take e.offset) e.rounds.packets

theorem feed_eq (x : Site d.tr.events prior) (ok : ReleaseStream.check wire files = some d) :
    checkFeed u h prior wire = placed u h x.pre x.calls.packets := by
  simp only [checkFeed,(tape x ok).1,recover,List.take_left,Entry.rounds,Site.calls,x.layer]

namespace Reference
open Ext (Elem)
open Gkr.Generated
open Syscoin.BabyBear6.E39610A6
open Host.Tower (model_mul cast_limb pair_add pair_sub)
attribute [local instance] pPrime quadFact cubicFact

/-- Stage 2 produces the 16 values entering the first main stage.
Use the extracted gate order and evaluate the products at each vertex
before multilinear interpolation. -/
theorem blocks2 : blocks 2 = [.simple [
    ⟨.mask,1,0,0,0⟩,⟨.mask,2,0,0,0⟩,
    ⟨.aggregate,9,10,7,8⟩,⟨.aggregate,5,6,3,4⟩,⟨.aggregate,15,16,13,14⟩,
    ⟨.copy,11,0,0,0⟩,⟨.copy,12,0,0,0⟩,⟨.aggregate,21,22,19,20⟩,
    ⟨.copy,17,0,0,0⟩,⟨.copy,18,0,0,0⟩,⟨.copy,23,0,0,0⟩,⟨.copy,24,0,0,0⟩]] := by
  decide +kernel

/-- At each Boolean vertex supply the 25 regular inputs to the
generated stage-2 gates, each as six raw Montgomery limbs. -/
abbrev Tables := List Bool → Fin 25 → Fin 6 → Word

def packed (a : Tables) (v : List Bool) : Words :=
  (List.ofFn (a v)).flatMap List.ofFn

theorem packed_length (a : Tables) (v : List Bool) : (packed a v).length = 150 := by
  rw [packed,List.length_flatMap]
  simp

def vertex (ctx : Context) (a : Tables) (v : List Bool) :=
  values ctx 2 (packed a v)

theorem length_vertex (ctx : Context) (a : Tables) (v : List Bool) :
    (vertex ctx a v).length = 16 := by
  rw [vertex,width]
  decide +kernel

def lane (ctx : Context) (a : Tables) (j : Nat) (v : List Bool) :=
  (vertex ctx a v)[j]?.getD Ext.zero

def columns (ctx : Context) (a : Tables) : Columns := fun j v =>
  Host.Tower.decode (lane ctx a j v)

private theorem triple_add (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem triple_sub (a b c d e f : K) :
    Native.triple (a-d) (b-e) (c-f) = Native.triple a b c - Native.triple d e f := by
  simp only [Native.triple_eq,map_sub]
  ring

private theorem model_add (x y : Elem) :
    Host.Tower.decode (Ext.add x y) = Host.Tower.decode x + Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,
    pair_add,triple_add]

private theorem cast_diff (a b : Nat) : ((a + prime - b % prime : Nat) : F) = (a : F) - b := by
  have hb : b % prime ≤ a + prime :=
    le_trans (Nat.mod_lt b (by decide +kernel : 0 < prime)).le (Nat.le_add_left _ _)
  rw [Nat.cast_sub hb,Nat.cast_add,cast_limb,show (prime : F) = 0 from ZMod.natCast_self _,add_zero]

private theorem model_sub (x y : Elem) :
    Host.Tower.decode (Ext.sub x y) = Host.Tower.decode x - Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.sub
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,cast_diff,sub_mul,
    pair_sub,triple_sub]

private theorem model_one : Host.Tower.decode Ext.one = 1 := by
  have h : (Ext.R : F) = Native.R := (cast_limb (2^32)).trans (by rfl)
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.one
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,
    cast_limb,h,Native.radix_ne_zero]

private theorem unpack {n : Nat} (a : Fin n → Fin 6 → Word) (j : Fin n) (i : Fin 6) :
    atWord ((List.ofFn a).flatMap List.ofFn) (6 * j.val + i.val) = a j i := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [List.ofFn_succ,List.flatMap_cons,atWord,Fin.val_zero,Nat.mul_zero,Nat.zero_add,
        List.getElem?_append_left (by rw [List.length_ofFn]; exact i.isLt),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        Option.getD_some,List.getElem_ofFn]
    · rw [List.ofFn_succ,List.flatMap_cons,atWord,Fin.val_succ, Nat.mul_succ,
        List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
        show 6*k.val + 6 + i.val - 6 = 6*k.val + i.val by omega]
      exact ih (fun l => a l.succ) k

theorem read (a : Tables) (v : List Bool) (j : Fin 25) :
    Ext.get (packed a v) j.val = Ext.packed (a v j) := by
  unfold Ext.get
  congr 1
  funext i
  exact unpack (a v) j i

/-- At one Boolean vertex, in the coefficient order of the two masks,
four aggregate pairs and six copies. Multiplication is pointwise here.
The multilinear extension is performed after these products. -/
def expressions (b : Nat → L) : List L :=
  [(b 1 - 1)*b 0 + 1,(b 2 - 1)*b 0 + 1,
   b 9*b 8 + b 7*b 10,b 10*b 8,b 5*b 4 + b 3*b 6,b 6*b 4,
   b 15*b 14 + b 13*b 16,b 16*b 14,b 11,b 12,
   b 21*b 20 + b 19*b 22,b 22*b 20,b 17,b 18,b 23,b 24]

def source (a : Tables) (v : List Bool) (j : Nat) : L :=
  Host.Tower.decode (Ext.get (packed a v) j)

theorem source_read (a : Tables) (v : List Bool) (j : Fin 25) :
    source a v j.val = Host.Tower.decode (Ext.packed (a v j)) := by
  rw [source,read]

theorem generated16 (ctx : Context) (a : Tables) (v : List Bool) :
    (vertex ctx a v).map Host.Tower.decode = expressions (source a v) := by
  rw [vertex,values,blocks2]
  simp only [List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.cons_append,List.nil_append,Block.values,Gkr.Simple.values,Gkr.Simple.eval,
    List.map_cons,List.map_nil,model_add,model_mul,model_sub,model_one,expressions,source]

def algebra (a : Tables) : Columns := fun j v =>
  (expressions (source a v))[j]?.getD (Host.Tower.decode Ext.zero)

theorem column_eq (ctx : Context) (a : Tables) : columns ctx a = algebra a := by
  funext j v
  unfold columns algebra lane
  rw [← generated16 ctx,List.getElem?_map]
  cases (vertex ctx a v)[j]? <;> rfl

def folding (f : List Bool → Elem) : List Elem → Elem
  | [] => f []
  | x::xs =>
    Ext.add (Ext.mul (Ext.sub Ext.one x) (folding (fun v => f (false::v)) xs))
      (Ext.mul x (folding (fun v => f (true::v)) xs))

theorem folding_eq (f : List Bool → Elem) (xs : List Elem) :
    Host.Tower.decode (folding f xs) =
    NativeSampler.Layer.interp (fun v => Host.Tower.decode (f v)) (xs.map Host.Tower.decode) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [folding,model_add,model_mul,model_sub,model_one,List.map_cons,
      NativeSampler.Layer.interp,ih]

/-- An exhaustive reference test. On a real 24-coordinate stage the
table source is an external obligation. The accepted wire alone does
not supply its 2^24 rows. -/
def check (ctx : Context) (a : Tables) (post : Gkr.Layer) : Bool :=
  (List.range 16).all fun j =>
    match post.claims[j]? with
    | none => false
    | some x => Ext.equal x (folding (lane ctx a j) post.point)

theorem verified {ctx : Context} {a : Tables} {post : Gkr.Layer}
    (ok : check ctx a post = true) :
    StageBinding.Opening.Verified post (columns ctx a) := by
  intro j hj
  have h := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  cases e : post.claims[j]? with
  | none => simp [e] at h
  | some x =>
    rw [e] at h
    have eq : Ext.toList x = Ext.toList (folding (lane ctx a j) post.point) := beq_iff_eq.mp h
    have deq : Host.Tower.decode x = Host.Tower.decode (folding (lane ctx a j) post.point) :=
      congrArg (fun xs : Words => Native.point (xs.map BitVec.toNat)) eq
    rw [Option.map_some,deq,folding_eq]
    rfl

/-- None of the generated stage-2 mask, aggregate or copy operations
uses a context challenge. Fix these columns uniformly for the slot. -/
theorem columns_independent (ctx ctx' : Context) (a : Tables) :
    columns ctx a = columns ctx' a := by
  rw [column_eq,column_eq]

end Reference

/-- These columns depend only on the fixed Boolean tables. -/
def staticCols (a : Reference.Tables) : Columns := Reference.algebra a

theorem opened (x : Site es prior) (a : Reference.Tables)
    (ref : Reference.check (Gkr.Generated.derive x.header x.batch) a (transition x.calls) = true) :
    StageBinding.Opening.Verified x.cut.post (staticCols a) := by
  have verified := Reference.verified ref
  rw [(replay_stage x).2.2.2.2.2.2,Reference.column_eq] at verified
  exact verified

open WorkStops.CPU (Bridge.trace)
open ReleaseReadback (model)
variable {K ι : Type} {n : Nat} {valid : NativeChain.Digest → Prop}
  {t : Scenario J K} {f : Gkr.Local.Tables J} {p : TraceEvents.Schedule J ι n}
  {readers : Fin n × Fin 4 → StageBinding.Reader J}

def input (t : Scenario J K) (f : Gkr.Local.Tables J) :=
  t.finish (visible t (Bridge.trace t f))

private theorem bound (x : Site d.tr.events prior) (slot : Fin n) (a : Reference.Tables)
    (schedule : p.pick = GkrVisit.picks (StageBinding.sources readers))
    (tag : readers (slot,0) = reader prior (staticCols a) u)
    (bad : GkrVisit.pending t (model valid) f)
    (released : ReleaseStream.release (input t f).wire files = some d)
    (placement : checkFeed u (Bridge.trace t f) prior (input t f).wire = true)
    (wrong : ¬ Gkr.Local.correct (terms x.cut.s (staticCols a)) [] x.cut.s.point
      (Gkr.select (config 0) x.cut.s).request)
    (verified : StageBinding.Opening.Verified x.cut.post (staticCols a)) :
    (LocalComposition.main t (model valid) (TraceEvents.frames t p) f ∧
      ∃ k : Gkr.Local.MainIndex n, Gkr.Local.lost (TraceEvents.frames t p k f)) ∨
    StageBinding.Reused (readers (slot,0)) (Bridge.trace t f) := by
  have common := (Option.filter_eq_some_iff.mp released).1
  have src : NC4.Wire.verify (model valid).setup (model valid).reader (input t f).wire =
      some d.tr := (FinalImage.to_checked (ReleaseStream.verified common).source).1
  have record : StageBinding.events t (model valid) (Bridge.trace t f) = d.tr.events := by
    change (NativeReceiptBudget.Machine.trial (model valid) (input t f)).record.events = _
    simp only [NativeReceiptBudget.Machine.trial,src,Option.getD_some]
  rw [feed_eq x common] at placement
  obtain ⟨org,chk⟩ := bind_wire x (staticCols a) common placement
  rw [← tag] at org chk
  let cut : StageBinding.Cut (model valid).setup Blake.hashes
      (Gkr.Generated.derive x.header x.batch) (config 0)
      (StageBinding.events t (model valid) (Bridge.trace t f)) :=
    ⟨x.cut.s,x.cut.front,x.cut.last,x.cut.xs,x.cut.ys,x.cut.post,x.cut.pre,x.cut.rest,
      record.trans x.cut.record,x.cut.gate⟩
  exact StageBinding.first_from_wire schedule bad slot cut (staticCols a) org chk wrong
    verified

/-- Composition for a registered replay. Use a site from sites on the
same wire. The slot, prefix marker and raw reply placement stay visible.
The table fold is a separate deterministic test with a fixed source.
Reused keys are left in the existing residual. -/
theorem main (x : Site d.tr.events prior) (slot : Fin n) (a : Reference.Tables)
    (schedule : p.pick = GkrVisit.picks (StageBinding.sources readers))
    (tag : readers (slot,0) = reader prior (staticCols a) u)
    (bad : GkrVisit.pending t (model valid) f)
    (released : ReleaseStream.release (input t f).wire files = some d)
    (placement : checkFeed u (Bridge.trace t f) prior (input t f).wire = true)
    (wrong : ¬ Gkr.Local.correct (terms x.cut.s (staticCols a)) [] x.cut.s.point
      (Gkr.select (config 0) x.cut.s).request)
    (reference : Reference.check (Gkr.Generated.derive x.header x.batch) a
      (transition x.calls) = true) :
    (LocalComposition.main t (model valid) (TraceEvents.frames t p) f ∧
      ∃ k : Gkr.Local.MainIndex n, Gkr.Local.lost (TraceEvents.frames t p k f)) ∨
    StageBinding.Reused (readers (slot,0)) (Bridge.trace t f) := by
  exact bound x slot a schedule tag bad released placement wrong (opened x a reference)

/-- Without a table authentication result, isolate a discrepancy at
an actual retained Ext6 position, in the field. This is an obligation
for the next stage. No bound or probability is assigned to it here. -/
theorem main_or_column (x : Site d.tr.events prior) (slot : Fin n) (a : Reference.Tables)
    (schedule : p.pick = GkrVisit.picks (StageBinding.sources readers))
    (tag : readers (slot,0) = reader prior (staticCols a) u)
    (bad : GkrVisit.pending t (model valid) f)
    (released : ReleaseStream.release (input t f).wire files = some d)
    (placement : checkFeed u (Bridge.trace t f) prior (input t f).wire = true)
    (wrong : ¬ Gkr.Local.correct (terms x.cut.s (staticCols a)) [] x.cut.s.point
      (Gkr.select (config 0) x.cut.s).request) :
    ((LocalComposition.main t (model valid) (TraceEvents.frames t p) f ∧
      ∃ k : Gkr.Local.MainIndex n, Gkr.Local.lost (TraceEvents.frames t p k f)) ∨
      StageBinding.Reused (readers (slot,0)) (Bridge.trace t f)) ∨
    ∃ i : Fin 16,
      let raw := (d.tr.retained.drop (x.pre.length + Gkr.expense x.cut.last.calls)).take 96
      Host.Tower.decode (Ext.get raw i.val) ≠ Host.Tower.decode
        (Reference.folding (Reference.lane (Gkr.Generated.derive x.header x.batch) a i.val)
          (transition x.calls).point) := by
  by_cases validCols : StageBinding.Opening.Verified x.cut.post (staticCols a)
  · exact .inl (bound x slot a schedule tag bad released placement wrong validCols)
  right
  by_contra no
  apply validCols
  intro j hj
  have claim := (claim_positions x (Option.filter_eq_some_iff.mp released).1).2.2 ⟨j,hj⟩
  rw [claim,Option.map_some]
  apply congrArg some
  by_contra disagree
  apply no
  refine ⟨⟨j,hj⟩,?_⟩
  rw [Reference.folding_eq,(replay_stage x).2.2.2.2.2.2]
  change _ ≠ NativeSampler.Layer.interp
    (Reference.columns (Gkr.Generated.derive x.header x.batch) a j)
    (x.cut.post.point.map Host.Tower.decode)
  rw [Reference.column_eq]
  exact disagree

namespace Archive

/- Regression only. Issue distinct synthetic keys, using the full
expanded verifier input for the Blake chain, and use retained reads
for the markers. No historical release identity or real caller
placement is inferred from this fixture. -/
private def syntheticReply (d : Seed) : Reply Draw :=
  ((0,[],[]),0,(fun _ i => (d ⟨i.val + 2,by omega⟩).toFin),Gkr.Local.firstSix d)

private def mkFeed (pre : Words) (chunks : List Words) (mutation : Bool) : Feed Nat where
  beginTape _ _ := pre
  marked _ i := chunks[i]?
  suffix k v i :=
    let w := BitVec.ofFin (v.2.2.1 0 ⟨i.val+4,by omega⟩)
    if mutation && k == 23 && i.val == 1 then w + 1 else w

private def history (d : Seed) (raw : Words) : List Gkr.Request → Nat → List (Nat × Reply Draw)
  | [],_ => []
  | _::qs,k =>
    let a := Blake.hashes.chain d (raw.take 24)
    (k,syntheticReply a) :: history a (raw.drop 24) qs (k+1)

private def chunk (compact : Words) : List Gkr.Request → List Words
  | [] => []
  | q::qs => compact.take (Gkr.kept q) :: chunk (compact.drop (Gkr.kept q)) qs

private def sameLayer (x y : Gkr.Layer) : Bool :=
  x.seed.words == y.seed.words && Ext.equal x.base y.base &&
  x.claims.map Ext.toList == y.claims.map Ext.toList &&
  x.point.map Ext.toList == y.point.map Ext.toList

/-- Regression on the historical erc20_320.le32 and the matching
wire, registers, counts and computed carrier. The archive must pass
the common replay and fail registration. No reference tables needed. -/
def regression (wire : V33.Guest.Buf) (files : ReleaseStream.Files) : Bool := Id.run do
  let some d := ReleaseStream.check wire files | return false
  if ReleaseStream.registered d || d.rounds != 2 || d.components != 54 then return false
  let xs := d.tr.retained
  if xs.length != 324827 || d.a.stream.length != 351541 then return false
  let some a := enter 0 xs | return false
  if a.offset != 8879 then return false
  let pre := xs.take a.offset
  let some early := enter 0 pre | return false
  let s := a.compressed.layer
  if !early.rest.isEmpty || !sameLayer early.compressed.layer s then return false
  if a.batch.evals != (xs.drop 659).take 960 || a.batch.nonce != (xs.drop 657).take 2 then
    return false
  let ctx := Gkr.Generated.derive a.header a.batch
  let some first := NC4.Sidecar.run V33.Pinned.Anchors.fastTables false
    (Gkr.stage Blake.hashes ctx.gates (config 0) s NC4.Sidecar.Plan.done) a.rest | return false
  let r := a.rounds
  let post := transition r
  if !sameLayer first.answer.layer post || r.rest.drop 96 != first.rest then return false
  if r.packets.length != 24 || (r.rest.take 96) != (d.a.stream.drop 11075).take 96 then
    return false
  if !(List.range 16).all (fun j =>
      (post.claims[j]?.map Ext.toList) == some (Ext.toList (Ext.get (xs.drop 9311) j))) then
    return false
  let some second := NC4.Sidecar.run V33.Pinned.Anchors.fastTables false
    (Gkr.stage Blake.hashes ctx.gates (config 1) post NC4.Sidecar.Plan.done) first.rest
    | return false
  if second.answer.layer.claims.length != 25 then return false
  let calls := history s.seed (d.a.stream.drop 10499) first.answer.calls 0
  let cs := chunk a.rest first.answer.calls
  if cs.flatten.length != 432 then return false
  let route := mkFeed pre cs false
  let h := calls.reverse
  if !checkFeed route h 0 wire then return false
  let some firstCall := calls.head? | return false
  let skip : Feed Nat := { route with marked := fun older k =>
    if older.isEmpty then none else route.marked older k }
  let withPrior := h ++ [firstCall]
  let some v := (visits skip withPrior).head? | return false
  if !(v.older.map Prod.fst).contains v.key || !placed skip withPrior pre r.packets then
    return false
  return !(placed route h.tail pre r.packets ||
    placed (mkFeed pre cs true) h pre r.packets ||
    placed (mkFeed (xs.take (a.offset+1)) cs false) h pre r.packets ||
    placed route ((calls.take 2).reverse ++ calls.drop 2).reverse pre r.packets ||
    placed (mkFeed pre ([] :: cs.tail) false) h pre r.packets)

end Archive

#print axioms enter_prefix
#print axioms sites
#print axioms recover
#print axioms cursor
#print axioms batch_slice
#print axioms initial_layer
#print axioms tape
#print axioms play_walk
#print axioms replay_stage
#print axioms next_stage
#print axioms from_wire
#print axioms first_site
#print axioms claim_positions
#print axioms positioned_reads
#print axioms placed_spec
#print axioms check_reads
#print axioms origin
#print axioms bind_wire
#print axioms feed_eq
#print axioms Reference.blocks2
#print axioms Reference.packed_length
#print axioms Reference.length_vertex
#print axioms Reference.read
#print axioms Reference.source_read
#print axioms Reference.generated16
#print axioms Reference.column_eq
#print axioms Reference.folding_eq
#print axioms Reference.verified
#print axioms Reference.columns_independent
#print axioms opened
#print axioms main
#print axioms main_or_column

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrOrigin
end
