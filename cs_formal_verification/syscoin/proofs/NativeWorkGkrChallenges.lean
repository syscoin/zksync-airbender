import NativeWorkVisibleRecording
import NativeWorkStepBindings

/-!
FF09 ac2ddba, first terminal Unified component. Extend the checked
48-action prefix through all four opening commits and batching reads.
The extension compares only command inputs at actions 656 through 807.
The existing ordered replay fixes all incoming seeds and all responses.

Rust source sites under verifier/src/generated are common_native140/mod.rs
(draw_single_field_el, verify_sumcheck_rounds and compute_claim) and
unified_reduced_machine/native140/gkr.rs (the four main stages starting
at line 8349). The compact branch follows sumcheck_coefficients in
full_statement_verifier/src/native_sidecar/mod.rs. Stage numbers below
are chronological, so 0,1,2,3 have generated indices 3,2,1,0.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrChallenges
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Counted (explicit_stream)
open NC4.Sidecar (Word Words Event stream Walk Plan)
open NC4.Sparse (bytesOf)
open V33.NativeRoute.Settlement (cache)
open V33.Guest (Buf)
open ReleaseStream (Report Files)
open ArchiveReader (bytes)
open GkrOrigin (Site)
open GkrReads (Call Past commits calls)
open StageBinding (config span)
open TranscriptSteps (Action reads)
open StepBindings (Command command)
open Gkr.Local (Frame Terms)
open scoped Classical

variable {w ws xs ys : Words} {wire : Buf} {files : Files} {r : Report}
  {as : List Action} {rs ss starts suffix : ByteArray} {release : Bool}
  {ctx : Gkr.Generated.Context} {cs : List Gkr.Config} {c : Gkr.Config}
  {s post : Gkr.Layer} {m : Gkr.EndRounds} {fin : Gkr.Segment} {es : List Event}

private theorem rewrap (d : Seed) (msg : Words) :
    Blake.hashes.chain ⟨(List.ofFn d.get).toArray⟩ msg = Blake.hashes.chain d msg := by
  change Blake.hashes.chain (VerifierReads.seedOf d.get) msg = _
  simp only [Blake.hashes,GkrReads.seed_get]

attribute [local irreducible] Blake.hashes TranscriptSteps.check GkrVisible.replay
  GkrDigestSteps.run ReleaseStream.check GkrDigestSteps.keyAt GkrDigestSteps.outAt

/-- Only unpadded coefficients and the digest opcode. -/
def requests : Nat → Words → List Command
  | 0,_ => []
  | n+1,u => .commit (u.take 24) :: .digest :: requests n (u.drop 24)

def program : List Gkr.Config → Words → List Command
  | [],_ => []
  | c::cs,u =>
    let rest := u.drop 576
    requests 24 u ++ .commit (rest.take c.count) :: .raw 0 1 :: program cs (rest.drop c.count)

/-- The first 48 commands are already established by GkrVisible.
The only new comparison starts at the layer-3 evaluation commitment. -/
def check (u : Words) (actions : List Action) : Bool :=
  decide (((actions.drop 656).take 152).map command =
    (program Gkr.stages (u.drop 10499)).drop 48)

def pair (z : Call) : List Action := [.commit (List.ofFn z.1.1) z.1.2,.digest (List.ofFn z.2)]

def pairs (n : Nat) (d : Seed) (u : Words) := (calls n d u).flatMap pair

def opening (d : Seed) (v : Words) : List Action :=
  [.commit (List.ofFn d.get) v,.raw 0 1 (List.ofFn (Blake.hashes.chain d v).get)]

def script : List Gkr.Config → Seed → Words → List Action
  | [],_,_ => []
  | c::cs,d,u =>
    let last := commits 24 d u
    let rest := u.drop 576
    let v := rest.take c.count
    pairs 24 d u ++ (opening last v ++
      script cs (Blake.hashes.chain last v) (rest.drop c.count))

private theorem length_pairs (n : Nat) (d : Seed) (u : Words) :
    (pairs n d u).length = 2*n := by
  induction n generalizing d u with
  | zero => rfl
  | succ n ih =>
    change (pair _ ++ pairs n (Blake.hashes.chain d (u.take 24)) (u.drop 24)).length = _
    rw [List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    rfl

private theorem commands_pairs (n : Nat) (d : Seed) (u : Words) :
    (pairs n d u).map command = requests n u := by
  induction n generalizing d u with
  | zero => rfl
  | succ n ih =>
    rw [requests,← ih (Blake.hashes.chain d (u.take 24)) (u.drop 24)]
    rfl

theorem commands (cs : List Gkr.Config) (d : Seed) (u : Words) :
    (script cs d u).map command = program cs u := by
  induction cs generalizing d u with
  | nil => rfl
  | cons c cs ih =>
    rw [script,program,List.map_append,commands_pairs,List.map_append,ih]
    rfl

private theorem run_pairs (n : Nat) (d : Seed) (u : Words) (k : Nat)
    (tail : List Action) (t : Words)
    (run : TranscriptSteps.run w k (List.ofFn (commits n d u).get) tail = some t) :
    TranscriptSteps.run w k (List.ofFn d.get) (pairs n d u ++ tail) = some t := by
  induction n generalizing d u with
  | zero => exact run
  | succ n ih =>
    rw [commits] at run
    have len : (u.take 24).length < 2^32 := by rw [List.length_take]; omega
    have a : TranscriptSteps.transition w k (List.ofFn d.get)
        (.commit (List.ofFn d.get) (u.take 24)) =
        some (List.ofFn (Blake.hashes.chain d (u.take 24)).get) := by
      simp only [TranscriptSteps.transition,rewrap,guard,Bool.and_eq_true,beq_iff_eq,
        List.length_ofFn,decide_eq_true_eq,len, and_self,↓reduceIte,Option.bind_eq_bind]
      rfl
    have b (z : Seed) : TranscriptSteps.transition w k (List.ofFn z.get)
        (.digest (List.ofFn z.get)) = some (List.ofFn z.get) := by
      simp [TranscriptSteps.transition]
    simp only [pairs,calls,List.flatMap_cons,pair,List.cons_append,List.nil_append,
      TranscriptSteps.run,a,Option.bind_eq_bind,Option.bind_some,Action.inc,Nat.add_zero,b]
    exact ih _ _ run

private theorem run_open (d : Seed) (v : Words) (k : Nat) (tail : List Action) (t : Words)
    (len : v.length < 2^32)
    (run : TranscriptSteps.run w (k+1) (List.ofFn (Blake.hashes.chain d v).get) tail = some t) :
    TranscriptSteps.run w k (List.ofFn d.get) (opening d v ++ tail) = some t := by
  have a : TranscriptSteps.transition w k (List.ofFn d.get) (.commit (List.ofFn d.get) v) =
      some (List.ofFn (Blake.hashes.chain d v).get) := by
    simp only [TranscriptSteps.transition,rewrap,guard,Bool.and_eq_true,beq_iff_eq,
        List.length_ofFn,decide_eq_true_eq,len, and_self,↓reduceIte,Option.bind_eq_bind]
    rfl
  have b (z : Seed) : TranscriptSteps.transition w k (List.ofFn z.get)
      (.raw 0 1 (List.ofFn z.get)) = some (List.ofFn z.get) := by
    simp [TranscriptSteps.transition,guard]
  simp only [opening,List.cons_append,List.nil_append,TranscriptSteps.run,a,Option.bind_eq_bind,
    Option.bind_some,Action.inc,Nat.add_zero,b]
  exact run

private theorem width (g : Gkr.Generated.Checked cache Blake.hashes ctx c s es m xs ys post) :
    (stream true es).length = 576 ∧ (xs ++ ys).length = c.count ∧ c.count < 2^32 := by
  obtain ⟨_,_,_,split,_,_,wide,_,_,done⟩ := Gkr.rounds_width g.transcript
  cases done
  rw [List.append_nil] at split
  rw [← split,g.inputPoint] at wide
  refine ⟨wide,?_,?_⟩
  · rw [List.length_append,g.regular,g.extra,Gkr.Config.count,Nat.add_mul]
  · exact of_decide_eq_true (List.all_eq_true.mp (show Gkr.stages.all (fun j => decide (j.count < 2^32)) = true
      by decide +kernel) c g.config)

private theorem stage (g : Gkr.Generated.Checked cache Blake.hashes ctx c s es m xs ys post)
    (cs : List Gkr.Config) (tail : Words) :
    let u := stream true es ++ ((xs ++ ys) ++ tail)
    script (c::cs) s.seed u = pairs 24 s.seed u ++
      (opening m.seed (xs ++ ys) ++ script cs post.seed tail) := by
  have h := GkrReads.commits_walk g.transcript ((xs ++ ys) ++ tail)
  rw [g.inputPoint] at h
  dsimp only
  rw [script,h.1,h.2.2,List.take_left' (width g).2.1,List.drop_left' (width g).2.1,g.next]
  rfl

theorem execute (chain : Gkr.Generated.Chain cache Blake.hashes ctx cs s es fin)
    (tail : Words) (k : Nat) :
    TranscriptSteps.run w k (List.ofFn s.seed.get) (script cs s.seed (stream true es ++ tail)) =
      some (List.ofFn fin.layer.seed.get) := by
  induction chain generalizing k with
  | empty => rfl
  | @step c s front m xs ys post cs rest final g _ ih =>
    have h := GkrReads.commits_walk g.transcript ((xs ++ ys) ++ (stream true rest ++ tail))
    rw [g.inputPoint] at h
    rw [stream_cat,stream_cat,explicit_stream,List.append_assoc,List.append_assoc,stage g]
    apply run_pairs
    rw [h.1]
    apply run_open _ _ _ _ _ ((width g).2.1.trans_lt (width g).2.2)
    have seed : Blake.hashes.chain m.seed (xs ++ ys) = post.seed := by rw [g.next]; rfl
    rw [seed]
    exact ih _

/-- Each chronological occurrence contributes exactly two actions. -/
private theorem pair_at {zs : Past} {i : Nat} {z : Call}
    (hit : zs[i]? = some z) :
    (zs.flatMap pair)[2*i]? = some (.commit (List.ofFn z.1.1) z.1.2) ∧
    (zs.flatMap pair)[2*i+1]? = some (.digest (List.ofFn z.2)) := by
  induction zs generalizing i with
  | nil => simp at hit
  | cons a zs ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hit
      exact ⟨rfl,rfl⟩
    | succ i =>
      have e := ih (i:=i) hit
      simp only [List.flatMap_cons,pair,List.cons_append,List.nil_append,Nat.mul_succ,
        List.getElem?_cons_succ]
      exact e

private theorem first48 (d : Seed) (u : Words)
    (known : ∀ i : Fin 24, ∃ z : Call, (calls 24 d u)[i.val]? = some z ∧
      ∃ tail, as = as.take (608+2*i.val) ++ .commit (List.ofFn z.1.1) z.1.2 ::
        .digest (List.ofFn z.2) :: tail)
    (size : as.length = 1894) :
    (as.drop 608).take 48 = pairs 24 d u := by
  have len : ((as.drop 608).take 48).length = 48 := by
    rw [List.length_take,List.length_drop,size]
    rfl
  apply List.ext_getElem (len.trans (length_pairs 24 d u).symm)
  intro j hj hk
  have lt : j < 48 := by omega
  let i : Fin 24 := ⟨j/2,by omega⟩
  obtain ⟨z,atZ,tail,eq⟩ := known i
  obtain ⟨a,b⟩ := pair_at atZ
  have n : (as.take (608+2*i.val)).length = 608+2*i.val := by
    rw [List.length_take,size,Nat.min_eq_left (by omega)]
  have e : (as.drop (608+2*i.val)) =
      .commit (List.ofFn z.1.1) z.1.2 :: .digest (List.ofFn z.2) :: tail := by
    exact (congrArg (List.drop (608+2*i.val)) eq).trans (List.drop_left' n)
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj,← List.getElem?_eq_getElem hk,
    List.getElem?_take_of_lt lt,List.getElem?_drop,pairs]
  have cases' : j = 2*i.val ∨ j = 2*i.val+1 := by dsimp [i]; omega
  rcases cases' with h|h
  · rw [h,a]
    rw [← Nat.add_zero (608+2*i.val),← List.getElem?_drop (i:=608+2*i.val) (j:=0),e]
    rfl
  · rw [h,b,← Nat.add_assoc]
    rw [← List.getElem?_drop (i:=608+2*i.val) (j:=1),e]
    rfl

private theorem whole_inputs (d : Seed) (u : Words)
    (first : (as.drop 608).take 48 = pairs 24 d (u.drop 10499))
    (ext : check u as = true) :
    ((as.drop 608).take 200).map command = program Gkr.stages (u.drop 10499) := by
  have l : (requests 24 (u.drop 10499)).length = 48 := by
    rw [← commands_pairs 24 d,List.length_map,length_pairs]
  have a := congrArg (List.map command) first
  rw [commands_pairs] at a
  have rest := of_decide_eq_true ext
  rw [← List.take_append_drop 48 ((as.drop 608).take 200),List.take_take,List.drop_take,
    List.drop_drop,List.map_append]
  change ((as.drop 608).take 48).map command ++ ((as.drop 656).take 152).map command = _
  rw [a,rest]
  have aff : (program Gkr.stages (u.drop 10499)).take 48 = requests 24 (u.drop 10499) := by
    rw [Gkr.stages,program,List.take_left' l]
  rw [← aff,List.take_append_drop]

variable {d : WhirLocal.Draws.WordsRead} {rows : Past} {t : Words}

private theorem startAt (ok : GkrVisible.replay release wire files rs ss =
      some (r,d,rows,as,t)) :
    ReleaseStream.check wire files = some r ∧
    TranscriptSteps.check r.a.stream rs ss = some (as,t) ∧
    ∃ x : Site r.tr.events 0, GkrDigestSteps.Bound r (bytes rs) (bytes ss) rows x ∧
      reads (as.take 608) = 47 ∧
      TranscriptSteps.run r.a.stream 0 [] (as.take 608) = some (List.ofFn x.cut.s.seed.get) ∧
      (as.drop 608).take 48 = pairs 24 x.cut.s.seed (r.a.stream.drop 10499) := by
  obtain ⟨run,log,pos⟩ := GkrVisible.replay_iff.mp ok
  obtain ⟨x,b,_,_,_,hits⟩ := GkrVisible.physical run log pos
  have common := (GkrDigestSteps.bind run).1
  have eq := (GkrReads.start_eq x common b.pos).2
  have callsEq : rows = calls 24 x.cut.s.seed (r.a.stream.drop 10499) := by
    rw [eq,b.agrees]; rfl
  have zero := (GkrVisible.direct_at b 0).1
  rw [callsEq] at zero
  have seed : (GkrDigestSteps.keyAt (bytes ss) 0).1 = x.cut.s.seed.get := by
    exact (congrArg (fun z : Call => z.1.1) (Option.some.inj zero)).symm
  refine ⟨common,log,x,b,(GkrVisible.placed pos 0).2.1,?_,first48 _ _ ?_ ?_⟩
  · have start := (hits 0).1
    rw [← seed]
    exact start
  · intro i
    rw [← callsEq]
    exact ⟨_,(GkrVisible.direct_at b i).1,(hits i).2.1⟩
  · exact (of_decide_eq_true (TranscriptSteps.evidence log).2.1).1

/-- The event cut and layer are recovered from this receipt. The very
last layer seed is also the seed supplied to the WHIR work reader. -/
structure Main (r : Report) (as : List Action) (x : Site r.tr.events 0)
    (body stop : List Event) (fin : Gkr.Segment) : Prop where
  start : (stream true x.cut.pre).length = 10499
  events : r.tr.events = x.cut.pre ++ (body ++ stop)
  chain : Gkr.Generated.Chain cache Blake.hashes (Gkr.Generated.derive x.header x.batch)
    Gkr.stages x.cut.s body fin
  streamEq : r.a.stream.drop 10499 = stream true body ++ stream true stop
  actions : (as.drop 608).take 200 = script Gkr.stages x.cut.s.seed (r.a.stream.drop 10499)
  state : TranscriptSteps.run r.a.stream 47 (List.ofFn x.cut.s.seed.get)
    ((as.drop 608).take 200) = some (List.ofFn fin.layer.seed.get)
  origin : reads (as.take 608) = 47 ∧ ((as.take 608).filterMap GkrVisible.ticket).length = 291
  whir : GkrReads.whirSeed x.header x.batch r.a.stream = fin.layer.seed

private theorem unique_script (log : TranscriptSteps.check w rs ss = some (as,t))
    (seen : reads (as.take 608) = 47)
    (start : TranscriptSteps.run w 0 [] (as.take 608) = some (List.ofFn s.seed.get))
    (chain : Gkr.Generated.Chain cache Blake.hashes ctx Gkr.stages s es fin)
    (tail : Words) (part : w.drop 10499 = stream true es ++ tail)
    (first : (as.drop 608).take 48 = pairs 24 s.seed (w.drop 10499))
    (ext : check w as = true) :
    (as.drop 608).take 200 = script Gkr.stages s.seed (w.drop 10499) ∧
    TranscriptSteps.run w 47 (List.ofFn s.seed.get) ((as.drop 608).take 200) =
      some (List.ofFn fin.layer.seed.get) := by
  have shape := whole_inputs _ _ first ext
  have eq := List.take_append_drop 608 as
  rw [← eq] at log
  rw [← List.take_append_drop 200 (as.drop 608)] at log
  obtain ⟨_,_,u,v,pre,body,_⟩ := StepBindings.segment log
  have hu := Option.some.inj (pre.symm.trans start)
  rw [hu,seen] at body
  have actual := execute (w:=w) chain tail 47
  rw [← part] at actual
  have same := (StepBindings.unique_run body actual (shape.trans (commands ..).symm)).1
  exact ⟨same,by rw [same]; exact actual⟩

theorem complete (ok : GkrVisible.replay release wire files rs ss =
      some (r,d,rows,as,t)) (ext : check r.a.stream as = true) :
    ReleaseStream.check wire files = some r ∧
    TranscriptSteps.check r.a.stream rs ss = some (as,t) ∧
    ∃ (x : Site r.tr.events 0), ∃ body stop fin,
      GkrDigestSteps.Bound r (bytes rs) (bytes ss) rows x ∧ Main r as x body stop fin ∧
      Gkr.Generated.CacheFacts (Gkr.Generated.derive x.header x.batch) fin.layer ∧
      ∃ (next : VerifierReads.Entry), ∃ later mem, VerifierReads.audit
        (GkrReads.expected x.header x.batch r.a.stream :: next :: later) mem (bytes rs) = true ∧
        next.row.seed = fin.layer.seed.get := by
  obtain ⟨common,log,x,b,n,seed,first⟩ := startAt ok
  obtain ⟨part,stop,last,eq,more,out⟩ := GkrReads.handoff x common b.pos
  let body := x.cut.front ++ ((x.cut.xs ++ x.cut.ys).map Event.explicit ++ part)
  let endSeg : Gkr.Segment := ⟨last.layer,x.cut.last.calls ++ last.calls⟩
  have chain : Gkr.Generated.Chain cache Blake.hashes (Gkr.Generated.derive x.header x.batch)
      Gkr.stages x.cut.s body endSeg := Gkr.Generated.Chain.step x.cut.gate more
  have split : r.tr.events = x.cut.pre ++ (body ++ stop) := by
    conv_lhs => rw [x.cut.record,eq]
    simp only [body,List.append_assoc]
  have input : r.a.stream.drop 10499 = stream true body ++ stream true stop := by
    have a : r.a.stream = stream true r.tr.events := (ReleaseStream.verified common).full
    rw [a,split,stream_cat,List.drop_left' b.pos,stream_cat]
  obtain ⟨actions,state⟩ := unique_script log n seed chain _ input first ext
  obtain ⟨next,later,mem,audit,nextSeed⟩ := b.audit
  refine ⟨common,log,x,body,stop,endSeg,b,⟨b.pos,split,chain,input,actions,state,
    ⟨n,(GkrVisible.placed (GkrVisible.replay_iff.mp ok).2.2 0).2.2.1⟩,out⟩,
    (Gkr.Generated.final_cache chain).2.2,next,later,mem,audit,?_⟩
  rw [nextSeed,out]

/-- One stage inside the generated run. Both cursors refer to the
same events. Compact positions depend on the actual verifier weights. -/
structure Slice (w raw : Words) (as : List Action) (ctx : Gkr.Generated.Context)
    (c : Gkr.Config) (off act : Nat) where
  input : Gkr.Layer
  front : List Event
  last : Gkr.EndRounds
  regular : Words
  extra : Words
  output : Gkr.Layer
  compact : Nat
  fullRest : Words
  rawRest : Words
  gate : Gkr.Generated.Checked cache Blake.hashes ctx c input front last regular extra output
  full : w.drop off = stream true front ++ ((regular ++ extra) ++ fullRest)
  retained : raw.drop compact = stream false front ++ ((regular ++ extra) ++ rawRest)
  observed : (as.drop act).take 50 = pairs 24 input.seed (w.drop off) ++
    opening last.seed (regular ++ extra)

/-- Recover the next claim array including the nontrivial placements
of the two split evaluation buffers. Only the selected prefix of that
array is used by the following Horner initialization. -/
def advance (c : Gkr.Config) (s : Gkr.Layer) (u : Words) : Gkr.Layer :=
  let v := (u.drop 576).take c.count
  let d := Blake.hashes.chain (commits 24 s.seed u) v
  ⟨d,(calls 24 s.seed u).map (fun z => GkrReads.point z.2),
    (Gkr.placement c.idx).map (Ext.get v),GkrReads.point d.get⟩

def before : Nat → List Gkr.Config → Gkr.Layer → Words → Gkr.Layer
  | 0,_,s,_ => s
  | _+1,[],s,_ => s
  | i+1,c::cs,s,u => before i cs (advance c s u) (u.drop (576+c.count))

private theorem advance_eq
    (g : Gkr.Generated.Checked cache Blake.hashes ctx c s es m xs ys post) (tail : Words) :
    advance c s (stream true es ++ ((xs ++ ys) ++ tail)) = post := by
  have facts := GkrReads.commits_walk g.transcript ((xs ++ ys) ++ tail)
  rw [g.inputPoint] at facts
  rw [advance,facts.1,facts.2.1,facts.2.2,List.take_left' (width g).2.1,g.next,
    Gkr.finishStage,← GkrVisit.raw_point]
  rfl

private theorem locate (ch : Gkr.Generated.Chain cache Blake.hashes ctx cs s es fin)
    (u v : Words) (i : Nat) (atC : cs[i]? = some c) :
    ∃ z : Slice (stream true es ++ u) (stream false es ++ v)
      (script cs s.seed (stream true es ++ u)) ctx c (span (cs.take i)) (50*i),
      z.input = before i cs s (stream true es ++ u) ∧
      ∃ a b, es = a ++ (z.front ++ ((z.regular ++ z.extra).map Event.explicit ++ b)) ∧
        z.compact = (stream false a).length := by
  induction ch generalizing i with
  | empty => simp at atC
  | @step a s front m xs ys post cs rest last gate _ ih =>
    let vs := xs ++ ys
    let tail := stream true rest ++ u
    let small := stream false rest ++ v
    have len : (stream true front ++ vs).length = 576 + a.count := by
      rw [List.length_append,(width gate).1,(width gate).2.1]
    rw [stream_cat,stream_cat,stream_cat,stream_cat,explicit_stream,explicit_stream,
      List.append_assoc (stream true front),List.append_assoc (xs ++ ys) _ u,
      List.append_assoc (stream false front),List.append_assoc (xs ++ ys) _ v,stage gate]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj atC
      refine ⟨⟨s,front,m,xs,ys,post,0,tail,small,gate,rfl,rfl,?_⟩,rfl,[],rest,rfl,rfl⟩
      rw [← List.append_assoc]
      exact List.take_left' (by rw [List.length_append,length_pairs]; rfl)
    | succ i =>
      obtain ⟨sl,prev,a0,b0,parts,cursorEq⟩ := ih i atC
      let pre := stream false front ++ vs
      have off : span ((a::cs).take (i+1)) = 576 + a.count + span (cs.take i) := by
        rw [List.take_succ_cons,span,List.map_cons,List.sum_cons]; rfl
      let first := pairs 24 s.seed (stream true front ++ (vs ++ tail)) ++ opening m.seed vs
      have size : first.length = 50 := by
        rw [show first = pairs 24 s.seed (stream true front ++ (vs ++ tail)) ++
          opening m.seed vs from rfl,List.length_append,length_pairs]
        rfl
      rw [off,← List.append_assoc (stream true front) (xs ++ ys),
        ← List.append_assoc (stream false front) (xs ++ ys)]
      refine ⟨⟨sl.input,sl.front,sl.last,sl.regular,sl.extra,sl.output,pre.length + sl.compact,
        sl.fullRest,sl.rawRest,sl.gate,?_,?_,?_⟩,?_,front ++ (vs.map Event.explicit ++ a0),b0,?_,?_⟩
      · rw [← List.drop_drop,List.drop_left' len]
        exact sl.full
      · rw [← List.drop_drop,List.drop_left]
        exact sl.retained
      · rw [← List.drop_drop (j:=576+a.count),List.drop_left' len,Nat.mul_succ,
          Nat.add_comm (50*i),← List.drop_drop,← List.append_assoc,
          List.append_assoc (stream true front) (xs ++ ys),List.drop_left' size]
        exact sl.observed
      · change sl.input = _
        rw [before,← List.drop_drop (j:=576),List.append_assoc (stream true front) (xs ++ ys),
          advance_eq gate,List.drop_left' (width gate).1,List.drop_left' (width gate).2.1]
        exact prev
      · change front ++ (vs.map Event.explicit ++ rest) = (front ++ (vs.map Event.explicit ++ a0)) ++
          (sl.front ++ ((sl.regular ++ sl.extra).map Event.explicit ++ b0))
        conv_lhs => rw [parts]
        simp only [List.append_assoc]
      · change pre.length + sl.compact = _
        rw [cursorEq,stream_cat,stream_cat,explicit_stream,← List.append_assoc]
        exact (List.length_append).symm

def offset (j : Fin 4) := 10499 + span (Gkr.stages.take j.val)
def cursor (j : Fin 4) := 608 + 50*j.val

theorem layout :
    (List.finRange 4).map offset = [10499,11171,11897,12935] ∧
    (List.finRange 4).map cursor = [608,658,708,758] ∧
    (List.finRange 4).map (fun j => ((config j).idx,(config j).used,(config j).count)) =
      [(3,10,96),(2,16,150),(1,25,462),(0,72,756)] := by decide +kernel

variable {x : Site r.tr.events 0} {body stop : List Event}

theorem Main.located (h : Main r as x body stop fin) (j : Fin 4) :
    ∃ z : Slice r.a.stream r.tr.retained as (Gkr.Generated.derive x.header x.batch)
      (config j) (offset j) (cursor j),
      z.input = before j.val Gkr.stages x.cut.s (r.a.stream.drop 10499) ∧
      ∃ a b, r.tr.events = a ++ (z.front ++ ((z.regular ++ z.extra).map Event.explicit ++ b)) ∧
        z.compact = (stream false a).length := by
  have raw : r.tr.retained.drop x.pre.length = stream false body ++ stream false stop := by
    change (stream false r.tr.events).drop (stream false x.cut.pre).length = _
    conv_lhs => rhs; rw [h.events,stream_cat,stream_cat]
    rw [List.drop_left]
  have e := locate h.chain (stream true stop) (stream false stop) j.val (StageBinding.config_at j)
  rw [← h.streamEq,← raw,← h.actions] at e
  obtain ⟨z,eqInput,a,b,parts,compactEq⟩ := e
  refine ⟨⟨z.input,z.front,z.last,z.regular,z.extra,z.output,x.pre.length+z.compact,
    z.fullRest,z.rawRest,z.gate,?_,?_,?_⟩,eqInput,x.cut.pre ++ a,b ++ stop,?_,?_⟩
  · rw [offset,← List.drop_drop]
    exact z.full
  · rw [← List.drop_drop]
    exact z.retained
  · have eq := z.observed
    rw [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega),List.drop_drop] at eq
    exact eq
  · conv_lhs => rw [h.events,parts]
    simp only [List.append_assoc]
  · change x.pre.length + z.compact = _
    rw [compactEq,stream_cat,List.length_append]
    rfl

/-! Indexed provenance from the walk. This includes the actual accepted
endpoint guard and the next claim and equality factor. -/
open Syscoin.BabyBear6.E39610A6 (L)

def nextStep (f : Frame) := Gkr.step Blake.hashes f.seed f.p f.msg

structure At (ps : List Ext.Elem) (d : Seed) (m : Gkr.EndRounds)
    (wide compact : Words) (i : Nat) (f : Frame) : Prop where
  coordinate : ps[i]? = some f.p
  request : m.calls[i]? = some f.req
  seed : f.seed = commits i d wide
  message : f.msg = (wide.drop (24*i)).take 24
  size : f.msg.length = 24
  reconstructed : f.msg = StageBinding.expand f.req
    ((compact.drop (Gkr.expense (m.calls.take i))).take (Gkr.kept f.req))
  endpoint : Gkr.roundOK f.req f.msg = true
  challenge : m.point[i]? = some (nextStep f).2.1
  next : (m.calls ++ [m.req])[i+1]? = some (nextStep f).2.2

private theorem first_request {ps : List Ext.Elem} {seed : Seed} {q : Gkr.Request}
    (walk : Walk cache (Gkr.rounds Blake.hashes ps seed q Plan.done) es m) :
    (m.calls ++ [m.req])[0]? = some q := by
  cases ps with
  | nil =>
    rw [Gkr.rounds] at walk
    cases walk
    rfl
  | cons p ps =>
    obtain ⟨_,_,_,_,_,_,_,_,first,last⟩ := Gkr.rounds_width walk
    cases last
    have a := first (List.cons_ne_nil _ _)
    cases e : m.calls with
    | nil => rw [e] at a; contradiction
    | cons r rs => rw [e] at a; exact a

private theorem scan_at (terms : Terms) (prior : List L) {ps : List Ext.Elem}
    {seed : Seed} {q : Gkr.Request} (wide raw : Words)
    (walk : Walk cache (Gkr.rounds Blake.hashes ps seed q Plan.done) es m)
    (i : Nat) (lt : i < ps.length) :
    ∃ f : Frame,
      (Gkr.Local.scan Blake.hashes terms ps seed q prior (stream true es))[i]? =
        some (f,f.draw Blake.hashes) ∧
      At ps seed m (stream true es ++ wide) (stream false es ++ raw) i f := by
  induction ps generalizing i es m q seed prior with
  | nil => contradiction
  | cons p ps ih =>
    rw [Gkr.rounds] at walk
    obtain ⟨head,_,rfl,len,expand,size,next⟩ := StageBinding.coefficient_reads walk
    obtain ⟨ok,after⟩ := splitGuard next
    obtain ⟨last,part,_,rfl,more,finish⟩ := Gkr.Generated.isolate _ _ _ _ after
    cases finish
    rw [List.append_nil,stream_cat,stream_cat,List.append_assoc,List.append_assoc,
      Gkr.Local.scan,List.take_left' size,List.drop_left' size]
    cases i with
    | zero =>
      let f : Frame := ⟨terms,prior,q,seed,p,ps,stream true head⟩
      refine ⟨f,rfl,⟨rfl,rfl,rfl,?_,size,?_,ok,rfl,first_request more⟩⟩
      · exact (List.take_left' size).symm
      · change stream true head = StageBinding.expand q
          ((stream false head ++ _).take (Gkr.kept q))
        rw [List.take_left' len,expand]
    | succ i =>
      obtain ⟨f,sample,h⟩ := ih (prior ++ [Host.Tower.decode
        (Gkr.step Blake.hashes seed p (stream true head)).2.1]) more i (Nat.lt_of_succ_lt_succ lt)
      refine ⟨f,sample,⟨h.coordinate,h.request,?_,?_,h.size,?_,h.endpoint,h.challenge,h.next⟩⟩
      · rw [commits,List.take_left' size,List.drop_left' size]
        exact h.seed
      · rw [Nat.mul_succ,Nat.add_comm (24*i),← List.drop_drop,List.drop_left' size]
        exact h.message
      · change f.msg = StageBinding.expand f.req (((stream false head ++ _).drop
          (Gkr.expense ((q :: last.calls).take (i+1)))).take (Gkr.kept f.req))
        rw [List.take_succ_cons,Gkr.expense_cons,← List.drop_drop,List.drop_left' len]
        exact h.reconstructed

variable {raw : Words} {off act : Nat}

def Slice.scan (z : Slice w raw as ctx c off act) (terms : Terms) :=
  Gkr.Local.scan Blake.hashes terms z.input.point z.input.seed
    (Gkr.select c z.input).request [] (stream true z.front)

def roundCall (f : Frame) : Call :=
  ((f.seed.get,f.msg),(Blake.hashes.chain f.seed f.msg).get)

/-- Actual sumcheck input, coefficient order, checked endpoint, physical
commit, all eight digest words and the reduced challenge used for Horner. -/
structure Executed (z : Slice w raw as ctx c off act) (terms : Terms)
    (i : Fin 24) (f : Frame) : Prop where
  frame : (z.scan terms)[i.val]? = some (f,f.draw Blake.hashes)
  data : At z.input.point z.input.seed z.last (w.drop off) (raw.drop z.compact) i.val f
  full : (w.drop (off+24*i.val)).take 24 = f.msg
  compact : f.msg = StageBinding.expand f.req
    ((raw.drop (z.compact+Gkr.expense (z.last.calls.take i.val))).take (Gkr.kept f.req))
  key : (calls 24 z.input.seed (w.drop off))[i.val]? = some (roundCall f)
  commit : as[act+2*i.val]? = some (.commit (List.ofFn f.seed.get) f.msg)
  digest : as[act+2*i.val+1]? = some (.digest (List.ofFn (roundCall f).2))
  lane : f.draw Blake.hashes = GkrReads.rawLane (roundCall f).2
  point : z.output.point[i.val]? = some (GkrReads.point (roundCall f).2)
  updated : (z.last.calls ++ [z.last.req])[i.val+1]? =
    some ⟨Ext.horner (Ext.group 4 f.msg) (GkrReads.point (roundCall f).2),
      Gkr.equalityFactor f.p (GkrReads.point (roundCall f).2)⟩

private theorem in_slice {k : Nat} {a : Action} {l : List Action}
    (eq : (as.drop act).take 50 = l) (lt : k < 50) (hit : l[k]? = some a) :
    as[act+k]? = some a := by
  rw [← eq,List.getElem?_take_of_lt lt,List.getElem?_drop] at hit
  exact hit

theorem Slice.index (z : Slice w raw as ctx c off act) (terms : Terms) (i : Fin 24) :
    ∃ f, Executed z terms i f := by
  obtain ⟨f,obs,atF⟩ := scan_at terms [] ((z.regular ++ z.extra) ++ z.fullRest)
    ((z.regular ++ z.extra) ++ z.rawRest) z.gate.transcript i.val (by rw [z.gate.inputPoint]; exact i.isLt)
  rw [← z.full,← z.retained] at atF
  have call : (calls 24 z.input.seed (w.drop off))[i.val]? = some (roundCall f) := by
    rw [roundCall,atF.seed,atF.message]
    exact GkrReads.at_round _ _ _ _ i.isLt
  obtain ⟨a,b⟩ := pair_at call
  have len := length_pairs 24 z.input.seed (w.drop off)
  have pt : GkrReads.point (roundCall f).2 = (nextStep f).2.1 := GkrVisit.raw_point _
  refine ⟨f,obs,atF,?_,?_,call,?_,?_,rfl,?_,?_⟩
  · rw [← List.drop_drop,← atF.message]
  · rw [← List.drop_drop]
    exact atF.reconstructed
  · apply in_slice z.observed (by omega)
    rw [List.getElem?_append_left (by omega)]
    exact a
  · rw [Nat.add_assoc]
    apply in_slice z.observed (by omega)
    rw [List.getElem?_append_left (by omega)]
    exact b
  · rw [z.gate.next,pt]
    exact atF.challenge
  · rw [pt]
    exact atF.next

private theorem app (a b : Words) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b :=
  List.flatMap_append

private theorem size_bytes (u : Words) : (bytesOf u).length = 4*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (NC4.Sparse.le a ++ bytesOf u).length = _
    rw [List.length_append,show (NC4.Sparse.le a).length = 4 from rfl,ih,List.length_cons]
    omega

private theorem proof_slice {n k : Nat} {msg : Words}
    (eq : (w.drop n).take k = msg) (size : msg.length = k) (pos : 0 < k) :
    ((bytesOf w).drop (4*n)).take (4*k) = bytesOf msg := by
  have len := congrArg List.length eq
  rw [List.length_take,List.length_drop,size] at len
  have cut : w = w.take n ++ (msg ++ (w.drop n).drop k) := by
    rw [← eq,List.take_append_drop,List.take_append_drop]
  rw [cut,app,app,List.drop_left' (by rw [size_bytes,List.length_take,Nat.min_eq_left (by omega)]),
    List.take_left' (by rw [size_bytes,size])]

/-- Payload starts after the three LE32 header words and eight seed
words of this physical step. The cursor counts all preceding records. -/
def byteOffset (as : List Action) (j : Nat) :=
  (bytesOf (TranscriptSteps.steps 0 (as.take j))).length + 44

private theorem step_bytes {j k : Nat} {seed msg : Words}
    (log : TranscriptSteps.check w rs ss = some (as,t))
    (hit : as[j]? = some (.commit seed msg)) (len : seed.length = 8) (size : msg.length = k) :
    ((bytes ss).drop (byteOffset as j)).take (4*k) = bytesOf msg := by
  have eq := List.take_append_drop (j+1) as
  rw [List.take_add_one,hit,Option.toList_some,List.append_assoc,List.singleton_append] at eq
  have h := (TranscriptSteps.in_order (pre:=as.take j) (eq.symm ▸ log)).2
  let head : Words :=
    [0,BitVec.ofNat 32 (reads (as.take j)),BitVec.ofNat 32 msg.length] ++ seed
  have n : (bytesOf head).length = 44 := by
    rw [size_bytes,show head.length = 11 by simp [head,len]]
  rw [TranscriptSteps.Action.step,List.append_assoc,app,app,app] at h
  rw [byteOffset,h,← List.drop_drop,List.drop_left,List.append_assoc,List.drop_left' n,
    List.take_left' (by rw [size_bytes,size])]

/-- Direct equality of the 96 committed bytes in the terminal proof
and unpadded Rust action. There is no digest equality hypothesis. -/
theorem Executed.bytes_eq {z : Slice r.a.stream raw as ctx c off act} {terms : Terms}
    {i : Fin 24} {f : Frame} (e : Executed z terms i f)
    (common : ReleaseStream.check wire files = some r)
    (log : TranscriptSteps.check r.a.stream rs ss = some (as,t)) :
    (files.full.drop (4*(off+24*i.val))).take 96 = bytesOf f.msg ∧
    ((bytes ss).drop (byteOffset as (act+2*i.val))).take 96 = bytesOf f.msg := by
  rw [← NC4.Sparse.bytes_words (ReleaseStream.verified common).parsed.stream]
  exact ⟨proof_slice e.full e.data.size (by decide),
    step_bytes log e.commit List.length_ofFn e.data.size⟩

/-- Regular and extra words share a single commitment. The next
batching challenge is read from the whole raw block. No extra
transcript advance occurs between these operations. -/
theorem Slice.openings (z : Slice w raw as ctx c off act) :
    let v := z.regular ++ z.extra
    (w.drop (off+576)).take c.count = v ∧
    z.output = advance c z.input (w.drop off) ∧
    as[act+48]? = some (.commit (List.ofFn z.last.seed.get) v) ∧
    as[act+49]? = some (.raw 0 1 (List.ofFn z.output.seed.get)) ∧
    z.output.base = GkrReads.point z.output.seed.get ∧
    z.output.claims = (Gkr.placement c.idx).map (Ext.get v) := by
  have eq := z.observed
  have n := length_pairs 24 z.input.seed (w.drop off)
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← List.drop_drop,z.full,List.drop_left' (width z.gate).1,
      List.take_left' (width z.gate).2.1]
  · rw [z.full,advance_eq z.gate]
  · apply in_slice eq (by decide)
    rw [List.getElem?_append_right n.le,n]
    rfl
  · apply in_slice eq (by decide)
    rw [List.getElem?_append_right (by omega),n,z.gate.next]
    rfl
  · rw [z.gate.next]
    exact (GkrVisit.raw_point _).symm
  · rw [z.gate.next]; rfl

theorem Slice.opening_bytes (z : Slice r.a.stream raw as ctx c off act)
    (common : ReleaseStream.check wire files = some r)
    (log : TranscriptSteps.check r.a.stream rs ss = some (as,t)) :
    (files.full.drop (4*(off+576))).take (4*c.count) = bytesOf (z.regular ++ z.extra) ∧
    ((bytes ss).drop (byteOffset as (act+48))).take (4*c.count) =
      bytesOf (z.regular ++ z.extra) := by
  have pos : 0 < c.count := of_decide_eq_true (List.all_eq_true.mp
    (show Gkr.stages.all (fun a => decide (0 < a.count)) = true by decide +kernel) c z.gate.config)
  have len := (width z.gate).2.1
  rw [← NC4.Sparse.bytes_words (ReleaseStream.verified common).parsed.stream]
  exact ⟨proof_slice z.openings.1 len pos,
    step_bytes log z.openings.2.2.1 List.length_ofFn len⟩

theorem Slice.initial (z : Slice w raw as ctx c off act) :
    Gkr.Generated.claims[c.idx]? = some (List.range c.used) ∧
    z.last.calls[0]? = some ⟨Ext.horner (z.input.claims.take c.used) z.input.base,Ext.one⟩ ∧
    Gkr.kept (Gkr.select c z.input).request = 18 := by
  obtain ⟨_,_,_,_,_,_,_,_,first,done⟩ := Gkr.rounds_width z.gate.transcript
  cases done
  have head := first (by intro no; have := z.gate.inputPoint; rw [no] at this; contradiction)
  refine ⟨z.gate.order,?_,?_⟩
  · rw [← List.head?_eq_getElem?]
    exact head
  · rw [Gkr.kept,Gkr.norm_first]
    rfl

/-- Physical witness of the existing local loss, or a discrepancy
at the generated regular opening. No independent slots or prices
are introduced. Reference terms must be fixed before sampling. -/
theorem Slice.loss_or_opening (z : Slice w raw as ctx c off act) (terms : Terms)
    (wrong : ¬ Gkr.Local.correct terms [] z.input.point (Gkr.select c z.input).request) :
    Host.Tower.decode (Gkr.Generated.accumulator ctx c.idx z.input.base z.regular) ≠
      NativeSampler.Layer.relation terms (z.last.point.map Host.Tower.decode) ∨
    ∃ (i : Fin 24) (f : Frame), Executed z terms i f ∧
      Gkr.Local.loss f (GkrReads.rawLane (roundCall f).2) ∧
      (Finset.univ.filter (Gkr.Local.loss f)).card ≤ 729*4 := by
  by_cases opened : Host.Tower.decode
      (Gkr.Generated.accumulator ctx c.idx z.input.base z.regular) =
        NativeSampler.Layer.relation terms (z.last.point.map Host.Tower.decode)
  · obtain ⟨i,lost⟩ := Gkr.Local.main_loss z.gate terms wrong opened
    obtain ⟨f,e⟩ := z.index terms i
    change Gkr.Local.lost (z.scan terms)[i.val]? at lost
    rw [e.frame] at lost
    exact .inr ⟨i,f,e,by rw [← e.lane]; exact lost,Gkr.Local.round_count f⟩
  · exact .inl opened

/-- If a stopped-table observer implements these occurrences, the
selected component and stage use the original MainIndex. The view
condition is still necessary for a table rather than a byte trace. -/
theorem main_case {n : Nat} {J : Type} (slot : Fin n) (j : Fin 4)
    (z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j))
    (part : ∃ a b, r.tr.events = a ++ (z.front ++ ((z.regular ++ z.extra).map Event.explicit ++ b)))
    (terms : Terms) (wrong : ¬ Gkr.Local.correct terms [] z.input.point
      (Gkr.select (config j) z.input).request)
    (opened : Host.Tower.decode
      (Gkr.Generated.accumulator ctx (config j).idx z.input.base z.regular) =
        NativeSampler.Layer.relation terms (z.last.point.map Host.Tower.decode))
    (view : Gkr.Local.MainIndex n → Gkr.Local.View J) (table : Gkr.Local.Tables J)
    (seen : ∀ i f, Executed z terms i f →
      view ((slot,j),i) table = some (f,GkrReads.rawLane (roundCall f).2)) :
    Gkr.Local.MainCase view table cache r.tr.events := by
  obtain ⟨a,b,split⟩ := part
  refine ⟨(slot,j),Blake.hashes,ctx,config j,z.input,z.front,z.last,z.regular,z.extra,
    z.output,terms,a,b,StageBinding.config_at j,split,z.gate,wrong,opened,?_⟩
  intro i
  obtain ⟨f,e⟩ := z.index terms i
  change view ((slot,j),i) table = (z.scan terms)[i.val]?
  rw [seen i f e,e.frame,e.lane]

/-- The new comparison is blind to the returned digest. The full
replay separately checks it using the chronological incoming seed. -/
theorem replace_digest (u : Words) (as : List Action) (f : Words → Words) :
    check u (as.map (GkrVisible.replaceDigest f)) = check u as := by
  have e : command ∘ GkrVisible.replaceDigest f = command := by
    funext a
    cases a <;> rfl
  rw [check,check,← List.map_drop,← List.map_take,List.map_map,e]

/-- Actual header in the expanded proof, copied return words, and
compressed entry recovered before the first main round. -/
theorem source (x : Site r.tr.events 0) (ok : ReleaseStream.check wire files = some r) :
    x.header = r.a.stream.take 271 ∧
    (∀ i : Fin 8, x.header[128 + 3 * (10 + i.val)]? =
      some (r.a.output ⟨i.val,by omega⟩)) ∧
    ((NC4.Sparse.ManyPilot.decode (wire.drop 4)).bind (GkrOrigin.enter 0)).map
      (fun a => a.compressed.layer) = some x.cut.s ∧
    (r.tr.retained.drop 659).take 960 = x.batch.evals := by
  have head : x.header = r.a.stream.take 271 := by
    rw [(GkrOrigin.tape x ok).2,x.startAt,GkrOrigin.lead,stream_cat,stream_cat,stream_cat,
      explicit_stream]
    simp only [List.append_assoc]
    exact (List.take_left' x.headSize).symm
  refine ⟨head,?_,?_,?_⟩
  · intro i
    rw [head,List.getElem?_take_of_lt (by omega)]
    exact (ReleaseStream.verified ok).copies i
  · rw [(GkrOrigin.tape x ok).1,Option.bind_some,GkrOrigin.recover,Option.map_some,x.layer]
  · have pre := Option.some.inj
      ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified ok).source.1).1.symm.trans
        (GkrOrigin.tape x ok).1)
    have len := (GkrOrigin.batch_slice x).2.2.2
    rw [pre,List.drop_append_of_le_length (by omega),List.take_append_of_le_length
      (by rw [List.length_drop]; omega)]
    exact (GkrOrigin.batch_slice x).2.1

private theorem step_input (s : Gkr.Layer) (u : Words) (i : Nat) (h : cs[i]? = some c) :
    before (i+1) cs s u = advance c (before i cs s u) (u.drop (span (cs.take i))) := by
  induction i generalizing cs s u with
  | zero =>
    cases cs with
    | nil => contradiction
    | cons a cs =>
      obtain rfl : a = c := Option.some.inj h
      rfl
  | succ i ih =>
    cases cs with
    | nil => contradiction
    | cons a cs =>
      rw [before,before,ih _ _ h,List.drop_drop]
      simp only [span,List.take_succ_cons,List.map_cons,List.sum_cons]

/-- The new stage uses the preceding stage's returned points and seed.
The order in its first request is the generated permutation, truncated
to the exact number of participating claims. In particular 77 becomes
72 for the last stage. -/
theorem Main.adjacent (h : Main r as x body stop fin) (j : Fin 3) :
    let a : Fin 4 := j.castSucc
    let b : Fin 4 := j.succ
    let ctx := Gkr.Generated.derive x.header x.batch
    ∃ (z : Slice r.a.stream r.tr.retained as ctx (config a) (offset a) (cursor a))
      (y : Slice r.a.stream r.tr.retained as ctx (config b) (offset b) (cursor b)),
      y.input = z.output ∧
      y.last.calls[0]? = some ⟨Ext.horner
        (((Gkr.placement (config a).idx).map (Ext.get (z.regular ++ z.extra))).take (config b).used)
        (GkrReads.point z.output.seed.get),Ext.one⟩ ∧
      ∀ (terms : Terms) (i : Fin 24), ∃ f, Executed z terms i f ∧
        y.input.point[i.val]? = some (GkrReads.point (roundCall f).2) := by
  obtain ⟨z,prev,_⟩ := h.located j.castSucc
  obtain ⟨y,later,_⟩ := h.located j.succ
  have eq : y.input = z.output := by
    rw [later]
    change before (j.castSucc.val+1) Gkr.stages x.cut.s (r.a.stream.drop 10499) = z.output
    rw [step_input _ _ _ (StageBinding.config_at j.castSucc),
      z.openings.2.1,prev,List.drop_drop]
    rfl
  refine ⟨z,y,eq,?_,?_⟩
  · have init := y.initial.2.1
    rw [eq,z.openings.2.2.2.2.1,z.openings.2.2.2.2.2] at init
    exact init
  · intro terms i
    obtain ⟨f,executed⟩ := z.index terms i
    exact ⟨f,executed,by rw [eq]; exact executed.point⟩

/-- The statement in the register projection, its eight incoming header
locations, and their correspondence to the first eight output words. -/
theorem statement (x : Site r.tr.events 0) (ok : ReleaseStream.check wire files = some r) :
    ReleaseReadback.project files.registers = some (r.tr.answer.digest,r.tr.answer.statement) ∧
    (∀ i : Fin 8, x.header[128 + 3 * (10 + i.val)]? = some (r.tr.answer.statement i)) ∧
    (∀ i : Fin 8, r.a.output ⟨i.val,by omega⟩ = r.tr.answer.statement i) := by
  have output := (ReleaseStream.verified ok).output
  have low : ∀ i : Fin 8, r.a.output ⟨i.val,by omega⟩ = r.tr.answer.statement i := by
    intro i
    have eq := congrArg (fun ws : Words => ws[i.val]?) output
    change (List.ofFn r.a.output)[i.val]? = (V33.NativeRoute.raw r.tr.answer)[i.val]? at eq
    rw [V33.NativeRoute.raw,List.getElem?_append_left (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn,List.getElem_ofFn] at eq
    exact Option.some.inj eq
  refine ⟨(ReleaseStream.layout ok).1,?_,low⟩
  intro i
  rw [(source x ok).2.1 i,low i]

/-- Combined recording API. Only the extra 152 input commands are
compared here. The existing cursor and visible checks supply the
chronology, header, sidecar, and the first 24 physical calls. -/
theorem recording {capture : CursorEvidence.Recording} {q : Request}
    (ok : CursorEvidence.validate release wire files rs ss starts suffix = some capture)
    (matched : VisibleRecording.check capture rs ss suffix = some q)
    (ext : check capture.terminal.cert.report.a.stream capture.terminal.cert.actions = true) :
    let r := capture.terminal.cert.report
    let as := capture.terminal.cert.actions
    ReleaseStream.check wire files = some r ∧
    TranscriptSteps.check r.a.stream rs ss = some (as,capture.terminal.cert.last) ∧
    (release = true → ReleaseStream.release wire files = some r) ∧
    ∃ (x : Site r.tr.events 0), ∃ body stop fin,
      Main r as x body stop fin ∧
      GkrDigestSteps.Bound r (bytes rs) (bytes ss) capture.terminal.calls x ∧
      Gkr.Generated.CacheFacts (Gkr.Generated.derive x.header x.batch) fin.layer ∧
      (∀ i : Fin 8, x.header[128 + 3 * (10 + i.val)]? = some (r.tr.answer.statement i)) ∧
      ∀ j : Fin 4, ∃ z : Slice r.a.stream r.tr.retained as
        (Gkr.Generated.derive x.header x.batch) (config j) (offset j) (cursor j),
        z.input = before j.val Gkr.stages x.cut.s (r.a.stream.drop 10499) ∧
        (∃ a b, r.tr.events = a ++ (z.front ++ ((z.regular ++ z.extra).map Event.explicit ++ b))) ∧
        ∀ (terms : Terms) (i : Fin 24), ∃ f, Executed z terms i f ∧
          (files.full.drop (4*(offset j+24*i.val))).take 96 = bytesOf f.msg ∧
          ((bytes ss).drop (byteOffset as (cursor j+2*i.val))).take 96 = bytesOf f.msg := by
  obtain ⟨common,log,x,body,stop,fin,bound,h,facts,_⟩ :=
    complete (VisibleRecording.parts ok matched).1 ext
  refine ⟨common,log,?_,x,body,stop,fin,h,bound,facts,(statement x common).2.1,?_⟩
  · rintro rfl
    exact CursorEvidence.identity ok
  intro j
  obtain ⟨z,eq,a,b,part,_⟩ := h.located j
  refine ⟨z,eq,⟨a,b,part⟩,?_⟩
  intro terms i
  obtain ⟨f,e⟩ := z.index terms i
  exact ⟨f,e,e.bytes_eq common log⟩

open GkrVisible (ticket emitted nextLane narrow window direct choose routing)
open GkrReads (Key)
open WorkView (Seen)

/-- The evaluation commitment counts as a ticket even though it is
followed by a raw read. No deduplication and no skipped occurrences. -/
def ordinal (j : Fin 4) := 291 + 25*j.val

private theorem ticket_count (xs : Past) :
    reads (xs.flatMap pair) = 0 ∧ ((xs.flatMap pair).filterMap ticket).length = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change ((List.map Action.inc (xs.flatMap pair)).sum = 0 ∧
      ((xs.flatMap pair).filterMap ticket).length = xs.length) at ih
    simp only [List.flatMap_cons,pair,List.cons_append,List.nil_append,reads,List.map_cons,
      Action.inc,List.sum_cons,Nat.zero_add,ih.1,List.filterMap_cons,ticket,List.length_cons,ih.2,
      and_self]

private theorem anchors (h : Main r as x body stop fin) (n : Nat) (hn : n ≤ 4) :
    reads (as.take (608+50*n)) = 47+n ∧
    ((as.take (608+50*n)).filterMap ticket).length = 291+25*n := by
  induction n with
  | zero => exact h.origin
  | succ n ih =>
    obtain ⟨z,_⟩ := h.located ⟨n,by omega⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have eq := z.observed
    change ((as.drop (608+50*n)).take 50) = _ at eq
    obtain ⟨u,v⟩ := ticket_count (calls 24 z.input.seed (r.a.stream.drop
      (offset ⟨n,by omega⟩)))
    rw [GkrReads.count] at v
    rw [Nat.mul_succ,← Nat.add_assoc,List.take_add,eq,pairs]
    constructor
    · unfold reads at u a ⊢
      rw [List.map_append,List.sum_append,List.map_append,List.sum_append,a,u]
      change 47+n+(0+1) = 47+(n+1)
      omega
    · rw [List.filterMap_append,List.length_append,List.filterMap_append,List.length_append,b,v]
      change 291+25*n+(24+1) = 291+25*(n+1)
      omega

private theorem paired_prefix (xs : Past) (n : Nat) :
    (xs.flatMap pair).take (2*n) = (xs.take n).flatMap pair := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.mul_succ,List.take_succ_cons,List.flatMap_cons,pair,
        List.cons_append,List.nil_append,ih]

/-- Actual pre-reply selector at all 96 occurrences. Any values on
the previous keys give the same selection. Both remaining limbs are
computed from the pre-reply input, independently of the journal. -/
theorem Main.selected (h : Main r as x body stop fin) (j : Fin 4)
    {z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j)}
    {terms : Terms} {i : Fin 24} {f : Frame} (e : Executed z terms i f) :
    let pre := as.take (cursor j + 2*i.val)
    let ks := (pre.filterMap ticket).reverse
    let k := (roundCall f).1
    as[cursor j + 2*i.val]? = some (.commit (List.ofFn k.1) k.2) ∧
    reads pre = 47+j.val ∧ ks.length = ordinal j+i.val ∧
    choose direct (ordinal j) ks k = some k ∧
    (∀ hist : Seen Key, hist.map Prod.fst = ks →
      (routing direct (ordinal j)).select hist k = some k) ∧
    ∀ p : Fin 2, GkrVisible.tailWord k p = (roundCall f).2 ⟨p.val+6,by omega⟩ := by
  obtain ⟨a,b⟩ := anchors h j.val j.isLt.le
  let xs := calls 24 z.input.seed (r.a.stream.drop (offset j))
  have len : xs.length = 24 := GkrReads.count ..
  have pre : as.take (cursor j + 2*i.val) =
      as.take (cursor j) ++ (xs.take i.val).flatMap pair := by
    have short := congrArg (List.take (2*i.val)) z.observed
    rw [List.take_take,Nat.min_eq_left (by omega),List.take_append_of_le_length
      (by rw [length_pairs]; omega),pairs,paired_prefix] at short
    rw [List.take_add,short]
  obtain ⟨u,v⟩ := ticket_count (xs.take i.val)
  rw [List.length_take,len,Nat.min_eq_left i.isLt.le] at v
  have size : ((as.take (cursor j + 2*i.val)).filterMap ticket).reverse.length =
      ordinal j+i.val := by
    rw [pre,List.length_reverse,List.filterMap_append,List.length_append,v,ordinal,cursor,b]
  have pick : choose direct (ordinal j)
      ((as.take (cursor j + 2*i.val)).filterMap ticket).reverse (roundCall f).1 =
        some (roundCall f).1 := by
    simp only [choose,GkrVisible.count,direct,List.filterMap_some,size]
    rw [ite_eq_left (by omega)]
  refine ⟨e.commit,?_,size,pick,?_,?_⟩
  · unfold reads at u a ⊢
    rw [pre,List.map_append,List.sum_append,cursor,a,u,Nat.add_zero]
  · intro hist eq
    simp only [routing,eq]
    exact pick
  · intro p
    simp only [GkrVisible.tailWord,GkrVisible.response,roundCall,Blake.hashes,GkrReads.seed_get]

private theorem drop_emitted (as tail : List Action) :
    (emitted (as ++ tail)).drop (as.filterMap ticket).length = emitted tail := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases e : ticket a <;>
      simp only [List.cons_append,List.filterMap_cons,e,emitted,List.length_cons,
        List.drop_succ_cons,ih]

private theorem emitted_pairs (xs : Past) (tail : List Action) :
    emitted (xs.flatMap pair ++ tail) = xs.map narrow ++ emitted tail := by
  have blocks (b : HashRead.Block) : GkrDigestSteps.readBlock (List.ofFn b) = b := by
    funext i
    rw [GkrDigestSteps.readBlock,atWord,List.getElem?_ofFn,dite_eq_left i.isLt]
    rfl
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,pair,List.cons_append,List.nil_append,emitted,ticket,nextLane,
      blocks,List.map_cons,narrow,ih]

/-- 291, 316, 341, 366 count all prior physical commits. The four
trailing openings have ordinals 315, 340, 365, 390 respectively. -/
def visible (as : List Action) (j : Fin 4) := window (ordinal j) (emitted as).reverse

theorem Main.projection (h : Main r as x body stop fin) (j : Fin 4)
    (z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j)) :
    visible as j = (calls 24 z.input.seed (r.a.stream.drop (offset j))).reverse.map narrow := by
  have drop := drop_emitted (as.take (cursor j)) (as.drop (cursor j))
  have bound : ((as.take (cursor j)).filterMap ticket).length = ordinal j :=
    (anchors h j.val j.isLt.le).2
  rw [bound,List.take_append_drop] at drop
  have right := congrArg (fun l => l ++ (as.drop (cursor j)).drop 50) z.observed
  rw [List.take_append_drop,List.append_assoc] at right
  rw [visible,window,List.reverse_reverse,drop,right,pairs,emitted_pairs,
    List.take_left' (by rw [List.length_map,GkrReads.count]),List.map_reverse]

private theorem decode_calls (xs : Past) (valid : ∀ a ∈ xs, GkrVisible.response a.1 = a.2) :
    GkrVisible.decode (xs.map narrow) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have val := valid a List.mem_cons_self
    have rest := ih (fun b hb => valid b (List.mem_cons_of_mem a hb))
    rw [List.map_cons]
    change (GkrVisible.decode (xs.map narrow)).map
      (List.cons (a.1,GkrVisible.restore a.1 (GkrReads.rawLane a.2))) = _
    rw [rest,← val,GkrVisible.restore_eq,val]
    rfl

/-- A journal supplying the right keys and six visible raw limbs at
its own offset recovers all eight words. This implication does not
create a memory request, classify a key, or prove first occurrence. -/
theorem Main.collect {J : Type} (h : Main r as x body stop fin) (j : Fin 4)
    (z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j))
    (src : GkrVisible.Source J) (k : Nat) (hist : Seen J)
    (matchPorts : GkrVisible.comparePorts
      (window k (GkrVisible.ports src hist)) (visible as j) = true) :
    BudgetProjection.collect (routing src k) hist =
      some (calls 24 z.input.seed (r.a.stream.drop (offset j))).reverse := by
  rw [GkrVisible.collect_eq,(GkrVisible.comparePorts_iff ..).mp matchPorts,h.projection j z]
  apply decode_calls
  intro a ha
  obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp ha)
  have lt := (List.getElem?_eq_some_iff.mp eq).choose
  rw [GkrReads.count] at lt
  obtain ⟨f,e⟩ := z.index [] ⟨i,lt⟩
  obtain rfl : a = roundCall f := Option.some.inj (eq.symm.trans e.key)
  simp only [GkrVisible.response,roundCall,Blake.hashes,GkrReads.seed_get]

/- Composition scope. The seen component here has 4 × 24 main
occurrences. Slice.loss_or_opening does not charge any event by
itself. For a pending table, main_case uses the existing MainIndex
and requires the actual component slot, pre-fixed reference terms,
a wrong selected request, a matching regular opening and a table
view implementing the occurrences. Local.pending_main still requires
Fresh over the entire table space. Its existing price per index is
729 × 4 × 2^17 in units of 2^-209. No extra allowance is taken here.

In particular, an unaccounted repeat, missing journal routing, missing
reference authentication, or a discrepant opening is not covered by
this argument. Local.remainder retains pending tables without a MainCase.
Compression, batching, other components and WHIR require their own
coverage. The capture checks give no production or all-table premise. -/

#print axioms requests
#print axioms program
#print axioms check
#print axioms pair
#print axioms pairs
#print axioms opening
#print axioms script
#print axioms commands
#print axioms execute
#print axioms Main
#print axioms complete
#print axioms Slice
#print axioms advance
#print axioms before
#print axioms offset
#print axioms cursor
#print axioms layout
#print axioms Main.located
#print axioms nextStep
#print axioms At
#print axioms Slice.scan
#print axioms roundCall
#print axioms Executed
#print axioms Slice.index
#print axioms byteOffset
#print axioms Executed.bytes_eq
#print axioms Slice.openings
#print axioms Slice.opening_bytes
#print axioms Slice.initial
#print axioms Slice.loss_or_opening
#print axioms main_case
#print axioms replace_digest
#print axioms source
#print axioms Main.adjacent
#print axioms statement
#print axioms recording
#print axioms ordinal
#print axioms Main.selected
#print axioms visible
#print axioms Main.projection
#print axioms Main.collect

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrChallenges
end
