import NativeWorkGkrVisit
import NativeWorkGkrLocal
import NativeWorkJointBound
import NativeSubmissionGates

/-!
FF09 cf8e626. Bind indexed ideal-table reads to the generated Unified
verifier's retained tape. A marker is run on the older history and the
key. It supplies a position in a compact word buffer and the initial
layer metadata. A checked request determines the width and the
inferred tail. Compare all eight u32s with the chaining call on the
expanded buffer. Repeated calls retain their positions and state effects.

The local checks concern a supplied placement in the actual event record.
Neither the provenance of a proposed placement nor a distributional
property of a fixed hash is inferred from a successful check.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.StageBinding
open RetainedEpilogue.Unified
open Gkr.Local
open GkrVisit (Start Source Packet Occurrences)
open Ext (Elem)
open NC4.Sidecar (Word Words Event stream Walk)
open NC4.Sidecar.Setup (Cache)
open FreshTrials NativeReceiptBudget NativeReceiptBudget.Machine
open NativeMemoryTrials (Draw)
open NativeSampler.Layer (relation)
open WorkStops.CPU (Bridge.trace)
open scoped Classical

variable {J A : Type}

/-- The compact branch reads the first three Ext6 coefficients. The last
six words are the verifier's own tail, in the original order. -/
def expand (q : Gkr.Request) (xs : Words) : Words :=
  match Gkr.normalize q with
  | none => xs
  | some a => xs ++ List.ofFn (Gkr.inferTail a xs)

theorem coefficient_reads {t : Cache} {q : Gkr.Request}
    {k : Words → NC4.Sidecar.Plan A} {es : List Event} {out : A}
    (w : Walk t (Gkr.coefficients q k) es out) :
    ∃ front tail, es = front ++ tail ∧
      (stream false front).length = Gkr.kept q ∧
      stream true front = expand q (stream false front) ∧
      (stream true front).length = 24 ∧ Walk t (k (stream true front)) tail out := by
  unfold Gkr.coefficients at w
  cases norm : Gkr.normalize q with
  | none =>
    rw [norm] at w
    obtain ⟨xs,tail,len,_,rfl,next⟩ := fields_iff.mp w
    refine ⟨xs.map Event.explicit,tail,rfl,?_⟩
    simp only [RetainedEpilogue.Counted.explicit_stream,expand,Gkr.kept,norm,
      Option.isSome_none,Bool.false_eq_true,ite_false,len,true_and]
    exact next
  | some a =>
    rw [norm] at w
    obtain ⟨xs,_,len,_,rfl,next⟩ := fields_iff.mp w
    cases next with
    | inferred cont =>
      refine ⟨xs.map Event.explicit ++ [.inferred (Gkr.inferTail a xs)],_,
        by rw [List.append_assoc]; rfl,?_⟩
      rw [stream_cat,stream_cat,RetainedEpilogue.Counted.explicit_stream,
        RetainedEpilogue.Counted.explicit_stream]
      simp [stream,Event.source,Event.kept,Event.all,Gkr.kept,expand,norm,len]
      exact cont

/-- 'offset' is absolute in the retained stream. Only the words starting
there and consumed by this request are inspected. The first input also
binds the layer and the reference summands before the first reply. -/
structure Input where
  layer : Gkr.Layer
  terms : Terms
  offset : Nat
  tape : Words

def Input.start (x : Input) (c : Gkr.Config) : Start :=
  ⟨x.terms,x.layer.point,x.layer.seed,(Gkr.select c x.layer).request⟩

def Input.chunk (x : Input) (q : Gkr.Request) : Words :=
  (x.tape.drop x.offset).take (Gkr.kept q)

structure Reader (J : Type) where
  tap : Log J → J → Option Input
  suffix : J → Reply Draw → Fin 2 → Word

structure Read (J : Type) where
  prior : Log J
  key : J
  input : Input
  answer : Reply Draw

/-- Number calls from zero in execution order, including unmarked calls.
The pre-reply history is newest first, as in FirstVisit.select. -/
def readAt (u : Reader J) (chron : Log J) (i : Nat) : Option (Read J) := do
  let (k,v) ← chron[i]?
  let h := (chron.take i).reverse
  let x ← u.tap h k
  return ⟨h,k,x,v⟩

def indexed (u : Reader J) (h : Log J) : List (Read J) :=
  (List.range h.length).filterMap (readAt u h.reverse)

private theorem earlier (u : Reader J) (h : Log J) (k : J) (v : Reply Draw)
    (i : Nat) (lt : i < h.length) :
    readAt u (h.reverse ++ [(k,v)]) i = readAt u h.reverse i := by
  have bound : i < h.reverse.length := by rwa [List.length_reverse]
  unfold readAt
  rw [List.getElem?_append_left bound,List.take_append_of_le_length bound.le]

theorem indexed_cons (u : Reader J) (h : Log J) (k : J) (v : Reply Draw) :
    indexed u ((k,v)::h) = indexed u h ++
      ((u.tap h k).map fun x => (⟨h,k,x,v⟩ : Read J)).toList := by
  unfold indexed
  rw [List.length_cons,List.range_succ,List.reverse_cons,List.filterMap_append]
  congr 1
  · exact List.filterMap_congr fun i mem => earlier u h k v i (List.mem_range.mp mem)
  · have last : readAt u (h.reverse ++ [(k,v)]) h.length =
        (u.tap h k).map fun x => (⟨h,k,x,v⟩ : Read J) := by
      unfold readAt
      rw [List.getElem?_append_right (by simp),List.take_left' (List.length_reverse (as := h))]
      simp
      cases u.tap h k <;> rfl
    rw [List.filterMap_cons,last,List.filterMap_nil]
    cases u.tap h k <;> rfl

structure Cursor where
  point : List Elem
  seed : Seed
  req : Gkr.Request

def initial (c : Gkr.Config) (s : Gkr.Layer) : Cursor :=
  ⟨s.point,s.seed,(Gkr.select c s).request⟩

def message (s : Cursor) (x : Input) : Words := expand s.req (x.chunk s.req)

/-- The table's six-word lane comes first, with no work-word skip.
The two remaining words are supplied by the fixed suffix projection. -/
def Read.words (r : Read J) (u : Reader J) : Array Word :=
  Array.ofFn fun i : Fin 8 =>
    if h : i.val < 6 then BitVec.ofFin (r.answer.2.2.2 ⟨i.val,h⟩)
    else u.suffix r.key r.answer ⟨i.val - 6,by omega⟩

def Read.seed (r : Read J) (u : Reader J) : Seed := ⟨r.words u⟩

/-- Replay a previous reply. No new oracle call is issued. -/
def step (u : Reader J) (s : Cursor) (r : Read J) : Cursor :=
  match s.point with
  | [] => s
  | p::ps =>
    let reply := r.seed u
    let a := Gkr.step ⟨fun _ => reply,fun _ _ => reply⟩ s.seed p (message s r.input)
    ⟨ps,a.1,a.2.2⟩

def before (c : Gkr.Config) (s : Option Cursor) (x : Input) : Cursor :=
  s.getD (initial c x.layer)

def advance (c : Gkr.Config) (u : Reader J) (s : Option Cursor) (r : Read J) :=
  some (step u (before c s r.input) r)

def packet (c : Gkr.Config) (s : Option Cursor) (x : Input) : Packet :=
  ⟨x.start c,message (before c s x) x⟩

/-- This is a concrete choice of GkrVisit.Source. The fold stops just
before the marked key. Its inputs never include that key's new answer. -/
def source (c : Gkr.Config) (u : Reader J) : Source J where
  mark h k := (u.tap h k).map (packet c ((indexed u h).foldl (advance c u) none))
  suffix := u.suffix

def realize (c : Gkr.Config) (u : Reader J) (s : Option Cursor) (r : Read J) : GkrVisit.Row J :=
  (source c u).row r.prior r.key (packet c s r.input) r.answer

def build (c : Gkr.Config) (u : Reader J) : Option Cursor → List (Read J) → List (GkrVisit.Row J)
  | _,[] => []
  | s,r::rs => realize c u s r :: build c u (advance c u s r) rs

private theorem build_snoc (c : Gkr.Config) (u : Reader J) (s : Option Cursor)
    (rs : List (Read J)) (r : Read J) :
    build c u s (rs ++ [r]) =
      build c u s rs ++ [realize c u (rs.foldl (advance c u) s) r] := by
  induction rs generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append,build,build,List.cons_append,List.foldl_cons,ih]

theorem indexed_rows (c : Gkr.Config) (u : Reader J) (h : Log J) :
    GkrVisit.rows (source c u) h = build c u none (indexed u h) := by
  induction h with
  | nil => rfl
  | cons z h ih =>
    obtain ⟨k,v⟩ := z
    rw [GkrVisit.rows,indexed_cons,ih]
    cases tag : u.tap h k with
    | none => simp only [source,tag,Option.map_none,Option.toList_none,List.append_nil]
    | some x =>
      simp only [source,tag,Option.map_some,Option.toList_some]
      rw [build_snoc]
      rfl

/-- A repeat is tested against *all* keys before this call. -/
theorem prior_keys (c : Gkr.Config) (u : Reader J) (s : Option Cursor) (r : Read J) :
    (realize c u s r).seen ↔ r.key ∈ r.prior.map Prod.fst := Iff.rfl

/-- Validate positioned compact reads against the retained record and
compare the complete eight-word arrays. The caller may supply the rest
of the record after the stage. Missing or extra marks fail. -/
def check (g : Hashes) (u : Reader J) :
    Cursor → Nat → Words → List (Read J) → Bool
  | s,_,_,[] => s.point.isEmpty
  | s,off,tape,r::rs =>
    !s.point.isEmpty &&
    decide (r.input.offset = off) &&
    decide (r.input.chunk s.req = tape.take (Gkr.kept s.req)) &&
    decide (r.words u = (g.chain s.seed (message s r.input)).words) &&
    check g u (step u s r) (off + Gkr.kept s.req) (tape.drop (Gkr.kept s.req)) rs

private theorem step_eq {g : Hashes} {u : Reader J} {r : Read J}
    {p : Elem} {ps : List Elem} {d : Seed} {q : Gkr.Request}
    (reply : r.words u = (g.chain d (message ⟨p::ps,d,q⟩ r.input)).words) :
    let a := Gkr.step g d p (message ⟨p::ps,d,q⟩ r.input)
    step u ⟨p::ps,d,q⟩ r = ⟨ps,a.1,a.2.2⟩ := by
  simp only [step,Read.seed,reply]
  rfl

variable {cache : Cache} {g : Hashes} {es : List Event} {m : Gkr.EndRounds}

/-- Induct simultaneously over the *checked* walk and the marked calls.
The suffix is arbitrary, so a check on the whole receipt does not require
the caller to assert a boundary at the final coefficient. -/
theorem factor (c : Gkr.Config) (u : Reader J)
    {ps : List Elem} {d : Seed} {q : Gkr.Request} {rs : List (Read J)}
    (walk : Walk cache (Gkr.rounds g ps d q NC4.Sidecar.Plan.done) es m)
    (off : Nat) (suffix : Words)
    (ok : check g u ⟨ps,d,q⟩ off (stream false es ++ suffix) rs = true) :
    let as := build c u (some ⟨ps,d,q⟩) rs
    rs.length = ps.length ∧
    (∀ a ∈ as, a.packet.msg.length = 24) ∧
    GkrVisit.expanded as = stream true es ∧ GkrVisit.chainReplies g d as ∧
    ∀ j r, rs[j]? = some r → r.input.offset = off + Gkr.expense (m.calls.take j) := by
  induction ps generalizing d q es m off rs with
  | nil =>
    rw [Gkr.rounds] at walk
    cases walk
    cases rs with
    | nil => exact ⟨rfl,by simp [build],rfl,trivial,by simp⟩
    | cons => simp [check] at ok
  | cons p ps ih =>
    cases rs with
    | nil => simp [check] at ok
    | cons r rs =>
      rw [Gkr.rounds] at walk
      obtain ⟨front,_,rfl,len,full,width,next⟩ := coefficient_reads walk
      obtain ⟨_,after⟩ := RetainedEpilogue.splitGuard next
      obtain ⟨last,part,_,rfl,more,finish⟩ := Gkr.Generated.isolate _ _ _ _ after
      cases finish
      rw [List.append_nil,stream_cat,List.append_assoc,check,
        List.take_left' len,List.drop_left' len] at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨_,atOff⟩,chunk⟩,reply⟩,rest⟩ := ok
      let s : Cursor := ⟨p::ps,d,q⟩
      let a := Gkr.step g d p (stream true front)
      have msg : message s r.input = stream true front := by
        rw [full]
        exact congrArg (expand q) chunk
      have dig : r.seed u = a.1 := by
        change r.seed u = g.chain d (stream true front)
        rw [← msg]
        exact congrArg Seed.mk reply
      have stepOk : step u s r = ⟨ps,a.1,a.2.2⟩ := by
        have e := step_eq (g:=g) (u:=u) (p:=p) (ps:=ps) (r:=r) (q:=q) (d:=d) reply
        dsimp only at e
        rw [show message ⟨p::ps,d,q⟩ r.input = _ from msg] at e
        exact e
      rw [stepOk] at rest
      have tail := ih more (off + Gkr.kept q) rest
      obtain ⟨count,widths,expanded,replies,positions⟩ := tail
      let head := realize c u (some s) r
      let others := build c u (some ⟨ps,a.1,a.2.2⟩) rs
      have row : build c u (some s) (r::rs) = head :: others := by
        rw [build]
        change head :: build c u (some (step u s r)) rs = _
        rw [stepOk]
      have same : head.packet.msg = stream true front := msg
      have replyEq : head.digest = g.chain d head.packet.msg := congrArg Seed.mk reply
      dsimp only
      rw [row]
      refine ⟨congrArg Nat.succ count,?_,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | member
        · exact (congrArg List.length same).trans width
        · exact widths _ member
      · change head.packet.msg ++ GkrVisit.expanded others = _
        rw [same,List.append_nil,stream_cat]
        exact congrArg (List.append _) expanded
      · refine ⟨replyEq,?_⟩
        rw [show head.digest = a.1 from dig]
        exact replies
      · intro j b pos
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
          subst b
          exact atOff
        | succ j =>
          rw [List.getElem?_cons_succ] at pos
          rw [List.take_succ_cons,Gkr.expense_cons,← Nat.add_assoc]
          exact positions j b pos

/-- Only the pre-reply metadata at the first marked position is used
as the initial layer. Subsequent states are computed by the fold. -/
def Origin (u : Reader J) (h : Log J) (s : Gkr.Layer) (ts : Terms) : Prop :=
  ∃ r rs, indexed u h = r::rs ∧ r.input.layer = s ∧ r.input.terms = ts

def checkAt (g : Hashes) (c : Gkr.Config) (s : Gkr.Layer) (u : Reader J)
    (h : Log J) (events : List Event) (off : Nat) : Bool :=
  check g u (initial c s) off ((stream false events).drop off) (indexed u h)

private theorem build_length (c : Gkr.Config) (u : Reader J) (s : Option Cursor)
    (rs : List (Read J)) : (build c u s rs).length = rs.length := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [build,List.length_cons,ih,List.length_cons]

/-- This consumes absolute retained-word positions in the whole receipt.
Both the number of calls and the compact cursor for each request follow
from the checked rounds. The count includes repeats. -/
theorem occurrences {ctx : Gkr.Generated.Context} {c : Gkr.Config} {s post : Gkr.Layer}
    {front prefixEvents tail : List Event} {xs ys : Words} {ts : Terms}
    {u : Reader J} {h : Log J}
    (gate : Gkr.Generated.Checked cache g ctx c s front m xs ys post)
    (record : es = prefixEvents ++ (front ++ tail))
    (origin : Origin u h s ts)
    (ok : checkAt g c s u h es (stream false prefixEvents).length = true) :
    Occurrences g ⟨ts,s.point,s.seed,(Gkr.select c s).request⟩ front
      (GkrVisit.rows (source c u) h) ∧
    (GkrVisit.rows (source c u) h).length = 24 ∧
    ∀ j r, (indexed u h)[j]? = some r →
      r.input.offset = (stream false prefixEvents).length + Gkr.expense (m.calls.take j) := by
  rw [checkAt,record,stream_cat,List.drop_left,stream_cat] at ok
  obtain ⟨count,width,full,chain,positions⟩ :=
    factor c u gate.transcript _ (stream false tail) ok
  have start : build c u none (indexed u h) =
      build c u (some (initial c s)) (indexed u h) := by
    obtain ⟨r,rs,found,layer,_⟩ := origin
    rw [found,build,build]
    simp only [realize,packet,before,advance,Option.getD_none,Option.getD_some,layer]
  rw [indexed_rows]
  refine ⟨⟨?_,by rw [start]; exact width,by rw [start]; exact full,by rw [start]; exact chain⟩,
    by rw [build_length,count,gate.inputPoint],positions⟩
  obtain ⟨r,rs,found,layer,terms⟩ := origin
  intro a head
  rw [found,build,List.head?_cons,Option.some.injEq] at head
  subst a
  change r.input.start c = _
  rw [Input.start,layer,terms]

/-- A cut is deterministic verifier data. No table correspondence or
correctness of the column openings is a field. -/
structure Cut (cache : Cache) (g : Hashes) (ctx : Gkr.Generated.Context)
    (c : Gkr.Config) (events : List Event) where
  s : Gkr.Layer
  front : List Event
  last : Gkr.EndRounds
  xs : Words
  ys : Words
  post : Gkr.Layer
  pre : List Event
  rest : List Event
  record : events = pre ++ (front ++ ((xs ++ ys).map Event.explicit ++ rest))
  gate : Gkr.Generated.Checked cache g ctx c s front last xs ys post

def span (cs : List Gkr.Config) : Nat :=
  (cs.map fun c => 576 + c.count).sum

private theorem stage_length {ctx : Gkr.Generated.Context} {c : Gkr.Config}
    {s post : Gkr.Layer} {xs ys : Words}
    (gate : Gkr.Generated.Checked cache g ctx c s es m xs ys post) :
    (stream true (es ++ (xs ++ ys).map Event.explicit)).length = 576 + c.count := by
  obtain ⟨_,_,_,rfl,_,_,width,_,_,done⟩ := Gkr.rounds_width gate.transcript
  cases done
  rw [List.append_nil,stream_cat,List.length_append,width,gate.inputPoint,
    RetainedEpilogue.Counted.explicit_stream,List.length_append,gate.regular,gate.extra,
    Gkr.Config.count]
  omega

private theorem in_chain {ctx : Gkr.Generated.Context} {cs : List Gkr.Config}
    {s : Gkr.Layer} {last : Gkr.Segment} {c : Gkr.Config}
    (seq : Gkr.Generated.Chain cache g ctx cs s es last) (i : Nat)
    (pos : cs[i]? = some c) :
    ∃ cut : Cut cache g ctx c es, (stream true cut.pre).length = span (cs.take i) := by
  induction seq generalizing i with
  | empty => simp at pos
  | @step c' s front m xs ys post cs tail last gate _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst c'
      exact ⟨⟨s,front,m,xs,ys,post,[],tail,rfl,gate⟩,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at pos
      obtain ⟨cut,len⟩ := ih i pos
      let first := front ++ (xs ++ ys).map Event.explicit
      refine ⟨⟨cut.s,cut.front,cut.last,cut.xs,cut.ys,cut.post,first ++ cut.pre,
        cut.rest,?_,cut.gate⟩,?_⟩
      · conv_lhs => rw [cut.record]
        simp only [first,List.append_assoc]
      · change (stream true (first ++ cut.pre)).length = _
        rw [stream_cat,List.length_append,len,stage_length gate,List.take_succ_cons]
        rfl

def config (i : Fin 4) := Gkr.stages[i.val]'(by rw [Gkr.placement_size.2.1]; exact i.isLt)

theorem config_at (i : Fin 4) : Gkr.stages[i.val]? = some (config i) :=
  List.getElem?_eq_getElem _

/-- Locate any one of the four actual generated stages. The absolute
expanded position inside the GKR call includes the compression prefix
and all earlier regular and extra evaluations. -/
theorem locate {ctx : Gkr.Generated.Context} {d : Seed} {evals : Words} {o : Gkr.Output}
    (res : Gkr.Generated.MainResult cache g ctx d evals es o)
    (i : Fin 4) (pre rest : List Event) :
    ∃ cut : Cut cache g ctx (config i) (pre ++ (es ++ rest)),
      (stream true cut.pre).length =
        (stream true pre).length + 8880 + span (Gkr.stages.take i.val) := by
  obtain ⟨before,_,after,_,_,rfl,_,seq,_,_,_,_,_,width,_⟩ := res.chain
  obtain ⟨cut,len⟩ := in_chain seq i.val (config_at i)
  refine ⟨⟨cut.s,cut.front,cut.last,cut.xs,cut.ys,cut.post,
    pre ++ (before ++ cut.pre),cut.rest ++ (after ++ rest),?_,cut.gate⟩,?_⟩
  · conv_lhs => rw [cut.record]
    simp only [List.append_assoc]
  · change (stream true (pre ++ (before ++ cut.pre))).length = _
    rw [stream_cat,stream_cat,List.length_append,List.length_append,len,width,Nat.add_assoc]

/-- The generated stages start at these expanded offsets relative to
the first word of the GKR call. The compact offsets vary with the walk. -/
theorem offsets :
    (List.range 4).map (fun j => 8880 + span (Gkr.stages.take j)) =
      [8880,9552,10278,11316] := by decide +kernel

section Release
open RetainedEpilogue RetainedEpilogue.Counted
open Statement (iterations Main CompleteSlice Totals)
open V33.NativeRoute.Finalized.Submission (splitAtCall generated_selection)
open Delegation.Complete (join)
open ReleaseReadback (model)

variable {valid : NativeChain.Digest → Prop} {K : Type}

/-- Produce the cuts on the very record accepted by the pinned outer
reader. No stage equation, event splitting or hash hypothesis is an
input. The position j is a machine index in this receipt, not an
allocation of the global component budget. -/
theorem release_cuts {z : Trial K} (ok : NativeReceiptBudget.accepted (model valid) z) :
    ∃ (sl : CompleteSlice) (us : List (Call Main)) (bs : List (Call Totals)),
      Partition (model valid).setup iterations sl us bs ∧ z.record.events = sl.events ∧
      0 < us.length ∧
      ∀ j : Fin us.length, ∀ i : Fin 4, ∃ b : Batch,
        ∃ cut : Cut (model valid).setup Blake.hashes (Gkr.Generated.derive sl.h b)
          (config i) z.record.events,
        (stream true cut.pre).length = 271 + (words true (us.take j.val)).length +
          1348 + 8880 + span (Gkr.stages.take i.val) := by
  obtain ⟨sl,us,bs,_,_,_,part,record,_⟩ :=
    checkedCalls (v:=iterations) (c:=ReturnBridge.outer) (digest:=V33.Pinned.digest) ok.2
  refine ⟨sl,us,bs,part,record,?_,?_⟩
  · rw [part.machineCount]
    exact (localCounts part.matched.headOK).1
  intro j i
  obtain ⟨_,verified,_⟩ := Gkr.Generated.accepted_one (v:=join Statement.fixed) (trace:=z.record)
    generated_selection.1 part record (splitAtCall us j)
  obtain ⟨b,front,w,tail,_,_,_,_,_,_,_,_,_,_,read,_,_,_,res,_⟩ := verified
  let left := (us.take j.val).flatMap Call.events
  let right := (us.drop (j.val+1)).flatMap Call.events
  let start := sl.h.map Event.explicit ++ left ++ b.reads.map Event.explicit
  let stop := w ++ tail ++ right ++ [Event.explicit sl.b] ++ sl.bWalk ++ sl.last.map Event.explicit
  have whole : z.record.events = start ++ (front ++ stop) := by
    have e := congrArg (List.flatMap Call.events) (splitAtCall us j)
    rw [List.flatMap_append,List.flatMap_cons,read.reads] at e
    rw [record,Slice.events,← part.machineEvents,e]
    simp only [start,left,stop,right,List.append_assoc]
  have width : (stream true start).length =
      271 + (words true (us.take j.val)).length + 1348 := by
    unfold start
    rw [stream_cat,stream_cat,List.length_append,List.length_append,
      explicit_stream,explicit_stream,part.matched.headlen,read_length read.shape]
    rfl
  refine ⟨b,?_⟩
  rw [whole,← width]
  exact locate res i start stop

end Release

namespace Opening
open Gkr Gkr.Generated
open Host.Tower (model_mul norm interp cast_limb pair_add)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

private theorem triple_add (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem model_add (x y : Elem) :
    Host.Tower.decode (Ext.add x y) = Host.Tower.decode x + Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,pair_add,triple_add]

private theorem model_zero : Host.Tower.decode Ext.zero = 0 := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq]

private theorem interp_one (z : List L) :
    NativeSampler.Layer.interp (fun _ => (1 : L)) z = 1 := by
  induction z with
  | nil => rfl
  | cons x xs ih =>
    simp only [NativeSampler.Layer.interp,ih]
    ring

/-- Read the actual extracted gate program, including the order of the
aggregate pairs and the four copies. -/
theorem blocks3 : blocks 3 = [.simple [
    ⟨.aggregate,4,5,2,3⟩,⟨.aggregate,8,9,6,7⟩,⟨.aggregate,12,13,10,11⟩,
    ⟨.copy,0,0,0,0⟩,⟨.copy,1,0,0,0⟩,⟨.copy,14,0,0,0⟩,⟨.copy,15,0,0,0⟩]] := by
  decide +kernel

/-- Thirteen reference products for the ten coefficients in stage 3.
The two cross-products of each aggregate share a Horner exponent. -/
def firstTerms (b : L) (f : Nat → List Bool → L) : Terms :=
  [(1,f 4,f 3),(1,f 2,f 5),(b,f 5,f 3),
   (b^2,f 8,f 7),(b^2,f 6,f 9),(b^3,f 9,f 7),
   (b^4,f 12,f 11),(b^4,f 10,f 13),(b^5,f 13,f 11),
   (b^6,f 0,fun _ => 1),(b^7,f 1,fun _ => 1),
   (b^8,f 14,fun _ => 1),(b^9,f 15,fun _ => 1)]

private theorem opened3 (ctx : Context) (s : Gkr.Layer) (xs : Words) (z : List L)
    (f : Nat → List Bool → L)
    (h : ∀ i : Nat, i < 16 → Host.Tower.decode (Ext.get xs i) = NativeSampler.Layer.interp (f i) z) :
    Host.Tower.decode (accumulator ctx 3 s.base xs) =
      relation (firstTerms (Host.Tower.decode s.base) f) z := by
  rw [Generated.accumulator,Generated.values,blocks3]
  simp only [List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.cons_append,List.nil_append,Block.values,Simple.values,Simple.eval,Ext.horner,
    List.foldr_cons,List.foldr_nil,model_mul,model_add,model_zero,firstTerms,relation,interp_one]
  simp only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
    h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),
    h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide)]
  ring

def first : Config := ⟨3,16,0,10,10⟩

/-- External column evaluations. The generated gate check alone does
not authenticate the reference tables. -/
def Verified (post : Gkr.Layer) (f : Nat → List Bool → L) : Prop :=
  ∀ i : Nat, i < 16 → post.claims[i]?.map Host.Tower.decode =
    some (NativeSampler.Layer.interp (f i) (post.point.map Host.Tower.decode))

theorem opened {ctx : Context} {s post : Gkr.Layer} {front : List Event} {xs ys : Words}
    {f : Nat → List Bool → L}
    (gate : Generated.Checked cache g ctx first s front m xs ys post)
    (verified : Verified post f) :
    Host.Tower.decode (Generated.accumulator ctx first.idx s.base xs) =
      relation (firstTerms (Host.Tower.decode s.base) f) (m.point.map Host.Tower.decode) := by
  apply opened3
  intro i hi
  have empty : ys = [] := List.eq_nil_of_length_eq_zero gate.extra
  have h := verified i hi
  rw [gate.next,empty,List.append_nil] at h
  simp only [finishStage,first,placement,List.getElem?_map,List.getElem?_range,hi,
    Option.map_some,Option.some.injEq] at h
  exact h

/-- A common interface for the other stage programs. Each group is the
reference expression for one emitted coefficient, in Generated.values
order. This absorbs Horner powers without deduplicating any products. -/
def batch (b : L) : List Terms → Terms
  | [] => []
  | ts::rest => ts ++ (batch b rest).map fun t => (b*t.1,t.2)

private theorem concat (ts us : Terms) (z : List L) :
    relation (ts ++ us) z = relation ts z + relation us z := by
  induction ts with
  | nil => simp [relation]
  | cons t ts ih =>
    obtain ⟨a,x,y⟩ := t
    rw [List.cons_append,relation,relation,ih,add_assoc]

private theorem scaled (b : L) (ts : Terms) (z : List L) :
    relation (ts.map fun t => (b*t.1,t.2)) z = b * relation ts z := by
  induction ts with
  | nil => simp [relation]
  | cons t ts ih =>
    obtain ⟨a,x,y⟩ := t
    rw [List.map_cons,relation,relation,ih]
    ring

theorem batched {coeff : List Elem} {groups : List Terms} {z : List L} (b : Elem)
    (evals : List.Forall₂ (fun x ts => Host.Tower.decode x = relation ts z) coeff groups) :
    Host.Tower.decode (Ext.horner coeff b) = relation (batch (Host.Tower.decode b) groups) z := by
  induction evals with
  | nil => exact model_zero
  | cons eq _ ih =>
    simp only [Ext.horner,List.foldr_cons,model_add,model_mul,eq,batch,concat,scaled]
    unfold Ext.horner at ih
    rw [ih,mul_comm]

end Opening

variable {K : Type} {n : Nat} {t : Scenario J K} {v : Release}
  {h : Log J} {ctx : Gkr.Generated.Context} {ts : Terms}
  {i : Fin n × Fin 4} {readers : Fin n × Fin 4 → Reader J}

def sources (readers : Fin n × Fin 4 → Reader J) : GkrVisit.Sources J n :=
  fun j => source (config j.2) (readers j)

def events (s : Scenario J K) (r : Release) (log : Log J) :=
  (trial r (s.finish (visible s log))).record.events

/-- A Stage constructor for all four configurations. The only two
semantic tests below the read certificate are the wrong entry and the
opening. No occurrence predicate or view equality is supplied. -/
theorem stage (cut : Cut v.setup g ctx (config i.2) (events t v h))
    (origin : Origin (readers i) h cut.s ts)
    (ok : checkAt g (config i.2) cut.s (readers i) h (events t v h)
      (stream false cut.pre).length = true)
    (wrong : ¬ correct ts [] cut.s.point (Gkr.select (config i.2) cut.s).request)
    (opened : Host.Tower.decode
        (Gkr.Generated.accumulator ctx (config i.2).idx cut.s.base cut.xs) =
      relation ts (cut.last.point.map Host.Tower.decode)) :
    GkrVisit.Stage t v (sources readers) h i :=
  ⟨g,ctx,_,cut.s,cut.front,cut.last,cut.xs,cut.ys,cut.post,ts,cut.pre,cut.rest,
    config_at i.2,cut.record,cut.gate,wrong,opened,
    (occurrences cut.gate cut.record origin ok).1⟩

/-- In any configuration it suffices to evaluate the individual
coefficient groups. The caller still binds the groups to the reference
columns, the stage base and the pre-reply marker. -/
theorem stage_groups (cut : Cut v.setup g ctx (config i.2) (events t v h))
    (groups : List Terms)
    (origin : Origin (readers i) h cut.s (Opening.batch (Host.Tower.decode cut.s.base) groups))
    (ok : checkAt g (config i.2) cut.s (readers i) h (events t v h)
      (stream false cut.pre).length = true)
    (wrong : ¬ correct (Opening.batch (Host.Tower.decode cut.s.base) groups) [] cut.s.point
      (Gkr.select (config i.2) cut.s).request)
    (evals : List.Forall₂ (fun x us =>
        Host.Tower.decode x = relation us (cut.last.point.map Host.Tower.decode))
      (Gkr.Generated.values ctx (config i.2).idx cut.xs) groups) :
    GkrVisit.Stage t v (sources readers) h i :=
  stage cut origin ok wrong (Opening.batched cut.s.base evals)

/-- For the first stage of a Unified machine derive the opening directly
from the sixteen post-stage column evaluations, without an assumption
about the generated polynomial, the accumulator or the final weight. -/
theorem first_stage (j : Fin n) (cut : Cut v.setup Blake.hashes ctx (config 0) (events t v h))
    (columns : Nat → List Bool → Syscoin.BabyBear6.E39610A6.L)
    (origin : Origin (readers (j,0)) h cut.s
      (Opening.firstTerms (Host.Tower.decode cut.s.base) columns))
    (ok : checkAt Blake.hashes (config 0) cut.s (readers (j,0)) h (events t v h)
      (stream false cut.pre).length = true)
    (wrong : ¬ correct (Opening.firstTerms (Host.Tower.decode cut.s.base) columns)
      [] cut.s.point (Gkr.select (config 0) cut.s).request)
    (verified : Opening.Verified cut.post columns) :
    GkrVisit.Stage t v (sources readers) h (j,0) :=
  stage (i:=(j,0)) cut origin ok wrong (Opening.opened cut.gate verified)

private theorem build_repeat (c : Gkr.Config) (u : Reader J)
    (s : Option Cursor) (rs : List (Read J)) (j : Nat) :
    GkrVisit.repeatedAt (build c u s rs) j ↔
      ∃ r, rs[j]? = some r ∧ r.key ∈ r.prior.map Prod.fst := by
  induction rs generalizing s j with
  | nil => simp [GkrVisit.repeatedAt,build]
  | cons r rs ih =>
    cases j with
    | zero => simp [GkrVisit.repeatedAt,build,prior_keys]
    | succ j =>
      simp only [GkrVisit.repeatedAt,build,List.getElem?_cons_succ]
      exact ih _ _

/-- The repeated-key residual is a concrete indexed call with an older
key occurrence. The older call need not have been marked. -/
def Reused (u : Reader J) (log : Log J) : Prop :=
  ∃ j : Fin 24, ∃ r, (indexed u log)[j.val]? = some r ∧ r.key ∈ r.prior.map Prod.fst

theorem repeated_iff (u : Reader J) (c : Gkr.Config) (log : Log J) :
    GkrVisit.Repeated (source c u) log ↔ Reused u log := by
  unfold GkrVisit.Repeated Reused
  rw [indexed_rows]
  exact exists_congr fun j => build_repeat _ _ _ _ j.val

/-- This is the residual premise consumed by JointBound.prepare. For a
bound stage it forces a prior key, but a prior key does not preclude a
different eligible stage or a WHIR witness. -/
theorem outstanding (left : GkrVisit.Outstanding t v (sources readers) h)
    (bound : GkrVisit.Stage t v (sources readers) h i) :
    Reused (readers i) h := by
  apply (repeated_iff _ (config i.2) _).mp
  by_contra fresh
  exact (GkrVisit.outstanding_iff _).mp left ⟨i,bound,fresh⟩

variable {f : Tables J} {ι : Type} {p : TraceEvents.Schedule J ι n}

/-- Compose with the existing main count on the same stopped table.
This charges no additional event and changes no WHIR slot. -/
theorem classify (schedule : p.pick = GkrVisit.picks (sources readers))
    (bad : GkrVisit.pending t v f)
    (bound : GkrVisit.Stage t v (sources readers) (Bridge.trace t f) i) :
    (LocalComposition.main t v (TraceEvents.frames t p) f ∧
      ∃ k : MainIndex n, lost (TraceEvents.frames t p k f)) ∨
    Reused (readers i) (Bridge.trace t f) := by
  by_cases e : GkrVisit.Eligible t v (sources readers) (Bridge.trace t f)
  · exact .inl (GkrVisit.main schedule bad e)
  · exact .inr (outstanding ((GkrVisit.outstanding_iff _).mpr e) bound)

/-- In the pinned release, the pending table already supplies the
accepted reader and hence the entire machine partition used above. -/
theorem pending_cuts {valid : NativeChain.Digest → Prop}
    (bad : GkrVisit.pending t (ReleaseReadback.model valid) f) :
    let v := ReleaseReadback.model valid
    ∃ (hdr : Words) (us : List (RetainedEpilogue.Counted.Call Statement.Main)),
      0 < us.length ∧
      ∀ j : Fin us.length, ∀ k : Fin 4, ∃ b : Batch,
        ∃ cut : Cut v.setup Blake.hashes (Gkr.Generated.derive hdr b)
          (config k) (events t v (Bridge.trace t f)),
        (stream true cut.pre).length =
          271 + (RetainedEpilogue.Counted.words true (us.take j.val)).length +
          1348 + 8880 + span (Gkr.stages.take k.val) := by
  obtain ⟨sl,us,_,_,_,live,all⟩ := release_cuts (valid:=valid) bad.2.2.1
  exact ⟨sl.h,us,live,all⟩

/-- Check the retained positions against the original NC4 wire with
the pinned many-pilot decoder. Acceptance separately validates the tag
and the complete receipt. -/
def checkWire (c : Gkr.Config) (s : Gkr.Layer) (u : Reader J)
    (log : Log J) (wire : NC4.Wire.Bytes) (off : Nat) : Bool :=
  match NC4.Sparse.ManyPilot.decode (wire.drop 4) with
  | none => false
  | some tape => check Blake.hashes u (initial c s) off (tape.drop off) (indexed u log)

theorem wire_eq {z : Trial K} (ok : NativeReceiptBudget.accepted v z)
    (c : Gkr.Config) (s : Gkr.Layer) (u : Reader J) (log : Log J) (off : Nat) :
    checkWire c s u log z.wire off =
      checkAt Blake.hashes c s u log z.record.events off := by
  rw [checkWire,(NC4.Sparse.ManyPilot.retained ok.2.1).1]
  rfl

/-- Apply to a cut returned by pending_cuts, taking k = 0. The slot
assignment, placement of the marked reads and column authentication
are still inputs. No Stage, Occurrences, Aligned or accumulator premise
is needed. Every repeat remains available to residual classification. -/
theorem first_from_wire {valid : NativeChain.Digest → Prop}
    (schedule : p.pick = GkrVisit.picks (sources readers))
    (bad : GkrVisit.pending t (ReleaseReadback.model valid) f)
    (slot : Fin n)
    (cut : Cut (ReleaseReadback.model valid).setup Blake.hashes ctx (config 0)
      (events t (ReleaseReadback.model valid) (Bridge.trace t f)))
    (columns : Nat → List Bool → Syscoin.BabyBear6.E39610A6.L)
    (origin : Origin (readers (slot,0)) (Bridge.trace t f) cut.s
      (Opening.firstTerms (Host.Tower.decode cut.s.base) columns))
    (ok : checkWire (config 0) cut.s (readers (slot,0)) (Bridge.trace t f)
      (t.finish (visible t (Bridge.trace t f))).wire (stream false cut.pre).length = true)
    (wrong : ¬ correct (Opening.firstTerms (Host.Tower.decode cut.s.base) columns)
      [] cut.s.point (Gkr.select (config 0) cut.s).request)
    (verified : Opening.Verified cut.post columns) :
    (LocalComposition.main t (ReleaseReadback.model valid) (TraceEvents.frames t p) f ∧
      ∃ k : MainIndex n, lost (TraceEvents.frames t p k f)) ∨
    Reused (readers (slot,0)) (Bridge.trace t f) := by
  have accepted : NativeReceiptBudget.accepted (ReleaseReadback.model valid)
      (trial (ReleaseReadback.model valid) (t.finish (visible t (Bridge.trace t f)))) :=
    bad.2.2.1
  have link := wire_eq accepted (config 0) cut.s (readers (slot,0)) (Bridge.trace t f)
    (stream false cut.pre).length
  exact classify schedule bad (first_stage slot cut columns origin (link.symm.trans ok)
    wrong verified)

#print axioms coefficient_reads
#print axioms indexed_cons
#print axioms indexed_rows
#print axioms prior_keys
#print axioms factor
#print axioms occurrences
#print axioms config_at
#print axioms locate
#print axioms offsets
#print axioms release_cuts
#print axioms Opening.blocks3
#print axioms Opening.opened
#print axioms Opening.batched
#print axioms stage
#print axioms stage_groups
#print axioms first_stage
#print axioms repeated_iff
#print axioms outstanding
#print axioms classify
#print axioms pending_cuts
#print axioms wire_eq
#print axioms first_from_wire

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.StageBinding
end
