import NativeWorkFirstVisit
import NativeWorkGkrLocal
import NativeWorkTraceEvents

/-!
FF09, c194d38. Recover the Unified main-round frames from marked calls in
the stopped log. The mark sees the entire older log and the current key,
but not its answer. An occurrence consumes its position even if a prior
probe makes the key ineligible. Only the first marked call initializes the
stage. Later frames use the replayed seed, request and point prefix.

This is a correspondence theorem in the existing ideal table experiment.
The application supplies the marks, the last two digest words and evidence
that the resulting replies are the actual chain values for that stage.
There is no distributional claim about a concrete hash.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrVisit
open QueryOracle QueryOracle.History FreshTrials Finset
open NativeMemoryTrials (space Draw)
open NativeSampler.Memory (Lane)
open NativeSampler.Layer (relation)
open RetainedEpilogue.Unified
open Gkr.Local
open Ext (Elem)
open Syscoin.BabyBear6.E39610A6 (L)
open NC4.Sidecar (Word Words Event stream)
open NC4.Sidecar.Setup (Cache)
open WorkStops.CPU
open NativeReceiptBudget NativeReceiptBudget.Machine Adapter
open scoped Classical
attribute [local irreducible] draws space Fintype.card

variable {J K ι : Type} {n : Nat}

/-- Input to the first round, available before its chain call. -/
structure Start where
  terms : Terms
  point : List Elem
  seed : Seed
  req : Gkr.Request

structure Packet where
  start : Start
  msg : Words

/-- One marker per component and stage. Absence of a mark leaves the call
in the past for eligibility and for subsequent marking decisions. -/
structure Source (J : Type) where
  mark : Log J → J → Option Packet
  suffix : J → Reply Draw → Fin 2 → Word

abbrev Sources (J : Type) (n : Nat) := (Fin n × Fin 4) → Source J

structure Row (J : Type) where
  key : J
  earlier : List J
  packet : Packet
  raw : Lane
  suffix : Fin 2 → Word

def Row.seen (a : Row J) := a.key ∈ a.earlier

def Row.digest (a : Row J) : Seed :=
  ⟨Array.ofFn fun i : Fin 8 =>
    if h : i.val < 6 then BitVec.ofFin (a.raw ⟨i.val,h⟩)
    else a.suffix ⟨i.val - 6,by omega⟩⟩

theorem first_six (a : Row J) : firstSix a.digest = a.raw := by
  funext i
  unfold firstSix Seed.get Row.digest
  rw [Array.getElem?_eq_getElem (by simp; omega)]
  simp only [Array.getElem_ofFn,Option.getD_some,dite_eq_left i.isLt]

def Source.row (u : Source J) (h : Log J) (k : J) (p : Packet) (v : Reply Draw) : Row J :=
  ⟨k,h.map Prod.fst,p,v.2.2.2,u.suffix k v⟩

/-- Reverse the newest-first log while retaining all marked occurrences,
including repeated keys and equal messages. -/
def rows (u : Source J) : Log J → List (Row J)
  | [] => []
  | (k,v)::h =>
    match u.mark h k with
    | none => rows u h
    | some p => rows u h ++ [u.row h k p v]

/-- Use exactly the six raw words, in order, to compute the Ext6 point. -/
def pointOf (x : Lane) : Elem :=
  Ext.packed fun i => reduceRaw (BitVec.ofFin (x i))

theorem raw_point (d : Seed) :
    pointOf (firstSix d) = Ext.get ((List.ofFn d).map reduceRaw) 0 := by
  unfold pointOf Ext.get
  apply congrArg Ext.packed
  funext i
  fin_cases i <;> rfl

structure State extends Start where
  prior : List L

def Start.initial (s : Start) : State := ⟨s,[]⟩

def State.frame (s : State) (ws : Words) : Option Frame :=
  match s.point with
  | [] => none
  | p::ps => some ⟨s.terms,s.prior,s.req,s.seed,p,ps,ws⟩

def State.advance (s : State) (a : Row J) : State :=
  match s.point with
  | [] => s
  | p::ps =>
    let r := pointOf a.raw
    let req : Gkr.Request :=
      ⟨Ext.horner (Ext.group 4 a.packet.msg) r,Gkr.equalityFactor p r⟩
    ⟨⟨s.terms,ps,a.digest,req⟩,s.prior ++ [Host.Tower.decode r]⟩

/-- The complete reply becomes the next seed. The request uses the
unweighted Horner evaluation and replaces the equality factor. -/
theorem update (g : Hashes) (ts : Terms) (p : Elem) (ps : List Elem) (d : Seed)
    (q : Gkr.Request) (z : List L) (a : Row J)
    (chain : a.digest = g.chain d a.packet.msg) :
    let u := Gkr.step g d p a.packet.msg
    firstSix (g.chain d a.packet.msg) = a.raw ∧ pointOf a.raw = u.2.1 ∧
      State.advance ⟨⟨ts,p::ps,d,q⟩,z⟩ a =
        ⟨⟨ts,ps,u.1,u.2.2⟩,z ++ [Host.Tower.decode u.2.1]⟩ := by
  have raw := (congrArg firstSix chain.symm).trans (first_six a)
  have pt := (congrArg pointOf raw.symm).trans (raw_point _)
  refine ⟨raw,pt,?_⟩
  simp only [State.advance,pt,chain]
  rfl

attribute [local irreducible] NativeSampler.limit

def advance (s : Option State) (a : Row J) : Option State :=
  some ((s.getD a.packet.start.initial).advance a)

def prepare (s : Option State) (p : Packet) : Option Frame :=
  (s.getD p.start.initial).frame p.msg

def pick (u : Source J) (j : Nat) : FirstVisit.Pick J := fun h k =>
  if (rows u h).length = j then
    (u.mark h k).bind (prepare ((rows u h).foldl advance none))
  else none

def picks (src : Sources J n) (i : MainIndex n) : FirstVisit.Pick J :=
  pick (src i.1) i.2.val

def output (s : Option State) (a : Row J) : Option (J × Sample) :=
  if a.seen then none else (prepare s a.packet).map fun b => (a.key,b,a.raw)

/-- Repeats are holes in the output, not in the recursion. -/
def replay : Option State → List (Row J) → List (Option (J × Sample))
  | _,[] => []
  | s,a::as => output s a :: replay (advance s a) as

private theorem replay_length (s : Option State) (as : List (Row J)) :
    (replay s as).length = as.length := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => rw [replay,List.length_cons,ih,List.length_cons]

private theorem replay_snoc (s : Option State) (as : List (Row J)) (a : Row J) :
    replay s (as ++ [a]) = replay s as ++ [output (as.foldl advance s) a] := by
  induction as generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,replay,replay,List.cons_append,List.foldl_cons,ih]

private def atRound (u : Source J) (j : Nat) (h : Log J) :=
  ((replay none (rows u h))[j]?).join

private theorem at_snoc (as : List (Option (J × Sample))) (a : Option (J × Sample)) (j : Nat) :
    ((as ++ [a])[j]?).join = (as[j]?).join.or (if as.length = j then a else none) := by
  by_cases lt : j < as.length
  · rw [List.getElem?_append_left lt,ite_eq_right (by omega)]
    cases as[j]? <;> simp
  · rw [List.getElem?_eq_none (show as.length ≤ j by omega),List.getElem?_append_right (by omega)]
    by_cases eq : as.length = j
    · subst j
      simp
    · rw [List.getElem?_eq_none (by simp; omega),ite_eq_right eq]
      rfl

private def current (u : Source J) (j : Nat) (f : Tables J) (h : Log J) (k : J) :=
  (if k ∈ h.map Prod.fst then none else pick u j h k).map fun b => (k,b,FirstVisit.lane (f k))

private theorem at_cons (u : Source J) (j : Nat) (f : Tables J) (h : Log J) (k : J) :
    atRound u j ((k,(f k).val)::h) = (atRound u j h).or (current u j f h k) := by
  unfold atRound current
  cases mark : u.mark h k with
  | none =>
    simp only [rows,mark,pick,Option.bind_none,ite_self,Option.map_none]
    cases (replay none (rows u h))[j]? <;> simp
  | some p =>
    simp only [rows,mark,replay_snoc,at_snoc,replay_length]
    by_cases seen : k ∈ h.map Prod.fst <;> by_cases pos : (rows u h).length = j <;>
      simp only [output,Row.seen,Source.row,seen,pos,ite_true,ite_false,pick,mark,
        Option.bind_some,Option.map_none,FirstVisit.lane]

private theorem from_log (next : Strategy J (Reply Draw)) (u : Source J)
    (j : Nat) (f : Tables J) (fuel : Nat) (h : Log J) :
    atRound u j (Procedure.terminal next (fun k => (f k).val) fuel h) =
      (atRound u j h).or ((FirstVisit.select next (pick u j) f fuel h).map
        fun r => (r.1,r.2,FirstVisit.lane (f r.1))) := by
  induction fuel generalizing h with
  | zero => simp [Procedure.terminal,FirstVisit.select]
  | succ fuel ih =>
    cases step : next h with
    | none => simp [Procedure.terminal,FirstVisit.select,step]
    | some k =>
      rw [Procedure.terminal,step]
      simp only [FirstVisit.select,step,ih,at_cons,current]
      cases choice : (if k ∈ h.map Prod.fst then none else pick u j h k) <;>
        cases atRound u j h <;> rfl

/-- Exact lookup on every stopped log, without conditioning on acceptance. -/
theorem select_replay (t : Scenario J K) (u : Source J) (j : Nat) (f : Tables J) :
    (FirstVisit.select (ask t) (pick u j) f t.fuel []).map
        (fun r => (r.1,r.2,FirstVisit.lane (f r.1))) =
      ((replay none (rows u (Bridge.trace t f)))[j]?).join := by
  exact (from_log (ask t) u j f t.fuel []).symm

theorem view_replay (t : Scenario J K) (u : Source J) (j : Nat) (f : Tables J) :
    FirstVisit.view (ask t) (pick u j) t.fuel f =
      ((replay none (rows u (Bridge.trace t f)))[j]?).join.map Prod.snd := by
  rw [← select_replay,Option.map_map]
  rfl

def repeatedAt (as : List (Row J)) (j : Nat) : Prop :=
  ∃ a, as[j]? = some a ∧ a.seen

theorem view_absent (t : Scenario J K) (u : Source J) (j : Nat) (f : Tables J)
    (absent : (rows u (Bridge.trace t f)).length ≤ j) :
    FirstVisit.view (ask t) (pick u j) t.fuel f = none := by
  rw [view_replay,List.getElem?_eq_none (by rw [replay_length]; exact absent)]
  rfl

private theorem hole (s : Option State) (as : List (Row J)) (j : Nat)
    (old : repeatedAt as j) : ((replay s as)[j]?).join = none := by
  induction as generalizing s j with
  | nil => simp [repeatedAt] at old
  | cons a as ih =>
    cases j with
    | zero =>
      have seen : a.seen := by simpa [repeatedAt] using old
      simp [replay,output,seen]
    | succ j =>
      rw [replay,List.getElem?_cons_succ]
      exact ih _ _ (by simpa only [repeatedAt,List.getElem?_cons_succ] using old)

theorem view_repeated (t : Scenario J K) (u : Source J) (j : Nat) (f : Tables J)
    (old : repeatedAt (rows u (Bridge.trace t f)) j) :
    FirstVisit.view (ask t) (pick u j) t.fuel f = none := by
  rw [view_replay,hole _ _ _ old]
  rfl

/-- Prefix correspondence only. The terminal log may end early. Each
matched call uses the expanded coefficient chunk, including an inferred
tail, and the full eight-word chain reply at the preceding seed. -/
inductive Matches (g : Hashes) : List Elem → Seed → Words → List (Row J) → Prop
  | stop {ps d xs} : Matches g ps d xs []
  | call {p ps d xs} {a : Row J} {as}
      (chunk : a.packet.msg = xs.take 24)
      (reply : a.digest = g.chain d a.packet.msg)
      (later : Matches g ps a.digest (xs.drop 24) as) :
      Matches g (p::ps) d xs (a::as)

structure Aligned (g : Hashes) (b : Start) (xs : Words) (as : List (Row J)) : Prop where
  first : ∀ a, as.head? = some a → a.packet.start = b
  calls : Matches g b.point b.seed xs as

private theorem replay_scan {g : Hashes} {ps : List Elem} {d : Seed} {xs : Words}
    {as : List (Row J)} (m : Matches g ps d xs as) (ts : Terms) (q : Gkr.Request)
    (z : List L) (j : Nat) {r : Row J} (pos : as[j]? = some r) (newKey : ¬ r.seen) :
    ((replay (some ⟨⟨ts,ps,d,q⟩,z⟩) as)[j]?).join =
      ((scan g ts ps d q z xs)[j]?).map fun sample => (r.key,sample) := by
  induction m generalizing q z j with
  | stop => simp at pos
  | @call p ps d xs a as chunk reply _ ih =>
    obtain ⟨raw,_,next⟩ := update g ts p ps d q z a reply
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst r
      rw [replay,scan,← chunk]
      simp only [List.getElem?_cons_zero,Option.join_some,output,ite_eq_right newKey,
        prepare,Option.getD_some,State.frame,Option.map_some,Frame.draw,raw]
    | succ j =>
      rw [replay,List.getElem?_cons_succ,scan,List.getElem?_cons_succ,← chunk]
      simp only [advance,Option.getD_some,next]
      rw [show (Gkr.step g d p a.packet.msg).1 = a.digest from reply.symm]
      exact ih _ _ j (by rwa [List.getElem?_cons_succ] at pos)

/-- No freshness requirement on the preceding calls. Only the selected
key must be new in the full history at its own position. -/
theorem select_scan (t : Scenario J K) (u : Source J) (f : Tables J)
    {g : Hashes} {b : Start} {xs : Words} {r : Row J}
    (m : Aligned g b xs (rows u (Bridge.trace t f))) (j : Nat)
    (pos : (rows u (Bridge.trace t f))[j]? = some r) (newKey : ¬ r.seen) :
    (FirstVisit.select (ask t) (pick u j) f t.fuel []).map
        (fun a => (a.1,a.2,FirstVisit.lane (f a.1))) =
      ((scan g b.terms b.point b.seed b.req [] xs)[j]?).map fun sample => (r.key,sample) := by
  rw [select_replay]
  have start : replay none (rows u (Bridge.trace t f)) =
      replay (some b.initial) (rows u (Bridge.trace t f)) := by
    have init := m.first
    cases e : rows u (Bridge.trace t f) with
    | nil => rfl
    | cons a as =>
      rw [e] at init
      simp only [replay,output,prepare,advance,Option.getD_none,Option.getD_some,init a rfl]
  rw [start]
  exact replay_scan m.calls b.terms b.req [] j pos newKey

theorem view_scan (t : Scenario J K) (u : Source J) (f : Tables J)
    {g : Hashes} {b : Start} {xs : Words}
    (m : Aligned g b xs (rows u (Bridge.trace t f))) (j : Nat)
    (present : j < (rows u (Bridge.trace t f)).length)
    (newKey : ¬ repeatedAt (rows u (Bridge.trace t f)) j) :
    FirstVisit.view (ask t) (pick u j) t.fuel f =
      (scan g b.terms b.point b.seed b.req [] xs)[j]? := by
  have pos := List.getElem?_eq_getElem present
  have eq := select_scan t u f m j pos (fun old => newKey ⟨_,pos,old⟩)
  rw [view_replay,← select_replay,eq,Option.map_map]
  exact congrFun Option.map_id _

/-- A separate equality for each *reply*, not for its derived point,
frame or output. The previous full digest seeds the following call. -/
def chainReplies (g : Hashes) : Seed → List (Row J) → Prop
  | _,[] => True
  | d,a::as => a.digest = g.chain d a.packet.msg ∧ chainReplies g a.digest as

def expanded (as : List (Row J)) : Words := as.flatMap fun a => a.packet.msg

/-- Evidence for a completed stage can be supplied directly in terms
of the two streams of data, the expanded messages and chain answers. -/
structure Occurrences (g : Hashes) (b : Start) (front : List Event)
    (as : List (Row J)) : Prop where
  first : ∀ a, as.head? = some a → a.packet.start = b
  width : ∀ a ∈ as, a.packet.msg.length = 24
  messages : expanded as = stream true front
  replies : chainReplies g b.seed as

private theorem expanded_length (as : List (Row J))
    (width : ∀ a ∈ as, a.packet.msg.length = 24) :
    (expanded as).length = 24 * as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change (a.packet.msg ++ expanded as).length = _
    rw [List.length_append,width a List.mem_cons_self,
      ih (fun r hr => width r (List.mem_cons_of_mem _ hr)),List.length_cons]
    omega

private theorem match_expanded {g : Hashes} {d : Seed} {ps : List Elem} {as : List (Row J)}
    (width : ∀ a ∈ as, a.packet.msg.length = 24) (replies : chainReplies g d as)
    (size : as.length = ps.length) : Matches g ps d (expanded as) as := by
  induction as generalizing ps d with
  | nil => exact .stop
  | cons a as ih =>
    cases ps with
    | nil => simp at size
    | cons p ps =>
      rw [chainReplies] at replies
      have len := width a List.mem_cons_self
      change Matches g _ _ (a.packet.msg ++ expanded as) _
      refine .call (List.take_left' len).symm replies.1 ?_
      rw [List.drop_left' len]
      exact ih (fun r hr => width r (List.mem_cons_of_mem _ hr)) replies.2
        (Nat.succ.inj size)

/-- Derive the occurrence count and position-by-position alignment from
the checked walk. No cardinality or lookup on the final scan is assumed. -/
theorem checked_occurrences {cache : Cache} {g : Hashes} {ctx : Gkr.Generated.Context}
    {c : Gkr.Config} {s post : Gkr.Layer} {front : List Event} {last : Gkr.EndRounds}
    {xs ys : Words} {ts : Terms} {as : List (Row J)}
    (gate : Gkr.Generated.Checked cache g ctx c s front last xs ys post)
    (obs : Occurrences g ⟨ts,s.point,s.seed,(Gkr.select c s).request⟩ front as) :
    as.length = 24 ∧ Aligned g ⟨ts,s.point,s.seed,(Gkr.select c s).request⟩
      (stream true front) as := by
  have len : (stream true front).length = 24 * s.point.length := by
    obtain ⟨_,_,_,rfl,_,_,l,_,_,done⟩ := Gkr.rounds_width gate.transcript
    cases done
    rw [List.append_nil]
    exact l
  rw [← obs.messages,expanded_length _ obs.width] at len
  have size : as.length = s.point.length := by omega
  refine ⟨size.trans gate.inputPoint,obs.first,?_⟩
  rw [← obs.messages]
  exact match_expanded obs.width obs.replies size

/-- A stage on the actual record, with no view equality in its premises.
Its position within the 4×24 schedule is independent of message values.
The marker must account for the full stage, not just a successful prefix. -/
def Stage (t : Scenario J K) (v : Release) (src : Sources J n) (h : Log J)
    (i : Fin n × Fin 4) : Prop :=
  ∃ (g : Hashes), ∃ ctx c s front last xs ys post ts before after,
    Gkr.stages[i.2.val]? = some c ∧
    (trial v (t.finish (visible t h))).record.events =
      before ++ (front ++ ((xs ++ ys).map Event.explicit ++ after)) ∧
    Gkr.Generated.Checked v.setup g ctx c s front last xs ys post ∧
    ¬ correct ts [] s.point (Gkr.select c s).request ∧
    Host.Tower.decode (Gkr.Generated.accumulator ctx c.idx s.base xs) =
      relation ts (last.point.map Host.Tower.decode) ∧
    Occurrences g ⟨ts,s.point,s.seed,(Gkr.select c s).request⟩ front (rows (src i) h)

def Repeated (u : Source J) (h : Log J) : Prop :=
  ∃ j : Fin 24, repeatedAt (rows u h) j.val

def Eligible (t : Scenario J K) (v : Release) (src : Sources J n) (h : Log J) : Prop :=
  ∃ i, Stage t v src h i ∧ ¬ Repeated (src i) h

variable {t : Scenario J K} {v : Release} {f : Tables J}
  {src : Sources J n} {p : TraceEvents.Schedule J ι n}

/-- Composition can set the schedule's pick field to 'picks src'. The
other fields, in particular all indexed WHIR slots, are unchanged. -/
theorem main_case (schedule : p.pick = picks src)
    (e : Eligible t v src (Bridge.trace t f)) :
    MainCase (TraceEvents.frames t p) f v.setup
      (trial v (actual (ask t) t.fuel (t.finish ∘ visible t) f)).record.events := by
  obtain ⟨i,stage,newKey⟩ := e
  obtain ⟨g,ctx,c,s,front,last,xs,ys,post,ts,before,after,
    idx,record,checked,wrong,opened,obs⟩ := stage
  obtain ⟨count,aligned⟩ := checked_occurrences checked obs
  refine ⟨i,g,ctx,c,s,front,last,xs,ys,post,ts,before,after,
    idx,record,checked,wrong,opened,?_⟩
  intro j
  unfold TraceEvents.frames
  rw [schedule]
  exact view_scan t (src i) f aligned j.val (by rw [count]; exact j.isLt)
    (fun old => newKey ⟨j,old⟩)

abbrev pending (s : Scenario J K) (r : Release) :=
  Audit.pending (ask s) s.fuel s.test (s.finish ∘ visible s) r s.extra

theorem main (schedule : p.pick = picks src) (fault : pending t v f)
    (e : Eligible t v src (Bridge.trace t f)) :
    LocalComposition.main t v (TraceEvents.frames t p) f ∧
      ∃ i : MainIndex n, lost (TraceEvents.frames t p i f) := by
  have hit := main_case schedule e
  exact ⟨⟨fault,hit⟩,cover_main hit⟩

/-- In the absence of any main witness, every aligned checked stage
has at least one marked call at a previously visited key. -/
theorem after_main (schedule : p.pick = picks src)
    (left : LocalComposition.afterMain t v (TraceEvents.frames t p) f)
    (i : Fin n × Fin 4) (stage : Stage t v src (Bridge.trace t f) i) :
    Repeated (src i) (Bridge.trace t f) := by
  by_contra fresh
  exact left.2 (main_case schedule ⟨i,stage,fresh⟩)

/-- A trace lacks stage evidence, or every witnessed stage is blocked.
A lone repeat does not imply the absence of some other main witness. -/
def Outstanding (s : Scenario J K) (r : Release) (u : Sources J n) (h : Log J) : Prop :=
  (¬ ∃ i, Stage s r u h i) ∨
    ((∃ i, Stage s r u h i) ∧ ∀ i, Stage s r u h i → Repeated (u i) h)

theorem outstanding_iff (h : Log J) :
    Outstanding t v src h ↔ ¬ Eligible t v src h := by
  constructor
  · rintro (missing | ⟨_,blocked⟩) ⟨i,stage,ok⟩
    · exact missing ⟨i,stage⟩
    · exact ok (blocked i stage)
  · intro no
    by_cases existsStage : ∃ i, Stage t v src h i
    · refine .inr ⟨existsStage,fun i stage => ?_⟩
      by_contra ok
      exact no ⟨i,stage,ok⟩
    · exact .inl existsStage

/-- Charge ineligible cases only on the remaining pending tables. In
particular, keep the WHIR exclusion on the individual completion. -/
theorem residual (schedule : p.pick = picks src)
    (left : LocalComposition.residual t v (TraceEvents.frames t p) p.ids
      (TraceEvents.shifts p) f) :
    Outstanding t v src (Bridge.trace t f) ∧
      WhirLocal.unhandled (pending t v) p.ids (TraceEvents.shifts p) f :=
  ⟨(outstanding_iff _).mpr (fun e => left.1.2 (main_case schedule e)),left.1.1,left.2⟩

variable [Fintype J]

/-- The original full-table bound. This is the same 4×24 main allowance,
in units of 2^(-209), with no extra budget for reconstructing a frame. -/
theorem eligible_count (t : Scenario J K) (v : Release) (schedule : p.pick = picks src) :
    ((tables J space).filter fun f => Eligible t v src (Bridge.trace t f)).card * 2^209 ≤
      n * 96 * Gkr.Local.units * (tables J space).card := by
  have count : Fintype.card (MainIndex n) = n * 96 := by
    simp only [MainIndex,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc]
  rw [← count]
  exact indexed_count (TraceEvents.frames t p) (fun _ => FirstVisit.fresh _ _ _) _
    (fun _ e => cover_main (main_case schedule e))

variable {rs : Finset (Tables J)} {width : Nat} {plan : Plan J}

theorem eligible_price (v : Release) (schedule : p.pick = picks src)
    (cert : Bridge.Cover t rs width plan) :
    TraceEvents.Priced t rs (Eligible t v src) (n * 96 * Gkr.Local.units) := by
  unfold TraceEvents.Priced
  rw [← TraceEvents.observed_count cert]
  exact eligible_count t v schedule

/-- A sufficient per-representative count for TraceEvents.Rows. All
completions of a trace with eligible occurrence evidence are discharged.
The converse need not hold. Other witnesses may also cover a table. -/
def remaining (s : Scenario J K) (r : Release) (u : Sources J n)
    (p : TraceEvents.Schedule J ι n) (rep : Tables J) : Nat :=
  if Outstanding s r u (Bridge.trace s rep) then
    ((Bridge.fiber s rep).filter
      (WhirLocal.unhandled (pending s r) p.ids (TraceEvents.shifts p))).card
  else 0

theorem residual_card (t : Scenario J K) (v : Release) (schedule : p.pick = picks src)
    (rep : Tables J) :
    ((Bridge.fiber t rep).filter
      (LocalComposition.residual t v (TraceEvents.frames t p) p.ids (TraceEvents.shifts p))).card ≤
        remaining t v src p rep := by
  unfold remaining
  split
  · apply card_le_card
    intro g hg
    obtain ⟨mem,left⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem,(residual schedule left).2⟩
  · rename_i covered
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro g mem left
    have bad := (residual schedule left).1
    rw [(mem_filter.mp mem).2] at bad
    exact covered bad

theorem certify_rows (schedule : p.pick = picks src)
    (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    {cap : Tables J → Nat} (bounds : ∀ f ∈ rs, remaining t v src p f ≤ cap f)
    (fits : (∑ f ∈ rs, cap f) * 2^209 ≤ TraceEvents.room p * (tables J space).card) :
    TraceEvents.Rows t v rs p cap :=
  ⟨slots,paired,sizes,fun f hf => (residual_card t v schedule f).trans (bounds f hf),fits⟩

#print axioms first_six
#print axioms raw_point
#print axioms update
#print axioms select_replay
#print axioms view_replay
#print axioms view_absent
#print axioms view_repeated
#print axioms select_scan
#print axioms view_scan
#print axioms checked_occurrences
#print axioms main_case
#print axioms main
#print axioms after_main
#print axioms outstanding_iff
#print axioms residual
#print axioms eligible_count
#print axioms eligible_price
#print axioms residual_card
#print axioms certify_rows

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrVisit
end
