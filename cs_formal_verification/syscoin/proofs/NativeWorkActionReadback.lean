import NativeWorkConcreteActions
import NativeWorkConcreteBlocks
import NativeWorkAppCommitment
import NativeWorkAppDenseWhir
import NativeWorkAppDensePaths
import NativeWorkAppDensePathWidth
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseWinners
import NativeWorkAppDenseDrawWire
import NativeWorkAppDenseDrawWeave
import NativeWorkAppDenseJobClock
import NativeWorkAppDenseSerialWire
import NativeWorkStartWire
import NativeWorkEventWire
import NativeWorkObservationWire
import NativeWorkArchiveReader
import NativeWorkTranscriptSteps

/-!
FF09 standalone action readback.

Run with three arguments in order, as in inspect_app_standalone_workers.
  lean -j1 --run inspect_action_readback.lean APP_DIR PRODUCTS_FILE COMPONENT_DIR

The verifier action and read files, the prover records and the worker stream
are independent inputs. The executable uses the same pure preparation, push
and close operations as the theorem. Only the worker stream is chunked.
The representation of each regular file is its entire contents, with no
length prefix. File stability, I/O and capture provenance are outside Lean.

No per-compression logger occurs in these audit records. The regular command
reconstructs and re-evaluates action rows. checkRows additionally accepts
independently supplied, action-scoped typed observations. There is no new
binary format, and no claim that these observations are in the fixture.
-/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf bytes_words words_bytes)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job)
open DenseDrawOrder (Advances)
open ConcreteActions (Frame Event Slot)

attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete DenseWhir.replay

abbrev Bytes := List Byte

/-- The two starts/events pairs belong to different recordings. -/
structure Files (α : Type) where
  owner : α
  memStarts : α
  memEvents : α
  challenges : α
  products : α
  proof : α
  requests : α
  reads : α
  actions : α
  starts : α
  events : α
  advances : α

def Files.map {α β : Type} (x : Files α) (g : α → β) : Files β :=
  ⟨g x.owner, g x.memStarts, g x.memEvents, g x.challenges, g x.products,
    g x.proof, g x.requests, g x.reads, g x.actions, g x.starts, g x.events, g x.advances⟩

abbrev Data := Files Words
abbrev Raw := Files Bytes

def sizes (x : Data) : Bool :=
  x.owner.length == 1589 && x.memStarts.length == 13 && x.memEvents.length == 47 &&
  x.challenges.length == 42 && x.products.length == 2112 && x.proof.length == 141692 &&
  x.requests.length == 5110 && x.reads.length == 2227 && x.actions.length == 18509 &&
  x.starts.length == 468 && x.events.length == 1220 && x.advances.length == 77*17

def unpack (b : Raw) : Option Data := do
  let owner ← wordsOf b.owner
  let ms ← wordsOf b.memStarts
  let me ← wordsOf b.memEvents
  let ch ← wordsOf b.challenges
  let products ← wordsOf b.products
  let tape ← wordsOf b.proof
  let requests ← wordsOf b.requests
  let reads ← wordsOf b.reads
  let actions ← wordsOf b.actions
  let starts ← wordsOf b.starts
  let events ← wordsOf b.events
  let advances ← wordsOf b.advances
  return ⟨owner,ms,me,ch,products,tape,requests,reads,actions,starts,events,advances⟩

theorem unpack_iff {b : Raw} {x : Data} :
    unpack b = some x ↔ b = x.map bytesOf := by
  constructor
  · intro h
    simp only [unpack,Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,a,_,c,_,d,_,e,_,f,_,g,_,i,_,j,_,k,_,l,_,m,_,n,hx⟩ := h
    cases hx
    simp only [Files.map,bytes_words a,bytes_words c,bytes_words d,bytes_words e,
      bytes_words f,bytes_words g,bytes_words i,bytes_words j,bytes_words k,
      bytes_words l,bytes_words m,bytes_words n]
  · rintro rfl
    simp only [unpack,Files.map,words_bytes,Bind.bind,Option.bind_some,pure]

def reference (x : Data) := (x.products.drop (192*6)).take 192

/-- Give each block the absolute action number, including intervening digest
views in that numbering. The list position is the absolute block occurrence.
ConcreteBlocks.Entry.ordinal counts blocks within one call. -/
def numbered : Nat → List Frame → List (Nat × ConcreteBlocks.Entry)
  | _,[] => []
  | i,f::fs => (f.rows.map fun e => (i,e)) ++ numbered (i+1) fs

theorem unnumber (i : Nat) (fs : List Frame) :
    (numbered i fs).map Prod.snd = ConcreteActions.rows fs := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
    rw [numbered,List.map_append,ih,List.map_map]
    change f.rows.map id ++ ConcreteActions.rows fs = _
    rw [List.map_id]
    all_goals rfl

theorem numbered_append (i : Nat) (xs ys : List Frame) :
    numbered i (xs ++ ys) = numbered i xs ++ numbered (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    change (x.rows.map fun e => (i,e)) ++ numbered (i+1) (xs ++ ys) =
      ((x.rows.map fun e => (i,e)) ++ numbered (i+1) xs) ++ numbered (i+(x::xs).length) ys
    rw [ih,List.append_assoc,List.length_cons,show i+1+xs.length = i+(xs.length+1) by omega]

/-- A lossless field view for comparison. The CV and padded message in the
address are unsigned word values. The other four fields are UInt32 arrays
in lane order, before preparation, after preparation, after ten rounds and
after feed-forward. No first-block flag is added to the compression. -/
structure Sample where
  frameNo : Nat
  blockNo : Nat
  liveWords : Nat
  cumulativeBytes : Nat
  chaining : List Nat
  message : List Nat
  lowCounter : Nat
  last : Bool
  cv : Array UInt32
  input : Array UInt32
  mixed : Array UInt32
  output : Array UInt32
  deriving DecidableEq

def pack (i : Nat) (e : ConcreteBlocks.Entry) (s : ConcreteBlocks.States) : Sample :=
  ⟨i,e.ordinal,e.used,e.bytes,(List.ofFn e.address.1).map Fin.val,
    (List.ofFn e.address.2.1).map Fin.val,e.address.2.2.1.val,e.address.2.2.2,
    s.cv,s.input,s.mixed,s.output⟩

def report (p : Nat × ConcreteBlocks.Entry) := pack p.1 p.2 p.2.states
def evaluate (p : Nat × ConcreteBlocks.Entry) := pack p.1 p.2 (ConcreteBlocks.execute p.2.address)

def samples (fs : List Frame) := (numbered 0 fs).map report

theorem reevaluated (fs : List Frame) :
    samples fs = (numbered 0 fs).map evaluate := by
  unfold samples
  apply List.map_congr_left
  rintro ⟨i,e⟩ h
  have mem : e ∈ (numbered 0 fs).map Prod.snd := List.mem_map.mpr ⟨(i,e),h,rfl⟩
  rw [unnumber] at mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  change pack i e e.states = pack i e (ConcreteBlocks.execute e.address)
  rw [ConcreteActions.executed fs k e hk]

theorem sample_count (fs : List Frame) :
    (samples fs).length = (ConcreteActions.rows fs).length := by
  rw [samples,List.length_map,← unnumber 0 fs,List.length_map]

theorem sample_at (pre post : List Frame) (f : Frame) (j : Nat) (e : ConcreteBlocks.Entry)
    (atBlock : f.rows[j]? = some e) :
    (samples (pre ++ f::post))[(ConcreteActions.rows pre).length + j]? =
      some (pack pre.length e (ConcreteBlocks.execute e.address)) := by
  have len := congrArg List.length (unnumber 0 pre)
  rw [List.length_map] at len
  have lt : j < (f.rows.map fun x => (pre.length,x)).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp atBlock).choose
  have localRows : numbered pre.length (f::post) =
      (f.rows.map fun x => (pre.length,x)) ++ numbered (pre.length+1) post := rfl
  rw [reevaluated,numbered_append,Nat.zero_add,localRows,
    List.getElem?_map,← len,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left lt,List.getElem?_map,atBlock]
  all_goals rfl

/-! Coordinates in reads.le32. A verification has 20 words. A raw block
has three header words followed by eight digest words. For an ordinary
continuation the key is the preceding raw digest. For a fresh draw the
single raw record follows the last raw record of the preceding gate. -/

inductive Kind where
  | gated | gkr | fresh
  deriving DecidableEq

structure Route where
  kind : Kind
  keyAt : Nat
  replyAt : Nat
  deriving DecidableEq

def links (k : Kind) (base n : Nat) : List Route :=
  (List.range (n-1)).map fun i => ⟨k,base+11*i+3,base+11*i+14⟩

def localRoutes (p : Nat) : Slot → List Route
  | .commit _ _ n => links .gkr p n
  | .work _ n => links .gated (p+20) n
  | .fresh => [⟨.fresh,p-8,p+3⟩]

def routes : Nat → List Slot → List Route
  | _,[] => []
  | p,x::xs => localRoutes p x ++ routes (p+x.readSize) xs

def routePlan := routes 0 ConcreteActions.plan
def onlyKind (k : Kind) (rs : List Route) := rs.filter fun r => decide (r.kind = k)

theorem layout :
    routePlan.length = 77 ∧ (onlyKind .gated routePlan).length = 49 ∧
    (onlyKind .gkr routePlan).length = 23 ∧ (onlyKind .fresh routePlan).length = 5 ∧
    (routePlan.take 24).map Route.kind = .gated :: List.replicate 23 .gkr ∧
    (routePlan.drop 24 |>.take 31).map Route.kind = List.replicate 30 .gated ++ [.fresh] ∧
    routePlan.all (fun r => decide (r.keyAt+11 = r.replyAt ∧ r.replyAt+8 ≤ 2227)) = true := by
  decide +kernel

def positions {α : Type} (test : α → Bool) : Nat → List α → List Nat
  | _,[] => []
  | i,x::xs => if test x then i :: positions test (i+1) xs else positions test (i+1) xs

def freshMark (m : ConcreteActions.Mark) := m.1 == 2
def freshRoute (r : Route) := decide (r.kind = Kind.fresh)

/-- Compute both ordinal lists from the two schedules, without reading
keys or comparing digest contents. All positions are zero-based. -/
theorem fresh_layout :
    positions freshMark 0 ConcreteActions.marks = [711,719,727,735,742] ∧
    positions freshRoute 0 routePlan = [54,66,70,73,75] := by
  decide +kernel

theorem routes_append (p : Nat) (xs ys : List Slot) :
    routes p (xs ++ ys) =
      routes p xs ++ routes (p+(xs.map Slot.readSize).sum) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    change localRoutes p x ++ routes (p+x.readSize) (xs ++ ys) =
      (localRoutes p x ++ routes (p+x.readSize) xs) ++
        routes (p+((x::xs).map Slot.readSize).sum) ys
    rw [ih,List.append_assoc,List.map_cons,List.sum_cons,Nat.add_assoc]

attribute [local irreducible] routePlan ConcreteActions.plan

/-- Offset in reads and ordinal in advances come from the very same event
prefix. This also covers empty local slices and repeated keys. -/
theorem routes_at {es : List Event} (sch : es.map Event.slot = ConcreteActions.plan)
    (pre post : List Event) (x : Event) (pos : es = pre ++ x::post) :
    let p := (pre.flatMap (Event.read ConcreteBlocks.transcript)).length
    let i := (routes 0 (pre.map Event.slot)).length
    (routePlan.drop i).take (localRoutes p x.slot).length = localRoutes p x.slot := by
  dsimp only
  rw [routePlan,← sch,pos,List.map_append,List.map_cons,routes_append,
    List.drop_left,Nat.zero_add,routes,ConcreteActions.read_size,List.take_left]

abbrev Pair := Words × Words

def fromRead (ws : Words) (r : Route) : Pair :=
  ((ws.drop r.keyAt).take 8,(ws.drop r.replyAt).take 8)

def fromAdvance (a : Nat × Words) : Pair :=
  (a.2,List.ofFn (DenseDispatch.concrete a.2))

def fromFresh (f : Frame) : List Pair :=
  if f.tag.toNat = 2 then [(List.ofFn f.key,f.data)] else []

def linked (ws : Words) (fs : List Frame) (ds : Advances) : Bool :=
  (routePlan.map (fromRead ws) == ds.map fromAdvance) &&
  ((onlyKind .fresh routePlan).map (fromRead ws) == fs.flatMap fromFresh)

/-- One positional comparison covers all 17 words of the prover row,
both raw slices and the computed ten-round reply. -/
theorem advance_at {ds : Advances} {ws rs : Words} {fs : List Frame} {i : Nat} {r : Route}
    (read : DenseDrawWire.read 77 ws = some ds)
    (ok : linked rs fs ds = true) (hit : routePlan[i]? = some r) :
    ∃ a : Nat × Words, ds[i]? = some a ∧ ws[17*i]? = some (BitVec.ofNat 32 a.1) ∧
      (ws.drop (17*i+1)).take 8 = (rs.drop r.keyAt).take 8 ∧
      (ws.drop (17*i+9)).take 8 = (rs.drop r.replyAt).take 8 ∧
      (rs.drop r.keyAt).take 8 = a.2 ∧
      (rs.drop r.replyAt).take 8 = List.ofFn (ConcreteBlocks.ordinary a.2).get ∧
      (ConcreteBlocks.ordinaryLog a.2).length = 1 := by
  have eq : routePlan.map (fromRead rs) = ds.map fromAdvance :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
  have idx : (ds.map fromAdvance)[i]? = some (fromRead rs r) := by
    rw [← eq,List.getElem?_map,hit]
    all_goals rfl
  rw [List.getElem?_map] at idx
  obtain ⟨a,atA,same⟩ := Option.map_eq_some_iff.mp idx
  obtain ⟨time,key,out⟩ := DenseDrawWire.atIndex read atA
  have k : a.2 = (rs.drop r.keyAt).take 8 := congrArg Prod.fst same
  have d : List.ofFn (DenseDispatch.concrete a.2) = (rs.drop r.replyAt).take 8 :=
    congrArg Prod.snd same
  refine ⟨a,atA,time,key.trans k,out.trans d,k.symm,?_,?_⟩
  · rw [ConcreteBlocks.ordinary_eq]
    rw [DenseDispatch.concrete] at d
    exact d.symm
  · have size := (DenseDrawWire.decoded read).2.1 a (List.mem_iff_getElem?.mpr ⟨i,atA⟩)
    have eight : a.2.length = 8 := size.2
    rw [ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,ConcreteBlocks.count,eight]
    all_goals decide

/-- Preparation uses a single fold for the owner, component, job plan and
advance demand. Frame parsing consumes the unmodified action file. -/
structure Prepared where
  view : View
  fold : DenseWhir.Fold
  jobs : List Job
  draws : Advances
  frames : List Frame

def enter (x : Data) : Option (View × DenseWhir.Fold) := do
  guard (sizes x)
  let v ← App.decode x.owner
  let r ← readRun (bytesOf x.memStarts) (bytesOf x.memEvents)
  guard (Masks.TopOK v.tops &&
    checkedDraw (App.seed v) r (bytesOf x.memStarts) (bytesOf x.memEvents) x.challenges)
  let f ← DenseWhir.replay v x.challenges (reference x) x.proof x.requests x.reads x.actions
  return (v,f)

def scan (ws : Words) : Option (List Frame) := do
  let p ← ConcreteActions.parse 747 ws
  guard p.2.isEmpty
  let rows := numbered 0 p.1
  guard (rows.length == 851)
  guard (decide (rows.map report = rows.map evaluate))
  return p.1

def prepare (x : Data) : Option Prepared := do
  let a ← enter x
  let b ← DenseJobClock.check a.2 x.proof (bytesOf x.starts) (bytesOf x.events) x.advances
  let fs ← scan x.actions
  guard (linked x.reads fs b.2)
  return ⟨a.1,a.2,b.1,b.2,fs⟩

/-- No successful-parser premise. The replay and its EOF test force the
same result for the independent scan, including its re-execution test. -/
theorem scan_complete {v : View} {e ref tape calls reads actions : Words}
    {f : DenseWhir.Fold}
    (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (done : DenseWhir.finished f.s = true) :
    ∃ es fs, ConcreteActions.Complete v e reads actions f es fs ∧ scan actions = some fs := by
  obtain ⟨es,fs,h⟩ := ConcreteActions.complete rep done
  have len : (numbered 0 fs).length = 851 := by
    have l := congrArg List.length (unnumber 0 fs)
    rw [List.length_map,h.blocks] at l
    exact l
  have eq : (numbered 0 fs).map report = (numbered 0 fs).map evaluate := reevaluated fs
  have tested := decide_eq_true eq
  refine ⟨es,fs,h,?_⟩
  simp only [scan,h.allFrames,Bind.bind,Option.bind_some,List.isEmpty_nil,len,
    beq_self_eq_true,tested,guard,↓reduceIte,pure]

structure Entered (x : Data) (v : View) (f : DenseWhir.Fold) : Prop where
  lengths : sizes x = true
  owner : App.decode x.owner = some v
  memory : ∃ r, readRun (bytesOf x.memStarts) (bytesOf x.memEvents) = some r ∧
    (Masks.TopOK v.tops &&
      checkedDraw (App.seed v) r (bytesOf x.memStarts) (bytesOf x.memEvents) x.challenges) = true
  replay : DenseWhir.replay v x.challenges (reference x) x.proof x.requests x.reads x.actions =
    some f

theorem entered {x : Data} {v : View} {f : DenseWhir.Fold} (ok : enter x = some (v,f)) :
    Entered x v f := by
  simp only [enter,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,len,_,owner,r,mem,_,test,_,rep,res⟩ := ok
  split at len <;> try contradiction
  rename_i sizesOK
  split at test <;> try contradiction
  rename_i check
  cases res
  exact ⟨sizesOK,owner,⟨r,mem,check⟩,rep⟩

def registered (x : Data) :=
  DenseWhir.registered x.owner x.challenges (reference x) x.proof x.requests x.reads x.actions
    (bytesOf x.memStarts) (bytesOf x.memEvents) (bytesOf x.starts) (bytesOf x.events)

theorem registration {x : Data} {v : View} {f : DenseWhir.Fold}
    (h : Entered x v f) (done : DenseWhir.finished f.s = true)
    (events : DenseWhir.matchEvents f.s (bytesOf x.starts) (bytesOf x.events) = true) :
    registered x = true := by
  obtain ⟨r,mem,draw⟩ := h.memory
  rw [registered,DenseWhir.registered,h.owner,mem]
  change ((Masks.TopOK v.tops &&
      checkedDraw (App.seed v) r (bytesOf x.memStarts) (bytesOf x.memEvents) x.challenges) &&
    DenseWhir.accepted v x.challenges (reference x) x.proof x.requests x.reads x.actions
      (bytesOf x.starts) (bytesOf x.events)) = true
  rw [draw,DenseWhir.accepted,h.replay]
  change (true && (DenseWhir.finished f.s &&
    DenseWhir.matchEvents f.s (bytesOf x.starts) (bytesOf x.events))) = true
  rw [done,events]
  rfl

/-- Count the incoming GKR hash separately. The 178 words are determined
by the owner geometry and the checked challenge file. -/
theorem incoming {x : Data} {v : View} {f : DenseWhir.Fold} (h : Entered x v f) :
    let msg := v.tops ++ x.challenges ++ v.init
    DenseGkr.incoming v x.challenges = ConcreteBlocks.ordinary msg ∧
    msg.length = 178 ∧ (ConcreteBlocks.ordinaryLog msg).length = 12 := by
  have geom := (canonical_owner h.owner).2.2.1
  simp only [App.geometry,decide_eq_true_eq] at geom
  have lens := h.lengths
  simp only [sizes,Bool.and_eq_true,beq_iff_eq] at lens
  have len : x.challenges.length = 42 := lens.1.1.1.1.1.1.1.1.2
  dsimp only
  rw [ConcreteBlocks.ordinary_eq,ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,
    ConcreteBlocks.count,List.length_append,List.length_append,geom.1,geom.2.1,len]
  exact ⟨rfl,rfl,rfl⟩

theorem split_clock {f : DenseWhir.Fold} {st ev : Bytes} {tape ws : Words}
    {js : List Job} {ds : Advances}
    (pass : DenseJobClock.check f tape st ev ws = some (js,ds)) :
    DenseWorkers.inputs f.s st ev = some js ∧ DenseDrawWire.demand f tape ws = some ds ∧
    ds.map Prod.fst = DenseJobClock.offsets js := by
  simp only [DenseJobClock.check,Bind.bind,pure,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨_,h,_,d,_,g,res⟩ := pass
  split at g <;> try contradiction
  rename_i eq
  cases res
  exact ⟨h,d,beq_iff_eq.mp eq⟩

structure Bound (x : Data) (a : Prepared) (es : List Event) : Prop where
  entry : Entered x a.view a.fold
  registration : registered x = true
  done : DenseWhir.finished a.fold.s = true
  inventory : ConcreteActions.Complete a.view x.challenges x.reads x.actions a.fold es a.frames
  clock : DenseJobClock.check a.fold x.proof (bytesOf x.starts) (bytesOf x.events) x.advances =
    some (a.jobs,a.draws)
  jobs : DenseWorkers.inputs a.fold.s (bytesOf x.starts) (bytesOf x.events) = some a.jobs
  demand : DenseDrawWire.demand a.fold x.proof x.advances = some a.draws
  timing : a.draws.map Prod.fst = DenseJobClock.offsets a.jobs
  order : a.jobs.map Job.key = es.flatMap Event.jobs
  links : linked x.reads a.frames a.draws = true

theorem prepared {x : Data} {a : Prepared} (pass : prepare x = some a) :
    ∃ es, Bound x a es := by
  simp only [prepare,Bind.bind,pure,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨⟨v,f⟩,start,⟨js,ds⟩,check,fs,seen,_,g,res⟩ := pass
  split at g <;> try contradiction
  rename_i linksOK
  cases res
  have h := entered start
  obtain ⟨jobs,demand,time⟩ := split_clock check
  obtain ⟨done,events,keys,_⟩ := DenseWorkers.inputs_index jobs
  obtain ⟨es,gs,inv,scanOK⟩ := scan_complete h.replay done
  have eq : gs = fs := Option.some.inj (scanOK.symm.trans seen)
  subst gs
  exact ⟨es,h,registration h done events,done,inv,check,jobs,demand,time,
    keys.trans inv.history,linksOK⟩

variable {x : Data} {a : Prepared} {es : List Event}

/-- The actual replay consumes all four cursor files. Owner registration
and the chronology of actions, reads and jobs refer to this one fold. -/
theorem Bound.exhausted (h : Bound x a es) :
    a.fold.s.c.tape = [] ∧ a.fold.s.c.calls = [] ∧ a.fold.s.c.reads = [] ∧
    a.fold.s.c.actions = [] ∧ a.fold.s.c.prior = 173 ∧
    a.fold.s.history.reverse.map DenseWhir.Work.bits = DenseWhir.widths := by
  have t := h.done
  simp only [DenseWhir.finished,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at t
  exact ⟨t.1.1.1.1.1,t.1.1.1.1.2,t.1.1.1.2,t.1.1.2,t.1.2,t.2⟩

theorem Bound.emitted (h : Bound x a es) :
    let log := es.flatMap (Event.log Blake.hashes)
    x.actions = TranscriptSteps.steps 0 log ∧
    x.reads = log.flatMap TranscriptSteps.Action.read ∧
    (onlyKind .fresh routePlan).map (fromRead x.reads) = a.frames.flatMap fromFresh ∧
    a.draws.map Prod.snd =
      DenseDrawPlan.inputs x.proof DenseDispatch.concrete (es.flatMap Event.jobs) := by
  have t := h.inventory
  refine ⟨t.actionWire.trans t.emitted.symm,t.readWire.trans t.copied.symm,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.links).2,?_⟩
  rw [← t.history]
  exact (DenseDrawWire.accepted h.demand).2

theorem Bound.fresh_positions (h : Bound x a es) :
    positions freshMark 0 (a.frames.map Frame.mark) = [711,719,727,735,742] ∧
    positions freshRoute 0 routePlan = [54,66,70,73,75] ∧
    (onlyKind .fresh routePlan).map (fromRead x.reads) = a.frames.flatMap fromFresh := by
  rw [h.inventory.kinds]
  exact ⟨fresh_layout.1,fresh_layout.2,beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.links).2⟩

/-! Merkle authentication is separate from the transcript action schedule.
Count leaf evaluations by opening occurrence. A repeated leaf can skip
its path, and saved siblings can be reused. There is no fixed per-query
charge for internal nodes here. -/

def leafRows (h : DensePaths.Hit) := ConcreteBlocks.ordinaryLog h.data
def leafWidth (r : DenseWhir.Round) := max 1 ((DensePaths.length r + 15) / 16)
def leafCost (r : DenseWhir.Round) := r.queries * leafWidth r

theorem leaf_size {ctx : DenseWhir.Context} {h : DensePaths.Hit}
    (valid : DensePaths.Hit.checked ctx h) :
    (leafRows h).length = leafWidth ctx.r ∧
    DenseWhir.digest h.data = List.ofFn (ConcreteBlocks.ordinary h.data) := by
  unfold DensePaths.Hit.checked at valid
  obtain ⟨data,_,_,bound⟩ := DensePathWidth.authenticated valid
  have le : DensePaths.length ctx.r ≤ h.before.c.tape.length :=
    Nat.le_trans (Nat.le_add_right _ _) bound
  constructor
  · rw [leafRows,ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,
      ConcreteBlocks.count,data,List.length_take,Nat.min_eq_left le]
    all_goals rfl
  · rw [DenseWhir.digest,ConcreteBlocks.ordinary_eq]

theorem leaf_sum (ctx : DenseWhir.Context) (hs : List DensePaths.Hit)
    (valid : ∀ h ∈ hs, DensePaths.Hit.checked ctx h) :
    (hs.flatMap leafRows).length = hs.length * leafWidth ctx.r := by
  induction hs with
  | nil => simp only [List.flatMap_nil,List.length_nil,Nat.zero_mul]
  | cons h hs ih =>
    have len := (leaf_size (valid h List.mem_cons_self)).1
    have tail := ih (fun z m => valid z (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,List.length_append,len,tail,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem Bound.merkle (h : Bound x a es) :
    ∃ (first : DenseWhir.Fold) (batches : List DensePaths.Batch),
      DensePaths.Sequence first DenseWhir.schedule a.fold batches ∧
      (batches.flatMap DensePaths.Batch.hits).length = 594 ∧
      (batches.flatMap fun b => b.hits.flatMap leafRows).length = 4147 ∧
      ∀ b ∈ batches, DensePaths.Recorded b := by
  obtain ⟨_,_,_,first,batches,_,_,_,_,_,seq,rounds,_,num,_⟩ :=
    DensePaths.all_six h.entry.replay
  have recs := (DensePaths.inventory seq).2.2
  refine ⟨first,batches,seq,num,?_,recs⟩
  have same : batches.map (fun b => (b.hits.flatMap leafRows).length) =
      (batches.map (fun b => b.ctx.r)).map leafCost := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b mem
    obtain ⟨_,len,_,checked⟩ := DensePaths.occurrence (recs b mem).2
    change (b.hits.flatMap leafRows).length = b.ctx.r.queries * leafWidth b.ctx.r
    rw [leaf_sum b.ctx b.hits (fun z m => (checked z m).1),len]
  rw [List.length_flatMap]
  change (batches.map (fun b => (b.hits.flatMap leafRows).length)).sum = 4147
  rw [same,rounds]
  all_goals decide +kernel

/-! Workers. Byte carry and absolute tickets persist even across a chunk
ending in the middle of a word. -/

structure Cursor where
  wire : ObservationWire.Stream
  worker : DenseWorkers.State

def boot (js : List Job) : Cursor := ⟨ObservationWire.initial,{rest := js}⟩

def push (c : Cursor) (bs : Bytes) : Option Cursor := do
  let t ← ObservationWire.feed c.wire bs
  let u ← DenseWorkers.chunk c.worker c.wire.count t.1
  return ⟨t.2,u⟩

def closed (c : Cursor) :=
  ObservationWire.finish c.wire && DenseWorkers.done c.worker c.wire.count

theorem pushed {js : List Job} {bs more : Bytes} {c d : Cursor}
    (prev : DenseWorkers.Segments js bs c.wire c.worker)
    (ok : push c more = some d) :
    DenseWorkers.Segments js (bs ++ more) d.wire d.worker := by
  simp only [push,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨ys,t⟩,read,u,step,res⟩ := ok
  cases res
  exact DenseWorkers.Segments.push prev read step

theorem streamed {js : List Job} {bs : Bytes} {c d : Cursor} {parts : List Bytes}
    (prev : DenseWorkers.Segments js bs c.wire c.worker)
    (ok : parts.foldlM push c = some d) :
    DenseWorkers.Segments js (bs ++ parts.flatten) d.wire d.worker := by
  induction parts generalizing bs c with
  | nil =>
    have eq : c = d := Option.some.inj (show some c = some d from ok)
    subst c
    rw [List.flatten_nil,List.append_nil]
    exact prev
  | cons b parts ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,step,tail⟩ := ok
    rw [List.flatten_cons,← List.append_assoc]
    exact ih (pushed prev step) tail

structure Result where
  plan : Prepared
  last : Cursor

def checkWords (x : Data) (parts : List Bytes) : Option Result := do
  let p ← prepare x
  let c ← parts.foldlM push (boot p.jobs)
  guard (closed c)
  return ⟨p,c⟩

def check (b : Raw) (parts : List Bytes) : Option Result := do
  let x ← unpack b
  checkWords x parts

/-- The observation bytes and all absolute tickets remain available in the
statement, without retaining the whole worker stream in the IO loop. -/
structure Measured (a : Prepared) (bs : Bytes) (c : Cursor) (os : List Observation) : Prop where
  segments : DenseWorkers.Segments a.jobs bs c.wire c.worker
  eof : ObservationWire.finish c.wire = true
  done : DenseWorkers.done c.worker c.wire.count = true
  decode : ObservationWire.decode bs = some os
  bytes : bs = ObservationWire.wire os
  replay : os.foldlM DenseWorkers.advance ({rest := a.jobs} : DenseWorkers.State) = some c.worker
  count : os.length = c.wire.count
  jobs : a.jobs.length = 36
  total : DenseJobClock.total a.jobs = c.wire.count
  issued : c.worker.issued = (DenseWorkers.tickets 0 os).length
  passed : c.worker.passed = ((DenseWorkers.tickets 0 os).map fun p => p.2.passed.toNat).sum
  completions : ((DenseWorkers.tickets 0 os).map Prod.fst).Perm (os.flatMap DenseWorkers.finishedAt)
  unique : (os.flatMap DenseWorkers.finishedAt).Nodup
  digests : os.flatMap DenseWinners.digestOf = a.jobs.map Job.digest
  clock : DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) c.wire.count =
    some (DenseJobClock.stamps 0 a.jobs)
  weave : ∃! xs : List DenseMixTrace.Row,
    xs.flatMap DenseMixTrace.events = os ∧ DenseDrawOrder.stamp 0 xs = a.draws

structure Evidence (x : Data) (bs : Bytes) (y : Result)
    (es : List Event) (os : List Observation) : Prop where
  bound : Bound x y.plan es
  measured : Measured y.plan bs y.last os
  actual : y.plan.draws =
    (DenseDrawClock.expand ((DenseDrawClock.events 0 os).map Prod.snd)).zip
      (DenseDrawPlan.inputs x.proof DenseDispatch.concrete (y.plan.jobs.map Job.key))
  count : y.plan.draws.length = 77
  advances : x.advances = y.plan.draws.flatMap DenseDrawWire.frame

variable {c : Cursor} {os : List Observation} {bs : Bytes} {b : Raw} {parts : List Bytes} {y : Result}

theorem measured (h : Bound x a es) (seg : DenseWorkers.Segments a.jobs bs c.wire c.worker)
    (endOK : closed c = true) : ∃ obs, Evidence x bs ⟨a,c⟩ es obs := by
  obtain ⟨eof,done⟩ := Bool.and_eq_true_iff.mp endOK
  obtain ⟨_,_,len,total,obs,dec,clock,actual,count,wire⟩ :=
    DenseJobClock.checked h.clock seg eof done
  obtain ⟨ys,read,run,_,issued,passed,perm,unique⟩ := DenseWorkers.exact_stream seg eof done
  have eq : ys = obs := Option.some.inj (read.symm.trans dec)
  subst ys
  have bytes := (ObservationWire.encode_iff.mp (ObservationWire.decode_iff.mp dec)).2
  have digests : obs.flatMap DenseWinners.digestOf = a.jobs.map Job.digest :=
    DenseWinners.digest_order run done
  have weave := DenseDrawWeave.uniqueStream clock h.timing
  exact ⟨obs,h,⟨seg,eof,done,dec,bytes,run,(DenseDrawClock.position clock).1,len,total,
    issued,passed,perm,unique,digests,clock,weave⟩,actual,count,wire⟩

theorem words_sound (pass : checkWords x parts = some y) :
    ∃ es os, Evidence x parts.flatten y es os := by
  simp only [checkWords,Bind.bind,pure,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨p,start,t,steps,_,endTest,res⟩ := pass
  split at endTest <;> try contradiction
  rename_i endOK
  cases res
  obtain ⟨es,h⟩ := prepared start
  have first : DenseWorkers.Segments p.jobs [] (boot p.jobs).wire (boot p.jobs).worker :=
    DenseWorkers.Segments.start
  have seg := streamed first steps
  rw [List.nil_append] at seg
  exact ⟨es,measured h seg endOK⟩

/-- Sole premise for the file interface. Decoding, the registered replay,
both clocks, all EOF tests and the complete inventory are conclusions. -/
theorem sound (pass : check b parts = some y) :
    ∃ (x : Data) (es : List Event) (os : List Observation),
      b = x.map bytesOf ∧ Evidence x parts.flatten y es os := by
  simp only [check,Bind.bind,Option.bind_eq_some_iff] at pass
  obtain ⟨x,read,ok⟩ := pass
  obtain ⟨es,os,h⟩ := words_sound ok
  exact ⟨x,es,os,unpack_iff.mp read,h⟩

/-- At each of the 77 positions recover the measured worker offset, the
key and response on both recordings, and the single ordinary compression.
Offsets count worker records from the beginning of the capture. -/
theorem Evidence.advance (h : Evidence x bs y es os) (i : Nat) (hi : i < 77) :
    ∃ (r : Route) (d : Nat × Words), routePlan[i]? = some r ∧ y.plan.draws[i]? = some d ∧
      (DenseDrawClock.expand ((DenseDrawClock.events 0 os).map Prod.snd))[i]? = some d.1 ∧
      x.advances[17*i]? = some (BitVec.ofNat 32 d.1) ∧ d.1 < 2^32 ∧
      (x.advances.drop (17*i+1)).take 8 = (x.reads.drop r.keyAt).take 8 ∧
      (x.advances.drop (17*i+9)).take 8 = (x.reads.drop r.replyAt).take 8 ∧
      (x.reads.drop r.keyAt).take 8 = d.2 ∧
      (x.reads.drop r.replyAt).take 8 = List.ofFn (ConcreteBlocks.ordinary d.2).get ∧
      (ConcreteBlocks.ordinaryLog d.2).length = 1 := by
  have lt : i < routePlan.length := by
    rw [layout.1]
    exact hi
  have atR := List.getElem?_eq_getElem lt
  have read := (DenseDrawWire.accepted h.bound.demand).1
  obtain ⟨d,hit,time,left,right,key,answer,blocks⟩ := advance_at read h.bound.links atR
  have small := ((DenseDrawWire.decoded read).2.1 d (List.mem_iff_getElem?.mpr ⟨i,hit⟩)).1
  have stamps := (DenseJobClock.complete h.measured.replay h.measured.done).2
  have clock : y.plan.draws.map Prod.fst =
      DenseDrawClock.expand ((DenseDrawClock.events 0 os).map Prod.snd) := by
    rw [h.bound.timing,DenseJobClock.offsets,stamps]
  refine ⟨_,d,atR,hit,?_,time,small,left,right,key,answer,blocks⟩
  rw [← clock,List.getElem?_map,hit]
  all_goals rfl

theorem Evidence.jobs (h : Evidence x bs y es os) :
    ∃ rs ev, EventWire.checkPair (bytesOf x.starts) (bytesOf x.events) = some (rs,ev) ∧
      rs.length = 36 ∧ ev.length = 72 ∧
      ∀ k j, y.plan.jobs[k]? = some j → DenseWorkers.Bound j ev k ∧
        ∃ r u v, rs[k]? = some r ∧ ev[2*k]? = some u ∧ ev[2*k+1]? = some v ∧
          DenseWhir.recordOK (j.key,r,u,v) k = true :=
  (DenseWorkers.inputs_index h.bound.jobs).2.2.2.2

/-- The job input is a physical 52-byte start and two variable-width event
records. Their selection uses the occurrence number even for equal seeds. -/
theorem Evidence.job_wire (h : Evidence x bs y es os) {k : Nat} {j : Job}
    (hit : y.plan.jobs[k]? = some j) :
    ∃ rs ev r u v ws, StartWire.encode rs = some (bytesOf x.starts) ∧
      EventWire.encode ev = some (bytesOf x.events) ∧
      rs[k]? = some r ∧ ev[2*k]? = some u ∧ ev[2*k+1]? = some v ∧
      DenseWhir.recordOK (j.key,r,u,v) k = true ∧
      StartWire.pack k r = some ws ∧ StartWire.slice (bytesOf x.starts) k = bytesOf ws ∧
      ((bytesOf x.events).drop (EventWire.offset ev (2*k))).take (4*EventWire.width u) =
        bytesOf (EventWire.record u) ∧
      ((bytesOf x.events).drop (EventWire.offset ev (2*k+1))).take (4*EventWire.width v) =
        bytesOf (EventWire.record v) := by
  obtain ⟨rs,ev,pair,_,_,atJob⟩ := h.jobs
  obtain ⟨_,r,u,v,hr,hu,hv,valid⟩ := atJob k j hit
  have starts := (StartWire.inventory_iff.mp (EventWire.paired pair).1).1
  have events := (EventWire.checkPair_iff.mp pair).1
  have decoded := EventWire.decode_iff.mpr events
  obtain ⟨ws,packOK,read,_⟩ := StartWire.occurrence (StartWire.decode_iff.mpr starts) hr
  exact ⟨rs,ev,r,u,v,ws,starts,events,hr,hu,hv,valid,packOK,(bytes_words read).symm,
    (EventWire.occurrence decoded hu).2,(EventWire.occurrence decoded hv).2⟩

/-- Every probe uses its own issue ordinal, including losing and failed
probes. Its key is the job at the same absolute position in the replay. -/
theorem Evidence.probe (h : Evidence x bs y es os) {k i : Nat} {p : ProbePacket.Packet}
    (hit : os[i]? = some (.work (.probe k p))) :
    ∃ j, y.plan.jobs[k]? = some j ∧ (es.flatMap Event.jobs)[k]? = some j.key ∧
      DenseWorkers.valid j p ((os.take i).countP (DenseWorkers.issuedBy k p.index)) = true ∧
      p.raw = Statement.workSeed j.seed p.lo p.hi 0 ∧
      p.passed = HashRead.passes p.raw j.key.bits := by
  obtain ⟨j,atJob,ok⟩ := DenseWorkers.probe_ordinal h.measured.replay hit
  refine ⟨j,atJob,?_,ok,(DenseWorkers.valid_iff.mp ok).2.2.2⟩
  rw [← h.bound.order,List.getElem?_map,atJob]
  all_goals rfl

theorem Evidence.report (h : Evidence x bs y es os) {k : Nat} {j : Job}
    (hit : y.plan.jobs[k]? = some j) (w : Nat) :
    os.countP (DenseWorkers.issuedBy k w) = (j.lengths[w]?).getD 0 :=
  DenseWorkers.report_exact h.measured.replay h.measured.done h.measured.jobs hit w

/-- A work check consumes twenty words followed by n raw records, supplies
one full digest and contributes no action compression. The winner is an
actual issue occurrence in the checked observation stream. -/
theorem Evidence.work (h : Evidence x bs y es os) (pre post : List Event)
    (s : Seed) (l r : Word) (bits n : Nat)
    (pos : es = pre ++ Event.work s l r bits n :: post) :
    let k := (pre.flatMap Event.jobs).length
    let offset := (pre.flatMap (Event.read ConcreteBlocks.transcript)).length
    let key := DenseLinks.rootInput s l r
    let answer := List.ofFn (ConcreteBlocks.ordinary key)
    (x.reads.drop offset).take (20+11*n) =
      [0] ++ List.ofFn s ++ [l,r,BitVec.ofNat 32 bits] ++ answer ++
      VerifierReads.raw n (DenseLinks.links DenseDispatch.concrete key n).flatten ∧
    (ConcreteBlocks.ordinaryLog key).length = 1 ∧
    (Event.work s l r bits n).rows = [] ∧
    (os.flatMap DenseWinners.digestOf)[k]? = some answer ∧
    ∃ (j : Job) (i : Nat) (p : ProbePacket.Packet), y.plan.jobs[k]? = some j ∧ j.key = ⟨List.ofFn s,l,r,bits⟩ ∧
      j.digest = answer ∧ os[i]? = some (.work (.probe k p)) ∧
      p.lo = l ∧ p.hi = r ∧ p.passed = true ∧ j.digest[0]? = some p.raw ∧
      (∀ m, DenseWinners.Occurs os k j m → m = i) := by
  have inv := h.bound.inventory.toInventory
  obtain ⟨j,hit,key,_,dig,_⟩ := inv.worker h.bound.jobs pre post s l r bits n pos
  obtain ⟨i,p,issue,lo,hi,pass,_,raw,unique⟩ :=
    DenseWinners.same_answer h.bound.jobs h.measured.replay h.measured.done hit
  rw [key] at lo hi
  dsimp only
  refine ⟨(inv.work_at pre post s l r bits n pos).2,
    (ConcreteActions.work_record s l r bits n).2.2.2,rfl,?_,
    j,i,p,hit,key,dig,issue,lo,hi,pass,raw,unique⟩
  rw [h.measured.digests,List.getElem?_map,hit,Option.map_some,dig]

theorem Evidence.discarded (h : Evidence x bs y es os) :
    let issues := ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset
    let u := y.last.worker
    36 ≤ u.issued ∧ u.sid = 36 ∧ issues.card = u.issued ∧
    ∃ skipped : Finset Nat, skipped.card = u.issued-u.sid ∧
      ∀ i, i ∈ skipped ↔ i ∈ issues ∧ ¬ DenseWinners.IsWinner y.plan.jobs os i :=
  DenseWinners.discarded h.bound.jobs h.measured.replay h.measured.done

/-- The three private wires include no prefix, suffix, incomplete word or
unconsumed frame. The advances include the recomputed replies. -/
theorem exact_files (pass : check b parts = some y) :
    ∃ x es os, Evidence x parts.flatten y es os ∧
      b.actions = bytesOf (ConcreteActions.wire y.plan.frames) ∧
      b.reads = bytesOf (es.flatMap (Event.read ConcreteBlocks.transcript)) ∧
      b.advances = bytesOf (y.plan.draws.flatMap DenseDrawWire.frame) ∧
      b.actions.length = 74036 ∧ b.reads.length = 8908 ∧ b.advances.length = 5236 ∧
      parts.flatten = ObservationWire.wire os := by
  obtain ⟨x,es,os,raw,h⟩ := sound pass
  subst b
  have inv := h.bound.inventory
  have sizesOK := h.bound.entry.lengths
  simp only [sizes,Bool.and_eq_true,beq_iff_eq] at sizesOK
  refine ⟨x,es,os,h,congrArg bytesOf inv.actionWire,congrArg bytesOf inv.readWire,
    congrArg bytesOf h.advances,?_,?_,?_,h.measured.bytes⟩
  · change (bytesOf x.actions).length = _
    rw [DenseSerial.Wire.byte_count,inv.actionLength]
  · change (bytesOf x.reads).length = _
    rw [DenseSerial.Wire.byte_count,inv.readLength]
  · change (bytesOf x.advances).length = _
    rw [DenseSerial.Wire.byte_count,sizesOK.2]

/-! Additional channel. The caller must supply samples in observation
order, scoped to the same verifier action invocations. The checker does
not sort or look up samples by value. A match does not authenticate the
source of any file or prove that a logger ran. -/

def checkRows (b : Raw) (parts : List Bytes) (physical : List Sample) : Option Result := do
  let z ← check b parts
  guard (decide (physical = samples z.plan.frames))
  return z

theorem rows_sound {physical : List Sample}
    (ok : checkRows b parts physical = some y) :
    ∃ (x : Data) (es : List Event) (os : List Observation),
      b = x.map bytesOf ∧ Evidence x parts.flatten y es os ∧
      physical.length = 851 ∧ physical = (numbered 0 y.plan.frames).map evaluate ∧
      (numbered 0 y.plan.frames).map Prod.snd = es.flatMap Event.rows ∧
      ∀ (pre post : List Frame) (f : Frame) (j : Nat) (e : ConcreteBlocks.Entry),
        y.plan.frames = pre ++ f::post → f.rows[j]? = some e →
        physical[(ConcreteActions.rows pre).length+j]? =
          some (pack pre.length e (ConcreteBlocks.execute e.address)) := by
  simp only [checkRows,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,pass,_,g,res⟩ := ok
  split at g <;> try contradiction
  rename_i compared
  cases res
  obtain ⟨x,es,os,raw,h⟩ := sound pass
  have inv := h.bound.inventory
  have eq := of_decide_eq_true compared
  subst physical
  refine ⟨x,es,os,raw,h,(sample_count _).trans inv.blocks,reevaluated _,
    (unnumber _ _).trans inv.order,?_⟩
  intro pre post f j e whereFrame whereBlock
  rw [whereFrame]
  exact sample_at pre post f j e whereBlock

/-- The ordinary fixture makes no assertion about a supplied physical log.
It still determines exactly one ordered list that can pass the comparison. -/
theorem unique_rows (pass : check b parts = some y) :
    ∃! physical, checkRows b parts physical = some y := by
  refine ⟨samples y.plan.frames,?_,?_⟩
  · simp only [checkRows,Bind.bind,pass,Option.bind_some,guard,pure]
    all_goals rfl
  · intro physical ok
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := rows_sound ok
    exact eq.trans (reevaluated _).symm

/-- A smaller possible witness at the compression call boundary. Its
position in the list is the action-scoped compression ordinal. The frame
and local block select the invocation even with repeated data. The
prepared state and the mixed state need not be logged to check the
boundary. They are then predictions only. -/
structure Boundary where
  frameNo : Nat
  blockNo : Nat
  cv : List Nat
  message : List Nat
  counter : Nat
  last : Bool
  output : Array UInt32
  deriving DecidableEq

def boundary (r : Sample) : Boundary :=
  ⟨r.frameNo,r.blockNo,r.chaining,r.message,r.lowCounter,r.last,r.output⟩

def checkBoundary (b : Raw) (parts : List Bytes) (log : List Boundary) : Option Result := do
  let z ← check b parts
  guard (decide (log = (samples z.plan.frames).map boundary))
  return z

theorem boundary_sound {log : List Boundary} (ok : checkBoundary b parts log = some y) :
    ∃ (x : Data) (es : List Event) (os : List Observation),
      b = x.map bytesOf ∧ Evidence x parts.flatten y es os ∧
      log.length = 851 ∧ log = ((numbered 0 y.plan.frames).map evaluate).map boundary ∧
      ∀ (pre post : List Frame) (f : Frame) (j : Nat) (e : ConcreteBlocks.Entry),
        y.plan.frames = pre ++ f::post → f.rows[j]? = some e →
        log[(ConcreteActions.rows pre).length+j]? =
          some (boundary (pack pre.length e (ConcreteBlocks.execute e.address))) := by
  simp only [checkBoundary,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,pass,_,g,res⟩ := ok
  split at g <;> try contradiction
  rename_i compared
  cases res
  obtain ⟨x,es,os,raw,h⟩ := sound pass
  have eq := of_decide_eq_true compared
  subst log
  refine ⟨x,es,os,raw,h,?_,?_,?_⟩
  · rw [List.length_map,sample_count,h.bound.inventory.blocks]
  · rw [reevaluated]
  · intro pre post f j e whereFrame whereBlock
    rw [whereFrame,List.getElem?_map,sample_at pre post f j e whereBlock]
    all_goals rfl

#print axioms unpack_iff
#print axioms unnumber
#print axioms numbered_append
#print axioms reevaluated
#print axioms sample_count
#print axioms sample_at
#print axioms layout
#print axioms fresh_layout
#print axioms routes_append
#print axioms routes_at
#print axioms advance_at
#print axioms scan_complete
#print axioms entered
#print axioms registration
#print axioms incoming
#print axioms split_clock
#print axioms prepared
#print axioms Bound.exhausted
#print axioms Bound.emitted
#print axioms Bound.fresh_positions
#print axioms leaf_size
#print axioms leaf_sum
#print axioms Bound.merkle
#print axioms pushed
#print axioms streamed
#print axioms measured
#print axioms words_sound
#print axioms sound
#print axioms Evidence.advance
#print axioms Evidence.jobs
#print axioms Evidence.job_wire
#print axioms Evidence.probe
#print axioms Evidence.report
#print axioms Evidence.work
#print axioms Evidence.discarded
#print axioms exact_files
#print axioms rows_sound
#print axioms unique_rows
#print axioms boundary_sound

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback
