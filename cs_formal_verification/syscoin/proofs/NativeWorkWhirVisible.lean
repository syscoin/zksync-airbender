import NativeWorkBudgetProjection
import NativeWorkTerminalChecks
import NativeAnchorLayout
import NativeWorkSuffixWire

/-!
First Unified WHIR draw in the 03 terminal transcript. All action and read
ordinals are zero based. The 160 u32s arise at twenty digest blocks. Only
block zero uses a nonce request. An address of a chained block is its
previous digest, never a nonce invented from the current answer.

The physical projection and the stopped caller are separate. In particular
a RAW event does not imply an eligible memory probe or a full memory reply.

Run TerminalChecks.validate, then check and (if available) join on its
result. accepted and cpu_request connect these to the callback and the
checked suffix. The physical layout is an observation on one return.
For a separately fixed caller layout, associate selects by prior history,
and linked consumes the GKR collection on that very journal. firstShift
also exposes the remaining reference, prefix and proximity obligations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 320000

namespace Ledger.NativeAdaptiveOracle.WhirLocal.Visible
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Blake (hashes)
open NC4.Sidecar (Word Words stream)
open NC4.Sidecar.Setup (cap)
open Blocks Blocks.Concrete
open Blocks.WorkView (Seen)
open Blocks.Concrete.TranscriptSteps (Action reads)
open V33.Guest (Buf)
open ArchiveReader (bytes)
open Packing (Slots)
open Transcript (Port)
open NativeSampler
open V33.Pinned
open Draws (WordsRead)
open WorkStops.CPU
open Blocks.Concrete.Composition (VectorTable)

attribute [local irreducible] hashes Gkr.draw Statement.hash NativeSampler.limit
  TerminalChecks.validate TranscriptSteps.check TranscriptRead.run Draws.inspect
  Draws.recoverInput Whir.Input.querySeed

variable {wire : Buf} {files : ReleaseStream.Files} {rs ss : ByteArray}
  {release : Bool} {x : TerminalChecks.Result} {a : Openings.Segment}
  {o : Gkr.Output} {u : Whir.Input} {d : WordsRead}
  {as : List Action} {J K : Type}

private instance : DecidableEq FinalizeRead.Row := fun x y =>
  decidable_of_iff (x.words = y.words) (by
    refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
    have h := (FinalizeRead.unpack_iff x.words x).mpr rfl
    rw [eq,(FinalizeRead.unpack_iff y.words y).mpr rfl] at h
    exact (Option.some.inj h).symm)

private instance : DecidableEq Action := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

/-- A fixed shape for a verifier invocation. No search by seed or reply. -/
def start (g : Gkr.Output) (v : Whir.Input) : List Action :=
  [.commit (List.ofFn g.seed) (v.coeff ++ List.ofFn (Whir.omitted g v.coeff)),
   .verify (Draws.folding g v).row, .raw 0 1 (List.ofFn (v.alphaSeed hashes g)),
   .commit (List.ofFn (v.alphaSeed hashes g)) v.cap,
   .verify (Draws.outside g v).row, .raw 0 1 (List.ofFn (v.oodSeed hashes g)),
   .commit (List.ofFn (v.oodSeed hashes g)) v.value, .verify (Draws.queries g v).row]

def block (z : Seed) (i : Nat) := List.ofFn (Transcript.digest z i)
def raw (z : Seed) (i : Nat) : Action := .raw (BitVec.ofNat 32 i) 20 (block z i)
def blocks (z : Seed) := (List.range 20).map (raw z)
def final (z : Seed) : List Action := [.advance (block z 19) (block z 20),.raw 0 1 (block z 20)]

def window (g : Gkr.Output) (v : Whir.Input) :=
  let z := v.querySeed hashes g
  start g v ++ (blocks z ++ final z)

def checkWindow (actions : List Action) (g : Gkr.Output) (v : Whir.Input) : Bool :=
  decide ((actions.take 810).length = 810 ∧ reads (actions.take 810) = 53 ∧
    (actions.drop 810).take 30 = window g v)

theorem window_split (h : checkWindow as o u = true) :
    ∃ pre post, pre.length = 810 ∧ reads pre = 53 ∧
      as = pre ++ (window o u ++ post) := by
  obtain ⟨l,r,w⟩ := of_decide_eq_true h
  refine ⟨_,(as.drop 810).drop 30,l,r,?_⟩
  rw [← w,List.take_append_drop,List.take_append_drop]

/-- Concrete nonce input recovered from the verified row. -/
def request (g : Gkr.Output) (v : Whir.Input) : Request :=
  let r := (Draws.queries g v).row
  (Statement.digest (Draws.querySource g v),Statement.nonce r.lo r.hi)

/-- Materialize each digest as a Seed before indexing it. Iterating the
function-valued stream directly would recompute old blocks per limb. -/
def root (q : Request) := hashes.hash ((DrawLayout.input q.1 q.2).map Statement.asWord)
def answer (q : Request) (i : Nat) := Statement.digest (Transcript.digest (root q) i)

theorem stream_eq (q : Request) (i : Nat) :
    answer q i = DrawLayout.stream Statement.hash q.1 q.2 i := by
  induction i with
  | zero =>
    rw [(DrawLayout.recurrence _ _ _ 0).1,Statement.hash]; rfl
  | succ i ih =>
    rw [(DrawLayout.recurrence _ _ _ _).2,← ih,answer,answer,Transcript.digest,
      Statement.hash,List.map_ofFn]
    rfl

def input (q : Request) : Nat → List DrawLayout.Word
  | 0 => DrawLayout.input q.1 q.2
  | i+1 => List.ofFn (answer q i)

theorem call (q : Request) (i : Nat) : Statement.hash (input q i) = answer q i := by
  rw [stream_eq]
  cases i with
  | zero => rfl
  | succ n => rw [input,stream_eq]; rfl

theorem same_stream (shape : u.shape) (i : Nat) :
    answer (request o u) i = Statement.digest (Transcript.digest (u.querySeed hashes o) i) := by
  have advance (z : Seed) (b : Nat) : Statement.advance z b = Transcript.digest z b := by
    induction b with
    | zero => rfl
    | succ b ih => rw [Statement.step,Transcript.digest,ih]
  let r := (Draws.queries o u).row
  have seed : Statement.workSeed (Draws.querySource o u) r.lo r.hi = u.querySeed hashes o := by
    obtain ⟨lo,hi,eq⟩ := List.length_eq_two.mp shape.2.2.2.2.2.2.2
    unfold r
    simp only [Draws.queries,Draws.row,Whir.Input.querySeed,eq]
    rfl
  rw [stream_eq]
  change Statement.result (Draws.querySource o u) r.lo r.hi i = _
  rw [Statement.concrete,advance,seed]

theorem inputs (shape : u.shape) :
    (input (request o u) 0).map Statement.asWord =
      List.ofFn (Draws.querySource o u) ++ u.queryNonce ∧
    ∀ i, (input (request o u) (i+1)).map Statement.asWord = block (u.querySeed hashes o) i := by
  constructor
  · rw [input,request]
    dsimp only
    rw [Statement.input]
    obtain ⟨lo,hi,eq⟩ := List.length_eq_two.mp shape.2.2.2.2.2.2.2
    simp only [Draws.queries,Draws.row,eq]
    rfl
  · intro i
    rw [input,same_stream shape,List.map_ofFn]; rfl

def lane (i : Nat) : Fin 8 := ⟨i%8,by omega⟩
def cell (q : Request) (i : Nat) := (input q (i/8),lane i)
def emit (c : List DrawLayout.Word × Fin 8) := Statement.asWord (Statement.hash c.1 c.2)

def projected (q : Request) : WordsRead :=
  ⟨(List.range 160).map fun i => emit (cell q i),
   List.ofFn fun j => emit (input q 20,j)⟩

theorem at_cell (q : Request) (i : Nat) :
    emit (cell q i) = Statement.asWord (answer q (i/8) (lane i)) := by
  rw [emit,cell,call]

theorem projection {c : Draws.Surround} {bs : Buf} (v : Draws.Verified c bs o u) :
    Draws.read c bs = projected (request o u) := by
  have len : (Draws.read c bs).raw.length = 160 := by
    rw [v.words.1,Whir.drawWords,Whir.drawn]; rfl
  have width : (Draws.read c bs).delta.length = 8 := by rw [v.words.2,List.length_ofFn]
  have word : (Draws.read c bs).raw = (projected (request o u)).raw := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < 160
    · have hq : 8*(i/8) + (lane i).val = i := by unfold lane; dsimp; omega
      have eq := v.blocks.1 (i/8) (by omega) (lane i)
      rw [hq] at eq
      rw [eq,projected,List.getElem?_map,List.getElem?_range h,Option.map_some,
        at_cell,same_stream v.shape]; rfl
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none
        (by simp only [projected,List.length_map,List.length_range]; omega)]
  have delta : (Draws.read c bs).delta = (projected (request o u)).delta := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < 8
    · have eq := v.blocks.2 ⟨i,h⟩
      rw [eq,projected,List.getElem?_ofFn,dite_eq_left h,emit,call,same_stream v.shape]; rfl
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none
        (by simp only [projected,List.length_ofFn]; omega)]
  exact (by cases h : Draws.read c bs; rw [h] at word delta; cases word; cases delta; rfl)

/-- Only a fact about addresses on this one execution. This guard is
independent of the verifier acceptance decision. It neither promotes a
link to a nonce request nor selects slots for a probability argument. -/
def addresses (q : Request) := (List.range 21).map (input q)
def unique (l : List (List DrawLayout.Word)) := decide l.Nodup
def separate (q : Request) := unique (addresses q)

private theorem distinct (l : List (List DrawLayout.Word))
    (h : unique l = true) : l.Nodup := by
  unfold unique at h
  exact of_decide_eq_true h

theorem block_inj {q : Request} (h : separate q = true) {i j : Nat}
    (hi : i < 21) (hj : j < 21) (eq : input q i = input q j) : i = j := by
  unfold separate at h
  have nodup := distinct (addresses q) h
  have len : (addresses q).length = 21 := by simp [addresses]
  apply (nodup.getElem_inj_iff (i := i) (j := j) (hi := by omega) (hj := by omega)).mp
  simp only [addresses,List.getElem_map,List.getElem_range,eq]

def index : Option (Fin 159) → Nat
  | none => 0
  | some i => i.val+1

theorem index_lt (i : Option (Fin 159)) : index i < 160 := by
  cases i <;> simp only [index] <;> omega

theorem cell_inj {q : Request} (h : separate q = true) :
    Function.Injective (fun i => cell q (index i)) := by
  intro i j eq
  have hi := index_lt i
  have hj := index_lt j
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have e := block_inj h (i := index i/8) (j := index j/8) (by omega) (by omega) a
  have l : index i % 8 = index j % 8 := congrArg Fin.val b
  have n : index i = index j := by omega
  cases i <;> cases j <;> simp only [index] at n
  · rfl
  · omega
  · omega
  · exact congrArg some (Fin.ext (Nat.succ.inj n))

/-- Diagnostic address layout only. A fixed eligible caller layout is
handled separately below. Delta names one read carrying six limbs. -/
def physical (q : Request) (h : separate q = true) : Slots (List DrawLayout.Word × Fin 8) :=
  ⟨⟨fun i => cell q (index i),cell_inj h⟩,(input q 20,0)⟩

def check (x : TerminalChecks.Result) : Option Request := do
  let (g,v) ← Draws.recoverInput x.cert.report.tr.retained
  let q := request g v
  if checkWindow x.cert.actions g v && separate q &&
      decide ((x.cert.report.a.stream.drop 273).take 128 = cap (Anchors.heap .machine))
    then some q else none

variable {q : Request}

theorem word_slot (h : separate q = true) (i : Nat) (hi : i < 160) :
    (Draws.wordPorts (physical q h))[i]? = some (.word (cell q i)) ∧
    (projected q).raw[i]? = some (emit (cell q i)) := by
  constructor
  · cases i with
    | zero => rfl
    | succ i =>
      rw [Draws.wordPorts,List.getElem?_cons_succ,List.getElem?_ofFn,dite_eq_left (by omega)]
      rfl
  · rw [projected,List.getElem?_map,List.getElem?_range hi]; rfl

theorem delta_slot (h : separate q = true) (i : Fin 6) :
    (Draws.lanePorts (physical q h))[i.val]? = some (.limb (input q 20,0) i) ∧
    ((projected q).delta.take 6)[i.val]? =
      some (emit (input q 20,⟨i.val,by omega⟩)) := by
  constructor
  · rw [Draws.lanePorts,List.getElem?_ofFn,dite_eq_left i.isLt]; rfl
  · rw [List.getElem?_take_of_lt i.isLt,projected,List.getElem?_ofFn,dite_eq_left (by omega)]

theorem raw_at (h : checkWindow as o u = true) (i : Nat) (hi : i < 20) :
    as[818+i]? = some (raw (u.querySeed hashes o) i) ∧
    reads (as.take (818+i)) = 58+i := by
  obtain ⟨pre,post,l,r,rfl⟩ := window_split h
  let z := u.querySeed hashes o
  have len : (pre ++ start o u).length = 818 := by rw [List.length_append,l]; rfl
  have n : (blocks z).length = 20 := by simp [blocks]
  rw [window,List.append_assoc (start _ _),List.append_assoc (blocks _),
    ← List.append_assoc pre (start _ _),List.getElem?_append_right
    (by omega),len,Nat.add_sub_cancel_left,List.getElem?_append_left (by exact hi.trans_eq n.symm),
    blocks,List.getElem?_map,List.getElem?_range hi]
  refine ⟨rfl,?_⟩
  have cut : ∀ l : List Nat, reads (l.map (raw z)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih => simp only [reads,List.map_cons,List.sum_cons,raw,Action.inc] at ih ⊢
                      rw [ih,List.length_cons,Nat.add_comm]
  rw [List.take_add,List.take_left' len,List.drop_left' len,List.take_append_of_le_length
    (by exact hi.le.trans n.symm.le),← List.map_take]
  have cat (a b : List Action) : reads (a ++ b) = reads a + reads b := by
    simp [reads]
  rw [cat,cat,r,show reads (start o u) = 5 from rfl,cut,List.length_take_of_le
    (by rw [List.length_range]; omega)]

theorem delta_at (h : checkWindow as o u = true) :
    let z := u.querySeed hashes o
    as[838]? = some (.advance (block z 19) (block z 20)) ∧
    as[839]? = some (.raw 0 1 (block z 20)) := by
  obtain ⟨pre,post,l,_,rfl⟩ := window_split h
  intro z
  have len : (pre ++ start o u ++ blocks z).length = 838 := by
    rw [List.length_append,List.length_append,l,blocks,List.length_map,List.length_range]; rfl
  rw [window,List.append_assoc (start _ _),List.append_assoc (blocks _),
    ← List.append_assoc pre (start _ _),← List.append_assoc _ (blocks _),
    List.getElem?_append_right (le_of_eq len),List.getElem?_append_right (len.le.trans (by decide)),len]
  exact ⟨rfl,rfl⟩

/-- The previous RAW supplies the next eight-word address. At step 20
this is the input to the explicit advance. At zero the ten-word input
comes from the verifier work call itself. -/
theorem preceding (h : checkWindow as o u = true) (shape : u.shape) :
    let q := request o u
    as[817]? = some (.verify (Draws.queries o u).row) ∧
    (input q 0).map Statement.asWord = List.ofFn (Draws.querySource o u) ++ u.queryNonce ∧
    ∀ i < 20, as[818+i]? = some
      (.raw (BitVec.ofNat 32 i) 20 ((input q (i+1)).map Statement.asWord)) ∧
      reads (as.take (818+i)) = 58+i := by
  refine ⟨?_,(inputs shape).1,?_⟩
  · obtain ⟨pre,post,l,_,rfl⟩ := window_split h
    rw [List.getElem?_append_right (l.le.trans (by decide)),l]; rfl
  · intro i hi
    rw [(inputs shape).2]
    exact raw_at h i hi

open RetainedEpilogue.Counted (explicit_stream words_cons)
open NC4.Sidecar.Setup (WIDTH leaf caps_equal)
open Openings (node referenceCap)

attribute [local irreducible] node Anchors.heap Whir.parent

def heads (w : Words) : Initial :=
  ⟨(w.drop 271).take 2,(w.drop 273).take 128,(w.drop 401).take 128,(w.drop 529).take 128⟩

theorem head_slices {enc : Bool} {w rest : Words}
    (h : a.batch.init.shape) (cut : w.drop 271 = stream enc a.leading ++ rest) :
    heads w = a.batch.init := by
  obtain ⟨t,z,m,b⟩ := h
  change a.batch.init.tops.length = 2 at t
  change a.batch.init.setup.length = 128 at z
  change a.batch.init.memory.length = 128 at m
  change a.batch.init.witness.length = 128 at b
  simp only [Openings.Segment.leading,stream_cat,explicit_stream,Batch.reads,Initial.reads,
    List.append_assoc] at cut
  have d1 : w.drop 273 = (w.drop 271).drop 2 := by rw [List.drop_drop]
  have d2 : w.drop 401 = (w.drop 273).drop 128 := by rw [List.drop_drop]
  have d3 : w.drop 529 = (w.drop 401).drop 128 := by rw [List.drop_drop]
  simp only [heads,d1,d2,d3,cut,List.drop_left' t,List.take_left' t,
    List.drop_left' z,List.take_left' z,List.drop_left' m,List.take_left' m,List.take_left' b]

theorem committed {r : ReleaseStream.Report} {d : Continuation.Both}
    (h : Continuation.Origin r d a) (enc : Bool) :
    heads (r.tr.source enc) = a.batch.init ∧
    TranscriptSteps.initial (r.tr.source enc) 0 = some
      (List.ofFn (hashes.hash (a.batch.init.message (r.tr.retained.take 271))).get) := by
  obtain ⟨loc,_,_,sl,u,b,m,n,k,rp,ev,_⟩ := h
  have header (mode : Bool) : (r.tr.source mode).take 271 = sl.h := by
    rw [rp.calls.source rp.events]
    simp only [List.append_assoc,List.take_left' rp.calls.matched.headlen]
  have cut : ∃ rest, (r.tr.source enc).drop 271 = stream enc a.leading ++ rest := by
    rw [rp.calls.source rp.events,words_cons,ev]
    simp only [stream_cat,List.append_assoc,List.drop_left' rp.calls.matched.headlen]
    exact ⟨_,rfl⟩
  obtain ⟨rest,pos⟩ := cut
  have eq := head_slices loc.shape.1 pos
  refine ⟨eq,?_⟩
  have src : ArchiveReader.source (r.tr.source enc) "unified" =
      some (.lookup .unified_reduced_machine a.batch.init (r.tr.retained.take 271)) := by
    change some (HashRead.Source.lookup _ (heads _) ((r.tr.source enc).take 271)) = _
    rw [eq,header,← header false]; rfl
  simp only [TranscriptSteps.initial,Bind.bind,Option.bind,src]
  rfl

/-- Discharge the upper twelve setup levels using the actual pinned
heap. The lower nine levels still require reference-data evidence. -/
theorem setup_upper {F : Nat → Words}
    (low : ∀ i < WIDTH, leaf (Anchors.raw .machine) (WIDTH+i) = node F 9 i) :
    cap (Anchors.heap .machine) = referenceCap F := by
  have rows (n : Nat) (hn : n ≤ 12) (i : Nat) (hi : i < 16 * 2^(12-n)) :
      Anchors.heap .machine (16 * 2^(12-n) + i) = node F (9+n) i := by
    induction n generalizing i with
    | zero =>
      exact ((Anchors.complete .machine).base (WIDTH+i) (by omega)
        (by have h : i < WIDTH := hi; omega)).trans (low i hi)
    | succ n ih =>
      let w := 16 * 2^(12-(n+1))
      have width : 16 * 2^(12-n) = w * 2 := by
        rw [show 12-n=12-(n+1)+1 by omega, Nat.pow_succ,← Nat.mul_assoc]
      have bound : 1 ≤ 2^(12-(n+1)) := Nat.one_le_two_pow
      have lim : 2^(12-(n+1)) ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
      change i < w at hi
      change Anchors.heap .machine (w+i) = node F (9+n+1) i
      have limit : WIDTH = 65536 := rfl
      rw [(Anchors.complete .machine).upper _ (by unfold w; omega) (by unfold w; omega),
        node, show 2*(w+i) = 16 * 2^(12-n) + 2*i by rw [width]; omega,
        Nat.add_assoc,ih (by omega) (2*i) (by rw [width]; omega),
        ih (by omega) (2*i+1) (by rw [width]; omega)]
  apply (caps_equal _ _).mpr
  intro i hi
  rw [Nat.add_sub_cancel_left]
  exact rows 12 (by decide) i hi

variable {c : Draws.Surround} {l b : VerifierReads.Entry}

structure Matched (x : TerminalChecks.Result) (q : Request) (a : Openings.Segment)
    (c : Draws.Surround) (l b : VerifierReads.Entry) (rs : ByteArray) : Prop where
  aligned : Continuation.Aligned x.cert.report x.phases a c l b (bytes rs)
  current : Draws.Verified c (bytes rs) a.o a.x
  observed : x.cert.draws = Draws.read c (bytes rs)
  frame : checkWindow x.cert.actions a.o a.x = true
  key : q = request a.o a.x
  distinct : separate q = true
  payload : x.cert.draws = projected q
  positions : Draws.Positions x.cert.report.tr.retained a (projected q)
  next : (projected q).delta = List.ofFn a.r.seed
  expanded : heads x.cert.report.a.stream = a.batch.init
  retained : heads x.cert.report.tr.retained = a.batch.init
  anchor : a.batch.init.setup = cap (Anchors.heap .machine)

theorem accepted (v : TerminalChecks.validate release wire files rs ss = some x)
    (h : check x = some q) : ∃ a c l b, Matched x q a c l b rs := by
  obtain ⟨_,a,c,l,b,aligned⟩ := TerminalChecks.aligned v
  have cert := (TerminalChecks.accepted v).1
  obtain ⟨file,_,inspect,_⟩ := TranscriptCertificate.return_and_actions cert
  have loc := aligned.source.1
  obtain ⟨other,scanned,valid,observed⟩ := Draws.inspected loc inspect
  rw [aligned.surrounding] at scanned
  cases scanned
  have full := (committed aligned.source true).1
  change heads x.cert.report.tr.full = _ at full
  rw [← (ReleaseStream.verified file).full] at full
  have slices := (committed aligned.source false).1
  obtain ⟨pos,fresh⟩ := aligned.first inspect
  simp only [check,(Draws.recovered loc).1,Bind.bind,Option.bind,
    Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨frame,unique⟩,setup⟩,rfl⟩ := h
  have payload := observed.trans (projection valid)
  rw [payload] at pos fresh
  refine ⟨a,c,l,b,aligned,valid,observed,frame,rfl,unique,payload,pos,fresh,full,slices,?_⟩
  rw [← full]; exact setup

/-- The RAW ordinal and address both come from the matched window.
The successor address uses only the older digest, including on entry to
the explicit advance. No new root or read is inserted for RAW zero. -/
theorem Matched.coordinates (m : Matched x q a c l b rs) :
    let z := a.x.querySeed hashes a.o
    (∀ i < 160, x.cert.actions[818+i/8]? = some (raw z (i/8)) ∧
      reads (x.cert.actions.take (818+i/8)) = 58+i/8 ∧
      (Draws.wordPorts (physical q m.distinct))[i]? = some (.word (cell q i)) ∧
      x.cert.draws.raw[i]? = some (emit (cell q i))) ∧
    x.cert.actions[838]? = some (.advance (block z 19) (block z 20)) ∧
    x.cert.actions[839]? = some (.raw 0 1 (block z 20)) ∧
    (input q 20).map Statement.asWord = block z 19 ∧
    ∀ j : Fin 6, (Draws.lanePorts (physical q m.distinct))[j.val]? =
      some (.limb (input q 20,0) j) ∧
      (x.cert.draws.delta.take 6)[j.val]? =
        some (emit (input q 20,⟨j.val,by omega⟩)) := by
  rw [m.payload]
  obtain ⟨adv,last⟩ := delta_at m.frame
  refine ⟨?_,adv,last,?_,delta_slot m.distinct⟩
  · intro i hi
    obtain ⟨atRaw,count⟩ := raw_at m.frame (i/8) (by omega)
    exact ⟨atRaw,count,word_slot m.distinct i hi⟩
  · rw [m.key]
    exact (inputs m.current.shape).2 19

/-- The remaining reference obligations refer to the already fixed
oracles. No oracle is reconstructed by interpolating successful answers. -/
structure Reference (w : Words) (C : Openings.Oracles) : Prop where
  setup : ∀ i < WIDTH, leaf (Anchors.raw .machine) (WIDTH+i) = node C.setup 9 i
  memory : ∀ i < 16, Whir.nodes ((w.drop 401).take 128) (16+i) = node C.memory 21 i
  witness : ∀ i < 16, Whir.nodes ((w.drop 529).take 128) (16+i) = node C.witness 21 i

theorem Matched.binding (m : Matched x q a c l b rs) {C : Openings.Oracles}
    (ref : Reference x.cert.report.a.stream C) :
    Openings.Bound C a.batch.init ∧
      (Openings.Authenticated C a.o a.x a.xs ∨
        Openings.Residual x.cert.report.tr.retained 271 a C) := by
  have top (ws : Words) (F : Nat → Words) (len : ws.length = 128)
      (ok : ∀ i < 16, Whir.nodes ws (16+i) = node F 21 i) : ws = referenceCap F := by
    rw [← Whir.cap_exact len,referenceCap]
    apply (caps_equal _ _).mpr
    intro i hi
    rw [Nat.add_sub_cancel_left]; exact ok i hi
  have h := m.aligned.source.1
  have bound : Openings.Bound C a.batch.init := by
    refine ⟨top _ _ h.shape.1.2.2.1 ?_,top _ _ h.shape.1.2.2.2 ?_,
      m.anchor.trans (setup_upper ref.setup)⟩
    · rw [← m.expanded]; exact ref.memory
    · rw [← m.expanded]; exact ref.witness
  exact ⟨bound,h.bind bound⟩

/-! The logical layout must be fixed independently of this receipt.
Select the first usable visit with the requested key, using the caller's
decision on the strictly older journal. The value of a failed comparison
cannot cause the next occurrence to be chosen instead. -/
open Blocks.WorkView (Caller Read reveal)
open Blocks.Concrete.BudgetProjection (expose readPort whirCheck compareSeen collect)
open Draws (wordPorts lanePorts)
variable [DecidableEq J]

def usable : Port J → Read → Bool
  | .word _, _ => true
  | .limb .., .probe => false
  | .limb .., .full => true

def eligible (mem : J → Bool) (next : Caller J) (p : Port J) (older : Seen J) (j : J) : Bool :=
  match next older with
  | some (asked,depth) =>
      decide (j = asked) && decide (j = p.key) && mem j && usable p depth
  | none => false

def earliest (mem : J → Bool) (next : Caller J) (p : Port J) :
    Seen J → Option (Nat × WorkView.Visible)
  | [] => none
  | (j,value)::older =>
    (earliest mem next p older).or
      (if eligible mem next p older j then some (older.length,value) else none)

def observed (mem : J → Bool) (next : Caller J) (p : Port J) (journal : Seen J) :=
  (earliest mem next p journal).bind fun z => expose (mem p.key) p z.2

variable {mem : J → Bool} {next : Caller J} {p : Port J} {h : Seen J} {n : Nat}

theorem earliest_split {v : WorkView.Visible}
    (hit : earliest mem next p h = some (n,v)) :
    ∃ newer older depth, h = newer ++ (p.key,v)::older ∧ older.length = n ∧
      earliest mem next p older = none ∧ next older = some (p.key,depth) ∧
      mem p.key = true ∧ usable p depth = true := by
  induction h with
  | nil => contradiction
  | cons a h ih =>
    obtain ⟨j,u⟩ := a
    rw [earliest] at hit
    cases old : earliest mem next p h with
    | some z =>
      rw [old] at hit
      obtain ⟨l,r,k,eq,len,no,ask,mode,yes⟩ := ih (old.trans hit)
      exact ⟨(j,u)::l,r,k,by rw [eq]; rfl,len,no,ask,mode,yes⟩
    | none =>
      rw [old] at hit
      change (if eligible mem next p h j then some (h.length,u) else none) = _ at hit
      rw [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨e,rfl,rfl⟩ := hit
      unfold eligible at e
      split at e
      · rename_i asked depth callEq
        simp only [Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨⟨rfl,rfl⟩,mode⟩,kind⟩ := e
        exact ⟨[],h,depth,rfl,rfl,old,callEq,mode,kind⟩
      · contradiction

/-- The ordinal cannot move if the current value and the whole future
are replaced. The earlier replies, key and pre-reply read decision stay. -/
theorem stable (older : Seen J) (noneYet : earliest mem next p older = none)
    (ok : eligible mem next p older p.key = true)
    (later : Seen J) (v : WorkView.Visible) :
    earliest mem next p (later ++ (p.key,v)::older) = some (older.length,v) := by
  induction later with
  | nil => rw [List.nil_append,earliest,noneYet,ok]; rfl
  | cons a l ih => rw [List.cons_append,earliest,ih]; rfl

theorem observed_split (hit : observed mem next p h = some n) :
    ∃ newer older v depth, h = newer ++ (p.key,v)::older ∧
      next older = some (p.key,depth) ∧ mem p.key = true ∧ usable p depth = true ∧
      expose true p v = some n ∧
      ∀ later value, earliest mem next p (later ++ (p.key,value)::older) =
        some (older.length,value) := by
  rw [observed,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨idx,v⟩,pos,seen⟩ := hit
  obtain ⟨l,r,depth,cut,_,noneYet,req,yes,kind⟩ := earliest_split pos
  rw [yes] at seen
  exact ⟨l,r,v,depth,cut,req,yes,kind,seen,stable r noneYet (by simp [eligible,req,yes,kind])⟩

/-- Select all six limbs at the same full occurrence, even when its key
also supplies one of the 160 word projections. -/
theorem same_delta (m : J → Bool) (reader : Caller J) (j : J) (i k : Fin 6)
    (journal : Seen J) :
    earliest m reader (.limb j i) journal = earliest m reader (.limb j k) journal := by
  induction journal with
  | nil => rfl
  | cons a h ih =>
    rw [earliest,earliest,ih]
    have u (r : Read) : usable (.limb j i) r = usable (.limb j k) r := by cases r <;> rfl
    have eq : eligible m reader (.limb j i) h a.1 = eligible m reader (.limb j k) h a.1 := by
      unfold eligible
      cases reader h with
      | none => rfl
      | some z => simp only [Port.key,u]; rfl
    rw [eq]

def associate (m : J → Bool) (reader : Caller J) (journal : Seen J)
    (sl : Slots J) (values : WordsRead) : Bool :=
  decide ((wordPorts sl).map (fun p => observed m reader p journal) =
    values.raw.map fun w => some w.toNat) &&
  decide ((lanePorts sl).map (fun p => observed m reader p journal) =
    (values.delta.take 6).map fun w => some w.toNat)

private def Agrees (m : Bool) (d : Port J) (z : Nat)
    (e : Option (Nat × WorkView.Visible)) (seen : Option Nat) : Prop :=
  (e = none ∧ seen = none) ∨
  ∃ i v, e = some (i,v) ∧ expose m d v = some z ∧ seen = some z

omit [DecidableEq J] in
private theorem read_kind (m : Bool) (d : Port J) (k : Read)
    (z : FreshTrials.Reply NativeMemoryTrials.Draw) :
    expose m d (reveal m k z) =
      (if m && usable d k then some (d.select z) else none) := by
  cases m <;> cases d <;> cases k <;> rfl

private theorem extend (m : J → Bool) (reader : Caller J) (d : Port J)
    (table : J → FreshTrials.Reply NativeMemoryTrials.Draw)
    (old : Seen J) (j : J) (k : Read) (ask : reader old = some (j,k))
    (inv : Agrees (m d.key) d (d.select (table d.key))
      (earliest m reader d old) (readPort m d old)) :
    let now := (j,reveal (m j) k (table j)) :: old
    Agrees (m d.key) d (d.select (table d.key)) (earliest m reader d now) (readPort m d now) := by
  dsimp only
  rw [earliest,readPort]
  by_cases same : j = d.key
  · subst j
    rw [ite_eq_left rfl,read_kind]
    have elig : eligible m reader d old d.key = (m d.key && usable d k) := by
      simp [eligible,ask]
    rw [elig]
    cases good : m d.key && usable d k with
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.none_or,Option.or_none]
      exact inv
    | true =>
      rcases inv with ⟨no,_⟩ | ⟨i,v,atPos,got,_⟩
      · rw [no]
        exact Or.inr ⟨_,_,rfl,by rw [read_kind,good]; rfl,rfl⟩
      · rw [atPos]
        exact Or.inr ⟨i,v,rfl,got,rfl⟩
  · have elig : eligible m reader d old j = false := by simp [eligible,ask,same]
    rw [ite_eq_right same,elig]
    simp only [Bool.false_eq_true,ite_false,Option.or_none]
    exact inv

/-- Even across repeated probes, an earlier full read and an aliased
delta key, chronological selection gives exactly the shared reader on
every actual run of this caller on a fixed table. -/
theorem read_eq (s : Scenario J K) (f : VectorTable J) (d : Port J) :
    let h := visible s (Bridge.trace s f)
    observed (mode s) s.next d h = readPort (mode s) d h := by
  let m := mode s
  let tab := fun j => (f j).val
  let reader := fun j k => reveal (m j) k (tab j)
  let inv := fun h => Agrees (m d.key) d (d.select (tab d.key))
    (earliest m s.next d h) (readPort m d h)
  have run (fuel : Nat) (h : Seen J) (ok : inv h) :
      inv (WorkView.play s.next reader fuel h) := by
    induction fuel generalizing h with
    | zero => exact ok
    | succ n ih =>
      rw [WorkView.play]
      split
      · exact ok
      · rename_i j k step
        exact ih _ (extend m s.next d tab h j k step ok)
  have eq : visible s (Bridge.trace s f) = WorkView.play s.next reader s.fuel [] :=
    WorkView.simulate m s.next tab reader (fun _ _ => rfl) s.fuel []
  have valid : inv (visible s (Bridge.trace s f)) := by
    rw [eq]; exact run _ _ (.inl ⟨rfl,rfl⟩)
  dsimp only
  unfold observed
  rcases valid with ⟨no,absent⟩ | ⟨i,v,hit,yes,found⟩
  · rw [no,absent]; rfl
  · rw [hit,found]; exact yes

theorem association_eq (s : Scenario J K) (f : VectorTable J)
    (sl : Slots J) (values : WordsRead) (history : visible s (Bridge.trace s f) = h) :
    associate (mode s) s.next h sl values = whirCheck (mode s) h sl values := by
  subst h
  simp only [associate,whirCheck,read_eq]

variable {sl : Slots J} {s : Scenario J K} {f : VectorTable J}

/-- No equality about any unobserved completion is an input. The two
comparisons run on the same history and the R7 terminal report. -/
theorem compare (v : TerminalChecks.validate release wire files rs ss = some x)
    (m : Matched x q a c l b rs) (history : visible s (Bridge.trace s f) = h)
    (good : associate (mode s) s.next h sl (projected q) = true)
    (route : BudgetProjection.Routing J)
    (gkr : collect route h = some x.calls.reverse) :
    compareSeen (mode s) h route sl x.cert.draws x.cert.report.a.stream (bytes rs) = true := by
  obtain ⟨⟨_,bound⟩,_⟩ := TerminalChecks.aligned v
  rw [association_eq s f _ _ history,← m.payload] at good
  simp only [compareSeen,good,bound.matchesRead,gkr,decide_true,Bool.and_self]

theorem linked (v : TerminalChecks.validate release wire files rs ss = some x)
    (m : Matched x q a c l b rs) (history : visible s (Bridge.trace s f) = h)
    (good : associate (mode s) s.next h sl (projected q) = true)
    (route : BudgetProjection.Routing J)
    (gkr : collect route h = some x.calls.reverse) :
    BudgetProjection.Linked s f route sl wire x.cert.report x.cert.draws x.cert.actions
      x.cert.last rs ss ∧
    Transcript.Recorded sl (Bridge.trace s f) a.o a.x ∧
    ∀ lists : Packing.Lists (Packing.Context sl), ∀ y ∈ a.xs,
      y.query.raw = (Packing.sample sl lists f).raw y.query.q := by
  obtain ⟨read,actions⟩ := TranscriptCertificate.accepted (TerminalChecks.accepted v).1
  have ok := BudgetProjection.transcript s f h route sl history read actions
    (compare v m history good route gkr)
  have matched := ok.whir
  rw [m.observed] at matched
  refine ⟨ok,m.current.recorded matched,?_⟩
  intro lists
  exact (Draws.sample m.aligned.source.1 (TranscriptRead.accepted read).2.2 ok.whir lists).2.2.2.2.2

/-- The actual selected visible occurrence of every port, and its
pre-reply justification. Even the later portion of the log is irrelevant
to the ordinal returned by this rule. -/
theorem routed (good : associate mem next h sl (projected q) = true) (d : Port J)
    (value : Word)
    (atSlot :
      (∃ i : Nat, (wordPorts sl)[i]? = some d ∧ (projected q).raw[i]? = some value) ∨
      (∃ i : Nat, (lanePorts sl)[i]? = some d ∧ ((projected q).delta.take 6)[i]? = some value)) :
    ∃ newer older v depth, h = newer ++ (d.key,v)::older ∧
      next older = some (d.key,depth) ∧ mem d.key = true ∧ usable d depth = true ∧
      expose true d v = some value.toNat ∧
      ∀ later val, earliest mem next d (later ++ (d.key,val)::older) =
        some (older.length,val) := by
  apply observed_split
  simp only [associate,Bool.and_eq_true,decide_eq_true_eq] at good
  rcases atSlot with ⟨i,pos,got⟩ | ⟨i,pos,got⟩
  · have e := congrArg (fun xs => xs[i]?) good.1
    simpa only [List.getElem?_map,pos,got,Option.map_some,Option.some.injEq] using e
  · have e := congrArg (fun xs => xs[i]?) good.2
    simpa only [List.getElem?_map,pos,got,Option.map_some,Option.some.injEq] using e

attribute [local semireducible] NativeSampler.limit

/-- A physical work request really does carry the seed and both nonce
limbs. The joined event boundary is supplied by the checked suffix codec. -/
def eventKey : VerifierSuffix.Event → Option Request
  | .verification seed nonce _ => some (fun j => Statement.encode (seed j),nonce.toFin)
  | .search => none

def join (x : TerminalChecks.Result) (reader suffix : ByteArray) :
    Option VerifierSuffix.Window := do
  let (w,_,_) ← SuffixWire.check reader suffix
  if ((x.cert.actions.take 817).filterMap SuffixWire.work).length = 4 then some w else none

private theorem pair_at (start i : Nat) (xs : List VerifierSuffix.Work)
    (r : VerifierSuffix.Work) (ok : xs[i]? = some r) :
    (VerifierSuffix.pairs start xs)[2*i]? = some (.event (start+i)) ∧
    (VerifierSuffix.pairs start xs)[2*i+1]? = some (.digest (start+i) r.output) := by
  induction xs generalizing i start with
  | nil => simp at ok
  | cons z zs ih =>
    cases i with
    | zero =>
      cases Option.some.inj ok
      exact ⟨rfl,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at ok
      have next := ih (start+1) i ok
      rw [show start+1+i = start+(i+1) by omega] at next
      rw [VerifierSuffix.pairs,Nat.mul_succ]
      exact next

private theorem work_at (actions : List Action) (i : Nat) (r : FinalizeRead.Row)
    (ok : actions[i]? = some (.verify r)) :
    (actions.filterMap SuffixWire.work)[((actions.take i).filterMap SuffixWire.work).length]? =
      some r := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp ok
  have split := List.take_append_drop i actions
  rw [List.drop_eq_getElem_cons hi,e] at split
  conv_lhs => arg 1; rw [← split]
  rw [List.filterMap_append,List.getElem?_append_right (le_refl _),Nat.sub_self,
    List.filterMap_cons,SuffixWire.work]
  rfl

theorem cpu_request {w : VerifierSuffix.Window} {suffix : ByteArray}
    (v : TerminalChecks.validate release wire files rs ss = some x)
    (m : Matched x q a c l b rs) (checked : join x rs suffix = some w) :
    let id := w.total-68+4
    let row := (Draws.queries a.o a.x).row
    w.events[4]? = some (VerifierSuffix.eventOf row) ∧
    w.events[4]?.bind eventKey = some q ∧
    w.observations[8]? = some (.event id) ∧
    w.observations[9]? = some (.digest id row.output) ∧
    List.ofFn row.output = block (a.x.querySeed hashes a.o) 0 ∧
    row.bits.toNat = 19 ∧ row.passed = true := by
  simp only [join,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.ite_none_right_eq_some,Option.some.injEq] at checked
  obtain ⟨w',_,_,out,num,e⟩ := checked
  subst w'
  have z := (TranscriptCertificate.accepted (TerminalChecks.accepted v).1).2
  obtain ⟨len,eq,_⟩ := SuffixWire.step_window out z
  have at4 := work_at _ _ _ (preceding m.frame m.current.shape).1
  rw [num] at at4
  intro id row
  have ev : w.events[4]? = some (VerifierSuffix.eventOf row) := by
    conv_lhs => rw [eq]
    rw [SuffixWire.expected,List.getElem?_map,at4]; rfl
  have pair := pair_at (w.total-68) 4 _ _ at4
  have obs : w.observations =
      VerifierSuffix.pairs (w.total-68) (x.cert.actions.filterMap SuffixWire.work) := by
    conv_lhs => rw [eq]
    rw [SuffixWire.expected,len]
  rw [obs,ev]
  have passed := (VerifierReads.accounted m.current.log).2.2.2.2.2
    (Draws.queries a.o a.x) (by simp [Draws.Surround.entries])
  refine ⟨rfl,?_,pair.1,pair.2,?_,rfl,passed.2.1⟩
  · rw [m.key]; rfl
  · rw [block,Transcript.digest,Whir.Input.querySeed]; rfl

open DrawLayout.Paired (Key unpack link roots in_roots recover)

/-- Express actual addresses in the shared word-list table for any
existing address bound. A link is never a second nonce request. -/
def address (e : Nat) (q : Request) : Nat → Key e
  | 0 => DrawLayout.Paired.root e q.1 q.2
  | i+1 => link e (answer q i)

theorem address_layout (e : Nat) (q : Request) :
    (∀ i, unpack (address e q i) = input q i) ∧
    address e q 0 ∈ roots e ∧ (∀ i, address e q (i+1) ∉ roots e) ∧
    ∀ i, Statement.hash (unpack (address e q i)) = answer q i := by
  have eq (i : Nat) : unpack (address e q i) = input q i := by
    cases i with
    | zero => rw [address,DrawLayout.Paired.root,recover]; rfl
    | succ i => rw [address,link,recover]; rfl
  exact ⟨eq,in_roots _ _ _,fun i => DrawLayout.Paired.separate _ _,
    fun i => by rw [eq,call]⟩

def scheduled (sl : Slots J) : Nat → Option J
  | 0 => some (sl.key none)
  | i+1 => if h : i < 159 then some (sl.key (some ⟨i,h⟩)) else none

omit [DecidableEq J] in
theorem key_order (layout : Slots J) (i : Option (Fin 159)) :
    scheduled layout (index i) = some (layout.key i) ∧
    (wordPorts layout)[index i]? = some (.word (layout.key i)) := by
  cases i with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    simp only [scheduled,index,wordPorts,List.getElem?_cons_succ,List.getElem?_ofFn,
      dite_eq_left i.isLt,true_and]

/-- Relate a fixed logical layout to the physical hash positions. The
earlier journal and the requested depth are witnesses, not inputs.
The address and the caller key inhabit different types. -/
theorem assignments (good : associate mem next h sl (projected q) = true) :
    (∀ i : Option (Fin 159),
      ∃ newer older v depth, h = newer ++ (sl.key i,v)::older ∧
        next older = some (sl.key i,depth) ∧ mem (sl.key i) = true ∧
        expose true (.word (sl.key i)) v = some (emit (cell q (index i))).toNat ∧
        ∀ later value, earliest mem next (.word (sl.key i)) (later ++ (sl.key i,value)::older) =
          some (older.length,value)) ∧
    ∃ newer older value, h = newer ++ (sl.delta,WorkView.Visible.memory value)::older ∧
      next older = some (sl.delta,.full) ∧ mem sl.delta = true ∧
      ∀ j : Fin 6, (value.2.2 j).val =
        (emit (input q 20,⟨j.val,by omega⟩)).toNat := by
  constructor
  · intro i
    have raw : (projected q).raw[index i]? = some (emit (cell q (index i))) := by
      rw [projected,List.getElem?_map,List.getElem?_range (index_lt i)]; rfl
    obtain ⟨l,r,v,k,cut,request,mode,_,ex,st⟩ :=
      routed good _ _ (.inl ⟨_,(key_order sl i).2,raw⟩)
    exact ⟨l,r,v,k,cut,request,mode,ex,st⟩
  · have seen (j : Fin 6) : observed mem next (.limb sl.delta j) h =
        some (emit (input q 20,⟨j.val,by omega⟩)).toNat := by
      have lanes := good
      simp only [associate,Bool.and_eq_true,decide_eq_true_eq] at lanes
      have eq := congrArg (fun xs => xs[j.val]?) lanes.2
      simpa only [List.getElem?_map,lanePorts,List.getElem?_ofFn,dite_eq_left j.isLt,
        projected,List.getElem?_take_of_lt j.isLt,dite_eq_left (show j.val < 8 by omega),
        Option.map_some,Option.some.injEq] using eq
    have first := seen 0
    rw [observed,Option.bind_eq_some_iff] at first
    obtain ⟨⟨n,v⟩,pos,read⟩ := first
    obtain ⟨l,r,k,cut,_,_,ask,m,ok⟩ := earliest_split pos
    cases k with
    | probe => contradiction
    | full =>
      cases v with
      | word => contradiction
      | lookup => contradiction
      | memory x =>
        refine ⟨l,r,x,cut,ask,m,?_⟩
        intro j
        have z := seen j
        rw [observed,same_delta mem next sl.delta j 0 h,pos] at z
        exact Option.some.inj z

theorem Matched.recorded (m : Matched x q a c l b rs)
    (history : visible s (Bridge.trace s f) = h)
    (good : associate (mode s) s.next h sl (projected q) = true) :
    Transcript.Recorded sl (Bridge.trace s f) a.o a.x := by
  rw [association_eq s f _ _ history,← m.payload,m.observed] at good
  exact m.current.recorded (BudgetProjection.whir_log s f h _ _ history good)

open Syscoin.BabyBear6.E39610A6 Polynomial

/-- Direct R5 entry point. Neither the old Recorded predicate nor the
three old cap equations are additional premises. Keep the external
reference data, early window support and algebraic conditions explicit. -/
theorem firstShift {ι : Type} {n : Nat} {sched : TraceEvents.Schedule J ι n} {id : ι}
    {origin : Blocks.Log J → Option (Buf × ReleaseStream.Files)}
    (v : TerminalChecks.validate release wire files rs ss = some x)
    (m : Matched x q a c l b rs)
    (history : visible s (Bridge.trace s f) = h)
    (good : associate (mode s) s.next h (sched.slots id) (projected q) = true)
    (file : origin (Bridge.trace s f) = some (wire,files))
    (D : Openings.Selection) (R : Openings.Projection (sched.slots id))
    (layout : sched.lists id = ShiftLists.lists (R.support D).before)
    (got : Openings.Captured R s f (Openings.window x.cert.report.tr.retained 271 a.width))
    (ref : Reference x.cert.report.a.stream (D.trees a.batch.init))
    (P : L[X]) (sep : (D.frame a).Separated)
    (close : (D.source a.batch.init a.o a.x).oracle.Close P)
    (sel : (D.source a.batch.init a.o a.x).scope P)
    (acc : Host.Tower.decode a.r.claim = ShiftLists.accumulator a.o a.r P) :
    RoundCases.FirstShift s sched id (Openings.readbackLink origin) f ∨
      Openings.Residual x.cert.report.tr.retained 271 a (D.trees a.batch.init) := by
  have loc := m.aligned.source.1
  have checked := (TranscriptCertificate.return_and_actions (TerminalChecks.accepted v).1).1
  obtain ⟨rem,split⟩ := loc.split
  apply Openings.firstShift loc D R layout got _ (m.recorded history good)
    (m.binding ref).1 sep close sel acc
  refine ⟨rfl,wire,files,x.cert.report,a.width,_,stream false a.later ++ rem,
    file,checked,loc.window_read,?_⟩
  rw [← List.drop_drop,split,Openings.Segment.width,List.drop_left]
  exact (Whir.measured loc.evidence).2.2.2.2.2 false _

/-- A second guard on the same return. This is a 17-block query,
with its own advance and opening history. It supplies no positions of the
160-word Unified layout. -/
def secondWindow (j : Continuation.Job) : List Action :=
  .verify j.entry.row ::
  ((List.range 17).map (fun i => Action.raw (BitVec.ofNat 32 i) 17 (block j.digest i)) ++
   [.advance (block j.digest 16) (block j.digest 17),.raw 0 1 (block j.digest 17)])

def delegated (x : TerminalChecks.Result) :=
  let pre := x.cert.actions.take 1720
  decide (pre.length = 1720 ∧ reads pre = 210 ∧ (pre.filterMap SuffixWire.work).length = 37 ∧
    (x.cert.actions.drop 1720).take 20 = secondWindow x.phases.delegated.early.2)

theorem Matched.other_slot (m : Matched x q a c l b rs) (ok : delegated x = true) :
    let sec := x.phases.delegated
    let j := sec.early.2
    let prior := Continuation.beforeSecond c a x.phases l b.row ++ [sec.early.1.entry]
    let got := Continuation.fromBytes prior 17 true (bytes rs)
    (∃ before after, before.length = 1720 ∧ reads before = 210 ∧
      (before.filterMap SuffixWire.work).length = 37 ∧
      x.cert.actions = before ++ (secondWindow j ++ after)) ∧
    got.2.1.length = 136 ∧ got.2.1 ≠ x.cert.draws.raw ∧
    (∀ k < 17, ∀ i : Fin 8,
      got.2.1[8*k+i.val]? = some (Transcript.digest j.digest k i)) ∧
    got.2.2 = block j.digest 17 ∧
    ∃ i o u groups acc,
      let st := Delegation.beginRound hashes o u
      Delegation.History V33.NativeRoute.Settlement.cache i st st.queries
        (Delegation.startScan st) groups acc ∧
      groups.map Whir.Opening.query = Delegation.ordered (got.2.1.drop 1) ∧
      ((groups.map Whir.Opening.query).map Whir.Query.q).Perm (List.range 164) := by
  obtain ⟨i,o,u,groups,acc,_,_,early,hist,raw,delta,order,perm,_⟩ := m.aligned.delegation
  simp only [delegated,decide_eq_true_eq] at ok
  obtain ⟨len,rd,work,cut⟩ := ok
  intro sec j prior got
  have same : j.digest = u.querySeed hashes o := by
    unfold j sec
    rw [early]; rfl
  have n : got.2.1.length = 136 := by rw [show got.2.1 = _ from raw,Whir.drawn]
  refine ⟨⟨_,(x.cert.actions.drop 1720).drop 20,len,rd,work,?_⟩,n,?_,?_,?_,
    ⟨i,o,u,groups,acc,hist,order,perm⟩⟩
  · rw [show secondWindow j = _ from cut.symm,List.take_append_drop,List.take_append_drop]
  · intro eq
    rw [eq,m.payload,projected,List.length_map,List.length_range] at n
    contradiction
  · rw [show got.2.1 = _ from raw,same]
    intro k hk idx
    exact (Transcript.draw_blocks hashes (Transcript.digest (u.querySeed hashes o)) 16
      (fun _ _ => rfl)).2 k (by omega) idx
  · have last := (Transcript.draw_blocks hashes (Transcript.digest (u.querySeed hashes o)) 16
      (fun _ _ => rfl)).1
    change (Gkr.draw hashes (u.querySeed hashes o) 17).2 =
      Transcript.digest (u.querySeed hashes o) 16 at last
    rw [show got.2.2 = _ from delta,(Continuation.initial_draw hashes o u).1,last,
      same,block,Transcript.digest.eq_2 _ 16]

#print axioms window_split
#print axioms stream_eq
#print axioms call
#print axioms same_stream
#print axioms inputs
#print axioms at_cell
#print axioms projection
#print axioms block_inj
#print axioms index_lt
#print axioms cell_inj
#print axioms word_slot
#print axioms delta_slot
#print axioms raw_at
#print axioms delta_at
#print axioms preceding
#print axioms head_slices
#print axioms committed
#print axioms setup_upper
#print axioms accepted
#print axioms Matched.coordinates
#print axioms Matched.binding
#print axioms earliest_split
#print axioms stable
#print axioms observed_split
#print axioms same_delta
#print axioms read_eq
#print axioms association_eq
#print axioms compare
#print axioms linked
#print axioms routed
#print axioms cpu_request
#print axioms address_layout
#print axioms key_order
#print axioms assignments
#print axioms Matched.recorded
#print axioms firstShift
#print axioms Matched.other_slot
end Ledger.NativeAdaptiveOracle.WhirLocal.Visible
