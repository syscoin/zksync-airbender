import NativeWorkConcreteBlocks
import NativeWorkAppDenseWhir
import NativeWorkAppDenseGkr
import NativeWorkGkrDigestSteps
import NativeWorkTranscriptSteps
import NativeWorkAppDenseAbsorbs
import NativeWorkAppDenseGates
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseTapeCut
import NativeWorkAppDenseShift
import NativeWorkAppDenseSqueeze
import NativeWorkAppDenseUnpack
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseSixthBinding
import NativeWorkAppDenseLinks
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseWinners

/-!
FF09 standalone component.

The action decoder sees only words and a frame count. Successful replay supplies
the decoded frames, the ordered work and raw reads, and the two residual streams.
The extra end test in DenseWhir.finished is needed to dispose of those residuals.
A direct digest is a view. A fresh reply appears on both wires and is evaluated
once in the action inventory. The work record and its raw draw are separate.

All comparisons below are deterministic. No assertion about the provenance of
the tapes, other attempts, scheduling, probabilities or a random oracle is made.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteActions
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open HashRead (Block)
open DenseWhir (Fold Round State)
open TranscriptSteps (Action)
open ConcreteBlocks (Entry seededLog ordinaryLog ordinary)
attribute [local irreducible] Blake.hashes Statement.hash

/-! The decoder retains the two header words verbatim. Width is unsigned LE32
on this word interface. It does not infer a boundary from a digest value. -/

structure Frame where
  tag : Word
  prior : Word
  key : Block
  data : Words

def Frame.wire (f : Frame) : Words :=
  [f.tag,f.prior,BitVec.ofNat 32 f.data.length] ++ List.ofFn f.key ++ f.data

def wire (fs : List Frame) : Words := fs.flatMap Frame.wire

def takeFrame : Words → Option (Frame × Words)
  | tag :: prior :: n :: body =>
    if tag.toNat ≤ 2 ∧ 8 + n.toNat ≤ body.length then
      let rest := body.drop 8
      some (⟨tag,prior,GkrDigestSteps.readBlock body,rest.take n.toNat⟩,rest.drop n.toNat)
    else none
  | _ => none

def parse : Nat → Words → Option (List Frame × Words)
  | 0,ws => some ([],ws)
  | n+1,ws => do
    let (f,t) ← takeFrame ws
    let (fs,u) ← parse n t
    return (f::fs,u)

theorem key_at (b : Block) (tail : Words) :
    GkrDigestSteps.readBlock (List.ofFn b ++ tail) = b := by
  funext i
  have lt : i.val < (List.ofFn b).length := by rw [List.length_ofFn]; exact i.isLt
  rw [GkrDigestSteps.readBlock,atWord,List.getElem?_append_left lt,
    List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

abbrev Mark := Nat × Nat
def Frame.mark (f : Frame) : Mark := (f.tag.toNat,f.data.length)
def Fits (m : Mark) : Prop := m.1 ≤ 2 ∧ m.2 < 2^32

theorem take_wire (f : Frame) (tail : Words) (ok : Fits f.mark) :
    takeFrame (f.wire ++ tail) = some (f,tail) := by
  obtain ⟨tag,p,b,xs⟩ := f
  change tag.toNat ≤ 2 ∧ xs.length < 2^32 at ok
  have len : (List.ofFn b).length = 8 := List.length_ofFn
  have enough : 8 + xs.length ≤ (List.ofFn b ++ (xs ++ tail)).length := by
    rw [List.length_append,len,List.length_append]
    omega
  simp only [Frame.wire,List.append_assoc,List.cons_append,List.nil_append,takeFrame,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.2]
  rw [ite_eq_left (And.intro ok.1 enough),
    key_at,List.drop_left' len,List.take_left,List.drop_left]

theorem parse_wire (fs : List Frame) (tail : Words)
    (fit : ∀ m ∈ fs.map Frame.mark, Fits m) :
    parse fs.length (wire fs ++ tail) = some (fs,tail) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons] at fit
    have one := fit f.mark List.mem_cons_self
    have more := ih (fun m h => fit m (List.mem_cons_of_mem _ h))
    rw [List.length_cons,parse,show wire (f::fs) = f.wire ++ wire fs from rfl,
      List.append_assoc,take_wire f _ one]
    simp only [Bind.bind,Option.bind_some,more,pure]

/-- Exact compression order within each frame. No address is used as a set key. -/
def Frame.rows (f : Frame) : List Entry :=
  if f.tag.toNat = 0 then seededLog (VerifierReads.seedOf f.key) f.data
  else if f.tag.toNat = 2 then ordinaryLog (List.ofFn f.key)
  else []

def rows (fs : List Frame) := fs.flatMap Frame.rows

def decode (n : Nat) (ws : Words) : Option (List Entry × Words) :=
  (parse n ws).map fun p => (rows p.1,p.2)

def Mark.blocks (m : Mark) : Nat :=
  if m.1 = 0 then max 1 ((m.2+15)/16) else if m.1 = 2 then 1 else 0

theorem row_count (f : Frame) : f.rows.length = Mark.blocks f.mark := by
  by_cases hz : f.tag.toNat = 0
  · simp only [Frame.rows,Mark.blocks,Frame.mark,hz,↓reduceIte,seededLog,
      ConcreteBlocks.timeline_length,ConcreteBlocks.count]
  by_cases ht : f.tag.toNat = 2
  · simp only [Frame.rows,Mark.blocks,Frame.mark,ht,show (2:Nat) ≠ 0 by decide,↓reduceIte,ordinaryLog,
      ConcreteBlocks.timeline_length,ConcreteBlocks.count,List.length_ofFn]
    all_goals rfl
  · simp only [Frame.rows,Mark.blocks,Frame.mark,hz,ht,↓reduceIte,List.length_nil]

theorem lengths (fs : List Frame) :
    (wire fs).length = ((fs.map Frame.mark).map (fun m => 11 + m.2)).sum ∧
    (rows fs).length = ((fs.map Frame.mark).map Mark.blocks).sum := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    have len : f.wire.length = 11 + f.mark.2 := by
      rw [Frame.wire,List.length_append,List.length_append,List.length_ofFn]
      all_goals rfl
    change (f.wire ++ wire fs).length = _ ∧ (f.rows ++ rows fs).length = _
    simp only [List.length_append,len,row_count,ih.1,ih.2,List.map_cons,List.sum_cons,and_self]

theorem executed (fs : List Frame) (i : Nat) (e : Entry) (atI : (rows fs)[i]? = some e) :
    ConcreteBlocks.execute e.address = e.states := by
  have mem : e ∈ rows fs := List.mem_iff_getElem?.mpr ⟨i,atI⟩
  obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp mem
  unfold Frame.rows at hf
  split at hf
  · exact ConcreteBlocks.member_replay (ConcreteBlocks.seed_size _) hf
  · split at hf
    · exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size hf
    · cases hf

/-- The ordinal in the flattened list depends on the whole preceding list,
including any identical occurrences. -/
theorem row_at (pre post : List Frame) (f : Frame) (i : Nat) (e : Entry)
    (atI : f.rows[i]? = some e) :
    (rows (pre ++ f::post))[(rows pre).length + i]? = some e := by
  have hi : i < f.rows.length := (List.getElem?_eq_some_iff.mp atI).choose
  unfold rows
  rw [List.flatMap_append,List.flatMap_cons,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi,atI]

/-! A call site includes its own subsequent raw draw, if any. Only a direct
coefficient commit carries the second action at the same read position. -/

inductive Slot where
  | commit (width : Nat) (direct : Bool) (blocks : Nat)
  | work (bits blocks : Nat)
  | fresh
  deriving DecidableEq

def Slot.ticks : Slot → Nat
  | .commit _ _ n => n
  | .work _ n => 1+n
  | .fresh => 1

def Slot.readSize : Slot → Nat
  | .commit _ _ n => 11*n
  | .work _ n => 20+11*n
  | .fresh => 11

def Slot.marks : Slot → List Mark
  | .commit k direct _ => (0,k) :: (if direct then [(1,0)] else [])
  | .work .. => []
  | .fresh => [(2,8)]

def Slot.jobs : Slot → List Nat
  | .work bits _ => [bits]
  | _ => []

inductive Event where
  | commit (s : Seed) (xs : Words) (direct : Bool) (blocks : Nat)
  | work (s : Seed) (lo hi : Word) (bits blocks : Nat)
  | fresh (s : Seed)

def Event.slot : Event → Slot
  | .commit _ xs d n => .commit xs.length d n
  | .work _ _ _ b n => .work b n
  | .fresh _ => .fresh

def Event.input : Event → Seed
  | .commit s _ _ _ => s
  | .work s _ _ _ _ => s
  | .fresh s => s

def Event.answer (h : Hashes) : Event → Seed
  | .commit s xs _ _ => h.chain s xs
  | .work s l r _ _ => h.hash (List.ofFn s ++ [l,r])
  | .fresh s => h.hash (List.ofFn s)

def Event.next (h : Hashes) (x : Event) : Seed :=
  match x with
  | .commit _ _ _ n => (Gkr.draw h (x.answer h) n).2
  | .work _ _ _ _ n => (Gkr.draw h (x.answer h) n).2
  | .fresh _ => x.answer h

def Event.jobs : Event → List DenseWhir.Work
  | .work s l r b _ => [⟨List.ofFn s,l,r,b⟩]
  | _ => []

def Event.frames (h : Hashes) (p : Nat) : Event → List Frame
  | .commit s xs d _ =>
    ⟨0,BitVec.ofNat 32 p,s.get,xs⟩ ::
      (if d then [⟨1,BitVec.ofNat 32 p,(h.chain s xs).get,[]⟩] else [])
  | .work .. => []
  | .fresh s => [⟨2,BitVec.ofNat 32 p,s.get,List.ofFn (h.hash (List.ofFn s))⟩]

def Event.read (h : Hashes) : Event → Words
  | .commit s xs _ n => VerifierReads.raw n (Gkr.draw h (h.chain s xs) n).1
  | .work s l r b n =>
    let d := h.hash (List.ofFn s ++ [l,r])
    [0] ++ List.ofFn s ++ [l,r,BitVec.ofNat 32 b] ++ List.ofFn d ++
      VerifierReads.raw n (Gkr.draw h d n).1
  | .fresh s => VerifierReads.raw 1 (List.ofFn (h.hash (List.ofFn s)))

def Event.rows : Event → List Entry
  | .commit s xs _ _ => seededLog s xs
  | .work .. => []
  | .fresh s => ordinaryLog (List.ofFn s)

def ticks (es : List Event) := ((es.map Event.slot).map Slot.ticks).sum

def stamp (h : Hashes) : Nat → List Event → List Frame
  | _,[] => []
  | p,x::xs => x.frames h p ++ stamp h (p+x.slot.ticks) xs

def Follows (h : Hashes) : Seed → List Event → Seed → Prop
  | s,[],t => t = s
  | s,x::xs,t => x.input = s ∧ Follows h (x.next h) xs t

theorem follow_append {h : Hashes} {s u t : Seed} {xs ys : List Event}
    (a : Follows h s xs u) (b : Follows h u ys t) : Follows h s (xs ++ ys) t := by
  induction xs generalizing s with
  | nil =>
    change u = s at a
    subst s
    exact b
  | cons x xs ih =>
    rw [Follows] at a
    rw [List.cons_append,Follows]
    exact ⟨a.1,ih a.2⟩

theorem stamp_append (h : Hashes) (p : Nat) (xs ys : List Event) :
    stamp h p (xs ++ ys) = stamp h p xs ++ stamp h (p+ticks xs) ys := by
  induction xs generalizing p with
  | nil => simp [stamp,ticks]
  | cons x xs ih =>
    rw [List.cons_append,stamp,stamp,ih,List.append_assoc]
    simp only [ticks,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem wire_append (fs gs : List Frame) : wire (fs ++ gs) = wire fs ++ wire gs :=
  List.flatMap_append

theorem commit_wire (h : Hashes) (p : Nat) (s : Seed) (xs : Words) (d : Bool) (n : Nat) :
    wire ((Event.commit s xs d n).frames h p) =
      if d then GkrDigestSteps.commit p (s.get,xs) ++
        GkrDigestSteps.digest p (h.chain s xs).get
      else GkrDigestSteps.commit p (s.get,xs) := by
  cases d <;> simp only [Event.frames,Bool.false_eq_true,↓reduceIte,wire,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Frame.wire,GkrDigestSteps.commit,
    GkrDigestSteps.digest,List.length_nil]
  all_goals rfl

theorem fresh_wire (h : Hashes) (p : Nat) (s : Seed) :
    wire ((Event.fresh s).frames h p) = DenseUnpack.action p s (h.hash (List.ofFn s)) := by
  simp only [Event.frames,wire,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Frame.wire,List.length_ofFn,DenseUnpack.action]
  all_goals rfl

theorem stamp_marks (h : Hashes) (p : Nat) (es : List Event) :
    (stamp h p es).map Frame.mark = (es.map Event.slot).flatMap Slot.marks := by
  induction es generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [stamp,List.map_append,ih,List.map_cons,List.flatMap_cons]
    have one : (x.frames h p).map Frame.mark = x.slot.marks := by
      cases x with
      | commit _ _ d _ => cases d <;> rfl
      | work => rfl
      | fresh =>
        simp only [Event.frames,Event.slot,Slot.marks,List.map_cons,List.map_nil,
          Frame.mark,List.length_ofFn]
        all_goals rfl
    rw [one]

theorem seed_rows (s : Seed) (data : Words) :
    seededLog (VerifierReads.seedOf s.get) data = seededLog s data := by
  simp only [seededLog,ConcreteBlocks.seedState,GkrReads.seed_get]

theorem frame_rows (h : Hashes) (p : Nat) (x : Event) :
    rows (x.frames h p) = x.rows := by
  cases x with
  | work => rfl
  | fresh s =>
    change ordinaryLog (List.ofFn s) ++ [] = ordinaryLog (List.ofFn s)
    rw [List.append_nil]
  | commit s xs d n =>
    cases d <;>
      change seededLog (VerifierReads.seedOf s.get) xs ++ [] = seededLog s xs
    all_goals rw [List.append_nil,seed_rows]

theorem stamp_rows (h : Hashes) (p : Nat) (es : List Event) :
    rows (stamp h p es) = es.flatMap Event.rows := by
  induction es generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [stamp,show ∀ a b, rows (a ++ b) = rows a ++ rows b from
      fun _ _ => List.flatMap_append,frame_rows,ih,List.flatMap_cons]

/-- These are all eight output words, obtained by executing the decoded rows. -/
theorem seeded_result (s : Seed) (xs : Words) (p n : Nat) (view : Bool) :
    let x := Event.commit s xs view n
    let fs := x.frames ConcreteBlocks.transcript p
    let d := ConcreteBlocks.asSeed (ConcreteBlocks.replay (ConcreteBlocks.seedState s)
      ((rows fs).map Entry.address))
    d = Blake.hashes.chain s xs ∧ x.answer ConcreteBlocks.transcript = d ∧
    x.next ConcreteBlocks.transcript = (Gkr.draw Blake.hashes d n).2 := by
  dsimp only
  rw [frame_rows,Event.rows,ConcreteBlocks.seeded_replay,ConcreteBlocks.transcript_eq]
  exact ⟨rfl,rfl,rfl⟩

theorem direct_result (s : Seed) (xs : Words) (p n : Nat) :
    let fs := (Event.commit s xs true n).frames ConcreteBlocks.transcript p
    let d := ConcreteBlocks.asSeed (ConcreteBlocks.replay (ConcreteBlocks.seedState s)
      ((rows fs).map Entry.address))
    d = Blake.hashes.chain s xs ∧
    wire fs = GkrDigestSteps.commit p (s.get,xs) ++ GkrDigestSteps.digest p d.get := by
  dsimp only
  rw [frame_rows,Event.rows,ConcreteBlocks.seeded_replay,ConcreteBlocks.transcript_eq,commit_wire]
  exact ⟨rfl,rfl⟩

theorem fresh_result (s : Seed) (p : Nat) :
    let fs := (Event.fresh s).frames ConcreteBlocks.transcript p
    let d := ConcreteBlocks.asSeed (ConcreteBlocks.replay WorkQuantum.initial
      ((rows fs).map Entry.address))
    d = Blake.hashes.hash (List.ofFn s) ∧
    wire fs = DenseUnpack.action p s d ∧
    (Event.fresh s).read ConcreteBlocks.transcript = VerifierReads.raw 1 (List.ofFn d) := by
  dsimp only
  rw [frame_rows,Event.rows,ConcreteBlocks.ordinary_replay,ConcreteBlocks.transcript_eq,fresh_wire]
  exact ⟨rfl,rfl,rfl⟩

/-! Recover the interleaving for the existing TranscriptSteps emitter. The
standalone initial work check has no outer archive role or seed reset. -/

def rawLog (n : Nat) (ws : Words) : List Action :=
  (List.range n).map fun i =>
    .raw (BitVec.ofNat 32 i) (BitVec.ofNat 32 n) ((ws.drop (8*i)).take 8)

theorem raw_log (p n : Nat) (ws : Words) :
    TranscriptSteps.steps p (rawLog n ws) = [] ∧
    TranscriptSteps.reads (rawLog n ws) = n ∧
    (rawLog n ws).flatMap Action.read = VerifierReads.raw n ws := by
  suffices aux : ∀ (is : List Nat) (q : Nat),
      let log := is.map fun i => Action.raw (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 n) ((ws.drop (8*i)).take 8)
      TranscriptSteps.steps q log = [] ∧
      TranscriptSteps.reads log = is.length ∧
      log.flatMap Action.read = is.flatMap (fun i =>
        [1,BitVec.ofNat 32 i,BitVec.ofNat 32 n] ++ (ws.drop (8*i)).take 8) by
    simpa only [rawLog,VerifierReads.raw,List.length_range] using aux (List.range n) p
  intro is
  induction is with
  | nil => intro q; exact ⟨rfl,rfl,rfl⟩
  | cons i is ih =>
    intro q
    obtain ⟨a,b,c⟩ := ih (q+1)
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [List.map_cons,TranscriptSteps.steps]
      change [] ++ TranscriptSteps.steps (q+1) _ = _
      exact a
    · simp only [TranscriptSteps.reads,List.map_cons,List.sum_cons,Action.inc] at b ⊢
      rw [b,List.length_cons,Nat.add_comm]
    · rw [List.map_cons,List.flatMap_cons,c,List.flatMap_cons]
      all_goals rfl

def Event.log (h : Hashes) : Event → List Action
  | .commit s xs d n =>
    let out := h.chain s xs
    let raw := rawLog n (Gkr.draw h out n).1
    .commit (List.ofFn s) xs :: (if d then .digest (List.ofFn out) :: raw else raw)
  | .work s l r b n =>
    let out := h.hash (List.ofFn s ++ [l,r])
    .verify ⟨s.get,l,r,BitVec.ofNat 32 b,out.get⟩ :: rawLog n (Gkr.draw h out n).1
  | .fresh s =>
    let out := h.hash (List.ofFn s)
    .advance (List.ofFn s) (List.ofFn out) :: rawLog 1 (List.ofFn out)

theorem emit_one (h : Hashes) (p : Nat) (x : Event) :
    TranscriptSteps.steps p (x.log h) = wire (x.frames h p) ∧
    TranscriptSteps.reads (x.log h) = x.slot.ticks ∧
    (x.log h).flatMap Action.read = x.read h := by
  have zero (q n : Nat) (ws : Words) := (raw_log q n ws).1
  have size (n : Nat) (ws : Words) := (raw_log 0 n ws).2.1
  have copy (n : Nat) (ws : Words) := (raw_log 0 n ws).2.2
  have inc (a : Action) (as : List Action) :
      TranscriptSteps.reads (a::as) = a.inc + TranscriptSteps.reads as := by
    simp only [TranscriptSteps.reads,List.map_cons,List.sum_cons]
  cases x with
  | commit s xs d n =>
    rw [commit_wire]
    cases d <;> simp only [Event.log,Bool.false_eq_true,↓reduceIte,TranscriptSteps.steps,
      Action.step,inc,Action.inc,zero,size,List.append_nil,List.flatMap_cons,Action.read,
      List.nil_append,copy,Event.slot,Slot.ticks,Event.read,GkrDigestSteps.commit,
      GkrDigestSteps.digest,Nat.zero_add,Nat.add_zero,and_self]
  | work =>
    simp only [Event.log,TranscriptSteps.steps,Action.step,inc,Action.inc,zero,size,
      List.flatMap_cons,Action.read,copy,Event.slot,Slot.ticks,Event.read,Event.frames,
      wire,List.flatMap_nil,FinalizeRead.Row.words,List.append_assoc,List.cons_append,
      List.nil_append,and_self]
  | fresh =>
    rw [fresh_wire]
    simp only [Event.log,TranscriptSteps.steps,Action.step,inc,Action.inc,zero,size,
      List.append_nil,List.flatMap_cons,Action.read,List.nil_append,copy,Event.slot,
      Slot.ticks,Event.read,DenseUnpack.action,Nat.zero_add,and_self]

theorem emitter (h : Hashes) (p : Nat) (es : List Event) :
    let log := es.flatMap (Event.log h)
    TranscriptSteps.steps p log = wire (stamp h p es) ∧
    TranscriptSteps.reads log = ticks es ∧
    log.flatMap Action.read = es.flatMap (Event.read h) := by
  induction es generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := emit_one h p x
    obtain ⟨u,v,w⟩ := ih (p+x.slot.ticks)
    have add (ys zs : List Action) : TranscriptSteps.reads (ys ++ zs) =
        TranscriptSteps.reads ys + TranscriptSteps.reads zs := by
      simp only [TranscriptSteps.reads,List.map_append,List.sum_append]
    dsimp only
    rw [List.flatMap_cons,TranscriptSteps.steps_split,add,List.flatMap_append,
      a,b,c,u,v,w,stamp,wire_append,List.flatMap_cons]
    refine ⟨rfl,?_,rfl⟩
    simp only [ticks,List.map_cons,List.sum_cons]

private theorem raw_size (n : Nat) (ws : Words) (len : ws.length = 8*n) :
    (VerifierReads.raw n ws).length = 11*n := by
  have size (k : Nat) (h : k ∈ List.range n) :
      ([1,BitVec.ofNat 32 k,BitVec.ofNat 32 n] ++ (ws.drop (8*k)).take 8).length = 11 := by
    rw [List.length_append,List.length_take,List.length_drop,len]
    rw [List.mem_range] at h
    rw [Nat.min_eq_left (by omega)]
    rfl
  rw [VerifierReads.raw,List.length_flatMap]
  have eq := List.map_congr_left size
  rw [eq,List.map_const',List.length_range,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

private theorem work_size (h : Hashes) (s : Seed) (l r : Word) (b n : Nat) :
    ((Event.work s l r b n).read h).length = 20 + 11*n := by
  have size (d : Seed) := raw_size n _ (DenseSqueeze.sequence_length h d n)
  simp only [Event.read,List.length_append,List.length_ofFn,size]
  all_goals rfl

theorem read_size (h : Hashes) (es : List Event) :
    (es.flatMap (Event.read h)).length = ((es.map Event.slot).map Slot.readSize).sum := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have one : (x.read h).length = x.slot.readSize := by
      cases x with
      | commit s data _ n =>
        exact raw_size n _ (DenseSqueeze.sequence_length h (h.chain s data) n)
      | work s l r b n => exact work_size h s l r b n
      | fresh s => exact raw_size 1 (List.ofFn (h.hash (List.ofFn s))) List.length_ofFn
    rw [List.flatMap_cons,List.length_append,one,ih,List.map_cons,List.map_cons,List.sum_cons]

theorem job_bits (es : List Event) :
    (es.flatMap Event.jobs).map DenseWhir.Work.bits = (es.map Event.slot).flatMap Slot.jobs := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.map_cons,List.flatMap_cons]
    cases x <;> rfl

/-! Two cursors move together. A join uses the actual intermediate clock.
A tape skip by the opening verifier cannot manufacture an action or read. -/

structure Span (s : State) (es : List Event) (t : State) : Prop where
  path : Follows Blake.hashes s.seed es t.seed
  clock : t.c.prior = s.c.prior + ticks es
  actions : s.c.actions = wire (stamp Blake.hashes s.c.prior es) ++ t.c.actions
  reads : s.c.reads = es.flatMap (Event.read Blake.hashes) ++ t.c.reads
  history : t.history.reverse = s.history.reverse ++ es.flatMap Event.jobs

def Track (s : State) (ks : List Slot) (t : State) : Prop :=
  ∃ es, es.map Event.slot = ks ∧ Span s es t

variable {s u t : State} {xs ys : List Event} {ks ls : List Slot}

theorem span_append (a : Span s xs u) (b : Span u ys t) : Span s (xs ++ ys) t := by
  refine ⟨follow_append a.path b.path,?_,?_,?_,?_⟩
  · rw [b.clock,a.clock,Nat.add_assoc]
    simp only [ticks,List.map_append,List.sum_append]
  · rw [a.actions,b.actions,a.clock,stamp_append,wire_append,List.append_assoc]
  · rw [a.reads,b.reads,List.flatMap_append,List.append_assoc]
  · rw [b.history,a.history,List.flatMap_append,List.append_assoc]

theorem join (a : Track s ks u) (b : Track u ls t) : Track s (ks ++ ls) t := by
  obtain ⟨es,rfl,left⟩ := a
  obtain ⟨fs,rfl,right⟩ := b
  exact ⟨es ++ fs,List.map_append,span_append left right⟩

theorem one (x : Event) (head : x.input = s.seed) (last : t.seed = x.next Blake.hashes)
    (clock : t.c.prior = s.c.prior + x.slot.ticks)
    (act : s.c.actions = wire (x.frames Blake.hashes s.c.prior) ++ t.c.actions)
    (rd : s.c.reads = x.read Blake.hashes ++ t.c.reads)
    (jobs : t.history.reverse = s.history.reverse ++ x.jobs) :
    Track s [x.slot] t := by
  refine ⟨[x],rfl,⟨head,last⟩,?_,?_,?_,?_⟩
  · simpa only [ticks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using clock
  · simpa only [stamp,List.append_nil] using act
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using jobs

theorem skip_tail (a : Track s ks u)
    (seed : t.seed = u.seed) (prior : t.c.prior = u.c.prior)
    (acts : t.c.actions = u.c.actions) (reads : t.c.reads = u.c.reads)
    (jobs : t.history = u.history) : Track s ks t := by
  obtain ⟨es,m,h⟩ := a
  exact ⟨es,m,by rw [seed]; exact h.path,prior.trans h.clock,
    by rw [acts]; exact h.actions,by rw [reads]; exact h.reads,
    by rw [jobs]; exact h.history⟩

theorem commitment {n : Nat} {reduced : Bool} {data : Words}
    (ok : DenseWhir.commit s n reduced = some (data,t)) :
    Track s [.commit n false 0] t := by
  obtain ⟨_,len,_,seed,_,_,clock,rd,act,jobs⟩ := DenseWhir.commit_words ok
  have ha := DenseAbsorbs.take_prefix (DenseQuerySender.action ok)
  rw [← act] at ha
  rw [← len]
  refine one (.commit s.seed data false 0) rfl seed clock ?_ rd.symm ?_
  · rw [commit_wire]
    exact ha
  · simp only [jobs,Event.jobs,List.append_nil]

theorem work {bits n : Nat} {raw : Words}
    (ok : DenseWhir.gate s bits n = some (raw,t)) :
    Track s [.work bits n] t := by
  simp only [DenseWhir.gate] at ok
  split at ok
  · rename_i lo hi tail tape
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,test,last⟩ := ok
    split at test
    · rename_i check
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
      refine one (.work s.seed lo hi bits n) rfl rfl ?_ rfl
        (DenseAbsorbs.take_prefix (beq_iff_eq.mp check)) ?_
      · exact Nat.add_assoc s.c.prior 1 n
      · simp only [List.reverse_cons,Event.jobs]
    · contradiction
  · contradiction

theorem fresh {d : Ext.Elem} (ok : DenseWhir.fresh s = some (d,t)) :
    Track s [.fresh] t := by
  have f := DenseShift.fresh_at ok
  obtain ⟨act,rd,clock,jobs⟩ := f.next
  refine one (.fresh s.seed) rfl f.reply clock ?_ ?_ ?_
  · rw [act,fresh_wire]
    exact DenseAbsorbs.take_prefix f.actions
  · rw [rd]
    exact DenseAbsorbs.take_prefix f.reads
  · simp only [jobs,Event.jobs,List.append_nil]

def quad (bits : Nat) : List Slot := [.commit 18 false 0,.work bits 1]

theorem quadratic {bits : Nat} {q a b : Ext.Elem}
    (ok : DenseWhir.quadratic bits s q = some (t,a,b)) :
    Track s (quad bits) t := by
  simp only [DenseWhir.quadratic,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨_,v⟩,com,_,_,⟨_,y⟩,gate,out⟩ := ok
  simp only [Option.some.injEq,Prod.mk.injEq] at out
  obtain ⟨rfl,rfl,rfl⟩ := out
  exact skip_tail (join (commitment com) (work gate)) rfl rfl rfl rfl rfl

theorem folds {p q : Fold} {as bs : List Ext.Elem} {steps : List Nat} {bits : Nat}
    (ok : steps.foldlM (fun v _ => DenseWhir.foldOne bits v) (p,as) = some (q,bs)) :
    Track p.s ((List.replicate steps.length (quad bits)).flatten) q.s := by
  induction steps generalizing p as with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (p,as) = some (q,bs) from ok))
    exact ⟨[],rfl,rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩
  | cons i steps ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,vs⟩,step,tail⟩ := ok
    simp only [DenseWhir.foldOne,Bind.bind,pure] at step
    split at step <;> try contradiction
    obtain ⟨⟨_,_,_⟩,query,result⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    rw [List.length_cons,List.replicate_succ,List.flatten_cons]
    exact join (quadratic query) (ih tail)

def more (r : Round) : List Slot :=
  [.commit 128 false 0,.work r.oodBits 1,.commit 6 false 0,.work r.queryBits r.blocks,.fresh]

def last (r : Round) : List Slot := [.commit 12 false 0,.work r.queryBits r.blocks]

def layout (r : Round) : List Slot :=
  (List.replicate r.folds (quad r.foldBits)).flatten ++
    (if r.oodBits = 0 then last r else more r)

theorem openings {ctx : DenseWhir.Context} {qs : List DenseWhir.Query}
    {a b : DenseWhir.Window} (ok : DenseWhir.opens ctx qs a = some b) :
    ∃ k, b.stack.c = a.stack.c.skip k := by
  obtain ⟨_,hist⟩ := DensePaths.project ok
  exact ⟨_,(DenseTapeCut.track hist).2.1⟩

theorem update {p q : Fold} {as : List Ext.Elem} {r : Round}
    (ok : DenseWhir.update r p as = some q) : Track p.s (more r) q.s := by
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,cap,⟨_,_⟩,out,⟨_,_⟩,value,⟨_,_⟩,query,⟨_,_⟩,delta,_,opened,result⟩ := ok
  cases result
  obtain ⟨k,skip⟩ := openings opened
  have a := join (commitment cap) (work out)
  have b := join (commitment value) (join (work query) (fresh delta))
  refine skip_tail (join a b) rfl ?_ ?_ ?_ rfl
  all_goals simp only [skip,DenseGkr.Cursor.skip]

theorem finish {p q : Fold} {as : List Ext.Elem} {r : Round}
    (ok : DenseWhir.finish r p as = some q) : Track p.s (last r) q.s := by
  simp only [DenseWhir.finish,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,head,⟨_,_⟩,query,_,opened,tail⟩ := ok
  split at tail <;> try contradiction
  simp only [Option.bind_eq_some_iff] at tail
  obtain ⟨_,_,result⟩ := tail
  cases result
  obtain ⟨k,skip⟩ := openings opened
  refine skip_tail (join (commitment head) (work query)) rfl ?_ ?_ ?_ rfl
  all_goals simp only [skip,DenseGkr.Cursor.skip]

theorem round {p q : Fold} {r : Round}
    (ok : DenseWhir.round p r = some q) : Track p.s (layout r) q.s := by
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,start,tail⟩ := ok
  have a := folds start
  rw [List.length_range] at a
  rw [layout]
  split at tail
  · rename_i h
    rw [ite_eq_left h]
    exact join a (finish tail)
  · rename_i h
    rw [ite_eq_right h]
    exact join a (update tail)

theorem rounds {p q : Fold} {rs : List Round}
    (ok : rs.foldlM DenseWhir.round p = some q) :
    Track p.s (rs.flatMap layout) q.s := by
  induction rs generalizing p with
  | nil =>
    cases Option.some.inj (show some p = some q from ok)
    exact ⟨[],rfl,rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩
  | cons r rs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,b⟩ := ok
    rw [List.flatMap_cons]
    exact join (round a) (ih b)

/-! DenseAbsorbs.prefix_match already proves the nested induction on
DenseGkr.consume and the actual layer fold. Refine that same emitter by
induction on its operation list, with the tape bound from front_room. -/

def gslot (k : DenseAbsorbs.Op) := Slot.commit k.size (k.blocks == 0) k.blocks

def gstep (f : DenseAbsorbs.Frame) (k : DenseAbsorbs.Op) :=
  Event.commit f.seed (f.tape.take k.size) (k.blocks == 0) k.blocks

def generate (f : DenseAbsorbs.Frame) : List DenseAbsorbs.Op → List Event
  | [] => []
  | k::ops => gstep f k :: generate (DenseAbsorbs.generate Blake.hashes f k).result ops

theorem gstep_wire (f : DenseAbsorbs.Frame) (k : DenseAbsorbs.Op) :
    (DenseAbsorbs.generate Blake.hashes f k).actions =
      wire ((gstep f k).frames Blake.hashes f.prior) := by
  rw [gstep,commit_wire]
  simp only [DenseAbsorbs.generate,beq_iff_eq]

theorem gkr (f : DenseAbsorbs.Frame) (ops : List DenseAbsorbs.Op)
    (room : (ops.map DenseAbsorbs.Op.size).sum ≤ f.tape.length) :
    let out := DenseAbsorbs.run Blake.hashes f ops
    let es := generate f ops
    es.map Event.slot = ops.map gslot ∧
    Follows Blake.hashes f.seed es out.result.seed ∧
    out.result.prior = f.prior + ticks es ∧
    out.actions = wire (stamp Blake.hashes f.prior es) ∧
    out.reads = es.flatMap (Event.read Blake.hashes) ∧
    es.flatMap Event.jobs = [] := by
  induction ops generalizing f with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons k ops ih =>
    simp only [List.map_cons,List.sum_cons] at room
    let a := DenseAbsorbs.generate Blake.hashes f k
    have space : (ops.map DenseAbsorbs.Op.size).sum ≤ a.result.tape.length := by
      change _ ≤ (f.tape.drop k.size).length
      rw [List.length_drop]
      omega
    have slot : (gstep f k).slot = gslot k := by
      rw [gstep,Event.slot,List.length_take,Nat.min_eq_left (by omega)]
      all_goals rfl
    obtain ⟨shape,path,clock,act,rd,jobs⟩ := ih a.result space
    dsimp only
    rw [generate,DenseAbsorbs.run]
    refine ⟨?_,⟨rfl,path⟩,?_,?_,?_,?_⟩
    · rw [List.map_cons,List.map_cons,slot,shape]
    · change (DenseAbsorbs.run Blake.hashes a.result ops).result.prior = _
      rw [clock]
      change f.prior + k.blocks + ticks (generate a.result ops) = _
      rw [Nat.add_assoc]
      simp only [ticks,List.map_cons,List.sum_cons,gstep,Event.slot,Slot.ticks]
      rfl
    · change a.actions ++ (DenseAbsorbs.run Blake.hashes a.result ops).actions = _
      rw [act,stamp,wire_append]
      exact congrArg (fun ws => ws ++ wire (stamp Blake.hashes a.result.prior
        (generate a.result ops))) (gstep_wire f k)
    · change a.reads ++ (DenseAbsorbs.run Blake.hashes a.result ops).reads = _
      rw [rd,List.flatMap_cons]
      all_goals rfl
    · rw [List.flatMap_cons,jobs]
      all_goals rfl

def entry (v : View) (e tape calls reads actions : Words) : State :=
  ⟨DenseGkr.incoming v e,⟨0,tape,calls,0,reads,actions⟩,[]⟩

def headPlan : List Slot := .work 0 2 :: DenseAbsorbs.plan.map gslot
def tailPlan : List Slot := .work 11 1 :: DenseWhir.schedule.flatMap layout
def plan : List Slot := headPlan ++ tailPlan

variable {v : View} {e ref tape calls reads actions : Words} {q : Fold}

attribute [local irreducible] DenseAbsorbs.run DenseAbsorbs.plan generate
  DenseGkr.incoming DenseGkr.plan

theorem front_events {g : DenseGkr.State} {l r : Word} (es : List Event)
    (shape : es.map Event.slot = DenseAbsorbs.plan.map gslot)
    (path : Follows Blake.hashes (DenseAbsorbs.incoming v e l r) es g.layer.seed)
    (clock : 50 = 3 + ticks es)
    (time : g.rest.prior = 50)
    (ha : actions = wire (stamp Blake.hashes 3 es) ++ g.rest.actions)
    (hr : reads = DenseGates.lookupRead v e l r ++
      (es.flatMap (Event.read Blake.hashes) ++ g.rest.reads))
    (jobs : es.flatMap Event.jobs = []) :
    Track (entry v e tape calls reads actions) headPlan (DenseBatch.before v e l r g) := by
  let x := Event.work (DenseGkr.incoming v e) l r 0 2
  refine ⟨x::es,?_,⟨rfl,path⟩,?_,?_,?_,?_⟩
  · change (x::es).map Event.slot = Slot.work 0 2 :: DenseAbsorbs.plan.map gslot
    rw [List.map_cons,shape]
    all_goals rfl
  · change g.rest.prior = 0 + ticks (x::es)
    rw [time,Nat.zero_add]
    exact clock
  · exact ha
  · change reads = _ ++ _
    rw [List.flatMap_cons,List.append_assoc]
    exact hr
  · change [DenseGates.header v e l r] = (x::es).flatMap Event.jobs
    rw [List.flatMap_cons,jobs,List.append_nil]
    all_goals rfl

theorem front {g : DenseGkr.State} {l r : Word} {p : Fold} {d : Seed}
    (start : DenseGates.Start v e ref tape calls reads actions l r g p d) :
    Track (entry v e tape calls reads actions) headPlan (DenseBatch.before v e l r g) := by
  let f : DenseAbsorbs.Frame := ⟨DenseAbsorbs.incoming v e l r,tape.drop 138,3⟩
  have room : (DenseAbsorbs.plan.map DenseAbsorbs.Op.size).sum ≤ f.tape.length := by
    have le := (DenseGkrPosted.front_room start.front).2.2
    change _ ≤ (tape.drop 138).length
    rw [DenseAbsorbs.sizes.2.1,List.length_drop]
    omega
  obtain ⟨shape,path,clock,act,rd,jobs⟩ := gkr f DenseAbsorbs.plan room
  obtain ⟨out,hr,ha⟩ := DenseAbsorbs.prefix_match start.front start.lo start.hi
  change (DenseAbsorbs.run Blake.hashes f DenseAbsorbs.plan).result =
    DenseAbsorbs.Frame.mk g.layer.seed (tape.drop 9294) 50 at out
  rw [out] at path clock
  let es := generate f DenseAbsorbs.plan
  change reads = DenseGates.lookupRead v e l r ++
    (DenseAbsorbs.run Blake.hashes f DenseAbsorbs.plan).reads ++ g.rest.reads at hr
  change actions = (DenseAbsorbs.run Blake.hashes f DenseAbsorbs.plan).actions ++
    g.rest.actions at ha
  rw [act] at ha
  rw [rd,List.append_assoc] at hr
  exact front_events es shape path clock start.batch.prior ha hr jobs

theorem replay (ok : DenseWhir.replay v e ref tape calls reads actions = some q) :
    Track (entry v e tape calls reads actions) plan q.s := by
  obtain ⟨l,r,g,p,d,start,tail⟩ := DenseGates.start ok
  exact join (front start) (join (work start.batch.read) (rounds tail))

/-! Closed arithmetic on the two source schedules. No tape values, hashes,
captures or supplied counts enter these computations. -/

def marks := plan.flatMap Slot.marks
def number (tag : Nat) (ms : List Mark) := (ms.filter fun m => m.1 == tag).length

theorem stages :
    (headPlan.flatMap Slot.marks).length = 708 ∧
    ((headPlan.flatMap Slot.marks).map (fun m => 11+m.2)).sum = 16944 ∧
    ((headPlan.flatMap Slot.marks).map Mark.blocks).sum = 754 ∧
    (tailPlan.flatMap Slot.marks).length = 39 ∧
    ((tailPlan.flatMap Slot.marks).map (fun m => 11+m.2)).sum = 1565 ∧
    ((tailPlan.flatMap Slot.marks).map Mark.blocks).sum = 97 := by decide +kernel

theorem counts :
    marks.length = 747 ∧ number 0 marks = 400 ∧ number 1 marks = 342 ∧
    number 2 marks = 5 ∧ (marks.map (fun m => 11+m.2)).sum = 18509 ∧
    (marks.map Mark.blocks).sum = 851 ∧
    (marks.filter (fun m => m.1 == 0) |>.map Mark.blocks).sum = 846 := by decide +kernel

theorem clocks :
    (plan.map Slot.ticks).sum = 173 ∧ (plan.map Slot.readSize).sum = 2227 ∧
    (plan.flatMap Slot.jobs).length = 36 ∧ plan.flatMap Slot.jobs = DenseWhir.widths := by
  decide +kernel

theorem fits : ∀ m ∈ marks, Fits m := by
  have h : marks.all (fun m => decide (m.1 ≤ 2 ∧ m.2 < 2^32)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  exact h

attribute [local irreducible] plan marks headPlan tailPlan

/-- This is the part of the result determined by replay before testing EOF.
The physical key and the digest view have the same read clock. The concrete
evaluator appears on both projections of the same event list. -/
structure Inventory (v : View) (e reads actions : Words) (q : Fold)
    (es : List Event) (fs : List Frame) : Prop where
  schedule : es.map Event.slot = plan
  chain : Follows ConcreteBlocks.transcript (DenseGkr.incoming v e) es q.s.seed
  history : q.s.history.reverse = es.flatMap Event.jobs
  widths : q.s.history.reverse.map DenseWhir.Work.bits = DenseWhir.widths
  searches : q.s.history.reverse.length = 36
  prior : q.s.c.prior = 173
  frames : fs = stamp ConcreteBlocks.transcript 0 es
  kinds : fs.map Frame.mark = marks
  count : fs.length = 747
  commits : number 0 (fs.map Frame.mark) = 400
  digests : number 1 (fs.map Frame.mark) = 342
  fresh : number 2 (fs.map Frame.mark) = 5
  actionWords : (wire fs).length = 18509
  readWords : (es.flatMap (Event.read ConcreteBlocks.transcript)).length = 2227
  actionSplit : actions = wire fs ++ q.s.c.actions
  readSplit : reads = es.flatMap (Event.read ConcreteBlocks.transcript) ++ q.s.c.reads
  parsed : parse 747 actions = some (fs,q.s.c.actions)
  compressed : decode 747 actions = some (es.flatMap Event.rows,q.s.c.actions)
  order : rows fs = es.flatMap Event.rows
  blocks : (rows fs).length = 851
  seededBlocks : ((fs.map Frame.mark).filter (fun m => m.1 == 0) |>.map Mark.blocks).sum = 846
  emitted : TranscriptSteps.steps 0 (es.flatMap (Event.log Blake.hashes)) = wire fs
  copied : (es.flatMap (Event.log Blake.hashes)).flatMap Action.read =
    es.flatMap (Event.read ConcreteBlocks.transcript)
  observed : TranscriptSteps.reads (es.flatMap (Event.log Blake.hashes)) = 173

theorem inventory (ok : DenseWhir.replay v e ref tape calls reads actions = some q) :
    ∃ es fs, Inventory v e reads actions q es fs := by
  obtain ⟨es,sch,h⟩ := replay ok
  let fs := stamp Blake.hashes 0 es
  have kinds : fs.map Frame.mark = marks := by
    unfold marks fs
    rw [stamp_marks,sch]
  obtain ⟨num,comm,dig,freshCount,words,blocks,seededCount⟩ := counts
  have len : fs.length = 747 := by rw [← List.length_map (f := Frame.mark),kinds,num]
  obtain ⟨size,total⟩ := lengths fs
  rw [kinds,words] at size
  rw [kinds,blocks] at total
  have hist : q.s.history.reverse = es.flatMap Event.jobs := h.history
  have bits := job_bits es
  rw [← hist,sch] at bits
  have jobs : q.s.history.reverse.length = 36 := by
    rw [← List.length_map (f := DenseWhir.Work.bits),bits,clocks.2.2.1]
  have clock : ticks es = 173 := by rw [ticks,sch,clocks.1]
  have endAt : q.s.c.prior = 173 :=
    h.clock.trans (by change 0 + ticks es = 173; rw [clock,Nat.zero_add])
  have splitA : actions = wire fs ++ q.s.c.actions := h.actions
  have fit : ∀ m ∈ fs.map Frame.mark, Fits m := by rw [kinds]; exact fits
  have parsed := parse_wire fs q.s.c.actions fit
  rw [len,← splitA] at parsed
  have order : rows fs = es.flatMap Event.rows := stamp_rows Blake.hashes 0 es
  have compressed : decode 747 actions = some (es.flatMap Event.rows,q.s.c.actions) := by
    simp only [decode,parsed,Option.map_some,order]
  obtain ⟨emit,obs,copy⟩ := emitter Blake.hashes 0 es
  rw [clock] at obs
  refine ⟨es,fs,sch,?_,hist,bits.trans clocks.2.2.2,jobs,endAt,?_,kinds,len,
    ?_,?_,?_,size,?_,splitA,?_,parsed,compressed,order,total,?_,emit,?_,obs⟩
  · rw [ConcreteBlocks.transcript_eq]
    exact h.path
  · exact congrArg (fun H => stamp H 0 es) ConcreteBlocks.transcript_eq.symm
  · rw [kinds,comm]
  · rw [kinds,dig]
  · rw [kinds,freshCount]
  · rw [read_size,sch,clocks.2.1]
  · rw [ConcreteBlocks.transcript_eq]
    exact h.reads
  · rw [kinds,seededCount]
  · rw [ConcreteBlocks.transcript_eq]
    exact copy

variable {es : List Event} {fs : List Frame}

theorem Inventory.residual (h : Inventory v e reads actions q es fs) :
    actions.take 18509 = wire fs ∧ actions.drop 18509 = q.s.c.actions ∧
    reads.take 2227 = es.flatMap (Event.read ConcreteBlocks.transcript) ∧
    reads.drop 2227 = q.s.c.reads ∧
    actions.length = 18509 + q.s.c.actions.length ∧
    reads.length = 2227 + q.s.c.reads.length := by
  rw [h.actionSplit,h.readSplit,List.take_left' h.actionWords,List.drop_left' h.actionWords,
    List.take_left' h.readWords,List.drop_left' h.readWords,List.length_append,List.length_append,
    h.actionWords,h.readWords]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Inventory.exhaustion (h : Inventory v e reads actions q es fs) :
    (actions.length = 18509 ↔ q.s.c.actions = []) ∧
    (reads.length = 2227 ↔ q.s.c.reads = []) := by
  obtain ⟨_,_,_,_,a,r⟩ := h.residual
  constructor
  · rw [← List.length_eq_zero_iff]
    omega
  · rw [← List.length_eq_zero_iff]
    omega

/-- The same key can occur many times. Recover an occurrence using the actual
prefix, including its work positions and cumulative compression offset. -/
theorem Inventory.occurrence (h : Inventory v e reads actions q es fs)
    (pre post : List Event) (x : Event) (atX : es = pre ++ x::post) :
    let H := ConcreteBlocks.transcript
    let p := ticks pre
    let a := wire (stamp H 0 pre)
    let b := pre.flatMap (Event.read H)
    (actions.drop a.length).take (wire (x.frames H p)).length = wire (x.frames H p) ∧
    (reads.drop b.length).take (x.read H).length = x.read H ∧
    (q.s.history.reverse.drop (pre.flatMap Event.jobs).length).take x.jobs.length = x.jobs ∧
    (rows fs |>.drop (pre.flatMap Event.rows).length |>.take x.rows.length) = x.rows ∧
    p + x.slot.ticks ≤ 173 := by
  have n : ticks es = 173 := by rw [ticks,h.schedule,clocks.1]
  rw [atX] at n
  have bound : ticks pre + x.slot.ticks ≤ 173 := by
    simp only [ticks,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at n ⊢
    omega
  dsimp only
  refine ⟨?_,?_,?_,?_,bound⟩
  · rw [h.actionSplit,h.frames,atX,stamp_append,Nat.zero_add,stamp,wire_append,wire_append,
      List.append_assoc,List.drop_left,List.append_assoc,List.take_left]
  · rw [h.readSplit,atX,List.flatMap_append,List.flatMap_cons,List.append_assoc,
      List.drop_left,List.append_assoc,List.take_left]
  · rw [h.history,atX,List.flatMap_append,List.flatMap_cons,List.drop_left,List.take_left]
  · rw [h.order,atX,List.flatMap_append,List.flatMap_cons,List.drop_left,List.take_left]

/-- A verifier work check uses an ordinary ten-word input. The raw draw
starts with that digest and is read using the existing link sequence. -/
theorem work_record (s : Seed) (l r : Word) (bits n : Nat) :
    let k := DenseLinks.rootInput s l r
    let d := ordinary k
    let bs := DenseLinks.links DenseDispatch.concrete k n
    (Event.work s l r bits n).read ConcreteBlocks.transcript =
      [0] ++ List.ofFn s ++ [l,r,BitVec.ofNat 32 bits] ++ List.ofFn d ++
        VerifierReads.raw n bs.flatten ∧
    d = Statement.workSeed s l r ∧ bs.flatten.length = 8*n ∧
    (ordinaryLog k).length = 1 := by
  dsimp only
  rw [ConcreteBlocks.transcript_eq,ConcreteBlocks.ordinary_eq,DenseSixthBinding.flat,
    DenseSqueeze.sequence_length,ordinaryLog,ConcreteBlocks.timeline_length]
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [ConcreteBlocks.count,DenseLinks.rootInput,List.length_append,List.length_ofFn,
    List.length_cons,List.length_cons,List.length_nil]
  all_goals decide

theorem Inventory.work_at (h : Inventory v e reads actions q es fs)
    (pre post : List Event) (s : Seed) (l r : Word) (b n : Nat)
    (atX : es = pre ++ Event.work s l r b n :: post) :
    let p := (pre.flatMap Event.jobs).length
    let offset := (pre.flatMap (Event.read ConcreteBlocks.transcript)).length
    q.s.history.reverse[p]? = some ⟨List.ofFn s,l,r,b⟩ ∧
    (reads.drop offset).take (20+11*n) =
      [0] ++ List.ofFn s ++ [l,r,BitVec.ofNat 32 b] ++
        List.ofFn (ordinary (DenseLinks.rootInput s l r)) ++
        VerifierReads.raw n (DenseLinks.links DenseDispatch.concrete
          (DenseLinks.rootInput s l r) n).flatten := by
  dsimp only
  constructor
  · rw [h.history,atX,List.flatMap_append,List.flatMap_cons,
      List.getElem?_append_right (le_refl _),Nat.sub_self]
    all_goals rfl
  · have eq := (h.occurrence pre post _ atX).2.1
    rw [work_size] at eq
    exact eq.trans (work_record s l r b n).1

variable {st ev : List NC4.Sparse.Byte} {js : List DenseWorkers.Job}

/-- Association with submitted jobs uses the plan check, by occurrence.
No assertion about worker issues follows from the action parser alone. -/
theorem Inventory.worker (h : Inventory v e reads actions q es fs)
    (inputs : DenseWorkers.inputs q.s st ev = some js)
    (pre post : List Event) (s : Seed) (l r : Word) (b n : Nat)
    (atX : es = pre ++ Event.work s l r b n :: post) :
    ∃ j, js[(pre.flatMap Event.jobs).length]? = some j ∧
      j.key = ⟨List.ofFn s,l,r,b⟩ ∧ j.seed.get = s.get ∧
      j.digest = List.ofFn (ordinary (DenseLinks.rootInput s l r)) ∧
      some (DenseWinners.winner j) ∈ j.passing := by
  have pos := (h.work_at pre post s l r b n atX).1
  rw [← (DenseWorkers.inputs_index inputs).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at pos
  obtain ⟨j,hit,key⟩ := pos
  obtain ⟨pass,digest,seed⟩ := DenseWinners.passing inputs hit
  have eq : j.seed.get = s.get := by
    rw [seed,key]
    exact GkrReads.seed_get _
  refine ⟨j,hit,key,eq,?_,pass⟩
  rw [digest,ConcreteBlocks.ordinary_eq]
  simp only [Statement.workSeed,DenseLinks.rootInput,key,eq]

/-! EOF is checked separately from the replay. -/

structure Complete (v : View) (e reads actions : Words) (q : Fold)
    (es : List Event) (fs : List Frame) : Prop extends Inventory v e reads actions q es fs where
  endActions : q.s.c.actions = []
  endReads : q.s.c.reads = []
  actionWire : actions = wire fs
  readWire : reads = es.flatMap (Event.read ConcreteBlocks.transcript)
  actionLength : actions.length = 18509
  readLength : reads.length = 2227
  allFrames : parse 747 actions = some (fs,[])
  allRows : decode 747 actions = some (es.flatMap Event.rows,[])

theorem complete (ok : DenseWhir.replay v e ref tape calls reads actions = some q)
    (done : DenseWhir.finished q.s = true) : ∃ es fs, Complete v e reads actions q es fs := by
  obtain ⟨es,fs,h⟩ := inventory ok
  simp only [DenseWhir.finished,Bool.and_eq_true,List.isEmpty_iff] at done
  have ra := done.1.1.2
  have rr := done.1.1.1.2
  have a := h.actionSplit
  have r := h.readSplit
  rw [ra,List.append_nil] at a
  rw [rr,List.append_nil] at r
  exact ⟨es,fs,h,ra,rr,a,r,h.exhaustion.1.mpr ra,h.exhaustion.2.mpr rr,
    by rw [h.parsed,ra],by rw [h.compressed,ra]⟩

theorem accepted (ok : DenseWhir.accepted v e ref tape calls reads actions st ev = true) :
    ∃ q es fs, DenseWhir.replay v e ref tape calls reads actions = some q ∧
      Complete v e reads actions q es fs := by
  unfold DenseWhir.accepted at ok
  split at ok
  · contradiction
  · rename_i y run
    obtain ⟨es,fs,h⟩ := complete run (Bool.and_eq_true_iff.mp ok).1
    exact ⟨y,es,fs,run,h⟩

theorem registered {owner : Words} {sm em : List NC4.Sparse.Byte}
    (ok : DenseWhir.registered owner e ref tape calls reads actions sm em st ev = true) :
    ∃ v q es fs, owner = Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.image v ∧
      DenseWhir.replay v e ref tape calls reads actions = some q ∧
      Complete v e reads actions q es fs := by
  obtain ⟨a,_,ownerEq,_,_,_,_,check⟩ := DenseWhir.from_owner ok
  obtain ⟨y,es,fs,run,h⟩ := accepted check
  exact ⟨a,y,es,fs,ownerEq,run,h⟩


/-! The first query, its correction and the next commitment. Offsets are
derived from the call schedule, without searching for a key or digest. -/

theorem window_size :
    ((plan.take 373).flatMap Slot.marks).length = 711 ∧
    ((plan.take 373).map Slot.ticks).sum = 56 ∧
    ((plan.take 373).flatMap Slot.jobs).length = 4 ∧
    plan.drop 373 = .work 21 31 :: .fresh :: .commit 18 false 0 ::
      .work 19 1 :: plan.drop 377 := by decide +kernel

private theorem split_work {b n : Nat} (h : es.map Event.slot = .work b n :: ks) :
    ∃ s l r tail, es = Event.work s l r b n :: tail ∧ tail.map Event.slot = ks := by
  cases es with
  | nil => cases h
  | cons x tail =>
    rw [List.map_cons] at h
    obtain ⟨a,z⟩ := List.cons.inj h
    cases x with
    | work s l r bits blocks =>
      rw [Event.slot] at a
      obtain ⟨rfl,rfl⟩ := Slot.work.inj a
      exact ⟨s,l,r,tail,rfl,z⟩
    | commit => cases a
    | fresh => cases a

private theorem split_fresh (h : es.map Event.slot = .fresh :: ks) :
    ∃ s tail, es = Event.fresh s :: tail ∧ tail.map Event.slot = ks := by
  cases es with
  | nil => cases h
  | cons x tail =>
    rw [List.map_cons] at h
    obtain ⟨a,z⟩ := List.cons.inj h
    cases x with
    | fresh s => exact ⟨s,tail,rfl,z⟩
    | commit => cases a
    | work => cases a

private theorem split_commit {k n : Nat} {d : Bool}
    (h : es.map Event.slot = .commit k d n :: ks) :
    ∃ s data tail, es = Event.commit s data d n :: tail ∧
      data.length = k ∧ tail.map Event.slot = ks := by
  cases es with
  | nil => cases h
  | cons x tail =>
    rw [List.map_cons] at h
    obtain ⟨a,z⟩ := List.cons.inj h
    cases x with
    | commit s data flag blocks =>
      rw [Event.slot] at a
      obtain ⟨len,rfl,rfl⟩ := Slot.commit.inj a
      exact ⟨s,data,tail,rfl,len,z⟩
    | work => cases a
    | fresh => cases a

private theorem after_prefix {a b : Seed} {pre post : List Event}
    (path : Follows Blake.hashes a (pre ++ post) b) :
    ∃ c, Follows Blake.hashes c post b := by
  induction pre generalizing a with
  | nil => exact ⟨a,path⟩
  | cons x pre ih =>
    rw [List.cons_append,Follows] at path
    exact ih path.2

theorem Inventory.bridge (h : Inventory v e reads actions q es fs) :
    ∃ s l r data lo hi,
      let d := Statement.workSeed s l r
      let a := (Gkr.draw Blake.hashes d 31).2
      let z := ConcreteBlocks.ordinary (List.ofFn a)
      let u := ConcreteBlocks.seeded z data
      data.length = 18 ∧
      (fs.drop 711).take 2 =
        [⟨2,88,a.get,List.ofFn z⟩,⟨0,89,z.get,data⟩] ∧
      (q.s.history.reverse.drop 4).take 2 =
        [⟨List.ofFn s,l,r,21⟩,⟨List.ofFn u,lo,hi,19⟩] ∧
      (DenseLinks.links DenseDispatch.concrete (DenseLinks.rootInput s l r) 31).flatten =
        (Gkr.draw Blake.hashes d 31).1 ∧
      (Gkr.draw Blake.hashes d 31).1.length = 248 := by
  let pre := es.take 373
  have before : pre.map Event.slot = plan.take 373 := by
    change (es.take 373).map Event.slot = _
    rw [List.map_take,h.schedule]
  have rest : (es.drop 373).map Event.slot =
      .work 21 31 :: .fresh :: .commit 18 false 0 :: .work 19 1 :: plan.drop 377 := by
    rw [List.map_drop,h.schedule,window_size.2.2.2]
  obtain ⟨s,l,r,t₁,h₁,m₁⟩ := split_work rest
  obtain ⟨a,t₂,h₂,m₂⟩ := split_fresh m₁
  obtain ⟨z,data,t₃,h₃,len,m₃⟩ := split_commit m₂
  obtain ⟨u,lo,hi,t₄,h₄,_⟩ := split_work m₃
  have cut : es = pre ++ (Event.work s l r 21 31 :: Event.fresh a ::
      Event.commit z data false 0 :: Event.work u lo hi 19 1 :: t₄) := by
    have eq : es = pre ++ es.drop 373 := (List.take_append_drop 373 es).symm
    rw [h₁,h₂,h₃,h₄] at eq
    exact eq
  have c := h.chain
  rw [ConcreteBlocks.transcript_eq,cut] at c
  obtain ⟨_,path⟩ := after_prefix c
  simp only [Follows,Event.input,Event.next,Event.answer] at path
  obtain ⟨_,ha,hz,hu,_⟩ := path
  have step : ticks pre = 56 := by rw [ticks,before,window_size.2.1]
  have nf : (stamp Blake.hashes 0 pre).length = 711 := by
    rw [← List.length_map (f := Frame.mark),stamp_marks,before,window_size.1]
  have nj : (pre.flatMap Event.jobs).length = 4 := by
    rw [← List.length_map (f := DenseWhir.Work.bits),job_bits,before,window_size.2.2.1]
  refine ⟨s,l,r,data,lo,hi,len,?_,?_,DenseSixthBinding.flat s l r 31,
    DenseSqueeze.sequence_length Blake.hashes _ 31⟩
  · rw [h.frames,ConcreteBlocks.transcript_eq,cut,stamp_append,Nat.zero_add,step,
      List.drop_left' nf,ConcreteBlocks.ordinary_eq,hz,ha]
    all_goals rfl
  · rw [h.history,cut,List.flatMap_append,List.drop_left' nj,
      ConcreteBlocks.seeded_eq,ConcreteBlocks.ordinary_eq,hu,hz,ha]
    all_goals rfl

#print axioms key_at
#print axioms take_wire
#print axioms parse_wire
#print axioms row_count
#print axioms lengths
#print axioms executed
#print axioms row_at
#print axioms follow_append
#print axioms stamp_append
#print axioms wire_append
#print axioms commit_wire
#print axioms fresh_wire
#print axioms stamp_marks
#print axioms seed_rows
#print axioms frame_rows
#print axioms stamp_rows
#print axioms seeded_result
#print axioms direct_result
#print axioms fresh_result
#print axioms raw_log
#print axioms emit_one
#print axioms emitter
#print axioms raw_size
#print axioms work_size
#print axioms read_size
#print axioms job_bits
#print axioms span_append
#print axioms join
#print axioms one
#print axioms skip_tail
#print axioms commitment
#print axioms work
#print axioms fresh
#print axioms quadratic
#print axioms folds
#print axioms openings
#print axioms update
#print axioms finish
#print axioms round
#print axioms rounds
#print axioms gstep_wire
#print axioms gkr
#print axioms front_events
#print axioms front
#print axioms replay
#print axioms stages
#print axioms counts
#print axioms clocks
#print axioms fits
#print axioms inventory
#print axioms Inventory.residual
#print axioms Inventory.exhaustion
#print axioms Inventory.occurrence
#print axioms work_record
#print axioms Inventory.work_at
#print axioms Inventory.worker
#print axioms complete
#print axioms accepted
#print axioms registered
#print axioms window_size
#print axioms split_work
#print axioms split_fresh
#print axioms split_commit
#print axioms after_prefix
#print axioms Inventory.bridge

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteActions
