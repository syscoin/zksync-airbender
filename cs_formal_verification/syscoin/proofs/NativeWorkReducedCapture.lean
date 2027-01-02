import NativeWorkReducedBank
import NativeWorkReducedRecorded
import NativeWorkReleaseStream
import NativeWorkSuffixWire
import NativeWorkEventWire

/-!
F9PC version 1. Parent capture at the fresh CPU bridge.
Lean pin 63427950951f35c9aa767a3279ddae7624a60961.
Rust reference 41ea51f40e3505fc4486d860fb40a7aec4a5c8bc.

The separate cfg(test) exporter in prover_pipeline observes the producer
after set_recursion_chain, before fsv_input. Its second source is the
ordered work_dispatch evidence returned by prove_words_with_registrations.
No accepted standalone replay is an argument to load or to recover.

All lengths inside packets are LE32 word counts. The first two words
are the LE64 file size in bytes, including the size itself. Every field
carries a domain and a zero-based index, even in repeated calls. Start
and event payloads use the existing Rust encoders without renumbering.
The observations and JSON sidecars are separate from this wire.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 450000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture

open NativeChain
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf words_bytes bytes_words)
open V33.Guest (Buf)
open RetainedEpilogue (atWord)
open Ledger.NativeAdaptiveOracle.WorkStops
open CPU.Bridge.Sequence
open DispatchExit (Entry)
open Recorded (Item)
open OpeningTrace (Frame)

def magic : Word := 0x43503946
def eof : Word := 0x31444e45

def declared (raw : Buf) : Option Nat :=
  match wordsOf (raw.take 8) with
  | some [l,h] => some (SuffixWire.nonce l h).toNat
  | _ => none

def envelope (raw : Buf) : Prop :=
  8 ≤ raw.length ∧ declared raw = some raw.length

instance envelopeDec (raw : Buf) : Decidable (envelope raw) := by
  unfold envelope
  infer_instance

theorem no_extension {b c : Buf} (first : envelope b) (longer : envelope (b ++ c)) :
    c = [] := by
  have same : declared (b ++ c) = declared b := by
    unfold declared
    rw [List.take_append_of_le_length first.1]
  have eq := Option.some.inj (first.2.symm.trans (same.symm.trans longer.2))
  rw [List.length_append] at eq
  exact List.length_eq_zero_iff.mp (by omega)

/-! The grammar consumes a prefix and returns the actual residue. -/

def field (t : Word) (i : Nat) (xs rest : Words) : Words :=
  t :: w32 i :: w32 xs.length :: (xs ++ rest)

def grab (t : Word) (i : Nat) : Words → Option (Words × Words)
  | tag :: idx :: len :: more =>
    if tag = t ∧ idx.toNat = i ∧ (more.take len.toNat).length = len.toNat then
      some (more.take len.toNat,more.drop len.toNat)
    else none
  | _ => none

variable {t : Word} {i : Nat} {ws xs rest : Words}

theorem grab_exact (ok : grab t i ws = some (xs,rest)) :
    ws = field t i xs rest ∧ i < 2^32 ∧ xs.length < 2^32 := by
  unfold grab at ok
  split at ok
  · rename_i tag idx len more
    split at ok
    · rename_i test
      obtain ⟨tagEq,index,size⟩ := test
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      refine ⟨?_,by rw [← index]; exact idx.isLt,by rw [size]; exact len.isLt⟩
      rw [field,tagEq,← index,size,List.take_append_drop]
      simp [w32]
    · contradiction
  · contradiction

theorem grab_field (small : i < 2^32) (short : xs.length < 2^32) :
    grab t i (field t i xs rest) = some (xs,rest) := by
  have pos : (w32 i).toNat = i := by
    rw [w32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have width : (w32 xs.length).toNat = xs.length := by
    rw [w32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt short]
  simp [field,grab,pos,width]

theorem wrong_position {tag idx n : Word}
    (bad : tag ≠ t ∨ idx.toNat ≠ i) :
    grab t i (tag :: idx :: n :: ws) = none := by
  rw [grab]
  split
  · rename_i pass
    exact (bad.elim (fun h => h pass.1) (fun h => h pass.2.1)).elim
  · rfl

theorem short_field {tag idx n : Word} (bad : ws.length < n.toNat) :
    grab t i (tag :: idx :: n :: ws) = none := by
  rw [grab]
  split
  · rename_i pass
    have eq : (ws.take n.toNat).length = n.toNat := pass.2.2
    rw [List.length_take] at eq
    omega
  · rfl

/-- One ordinal includes the corresponding owner and frame. The wire
keeps the owner's actual ID independently of this ordinal. -/
structure Program where
  metadata : Words
  image : Words
  text : Words
  nd : Words
  caps : Words
  regs : Words
  frame : Words
  owner : Words
  deriving DecidableEq

def Program.put (i : Nat) (p : Program) (tail : Words) :=
  field 10 i p.metadata <| field 11 i p.image <| field 12 i p.text <|
    field 13 i p.nd <| field 14 i p.caps <| field 15 i p.regs <|
    field 16 i p.frame <| field 17 i p.owner tail

def program (i : Nat) (input : Words) : Option (Program × Words) := do
  let (m,w) ← grab 10 i input
  let (a,w) ← grab 11 i w
  let (b,w) ← grab 12 i w
  let (d,w) ← grab 13 i w
  let (c,w) ← grab 14 i w
  let (r,w) ← grab 15 i w
  let (f,w) ← grab 16 i w
  let (o,w) ← grab 17 i w
  return (⟨m,a,b,d,c,r,f,o⟩,w)

theorem program_exact {p : Program} (ok : program i ws = some (p,rest)) :
    ws = Program.put i p rest := by
  unfold program at ok
  obtain ⟨⟨m,w1⟩,h1,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,w2⟩,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,w3⟩,h3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d,w4⟩,h4,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c,w5⟩,h5,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨r,w6⟩,h6,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨f,w7⟩,h7,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨o,w8⟩,h8,last⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  simp only [Program.put,(grab_exact h1).1,(grab_exact h2).1,(grab_exact h3).1,(grab_exact h4).1,
      (grab_exact h5).1,(grab_exact h6).1,(grab_exact h7).1,(grab_exact h8).1]

variable {α : Type}

def many (get : Nat → Words → Option (α × Words)) :
    Nat → Nat → Words → Option (List α × Words)
  | 0, _, w => some ([],w)
  | n+1, j, w => do
    let (a,w) ← get j w
    let (tail,w) ← many get n (j+1) w
    return (a :: tail,w)

def series (put : Nat → α → Words → Words) : Nat → List α → Words → Words
  | _, [], w => w
  | j, a :: tail, w => put j a (series put (j+1) tail w)

theorem many_exact {get : Nat → Words → Option (α × Words)}
    {put : Nat → α → Words → Words}
    (spec : ∀ {j w a z}, get j w = some (a,z) → w = put j a z)
    {n : Nat} {items : List α} (ok : many get n i ws = some (items,rest)) :
    items.length = n ∧ ws = series put i items rest := by
  induction n generalizing i ws items with
  | zero =>
    rw [many] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [many] at ok
    obtain ⟨⟨a,w⟩,got,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨tail,z⟩,read,ret⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ret)
    obtain ⟨len,data⟩ := ih read
    exact ⟨by rw [List.length_cons,len],(spec got).trans (congrArg (put i a) data)⟩

structure File where
  batchLo : Word
  batchHi : Word
  upper : Word
  eventCount : Word
  programs : List Program
  launches : List Words
  starts : Words
  events : Words
  producer : Words
  cuts : Words
  deriving DecidableEq

def File.body (f : File) : Words :=
  magic :: 1 :: f.batchLo :: f.batchHi :: f.upper :: w32 f.programs.length ::
    w32 f.launches.length :: f.eventCount ::
    series Program.put 0 f.programs (series (field 20) 0 f.launches (
      field 30 0 f.starts (field 31 0 f.events (
        field 32 1 f.producer (field 33 1 f.cuts [eof])))))

def parseBody : Words → Option File
  | m :: v :: l :: h :: u :: c :: n :: e :: tail => do
    if m = magic ∧ v = 1 then
      let (ps,w) ← many program c.toNat 0 tail
      let (ls,w) ← many (grab 20) n.toNat 0 w
      let (st,w) ← grab 30 0 w
      let (ev,w) ← grab 31 0 w
      let (pr,w) ← grab 32 1 w
      let (cs,w) ← grab 33 1 w
      if w = [eof] then some ⟨l,h,u,e,ps,ls,st,ev,pr,cs⟩ else none
    else none
  | _ => none

variable {f : File} {raw : Buf}

theorem body_exact (ok : parseBody ws = some f) :
    ws = f.body ∧ f.programs.length < 2^32 ∧ f.launches.length < 2^32 := by
  unfold parseBody at ok
  split at ok
  · rename_i m v l h u c n e tail
    split at ok
    · rename_i headOK
      obtain ⟨⟨ps,w1⟩,hp,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨ls,w2⟩,hl,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨st,w3⟩,hs,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨ev,w4⟩,he,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨pr,w5⟩,hr,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨cs,w6⟩,hc,last⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at last
      split at last
      · rename_i endOK
        cases Option.some.inj last
        have a := many_exact (get := program) (put := Program.put) (fun got => program_exact got) hp
        have b := many_exact (get := grab 20) (put := field 20) (fun got => (grab_exact got).1) hl
        refine ⟨?_,show ps.length < 2^32 by rw [a.1]; exact c.isLt,
          show ls.length < 2^32 by rw [b.1]; exact n.isLt⟩
        have countP : w32 ps.length = c := by rw [a.1]; simp [w32]
        have countL : w32 ls.length = n := by rw [b.1]; simp [w32]
        simp only [File.body,headOK.1,headOK.2,countP,countL,a.2,b.2,(grab_exact hs).1,
          (grab_exact he).1,(grab_exact hr).1,(grab_exact hc).1,endOK]
      · contradiction
    · contradiction
  · contradiction

def load (raw : Buf) : Option File := do
  if envelope raw then
    let w ← ReleaseStream.le32 (raw.drop 8)
    parseBody w
  else none

theorem loaded (ok : load raw = some f) :
    envelope raw ∧ raw = raw.take 8 ++ bytesOf f.body ∧
    parseBody f.body = some f ∧ f.programs.length < 2^32 ∧ f.launches.length < 2^32 := by
  unfold load at ok
  split at ok
  · rename_i size
    obtain ⟨w,read,body⟩ := Option.bind_eq_some_iff.mp ok
    rw [ReleaseStream.le32_eq] at read
    obtain ⟨eq,bounds⟩ := body_exact body
    rw [eq] at read body
    exact ⟨size,by rw [bytes_words read,List.take_append_drop],body,bounds⟩
  · contradiction

theorem unique_body {g : File} (left : load raw = some f)
    {other : Buf} (right : load other = some g) (eq : f.body = g.body) : f = g := by
  have h := (loaded left).2.2.1
  rw [eq] at h
  exact Option.some.inj (h.symm.trans (loaded right).2.2.1)

theorem missing_file : load [] = none := by decide +kernel

theorem trailing {tail : Buf} (ok : load raw = some f) (extra : tail ≠ []) :
    load (raw ++ tail) = none := by
  cases read : load (raw ++ tail) with
  | none => rfl
  | some g => exact (extra (no_extension (loaded ok).1 (loaded read).1)).elim

theorem truncated {tail : Buf} (ok : load (raw ++ tail) = some f) (lost : tail ≠ []) :
    load raw = none := by
  cases read : load raw with
  | none => rfl
  | some g => exact (lost (no_extension (loaded read).1 (loaded ok).1)).elim

/-! Projection. The raw header follows two binary-handle words and the
snapshot ID. The independent memory-program projection uses the role
and program fields, even when the reference field is absent. -/

def pair64 (l h : Word) : BitVec 64 := (SuffixWire.nonce l h).toBitVec

def File.batch (f : File) := pair64 f.batchLo f.batchHi
def Program.binary (p : Program) := pair64 (atWord p.metadata 0) (atWord p.metadata 1)
def Program.ownerId (p : Program) := (atWord p.metadata 2).toNat
def Program.bytes (p : Program) : Buffers :=
  ⟨bytesOf (p.metadata.drop 3),SuffixWire.toArray (bytesOf p.image),
    SuffixWire.toArray (bytesOf p.text),bytesOf p.nd,bytesOf p.caps,bytesOf p.regs⟩

def Program.entry (p : Program) : Entry :=
  ⟨⟨p.metadata.drop 3,SuffixWire.toArray (bytesOf p.image),
    SuffixWire.toArray (bytesOf p.text),bytesOf p.nd⟩,⟨p.caps,p.regs⟩⟩

def Program.snapshot (p : Program) := (p.ownerId,bytesOf p.owner)
def Program.launch (p : Program) := bytesOf p.frame

def refAt (l : Words) : Option Nat :=
  if atWord l 2 = 1 then some (atWord l 3).toNat else none

def memoryAt (l : Words) : Option Nat :=
  if atWord l 0 = 0 then some (atWord l 1).toNat else none

def File.frames (f : File) := f.programs.map Program.launch

def File.archive (f : File) : Archive :=
  ⟨f.batch,f.programs.map Program.entry,f.programs.map Program.binary,
    f.upper.toNat,f.programs.map Program.snapshot,f.launches.map refAt,
    f.launches.map memoryAt,bytesOf f.starts,bytesOf f.events⟩

theorem pair64_words (l h : Word) : wide (pair64 l h).toNat = [l,h] := by
  have parts := (SuffixWire.nonce_iff l h (SuffixWire.nonce l h)).mp rfl
  change [BitVec.ofNat 32 (SuffixWire.nonce l h).toNat,
    BitVec.ofNat 32 ((SuffixWire.nonce l h).toNat / 2^32)] = [l,h]
  rw [parts.1,parts.2]

theorem entry_bytes (p : Program) :
    decodeCall p.bytes = some p.entry ∧
    ArchiveReader.bytes p.entry.input.bin = bytesOf p.image ∧
    ArchiveReader.bytes p.entry.input.text = bytesOf p.text := by
  refine ⟨?_,SuffixWire.bytes_toArray _,SuffixWire.bytes_toArray _⟩
  unfold decodeCall
  refine Option.bind_eq_some_iff.mpr ⟨p.metadata.drop 3,?_,?_⟩
  · rw [ReleaseStream.le32_eq]
    exact words_bytes _
  refine Option.bind_eq_some_iff.mpr ⟨p.caps,?_,?_⟩
  · rw [ReleaseStream.le32_eq]
    exact words_bytes _
  refine Option.bind_eq_some_iff.mpr ⟨p.regs,?_,rfl⟩
  rw [ReleaseStream.le32_eq]
  exact words_bytes _

theorem entry_list (ps : List Program) :
    decodeCalls (ps.map Program.bytes) = some (ps.map Program.entry) := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change decodeCalls (p.bytes :: tail.map Program.bytes) = _
    rw [decodeCalls]
    refine Option.bind_eq_some_iff.mpr ⟨p.entry,(entry_bytes p).1,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,ih,rfl⟩

theorem at_program {e : Entry} (loc : f.archive.calls[i]? = some e) :
    ∃ p, f.programs[i]? = some p ∧ e = p.entry ∧
      f.archive.handles[i]? = some p.binary ∧
      f.archive.snapshots[i]? = some (p.ownerId,bytesOf p.owner) ∧
      f.frames[i]? = some (bytesOf p.frame) := by
  change (f.programs.map Program.entry)[i]? = some e at loc
  rw [List.getElem?_map] at loc
  cases atI : f.programs[i]? with
  | none => rw [atI] at loc; contradiction
  | some p =>
    rw [atI,Option.map_some,Option.some.injEq] at loc
    subst e
    exact ⟨p,rfl,rfl,by simp [File.archive,atI],
      by simp [File.archive,Program.snapshot,atI],by simp [File.frames,Program.launch,atI]⟩

/-! Validation before replay. Use the original global event numbering. -/

def Program.ok (batch : BitVec 64) (i : Nat) (p : Program) : Bool :=
  let tag : Word := if i = 0 then 0 else if i = 1 then 1 else 2
  decide (p.metadata.length = 11 ∧ p.ownerId = i ∧ headerOK batch tag p.entry ∧
    p.caps ≠ [] ∧ p.regs.length = 99 ∧ p.frame.take 2 = wide batch.toNat ∧
    p.frame.length = (if i = 0 then 10 else 14) ∧
    p.owner.take 8 = [0x43393046] ++ wide batch.toNat ++ wide p.binary.toNat ++
      [if i < 2 then 0 else 1,1,0])

/-- At widths up through 16 the report has a single serial lane, even
when the start carries a larger worker pool (transcript/src/pow.rs). -/
def launchOK (n : Nat) (es : List Observed.Event) (l : Words)
    (r : Observed.StartRow) : Bool :=
  match l, r.report with
  | [role,prog,flag,id,family,key,seq,bits,lane], some j =>
    match es[j]? with
    | some (.search _ b ns ps nonce) =>
      decide (prog.toNat < n ∧ bits.toNat = r.bits ∧ b = r.bits ∧
        ns.length = (if b ≤ 16 then 1 else r.cores) ∧ ps.length = ns.length ∧
        lane.toNat = (nonce.toNat / 65536) % ns.length ∧
        ps[lane.toNat]? = some (some nonce.toNat) ∧
        ((role = 0 ∧ flag = 1 ∧ id = prog ∧ family = 0 ∧ key = 0 ∧ seq = 0 ∧ bits = 19) ∨
          ((role = 1 ∨ role = 2) ∧ flag = 0 ∧ id = 0 ∧
            (family = 1 ∨ (family = 2 ∧ key = 255) ∨ family = 3))))
    | _ => false
  | _,_ => false

def checkedRows (f : File) : Bool :=
  match EventWire.checkPair (bytesOf f.starts) (bytesOf f.events) with
  | none => false
  | some (rs,es) =>
    decide (es.length = f.eventCount.toNat ∧ f.launches.length = rs.length) &&
      (f.launches.zip rs).all (fun z => launchOK f.programs.length es z.1 z.2)

theorem rows_exact (ok : checkedRows f = true) :
    ∃ rs es, EventWire.checkPair f.archive.starts f.archive.events = some (rs,es) ∧
      EventWire.counted f.eventCount.toNat f.archive.events = some es ∧
      StartWire.inventory es.length f.archive.starts = some rs ∧
      f.launches.length = rs.length ∧
      ∀ z ∈ f.launches.zip rs, launchOK f.programs.length es z.1 z.2 = true := by
  obtain ⟨rs,es,pair⟩ : ∃ rs es, EventWire.checkPair (bytesOf f.starts)
      (bytesOf f.events) = some (rs,es) := by
    cases pair : EventWire.checkPair (bytesOf f.starts) (bytesOf f.events) with
    | none => simp [checkedRows,pair] at ok
    | some value =>
      obtain ⟨rs,es⟩ := value
      exact ⟨rs,es,rfl⟩
  simp only [checkedRows,pair] at ok
  obtain ⟨widths,each⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨events,starts⟩ := of_decide_eq_true widths
  exact ⟨rs,es,pair,EventWire.counted_iff.mpr
    ⟨(EventWire.checkPair_iff.mp pair).1,events⟩,
    (EventWire.paired pair).1,starts,List.all_eq_true.mp each⟩

/-! Producer boundaries. The separate cut stream has 11 count words,
one per Rust region, each immediately followed by its component lengths.
Use the registered owner for the six active counts. The other five bins
must be empty on this reader. No proof or supplied offset chooses a cut. -/

abbrev Group := List Words

structure Layout where
  add : Group
  jump : Group
  shift : Group
  mem : Group
  it : Group
  blake : Group
  deriving DecidableEq

def spanWords (g : Group) : Words := w32 g.length :: g.map (fun x => w32 x.length)

def Layout.cuts (z : Layout) : Words :=
  spanWords z.add ++ spanWords z.jump ++ spanWords z.shift ++ spanWords z.mem ++
    spanWords z.it ++ spanWords z.blake ++ List.replicate 5 0

def Layout.lead (z : Layout) (s : Source) : Words :=
  s.key.words ++ OpeningTrace.block z.add ++ OpeningTrace.block z.jump ++
    OpeningTrace.block z.shift ++ OpeningTrace.block z.mem ++ [w32 z.it.length]

def Layout.suffix (z : Layout) (s : Source) : Words :=
  OpeningTrace.block z.blake ++ (trailer s).source

def Layout.stream (z : Layout) (s : Source) : Words :=
  z.lead s ++ (z.it.flatten ++ z.suffix s)

def cutPieces : Words → Words → Option (Group × Words)
  | [], data => some ([],data)
  | len :: tail, data => do
    let head := data.take len.toNat
    if 0 < len.toNat ∧ head.length = len.toNat then
      let (ps,rest) ← cutPieces tail (data.drop len.toNat)
      return (head :: ps,rest)
    else none

theorem pieces_exact {g : Group} {lens : Words}
    (ok : cutPieces lens ws = some (g,rest)) :
    lens.length = g.length ∧ ws = g.flatten ++ rest ∧
    lens = g.map (fun x => w32 x.length) ∧
    ∀ x ∈ g, 0 < x.length ∧ x.length < 2^32 := by
  induction lens generalizing ws g with
  | nil =>
    rw [cutPieces] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨rfl,rfl,rfl,by simp⟩
  | cons len tail ih =>
    rw [cutPieces] at ok
    split at ok
    · rename_i pass
      obtain ⟨⟨ps,last⟩,read,ret⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ret)
      obtain ⟨n,eq,m,all⟩ := ih read
      have size : (ws.take len.toNat).length = len.toNat := pass.2
      refine ⟨by rw [List.length_cons,List.length_cons,n],?_,?_,?_⟩
      · rw [List.flatten_cons,List.append_assoc,← eq,List.take_append_drop]
      · rw [List.map_cons,size,← m]
        simp [w32]
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | later
        · rw [size]
          exact ⟨pass.1,len.isLt⟩
        · exact all x later
    · contradiction

def cutGroup (n : Nat) : Words → Words → Option (Group × Words × Words)
  | k :: cs, count :: data => do
    if k.toNat = n ∧ count = k ∧ (cs.take n).length = n then
      let (ps,tail) ← cutPieces (cs.take n) data
      return (ps,cs.drop n,tail)
    else none
  | _,_ => none

theorem group_exact {n : Nat} {cs more : Words} {g : Group}
    (ok : cutGroup n cs ws = some (g,more,rest)) :
    g.length = n ∧ cs = spanWords g ++ more ∧ ws = OpeningTrace.block g ++ rest ∧
    ∀ x ∈ g, 0 < x.length ∧ x.length < 2^32 := by
  unfold cutGroup at ok
  split at ok
  · rename_i k sizes count data
    split at ok
    · rename_i pass
      obtain ⟨⟨ps,z⟩,read,last⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨eq,after⟩ := Prod.mk.inj (Option.some.inj last)
      obtain ⟨a,b⟩ := Prod.mk.inj after
      subst g more rest
      obtain ⟨num,source,lens,positive⟩ := pieces_exact read
      have len := num.symm.trans pass.2.2
      have tag : w32 ps.length = k := by rw [len,← pass.1]; simp [w32]
      refine ⟨len,?_,?_,positive⟩
      · rw [spanWords,tag,List.cons_append,← lens,List.take_append_drop]
      · change count :: data = (w32 ps.length :: ps.flatten) ++ z
        rw [List.cons_append,tag,pass.2.1,source]
    · contradiction
  · contradiction

def splitParent (o : Owner) (cs data : Words) : Option (Layout × Words × Words) := do
  let (a,c,w) ← cutGroup o.add.length cs data
  let (j,c,w) ← cutGroup o.jump.length c w
  let (t,c,w) ← cutGroup o.shift.length c w
  let (m,c,w) ← cutGroup o.mem.length c w
  let (u,c,w) ← cutGroup o.standalone.length c w
  let (d,c,w) ← cutGroup o.blake.length c w
  return (⟨a,j,t,m,u,d⟩,c,w)

variable {s : Source} {z : Layout}

structure Split (z : Layout) (o : Owner) (cs data lastC lastW : Words) : Prop where
  counts : z.add.length = o.add.length ∧ z.jump.length = o.jump.length ∧
    z.shift.length = o.shift.length ∧ z.mem.length = o.mem.length ∧
    z.it.length = o.standalone.length ∧ z.blake.length = o.blake.length
  sizes : cs = spanWords z.add ++ (spanWords z.jump ++ (spanWords z.shift ++
    (spanWords z.mem ++ (spanWords z.it ++ (spanWords z.blake ++ lastC)))))
  bytes : data = OpeningTrace.block z.add ++ (OpeningTrace.block z.jump ++
    (OpeningTrace.block z.shift ++ (OpeningTrace.block z.mem ++
      (OpeningTrace.block z.it ++ (OpeningTrace.block z.blake ++ lastW)))))
  it : ∀ x ∈ z.it, 0 < x.length ∧ x.length < 2^32

theorem split_exact {o : Owner} {cs data lastC lastW : Words}
    (ok : splitParent o cs data = some (z,lastC,lastW)) : Split z o cs data lastC lastW := by
  unfold splitParent at ok
  obtain ⟨⟨a,c1,w1⟩,r1,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨j,c2,w2⟩,r2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t,c3,w3⟩,r3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m,c4,w4⟩,r4,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u,c5,w5⟩,r5,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d,c6,w6⟩,r6,ret⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨eq,after⟩ := Prod.mk.inj (Option.some.inj ret)
  obtain ⟨ac,aw⟩ := Prod.mk.inj after
  subst z lastC lastW
  obtain ⟨n1,h1,b1,_⟩ := group_exact r1
  obtain ⟨n2,h2,b2,_⟩ := group_exact r2
  obtain ⟨n3,h3,b3,_⟩ := group_exact r3
  obtain ⟨n4,h4,b4,_⟩ := group_exact r4
  obtain ⟨n5,h5,b5,positive⟩ := group_exact r5
  obtain ⟨n6,h6,b6,_⟩ := group_exact r6
  refine ⟨⟨n1,n2,n3,n4,n5,n6⟩,?_,?_,positive⟩
  · simp only [h1,h2,h3,h4,h5,h6]
  · simp only [b1,b2,b3,b4,b5,b6]


def programsOK (f : File) :=
  f.programs.zipIdx.all (fun z => Program.ok f.batch z.2 z.1)

/-- No component replay, CPU frame, chosen slot, successful outcome or
externally supplied bank is used in this stage. -/
def recover (f : File) : Option (Source × Layout) := do
  if programsOK f && checkedRows f then
    let s ← prepare f.archive
    let w ← boundary s
    if w = f.producer then
      let (z,c,last) ← splitParent s.owner f.cuts (w.drop 653)
      if c = List.replicate 5 0 ∧ last = (trailer s).source then some (s,z)
      else none
    else none
  else none

structure Aligned (f : File) (s : Source) (z : Layout) : Prop where
  programs : programsOK f = true
  inventory : checkedRows f = true
  prep : Prepared f.archive s
  bank : boundary s = some f.producer
  parts : Split z s.owner f.cuts (f.producer.drop 653) (List.replicate 5 0) (trailer s).source
  link : s.bridge.input.tape = bytesOf f.producer
  lengths : f.cuts = z.cuts
  full : f.producer = z.stream s

theorem recovered (ok : recover f = some (s,z)) : Aligned f s z := by
  unfold recover at ok
  split at ok
  · rename_i pass
    obtain ⟨pr,inv⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨u,src,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,bd,more⟩ := Option.bind_eq_some_iff.mp more
    split at more
    · rename_i same
      subst w
      obtain ⟨⟨layout,c,last⟩,read,test⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at test
      split at test
      · rename_i finishOK
        obtain ⟨zero,tail⟩ := finishOK
        subst c last
        obtain ⟨es,ez⟩ := Prod.mk.inj (Option.some.inj test)
        subst s z
        have p := prepared src
        have b := bounded p bd
        have cuts := split_exact read
        refine ⟨pr,inv,p,bd,cuts,(bytes_words b.1).symm,?_,?_⟩
        · simpa only [Layout.cuts,List.append_assoc] using cuts.sizes
        · have head : f.producer.take 653 = u.key.words := by
            unfold boundary at bd
            obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp bd
            split at h
            · rename_i good
              rw [← Option.some.inj h]
              exact good.2.1
            · contradiction
          have all := (List.take_append_drop 653 f.producer).symm
          rw [head,cuts.bytes] at all
          simpa only [Layout.stream,Layout.lead,Layout.suffix,OpeningTrace.block,
            List.append_assoc,List.cons_append,List.nil_append,w32] using all
      · contradiction
    · contradiction
  · contradiction

private theorem indexed_program {ps : List Program} {p : Program}
    (atP : ps[i]? = some p) : (p,i) ∈ ps.zipIdx := by
  apply List.mem_of_getElem? (i := i)
  rw [List.getElem?_zipIdx,atP]
  simp

private theorem recorded_program {ps : List Program} {p : Program} {batch : BitVec 64}
    (ok : ps.zipIdx.all (fun z => Program.ok batch z.2 z.1) = true)
    (atP : ps[i]? = some p) : Program.ok batch i p = true := by
  have pass := List.all_eq_true.mp ok (p,i) (indexed_program atP)
  exact pass

private theorem owner_eq {batch : BitVec 64} {p : Program}
    (pass : Program.ok batch i p = true) : p.ownerId = i := by
  simp only [Program.ok,decide_eq_true_eq] at pass
  exact pass.2.1

theorem ordinal (a : Aligned f s z) {p : Program} (atP : f.programs[i]? = some p) :
    Program.ok f.batch i p = true ∧ p.ownerId = i ∧
    f.archive.calls[i]? = some p.entry ∧ f.archive.handles[i]? = some p.binary ∧
    f.archive.snapshots[i]? = some (i,bytesOf p.owner) ∧
    f.frames[i]? = some (bytesOf p.frame) := by
  have validP := recorded_program (batch := f.batch) a.programs atP
  have pos := owner_eq validP
  refine ⟨validP,pos,?_,?_,?_,?_⟩
  · simp only [File.archive,List.getElem?_map,atP,Option.map_some]
  · simp only [File.archive,List.getElem?_map,atP,Option.map_some]
  · simp only [File.archive,List.getElem?_map,atP,Option.map_some,Program.snapshot,pos]
  · simp only [File.frames,List.getElem?_map,atP,Option.map_some,Program.launch]

theorem host_pair (a : Aligned f s z) :
    ∃ p d, f.programs[1]? = some p ∧ f.programs[2]? = some d ∧
      p.entry = s.fromCall ∧ d.entry = s.bridge ∧
      p.binary = s.handle ∧ p.ownerId = 1 ∧ bytesOf p.owner = s.snapshot ∧
      p.caps = setup ∧ p.regs = s.owner.registers ∧ d.nd = f.producer ∧
      f.frames[1]? = some (bytesOf p.frame) ∧ f.frames[2]? = some (bytesOf d.frame) ∧
      DispatchExit.joined p.entry d.entry = true := by
  obtain ⟨p,hp,hc,handle,snap,hf⟩ := at_program (f := f) a.prep.fromHost
  obtain ⟨d,hd,dc,_,_,df⟩ := at_program (f := f) a.prep.toHost
  have reg := Prod.mk.inj (Option.some.inj (snap.symm.trans a.prep.ownerAt))
  obtain ⟨_,_,caps,regs,_⟩ := a.prep.binds
  have pair := (bounded a.prep a.bank).2.1
  have wire := a.link
  rw [hc] at caps regs
  rw [hc,dc] at pair
  rw [dc] at wire
  have eq : wordsOf (bytesOf d.nd) = wordsOf (bytesOf f.producer) := congrArg wordsOf wire
  rw [words_bytes,words_bytes,Option.some.injEq] at eq
  exact ⟨p,d,hp,hd,hc.symm,dc.symm,Option.some.inj (handle.symm.trans a.prep.binary),
    reg.1,reg.2,caps,regs,eq,hf,df,pair⟩

theorem launch_owner (a : Aligned f s z) :
    ∃ l, f.launches[f.archive.launch]? = some l ∧ refAt l = some 1 ∧
      memoryAt l = some 1 ∧ atWord l 0 = 0 ∧ (atWord l 1).toNat = 1 ∧
      atWord l 2 = 1 ∧ (atWord l 3).toNat = 1 := by
  have ref := a.prep.routes.2.2.2.2.2.2
  have role := a.prep.role
  change (f.launches.map refAt)[f.archive.launch]? = some (some 1) at ref
  change (f.launches.map memoryAt)[f.archive.launch]? = some (some 1) at role
  rw [List.getElem?_map] at ref role
  cases loc : f.launches[f.archive.launch]? with
  | none => rw [loc] at ref; contradiction
  | some l =>
    rw [loc,Option.map_some,Option.some.injEq] at ref role
    refine ⟨l,rfl,ref,role,?_⟩
    unfold memoryAt at role
    unfold refAt at ref
    split at role
    · rename_i r
      split at ref
      · rename_i flag
        exact ⟨r,Option.some.inj role,flag,Option.some.inj ref⟩
      · contradiction
    · contradiction

def Layout.first (z : Layout) : Group := z.add ++ z.jump ++ z.shift ++ z.mem
def Layout.ordered (z : Layout) : Group := z.first ++ z.it ++ z.blake
def Layout.beforeIT (z : Layout) (s : Source) (i : Nat) :=
  z.lead s ++ (z.it.take i).flatten
def Layout.afterIT (z : Layout) (s : Source) (i : Nat) :=
  (z.it.drop (i+1)).flatten ++ z.suffix s
def Layout.cursor (z : Layout) (s : Source) (i : Nat) :=
  (bytesOf (z.beforeIT s i)).length

private theorem concat (l r : Words) : bytesOf (l ++ r) = bytesOf l ++ bytesOf r :=
  List.flatMap_append

theorem it_slice (a : Aligned f s z) (hit : z.it[i]? = some xs) :
    z.ordered[s.owner.machines+i]? = some xs ∧
    s.bridge.input.tape = bytesOf (z.beforeIT s i) ++
      (bytesOf xs ++ bytesOf (z.afterIT s i)) ∧
    (s.bridge.input.tape.drop (z.cursor s i)).take (bytesOf xs).length = bytesOf xs ∧
    z.cursor s (i+1) = z.cursor s i + (bytesOf xs).length ∧
    0 < xs.length ∧ xs.length < 2^32 := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have decomp : z.it = z.it.take i ++ xs :: z.it.drop (i+1) := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have flat := congrArg List.flatten decomp
  rw [List.flatten_append,List.flatten_cons] at flat
  have cut : z.stream s = z.beforeIT s i ++ (xs ++ z.afterIT s i) := by
    rw [Layout.stream,flat]
    simp only [Layout.beforeIT,Layout.afterIT,List.append_assoc]
  have wire := a.link
  rw [a.full,cut,concat,concat xs] at wire
  have next : z.beforeIT s (i+1) = z.beforeIT s i ++ xs := by
    rw [Layout.beforeIT,Layout.beforeIT,List.take_add_one,hit,Option.toList_some,
      List.flatten_append,List.flatten_singleton,List.append_assoc]
  refine ⟨?_,wire,?_,?_,a.parts.it xs (List.mem_of_getElem? hit)⟩
  · obtain ⟨n1,n2,n3,n4,_⟩ := a.parts.counts
    have n : z.first.length = s.owner.machines := by
      simp only [Layout.first,Owner.machines,List.length_append,n1,n2,n3,n4]
    have bound : s.owner.machines+i < (z.first ++ z.it).length := by
      rw [List.length_append,n]
      omega
    rw [Layout.ordered,List.getElem?_append_left bound,
      List.getElem?_append_right (by omega),n,Nat.add_sub_cancel_left,hit]
  · rw [wire,Layout.cursor,List.drop_left,List.take_left]
  · rw [Layout.cursor,Layout.cursor,next,concat,List.length_append]


/-! Dispatch identity uses the real caller's independently supplied journal.
The two history frames come from the same file as the ND and owner. -/

theorem scheduled {C B K A : Type} {w : LogReadback.Context C B K A}
    (a : Aligned f s z) (h : associated w f.archive f.frames = true) :
    f.batch = w.bound.app.id ∧
    ∃ v u d tail, rowsOf w = v :: u :: d :: tail ∧
      v.task = .app ∧ u.task = .unrolled v.product.body ∧ d.task = .bridge u.product.body ∧
      f.frames[1]? = some (u.frame f.batch) ∧ f.frames[2]? = some (d.frame f.batch) ∧
      s.fromCall.input = DispatchRecord.row w.bound.app w.engine.fsv u ∧
      s.bridge.input = DispatchRecord.row w.bound.app w.engine.fsv d ∧
      f.producer = w.engine.fsv.input .bridge u.product.body := by
  obtain ⟨id,v,u,d,tail,order,app,prod,bridge,left,right,one,two,_,src⟩ := caller a.prep h
  have batch : f.batch = w.bound.app.id := id
  rw [a.link,words_bytes,Option.some.injEq] at src
  rw [← batch] at left right
  exact ⟨batch,v,u,d,tail,order,app,prod,bridge,left,right,one,two,src⟩

def fromReader (q : Readout) : Layout :=
  ⟨q.cuts.add,q.cuts.jump,q.cuts.shift,q.cuts.mem,q.cuts.it,q.cuts.blake⟩

theorem cursor_eq (q : Readout) (s : Source) (i : Nat) :
    (fromReader q).cursor s i = Recorded.cursor s.key (portion q) i := by
  simp only [Layout.cursor,Layout.beforeIT,Layout.lead,Recorded.cursor,Recorded.before,
    Recorded.lead,fromReader,Readout.cuts,portion,Recorded.portionOf,blocks,
    List.length_map,w32]

/-- This extra stage is available only if independent Part files exist.
Compare all groups, even inactive or repeated payloads. -/
def replay (raw : Buf) (parts : List Part) :
    Option (File × Source × List Item × Readout) := do
  let f ← load raw
  let (s,z) ← recover f
  let (_src,items,q) ← inspect f.archive parts
  if z = fromReader q then some (f,s,items,q) else none

variable {parts : List Part} {items : List Item} {q : Readout}

theorem same_source (a : recover f = some (s,z))
    {u : Source} (b : inspect f.archive parts = some (u,items,q)) : s = u := by
  unfold recover at a
  split at a
  · obtain ⟨t,prep,h⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨data,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨⟨y,c,w⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have ts := (Prod.mk.inj (Option.some.inj h)).1
        unfold inspect at b
        obtain ⟨v,src,h⟩ := Option.bind_eq_some_iff.mp b
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        have vu := (Prod.mk.inj (Option.some.inj h)).1
        exact ts.symm.trans ((Option.some.inj (prep.symm.trans src)).trans vu)
      · contradiction
    · contradiction
  · contradiction

theorem replayed (ok : replay raw parts = some (f,s,items,q)) :
    load raw = some f ∧ Aligned f s (fromReader q) ∧
    inspect f.archive parts = some (s,items,q) ∧ Report f.archive parts s items q := by
  unfold replay at ok
  obtain ⟨a,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨b,y⟩,recov,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u,us,r⟩,full,test⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at test
  split at test
  · rename_i eq
    have same := same_source recov full
    subst u y
    obtain ⟨first,other⟩ := Prod.mk.inj (Option.some.inj test)
    obtain ⟨second,after⟩ := Prod.mk.inj other
    obtain ⟨third,fourth⟩ := Prod.mk.inj after
    subst f s items q
    exact ⟨read,recovered recov,full,inspected full⟩
  · contradiction

theorem production (ok : replay raw parts = some (f,s,items,q))
    {g : Frame} (host : g.call = s.fromCall) :
    f.producer = framed g q ∧
    parse (Recorded.reader items) g f.producer = some q ∧
    Memory g q ∧ Continuation.AllMachines (Recorded.table items) g q ∧
    NC1.scan 4095 0 (q.cuts.bins.map Prod.snd) = some q.body.size ∧
    (∀ i, (fromReader q).cursor s i = LogReadback.offset g q i) := by
  obtain ⟨_,a,pass,_⟩ := replayed ok
  obtain ⟨tape,src,shape,read,mem,machines,count,offset,_⟩ := production_reader pass host
  rw [a.link,words_bytes,Option.some.injEq] at src
  rw [← src] at shape read
  exact ⟨shape,read,mem,machines,count,fun i => (cursor_eq q s i).trans (offset i)⟩

theorem component (ok : replay raw parts = some (f,s,items,q))
    {x : RetainedEpilogue.Counted.Call Piece} (hit : q.body.it[i]? = some x) :
    ∃ (b : Part) (u : Item) (v : Recorded.Checked), parts[i]? = some b ∧ b.seq = i ∧ b.files = u.files ∧
      b.evaluations = bytesOf u.slot.products ∧
      Recorded.ReadAt s.key items s.bridge.input.tape (portion q) i u x v ∧
      (fromReader q).ordered[s.owner.machines+i]? = some (LogReadback.payload x) ∧
      (s.bridge.input.tape.drop ((fromReader q).cursor s i)).take b.files.proof.length =
        b.files.proof ∧
      (CPU.indices q.cuts.bins)[s.owner.machines+i]? = some (.inits_and_teardowns,i) := by
  obtain ⟨_,a,_,report⟩ := replayed ok
  obtain ⟨b,u,v,atB,seq,files,ev,_,_,read,_,index,_⟩ := occurrence report hit
  have loc : (fromReader q).it[i]? = some (LogReadback.payload x) :=
    (LogReadback.table_at hit).2.1
  refine ⟨b,u,v,atB,seq,files,ev,read,(it_slice a loc).1,?_,index⟩
  rw [files,cursor_eq]
  exact read.atCursor

theorem no_parts (raw : Buf) : replay raw [] = none := by
  cases h : replay raw [] with
  | none => rfl
  | some result =>
    obtain ⟨a,u,us,r⟩ := result
    have pass := (replayed h).2.2.1
    rw [empty_parts] at pass
    contradiction

/-- The caller retains the original attempts, including absent captures
and failed processing. None of these outcomes authorizes a replacement. -/
structure Trial (T : Type) where
  original : T
  capture : Option Buf

inductive Outcome where
  | absent
  | malformed
  | inconsistent
  | aligned
  deriving DecidableEq

variable {T : Type}

def status (t : Trial T) : Outcome :=
  match t.capture with
  | none => .absent
  | some raw =>
    match load raw with
    | none => .malformed
    | some f => if (recover f).isSome then .aligned else .inconsistent

def retain (t : Trial T) := (t,status t)

theorem population (ts : List (Trial T)) (j : Nat) :
    (ts.map retain).map Prod.fst = ts ∧
    (ts.map retain).length = ts.length ∧
    (ts.map retain)[j]? = (ts[j]?).map retain := by
  refine ⟨?_,by rw [List.length_map],by rw [List.getElem?_map]⟩
  rw [List.map_map]
  change ts.map id = ts
  exact List.map_id ts

def readFile (path : System.FilePath) : IO (Option File) := do
  let raw ← IO.FS.readBinFile path
  return load (ArchiveReader.bytes raw)

def checkFile (path : System.FilePath) : IO (Option (Source × Layout)) := do
  let input ← readFile path
  return input.bind recover


/-! Wire controls shared with the Rust hermetic tests. They carry zero
calls and zero starts, so neither represents a production parent. -/

def emptyControl : Buf := bytesOf
  [92,0,0x43503946,1,0,0,0,0,0,0,
   30,0,0,31,0,0,32,1,0,33,1,0,0x31444e45]

def emptyFile : File := ⟨0,0,0,0,[],[],[],[],[],[]⟩

theorem empty_decodes : load emptyControl = some emptyFile := by decide +kernel

theorem empty_unattributed : recover emptyFile = none := by
  cases h : recover emptyFile with
  | none => rfl
  | some result =>
    obtain ⟨s,z⟩ := result
    have absent : emptyFile.archive.calls[1]? = none := rfl
    rw [(recovered h).prep.fromHost] at absent
    contradiction

theorem swapped_fields : load (bytesOf
    [92,0,0x43503946,1,0,0,0,0,0,0,
     31,0,0,30,0,0,32,1,0,33,1,0,0x31444e45]) = none := by decide +kernel

theorem duplicate_field : load (bytesOf
    [92,0,0x43503946,1,0,0,0,0,0,0,
     30,0,0,30,0,0,32,1,0,33,1,0,0x31444e45]) = none := by decide +kernel

theorem wrong_producer_index : load (bytesOf
    [92,0,0x43503946,1,0,0,0,0,0,0,
     30,0,0,31,0,0,32,2,0,33,1,0,0x31444e45]) = none := by decide +kernel

theorem resealed_extra : load (bytesOf
    [96,0,0x43503946,1,0,0,0,0,0,0,
     30,0,0,31,0,0,32,1,0,33,1,0,0x31444e45,0]) = none := by decide +kernel

theorem resealed_short : load (bytesOf
    [88,0,0x43503946,1,0,0,0,0,0,0,
     30,0,0,31,0,0,32,1,0,33,1,0]) = none := by decide +kernel

theorem cut_control :
    cutGroup 2 [2,2,1,0] [2,7,8,9,5] = some ([[7,8],[9]],[0],[5]) ∧
    cutGroup 2 [2,2,1,0] [2,7,8] = none ∧
    cutGroup 2 [2,2,1,0] [1,7,8,9,5] = none ∧
    cutGroup 2 [2,0,1,0] [2,7] = none := by decide +kernel


/-! End-to-end source guarantees. No checksum is used as an equality
witness. Re-encoding recovers the original bytes, including the length. -/

theorem size_bytes (h : envelope raw) : raw.take 8 = bytesOf (wide raw.length) := by
  have atSize := h.2
  unfold declared at atSize
  split at atSize
  · rename_i l hi pair
    have len := Option.some.inj atSize
    have id : wide (SuffixWire.nonce l hi).toNat = [l,hi] := pair64_words l hi
    rw [← len,id]
    exact (bytes_words pair).symm
  · contradiction

theorem wire_exact (ok : load raw = some f) :
    raw = bytesOf (wide raw.length ++ f.body) := by
  obtain ⟨frame,eq,_⟩ := loaded ok
  rw [concat,← size_bytes frame]
  exact eq

theorem lossless {other : Buf} (one : load raw = some f) (two : load other = some f) :
    raw = other := by
  have size (xs : Buf) (ok : load xs = some f) :
      xs.length = 8 + (bytesOf f.body).length := by
    obtain ⟨frame,eq,_⟩ := loaded ok
    have len := congrArg List.length eq
    rw [List.length_append,List.length_take,Nat.min_eq_left frame.1] at len
    exact len
  have len := (size raw one).trans (size other two).symm
  exact (wire_exact one).trans ((congrArg (fun n => bytesOf (wide n ++ f.body)) len).trans
    (wire_exact two).symm)

def project (raw : Buf) : Option (Archive × Source × Layout) := do
  let f ← load raw
  let (s,z) ← recover f
  return (f.archive,s,z)

theorem projected {a : Archive} (ok : project raw = some (a,s,z)) :
    ∃ f, load raw = some f ∧ raw = bytesOf (wide raw.length ++ f.body) ∧
      a = f.archive ∧ decodeCalls (f.programs.map Program.bytes) = some a.calls ∧
      Aligned f s z ∧ Prepared a s ∧
      boundary s = some f.producer ∧ extractBank s.bridge.input.tape = some s.key ∧
      f.cuts = z.cuts ∧ s.bridge.input.tape = bytesOf (z.stream s) := by
  unfold project at ok
  obtain ⟨f,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨u,y⟩,pass,ret⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ea,restEq⟩ := Prod.mk.inj (Option.some.inj ret)
  obtain ⟨es,ez⟩ := Prod.mk.inj restEq
  subst a s z
  have aligned := recovered pass
  have info := bounded aligned.prep aligned.bank
  have top : f.producer.take 653 = u.key.words := by
    have bd := aligned.bank
    unfold boundary at bd
    obtain ⟨w,_,test⟩ := Option.bind_eq_some_iff.mp bd
    split at test
    · rename_i chk
      rw [← Option.some.inj test]
      exact chk.2.1
    · contradiction
  refine ⟨f,read,wire_exact read,rfl,entry_list f.programs,aligned,aligned.prep,
    aligned.bank,?_,aligned.lengths,aligned.link.trans (congrArg bytesOf aligned.full)⟩
  exact extract_iff.mpr ⟨f.producer,info.1,aligned.prep.usable,
    by rw [header_length aligned.prep,top]⟩

theorem project_missing (bad : load raw = none) : project raw = none := by
  simp [project,bad]

theorem project_no_bridge (src : load raw = some f) (absent : f.programs[2]? = none) :
    project raw = none := by
  cases h : project raw with
  | none => rfl
  | some answer =>
    obtain ⟨a,s,z⟩ := answer
    obtain ⟨g,read,_,_,_,aligned,_⟩ := projected h
    have eq := Option.some.inj (src.symm.trans read)
    subst g
    obtain ⟨_,_,_,present,_⟩ := host_pair aligned
    rw [absent] at present
    contradiction


#print axioms no_extension
#print axioms grab_exact
#print axioms grab_field
#print axioms wrong_position
#print axioms short_field
#print axioms program_exact
#print axioms many_exact
#print axioms body_exact
#print axioms loaded
#print axioms unique_body
#print axioms missing_file
#print axioms trailing
#print axioms truncated
#print axioms pair64_words
#print axioms entry_bytes
#print axioms entry_list
#print axioms at_program
#print axioms rows_exact
#print axioms pieces_exact
#print axioms group_exact
#print axioms split_exact
#print axioms recovered
#print axioms ordinal
#print axioms host_pair
#print axioms launch_owner
#print axioms concat
#print axioms it_slice
#print axioms scheduled
#print axioms cursor_eq
#print axioms same_source
#print axioms replayed
#print axioms production
#print axioms component
#print axioms no_parts
#print axioms population
#print axioms empty_decodes
#print axioms empty_unattributed
#print axioms swapped_fields
#print axioms duplicate_field
#print axioms wrong_producer_index
#print axioms resealed_extra
#print axioms resealed_short
#print axioms cut_control
#print axioms size_bytes
#print axioms wire_exact
#print axioms lossless
#print axioms projected
#print axioms project_missing
#print axioms project_no_bridge

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture
