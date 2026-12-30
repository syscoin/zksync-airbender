import NativeWorkReducedCapture
import NativeWorkReducedBank
import NativeWorkReducedRead
import NativeWorkReleaseStream
import NativeWorkAppMasks
import NativeWorkAppProducts
import NativeWorkAppReduction
import NativeWorkAppDenseOrigin
import NativeWorkAppDenseWindow

/-!
F9IS v1. Independent inputs of the reduced CPU standalone calculation.
Source and Lean pin 31b0a5e9bc7bbee30471c99920ee6b36a929ab5b.

The only argument of produce is a byte array from the witness tap. Neither
the submitted frame nor a reference supplied by a caller is an input.
DenseWindow supplies the arithmetic for this circuit geometry. In particular
no App owner, App occurrence, App capture or App product file is installed.
The binding stage separately checks dispatch 1, its actual registration,
the memory work draw, the lookup launch, and the ordered parent cut.
F9IS carries no read logs and confers no authenticity or execution status.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedSource

open NativeChain
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf words_bytes)
open V33.Guest (Buf)
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App hiding parse
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash

/-! Offsets below count words. Bounds and exact exhaustion are checked
separately, so a short read cannot be accepted via the default byte. -/

def oct (b : ByteArray) (p : Nat) : Nat := (b[p]?.getD 0).toNat

def limb (b : ByteArray) (p : Nat) : Word :=
  BitVec.ofNat 32 (oct b (4*p) + 256 * oct b (4*p+1) +
    65536 * oct b (4*p+2) + 16777216 * oct b (4*p+3))

def count : Nat := 4096 * 32

def span (tag : Word) : Nat := if tag = 0xffffffff then 4098 else 2

def stripe (b : ByteArray) (p : Nat) : Masks.Stripe :=
  let tag := limb b (p+1)
  if tag = 0xffffffff then
    .literal (Array.ofFn fun j : Fin 4096 => limb b (p+2+j.val))
  else .fill tag

structure Image where
  tape : ByteArray
  cuts : Array Nat

def Image.pos (a : Image) (i : Nat) : Nat := a.cuts[i]?.getD 0
def Image.header (a : Image) := (List.range 192).map (limb a.tape)
def Image.tops (a : Image) := (a.header.drop 14).take 8
def Image.challenges (a : Image) := (a.header.drop 22).take 42
def Image.cap (a : Image) := a.header.drop 64
def Image.block (a : Image) (i : Nat) := stripe a.tape (a.pos i)

/-- All cuts are computed locally from the widths, in tile-major order.
A second pass checks every boundary, tag, index and value. -/
def offsets (b : ByteArray) : Array Nat := Id.run do
  let mut ps : Array Nat := Array.emptyWithCapacity (count+1)
  let mut p : Nat := 192
  ps := ps.push p
  for _ in [:count] do
    p := p + span (limb b (p+1))
    ps := ps.push p
  return ps

def indexTape (b : ByteArray) : Image := ⟨b,offsets b⟩

def Image.wellFormed (a : Image) : Prop :=
  a.cuts.size = count+1 ∧ a.pos 0 = 192 ∧
  a.tape.size = 4*(a.pos count+2) ∧
  limb a.tape (a.pos count) = 0x31444e45 ∧
  (limb a.tape (a.pos count+1)).toNat = count ∧
  a.header.take 5 = [0x53493946,1,0x50607080,0x10203040,1] ∧
  limb a.tape 7 = 255 ∧ (limb a.tape 8).toNat < 8 ∧
  (a.header.drop 9).take 5 = [16777216,32,4096,8,42] ∧
  a.tops.Pairwise (fun x y => x.toNat < y.toNat) ∧
  a.tops.all (fun x => decide (x.toNat < 64)) = true ∧
  a.challenges.all (fun x => decide (x.toNat < 2013265921)) = true

instance instWellFormed (a : Image) : Decidable a.wellFormed := by
  unfold Image.wellFormed
  infer_instance

def Image.good (a : Image) (i : Nat) : Prop :=
  (limb a.tape (a.pos i)).toNat = i ∧
  a.pos (i+1) = a.pos i + span (limb a.tape (a.pos i+1)) ∧
  4*a.pos (i+1) ≤ a.tape.size ∧ (a.block i).valid = true

instance instGood (a : Image) (i : Nat) : Decidable (a.good i) := by
  unfold Image.good
  infer_instance

def Image.valid (a : Image) : Bool :=
  decide a.wellFormed && MemoryCells.every (fun i => decide (a.good i)) count

def parse (b : ByteArray) : Option Image :=
  if 4*(194+2*count) ≤ b.size ∧ b.size ≤ 4*(194+4098*count) then
    if (indexTape b).valid then some (indexTape b) else none
  else none

variable {b : ByteArray} {a : Image} {i : Nat}

private theorem eachGood (g : Nat → Bool) {n : Nat}
    (pass : MemoryCells.every g n = true) (k : Nat) (hk : k < n) : g k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [MemoryCells.every] at pass
    split at pass
    · rename_i yes
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | eq
      · exact ih pass lt
      · rw [eq]
        exact yes
    · contradiction

structure Parsed (b : ByteArray) (a : Image) : Prop where
  bytes : a.tape = b
  shape : a.wellFormed
  order : ∀ i < count, a.good i

theorem parsed (ok : parse b = some a) : Parsed b a := by
  unfold parse at ok
  split at ok
  · split at ok
    · rename_i yes
      cases Option.some.inj ok
      unfold Image.valid at yes
      obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨rfl,of_decide_eq_true hw,fun i h => of_decide_eq_true (eachGood _ hs i h)⟩
    · contradiction
  · contradiction

theorem extent (h : Parsed b a) (n : Nat) (hn : n ≤ count) :
    192 + 2*n ≤ a.pos n ∧ a.pos n ≤ 192 + 4098*n := by
  induction n with
  | zero =>
    rw [h.shape.2.1]
    omega
  | succ n ih =>
    have prev := ih (by omega)
    have step := (h.order n hn).2.1
    unfold span at step
    split at step <;> omega

/-- At any in-range coordinate there is an indexed source stripe.
The default cases in Job.read are unreachable there. -/
def Image.job (a : Image) : Masks.Job :=
  ⟨a.header,0,Array.ofFn fun c : Fin 32 =>
    Array.ofFn fun t : Fin 4096 => a.block (32*t.val+c.val)⟩

theorem read_cell (h : Parsed b a) {c r : Nat} (hc : c < 32) (hr : r < 16777216) :
    let k := 32*(r/4096)+c
    a.good k ∧ a.job.read c r = (stripe b (a.pos k)).get (r%4096) := by
  have ht : r / 4096 < 4096 := by omega
  refine ⟨h.order (32*(r/4096)+c) (by unfold count; omega),?_⟩
  simp only [Masks.Job.read,Masks.Job.chunk,Masks.Job.col,Image.job,
    Array.getElem?_ofFn,hc,ht,↓reduceDIte,Option.getD_some,Image.block,h.bytes]

/-! Independent rows, challenges, adjacent products and serialization.
Memoize the 32 extension elements before selecting any of the six limbs. -/

def Image.row (a : Image) (wr : Bool) : Nat → Ext.Elem :=
  DenseWindow.column a.job a.tops a.challenges wr

def cache32 (f : Nat → Ext.Elem) : Nat → Ext.Elem :=
  let xs := List.ofFn (fun j : Fin 32 => f j.val)
  fun i => xs[i]?.getD Ext.zero

theorem cached (f : Nat → Ext.Elem) :
    DenseOrigin.flattened (cache32 f) = DenseOrigin.flattened f := by
  unfold DenseOrigin.flattened
  apply congrArg List.ofFn
  funext i
  have h : i.val / 6 < 32 := by omega
  simp only [cache32,List.getElem?_ofFn,h,↓reduceDIte,Option.getD_some]

def Image.products (a : Image) : Words :=
  let job := a.job
  let tops := a.tops
  let e := a.challenges
  let col := DenseWindow.column job tops e
  DenseOrigin.flattened (cache32 (DenseOrigin.source (col false) (col true) 20))

theorem is_frame (a : Image) :
    a.products = DenseOrigin.frame (a.row false) (a.row true) 20 :=
  cached (DenseOrigin.source (a.row false) (a.row true) 20)

theorem width (a : Image) : a.products.length = 192 := by
  exact (congrArg List.length (is_frame a)).trans (DenseOrigin.width _ _ 20)

theorem limbs (a : Image) (wr : Bool) (j : Fin 16) :
    (Reduction.element a.products wr j).raw =
      (Reduction.collapse (a.row wr) 20 j.val).raw := by
  rw [is_frame,DenseOrigin.initial_raw]
  cases wr <;> rfl

theorem interval (a : Image) (wr : Bool) (j : Fin 16) :
    Host.Tower.decode (Reduction.element a.products wr j) =
      ∏ r ∈ Finset.range (2^20), Host.Tower.decode (a.row wr (j.val * 2^20 + r)) := by
  have h : Host.Tower.decode (Reduction.element a.products wr j) =
      Host.Tower.decode (Reduction.collapse (a.row wr) 20 j.val) :=
    congrArg (fun z => Native.point ((List.ofFn z).map BitVec.toNat)) (limbs a wr j)
  exact h.trans ((Reduction.collapse_value (a.row wr) 20 j.val).trans
    (Reduction.interval (Host.Tower.decode ∘ a.row wr) 20 j.val))

/-- The index 6 in the imported row semantics selects the standalone
circuit geometry only. All memory reads here use this one image. -/
theorem row_value (a : Image) (wr : Bool) (r : Fin (Cells.rows 6)) :
    Host.Tower.decode (a.row wr r.val) =
      Products.result (fun _ => a.job) a.tops a.challenges wr 6 r :=
  DenseWindow.output (fun _ => a.job) a.tops a.challenges wr r

theorem initial (a : Image) (ch : Words × Seed) :
    let layer := DenseOrigin.first a.products ch
    layer.point.length = 4 ∧ DenseStages.Ready (a.row false) (a.row true) 20 layer := by
  rw [is_frame]
  exact DenseOrigin.initial (a.row false) (a.row true) 19 ch

/-- This function can be run before any parent, submitted proof, component
directory, status or verifier output is supplied. -/
def produce (raw : ByteArray) : Option Buf :=
  (parse raw).map fun src => bytesOf src.products

theorem produced (ok : parse b = some a) :
    produce b = some (bytesOf a.products) ∧ ReleaseStream.le32 (bytesOf a.products) =
      some a.products := by
  rw [produce,ok,Option.map_some,ReleaseStream.le32_eq,words_bytes]
  exact ⟨rfl,rfl⟩

/-! Lookup occurs even at zero work width. Intervening launches are
left in their original positions. Do not use a proof ordinal as a start. -/

def lookupRow (i : Nat) : Words := [1,1,0,0,2,255,w32 i,0,0]

def isIT (l : Words) : Bool :=
  decide (atWord l 0 = 1 ∧ atWord l 1 = 1 ∧ atWord l 4 = 2)

def occurrences (f : File) (i : Nat) : List Nat :=
  (f.launches.zipIdx.filter fun z => isIT z.1 && atWord z.1 6 == w32 i).map Prod.snd

def locate (f : File) (i : Nat) : Option Nat := do
  let k ← (occurrences f i).head?
  if occurrences f i = [k] ∧ f.archive.launch < k ∧ f.launches[k]? = some (lookupRow i)
    then some k else none

variable {f : File} {s : Source} {z : Layout} {k : Nat} {ws : Words}

theorem located (hit : locate f i = some k) :
    occurrences f i = [k] ∧ f.archive.launch < k ∧ f.launches[k]? = some (lookupRow i) := by
  unfold locate at hit
  obtain ⟨j,_,test⟩ := Option.bind_eq_some_iff.mp hit
  split at test
  · rename_i pass
    cases Option.some.inj test
    exact pass
  · contradiction

/-- F9IS header identity. The two 64-bit fields are batch and binary
handle. Sequence, dispatch, family and geometry are separate fields. -/
def expected (f : File) (s : Source) (i : Nat) (tops mem : Words) : Words :=
  [0x53493946,1,f.batchLo,f.batchHi,1] ++ wide s.handle.toNat ++
    [255,w32 i,16777216,32,4096,8,42] ++ tops ++ s.key.challenges ++ mem

def Identity (f : File) (s : Source) (i : Nat) (a : Image) : Prop :=
  i < 8 ∧ (limb a.tape 8).toNat = i ∧ s.owner.tops[i]? = some a.tops ∧
  s.owner.standalone[i]? = some a.cap ∧
  a.challenges = s.key.challenges ∧
  a.header = expected f s i a.tops a.cap

instance identityDec (f : File) (s : Source) (i : Nat) (a : Image) :
    Decidable (Identity f s i a) := by
  unfold Identity
  infer_instance

def agrees (a : Image) (ws : Words) : Prop :=
  ws.take 8 = a.tops ∧ (ws.drop 8).take 128 = a.cap ∧ itEvals ws = a.products

instance agreesDec (a : Image) (ws : Words) : Decidable (agrees a ws) := by
  unfold agrees
  infer_instance

/-- No file path or auxiliary product table can override the source. -/
def materialize (i : Nat) (a : Image) (logs : LogReadback.Files) : Part :=
  ⟨i,bytesOf a.products,logs⟩

def item (i : Nat) (a : Image) (logs : LogReadback.Files) : Recorded.Item :=
  ⟨⟨i,a.challenges,a.tops,a.cap,a.products⟩,logs⟩

theorem to_bank (same : Identity f s i a) (logs : LogReadback.Files) :
    part s (materialize i a logs) = some (item i a logs) := by
  obtain ⟨_,_,tops,cap,ch,_⟩ := same
  unfold part
  dsimp only [materialize]
  rw [tops,cap,ReleaseStream.le32_eq,words_bytes]
  change (if a.products.length = 192 then
      some (Recorded.Item.mk ⟨i,s.key.challenges,a.tops,a.cap,a.products⟩ logs)
    else none) = some (item i a logs)
  rw [ite_eq_left (width a),item,ch]

/-- The single-job projection has no log argument. It checks the whole cut's
prefix and the 192 words as read from the actual ordered parent. -/
def project (f : File) (s : Source) (z : Layout) (i : Nat) (raw : ByteArray) :
    Option (Nat × Image) := do
  let a ← parse raw
  let j ← locate f i
  let xs ← z.it[i]?
  if Identity f s i a ∧ agrees a xs then some (j,a) else none

structure Bound (f : File) (s : Source) (z : Layout) (i : Nat) (b : ByteArray)
    (k : Nat) (a : Image) : Prop where
  decoded : parse b = some a
  start : locate f i = some k
  owner : Identity f s i a
  cut : ∃ ws, z.it[i]? = some ws ∧ agrees a ws

theorem projected (ok : project f s z i b = some (k,a)) : Bound f s z i b k a := by
  unfold project at ok
  obtain ⟨src,dec,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,hit,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨xs,atX,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i good
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj test)
    exact ⟨dec,hit,good.1,xs,atX,good.2⟩
  · contradiction

private theorem byteCount (t : Words) : (bytesOf t).length = 4*t.length := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem catBytes (xs ys : Words) :
    bytesOf (xs ++ ys) = bytesOf xs ++ bytesOf ys := List.flatMap_append

theorem splitProducts (eq : itEvals ws = a.products) :
    ∃ u v : Buf, bytesOf ws = u ++ (bytesOf a.products ++ v) ∧
      u.length = 552 ∧ (bytesOf a.products).length = 768 := by
  have size := congrArg List.length eq
  rw [width,itEvals,List.length_take,List.length_drop] at size
  have lead : (ws.take 138).length = 138 := by rw [List.length_take]; omega
  have tail : ws.drop 138 = a.products ++ (ws.drop 138).drop 192 := by
    rw [← eq,itEvals,List.take_append_drop]
  have whole := (List.take_append_drop 138 ws).symm
  rw [tail] at whole
  refine ⟨bytesOf (ws.take 138),bytesOf ((ws.drop 138).drop 192),?_,?_,?_⟩
  · exact (congrArg bytesOf whole).trans (by rw [catBytes,catBytes])
  · rw [byteCount,lead]
  · rw [byteCount,width]

/-- The parent contribution is at the machine-count offset plus the
sequence, with no assumption about the order in which workers ran. -/
theorem bridge_bytes (align : Aligned f s z) (h : Bound f s z i b k a) :
    (s.bridge.input.tape.drop (z.cursor s i + 552)).take 768 = bytesOf a.products ∧
    ∃ ws, z.ordered[s.owner.machines+i]? = some ws ∧
      ws.take 8 = a.tops ∧ (ws.drop 8).take 128 = a.cap ∧ itEvals ws = a.products ∧
      z.cursor s (i+1) = z.cursor s i + (bytesOf ws).length := by
  obtain ⟨xs,hit,tops,cap,eq⟩ := h.cut
  obtain ⟨ord,wire,_,next,_⟩ := it_slice align hit
  obtain ⟨u,v,cut,pre,size⟩ := splitProducts eq
  refine ⟨?_,xs,ord,tops,cap,eq,next⟩
  rw [wire,Layout.cursor,← List.drop_drop,List.drop_left,cut,
    List.append_assoc,List.drop_left' pre,List.append_assoc,List.take_left' size]

theorem job_identity (align : Aligned f s z) (h : Bound f s z i b k a) :
    f.archive.handles[1]? = some s.handle ∧
    s.snapshot = bytesOf (BankReadback.encode f.archive.batch s.handle s.owner) ∧
    SearchAt f.archive s.owner s.winner ∧
    a.challenges = Statement.challenges (draw s.owner s.winner) ∧
    s.owner.tops[i]? = some a.tops ∧ s.owner.standalone[i]? = some a.cap ∧
    a.header = expected f s i a.tops a.cap ∧
    occurrences f i = [k] ∧ f.archive.launch < k ∧ f.launches[k]? = some (lookupRow i) := by
  obtain ⟨_,_,tops,cap,ch,hdr⟩ := h.owner
  exact ⟨align.prep.binary,align.prep.encoded,align.prep.report,ch,tops,cap,hdr,located h.start⟩

/-! One ordered list of source files per attempt. A missing file is none.
The output only contains the newly computed reference buffers. -/

abbrev Inputs := List (Option ByteArray)

def collect (f : File) (s : Source) (z : Layout) : Nat → Inputs → Option (List Buf)
  | _, [] => some []
  | _, none :: _ => none
  | start, some src :: tail => do
    let (_,a) ← project f s z start src
    let data := bytesOf a.products
    let rest ← collect f s z (start+1) tail
    return data :: rest

variable {inputs : Inputs} {refs : List Buf} {raw : Buf}

theorem collected {start : Nat} (ok : collect f s z start inputs = some refs) :
    inputs.length = refs.length ∧
    ∀ i < refs.length, ∃ (b : ByteArray) (k : Nat) (a : Image), inputs[i]? = some (some b) ∧
      refs[i]? = some (bytesOf a.products) ∧ Bound f s z (start+i) b k a := by
  induction inputs generalizing start refs with
  | nil =>
    rw [collect,Option.some.injEq] at ok
    subst refs
    exact ⟨rfl,by simp⟩
  | cons src tail ih =>
    cases src with
    | none => rw [collect] at ok; contradiction
    | some src =>
      rw [collect] at ok
      obtain ⟨⟨k,a⟩,one,more⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at more
      obtain ⟨rest,read,ret⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj ret
      obtain ⟨len,atPos⟩ := ih read
      refine ⟨by rw [List.length_cons,List.length_cons,len],?_⟩
      intro i lt
      cases i with
      | zero => exact ⟨src,k,a,rfl,rfl,projected one⟩
      | succ i =>
        rw [List.length_cons] at lt
        obtain ⟨t,j,y,atT,atY,h⟩ := atPos i (Nat.lt_of_succ_lt_succ lt)
        rw [show start + i.succ = start+1+i by omega]
        exact ⟨t,j,y,atT,atY,h⟩

def checkSources (raw : Buf) (inputs : Inputs) : Option (File × Source × Layout × List Buf) := do
  let f ← load raw
  let (s,z) ← recover f
  if inputs.length = z.it.length ∧ 0 < inputs.length ∧ inputs.length ≤ 8 ∧
      (f.launches.filter isIT).length = inputs.length ∧
      s.owner.tops.flatten.Pairwise (fun x y => x.toNat < y.toNat) then
    let refs ← collect f s z 0 inputs
    return (f,s,z,refs)
  else none

structure Coverage (raw : Buf) (inputs : Inputs) (f : File) (s : Source)
    (z : Layout) (refs : List Buf) : Prop where
  parent : load raw = some f
  decoded : recover f = some (s,z)
  aligned : Aligned f s z
  sorted : s.owner.tops.flatten.Pairwise (fun x y => x.toNat < y.toNat)
  lengths : inputs.length = refs.length ∧ refs.length = z.it.length ∧
    refs.length = s.owner.standalone.length ∧
    (f.launches.filter isIT).length = refs.length ∧ 0 < refs.length ∧ refs.length ≤ 8
  each : ∀ i < refs.length, ∃ (b : ByteArray) (k : Nat) (a : Image), inputs[i]? = some (some b) ∧
    refs[i]? = some (bytesOf a.products) ∧ Bound f s z i b k a

theorem covered (ok : checkSources raw inputs = some (f,s,z,refs)) :
    Coverage raw inputs f s z refs := by
  unfold checkSources at ok
  obtain ⟨file,loadF,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨u,l⟩,recov,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i sizes
    obtain ⟨ys,read,ret⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨eqF,rest⟩ := Prod.mk.inj (Option.some.inj ret)
    obtain ⟨eqS,rest⟩ := Prod.mk.inj rest
    obtain ⟨eqZ,eqR⟩ := Prod.mk.inj rest
    subst f s z refs
    have align := recovered recov
    obtain ⟨len,each⟩ := collected read
    obtain ⟨_,_,_,_,n,_⟩ := align.parts.counts
    obtain ⟨l1,l2,l3,l4,l5⟩ := sizes
    refine ⟨loadF,recov,align,l5,?_,?_⟩
    · exact ⟨len,len.symm.trans l1,(len.symm.trans l1).trans n,l4.trans len,
        by rw [← len]; exact l2,by rw [← len]; exact l3⟩
    · simpa only [Nat.zero_add] using each
  · contradiction

theorem no_missing (ok : checkSources raw inputs = some (f,s,z,refs))
    (gap : inputs[i]? = some none) : False := by
  have cov := covered ok
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp gap
  rw [cov.lengths.1] at lt
  obtain ⟨_,_,_,hit,_⟩ := cov.each i lt
  rw [gap] at hit
  cases hit

theorem no_bad_source (ok : checkSources raw inputs = some (f,s,z,refs))
    (hit : inputs[i]? = some (some b)) (bad : parse b = none) : False := by
  have cov := covered ok
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [cov.lengths.1] at lt
  obtain ⟨src,_,_,loc,_,bound⟩ := cov.each i lt
  have eq := Option.some.inj (Option.some.inj (hit.symm.trans loc))
  subst src
  rw [bound.decoded] at bad
  contradiction

theorem no_repeated_file (ok : checkSources raw inputs = some (f,s,z,refs)) {j : Nat}
    (left : inputs[i]? = some (some b)) (right : inputs[j]? = some (some b)) : i = j := by
  have cov := covered ok
  have atSeq : ∀ p, inputs[p]? = some (some b) → (limb b 8).toNat = p := by
    intro p hit
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    rw [cov.lengths.1] at lt
    obtain ⟨src,_,y,loc,_,bound⟩ := cov.each p lt
    have eq := Option.some.inj (Option.some.inj (hit.symm.trans loc))
    have seq := bound.owner.2.1
    rw [(parsed bound.decoded).bytes,← eq] at seq
    exact seq
  exact (atSeq i left).symm.trans (atSeq j right)

/-- No accepted result, file size or lookup order can choose the job.
The measured parent cursor and the occurrence determine its bytes. -/
theorem ordered (ok : checkSources raw inputs = some (f,s,z,refs)) (lt : i < refs.length) :
    ∃ (b : ByteArray) (k : Nat) (a : Image), inputs[i]? = some (some b) ∧ Parsed b a ∧
      produce b = some (bytesOf a.products) ∧ refs[i]? = some (bytesOf a.products) ∧
      occurrences f i = [k] ∧ f.launches[k]? = some (lookupRow i) ∧
      (s.bridge.input.tape.drop (z.cursor s i + 552)).take 768 = bytesOf a.products ∧
      ∀ wr j, (Reduction.element a.products wr j).raw =
        (Reduction.collapse (a.row wr) 20 j.val).raw := by
  have cov := covered ok
  obtain ⟨src,j,y,hit,res,bound⟩ := cov.each i lt
  obtain ⟨occ,_,launch⟩ := located bound.start
  exact ⟨src,j,y,hit,parsed bound.decoded,(produced bound.decoded).1,res,occ,launch,
    (bridge_bytes cov.aligned bound).1,limbs y⟩

/-! The original private verifier records remain separate inputs.
No dummy completion file, successful return or observation is generated. -/

abbrev LogsBySeq := List (Option LogReadback.Files)

def attach : Nat → List Buf → LogsBySeq → Option (List Part)
  | _, [], [] => some []
  | j, ref :: tail, some log :: rest => do
    let ps ← attach (j+1) tail rest
    return ⟨j,ref,log⟩ :: ps
  | _, _, _ => none

variable {logs : LogsBySeq} {ps : List Part}

theorem attached {start : Nat} (ok : attach start refs logs = some ps) :
    refs.length = logs.length ∧ refs.length = ps.length ∧
    ∀ i < refs.length, ∃ data log, refs[i]? = some data ∧ logs[i]? = some (some log) ∧
      ps[i]? = some ⟨start+i,data,log⟩ := by
  induction refs generalizing start logs ps with
  | nil =>
    cases logs with
    | nil =>
      rw [attach,Option.some.injEq] at ok
      subst ps
      exact ⟨rfl,rfl,by simp⟩
    | cons _ _ => simp [attach] at ok
  | cons data tail ih =>
    cases logs with
    | nil => simp [attach] at ok
    | cons head rest =>
      cases head with
      | none => simp [attach] at ok
      | some log =>
        rw [attach] at ok
        obtain ⟨parts,read,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj ret
        obtain ⟨l1,l2,atPos⟩ := ih read
        refine ⟨by rw [List.length_cons,List.length_cons,l1],
          by rw [List.length_cons,List.length_cons,l2],?_⟩
        intro i lt
        cases i with
        | zero => exact ⟨data,log,rfl,rfl,rfl⟩
        | succ i =>
          rw [List.length_cons] at lt
          obtain ⟨x,y,dx,dy,hit⟩ := atPos i (Nat.lt_of_succ_lt_succ lt)
          rw [show start + i.succ = start+1+i by omega]
          exact ⟨x,y,dx,dy,hit⟩

theorem bank_entry (ok : checkSources raw inputs = some (f,s,z,refs))
    (join : attach 0 refs logs = some ps) (lt : i < refs.length) :
    ∃ (b : ByteArray) (k : Nat) (a : Image) (log : LogReadback.Files), inputs[i]? = some (some b) ∧ logs[i]? = some (some log) ∧
      Bound f s z i b k a ∧ ps[i]? = some (materialize i a log) ∧
      part s (materialize i a log) = some (item i a log) := by
  obtain ⟨src,j,y,hit,res,bound⟩ := (covered ok).each i lt
  obtain ⟨data,log,atD,atL,atP⟩ := (attached join).2.2 i lt
  rw [res,Option.some.injEq] at atD
  rw [← atD,Nat.zero_add] at atP
  exact ⟨src,j,y,log,hit,atL,bound,atP,to_bank bound.owner log⟩

/-- Optional end-to-end modeled replay. The reference list used here
is internal. The actual same-job log files are still required. -/
def replaySources (raw : Buf) (inputs : Inputs) (logs : LogsBySeq) :
    Option (File × Source × List Recorded.Item × Readout) := do
  let (_,_,_,refs) ← checkSources raw inputs
  let parts ← attach 0 refs logs
  ParentCapture.replay raw parts

theorem replay_sources {xs : List Recorded.Item} {q : Readout}
    (ok : replaySources raw inputs logs = some (f,s,xs,q)) :
    ∃ refs ps, checkSources raw inputs = some (f,s,fromReader q,refs) ∧
      attach 0 refs logs = some ps ∧ Report f.archive ps s xs q ∧
      ∀ i < refs.length, ∃ (b : ByteArray) (k : Nat) (a : Image) (log : LogReadback.Files), inputs[i]? = some (some b) ∧
        logs[i]? = some (some log) ∧ Bound f s (fromReader q) i b k a ∧
        ps[i]? = some (materialize i a log) ∧
        part s (materialize i a log) = some (item i a log) := by
  unfold replaySources at ok
  obtain ⟨⟨file,u,l,ys⟩,check,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨parts,joined,pass⟩ := Option.bind_eq_some_iff.mp h
  have c := covered check
  change ParentCapture.replay raw parts = some (f,s,xs,q) at pass
  obtain ⟨parent,_,inspectedAll,report⟩ := replayed pass
  have eqF := Option.some.inj (c.parent.symm.trans parent)
  subst file
  have eqS := same_source c.decoded inspectedAll
  subst u
  have eqL : l = fromReader q := by
    unfold ParentCapture.replay at pass
    obtain ⟨other,loadO,h⟩ := Option.bind_eq_some_iff.mp pass
    have eq := Option.some.inj (loadO.symm.trans parent)
    subst other
    obtain ⟨⟨v,m⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨w,items,r⟩,_,test⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at test
    split at test
    · rename_i same
      have lay := (Prod.mk.inj (Option.some.inj (c.decoded.symm.trans read))).2
      have last := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj test)).2).2).2
      exact lay.trans (same.trans (congrArg fromReader last))
    · contradiction
  subst l
  exact ⟨ys,parts,check,joined,report,fun _ lt => bank_entry check joined lt⟩

/-! The attempt record is retained even when parent processing failed,
a run stopped before the tap, an incomplete file exists, or a comparison fails.
For a failed or pending invocation the caller leaves the completed capture
absent and keeps its raw diagnostics in the original attempt. -/

structure Attempt (T : Type) where
  trial : Trial T
  sources : Inputs
  records : LogsBySeq

variable {T : Type}

def assess (t : Attempt T) : Attempt T × Option (File × Source × List Recorded.Item × Readout) :=
  (t,t.trial.capture.bind (fun parent => replaySources parent t.sources t.records))

theorem keep_attempts (ts : List (Attempt T)) (j : Nat) :
    (ts.map assess).map Prod.fst = ts ∧
    (ts.map assess).length = ts.length ∧
    (ts.map assess)[j]? = (ts[j]?).map assess := by
  refine ⟨?_,by rw [List.length_map],by rw [List.getElem?_map]⟩
  rw [List.map_map]
  change ts.map id = ts
  exact List.map_id ts

theorem unfinished (t : Attempt T) (absent : t.trial.capture = none) :
    assess t = (t,none) := by
  unfold assess
  rw [absent]
  all_goals rfl

theorem wrong_size (bad : b.size < 4*(194+2*count) ∨ 4*(194+4098*count) < b.size) :
    parse b = none := by
  unfold parse
  rw [ite_eq_right (by omega)]

theorem exact_length (h : Parsed b a) :
    b.size = 4*(a.pos count+2) ∧
    limb b (a.pos count) = 0x31444e45 ∧
    (limb b (a.pos count+1)).toNat = count := by
  obtain ⟨_,_,len,tag,n,_⟩ := h.shape
  rw [h.bytes] at len tag n
  exact ⟨len,tag,n⟩

/-- Missing or truncated raw bytes cannot supply a reference by default. -/
theorem short_input (short : b.size < 1049352) : produce b = none := by
  have small : b.size < 4*(194+2*count) := by
    rw [show 4*(194+2*count) = 1049352 by decide +kernel]
    exact short
  rw [produce,wrong_size (Or.inl small),Option.map_none]

theorem source_bounds : 4*(194+2*count) = 1049352 ∧
    4*(194+4098*count) = 2148533000 ∧ 8 * (4*(194+4098*count)) = 17188264000 := by
  decide +kernel

#print axioms eachGood
#print axioms parsed
#print axioms extent
#print axioms read_cell
#print axioms cached
#print axioms is_frame
#print axioms width
#print axioms limbs
#print axioms interval
#print axioms row_value
#print axioms initial
#print axioms produced
#print axioms located
#print axioms to_bank
#print axioms projected
#print axioms byteCount
#print axioms catBytes
#print axioms splitProducts
#print axioms bridge_bytes
#print axioms job_identity
#print axioms collected
#print axioms covered
#print axioms no_missing
#print axioms no_bad_source
#print axioms no_repeated_file
#print axioms ordered
#print axioms attached
#print axioms bank_entry
#print axioms replay_sources
#print axioms keep_attempts
#print axioms unfinished
#print axioms wrong_size
#print axioms exact_length
#print axioms short_input
#print axioms source_bounds

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedSource
