import NativeWorkReducedSource
import NativeWorkTerminalReturn
import NativeWorkDispatchRecord
import NativeWorkFixedExecution
import NativeWorkObservedSequence
import NativeWorkStartWire
import NativeWorkReducedCommitment
import NativeWorkReducedCapture
import NativeWorkReducedBank
import NativeWorkReducedRead
import NativeWorkReducedLog
import NativeWorkReducedRecorded
import NativeWorkReducedContinuation
import NativeWorkSourceReadback
import NativeWorkReleaseStream
import NativeWorkOpeningTrace
import NativeWorkEventWire
import NativeWorkDispatchExit
import NativeWorkSuffixWire
import NativeWorkAppMasks
import NativeWorkAppCells
import NativeWorkMemoryCells
import NativeWorkAppProducts
import NativeWorkAppReduction
import NativeWorkAppDenseOrigin
import NativeWorkAppDenseWindow
import NativeWorkAppDensePriorSource
import NativeWorkAppDenseGather
import NativeWorkAppDenseShuffle
import NativeWorkAppDenseSerialFFT
import NativeWorkAppDenseOffsets
import NativeWorkAppDensePaths
import NativeWorkAppDenseCanopy
import NativeWorkAppDenseBoundary
import NativeWorkAppDenseWhir
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDepot
import NativeWorkAppDenseBranches
import NativeWorkAppDenseDispatch

/-!
FF09 v33, Lean 4.35.0, b1d0553421bb700f130abf9297cb380f12f71b90.
First request only. F9IS v1 and F9PC v1, following parent_capture_test,
reduced_source_test, terminal_capture_test, then first_batch_capture_test
(SHA256 99c2b89f4ab8b0afd8a5660441ab0cdd329d3d2ff37b400fbd4229730078bb78).

The capture patch arms the CPU observer at Reduced Unrolled dispatch 1.
Its binary handle is independent of its dispatch ordinal. Request ID
1 is the complete request-id.le64. Supply request-words.le32 independently
of capture.le32. Request stores both as lists of bytes, in that order.
Use the original sequence slots it-0.le32 through it-(n-1).le32, with
none for a missing slot. Do not sort by observed completion, contents
or success. Sequence numbers are checked inside the original buffers.

parse, produce and calculate take a single unchanged witness file.
checkSources binds products without a commitment recomputation or
verifier result. check additionally reconstructs the cap list from the
physical columns and compares the entire rebuilt bridge input. replaySources
adds the independent logs. compareReference checks a separate 768-byte
reference_first result, which never enters replay. A failure leaves the stages
and all supplied bytes available for inspection. The explicit request
comparison does not authenticate a directory, a scope or a dispatch.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.FirstBatchSource

open NativeChain hiding Image
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf words_bytes bytes_words)
open V33.Guest (Buf)
open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App hiding parse
open Syscoin.BabyBear6.E39610A6
open CPU.Bridge.Sequence
open ReducedSource (Image LogsBySeq limb stripe indexTape locate
  occurrences isIT lookupRow located expected Identity agrees materialize item
  attach attached to_bank splitProducts)
open ReducedCommitment (predicted physical stripped leaves reference cosetCap capSlice
  byte_length append_bytes half half_size natural_coset proposed rebuilt)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
  DensePaths.node DenseWhir.digest DenseDispatch.concrete DenseDepot.build
  DensePriorSource.BaseFFT.banks DensePriorSource.BaseFFT.grid DensePriorSource.BaseFFT.run
  DensePriorSource.Tree.build

/-! ## Original bytes, fixed first request

The ID-dependent checks of ReducedSource cannot be used as evidence
here. Keep its offset scan, per-stripe decoder, canonicality check,
field operations and output packing. Literal stripes must be nonconstant.
-/

def wellFormed (a : Image) : Prop :=
  a.cuts.size = ReducedSource.count+1 ∧ a.pos 0 = 192 ∧
  a.tape.size = 4*(a.pos ReducedSource.count+2) ∧
  limb a.tape (a.pos ReducedSource.count) = 0x31444e45 ∧
  (limb a.tape (a.pos ReducedSource.count+1)).toNat = ReducedSource.count ∧
  a.header.take 5 = [0x53493946,1,1,0,1] ∧
  limb a.tape 7 = 255 ∧ (limb a.tape 8).toNat < 8 ∧
  (a.header.drop 9).take 5 = [16777216,32,4096,8,42] ∧
  a.tops.Pairwise (fun x y => x.toNat < y.toNat) ∧
  a.tops.all (fun x => decide (x.toNat < 64)) = true ∧
  a.challenges.all (fun x => decide (x.toNat < 2013265921)) = true

instance instWellFormed (a : Image) : Decidable (wellFormed a) := by
  unfold wellFormed
  infer_instance

def valid (a : Image) : Bool :=
  decide (wellFormed a) && MemoryCells.every (fun i => decide (a.good i)) ReducedSource.count

def parse (b : ByteArray) : Option Image :=
  if 4*(194+2*ReducedSource.count) ≤ b.size ∧ b.size ≤ 4*(194+4098*ReducedSource.count) then
    if valid (indexTape b) then some (indexTape b) else none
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
  shape : wellFormed a
  order : ∀ i < ReducedSource.count, a.good i

theorem parsed (ok : parse b = some a) : Parsed b a := by
  unfold parse at ok
  split at ok
  · split at ok
    · rename_i yes
      cases Option.some.inj ok
      unfold valid at yes
      obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨rfl,of_decide_eq_true hw,fun i h => of_decide_eq_true (eachGood _ hs i h)⟩
    · contradiction
  · contradiction

theorem extent (h : Parsed b a) (n : Nat) (hn : n ≤ ReducedSource.count) :
    192 + 2*n ≤ a.pos n ∧ a.pos n ≤ 192 + 4098*n := by
  induction n with
  | zero =>
    rw [h.shape.2.1]
    omega
  | succ n ih =>
    have prev := ih (by omega)
    have step := (h.order n hn).2.1
    unfold ReducedSource.span at step
    split at step <;> omega

theorem wrong_size (bad : b.size < 4*(194+2*ReducedSource.count) ∨ 4*(194+4098*ReducedSource.count) < b.size) :
    parse b = none := by
  unfold parse
  rw [ite_eq_right (by omega)]

theorem exact_length (h : Parsed b a) :
    b.size = 4*(a.pos ReducedSource.count+2) ∧
    limb b (a.pos ReducedSource.count) = 0x31444e45 ∧
    (limb b (a.pos ReducedSource.count+1)).toNat = ReducedSource.count := by
  obtain ⟨_,_,len,tag,n,_⟩ := h.shape
  rw [h.bytes] at len tag n
  exact ⟨len,tag,n⟩

/-- Missing or truncated raw bytes cannot supply a reference by default. -/
theorem short_input (short : b.size < 1049352) : parse b = none := by
  have small : b.size < 4*(194+2*ReducedSource.count) := by
    rw [show 4*(194+2*ReducedSource.count) = 1049352 by decide +kernel]
    exact short
  exact wrong_size (Or.inl small)

/-- At any in-range coordinate there is an indexed source stripe.
The default cases in Job.read are unreachable there. -/
theorem read_cell (h : Parsed b a) {c r : Nat} (hc : c < 32) (hr : r < 16777216) :
    let k := 32*(r/4096)+c
    a.good k ∧ a.job.read c r = (stripe b (a.pos k)).get (r%4096) := by
  have ht : r / 4096 < 4096 := by omega
  refine ⟨h.order (32*(r/4096)+c) (by unfold ReducedSource.count; omega),?_⟩
  simp only [Masks.Job.read,Masks.Job.chunk,Masks.Job.col,ReducedSource.Image.job,
    Array.getElem?_ofFn,hc,ht,↓reduceDIte,Option.getD_some,ReducedSource.Image.block,h.bytes]

/-- This function can be run before any parent, submitted proof, component
directory, status or verifier output is supplied. -/
def produce (raw : ByteArray) : Option Buf :=
  (parse raw).map fun src => bytesOf src.products

theorem produced (ok : parse b = some a) :
    produce b = some (bytesOf a.products) ∧ ReleaseStream.le32 (bytesOf a.products) =
      some a.products := by
  rw [produce,ok,Option.map_some,ReleaseStream.le32_eq,words_bytes]
  exact ⟨rfl,rfl⟩

theorem first_words (ok : parse b = some a) :
    limb b 2 = 1 ∧ limb b 3 = 0 ∧ a.header.length = 192 ∧
    a.tops.length = 8 ∧ a.challenges.length = 42 ∧ a.cap.length = 128 := by
  have h := parsed ok
  have front := h.shape.2.2.2.2.2.1
  rw [← h.bytes]
  have lo := congrArg (fun xs : Words => atWord xs 2) front
  have hi := congrArg (fun xs : Words => atWord xs 3) front
  have len : a.header.length = 192 := by
    rewrite [ReducedSource.Image.header,List.length_map,List.length_range]; rfl
  refine ⟨lo,hi,len,?_,?_,?_⟩
  · rewrite [ReducedSource.Image.tops,List.length_take,List.length_drop,len]; rfl
  · rewrite [ReducedSource.Image.challenges,List.length_take,List.length_drop,len]; rfl
  · rewrite [ReducedSource.Image.cap,List.length_drop,len]; rfl

theorem wrong_id (bad : limb b 2 ≠ 1 ∨ limb b 3 ≠ 0) :
    parse b = none ∧ produce b = none := by
  cases eq : parse b with
  | none => exact ⟨rfl,by rw [produce,eq,Option.map_none]⟩
  | some a =>
    obtain ⟨lo,hi,_⟩ := first_words eq
    exact False.elim (bad.elim (fun h => h lo) (fun h => h hi))

/-- Includes either mixed pair of diagnostic and first-batch limbs. -/
theorem diagnostic_or_mixed (old : limb b 2 = 0x50607080 ∨ limb b 3 = 0x10203040) :
    parse b = none ∧ produce b = none := by
  apply wrong_id
  rcases old with lo | hi
  · exact .inl (by rw [lo]; decide)
  · exact .inr (by rw [hi]; decide)

theorem diagnostic_rejected {d : Image} (old : ReducedSource.parse b = some d) :
    parse b = none ∧ produce b = none := by
  have h := ReducedSource.parsed old
  have front := h.shape.2.2.2.2.2.1
  have lo : limb d.tape 2 = 0x50607080 :=
    congrArg (fun xs : Words => atWord xs 2) front
  rw [h.bytes] at lo
  exact diagnostic_or_mixed (.inl lo)

theorem no_fallback (ok : parse b = some a) :
    ReducedSource.parse b = none ∧ ReducedSource.produce b = none := by
  cases old : ReducedSource.parse b with
  | none => exact ⟨rfl,by rw [ReducedSource.produce,old,Option.map_none]⟩
  | some d =>
    have no := (diagnostic_rejected old).1
    rw [ok] at no
    contradiction

/-- Same job output for the two sets of sixteen intervals. No supplied
reference, cap match or proof acceptance enters this calculation. -/
theorem evaluation (ok : parse b = some a) :
    produce b = some (bytesOf a.products) ∧ a.products.length = 192 ∧
    (bytesOf a.products).length = 768 ∧
    ReleaseStream.le32 (bytesOf a.products) = some a.products ∧
    a.products = DenseOrigin.frame (a.row false) (a.row true) 20 ∧
    (∀ wr (j : Fin 16), (Reduction.element a.products wr j).raw =
      (Reduction.collapse (a.row wr) 20 j.val).raw) ∧
    (∀ wr (j : Fin 16), Host.Tower.decode (Reduction.element a.products wr j) =
      ∏ r ∈ Finset.range (2^20), Host.Tower.decode (a.row wr (j.val * 2^20 + r))) ∧
    (∀ wr (r : Fin (Cells.rows 6)), Host.Tower.decode (a.row wr r.val) =
      Products.result (fun _ => a.job) a.tops a.challenges wr 6 r) ∧
    ∀ ch : Words × Seed,
      let layer := DenseOrigin.first a.products ch
      layer.point.length = 4 ∧ DenseStages.Ready (a.row false) (a.row true) 20 layer := by
  obtain ⟨data,back⟩ := produced ok
  exact ⟨data,ReducedSource.width a,by rw [byte_length,ReducedSource.width],back,
    ReducedSource.is_frame a,ReducedSource.limbs a,ReducedSource.interval a,
    ReducedSource.row_value a,ReducedSource.initial a⟩

/-! ## The same indexed physical columns determine the new cap

The prior cap in the tap is retained for comparison only. The imported
cap and FFT proofs below the diagnostic parser accept arbitrary jobs.
Re-establish their byte interface for the first-request parser. -/

def calculate (raw : ByteArray) : Option Words := (parse raw).map predicted

variable {b' : ByteArray} {a' : Image} {j r : Nat}

open ReducedCommitment (SameBody physicalColumn local_value join_two commit)

theorem address (h : Parsed b a) {top : Word} (mem : top ∈ a.tops)
    (x : Fin (2^24)) :
    top.toNat < 64 ∧ x.val / 16384 + (top <<< 10).toNat < 65536 ∧
      4*x.val % 65536 + 65536*(x.val / 16384 + (top <<< 10).toNat) =
        4*x.val + 2^26 * top.toNat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,allTops,_⟩ := h.shape
  have lt : top.toNat < 64 := of_decide_eq_true (List.all_eq_true.mp allTops _ mem)
  have shifted : (top <<< 10).toNat = 1024*top.toNat := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [shifted]
  exact ⟨lt,by omega,by omega⟩

theorem expanded (h : Parsed b a) (col : j < 32) (row : r < 2^24) :
    let k := 32*(r/4096)+j
    a.good k ∧ 192 ≤ a.pos k ∧
    a.job.read j r = physical b a.pos j r ∧
    (physical b a.pos j r).toNat < 2013265921 ∧
    DensePriorSource.BaseFFT.source (stripped a.job.cols) j r = (physical b a.pos j r).toNat := by
  intro k
  obtain ⟨good,eq⟩ := read_cell h col row
  have bound : k < ReducedSource.count := by
    change 32*(r/4096)+j < 4096*32
    omega
  have lo := (extent h k bound.le).1
  have valid : (ReducedSource.stripe b (a.pos k)).valid = true := by
    have g : (a.block k).valid = true := good.2.2.2
    unfold ReducedSource.Image.block at g
    rw [h.bytes] at g
    exact g
  have small : (physical b a.pos j r).toNat < 2013265921 :=
    Masks.Stripe.canonical valid (r%4096) (Nat.mod_lt r (by decide))
  refine ⟨good,by omega,eq,small,?_⟩
  change (MemoryCells.raw (a.job.read j r).toNat).val = _
  rw [show a.job.read j r = physical b a.pos j r from eq]
  exact Nat.mod_eq_of_lt small

theorem set_columns (h : Parsed b a) (w : Fin 8) (x : Fin (2^24)) :
    ∀ l : Fin 4, DensePriorSource.BaseFFT.source (stripped a.job.cols) (4*w.val+l.val) x.val =
      (physical b a.pos (4*w.val+l.val) x.val).toNat :=
  fun l => (expanded h (j := 4*w.val+l.val) (by omega) x.isLt).2.2.2.2

theorem cut_independent (h : Parsed b a) (g : Parsed b' a')
    (body : SameBody b b') (n : Nat) (le : n ≤ ReducedSource.count) :
    a.pos n = a'.pos n := by
  induction n with
  | zero => exact h.shape.2.1.trans g.shape.2.1.symm
  | succ n ih =>
    have prev := ih (by omega)
    have lo := (extent h n (by omega)).1
    have tag := body (a.pos n + 1) (by omega)
    rw [(h.order n le).2.1,(g.order n le).2.1,h.bytes,g.bytes,tag,prev]

theorem block_independent (h : Parsed b a) (g : Parsed b' a')
    (body : SameBody b b') (n : Nat) (lt : n < ReducedSource.count) :
    a.block n = a'.block n := by
  have lo := (extent h n lt.le).1
  have loc := cut_independent h g body n lt.le
  rw [ReducedSource.Image.block,ReducedSource.Image.block,h.bytes,g.bytes,← loc]
  dsimp only [ReducedSource.stripe]
  rw [body (a.pos n+1) (by omega)]
  have data : (fun k : Fin 4096 => ReducedSource.limb b (a.pos n+2+k.val)) =
      (fun k : Fin 4096 => ReducedSource.limb b' (a.pos n+2+k.val)) :=
    funext fun k => body _ (by omega)
  rw [data]

theorem header_independent (h : parse b = some a)
    (g : parse b' = some a') (body : SameBody b b') :
    a.job.cols = a'.job.cols ∧ calculate b = calculate b' := by
  have cols : a.job.cols = a'.job.cols := by
    dsimp only [ReducedSource.Image.job]
    apply congrArg (fun g : Fin 32 → Array Masks.Stripe => Array.ofFn g)
    funext c
    apply congrArg (fun g : Fin 4096 → Masks.Stripe => Array.ofFn g)
    funext t
    exact block_independent (parsed h) (parsed g) body _
      (by unfold ReducedSource.count; omega)
  refine ⟨cols,?_⟩
  rw [calculate,calculate,h,g,Option.map_some,Option.map_some,predicted,predicted,cols]

private theorem stripped_column (job : Masks.Job) (tops e : Words) :
    DenseWindow.column job tops e = DenseWindow.column (stripped job.cols) tops e := by
  funext wr x
  unfold DenseWindow.column
  split
  · apply congrArg DenseWindow.product8
    funext k
    rfl
  · rfl

/-- Holding the physical body, tops and challenge words fixed fixes the
products. In particular the saved cap and binary handle cannot supply
any factor. Their separate identity comparisons are still required. -/
theorem products_independent (h : parse b = some a) (g : parse b' = some a')
    (body : SameBody b b') (tops : a.tops = a'.tops) (ch : a.challenges = a'.challenges) :
    a.products = a'.products ∧ produce b = produce b' := by
  have cols := (header_independent h g body).1
  have rows : a.row = a'.row := by
    funext wr
    unfold ReducedSource.Image.row
    rw [stripped_column a.job,stripped_column a'.job,cols,tops,ch]
  have eq : a.products = a'.products := by
    rw [ReducedSource.is_frame a,ReducedSource.is_frame a',rows]
  exact ⟨eq,by rw [(produced h).1,(produced g).1,eq]⟩

theorem column_word (h : Parsed b a) (t : Nat) (col : j < 32)
    (row : r < 2^24) :
    DensePriorSource.BaseFFT.columns (stripped a.job.cols) t j r = reference b a.pos t j r := by
  have inside : ∀ k, k < 2^24 →
      DensePriorSource.BaseFFT.decode (DensePriorSource.BaseFFT.source (stripped a.job.cols) j) k =
        physicalColumn b a.pos j k := by
    intro k lt
    exact congrArg Native.fromRaw (expanded h col lt).2.2.2.2
  dsimp only [DensePriorSource.BaseFFT.columns]
  rw [DensePriorSource.BaseFFT.cached,DensePriorSource.BaseFFT.stored,DensePriorSource.BaseFFT.sample,
    DensePriorSource.BaseFFT.run_exact _ _ _ _ _ (DensePriorSource.BaseFFT.point_grid t) DenseOffsets.root _ row,
    DenseOffsets.point,local_value 24 _ _ _ inside]
  all_goals rfl

theorem physical_leaves (h : Parsed b a) :
    leaves a.job.cols = DenseGather.leafAt (reference b a.pos) := by
  funext t
  unfold leaves DensePriorSource.BaseFFT.leaves DenseGather.leafAt
  apply congrArg (fun f : Fin 64 → Word => List.ofFn f)
  funext k
  exact column_word h _ (by omega) (by omega)

/-- The query selects a coset with its low bit. The sibling evaluation
is adjacent to the first evaluation of its column in the hash input. -/
theorem joint (h : Parsed b a) (lt : i < 2^24) :
    let t := DenseWhir.tree DenseBoundary.base i
    t = (i%2)*2^23 + i/2 ∧
    leaves a.job.cols t = DenseGather.pack (DenseGather.raw (reference b a.pos) i) ∧
    leaves a.job.cols t = List.ofFn (fun k : Fin 64 =>
      reference b a.pos (i%2) (k.val/2) ((k.val%2)*2^23 + i/2)) := by
  dsimp only
  rw [physical_leaves h,DenseShuffle.geometry,DenseGather.transpose _ lt]
  refine ⟨rfl,rfl,?_⟩
  unfold DenseGather.leafAt
  rw [(DenseGather.address lt).1,(DenseGather.address lt).2]

theorem from_cosets (h : Parsed b a) :
    predicted a = cosetCap (reference b a.pos) 0 ++ cosetCap (reference b a.pos) 1 := by
  have flat : predicted a = half (leaves a.job.cols) 0 ++ half (leaves a.job.cols) 1 :=
    join_two a.job.cols
  rw [flat,physical_leaves h,natural_coset,natural_coset]

theorem recomputed (h : Parsed b a) :
    predicted a = DenseCanopy.cap (DenseGather.leafAt (reference b a.pos)) 20 ∧
    (predicted a).length = 128 ∧
    DensePaths.Bound (DenseGather.leafAt (reference b a.pos)) 20 (predicted a) := by
  rw [predicted,commit,DensePriorSource.Tree.cap_eq,physical_leaves h]
  exact ⟨rfl,DenseCanopy.length ..,DenseCanopy.bound _ _⟩

/-! ## Request and authoritative parent

The two files are observations, not parameters choosing an ID. The
independent first-dispatch input is compared byte for byte, including
its length. All later headers, frames and owner snapshots are checked
by the existing recovery at the batch read from the file.
-/

structure Request where
  idLE64 : Buf
  wordsLE32 : Buf

variable {req : Request} {raw : Buf} {f : File} {s : Source} {z : Layout}
  {inputs : ReducedSource.Inputs} {k : Nat}

def selected (u : Request) (file : File) : Bool :=
  match file.programs[0]? with
  | none => false
  | some p => decide (u.idLE64 = bytesOf [1,0] ∧ file.batch = 1 ∧
      p.nd.length = 3886 ∧ u.wordsLE32 = bytesOf p.nd)

theorem selection (ok : selected req f = true) :
    req.idLE64 = bytesOf [1,0] ∧ req.idLE64.length = 8 ∧
    f.batch = 1 ∧ f.archive.batch = 1 ∧
    ∃ p, f.programs[0]? = some p ∧ p.nd.length = 3886 ∧
      req.wordsLE32 = p.entry.input.tape ∧ req.wordsLE32.length = 15544 ∧
      ReleaseStream.le32 req.wordsLE32 = some p.nd := by
  unfold selected at ok
  cases h : f.programs[0]? with
  | none => rw [h] at ok; contradiction
  | some p =>
    rw [h] at ok
    obtain ⟨ident,batch,len,nd⟩ := of_decide_eq_true ok
    refine ⟨ident,by rewrite [ident]; rfl,batch,batch,p,rfl,len,nd,?_,?_⟩
    · rw [nd,byte_length,len]
    · rw [nd,ReleaseStream.le32_eq,words_bytes]

theorem dispatch (align : Aligned f s z) (first : f.batch = 1)
    {p : Program} (pos : f.programs[i]? = some p) :
    let tag : Word := if i = 0 then 0 else if i = 1 then 1 else 2
    p.ownerId = i ∧ headerOK 1 tag p.entry ∧
    p.frame.take 2 = [1,0] ∧ SourceReadback.frameId p.launch = some 1 ∧
    p.owner.take 8 = [0x43393046,1,0] ++ wide p.binary.toNat ++
      [if i < 2 then 0 else 1,1,0] ∧
    f.archive.calls[i]? = some p.entry ∧
    f.archive.snapshots[i]? = some (i,bytesOf p.owner) ∧
    f.frames[i]? = some p.launch := by
  intro tag
  obtain ⟨validP,owner,call,_,snap,frame⟩ := ordinal align pos
  rw [first] at validP
  simp only [Program.ok,decide_eq_true_eq] at validP
  obtain ⟨_,_,hdr,_,_,words,_,prefixOK⟩ := validP
  have splitFrame := (List.take_append_drop 2 p.frame).symm
  rw [words] at splitFrame
  refine ⟨owner,hdr,words,?_,prefixOK,call,snap,frame⟩
  exact (congrArg (fun xs => SourceReadback.frameId (bytesOf xs)) splitFrame).trans
    (SourceReadback.read_limbs 1 (p.frame.drop 2))

/-- The first ID is forced even without the parent selection test.
Identity compares every word, including the two binary-handle limbs. -/
theorem forced_batch (h : Parsed b a) (owner : Identity f s i a) :
    f.batchLo = 1 ∧ f.batchHi = 0 ∧ f.batch = 1 := by
  have front := h.shape.2.2.2.2.2.1
  rw [owner.2.2.2.2.2] at front
  have lo : f.batchLo = 1 := congrArg (fun xs : Words => atWord xs 2) front
  have hi : f.batchHi = 0 := congrArg (fun xs : Words => atWord xs 3) front
  refine ⟨lo,hi,?_⟩
  rw [File.batch,lo,hi]
  all_goals decide +kernel

/-- The parent also forces the full setup/register/challenge bank on
any successful independent replay, even one using other supplied logs. -/
theorem forced_bank (align : Aligned f s z) :
    extractBank s.bridge.input.tape = some s.key ∧
    f.producer.take 512 = setup ∧ (f.producer.drop 512).take 99 = s.owner.registers ∧
    (f.producer.drop 611).take 42 = Statement.challenges (draw s.owner s.winner) ∧
    ∀ (key : Recorded.Bank) (ys : List Recorded.Item) (y : Recorded.Portion),
      Recorded.parent key ys s.bridge.input.tape = some y → key = s.key := by
  obtain ⟨src,_,caps,regs,ch,middle,_,splitTape⟩ := bounded align.prep align.bank
  have key : extractBank s.bridge.input.tape = some s.key := by
    refine extract_iff.mpr ⟨f.producer,src,align.prep.usable,?_⟩
    rw [splitTape,List.take_left]
  exact ⟨key,caps,regs,ch,fun _ _ _ pass => Option.some.inj ((forced_input pass).symm.trans key)⟩

/-! ## Ordered sequence reader

Each returned pair retains the unchanged image and the computed bytes.
The 192 product words are computed once in projectJob. The reference
does not come from the cut. Lookup ordinals may be interleaved.
-/

abbrev Series := List (Image × Buf)
def references (ys : Series) : List Buf := ys.map Prod.snd
def capsOf (ys : Series) : Components := ys.map fun x => predicted x.1
abbrev Result := File × Source × Layout × Series

def compareJob (a : Image) (w out : Words) : Option (Image × Buf) :=
  if w.take 8 = a.tops ∧ (w.drop 8).take 128 = a.cap ∧ itEvals w = out then
    some (a,bytesOf out)
  else none

def projectJob (f : File) (s : Source) (z : Layout) (i : Nat) (src : ByteArray) :
    Option (Image × Buf) := do
  let a ← parse src
  let _k ← locate f i
  let w ← z.it[i]?
  if Identity f s i a then compareJob a w a.products else none

structure Bound (f : File) (s : Source) (z : Layout) (i : Nat) (b : ByteArray)
    (k : Nat) (a : Image) : Prop where
  decoded : parse b = some a
  start : locate f i = some k
  owner : Identity f s i a
  cut : ∃ w, z.it[i]? = some w ∧ agrees a w

theorem projected_job {data : Buf} (ok : projectJob f s z i b = some (a,data)) :
    data = bytesOf a.products ∧ ∃ k, Bound f s z i b k a := by
  unfold projectJob at ok
  obtain ⟨src,dec,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨idx,found,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,atW,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i own
    unfold compareJob at h
    split at h
    · rename_i fit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl,idx,dec,found,own,w,atW,fit⟩
    · contradiction
  · contradiction

def collect (f : File) (s : Source) (z : Layout) : Nat → ReducedSource.Inputs → Option Series
  | _, [] => some []
  | _, none :: _ => none
  | start, some b :: rest => do
    let x ← projectJob f s z start b
    let ys ← collect f s z (start+1) rest
    return x :: ys

variable {ys : Series}

theorem collected {start : Nat} (ok : collect f s z start inputs = some ys) :
    inputs.length = ys.length ∧
    ∀ i < ys.length, ∃ (b : ByteArray) (k : Nat) (a : Image), inputs[i]? = some (some b) ∧
      ys[i]? = some (a,bytesOf a.products) ∧ Bound f s z (start+i) b k a := by
  induction inputs generalizing start ys with
  | nil =>
    rw [collect,Option.some.injEq] at ok
    subst ys
    exact ⟨rfl,by simp⟩
  | cons src tail ih =>
    cases src with
    | none => rw [collect] at ok; contradiction
    | some src =>
      rw [collect] at ok
      obtain ⟨⟨x,data⟩,one,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest,read,ret⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj ret
      obtain ⟨len,atPos⟩ := ih read
      obtain ⟨out,k,bound⟩ := projected_job one
      subst data
      refine ⟨by rw [List.length_cons,List.length_cons,len],?_⟩
      intro i lt
      cases i with
      | zero => exact ⟨src,k,x,rfl,rfl,bound⟩
      | succ i =>
        rw [List.length_cons] at lt
        obtain ⟨t,j,y,atT,atY,h⟩ := atPos i (Nat.lt_of_succ_lt_succ lt)
        rw [show start + i.succ = start+1+i by omega]
        exact ⟨t,j,y,atT,atY,h⟩

def checkSources (req : Request) (raw : Buf) (inputs : ReducedSource.Inputs) : Option Result := do
  let f ← load raw
  if selected req f then
    let (s,z) ← recover f
    if inputs.length = z.it.length ∧ 0 < inputs.length ∧ inputs.length ≤ 8 ∧
        (f.launches.filter isIT).length = inputs.length ∧
        s.owner.tops.flatten.Pairwise (fun x y => x.toNat < y.toNat) then
      let ys ← collect f s z 0 inputs
      return (f,s,z,ys)
    else none
  else none

structure Coverage (req : Request) (raw : Buf) (inputs : ReducedSource.Inputs) (f : File)
    (s : Source) (z : Layout) (ys : Series) : Prop where
  parent : load raw = some f
  request : selected req f = true
  decoded : recover f = some (s,z)
  aligned : Aligned f s z
  sorted : s.owner.tops.flatten.Pairwise (fun x y => x.toNat < y.toNat)
  lengths : inputs.length = ys.length ∧ ys.length = z.it.length ∧
    ys.length = s.owner.standalone.length ∧
    (f.launches.filter isIT).length = ys.length ∧ 0 < ys.length ∧ ys.length ≤ 8
  each : ∀ i < ys.length, ∃ (b : ByteArray) (k : Nat) (a : Image), inputs[i]? = some (some b) ∧
    ys[i]? = some (a,bytesOf a.products) ∧ Bound f s z i b k a

theorem covered (ok : checkSources req raw inputs = some (f,s,z,ys)) :
    Coverage req raw inputs f s z ys := by
  unfold checkSources at ok
  obtain ⟨file,read,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i sel
    obtain ⟨⟨u,l⟩,recov,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i sizes
      obtain ⟨out,got,ret⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨eqF,rest⟩ := Prod.mk.inj (Option.some.inj ret)
      obtain ⟨eqS,rest⟩ := Prod.mk.inj rest
      obtain ⟨eqZ,eqY⟩ := Prod.mk.inj rest
      subst f s z ys
      have align := recovered recov
      obtain ⟨len,each⟩ := collected got
      obtain ⟨_,_,_,_,n,_⟩ := align.parts.counts
      obtain ⟨l1,l2,l3,l4,l5⟩ := sizes
      refine ⟨read,sel,recov,align,l5,?_,?_⟩
      · exact ⟨len,len.symm.trans l1,(len.symm.trans l1).trans n,l4.trans len,
          by rw [← len]; exact l2,by rw [← len]; exact l3⟩
      · simpa only [Nat.zero_add] using each
    · contradiction
  · contradiction

/-- A parent used by another reader is the same file precisely when
its independently loaded bytes agree. This does not identify runs. -/
theorem same_parent {other : Buf} {g : File}
    (ok : checkSources req raw inputs = some (f,s,z,ys)) (read : load other = some g) :
    raw = other ↔ f = g := by
  have one := (covered ok).parent
  constructor
  · rintro rfl
    exact Option.some.inj (one.symm.trans read)
  · rintro rfl
    exact lossless one read

theorem same_request {other : Request} {u : Source} {l : Layout} {ds : Series}
    (ok : checkSources req raw inputs = some (f,s,z,ys))
    (ok' : checkSources other raw inputs = some (f,u,l,ds)) :
    req = other ∧ s = u ∧ z = l ∧ ys = ds := by
  obtain ⟨i,_,_,_,p,h,_,nd,_⟩ := selection (covered ok).request
  obtain ⟨i',_,_,_,p',h',_,nd',_⟩ := selection (covered ok').request
  have eq := Option.some.inj (h.symm.trans h')
  subst p'
  have same : req = other := by
    have ids := i.trans i'.symm
    have tape := nd.trans nd'.symm
    cases req
    cases other
    exact congrArg₂ Request.mk ids tape
  subst other
  have e := (Prod.mk.inj (Option.some.inj (ok.symm.trans ok'))).2
  exact ⟨rfl,(Prod.mk.inj e).1,Prod.mk.inj (Prod.mk.inj e).2⟩

theorem all_frames (ok : checkSources req raw inputs = some (f,s,z,ys))
    {frame : Buf} (atF : f.frames[i]? = some frame) :
    SourceReadback.frameId frame = some 1 := by
  have c := covered ok
  have first := (selection c.request).2.2.1
  rw [File.frames,List.getElem?_map] at atF
  obtain ⟨p,pos,eq⟩ := Option.map_eq_some_iff.mp atF
  rw [← eq]
  exact (dispatch c.aligned first pos).2.2.2.1

/-- These two negatives apply before any successful verifier replay.
The unrelated file or frame remains part of its attempt. -/
theorem foreign_parent (src : load raw = some f)
    (bad : f.batch ≠ 1 ∨ ∃ i : Nat, ∃ frame, f.frames[i]? = some frame ∧
      SourceReadback.frameId frame ≠ some 1) :
    checkSources req raw inputs = none := by
  cases ok : checkSources req raw inputs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,ds⟩ := out
    have e := Option.some.inj (src.symm.trans (covered ok).parent)
    subst file
    rcases bad with wrong | ⟨_,_,pos,wrong⟩
    · exact False.elim (wrong (selection (covered ok).request).2.2.1)
    · exact False.elim (wrong (all_frames ok pos))

theorem original_slot (ok : checkSources req raw inputs = some (f,s,z,ys))
    (hit : inputs[i]? = some (some b)) :
    (limb b 8).toNat = i ∧ limb b 2 = 1 ∧ limb b 3 = 0 ∧
    ∃ (k : Nat) (a : Image), ys[i]? = some (a,bytesOf a.products) ∧ Bound f s z i b k a := by
  have c := covered ok
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [c.lengths.1] at lt
  obtain ⟨t,j,x,pos,out,h⟩ := c.each i lt
  have eq := Option.some.inj (Option.some.inj (hit.symm.trans pos))
  subst t
  have seq := h.owner.2.1
  rw [(parsed h.decoded).bytes] at seq
  obtain ⟨lo,hi,_⟩ := first_words h.decoded
  exact ⟨seq,lo,hi,j,x,out,h⟩

theorem no_repeated_file (ok : checkSources req raw inputs = some (f,s,z,ys))
    (left : inputs[i]? = some (some b)) (right : inputs[j]? = some (some b)) : i = j :=
  (original_slot ok left).1.symm.trans (original_slot ok right).1

theorem reject_slot (bad : inputs[i]? = some none ∨
    ∃ src, inputs[i]? = some (some src) ∧
      (parse src = none ∨ (limb src 8).toNat ≠ i ∨ limb src 2 ≠ 1 ∨ limb src 3 ≠ 0)) :
    checkSources req raw inputs = none := by
  cases ok : checkSources req raw inputs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,ds⟩ := out
    exfalso
    rcases bad with missing | ⟨src,hit,err⟩
    · have c := covered ok
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp missing
      rw [c.lengths.1] at lt
      obtain ⟨_,_,_,pos,_⟩ := c.each i lt
      rw [missing] at pos
      cases pos
    · obtain ⟨seq,lo,hi,_,_,_,h⟩ := original_slot ok hit
      rcases err with no | wrong | wrong | wrong
      · rw [h.decoded] at no
        contradiction
      · exact wrong seq
      · exact wrong lo
      · exact wrong hi

def sequenceNumber (l : Words) := (atWord l 6).toNat

theorem row_sequence (small : i < 8) : sequenceNumber (lookupRow i) = i := by
  change (BitVec.ofNat 32 i).toNat = i
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem distinct {xs : List Nat}
    (size : xs.toFinset.card = xs.length) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.toFinset_cons,List.length_cons] at size
    have absent : x ∉ xs.toFinset := by
      intro present
      rw [Finset.insert_eq_of_mem present] at size
      have le := List.toFinset_card_le xs
      omega
    rw [Finset.card_insert_of_notMem absent] at size
    exact List.nodup_cons.mpr ⟨fun h => absent (List.mem_toFinset.mpr h),ih (Nat.succ.inj size)⟩

/-- Every reduced I/T launch occurs exactly once and has a source.
The measured program-1 cuts determine the number of files.
The position in the inventory can differ from the sequence number. -/
theorem launch_series (c : Coverage req raw inputs f s z ys) :
    let order := (f.launches.filter isIT).map sequenceNumber
    order.toFinset = Finset.range ys.length ∧ order.Nodup := by
  intro order
  obtain ⟨_,_,_,len,_,lim⟩ := c.lengths
  have width : order.length = ys.length := by
    dsimp only [order]
    rw [List.length_map,len]
  have sub : Finset.range ys.length ⊆ order.toFinset := by
    intro n mem
    have small := Finset.mem_range.mp mem
    obtain ⟨_,_,_,_,_,h⟩ := c.each n small
    have atL := (located h.start).2.2
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨lookupRow n,
      List.mem_filter.mpr ⟨List.mem_of_getElem? atL,rfl⟩,row_sequence (small.trans_le lim)⟩
  have eq : Finset.range ys.length = order.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_range,← width]
    exact List.toFinset_card_le _
  refine ⟨eq.symm,?_⟩
  apply distinct
  rw [← eq,Finset.card_range,width]

theorem reverse_lookup {l : Words} (ok : checkSources req raw inputs = some (f,s,z,ys))
    (atL : f.launches[k]? = some l) (kind : isIT l = true) :
    let i := sequenceNumber l
    i < ys.length ∧ l = lookupRow i ∧ occurrences f i = [k] ∧ f.archive.launch < k ∧
    ∃ (b : ByteArray) (a : Image), inputs[i]? = some (some b) ∧
      ys[i]? = some (a,bytesOf a.products) ∧ Bound f s z i b k a := by
  intro i
  have c := covered ok
  have lt : i < ys.length := by
    apply Finset.mem_range.mp
    rw [← (launch_series c).1]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,
      List.mem_filter.mpr ⟨List.mem_of_getElem? atL,kind⟩,rfl⟩)
  obtain ⟨src,j,x,hit,out,h⟩ := c.each i lt
  obtain ⟨only,after,atJ⟩ := located h.start
  have zip : (l,k) ∈ f.launches.zipIdx := by
    apply List.mem_of_getElem? (i := k)
    rw [List.getElem?_zipIdx,atL]
    simp
  have tag : atWord l 6 = w32 i := by
    simp only [w32,i,sequenceNumber,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have mem : k ∈ occurrences f i := by
    unfold ReducedSource.occurrences
    apply List.mem_map.mpr
    refine ⟨(l,k),List.mem_filter.mpr ⟨zip,?_⟩,rfl⟩
    change (isIT l && atWord l 6 == w32 i) = true
    rw [kind,tag,beq_self_eq_true]
    all_goals rfl
  rw [only,List.mem_singleton] at mem
  subst j
  exact ⟨lt,Option.some.inj (atL.symm.trans atJ),only,after,src,x,hit,out,h⟩

/-! ## The owner, ordered product window and prior cap on the same tape -/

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

theorem recorded_slice (align : Aligned f s z)
    (h : Bound f s z i b k a) :
    capSlice s.bridge.input.tape (z.cursor s i) = bytesOf a.cap := by
  obtain ⟨xs,hit,_,cap,_⟩ := h.cut
  obtain ⟨_,wire,_,_,_⟩ := it_slice align hit
  obtain ⟨u,v,cut,pre,size⟩ := ReducedCommitment.window cap
  rw [capSlice,wire,Layout.cursor,← List.drop_drop,List.drop_left,cut,
    List.append_assoc,List.drop_left' pre,List.append_assoc,List.take_left' size]

/-- Independently specified header. No field is obtained from the
candidate image. The list selections are proved present below. -/
def parentHeader (f : File) (s : Source) (i : Nat) : Words :=
  [0x53493946,1,1,0,1] ++ wide s.handle.toNat ++
    [255,w32 i,16777216,32,4096,8,42] ++
    (s.owner.tops[i]?).getD [] ++ (f.producer.drop 611).take 42 ++
    (s.owner.standalone[i]?).getD []

theorem full_header (align : Aligned f s z) (bd : Bound f s z i b k a) :
    f.batchLo = 1 ∧ f.batchHi = 0 ∧
    s.owner.tops[i]? = some a.tops ∧ s.owner.standalone[i]? = some a.cap ∧
    a.challenges = (f.producer.drop 611).take 42 ∧
    a.header = parentHeader f s i ∧ (parentHeader f s i).length = 192 := by
  obtain ⟨lo,hi,_⟩ := forced_batch (parsed bd.decoded) bd.owner
  obtain ⟨_,_,_,ch,tops,cap,hdr,_⟩ := job_identity align bd
  have drawn := (forced_bank align).2.2.2.1
  have eq : a.header = parentHeader f s i := by
    rw [hdr,ReducedSource.expected,lo,hi,parentHeader,tops,cap,Option.getD_some,Option.getD_some,drawn]
    all_goals rfl
  exact ⟨lo,hi,tops,cap,ch.trans drawn.symm,eq,
    (congrArg List.length eq.symm).trans (first_words bd.decoded).2.2.1⟩

/-- The output of the optional Rust reference_first test is a separate
observation. It never supplies words to the Lean job or the parent.
Missing or malformed sources cannot match a missing output. -/
def compareReference (src : ByteArray) (result : Option Buf) : Bool :=
  match produce src with
  | none => false
  | some data => decide (result = some data)

theorem reference_iff (align : Aligned f s z) (bd : Bound f s z i b k a)
    (result : Option Buf) :
    compareReference b result = true ↔
      result = some (((bytesOf f.producer).drop (z.cursor s i + 552)).take 768) := by
  simp only [compareReference,(produced bd.decoded).1,← align.link,(bridge_bytes align bd).1,
    decide_eq_true_eq]

theorem reference_output (align : Aligned f s z) (bd : Bound f s z i b k a)
    {data : Buf} (pass : compareReference b (some data) = true) :
    data.length = 768 ∧ ReleaseStream.le32 data = some a.products ∧
    (s.bridge.input.tape.drop (z.cursor s i + 552)).take 768 = data := by
  have eq := Option.some.inj ((reference_iff align bd _).mp pass)
  rw [← align.link,(bridge_bytes align bd).1] at eq
  rw [eq]
  exact ⟨(evaluation bd.decoded).2.2.1,(produced bd.decoded).2,(bridge_bytes align bd).1⟩

/-- Evaluate even a incomplete list without using parent, logs or success
flags. Missing or invalid files keep their positions. -/
def standaloneOutputs (ins : ReducedSource.Inputs) : List (Option Buf) :=
  ins.map (fun src => src.bind produce)

theorem output_order (ok : checkSources req raw inputs = some (f,s,z,ys)) :
    standaloneOutputs inputs = (references ys).map some := by
  have c := covered ok
  apply List.ext_getElem
  · simp only [standaloneOutputs,references,List.length_map,c.lengths.1]
  intro p hp hq
  have lt : p < ys.length := by
    rw [references,List.length_map,List.length_map] at hq
    exact hq
  obtain ⟨src,j,x,hit,pos,bd⟩ := c.each p lt
  have one : (standaloneOutputs inputs)[p]? = some (some (bytesOf x.products)) := by
    rw [standaloneOutputs,List.getElem?_map,hit,Option.map_some]
    change some (produce src) = _
    rw [(produced bd.decoded).1]
  have two : ((references ys).map some)[p]? = some (some (bytesOf x.products)) := by
    rw [references,List.getElem?_map,List.getElem?_map,pos,Option.map_some,Option.map_some]
  have same := one.trans two.symm
  rw [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,Option.some.injEq] at same
  exact same

theorem ordered (ok : checkSources req raw inputs = some (f,s,z,ys))
    (lt : i < s.owner.standalone.length) :
    ∃ (t : ByteArray) (j : Nat) (x : Image),
      inputs[i]? = some (some t) ∧ Bound f s z i t j x ∧
      x.tape = t ∧ x.header = parentHeader f s i ∧
      produce t = some (bytesOf x.products) ∧
      (references ys)[i]? = some (bytesOf x.products) ∧
      x.products.length = 192 ∧
      capSlice (bytesOf f.producer) (z.cursor s i) = bytesOf x.cap ∧
      ((bytesOf f.producer).drop (z.cursor s i + 552)).take 768 = bytesOf x.products ∧
      ∃ ws, z.ordered[s.owner.machines+i]? = some ws ∧
        ws.take 8 = x.tops ∧ (ws.drop 8).take 128 = x.cap ∧ itEvals ws = x.products ∧
        z.cursor s (i+1) = z.cursor s i + (bytesOf ws).length := by
  have c := covered ok
  obtain ⟨t,j,x,hit,pos,bd⟩ := c.each i (by rw [c.lengths.2.2.1]; exact lt)
  obtain ⟨_,_,_,_,_,hdr,_⟩ := full_header c.aligned bd
  refine ⟨t,j,x,hit,bd,(parsed bd.decoded).bytes,hdr,(produced bd.decoded).1,?_,
    ReducedSource.width x,?_,?_⟩
  · rw [references,List.getElem?_map,pos,Option.map_some]
  · rw [← c.aligned.link]
    exact recorded_slice c.aligned bd
  · rw [← c.aligned.link]
    exact bridge_bytes c.aligned bd

/-- A valid single-job source is still rejected if any of its 192
header words belongs to a different owner, sequence or draw. -/
theorem mixed_header (parent : load raw = some f) (src : recover f = some (s,z))
    (hit : inputs[i]? = some (some b)) (dec : parse b = some a)
    (bad : a.header ≠ parentHeader f s i) : checkSources req raw inputs = none := by
  cases ok : checkSources req raw inputs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,ds⟩ := out
    have ef := Option.some.inj (parent.symm.trans (covered ok).parent)
    subst file
    obtain ⟨eu,el⟩ := Prod.mk.inj (Option.some.inj (src.symm.trans (covered ok).decoded))
    subst u l
    obtain ⟨_,_,_,_,x,_,bd⟩ := original_slot ok hit
    have same := Option.some.inj (dec.symm.trans bd.decoded)
    subst x
    exact False.elim (bad (full_header (covered ok).aligned bd).2.2.2.2.2.1)

/-! ## Full bridge comparison

Use the existing independent tree, owner replacement, refill and
whole-wire separation. Each predicted cap uses only the columns of
the image retained at its original ordinal. -/

open ReducedCommitment (old unique_caps separate pair_words replaceOwner restore)

def check (req : Request) (raw : Buf) (inputs : ReducedSource.Inputs) : Option Result := do
  let (f,s,z,ys) ← checkSources req raw inputs
  if bytesOf (proposed s z (capsOf ys)) = s.bridge.input.tape then some (f,s,z,ys)
  else none

theorem checked (ok : check req raw inputs = some (f,s,z,ys)) :
    checkSources req raw inputs = some (f,s,z,ys) ∧
    bytesOf (proposed s z (capsOf ys)) = s.bridge.input.tape := by
  unfold check at ok
  obtain ⟨⟨file,u,l,ds⟩,src,test⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at test
  split at test
  · rename_i wire
    obtain ⟨ef,e⟩ := Prod.mk.inj (Option.some.inj test)
    obtain ⟨es,e⟩ := Prod.mk.inj e
    obtain ⟨ez,ey⟩ := Prod.mk.inj e
    subst file u l ds
    exact ⟨src,wire⟩
  · contradiction

theorem predict_at (src : checkSources req raw inputs = some (f,s,z,ys))
    (hit : inputs[i]? = some (some b)) (dec : parse b = some a) :
    (capsOf ys)[i]? = some (predicted a) := by
  obtain ⟨_,_,_,_,x,pos,bd⟩ := original_slot src hit
  have same := Option.some.inj (dec.symm.trans bd.decoded)
  subst x
  rw [capsOf,List.getElem?_map,pos,Option.map_some]

theorem all_cuts (ok : check req raw inputs = some (f,s,z,ys)) :
    capsOf ys = z.it.map old := by
  obtain ⟨src,wire⟩ := checked ok
  have c := covered src
  have len : (capsOf ys).length = ys.length := by rw [capsOf,List.length_map]
  refine unique_caps (c.lengths.2.1.symm.trans len.symm) ?_ (separate c.aligned wire).2
  intro p lt
  obtain ⟨t,_,x,hit,_,bd⟩ := c.each p (by rw [len] at lt; exact lt)
  obtain ⟨w,place,_,saved,_⟩ := bd.cut
  refine ⟨w,predicted x,place,predict_at src hit bd.decoded,?_⟩
  rw [old,saved,(recomputed (parsed bd.decoded)).2.1,(first_words bd.decoded).2.2.2.2.2]

theorem regenerated (ok : check req raw inputs = some (f,s,z,ys))
    (hit : inputs[i]? = some (some b)) (bd : Bound f s z i b k a) :
    (capsOf ys)[i]? = some (predicted a) ∧ predicted a = a.cap ∧
    s.owner.standalone[i]? = some (predicted a) := by
  have pos := predict_at (checked ok).1 hit bd.decoded
  obtain ⟨w,place,_,saved,_⟩ := bd.cut
  have actual := pos
  rw [all_cuts ok,List.getElem?_map,place,Option.map_some,Option.some.injEq,old,saved] at actual
  exact ⟨pos,actual.symm,bd.owner.2.2.2.1.trans (congrArg some actual)⟩

theorem saved_cuts (src : checkSources req raw inputs = some (f,s,z,ys)) :
    s.owner.standalone = z.it.map old := by
  have cov := covered src
  obtain ⟨_,two,three,_⟩ := cov.lengths
  apply List.ext_getElem
  · rw [List.length_map,← two,three]
  intro p hp hq
  obtain ⟨_,_,x,_,_,bound⟩ := cov.each p (by rw [three]; exact hp)
  obtain ⟨w,place,_,cap,_⟩ := bound.cut
  have left := bound.owner.2.2.2.1
  have right : (z.it.map old)[p]? = some x.cap := by
    rw [List.getElem?_map,place,Option.map_some,old,cap]
  have eq := left.trans right.symm
  rw [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,Option.some.injEq] at eq
  exact eq

theorem registered (ok : check req raw inputs = some (f,s,z,ys)) :
    rebuilt s.owner (capsOf ys) = s.owner := by
  have eq := (all_cuts ok).trans (saved_cuts (checked ok).1).symm
  rw [eq]
  all_goals rfl

theorem owner_wire (ok : check req raw inputs = some (f,s,z,ys)) :
    f.archive.snapshots[1]? = some (1,bytesOf (BankReadback.encode f.archive.batch
      s.handle (rebuilt s.owner (capsOf ys)))) ∧
    f.archive.handles[1]? = some s.handle ∧
    f.archive.memoryPrograms[f.archive.launch]? = some (some 1) ∧
    SearchAt f.archive (rebuilt s.owner (capsOf ys)) s.winner ∧
    Statement.challengeOK s.key.bankHeader (rebuilt s.owner (capsOf ys)).seed
      (lo s.winner) (hi s.winner) = true ∧
    proposed s z (capsOf ys) = f.producer := by
  obtain ⟨src,wire⟩ := checked ok
  have align := (covered src).aligned
  have prep := align.prep
  have tape := congrArg wordsOf (wire.trans align.link)
  rw [words_bytes,words_bytes,Option.some.injEq] at tape
  rw [registered ok,← prep.encoded]
  exact ⟨prep.ownerAt,prep.binary,prep.role,prep.report,prep.recomputed,tape⟩

/-- Each successful comparison has a concrete sequence, lookup launch,
source block, bridge byte window, and all sixteen subtree digests. -/
theorem sequence (ok : check req raw inputs = some (f,s,z,ys))
    (lt : i < s.owner.standalone.length) :
    ∃ (t : ByteArray) (j : Nat) (x : Image),
      inputs[i]? = some (some t) ∧ parse t = some x ∧
      Bound f s z i t j x ∧
      occurrences f i = [j] ∧ f.archive.launch < j ∧
      f.launches[j]? = some (lookupRow i) ∧
      x.challenges = Statement.challenges (draw (rebuilt s.owner (capsOf ys)) s.winner) ∧
      (capsOf ys)[i]? = some (predicted x) ∧ s.owner.standalone[i]? = some (predicted x) ∧
      calculate t = some (predicted x) ∧
      (s.owner.standalone.map CommitmentBook.App.pair)[i]? =
        some ([2,8] ++ half (leaves x.job.cols) 0 ++ [8] ++ half (leaves x.job.cols) 1) ∧
      capSlice (bytesOf f.producer) (z.cursor s i) = bytesOf (predicted x) ∧
      (s.bridge.input.tape.drop (z.cursor s i + 552)).take 768 = bytesOf x.products ∧
      DensePaths.Bound (DenseGather.leafAt (reference t x.pos)) 20 (predicted x) := by
  have cov := covered (checked ok).1
  obtain ⟨t,j,x,hit,_,bd⟩ := cov.each i (by rw [cov.lengths.2.2.1]; exact lt)
  obtain ⟨atCap,eq,owned⟩ := regenerated ok hit bd
  obtain ⟨occ,after,launch⟩ := located bd.start
  have ext := (job_identity cov.aligned bd).2.2.2.1
  refine ⟨t,j,x,hit,bd.decoded,bd,occ,after,launch,?_,atCap,owned,?_,?_,?_,
    (bridge_bytes cov.aligned bd).1,
    (recomputed (parsed bd.decoded)).2.2⟩
  · rw [registered ok]
    exact ext
  · rw [calculate,bd.decoded,Option.map_some]
  · rw [List.getElem?_map,owned,Option.map_some,predicted,pair_words]
  · rw [← cov.aligned.link,eq]
    exact recorded_slice cov.aligned bd

/-- At the measured parent offset the two separately constructed
cosets have the same order as the two records in the registration. -/
theorem parent_cosets (ok : check req raw inputs = some (f,s,z,ys))
    (hit : inputs[i]? = some (some b)) (bd : Bound f s z i b k a) :
    let left := cosetCap (reference b a.pos) 0
    let right := cosetCap (reference b a.pos) 1
    capSlice s.bridge.input.tape (z.cursor s i) = bytesOf left ++ bytesOf right ∧
    (s.owner.standalone.map CommitmentBook.App.pair)[i]? =
      some ([2,8] ++ left ++ [8] ++ right) ∧
    (bytesOf left).length = 256 ∧ (bytesOf right).length = 256 := by
  dsimp only
  obtain ⟨_,eq,owned⟩ := regenerated ok hit bd
  have srcShape := parsed bd.decoded
  have align := (covered (checked ok).1).aligned
  refine ⟨?_,?_,?_,?_⟩
  · rw [recorded_slice align bd,← eq,from_cosets srcShape,append_bytes]
  · rw [List.getElem?_map,owned,Option.map_some,predicted,pair_words,physical_leaves srcShape,
      natural_coset,natural_coset]
  · rw [byte_length,← natural_coset,half_size]
  · rw [byte_length,← natural_coset,half_size]

/-- Both the product replay and the commitment come from the very same
image. This preserves the complete optional result for arbitrary supplied
logs, including a rejecting walk. No successful replay is postulated. -/
theorem ordered_reader (ok : check req raw inputs = some (f,s,z,ys))
    (hit : inputs[i]? = some (some b)) (bd : Bound f s z i b k a) :
    ∃ xs, z.ordered[s.owner.machines+i]? = some xs ∧
      z.cursor s (i+1) = z.cursor s i + (bytesOf xs).length ∧
      itView xs = ⟨a.tops,predicted a,[],[],[]⟩ ∧
      ∀ q : Standalone, replayIT q s.key.challenges xs =
        DenseWhir.replay ⟨a.tops,predicted a,[],[],[]⟩ a.challenges a.products xs
          q.calls q.reads q.actions := by
  have align := (covered (checked ok).1).aligned
  have eq := (regenerated ok hit bd).2.1
  obtain ⟨xs,ord,tops,cap,evals,next⟩ := (bridge_bytes align bd).2
  have view : itView xs = ⟨a.tops,predicted a,[],[],[]⟩ := by
    rw [itView,tops,cap,eq]
  refine ⟨xs,ord,next,view,?_⟩
  intro q
  rw [replayIT,view,evals,bd.owner.2.2.2.2.1]

theorem sender (ok : check req raw inputs = some (f,s,z,ys)) :
    ∃ p d, f.programs[1]? = some p ∧ f.programs[2]? = some d ∧
      p.entry = s.fromCall ∧ d.entry = s.bridge ∧ p.binary = s.handle ∧ p.ownerId = 1 ∧
      bytesOf p.owner = bytesOf (BankReadback.encode f.archive.batch s.handle
        (rebuilt s.owner (capsOf ys))) ∧ d.nd = proposed s z (capsOf ys) ∧
      DispatchExit.joined p.entry d.entry = true := by
  have align := (covered (checked ok).1).aligned
  obtain ⟨p,d,hp,hd,left,right,bin,role,snap,_,_,nd,_,_,joined⟩ := host_pair align
  rw [registered ok,← align.prep.encoded,(owner_wire ok).2.2.2.2.2]
  exact ⟨p,d,hp,hd,left,right,bin,role,snap,nd,joined⟩

/-- Schedule association still requires the independent driver journal.
The preceding app supplies the input to the reduced sender. -/
theorem scheduled_parent {C B K A : Type} {w : LogReadback.Context C B K A}
    (ok : check req raw inputs = some (f,s,z,ys))
    (assoc : associated w f.archive f.frames = true) :
    w.bound.app.id = 1 ∧ f.batch = w.bound.app.id ∧
    ∃ v u d tail, rowsOf w = v :: u :: d :: tail ∧
      v.task = .app ∧ u.task = .unrolled v.product.body ∧ d.task = .bridge u.product.body ∧
      f.frames[1]? = some (u.frame f.batch) ∧ f.frames[2]? = some (d.frame f.batch) ∧
      s.fromCall.input = DispatchRecord.row w.bound.app w.engine.fsv u ∧
      s.bridge.input = DispatchRecord.row w.bound.app w.engine.fsv d ∧
      proposed s z (capsOf ys) = w.engine.fsv.input .bridge u.product.body := by
  rw [(owner_wire ok).2.2.2.2.2]
  have c := covered (checked ok).1
  have h := scheduled c.aligned assoc
  exact ⟨h.1.symm.trans (selection c.request).2.2.1,h⟩

/-- Pinpoint a failed whole-wire check once all original source
comparisons have passed. Either direction uses the actual ordered cuts. -/
theorem mismatch_iff (src : checkSources req raw inputs = some (f,s,z,ys)) :
    check req raw inputs = none ↔
      ∃ i t j x, inputs[i]? = some (some t) ∧ Bound f s z i t j x ∧ predicted x ≠ x.cap := by
  constructor
  · intro failed
    by_contra noConflict
    have c := covered src
    have agree : capsOf ys = s.owner.standalone := by
      apply List.ext_getElem
      · rw [capsOf,List.length_map,c.lengths.2.2.1]
      intro p hp hq
      obtain ⟨t,j,x,hit,_,bd⟩ := c.each p (by rw [c.lengths.2.2.1]; exact hq)
      have same : predicted x = x.cap := by
        by_contra unlike
        exact noConflict ⟨p,t,j,x,hit,bd,unlike⟩
      have pos := predict_at src hit bd.decoded
      rw [same,← bd.owner.2.2.2.1,List.getElem?_eq_getElem hp,
        List.getElem?_eq_getElem hq,Option.some.injEq] at pos
      exact pos
    have wire : bytesOf (proposed s z (capsOf ys)) = s.bridge.input.tape := by
      have self : replaceOwner s s.owner.standalone = s := rfl
      rw [agree,proposed,self,saved_cuts src,restore,c.aligned.link,c.aligned.full]
      all_goals rfl
    unfold check at failed
    rw [src] at failed
    change (if bytesOf (proposed s z (capsOf ys)) = s.bridge.input.tape then
      some (f,s,z,ys) else none) = none at failed
    rw [ite_eq_left wire] at failed
    contradiction
  · rintro ⟨_,_,_,_,hit,bd,bad⟩
    cases result : check req raw inputs with
    | none => rfl
    | some out =>
      obtain ⟨file,u,l,ds⟩ := out
      have eq := Option.some.inj (src.symm.trans (checked result).1)
      obtain ⟨ef,e⟩ := Prod.mk.inj eq
      obtain ⟨es,e⟩ := Prod.mk.inj e
      obtain ⟨ez,ey⟩ := Prod.mk.inj e
      subst file u l ds
      exact (bad (regenerated result hit bd).2.1).elim

/-! ## Independent logs and the original reduced reader -/

variable {logs : LogsBySeq} {ps : List Part} {items : List Recorded.Item} {q : Readout}

theorem bank_entry (ok : checkSources req raw inputs = some (f,s,z,ys))
    (join : attach 0 (references ys) logs = some ps) (lt : i < ys.length) :
    ∃ (t : ByteArray) (j : Nat) (x : Image) (log : LogReadback.Files),
      inputs[i]? = some (some t) ∧ logs[i]? = some (some log) ∧
      Bound f s z i t j x ∧ ps[i]? = some (materialize i x log) ∧
      part s (materialize i x log) = some (item i x log) := by
  obtain ⟨src,j,y,hit,res,bound⟩ := (covered ok).each i lt
  obtain ⟨data,log,atD,atL,atP⟩ := (attached join).2.2 i
    (by rw [references,List.length_map]; exact lt)
  rw [references,List.getElem?_map,res,Option.map_some,Option.some.injEq] at atD
  change bytesOf y.products = data at atD
  rw [← atD,Nat.zero_add] at atP
  exact ⟨src,j,y,log,hit,atL,bound,atP,to_bank bound.owner log⟩

abbrev ReplayResult := File × Source × List Recorded.Item × Readout

def replaySources (req : Request) (raw : Buf) (inputs : ReducedSource.Inputs) (logs : LogsBySeq) :
    Option ReplayResult := do
  let (_,_,_,ys) ← check req raw inputs
  let parts ← attach 0 (references ys) logs
  ParentCapture.replay raw parts

theorem replay_sources (ok : replaySources req raw inputs logs = some (f,s,items,q)) :
    ∃ ys ps, check req raw inputs = some (f,s,fromReader q,ys) ∧
      attach 0 (references ys) logs = some ps ∧
      ParentCapture.replay raw ps = some (f,s,items,q) ∧ Report f.archive ps s items q := by
  unfold replaySources at ok
  obtain ⟨⟨file,u,l,ds⟩,found,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨parts,joined,pass⟩ := Option.bind_eq_some_iff.mp h
  have c := covered (checked found).1
  change ParentCapture.replay raw parts = some (f,s,items,q) at pass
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
    obtain ⟨⟨w,otherItems,r⟩,_,test⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at test
    split at test
    · rename_i same
      have lay := (Prod.mk.inj (Option.some.inj (c.decoded.symm.trans read))).2
      have last := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj test)).2).2).2
      exact lay.trans (same.trans (congrArg fromReader last))
    · contradiction
  subst l
  exact ⟨ds,parts,found,joined,pass,report⟩

/-- Whole-reader consequences require a real host call and successful
private log replay. The bank itself was already forced by recovery. -/
theorem actual_reader {g : OpeningTrace.Frame}
    (run : replaySources req raw inputs logs = some (f,s,items,q))
    (host : g.call = s.fromCall) :
    g.params = OpeningTrace.target 0 ∧ V33.Pinned.digest g.params = V33.Pinned.unrolled ∧
    f.producer = framed g q ∧
    ReducedReader.parse (Recorded.reader items) g f.producer = some q ∧
    ReducedReader.message g q.body = s.owner.message ∧ guardMemory g q = true ∧
    Memory g q ∧ Continuation.AllMachines (Recorded.table items) g q ∧
    NC1.scan 4095 0 (q.cuts.bins.map Prod.snd) = some q.body.size ∧
    (∀ i, (fromReader q).cursor s i = LogReadback.offset g q i) ∧
    autoParent items s.bridge.input.tape = some (s.key,portion q) ∧
    inputs.length = q.body.it.length ∧ logs.length = q.body.it.length ∧
    q.body.size ≤ 4095 ∧ SuffixWire.nonce q.last.lo q.last.hi = s.winner := by
  obtain ⟨ds,parts,found,joined,pass,rep⟩ := replay_sources run
  obtain ⟨_,params,digest⟩ := prepared_frame rep.source host
  obtain ⟨fr,dec,mem,mach,scan,off⟩ := ParentCapture.production pass host
  obtain ⟨msg,guardOK⟩ := reader_guard rep host
  obtain ⟨_,_,len,lim,_,winner⟩ := BankReadback.whole rep
  obtain ⟨ll,lp,_⟩ := attached joined
  have n := (covered (checked found).1).lengths.1
  rw [references,List.length_map] at ll lp
  exact ⟨params,digest,fr,dec,msg,guardOK,mem,mach,scan,off,(independently_bound rep).2.1,
    n.trans (lp.trans len),ll.symm.trans (lp.trans len),lim,winner⟩

/-- Identify the precise item consumed by the counted call, down to
the original source, original log, regenerated payload and ordered
proof cursor. In particular the witness for ReadAt cannot float free
of the source comparison, even for equal products at different slots. -/
theorem actual_component (run : replaySources req raw inputs logs = some (f,s,items,q))
    {x : RetainedEpilogue.Counted.Call Piece} (hit : q.body.it[i]? = some x) :
    ∃ (t : ByteArray) (j : Nat) (y : Image) (log : LogReadback.Files) (v : Recorded.Checked),
      inputs[i]? = some (some t) ∧ logs[i]? = some (some log) ∧
      Bound f s (fromReader q) i t j y ∧ y.header = parentHeader f s i ∧
      calculate t = some (predicted y) ∧ produce t = some (bytesOf y.products) ∧
      x.after = factors y.tops (predicted y) y.products ∧
      q.body.order[s.owner.machines+i]? = some x ∧
      (CPU.indices q.cuts.bins)[s.owner.machines+i]? = some (.inits_and_teardowns,i) ∧
      (s.bridge.input.tape.drop ((fromReader q).cursor s i)).take log.proof.length =
        log.proof ∧
      (s.bridge.input.tape.drop ((fromReader q).cursor s i + 552)).take 768 =
        bytesOf y.products ∧
      Recorded.ReadAt s.key items s.bridge.input.tape (portion q) i (item i y log) x v ∧
      DenseWhir.replay ⟨y.tops,predicted y,[],[],[]⟩ y.challenges y.products
        (LogReadback.payload x) v.log.calls v.log.reads v.log.actions = some v.fold ∧
      DenseWhir.finished v.fold.s = true ∧
      DenseWhir.matchEvents v.fold.s log.starts log.events = true := by
  obtain ⟨ds,parts,found,joined,_,rep⟩ := replay_sources run
  have src := (checked found).1
  have c := covered src
  obtain ⟨_,u,v,_,_,_,_,_,mem,read,ord,idx,_,result⟩ := BankReadback.occurrence rep hit
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp mem
  obtain ⟨t,j,y,log,atT,atL,bd,atP,entry⟩ :=
    bank_entry src joined (i := i) (by rw [c.lengths.2.2.1]; exact lt)
  obtain ⟨p,atB,partB⟩ := (assembled rep.records).2 i u read.item
  have same := Option.some.inj (atB.symm.trans atP)
  subst p
  have used := Option.some.inj (partB.symm.trans entry)
  subst u
  have eq := (regenerated found atT bd).2.1
  have loc : (fromReader q).it[i]? = some (LogReadback.payload x) :=
    (LogReadback.table_at hit).2.1
  obtain ⟨xs,atX,_,_,sameReplay⟩ := ordered_reader found atT bd
  have payloadEq := Option.some.inj (atX.symm.trans (it_slice c.aligned loc).1)
  subst xs
  refine ⟨t,j,y,log,v,atT,atL,bd,(full_header c.aligned bd).2.2.2.2.2.1,?_,
    (produced bd.decoded).1,?_,ord,idx,?_,(bridge_bytes c.aligned bd).1,read,?_,
    read.checked.finished,read.checked.events⟩
  · rw [calculate,bd.decoded,Option.map_some]
  · rw [eq]
    exact result
  · rw [cursor_eq]
    exact read.atCursor
  · rw [← sameReplay v.log]
    exact read.checked.replay

/-! ## Checks shared with the caller

The first two statements require neither commitment regeneration nor
private component logs. A second reader can transport the conclusions
by using exactly raw and ParentCapture.load (see same_parent). -/

theorem acquisition (ok : checkSources req raw inputs = some (f,s,z,ys)) :
    raw = bytesOf (wide raw.length ++ f.body) ∧
    ParentCapture.project raw = some (f.archive,s,z) ∧
    decodeCalls (f.programs.map Program.bytes) = some f.archive.calls ∧
    f.cuts = z.cuts ∧ f.producer = z.stream s ∧
    f.batch = 1 ∧
    ∃ l, f.launches[f.archive.launch]? = some l ∧ refAt l = some 1 ∧
      memoryAt l = some 1 ∧ atWord l 0 = 0 ∧ (atWord l 1).toNat = 1 ∧
      atWord l 2 = 1 ∧ (atWord l 3).toNat = 1 := by
  have c := covered ok
  refine ⟨wire_exact c.parent,?_,entry_list f.programs,c.aligned.lengths,c.aligned.full,
    (selection c.request).2.2.1,launch_owner c.aligned⟩
  unfold ParentCapture.project
  refine Option.bind_eq_some_iff.mpr ⟨f,c.parent,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨(s,z),c.decoded,rfl⟩

theorem application_input {C B K A : Type} {w : LogReadback.Context C B K A}
    (ok : checkSources req raw inputs = some (f,s,z,ys))
    (assoc : associated w f.archive f.frames = true) :
    w.bound.app.id = 1 ∧ req.idLE64 = bytesOf (wide w.bound.app.id.toNat) ∧
    req.wordsLE32 = bytesOf w.bound.app.nd ∧ w.bound.app.nd.length = 3886 ∧
    ∃ v u d rest, rowsOf w = v :: u :: d :: rest ∧ v.task = .app ∧
      u.task = .unrolled v.product.body ∧ d.task = .bridge u.product.body ∧
      f.frames[0]? = some (v.frame 1) ∧
      wordsOf s.fromCall.input.tape = some (w.engine.fsv.input .unrolled v.product.body) ∧
      wordsOf s.bridge.input.tape = some (w.engine.fsv.input .bridge u.product.body) := by
  have c := covered ok
  obtain ⟨idfile,_,_,batch,p,pos,len,nd,_⟩ := selection c.request
  obtain ⟨id,v,u,d,rest,shape,app,red,bridge,_,_,_,_,entered,forwarded⟩ :=
    caller c.aligned.prep assoc
  have first := id.symm.trans batch
  have head : (rowsOf w)[0]? = some v := by simp [shape]
  unfold associated at assoc
  obtain ⟨snap,_⟩ := Bool.and_eq_true_iff.mp assoc
  obtain ⟨hf,_,tape,_⟩ := DispatchRecord.occurrence snap head
  rw [first] at hf
  have atCall := (ordinal c.aligned pos).2.2.1
  rw [List.getElem?_map,atCall,Option.map_some,Option.bind_some,app] at tape
  change wordsOf (bytesOf p.nd) = some w.bound.app.nd at tape
  rw [words_bytes,Option.some.injEq] at tape
  refine ⟨first,?_,?_,tape ▸ len,v,u,d,rest,shape,app,red,bridge,hf,entered,forwarded⟩
  · rw [first]
    exact idfile
  · change req.wordsLE32 = bytesOf p.nd at nd
    exact nd.trans (congrArg bytesOf tape)

/-- Even with an independently chosen list of other raw sources, the
diagnostic source reader cannot reuse this parent. It requires at
least one original header and relates that header to this very file. -/
theorem diagnostic_sources (ok : checkSources req raw inputs = some (f,s,z,ys))
    (others : ReducedSource.Inputs) : ReducedSource.checkSources raw others = none := by
  cases seen : ReducedSource.checkSources raw others with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,refs⟩ := out
    have old := ReducedSource.covered seen
    have same := Option.some.inj ((covered ok).parent.symm.trans old.parent)
    subst file
    obtain ⟨_,_,_,_,pos,_⟩ := old.lengths
    obtain ⟨_,_,_,_,_,oldSlot⟩ := old.each 0 pos
    have front := (ReducedSource.parsed oldSlot.decoded).shape.2.2.2.2.2.1
    rw [oldSlot.owner.2.2.2.2.2] at front
    have low : f.batchLo = 0x50607080 := congrArg (fun xs : Words => atWord xs 2) front
    have c := covered ok
    obtain ⟨_,_,_,_,_,slot⟩ := c.each 0 c.lengths.2.2.2.2.1
    have one := (forced_batch (parsed slot.decoded) slot.owner).1
    rw [one] at low
    exact False.elim ((by decide +kernel : (1 : Word) ≠ 0x50607080) low)

/-- The diagnostic terminal reader is intentionally incompatible with
these very parent bytes. A new terminal reader must do its own checks. -/
theorem diagnostic_terminal {bundle : TerminalReturn.Bundle}
    (ok : checkSources req bundle.parent inputs = some (f,s,z,ys))
    (release : Bool) (wire : Buf) : TerminalReturn.read release wire bundle = none := by
  cases seen : TerminalReturn.read release wire bundle with
  | none => rfl
  | some out =>
    obtain ⟨four,cert,joined⟩ := out
    have linked := (TerminalReturn.paired seen).1
    have same := Option.some.inj ((covered ok).parent.symm.trans linked.load)
    have old : f.batch = TerminalReturn.testBatch := by rw [same]; exact linked.join.1
    have conflict := (selection (covered ok).request).2.2.1.symm.trans old
    exact False.elim ((by decide +kernel : (1 : BitVec 64) ≠ TerminalReturn.testBatch) conflict)

private theorem paired_position {xs : List Words} {rs : List Observed.StartRow}
    {l : Words} {row : Observed.StartRow}
    (left : xs[k]? = some l) (right : rs[k]? = some row) : (l,row) ∈ xs.zip rs := by
  induction xs generalizing rs k with
  | nil => simp at left
  | cons x xs ih =>
    cases rs with
    | nil => simp at right
    | cons y tail =>
      cases k with
      | zero =>
        have hx : x = l := Option.some.inj left
        have hy : y = row := Option.some.inj right
        subst x y
        exact List.mem_cons_self
      | succ k =>
        exact List.mem_cons_of_mem _ (ih (rs := tail) (k := k) left right)

/-- The reduced owner search and this specific zero-bit lookup are
different starts in the same decoded inventory. The absolute event
references, including verification, are kept even at zero bits.
No ordering of workers or disjointness of seed values is used. -/
theorem lookup_events (align : Aligned f s z) (bd : Bound f s z i b k a) :
    ∃ (rs : List Observed.StartRow) (es : List Observed.Event) (v j : Nat)
      (row : Observed.StartRow) (v' j' : Nat) (n : UInt64) (ns : List Nat) (ps : List (Option Nat)),
      EventWire.checkPair f.archive.starts f.archive.events = some (rs,es) ∧
      rs[f.archive.launch]? = some ⟨List.ofFn s.owner.seed,19,2,some v,some j⟩ ∧
      f.archive.launch < k ∧ f.launches[k]? = some (lookupRow i) ∧
      rs[k]? = some row ∧ row.bits = 0 ∧
      (StartWire.refs rs)[2*f.archive.launch]? = some v ∧
      (StartWire.refs rs)[2*f.archive.launch+1]? = some j ∧
      (StartWire.refs rs)[2*k]? = some v' ∧ (StartWire.refs rs)[2*k+1]? = some j' ∧
      v < j ∧ v' < j' ∧ j < es.length ∧ j' < es.length ∧ (StartWire.refs rs).Nodup ∧
      es[v']? = some (.verification row.seed n 0) ∧
      es[j']? = some (.search row.seed 0 ns ps n) ∧ ns.length = 1 ∧ ps.length = 1 ∧
      ps[0]? = some (some n.toNat) := by
  obtain ⟨rs,es,v,j,pair,owner,pv,pj,lt,le,nd⟩ := launch_position align.prep
  obtain ⟨rs',es',pair',_,_,len,each⟩ := rows_exact align.inventory
  obtain ⟨er,ee⟩ := Prod.mk.inj (Option.some.inj (pair.symm.trans pair'))
  subst rs' es'
  obtain ⟨_,after,launch⟩ := located bd.start
  obtain ⟨atK,_⟩ := List.getElem?_eq_some_iff.mp launch
  rw [len] at atK
  let row := rs[k]'atK
  have pos : rs[k]? = some row := List.getElem?_eq_getElem atK
  have good := each _ (paired_position launch pos)
  change launchOK f.programs.length es (lookupRow i) row = true at good
  obtain ⟨inv,events⟩ := EventWire.paired pair
  have mem := List.mem_of_getElem? pos
  obtain ⟨v',j',n,ns,ps,ver,rep,atV,atJ⟩ := events row mem
  obtain ⟨v0,j0,ev,ej,_,_,_,less,endJ⟩ := (StartWire.inventory_iff.mp inv).2.1 row mem
  have veq := Option.some.inj (ver.symm.trans ev)
  have jeq := Option.some.inj (rep.symm.trans ej)
  subst v0 j0
  obtain ⟨rv,rj⟩ := StartWire.references inv pos
  rw [ver] at rv
  rw [rep] at rj
  simp only [launchOK,lookupRow,rep,atJ,decide_eq_true_eq] at good
  have zero : row.bits = 0 := good.2.1.symm
  have width : ns.length = 1 := by
    have eq := good.2.2.2.1
    rw [zero,ite_eq_left (by decide : 0 ≤ (16 : Nat))] at eq
    exact eq
  rw [zero] at atV atJ
  exact ⟨rs,es,v,j,row,v',j',n,ns,ps,pair,owner,after,launch,pos,zero,pv,pj,rv,rj,
    lt,less,le,endJ,nd,atV,atJ,width,good.2.2.2.2.1.trans width,good.2.2.2.2.2.2.1⟩

/-! ## Logical reference cost

This is the logical forest for a complete source comparison, including
the case where the regenerated caps disagree. Repeated source jobs are
separate calls. No inference about actual issued work or budget. -/

def forest : Series → DenseJournal.Call Components
  | [] => DenseJournal.fixed []
  | x :: rest =>
    DenseJournal.nextCall (DenseDepot.tree (leaves x.1.job.cols)) fun cap =>
      DenseJournal.nextCall (forest rest) fun cs => DenseJournal.fixed (cap :: cs)

theorem forest_checked (ds : Series) {m : Nat} (room : 64 ≤ m+10) :
    DenseJournal.Checked m (forest ds) := by
  induction ds with
  | nil => rw [forest]; exact DenseJournal.constant ..
  | cons x rest ih =>
    rw [forest]
    have width : ∀ t, (leaves x.1.job.cols t).length = 64 :=
      DenseGather.width (DensePriorSource.BaseFFT.columns (stripped x.1.job.cols))
    have tree : DenseJournal.Checked m (DenseDepot.tree (leaves x.1.job.cols)) :=
      DenseDepot.grove width room 20 (List.range 16)
    apply DenseJournal.compose tree
    intro cap
    apply DenseJournal.compose ih
    exact fun _ => DenseJournal.constant ..

theorem forest_value (ds : Series) :
    (forest ds DenseDispatch.concrete).value = capsOf ds := by
  induction ds with
  | nil => rfl
  | cons x rest ih =>
    rw [forest]
    change (DenseDepot.tree (leaves x.1.job.cols) DenseDispatch.concrete).value ::
      (forest rest DenseDispatch.concrete).value = predicted x.1 :: capsOf rest
    rw [ReducedCommitment.tree_value,ih]
    all_goals rfl

theorem forest_count (ds : Series) (H : DenseDispatch.Oracle) :
    (forest ds H).log.length = 33554416 * ds.length := by
  induction ds with
  | nil => rfl
  | cons x rest ih =>
    rw [forest]
    have len : (DenseDepot.tree (leaves x.1.job.cols) H).log.length = 33554416 := by
      have n := DenseBranches.count (leaves x.1.job.cols) 20 H (List.range 16)
      rw [List.length_range] at n
      exact n.2
    change ((DenseDepot.tree (leaves x.1.job.cols) H).log ++ ((forest rest H).log ++ [])).length =
      33554416 * (rest.length + 1)
    rw [List.append_nil,List.length_append,len,ih,Nat.mul_succ,Nat.add_comm]

theorem exact_reference_count (src : checkSources req raw inputs = some (f,s,z,ys))
    (H : DenseDispatch.Oracle) :
    let n := s.owner.standalone.length
    0 < n ∧ n ≤ 8 ∧ inputs.length = n ∧ (f.launches.filter isIT).length = n ∧
    (references ys).length = n ∧ (forest ys H).log.length = 33554416*n ∧
    (forest ys DenseDispatch.concrete).value = capsOf ys := by
  obtain ⟨one,_,three,four,pos,lim⟩ := (covered src).lengths
  exact ⟨three ▸ pos,three ▸ lim,one.trans three,four.trans three,
    by rw [references,List.length_map,three],by rw [forest_count,three],forest_value _⟩

/-! ## Failures remain at their original ordinals -/

theorem reject_request (wrong : req.idLE64 ≠ bytesOf [1,0] ∨
    req.wordsLE32.length ≠ 15544 ∨
    ∃ (file : File) (p : Program), load raw = some file ∧ file.programs[0]? = some p ∧
      req.wordsLE32 ≠ bytesOf p.nd) : checkSources req raw inputs = none := by
  cases ok : checkSources req raw inputs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,ds⟩ := out
    have c := covered ok
    obtain ⟨id,_,_,_,p,pos,_,nd,len,_⟩ := selection c.request
    exfalso
    rcases wrong with bad | bad | ⟨g,x,read,hit,bad⟩
    · exact bad id
    · exact bad len
    · have ef := Option.some.inj (c.parent.symm.trans read)
      subst g
      have ex := Option.some.inj (pos.symm.trans hit)
      subst x
      exact bad nd

theorem rejected_source (bad : checkSources req raw inputs = none) :
    check req raw inputs = none ∧ replaySources req raw inputs logs = none := by
  have fail : check req raw inputs = none := by
    unfold check
    rw [bad]
    all_goals rfl
  refine ⟨fail,?_⟩
  unfold replaySources
  rw [fail]
  all_goals rfl

theorem replay_after_check (found : check req raw inputs = some (f,s,z,ys)) :
    replaySources req raw inputs logs =
      (attach 0 (references ys) logs).bind (ParentCapture.replay raw) := by
  unfold replaySources
  rw [found]
  all_goals rfl

theorem failed_replay (found : check req raw inputs = some (f,s,z,ys)) :
    replaySources req raw inputs logs = none ↔
      attach 0 (references ys) logs = none ∨
      ∃ ps, attach 0 (references ys) logs = some ps ∧ ParentCapture.replay raw ps = none := by
  rw [replay_after_check found]
  cases attach 0 (references ys) logs <;> simp

theorem missing_log (absent : logs[i]? = some none ∨ logs.length ≠ inputs.length) :
    replaySources req raw inputs logs = none := by
  cases run : replaySources req raw inputs logs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,xs,r⟩ := out
    obtain ⟨ds,_,found,joined,_⟩ := replay_sources run
    obtain ⟨length,_,each⟩ := attached joined
    exfalso
    rcases absent with gap | bad
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp gap
      obtain ⟨_,_,_,someLog,_⟩ := each i (by rw [length]; exact lt)
      rw [gap] at someLog
      cases someLog
    · apply bad
      rw [← length,references,List.length_map,(covered (checked found).1).lengths.1]

/-- Retain even pending or failed requests, their private work records,
incomplete source lists, and the two observed request files separately.
Completion records a publication observation. It is neither inferred
from byte equality nor an attestation of authorization. -/
structure Attempt (T : Type) where
  prior : ReducedSource.Attempt T
  idFile : Option Buf
  wordsFile : Option Buf
  complete : Bool

variable {T : Type}

def assess (t : Attempt T) : Attempt T × Option ReplayResult :=
  (t,if t.complete then do
    let id ← t.idFile
    let ws ← t.wordsFile
    let parent ← t.prior.trial.capture
    replaySources ⟨id,ws⟩ parent t.prior.sources t.prior.records
  else none)

theorem unfinished (t : Attempt T) (bad : t.complete = false ∨ t.idFile = none ∨
    t.wordsFile = none ∨ t.prior.trial.capture = none) :
    assess t = (t,none) := by
  cases done : t.complete with
  | false => simp [assess,done]
  | true =>
    rw [done] at bad
    cases id : t.idFile with
    | none => simp [assess,done,id]
    | some rawId =>
      cases words : t.wordsFile with
      | none => simp [assess,done,id,words]
      | some nd =>
        have absent : t.prior.trial.capture = none := by simpa [id,words] using bad
        simp [assess,done,id,words,absent]

theorem assessed {t : Attempt T} (ok : (assess t).2 = some (f,s,items,q)) :
    t.complete = true ∧ t.idFile = some (bytesOf [1,0]) ∧
    ∃ (parent : Buf) (ws : Buf) (p : Program) (ds : Series) (parts : List Part),
      t.wordsFile = some ws ∧ t.prior.trial.capture = some parent ∧
      load parent = some f ∧ f.programs[0]? = some p ∧ ws = bytesOf p.nd ∧
      check ⟨bytesOf [1,0],ws⟩ parent t.prior.sources = some (f,s,fromReader q,ds) ∧
      attach 0 (references ds) t.prior.records = some parts ∧
      ParentCapture.replay parent parts = some (f,s,items,q) ∧
      Report f.archive parts s items q := by
  dsimp only [assess] at ok
  split at ok
  · rename_i done
    obtain ⟨rawId,idFile,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ws,wordFile,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨parent,capture,run⟩ := Option.bind_eq_some_iff.mp more
    change replaySources ⟨rawId,ws⟩ parent t.prior.sources t.prior.records =
      some (f,s,items,q) at run
    obtain ⟨ds,parts,found,joined,pass,rep⟩ := replay_sources run
    have c := covered (checked found).1
    obtain ⟨idEq,_,_,_,p,atP,_,nd,_⟩ := selection c.request
    change rawId = bytesOf [1,0] at idEq
    subst rawId
    exact ⟨done,idFile,parent,ws,p,ds,parts,wordFile,capture,c.parent,atP,nd,found,joined,pass,rep⟩
  · contradiction

theorem retained (ts : List (Attempt T)) (j : Nat) :
    (ts.map assess).map Prod.fst = ts ∧
    (ts.map assess).length = ts.length ∧
    (ts.map assess)[j]? = (ts[j]?).map assess ∧
    (ts.map assess).map (fun t => t.1.prior.trial.original) =
      ts.map (fun t => t.prior.trial.original) := by
  refine ⟨?_,by rw [List.length_map],by rw [List.getElem?_map],?_⟩
  · rw [List.map_map]
    change ts.map id = ts
    exact List.map_id ts
  · rw [List.map_map]
    all_goals rfl

#print axioms FirstBatchSource.wellFormed
#print axioms FirstBatchSource.instWellFormed
#print axioms FirstBatchSource.valid
#print axioms FirstBatchSource.parse
#print axioms eachGood
#print axioms FirstBatchSource.Parsed
#print axioms FirstBatchSource.parsed
#print axioms FirstBatchSource.extent
#print axioms FirstBatchSource.wrong_size
#print axioms FirstBatchSource.exact_length
#print axioms FirstBatchSource.short_input
#print axioms FirstBatchSource.read_cell
#print axioms FirstBatchSource.produce
#print axioms FirstBatchSource.produced
#print axioms FirstBatchSource.first_words
#print axioms FirstBatchSource.wrong_id
#print axioms FirstBatchSource.diagnostic_or_mixed
#print axioms FirstBatchSource.diagnostic_rejected
#print axioms FirstBatchSource.no_fallback
#print axioms FirstBatchSource.evaluation
#print axioms FirstBatchSource.calculate
#print axioms FirstBatchSource.address
#print axioms FirstBatchSource.expanded
#print axioms FirstBatchSource.set_columns
#print axioms FirstBatchSource.cut_independent
#print axioms FirstBatchSource.block_independent
#print axioms FirstBatchSource.header_independent
#print axioms stripped_column
#print axioms FirstBatchSource.products_independent
#print axioms FirstBatchSource.column_word
#print axioms FirstBatchSource.physical_leaves
#print axioms FirstBatchSource.joint
#print axioms FirstBatchSource.from_cosets
#print axioms FirstBatchSource.recomputed
#print axioms FirstBatchSource.Request
#print axioms FirstBatchSource.selected
#print axioms FirstBatchSource.selection
#print axioms FirstBatchSource.dispatch
#print axioms FirstBatchSource.forced_batch
#print axioms FirstBatchSource.forced_bank
#print axioms FirstBatchSource.Series
#print axioms FirstBatchSource.references
#print axioms FirstBatchSource.capsOf
#print axioms FirstBatchSource.Result
#print axioms FirstBatchSource.compareJob
#print axioms FirstBatchSource.projectJob
#print axioms FirstBatchSource.Bound
#print axioms FirstBatchSource.projected_job
#print axioms FirstBatchSource.collect
#print axioms FirstBatchSource.collected
#print axioms FirstBatchSource.checkSources
#print axioms FirstBatchSource.Coverage
#print axioms FirstBatchSource.covered
#print axioms FirstBatchSource.same_parent
#print axioms FirstBatchSource.same_request
#print axioms FirstBatchSource.all_frames
#print axioms FirstBatchSource.foreign_parent
#print axioms FirstBatchSource.original_slot
#print axioms FirstBatchSource.no_repeated_file
#print axioms FirstBatchSource.reject_slot
#print axioms FirstBatchSource.sequenceNumber
#print axioms FirstBatchSource.row_sequence
#print axioms distinct
#print axioms FirstBatchSource.launch_series
#print axioms FirstBatchSource.reverse_lookup
#print axioms FirstBatchSource.bridge_bytes
#print axioms FirstBatchSource.job_identity
#print axioms FirstBatchSource.recorded_slice
#print axioms FirstBatchSource.parentHeader
#print axioms FirstBatchSource.full_header
#print axioms FirstBatchSource.compareReference
#print axioms FirstBatchSource.reference_iff
#print axioms FirstBatchSource.reference_output
#print axioms FirstBatchSource.standaloneOutputs
#print axioms FirstBatchSource.output_order
#print axioms FirstBatchSource.ordered
#print axioms FirstBatchSource.mixed_header
#print axioms FirstBatchSource.check
#print axioms FirstBatchSource.checked
#print axioms FirstBatchSource.predict_at
#print axioms FirstBatchSource.all_cuts
#print axioms FirstBatchSource.regenerated
#print axioms FirstBatchSource.saved_cuts
#print axioms FirstBatchSource.registered
#print axioms FirstBatchSource.owner_wire
#print axioms FirstBatchSource.sequence
#print axioms FirstBatchSource.parent_cosets
#print axioms FirstBatchSource.ordered_reader
#print axioms FirstBatchSource.sender
#print axioms FirstBatchSource.scheduled_parent
#print axioms FirstBatchSource.mismatch_iff
#print axioms FirstBatchSource.bank_entry
#print axioms FirstBatchSource.ReplayResult
#print axioms FirstBatchSource.replaySources
#print axioms FirstBatchSource.replay_sources
#print axioms FirstBatchSource.actual_reader
#print axioms FirstBatchSource.actual_component
#print axioms FirstBatchSource.acquisition
#print axioms FirstBatchSource.application_input
#print axioms FirstBatchSource.diagnostic_sources
#print axioms FirstBatchSource.diagnostic_terminal
#print axioms paired_position
#print axioms FirstBatchSource.lookup_events
#print axioms FirstBatchSource.forest
#print axioms FirstBatchSource.forest_checked
#print axioms FirstBatchSource.forest_value
#print axioms FirstBatchSource.forest_count
#print axioms FirstBatchSource.exact_reference_count
#print axioms FirstBatchSource.reject_request
#print axioms FirstBatchSource.rejected_source
#print axioms FirstBatchSource.replay_after_check
#print axioms FirstBatchSource.failed_replay
#print axioms FirstBatchSource.missing_log
#print axioms FirstBatchSource.Attempt
#print axioms FirstBatchSource.assess
#print axioms FirstBatchSource.unfinished
#print axioms FirstBatchSource.assessed
#print axioms FirstBatchSource.retained

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.FirstBatchSource
