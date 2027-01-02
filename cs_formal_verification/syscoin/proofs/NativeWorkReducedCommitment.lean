import NativeWorkReducedSource
import NativeWorkReducedCapture
import NativeWorkReducedBank
import NativeWorkReducedRead
import NativeWorkAppDensePriorSource
import NativeWorkAppDenseGather
import NativeWorkAppDenseShuffle
import NativeWorkAppDenseSerialFFT
import NativeWorkAppDenseReference
import NativeWorkAppDenseStride
import NativeWorkAppDenseInterleave
import NativeWorkAppDenseCanopy
import NativeWorkAppDensePaths
import NativeWorkAppDenseBranches
import NativeWorkAppDenseDepot
import NativeWorkAppDenseJournal
import NativeWorkAppMasks
import NativeWorkAppCommitment
import NativeWorkAppWitness
import NativeWorkAppCells
import NativeWorkMemoryCells
import NativeWorkAppDenseBoundary
import NativeWorkAppDenseWhir
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseOffsets
import NativeWorkReducedRecorded
import NativeWorkReducedLog

/-!
FF09 v33. Lean 4.35.0. 7051d5d1567035cbf4e3880b0fe091664a27adcb.
Additional import NativeWorkReducedSource, SHA-256
cbb503457a2084dd17f9e9c033635b9be531e88a761d6f3dfa5795358ea95601.
F9IS v1 as in reduced_source_test.patch, SHA-256
4df45a2b813f5fac17db5668dbf7f7fe6ade8b3dd26e462ea8f33dcd8bb241b8.

Reduced Unrolled, dispatch 1, standalone family 255. The Rust proof job
compares a new tree with the joined cap from the earlier memory pass.
The capture between build_witness and prove contains that EARLIER cap.
Compute the new tree from the physical columns alone. Check the result
against the original bridge ND at the measured cuts. The existing reader
separately checks the header, owner, challenge, products and launch rows.

Source crosswalk at this revision
* circuit_defs/unrolled_circuits/inits_and_teardowns/src/lib.rs and
  cs/src/gkr_compiler/inits_and_teardowns.rs give an unpacked 24-bit
  trace, eight sets, two value limbs then two timestamp limbs per set,
  zero ordinary witness columns and zero scratch width.
* cpu_execution_prover/src/jobs/baby_bear/{memory,proof}.rs and
  circuit_defs/trace_and_split/src/lib.rs use the standalone evaluator.
  execution_prover/src/config.rs and prover/src/gkr/prover_config/native140.rs
  select Standard, separate, 32 physical columns, two cosets, fold log 1.
* prover/src/gkr/prover/stages/commitment_utils.rs takes the LDE,
  leaf log, cap and trace log from the config. Packing log zero
  dispatches to commit_trace_part. The separate Rust reference in
  prover/src/gkr/prover/dimension_reduction/app_reduction/causal/standard/
  first_fold/base.rs uses this primitive with (2,1,16,24).
  prover/src/merkle_trees/blake2s_hash_leafs.rs gathers column then offset.
  cpu_execution_prover/src/jobs/caps.rs calls execution_prover/src/caps.rs
  which reverses ONE coset bit. Do not apply the
  eight-coset delegation permutation. The later fold tree is different.
* verifier_common/src/gkr/flatten.rs emits tops then cap. In contrast,
  full_statement_verifier/src/unrolled_proof_statement.rs absorbs one
  family tag followed by each cap and its padded tops in sequence order.
  unrolled_circuit_params.rs permits 64 windows over up to eight jobs.
  The application-only TopOK and 149-word file header are inapplicable.

Offline interface
* Supply it-0.le32 through it-(n-1).le32 as unmodified byte arrays,
  retaining missing entries as none. Run calculate on each file or
  predict on the entire list before supplying any parent. For a Rust
  cross-check, pass the expanded raw Montgomery columns to the shared
  primitive above. F9IS stripes start at word 192, with index then tag.
  A literal tag is followed by 4096 limbs. The last two words are END1
  and the record count. Never pass the F9IS header to an app decoder.
* Run check on the original ParentCapture buffer and that same list.
  checkSources validates framing and producer inputs. A later mismatch
  has the exact characterization in mismatch_iff. As a control, changing
  a header cap word alone leaves calculate unchanged and still has to
  pass the separate source check. Keep the original attempt on failure.
* Supply private logs to ReducedSource.replaySources separately and
  use actual_reader only on a successful replay at the same host.

The test capture is an unauthenticated observation. Neither table
agreement nor byte agreement establishes a production execution.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedCommitment

open NativeChain hiding Image
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf words_bytes)
open V33.Guest (Buf)
open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App hiding parse
open Syscoin.BabyBear6.E39610A6
open CPU.Bridge.Sequence
open ReducedSource (Image)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
  DensePaths.node DenseWhir.digest DenseDispatch.concrete DenseDepot.build
  DensePriorSource.BaseFFT.banks DensePriorSource.BaseFFT.grid DensePriorSource.BaseFFT.run DensePriorSource.Tree.build

/-! ## Expand only the physical cells -/

abbrev Payload := Array (Array Masks.Stripe)

def stripped (cols : Payload) : Masks.Job := ⟨[],0,cols⟩

def leaves (cols : Payload) : DensePaths.Leaves := DensePriorSource.BaseFFT.leaves (stripped cols)

def commit (cols : Payload) : Words := DensePriorSource.Tree.cap (leaves cols) 20

def predicted (a : Image) : Words := commit a.job.cols

def calculate (b : ByteArray) : Option Words :=
  (ReducedSource.parse b).map predicted

theorem strip_header (j : Masks.Job) :
    leaves j.cols = DensePriorSource.BaseFFT.leaves j ∧
    commit j.cols = (DensePriorSource.Tree.image (DensePriorSource.BaseFFT.leaves j)).cap := by
  have e : leaves j.cols = DensePriorSource.BaseFFT.leaves j :=
    DensePriorSource.same_leaves (j := stripped j.cols) (k := j) rfl
  refine ⟨e,?_⟩
  rw [commit,e]
  all_goals rfl

variable {b b' : ByteArray} {a a' : Image} {i j r : Nat}

theorem dimensions :
    Cells.rows 6 = 2^24 ∧ Witness.width 6 = 8*4 ∧
    4096*4096 = 2^24 ∧ ReducedSource.count = 4096*32 ∧
    2^30 / (2^24 * 8) = (8 : Nat) ∧
    DenseWhir.schedule.head? = some DenseBoundary.base ∧
    DenseBoundary.base.width - 4 = 20 ∧ DenseBoundary.base.cosetBits = 1 ∧
    DenseBoundary.base.folds = 1 ∧ DenseBoundary.base.queries = 328 ∧
    DenseBoundary.base.domainLog = 25 ∧ 16 * 2^20 = (2^24 : Nat) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The upper 32 windows are legal here. The shift stays a 16-bit limb. -/
theorem address (h : ReducedSource.Parsed b a) {top : Word} (mem : top ∈ a.tops)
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

def physical (b : ByteArray) (pos : Nat → Nat) (j r : Nat) : Word :=
  (ReducedSource.stripe b (pos (32*(r/4096)+j))).get (r%4096)

theorem expanded (h : ReducedSource.Parsed b a) (col : j < 32) (row : r < 2^24) :
    let k := 32*(r/4096)+j
    a.good k ∧ 192 ≤ a.pos k ∧
    a.job.read j r = physical b a.pos j r ∧
    (physical b a.pos j r).toNat < 2013265921 ∧
    DensePriorSource.BaseFFT.source (stripped a.job.cols) j r = (physical b a.pos j r).toNat := by
  intro k
  obtain ⟨good,eq⟩ := ReducedSource.read_cell h col row
  have bound : k < ReducedSource.count := by
    change 32*(r/4096)+j < 4096*32
    omega
  have lo := (ReducedSource.extent h k bound.le).1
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

theorem set_columns (h : ReducedSource.Parsed b a) (w : Fin 8) (x : Fin (2^24)) :
    ∀ l : Fin 4, DensePriorSource.BaseFFT.source (stripped a.job.cols) (4*w.val+l.val) x.val =
      (physical b a.pos (4*w.val+l.val) x.val).toNat :=
  fun l => (expanded h (j := 4*w.val+l.val) (by omega) x.isLt).2.2.2.2

/-! The parser checks the 192 words of framing. Even the offset table
is independent of their values on valid files. The comparison below
allows different handles, sequence tags, tops, external words and caps. -/

def SameBody (b c : ByteArray) : Prop :=
  ∀ n, 192 ≤ n → ReducedSource.limb b n = ReducedSource.limb c n

theorem cut_independent (h : ReducedSource.Parsed b a) (g : ReducedSource.Parsed b' a')
    (body : SameBody b b') (n : Nat) (le : n ≤ ReducedSource.count) :
    a.pos n = a'.pos n := by
  induction n with
  | zero => exact h.shape.2.1.trans g.shape.2.1.symm
  | succ n ih =>
    have prev := ih (by omega)
    have lo := (ReducedSource.extent h n (by omega)).1
    have tag := body (a.pos n + 1) (by omega)
    rw [(h.order n le).2.1,(g.order n le).2.1,h.bytes,g.bytes,tag,prev]

theorem block_independent (h : ReducedSource.Parsed b a) (g : ReducedSource.Parsed b' a')
    (body : SameBody b b') (n : Nat) (lt : n < ReducedSource.count) :
    a.block n = a'.block n := by
  have lo := (ReducedSource.extent h n lt.le).1
  have loc := cut_independent h g body n lt.le
  rw [ReducedSource.Image.block,ReducedSource.Image.block,h.bytes,g.bytes,← loc]
  dsimp only [ReducedSource.stripe]
  rw [body (a.pos n+1) (by omega)]
  have data : (fun k : Fin 4096 => ReducedSource.limb b (a.pos n+2+k.val)) =
      (fun k : Fin 4096 => ReducedSource.limb b' (a.pos n+2+k.val)) :=
    funext fun k => body _ (by omega)
  rw [data]

theorem header_independent (h : ReducedSource.parse b = some a)
    (g : ReducedSource.parse b' = some a') (body : SameBody b b') :
    a.job.cols = a'.job.cols ∧ calculate b = calculate b' := by
  have cols : a.job.cols = a'.job.cols := by
    dsimp only [ReducedSource.Image.job]
    apply congrArg (fun g : Fin 32 → Array Masks.Stripe => Array.ofFn g)
    funext c
    apply congrArg (fun g : Fin 4096 → Masks.Stripe => Array.ofFn g)
    funext t
    exact block_independent (ReducedSource.parsed h) (ReducedSource.parsed g) body _
      (by unfold ReducedSource.count; omega)
  refine ⟨cols,?_⟩
  rw [calculate,calculate,h,g,Option.map_some,Option.map_some,predicted,predicted,cols]

/-! ## From expanded Montgomery limbs to the actual joint leaves

Use the shared transform on this one job. A field-level specification
below indexes the capture directly and has no Job or cap argument. -/

noncomputable def physicalColumn (b : ByteArray) (pos : Nat → Nat) (j : Nat) :
    DenseStride.Buffer := fun r => Native.fromRaw (physical b pos j r).toNat

noncomputable def reference (b : ByteArray) (pos : Nat → Nat) : DenseGather.Columns :=
  fun t j x => Ext.limb (Native.raw (DenseInterleave.value 24 (physicalColumn b pos j)
    (DenseReference.root t x)))

theorem local_value (n : Nat) (u v : DenseStride.Buffer) (z : F)
    (h : ∀ k, k < 2^n → u k = v k) :
    DenseInterleave.value n u z = DenseInterleave.value n v z := by
  unfold DenseInterleave.value DenseInterleave.series
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [DenseStride.local_only n h k (Finset.mem_range.mp hk)]

theorem column_word (h : ReducedSource.Parsed b a) (t : Nat) (col : j < 32)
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

theorem physical_leaves (h : ReducedSource.Parsed b a) :
    leaves a.job.cols = DenseGather.leafAt (reference b a.pos) := by
  funext t
  unfold leaves DensePriorSource.BaseFFT.leaves DenseGather.leafAt
  apply congrArg (fun f : Fin 64 → Word => List.ofFn f)
  funext k
  exact column_word h _ (by omega) (by omega)

/-- The query selects a coset with its low bit. The sibling evaluation
is adjacent to the first evaluation of its column in the hash input. -/
theorem joint (h : ReducedSource.Parsed b a) (lt : i < 2^24) :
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

theorem node_shift (f : DensePaths.Leaves) (n start k : Nat) :
    DensePaths.node (fun j => f (start*2^n+j)) n k =
      DensePaths.node f n (start+k) := by
  induction n generalizing start k with
  | zero => simp only [DensePaths.node,pow_zero,Nat.mul_one]
  | succ n ih =>
    have shift : start * 2^(n+1) = (2*start)*2^n := by rw [pow_succ]; ring
    simp only [shift,DensePaths.node,ih,Nat.mul_add,Nat.add_assoc]

def half (f : DensePaths.Leaves) (t : Nat) :=
  DenseCanopy.list (fun j => f ((8*t)*2^20+j)) 20 (List.range 8)

theorem half_shift (f : DensePaths.Leaves) (t : Nat) :
    half f t = DenseCanopy.list f 20 ((List.range 8).map (fun k => 8*t+k)) := by
  unfold half DenseCanopy.list
  rw [List.flatMap_map]
  exact congrArg (fun g : Nat → Words => (List.range 8).flatMap g)
    (funext (node_shift f 20 (8*t)))

theorem half_size (f : DensePaths.Leaves) (t : Nat) : (half f t).length = 64 := by
  rw [half,DenseCanopy.size,List.length_range]

/-- Split the real tree into two independent eight-digest forests.
The bit reversal in the join is the identity for precisely these indices. -/
theorem join_two (cols : Payload) :
    commit cols = half (leaves cols) (reverseLow 1 0) ++
      half (leaves cols) (reverseLow 1 1) := by
  rw [commit,DensePriorSource.Tree.cap_eq,DenseCanopy.cap,half_shift,half_shift]
  unfold DenseCanopy.list
  rw [← List.flatMap_append]
  exact congrArg (fun xs : List Nat => xs.flatMap (DensePaths.node (leaves cols) 20))
    (show List.range 16 =
      (List.range 8).map (fun k => 8*reverseLow 1 0+k) ++
      (List.range 8).map (fun k => 8*reverseLow 1 1+k) from rfl)

theorem within {f g : DensePaths.Leaves} {limit : Nat}
    (eq : ∀ j, j < limit → f j = g j) (n i : Nat) (hi : (i+1)*2^n ≤ limit) :
    DensePaths.node f n i = DensePaths.node g n i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Nat.mul_one] at hi
    rw [DensePaths.node,DensePaths.node,eq i hi]
  | succ n ih =>
    have child : ∀ k ≤ 2*i+1, (k+1)*2^n ≤ limit := by
      intro k small
      apply Nat.le_trans _ hi
      rw [pow_succ',← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [DensePaths.node,DensePaths.node,ih _ (child (2*i) (by omega)),
      ih _ (child (2*i+1) (Nat.le_refl _))]

def cosetCap (c : DenseGather.Columns) (t : Nat) : Words :=
  DenseCanopy.list (fun j => List.ofFn (fun k : Fin 64 =>
    c t (k.val/2) ((k.val%2)*2^23 + j))) 20 (List.range 8)

/-- Even the last root of a half only uses the 2^23 leaves of that
coset. No fallback coset or out-of-domain evaluation enters the join. -/
theorem natural_coset (c : DenseGather.Columns) (t : Nat) :
    half (DenseGather.leafAt c) t = cosetCap c t := by
  unfold half cosetCap DenseCanopy.list
  apply List.flatMap_congr
  intro ix mem
  have hi := List.mem_range.mp mem
  refine within (limit := 2^23) ?_ 20 ix (by omega)
  intro j small
  have cos : ((8*t)*2^20+j) / 2^23 = t := by omega
  have pos : ((8*t)*2^20+j) % 2^23 = j := by omega
  dsimp only [DenseGather.leafAt]
  rw [cos,pos]

theorem from_cosets (h : ReducedSource.Parsed b a) :
    predicted a = cosetCap (reference b a.pos) 0 ++ cosetCap (reference b a.pos) 1 := by
  have flat : predicted a = half (leaves a.job.cols) 0 ++ half (leaves a.job.cols) 1 :=
    join_two a.job.cols
  rw [flat,physical_leaves h,natural_coset,natural_coset]

theorem recomputed (h : ReducedSource.Parsed b a) :
    predicted a = DenseCanopy.cap (DenseGather.leafAt (reference b a.pos)) 20 ∧
    (predicted a).length = 128 ∧
    DensePaths.Bound (DenseGather.leafAt (reference b a.pos)) 20 (predicted a) := by
  rw [predicted,commit,DensePriorSource.Tree.cap_eq,physical_leaves h]
  exact ⟨rfl,DenseCanopy.length ..,DenseCanopy.bound _ _⟩

/-! ## Sequence order, multiplicity and stops

The evaluator uses the shared cached base FFT and tree. The second
function is a specification of the hash requests in logical forest order.
It makes no assertion about parallel visitation, the earlier memory pass,
or how many calls were actually executed before a host interruption. -/

variable {inputs : ReducedSource.Inputs} {caps : Components}

def payload (src : Option ByteArray) : Option Payload :=
  (src.bind ReducedSource.parse).map (fun x => x.job.cols)

def predict : ReducedSource.Inputs → Option Components
  | [] => some []
  | src :: rest =>
    match payload src with
    | none => none
    | some c => (predict rest).map (List.cons (commit c))

def prefixCount : ReducedSource.Inputs → Nat
  | [] => 0
  | src :: rest =>
    match payload src with
    | none => 0
    | some _ => prefixCount rest + 1

theorem predict_length (ok : predict inputs = some caps) :
    inputs.length = caps.length ∧ prefixCount inputs = inputs.length := by
  induction inputs generalizing caps with
  | nil =>
    rw [predict,Option.some.injEq] at ok
    subst caps
    exact ⟨rfl,rfl⟩
  | cons src tail ih =>
    rw [predict] at ok
    rw [prefixCount]
    cases e : payload src with
    | none => rw [e] at ok; contradiction
    | some c =>
      rw [e] at ok
      obtain ⟨ys,read,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨one,two⟩ := ih read
      exact ⟨congrArg Nat.succ one,congrArg Nat.succ two⟩

theorem predict_at (ok : predict inputs = some caps) (hit : inputs[i]? = some (some b))
    (dec : ReducedSource.parse b = some a) : caps[i]? = some (predicted a) := by
  induction inputs generalizing caps i with
  | nil => simp at hit
  | cons src tail ih =>
    rw [predict] at ok
    cases i with
    | zero =>
      have eq : src = some b := Option.some.inj hit
      subst src
      have pay : payload (some b) = some a.job.cols := by
        rw [payload,Option.bind_some,dec,Option.map_some]
      rw [pay] at ok
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      rfl
    | succ i =>
      cases e : payload src with
      | none => rw [e] at ok; contradiction
      | some c =>
        rw [e] at ok
        obtain ⟨ys,read,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact ih (caps := ys) (i := i) read hit

def calls : ReducedSource.Inputs → DenseJournal.Call (Option Components)
  | [] => DenseJournal.fixed (some [])
  | src :: rest =>
    match payload src with
    | none => DenseJournal.fixed none
    | some c =>
      DenseJournal.nextCall (DenseDepot.tree (leaves c)) fun cap =>
        DenseJournal.nextCall (calls rest) fun ys =>
          DenseJournal.fixed (ys.map (List.cons cap))

theorem calls_checked (ins : ReducedSource.Inputs) {m : Nat} (room : 64 ≤ m+10) :
    DenseJournal.Checked m (calls ins) := by
  induction ins with
  | nil => rw [calls]; exact DenseJournal.constant ..
  | cons src tail ih =>
    rw [calls]
    cases payload src with
    | none => exact DenseJournal.constant ..
    | some c =>
      have width : ∀ t, (leaves c t).length = 64 :=
        DenseGather.width (DensePriorSource.BaseFFT.columns (stripped c))
      have tree : DenseJournal.Checked m (DenseDepot.tree (leaves c)) :=
        DenseDepot.grove width room 20 (List.range 16)
      apply DenseJournal.compose tree
      intro cap
      apply DenseJournal.compose ih
      exact fun _ => DenseJournal.constant ..

theorem tree_value (c : Payload) :
    (DenseDepot.tree (leaves c) DenseDispatch.concrete).value = commit c := by
  rw [commit,DensePriorSource.Tree.cap_eq,DenseDepot.tree,DenseBranches.concrete_list]
  all_goals rfl

theorem calls_value (ins : ReducedSource.Inputs) :
    (calls ins DenseDispatch.concrete).value = predict ins := by
  induction ins with
  | nil => rfl
  | cons src tail ih =>
    rw [calls,predict]
    cases payload src with
    | none => rfl
    | some c =>
      change (calls tail DenseDispatch.concrete).value.map
        (List.cons (DenseDepot.tree (leaves c) DenseDispatch.concrete).value) = _
      rw [ih,tree_value]

theorem calls_count (ins : ReducedSource.Inputs) (H : DenseDispatch.Oracle) :
    (calls ins H).log.length = 33554416 * prefixCount ins := by
  induction ins with
  | nil => rfl
  | cons src tail ih =>
    rw [calls,prefixCount]
    cases payload src with
    | none => rfl
    | some c =>
      have len : (DenseDepot.tree (leaves c) H).log.length = 33554416 := by
        have n := DenseBranches.count (leaves c) 20 H (List.range 16)
        rw [List.length_range] at n
        exact n.2
      change ((DenseDepot.tree (leaves c) H).log ++ ((calls tail H).log ++ [])).length =
        33554416 * (prefixCount tail + 1)
      rw [List.append_nil,List.length_append,len,ih,Nat.mul_succ,Nat.add_comm]

/-! ## Compare the regenerated words to the actual parent input

The reduced parent carries eight top words, the 128-word memory cap,
two nonce words, then the 192 evaluation words. Use measured cuts for
the variable-length calls. Never infer a parent offset from a file name,
a cap value, or a worker's completion order. -/

variable {f : File} {s : Source} {z : Layout} {k : Nat}
  {raw : Buf} {refs : List Buf} {ws : Words}

def capSlice (tape : Buf) (cursor : Nat) : Buf := (tape.drop (cursor + 32)).take 512

theorem byte_length (t : Words) : (bytesOf t).length = 4*t.length := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem append_bytes (xs ys : Words) :
    bytesOf (xs ++ ys) = bytesOf xs ++ bytesOf ys := List.flatMap_append

theorem window (eq : (ws.drop 8).take 128 = a.cap) :
    ∃ u v : Buf, bytesOf ws = u ++ (bytesOf a.cap ++ v) ∧
      u.length = 32 ∧ (bytesOf a.cap).length = 512 := by
  have len : a.cap.length = 128 := by
    rw [ReducedSource.Image.cap,ReducedSource.Image.header,List.length_drop,
      List.length_map,List.length_range]
  have size := congrArg List.length eq
  rw [len,List.length_take,List.length_drop] at size
  have lead : (ws.take 8).length = 8 := by rw [List.length_take]; omega
  have tail : ws.drop 8 = a.cap ++ (ws.drop 8).drop 128 := by
    rw [← eq,List.take_append_drop]
  have whole := (List.take_append_drop 8 ws).symm
  rw [tail] at whole
  refine ⟨bytesOf (ws.take 8),bytesOf ((ws.drop 8).drop 128),?_,?_,?_⟩
  · exact (congrArg bytesOf whole).trans (by rw [append_bytes,append_bytes])
  · rw [byte_length,lead]
  · rw [byte_length,len]

theorem recorded_slice (align : Aligned f s z)
    (h : ReducedSource.Bound f s z i b k a) :
    capSlice s.bridge.input.tape (z.cursor s i) = bytesOf a.cap := by
  obtain ⟨xs,hit,_,cap,_⟩ := h.cut
  obtain ⟨_,wire,_,_,_⟩ := it_slice align hit
  obtain ⟨u,v,cut,pre,size⟩ := window cap
  rw [capSlice,wire,Layout.cursor,← List.drop_drop,List.drop_left,cut,
    List.append_assoc,List.drop_left' pre,List.append_assoc,List.take_left' size]

/-! Rebuild the entire bridge input, including the external draw in its
lead. This is a selective reconstruction. The other families, register
state, tops, nonce, and proof tails are retained. The old 128 words in
each cut and the old standalone list are not used to form replacements. -/

def rebuilt (o : Owner) (cs : Components) : Owner := {o with «standalone» := cs}

def replaceOwner (s : Source) (cs : Components) : Source :=
  {s with owner := rebuilt s.owner cs}

def old (xs : Words) := (xs.drop 8).take 128

def refill : Components → Components → Words
  | w :: ws, c :: cs =>
    w.take 8 ++ (c ++ ((w.drop 8).drop 128 ++ refill ws cs))
  | _, _ => []

def proposed (s : Source) (z : Layout) (cs : Components) : Words :=
  z.lead (replaceOwner s cs) ++ (refill z.it cs ++ z.suffix s)

theorem excludes_old (s : Source) (z : Layout) (cs other : Components) :
    proposed (replaceOwner s other) z cs = proposed s z cs ∧
    rebuilt (rebuilt s.owner other) cs = rebuilt s.owner cs := ⟨rfl,rfl⟩

theorem excludes_cut (w w' : Words) (ws cs : Components)
    (tops : w.take 8 = w'.take 8) (tail : w.drop 136 = w'.drop 136) :
    refill (w :: ws) cs = refill (w' :: ws) cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have e : (w.drop 8).drop 128 = (w'.drop 8).drop 128 := by
      rw [List.drop_drop,List.drop_drop]
      exact tail
    rw [refill,refill,tops,e]

theorem lead_length (s : Source) (z : Layout) (cs : Components) :
    (z.lead (replaceOwner s cs)).length = (z.lead s).length := by
  have key : (replaceOwner s cs).key.words.length = s.key.words.length := by
    change (setup ++ s.owner.registers ++
      Statement.challenges (draw (rebuilt s.owner cs) s.winner)).length =
      (setup ++ s.owner.registers ++ Statement.challenges (draw s.owner s.winner)).length
    have left := (Statement.canonical_draw (draw (rebuilt s.owner cs) s.winner)).1
    have right := (Statement.canonical_draw (draw s.owner s.winner)).1
    simp only [List.length_append,left,right]
  simp only [Layout.lead,List.length_append,key]

theorem separate (a0 : Aligned f s z)
    (wire : bytesOf (proposed s z caps) = s.bridge.input.tape) :
    z.lead (replaceOwner s caps) = z.lead s ∧ refill z.it caps = z.it.flatten := by
  have eq := congrArg wordsOf (wire.trans a0.link)
  rw [words_bytes,words_bytes,Option.some.injEq,a0.full,proposed,Layout.stream] at eq
  have front := List.append_inj_left eq (lead_length s z caps)
  rw [front] at eq
  exact ⟨front,List.append_cancel_right (List.append_cancel_left eq)⟩

theorem unique_caps {ws cs : Components} (len : ws.length = cs.length)
    (widths : ∀ j < cs.length, ∃ w c, ws[j]? = some w ∧ cs[j]? = some c ∧
      c.length = (old w).length)
    (same : refill ws cs = ws.flatten) : cs = ws.map old := by
  induction ws generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at len
  | cons w ws ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      obtain ⟨x,y,hx,hy,size⟩ := widths 0 (by simp)
      have ex : w = x := Option.some.inj hx
      have ey : c = y := Option.some.inj hy
      subst x y
      have cut : w = w.take 8 ++ (old w ++ (w.drop 8).drop 128) := by
        rw [old,List.take_append_drop,List.take_append_drop]
      rw [refill,List.flatten_cons] at same
      have full := same.trans (congrArg (fun v : Words => v ++ ws.flatten) cut)
      change w.take 8 ++ (c ++ ((w.drop 8).drop 128 ++ refill ws cs)) =
        (w.take 8 ++ (old w ++ (w.drop 8).drop 128)) ++ ws.flatten at full
      rw [List.append_assoc,List.append_assoc] at full
      have rest := List.append_cancel_left full
      have one := List.append_inj_left rest size
      rw [one] at rest
      have tail : refill ws cs = ws.flatten :=
        List.append_cancel_left (List.append_cancel_left rest)
      have step : cs = ws.map old := by
        refine ih (Nat.succ.inj len) ?_ tail
        intro j hj
        exact widths (j+1) (Nat.succ_lt_succ hj)
      rw [List.map_cons,one,step]

abbrev Result := File × Source × Layout × List Buf × Components

/-- The first computation takes F9IS files alone. The second uses the
staged source checks. The last comparison is on the whole bridge tape. -/
def check (raw : Buf) (ins : ReducedSource.Inputs) : Option Result := do
  let cs ← predict ins
  let (file,u,l,ys) ← ReducedSource.checkSources raw ins
  if bytesOf (proposed u l cs) = u.bridge.input.tape then
    some (file,u,l,ys,cs)
  else none

theorem checked (ok : check raw inputs = some (f,s,z,refs,caps)) :
    predict inputs = some caps ∧
    ReducedSource.checkSources raw inputs = some (f,s,z,refs) ∧
    bytesOf (proposed s z caps) = s.bridge.input.tape := by
  unfold check at ok
  obtain ⟨cs,calcEq,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨file,u,l,ys⟩,src,test⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at test
  split at test
  · rename_i pass
    obtain ⟨ef,e⟩ := Prod.mk.inj (Option.some.inj test)
    obtain ⟨es,e⟩ := Prod.mk.inj e
    obtain ⟨ez,e⟩ := Prod.mk.inj e
    obtain ⟨er,ec⟩ := Prod.mk.inj e
    subst file u l ys cs
    exact ⟨calcEq,src,pass⟩
  · contradiction

theorem all_cuts (ok : check raw inputs = some (f,s,z,refs,caps)) :
    caps = z.it.map old := by
  obtain ⟨calcEq,src,wire⟩ := checked ok
  have cov := ReducedSource.covered src
  have size := (predict_length calcEq).1
  obtain ⟨one,two,_⟩ := cov.lengths
  refine unique_caps (two.symm.trans (one.symm.trans size)) ?_ (separate cov.aligned wire).2
  intro p lt
  obtain ⟨t,_,x,hit,_,bd⟩ := cov.each p (by omega)
  obtain ⟨w,place,_,saved,_⟩ := bd.cut
  refine ⟨w,predicted x,place,predict_at calcEq hit bd.decoded,?_⟩
  rw [old,saved,(recomputed (ReducedSource.parsed bd.decoded)).2.1,
    ReducedSource.Image.cap,ReducedSource.Image.header,List.length_drop,
    List.length_map,List.length_range]

theorem regenerated (ok : check raw inputs = some (f,s,z,refs,caps))
    (hit : inputs[i]? = some (some b)) (bd : ReducedSource.Bound f s z i b k a) :
    caps[i]? = some (predicted a) ∧ predicted a = a.cap ∧
    s.owner.standalone[i]? = some (predicted a) := by
  have pos := predict_at (checked ok).1 hit bd.decoded
  obtain ⟨w,place,_,saved,_⟩ := bd.cut
  have actual := pos
  rw [all_cuts ok,List.getElem?_map,place,Option.map_some,Option.some.injEq,old,saved] at actual
  exact ⟨pos,actual.symm,bd.owner.2.2.2.1.trans (congrArg some actual)⟩

theorem saved_cuts (src : ReducedSource.checkSources raw inputs = some (f,s,z,refs)) :
    s.owner.standalone = z.it.map old := by
  have cov := ReducedSource.covered src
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

theorem registered (ok : check raw inputs = some (f,s,z,refs,caps)) :
    rebuilt s.owner caps = s.owner := by
  have eq := (all_cuts ok).trans (saved_cuts (checked ok).2.1).symm
  rw [eq]
  all_goals rfl

/-! ## Bind the two serializations and the original launches -/

theorem pair_words (c : Payload) :
    CommitmentBook.App.pair (commit c) =
      [2,8] ++ half (leaves c) 0 ++ [8] ++ half (leaves c) 1 := by
  have eq : commit c = half (leaves c) 0 ++ half (leaves c) 1 := join_two c
  rw [CommitmentBook.App.pair,eq,List.take_left' (half_size _ 0),List.drop_left' (half_size _ 0)]

theorem owner_wire (ok : check raw inputs = some (f,s,z,refs,caps)) :
    f.archive.snapshots[1]? = some (1,bytesOf (BankReadback.encode f.archive.batch
      s.handle (rebuilt s.owner caps))) ∧
    f.archive.handles[1]? = some s.handle ∧
    f.archive.memoryPrograms[f.archive.launch]? = some (some 1) ∧
    SearchAt f.archive (rebuilt s.owner caps) s.winner ∧
    Statement.challengeOK s.key.bankHeader (rebuilt s.owner caps).seed
      (lo s.winner) (hi s.winner) = true ∧
    proposed s z caps = f.producer := by
  obtain ⟨_,src,wire⟩ := checked ok
  have align := (ReducedSource.covered src).aligned
  have prep := align.prep
  have tape := congrArg wordsOf (wire.trans align.link)
  rw [words_bytes,words_bytes,Option.some.injEq] at tape
  rw [registered ok,← prep.encoded]
  exact ⟨prep.ownerAt,prep.binary,prep.role,prep.report,prep.recomputed,tape⟩

/-- Each successful comparison has a concrete sequence, lookup launch,
source block, bridge byte window, and all sixteen subtree digests. -/
theorem sequence (ok : check raw inputs = some (f,s,z,refs,caps))
    (lt : i < s.owner.standalone.length) :
    ∃ (t : ByteArray) (j : Nat) (x : Image),
      inputs[i]? = some (some t) ∧ ReducedSource.parse t = some x ∧
      ReducedSource.Bound f s z i t j x ∧
      ReducedSource.occurrences f i = [j] ∧ f.archive.launch < j ∧
      f.launches[j]? = some (ReducedSource.lookupRow i) ∧
      x.challenges = Statement.challenges (draw (rebuilt s.owner caps) s.winner) ∧
      caps[i]? = some (predicted x) ∧ s.owner.standalone[i]? = some (predicted x) ∧
      calculate t = some (predicted x) ∧
      (s.owner.standalone.map CommitmentBook.App.pair)[i]? =
        some ([2,8] ++ half (leaves x.job.cols) 0 ++ [8] ++ half (leaves x.job.cols) 1) ∧
      capSlice (bytesOf f.producer) (z.cursor s i) = bytesOf (predicted x) ∧
      (s.bridge.input.tape.drop (z.cursor s i + 552)).take 768 = bytesOf x.products ∧
      DensePaths.Bound (DenseGather.leafAt (reference t x.pos)) 20 (predicted x) := by
  have cov := ReducedSource.covered (checked ok).2.1
  obtain ⟨t,j,x,hit,_,bd⟩ := cov.each i (by rw [cov.lengths.2.2.1]; exact lt)
  obtain ⟨atCap,eq,owned⟩ := regenerated ok hit bd
  obtain ⟨occ,after,launch⟩ := ReducedSource.located bd.start
  have ext := (ReducedSource.job_identity cov.aligned bd).2.2.2.1
  refine ⟨t,j,x,hit,bd.decoded,bd,occ,after,launch,?_,atCap,owned,?_,?_,?_,
    (ReducedSource.bridge_bytes cov.aligned bd).1,
    (recomputed (ReducedSource.parsed bd.decoded)).2.2⟩
  · rw [registered ok]
    exact ext
  · rw [calculate,bd.decoded,Option.map_some]
  · rw [List.getElem?_map,owned,Option.map_some,predicted,pair_words]
  · rw [← cov.aligned.link,eq]
    exact recorded_slice cov.aligned bd

/-- At the measured parent offset the two separately constructed
cosets have the same order as the two records in the registration. -/
theorem parent_cosets (ok : check raw inputs = some (f,s,z,refs,caps))
    (hit : inputs[i]? = some (some b)) (bd : ReducedSource.Bound f s z i b k a) :
    let left := cosetCap (reference b a.pos) 0
    let right := cosetCap (reference b a.pos) 1
    capSlice s.bridge.input.tape (z.cursor s i) = bytesOf left ++ bytesOf right ∧
    (s.owner.standalone.map CommitmentBook.App.pair)[i]? =
      some ([2,8] ++ left ++ [8] ++ right) ∧
    (bytesOf left).length = 256 ∧ (bytesOf right).length = 256 := by
  dsimp only
  obtain ⟨_,eq,owned⟩ := regenerated ok hit bd
  have parsed := ReducedSource.parsed bd.decoded
  have align := (ReducedSource.covered (checked ok).2.1).aligned
  refine ⟨?_,?_,?_,?_⟩
  · rw [recorded_slice align bd,← eq,from_cosets parsed,append_bytes]
  · rw [List.getElem?_map,owned,Option.map_some,predicted,pair_words,physical_leaves parsed,
      natural_coset,natural_coset]
  · rw [byte_length,← natural_coset,half_size]
  · rw [byte_length,← natural_coset,half_size]

/-- Both the product replay and the commitment come from the very same
image. This preserves the complete optional result for arbitrary supplied
logs, including a rejecting walk. No successful replay is postulated. -/
theorem ordered_reader (ok : check raw inputs = some (f,s,z,refs,caps))
    (hit : inputs[i]? = some (some b)) (bd : ReducedSource.Bound f s z i b k a) :
    ∃ xs, z.ordered[s.owner.machines+i]? = some xs ∧
      z.cursor s (i+1) = z.cursor s i + (bytesOf xs).length ∧
      itView xs = ⟨a.tops,predicted a,[],[],[]⟩ ∧
      ∀ q : Standalone, replayIT q s.key.challenges xs =
        DenseWhir.replay ⟨a.tops,predicted a,[],[],[]⟩ a.challenges a.products xs
          q.calls q.reads q.actions := by
  have align := (ReducedSource.covered (checked ok).2.1).aligned
  have eq := (regenerated ok hit bd).2.1
  obtain ⟨xs,ord,tops,cap,evals,next⟩ := (ReducedSource.bridge_bytes align bd).2
  have view : itView xs = ⟨a.tops,predicted a,[],[],[]⟩ := by
    rw [itView,tops,cap,eq]
  refine ⟨xs,ord,next,view,?_⟩
  intro q
  rw [replayIT,view,evals,bd.owner.2.2.2.2.1]

theorem sender (ok : check raw inputs = some (f,s,z,refs,caps)) :
    ∃ p d, f.programs[1]? = some p ∧ f.programs[2]? = some d ∧
      p.entry = s.fromCall ∧ d.entry = s.bridge ∧ p.binary = s.handle ∧ p.ownerId = 1 ∧
      bytesOf p.owner = bytesOf (BankReadback.encode f.archive.batch s.handle
        (rebuilt s.owner caps)) ∧ d.nd = proposed s z caps ∧
      DispatchExit.joined p.entry d.entry = true := by
  have align := (ReducedSource.covered (checked ok).2.1).aligned
  obtain ⟨p,d,hp,hd,left,right,bin,role,snap,_,_,nd,_,_,joined⟩ := host_pair align
  rw [registered ok,← align.prep.encoded,(owner_wire ok).2.2.2.2.2]
  exact ⟨p,d,hp,hd,left,right,bin,role,snap,nd,joined⟩

/-- Schedule association still requires the independent driver journal.
The preceding app supplies the input to the reduced sender. -/
theorem scheduled_parent {C B K A : Type} {w : LogReadback.Context C B K A}
    (ok : check raw inputs = some (f,s,z,refs,caps))
    (assoc : associated w f.archive f.frames = true) :
    f.batch = w.bound.app.id ∧
    ∃ v u d tail, rowsOf w = v :: u :: d :: tail ∧
      v.task = .app ∧ u.task = .unrolled v.product.body ∧ d.task = .bridge u.product.body ∧
      f.frames[1]? = some (u.frame f.batch) ∧ f.frames[2]? = some (d.frame f.batch) ∧
      s.fromCall.input = DispatchRecord.row w.bound.app w.engine.fsv u ∧
      s.bridge.input = DispatchRecord.row w.bound.app w.engine.fsv d ∧
      proposed s z caps = w.engine.fsv.input .bridge u.product.body := by
  rw [(owner_wire ok).2.2.2.2.2]
  exact scheduled (ReducedSource.covered (checked ok).2.1).aligned assoc

/-! With the separately supplied logs, use the existing executable
replay, with the original component order and the original continuation. -/

variable {logs : ReducedSource.LogsBySeq} {items : List Recorded.Item} {q : Readout}

theorem actual_reader {g : OpeningTrace.Frame}
    (ok : check raw inputs = some (f,s,z,refs,caps))
    (run : ReducedSource.replaySources raw inputs logs = some (f,s,items,q))
    (host : g.call = s.fromCall) :
    z = fromReader q ∧
    proposed s z caps = framed g q ∧
    ReducedReader.parse (Recorded.reader items) g (proposed s z caps) = some q ∧
    ReducedReader.message g q.body = (rebuilt s.owner caps).message ∧ guardMemory g q = true ∧
    ∀ i x, q.body.it[i]? = some x →
      ∃ (t : ByteArray) (y : Image), ∃ u v,
        inputs[i]? = some (some t) ∧ ReducedSource.parse t = some y ∧
        caps[i]? = some (predicted y) ∧ x.after.memory = predicted y ∧
        q.body.order[s.owner.machines+i]? = some x ∧
        (CPU.indices q.cuts.bins)[s.owner.machines+i]? = some (.inits_and_teardowns,i) ∧
        Recorded.ReadAt s.key items s.bridge.input.tape (portion q) i u x v := by
  obtain ⟨_,src,wire⟩ := checked ok
  obtain ⟨ys,ps,found,attached,rep,_⟩ := ReducedSource.replay_sources run
  have layout := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
    (Option.some.inj (src.symm.trans found))).2).2).1
  have replayedParent : ParentCapture.replay raw ps = some (f,s,items,q) := by
    unfold ReducedSource.replaySources at run
    rw [found] at run
    change (ReducedSource.attach 0 ys logs).bind (ParentCapture.replay raw) =
      some (f,s,items,q) at run
    rw [attached] at run
    exact run
  have inspectedParent := (ParentCapture.replayed replayedParent).2.2.1
  obtain ⟨tape,dec,fr,read,_⟩ := BankReadback.production_reader inspectedParent host
  rw [← wire,words_bytes,Option.some.injEq] at dec
  rw [← dec] at fr read
  obtain ⟨msg,guardOK⟩ := BankReadback.reader_guard rep host
  refine ⟨layout,fr,read,msg.trans (congrArg Owner.message (registered ok).symm),guardOK,?_⟩
  intro p x loc
  obtain ⟨_,u,v,_,_,_,_,_,mem,atX,ord,idx,_,result⟩ := BankReadback.occurrence rep loc
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp mem
  obtain ⟨t,_,y,hit,parseY,_,_,_,_,_,atCap,owned,_⟩ := sequence ok lt
  have eq := Option.some.inj (mem.symm.trans owned)
  refine ⟨t,y,u,v,hit,parseY,atCap,?_,ord,idx,atX⟩
  exact (congrArg Piece.memory result).trans eq

/-! The two checks stay distinct. A source comparison requires no
verifier success. No logical forest size is added to an execution ledger. -/

theorem exact_reference_count (ok : check raw inputs = some (f,s,z,refs,caps))
    (H : DenseDispatch.Oracle) :
    let n := s.owner.standalone.length
    0 < n ∧ n ≤ 8 ∧ inputs.length = n ∧ (f.launches.filter ReducedSource.isIT).length = n ∧
    (calls inputs H).log.length = 33554416*n ∧
    (calls inputs DenseDispatch.concrete).value = some caps := by
  obtain ⟨calcEq,src,_⟩ := checked ok
  obtain ⟨one,_,three,four,pos,lim⟩ := (ReducedSource.covered src).lengths
  have size := one.trans three
  exact ⟨three ▸ pos,three ▸ lim,size,four.trans three,
    by rw [calls_count,(predict_length calcEq).2,size],(calls_value _).trans calcEq⟩

theorem rejects_mismatch (src : ReducedSource.checkSources raw inputs = some (f,s,z,refs))
    (hit : inputs[i]? = some (some b)) (bd : ReducedSource.Bound f s z i b k a)
    (bad : predicted a ≠ a.cap) : check raw inputs = none := by
  cases result : check raw inputs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,ys,cs⟩ := out
    have eq := Option.some.inj (src.symm.trans (checked result).2.1)
    obtain ⟨ef,e⟩ := Prod.mk.inj eq
    obtain ⟨es,e⟩ := Prod.mk.inj e
    obtain ⟨ez,er⟩ := Prod.mk.inj e
    subst file u l ys
    exact (bad (regenerated result hit bd).2.1).elim

theorem restore (ws : Components) : refill ws (ws.map old) = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have cut : w.take 8 ++ (old w ++ (w.drop 8).drop 128) = w := by
      rw [old,List.take_append_drop,List.take_append_drop]
    rw [List.map_cons,refill,List.flatten_cons,ih]
    simpa only [List.append_assoc] using congrArg (fun v : Words => v ++ ws.flatten) cut

theorem total_on_parsed (allFiles : ∀ j < inputs.length, ∃ t x,
    inputs[j]? = some (some t) ∧ ReducedSource.parse t = some x) :
    ∃ cs, predict inputs = some cs := by
  induction inputs with
  | nil => exact ⟨[],rfl⟩
  | cons src tail ih =>
    obtain ⟨t,x,first,dec⟩ := allFiles 0 (by simp)
    have eq : src = some t := Option.some.inj first
    obtain ⟨cs,hcs⟩ := ih (fun j hj => allFiles (j+1) (Nat.succ_lt_succ hj))
    refine ⟨commit x.job.cols :: cs,?_⟩
    rw [predict,eq,payload,Option.bind_some,dec,Option.map_some,hcs]
    all_goals rfl

/-- Once the staged reader passes, the entire remaining failure is
equivalent to a specific conflicting witness occurrence. This does
not require distinct cap values or any property of the hash. -/
theorem mismatch_iff (src : ReducedSource.checkSources raw inputs = some (f,s,z,refs)) :
    check raw inputs = none ↔
      ∃ i t j x, inputs[i]? = some (some t) ∧ ReducedSource.Bound f s z i t j x ∧
        predicted x ≠ x.cap := by
  constructor
  · intro failed
    by_contra noConflict
    have cov := ReducedSource.covered src
    obtain ⟨one,_,three,_⟩ := cov.lengths
    have complete : ∀ j < inputs.length, ∃ t x,
        inputs[j]? = some (some t) ∧ ReducedSource.parse t = some x := by
      intro p hp
      obtain ⟨t,_,x,hit,_,bd⟩ := cov.each p (by rw [← one]; exact hp)
      exact ⟨t,x,hit,bd.decoded⟩
    obtain ⟨cs,read⟩ := total_on_parsed complete
    have agree : cs = s.owner.standalone := by
      apply List.ext_getElem
      · exact (predict_length read).1.symm.trans (one.trans three)
      intro p hp hq
      obtain ⟨t,j,x,hit,_,bd⟩ := cov.each p (by rw [three]; exact hq)
      have same : predicted x = x.cap := by
        by_contra unlike
        exact noConflict ⟨p,t,j,x,hit,bd,unlike⟩
      have pos := predict_at read hit bd.decoded
      rw [same,← bd.owner.2.2.2.1,List.getElem?_eq_getElem hp,
        List.getElem?_eq_getElem hq,Option.some.injEq] at pos
      exact pos
    rw [agree] at read
    have wire : bytesOf (proposed s z s.owner.standalone) = s.bridge.input.tape := by
      have self : replaceOwner s s.owner.standalone = s := rfl
      rw [proposed,self,saved_cuts src,restore,cov.aligned.link,cov.aligned.full]
      all_goals rfl
    unfold check at failed
    rw [read,src] at failed
    change (if bytesOf (proposed s z s.owner.standalone) = s.bridge.input.tape then
      some (f,s,z,refs,s.owner.standalone) else none) = none at failed
    rw [ite_eq_left wire] at failed
    contradiction
  · rintro ⟨_,_,_,_,hit,bd,bad⟩
    exact rejects_mismatch src hit bd bad

theorem rejects_incomplete (absent : inputs[i]? = some none ∨
    ∃ t, inputs[i]? = some (some t) ∧ ReducedSource.parse t = none) :
    check raw inputs = none := by
  cases result : check raw inputs with
  | none => rfl
  | some out =>
    obtain ⟨file,u,l,ys,cs⟩ := out
    have src := (checked result).2.1
    rcases absent with gap | ⟨t,hit,bad⟩
    · exact (ReducedSource.no_missing src gap).elim
    · exact (ReducedSource.no_bad_source src hit bad).elim

variable {T : Type}

def review (t : ReducedSource.Attempt T) : ReducedSource.Attempt T × Option Result :=
  (t,t.trial.capture.bind (fun raw => check raw t.sources))

theorem retained (ts : List (ReducedSource.Attempt T)) (j : Nat) :
    (ts.map review).map Prod.fst = ts ∧
    (ts.map review).length = ts.length ∧
    (ts.map review)[j]? = (ts[j]?).map review := by
  refine ⟨?_,by rw [List.length_map],by rw [List.getElem?_map]⟩
  rw [List.map_map]
  change ts.map id = ts
  exact List.map_id ts

theorem unfinished (t : ReducedSource.Attempt T) (absent : t.trial.capture = none) :
    review t = (t,none) := by
  unfold review
  rw [absent]
  all_goals rfl


#print axioms ReducedCommitment.Payload
#print axioms ReducedCommitment.stripped
#print axioms ReducedCommitment.leaves
#print axioms ReducedCommitment.commit
#print axioms ReducedCommitment.predicted
#print axioms ReducedCommitment.calculate
#print axioms ReducedCommitment.strip_header
#print axioms ReducedCommitment.dimensions
#print axioms ReducedCommitment.address
#print axioms ReducedCommitment.physical
#print axioms ReducedCommitment.expanded
#print axioms ReducedCommitment.set_columns
#print axioms ReducedCommitment.SameBody
#print axioms ReducedCommitment.cut_independent
#print axioms ReducedCommitment.block_independent
#print axioms ReducedCommitment.header_independent
#print axioms ReducedCommitment.physicalColumn
#print axioms ReducedCommitment.reference
#print axioms ReducedCommitment.local_value
#print axioms ReducedCommitment.column_word
#print axioms ReducedCommitment.physical_leaves
#print axioms ReducedCommitment.joint
#print axioms ReducedCommitment.node_shift
#print axioms ReducedCommitment.half
#print axioms ReducedCommitment.half_shift
#print axioms ReducedCommitment.half_size
#print axioms ReducedCommitment.join_two
#print axioms ReducedCommitment.within
#print axioms ReducedCommitment.cosetCap
#print axioms ReducedCommitment.natural_coset
#print axioms ReducedCommitment.from_cosets
#print axioms ReducedCommitment.recomputed
#print axioms ReducedCommitment.payload
#print axioms ReducedCommitment.predict
#print axioms ReducedCommitment.prefixCount
#print axioms ReducedCommitment.predict_length
#print axioms ReducedCommitment.predict_at
#print axioms ReducedCommitment.calls
#print axioms ReducedCommitment.calls_checked
#print axioms ReducedCommitment.tree_value
#print axioms ReducedCommitment.calls_value
#print axioms ReducedCommitment.calls_count
#print axioms ReducedCommitment.capSlice
#print axioms ReducedCommitment.byte_length
#print axioms ReducedCommitment.append_bytes
#print axioms ReducedCommitment.window
#print axioms ReducedCommitment.recorded_slice
#print axioms ReducedCommitment.rebuilt
#print axioms ReducedCommitment.replaceOwner
#print axioms ReducedCommitment.old
#print axioms ReducedCommitment.refill
#print axioms ReducedCommitment.proposed
#print axioms ReducedCommitment.excludes_old
#print axioms ReducedCommitment.excludes_cut
#print axioms ReducedCommitment.lead_length
#print axioms ReducedCommitment.separate
#print axioms ReducedCommitment.unique_caps
#print axioms ReducedCommitment.Result
#print axioms ReducedCommitment.check
#print axioms ReducedCommitment.checked
#print axioms ReducedCommitment.all_cuts
#print axioms ReducedCommitment.regenerated
#print axioms ReducedCommitment.saved_cuts
#print axioms ReducedCommitment.registered
#print axioms ReducedCommitment.pair_words
#print axioms ReducedCommitment.owner_wire
#print axioms ReducedCommitment.sequence
#print axioms ReducedCommitment.parent_cosets
#print axioms ReducedCommitment.ordered_reader
#print axioms ReducedCommitment.sender
#print axioms ReducedCommitment.scheduled_parent
#print axioms ReducedCommitment.actual_reader
#print axioms ReducedCommitment.exact_reference_count
#print axioms ReducedCommitment.rejects_mismatch
#print axioms ReducedCommitment.restore
#print axioms ReducedCommitment.total_on_parsed
#print axioms ReducedCommitment.mismatch_iff
#print axioms ReducedCommitment.rejects_incomplete
#print axioms ReducedCommitment.review
#print axioms ReducedCommitment.retained
#print axioms ReducedCommitment.unfinished

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedCommitment
