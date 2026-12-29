import NativeWorkMemoryCells
import NativeBlakeCached
import NativeBlakeSimple
import NativeWorkGkrOrigin
import NativeWorkVerifierReads

/-!
FF09 fce21ff8720c27003990e8683059b0e7b0cbcb52. Standard Unified and
Blake2_with_extended_control, one sequence each. Source caps identify
the launch shape. The physical witness is a separate observation before
commitment. No receipt, nonce success or opening is used to count rows.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.DelegationCells
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open MemoryCells (Flat Scalar num raw load add std bit rowClaims factor)
open LayoutRead (Cell Entry)
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

open Host.Tower (decode model_mul)
open MemoryCells (Access Ref)
open Delegation.Gate (permutations)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete

/-! `circuit_defs/blake2_with_compression/generated/layout.json`,
memory_layout.ram_access_sets in compiler order. The 24 state words
use x10, 16 input words use x11, the control update uses x12.
See `cs/src/gkr_circuits/delegation/blake2_round_with_extended_control/mod.rs`
lines 75–138. Times are stored prior reads and invocation plus two. -/

structure Query where
  space : Ref
  lo : Ref
  hi : Option Nat
  prior : Nat
  afterValue : Nat

def query (j : Nat) : Query :=
  if j = 0 then ⟨.fixed 0,.fixed 10,none,0,2⟩
  else if j ≤ 24 then
    let k := j - 1
    ⟨.fixed 1,.atCol 2 (4*k),some 3,4+6*k,8+6*k⟩
  else if j = 25 then ⟨.fixed 0,.fixed 11,none,148,150⟩
  else if j ≤ 41 then
    let k := j - 26
    ⟨.fixed 1,.atCol 150 (4*k),some 151,152+4*k,154+4*k⟩
  else ⟨.fixed 0,.fixed 12,none,216,220⟩

def pos (j : Nat) (wr : Bool) := 4*(j/2) + (if wr then 2 else 0) + j%2

def access (j : Nat) (wr : Bool) : Access :=
  let q := query j
  ⟨770 + pos j wr,q.space,q.lo,q.hi,if wr then 223 else q.prior,
   if wr then 2 else 0,if wr then q.afterValue else q.prior+2⟩

/-- Virtual CSR port. The last two expressions deliberately omit value
terms, and the write omits both time terms. See
`cs/src/gkr_compiler/memory_like_grand_product.rs:502–521`. -/
def portCheck (wr : Bool) : Permutation.Check :=
  ⟨770 + pos 43 wr,Permutation.literal 0,
   (0,Permutation.literal (num Delegation.kind).val) ::
    if wr then [] else [(2,Permutation.col 223),(3,Permutation.col 224)]⟩

def port (m : Flat) : Entry :=
  let z := num 0
  let a := num Delegation.kind
  (⟨z,a,z,load m 223,load m 224,z,z⟩,⟨z,a,z,z,z,z,z⟩)

def checkAt (j : Nat) (wr : Bool) :=
  if j = 43 then portCheck wr else (access j wr).check

def leaf (m : Flat) (j : Nat) : Entry :=
  if j = 43 then port m else ((access j false).cell m,(access j true).cell m)

def pick (wr : Bool) (x : Entry) := if wr then x.2 else x.1

/-- Exact compiler allocation order within each group of two accesses. -/
def group (k : Nat) :=
  [checkAt (2*k) false,checkAt (2*k+1) false,checkAt (2*k) true,checkAt (2*k+1) true]

/-- All constants, omissions, indices and targets agree with the parsed
`verifier/src/generated/blake2_with_extended_control/native140/gkr.rs`
lines 20842–25987. The inputs are the unpacked 225 base columns. -/
theorem descriptors :
    permutations = (List.range 22).flatMap group ∧
    Delegation.dimensions.traceLog = 20 ∧ Delegation.kind = 1991 ∧
    (Delegation.placement[222]? = some 336) ∧
    (Delegation.placement.drop 770).take 88 = List.range' 338 88 := by
  decide +kernel

theorem cache_index (j : Fin 44) (wr : Bool) :
    permutations[pos j.val wr]? = some (checkAt j.val wr) ∧
    (checkAt j.val wr).target = 770 + pos j.val wr := by
  revert j wr
  decide +kernel

section Algebra
open Host.Tower (norm interp cast_limb pair_add)

private theorem model_add (x y : Ext.Elem) : decode (Ext.add x y) = decode x + decode y := by
  have tri (a b c d e f : K) :
      Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
    simp only [Native.triple_eq,map_add]
    ring
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,pair_add,tri]

private theorem scalar (n : Nat) : decode (Poly.raw n) = Native.liftWord n := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Poly.raw
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,cast_limb,
    Native.liftWord,Native.fromRaw]

private theorem direct (m : Flat) (i : Nat) :
    decode (Lookup.evalCol (Permutation.col i) (rowClaims m)) =
      Native.liftWord (load m i).val := by
  have zero : Native.liftWord 0 = 0 := by simp [Native.liftWord,Native.fromRaw]
  have one : Native.liftWord Ext.R = 1 := by
    have e := MemoryCells.lift_num 1
    rw [Nat.cast_one] at e
    exact e
  simp only [Permutation.col,Lookup.evalCol,Lookup.linear,List.foldl_cons,List.foldl_nil,
    model_add,model_mul,scalar,zero,one,zero_add,mul_one,
    rowClaims,List.getElem?_map,Array.getElem?_toList,load]
  cases m[i]? with
  | none =>
    change decode Ext.zero = Native.liftWord 0
    unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
    rw [Ext.packed_raw]
    simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,zero]
  | some w =>
    change decode (Poly.raw w.toNat) = Native.liftWord (w.toNat % prime)
    rw [scalar]
    simp only [Native.liftWord,Native.fromRaw,cast_limb]

private theorem expand (e : Words) (c : Cell) :
    factor e c = Native.liftWord c.space.val +
      (Native.liftWord c.addressLo.val * decode (Ext.get e 0) +
      (Native.liftWord c.addressHi.val * decode (Ext.get e 1) +
      (Native.liftWord c.timeLo.val * decode (Ext.get e 2) +
      (Native.liftWord c.timeHi.val * decode (Ext.get e 3) +
      (Native.liftWord c.valueLo.val * decode (Ext.get e 4) +
       Native.liftWord c.valueHi.val * decode (Ext.get e 5)))))) + decode (Ext.get e 6) := by
  unfold factor NativeSampler.Memory.mix
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem port_factor (e : Words) (m : Flat) (wr : Bool) :
    decode (Permutation.expected e (rowClaims m) (portCheck wr)) =
      factor e (pick wr (port m)) := by
  have lit (n : Nat) :
      decode (Lookup.evalCol (Permutation.literal n) (rowClaims m)) = Native.liftWord n :=
    scalar n
  have zero : Native.liftWord 0 = 0 := by simp [Native.liftWord,Native.fromRaw]
  cases wr <;>
    simp only [portCheck,Permutation.expected,Bool.false_eq_true,↓reduceIte,
      List.foldl_cons,List.foldl_nil,model_add,model_mul,direct,lit,zero,pick,port,
      expand,
      MemoryCells.lift_num,Nat.cast_zero] <;> ring

theorem generated_factor (e : Words) (m : Flat) (j : Fin 44) (wr : Bool) :
    (permutations[pos j.val wr]?).map
      (fun d => decode (Permutation.expected e (rowClaims m) d)) =
        some (factor e (pick wr (leaf m j.val))) := by
  rw [(cache_index j wr).1,Option.map_some,checkAt,leaf]
  split
  · exact congrArg some (port_factor e m wr)
  · cases wr <;> exact congrArg some (MemoryCells.access_factor _ _ _)

end Algebra

/-! Trace only the copy and product prefixes feeding the two masks.
An unsupported wire has a distinct out-of-range label. Thus the list
test retains repeats and detects a missing, reordered or extra leaf. -/
def gather (f : Nat → List Nat) (g : Simple.Gate) : List Nat :=
  match g.op with
  | .copy => f g.a
  | .product => f g.a ++ f g.b
  | _ => [1139]

def tree : Nat → Nat → List Nat
  | 0, i => [i]
  | n+1, i =>
    match (Delegation.Gate.gates n)[i]? with
    | some g => gather (tree n) g
    | none => [1139]

def locations (wr : Bool) := List.ofFn fun j : Fin 44 => 338 + pos j.val wr

theorem wiring :
    tree 6 0 = [336] ∧ tree 6 1 = locations false ∧ tree 6 2 = locations true ∧
    (Delegation.Gate.gates 6).take 2 = [⟨.mask,1,0,0,0⟩,⟨.mask,2,0,0,0⟩] := by
  decide +kernel

/-! `prover/src/gkr/witness_gen/delegation_circuits/memory.rs:91–101,131–286`
and `prover/src/tracers/oracles/transpiler_oracles/delegation.rs:146–149,206–257`.
A delegation timestamp is already cycle plus one. Unused rows are zero. -/
def inv (m : Flat) := std (load m 223) + 524288 * std (load m 224)

def aligned (m : Flat) : Prop :=
  std (load m 2) < 65536 ∧ std (load m 2) % 128 = 0 ∧
  std (load m 150) < 65536 ∧ std (load m 150) % 64 = 0 ∧
  std (load m 223) < 524288 ∧ std (load m 223) % 4 = 1 ∧ std (load m 224) < 524288

instance (m : Flat) : Decidable (aligned m) := by unfold aligned; infer_instance

def rowOK (m : Flat) (on : Bool) : Bool :=
  m.size == 225 && m.all (fun w => decide (w.toNat < p)) &&
  (if on then bit m 222 && decide (aligned m) else m.all (· == 0))

variable {m : Flat} {on : Bool}

theorem checked (ok : rowOK m on = true) :
    m.size = 225 ∧ (∀ i (hi : i < m.size), m[i].toNat < p) ∧
    load m 222 = num on.toNat ∧ bit m 222 = on ∧
    (on = true → aligned m) ∧ (on = false → ∀ i (hi : i < m.size), m[i] = 0) := by
  rw [rowOK,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨sz,w⟩,ok⟩ := ok
  refine ⟨sz,by simpa only [Array.all_eq_true,decide_eq_true_eq] using w,?_⟩
  cases on
  · simp only [Bool.false_eq_true,↓reduceIte,Array.all_eq_true,beq_iff_eq] at ok
    have z : load m 222 = num 0 := by
      have i : 222 < m.size := by omega
      rw [load,Array.getElem?_eq_getElem i,ok 222 i]
      rfl
    exact ⟨z,by rw [bit,z]; rfl,by intro h; contradiction,fun _ => ok⟩
  · simp only [↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨beq_iff_eq.mp ok.1,ok.1,fun _ => ok.2,by intro h; contradiction⟩

theorem exact_word (ok : rowOK m on = true) (c : Fin 225) :
    ∃ w : Word, m[c.val]? = some w ∧ NC4.Raw.check w = true ∧
      (load m c.val).val = w.toNat ∧ (Host.toWord w).toNat = std (load m c.val) := by
  obtain ⟨sz,can,_⟩ := checked ok
  have i : c.val < m.size := by omega
  have val : (load m c.val).val = m[c.val].toNat := by
    rw [load,Array.getElem?_eq_getElem i]
    exact Nat.mod_eq_of_lt (can _ i)
  exact ⟨m[c.val],Array.getElem?_eq_getElem i,(NC4.Raw.checked _).mpr (can _ i),
    val,by rw [Host.to_std (can _ i),Ext.limb_val,std,val]; rfl⟩

private theorem plus (x : Scalar) (j : Nat) : add x j = num (std x + j) := by
  conv => lhs; rw [← MemoryCells.restore x]
  apply Fin.ext
  change (std x * Ext.R % p + j * Ext.R % p) % p = (std x + j)*Ext.R % p
  rw [← Nat.add_mod,Nat.add_mul]

theorem write_time (ok : rowOK m true = true) (j : Fin 43) :
    let w := (leaf m j.val).2
    w.timeLo = num ((inv m + 2) % 524288) ∧ w.timeHi = num ((inv m + 2) / 524288) := by
  obtain ⟨_,_,_,_,lo,step,_⟩ := (checked ok).2.2.2.2.1 rfl
  rw [leaf,ite_eq_right (by omega : j.val ≠ 43)]
  change add (load m 223) 2 = _ ∧ load m 224 = _
  rw [plus,← MemoryCells.restore (load m 224)]
  unfold inv
  constructor <;> apply congrArg num <;> omega

/-- The aligned low address cannot carry into the unchanged high column. -/
theorem indirect (ok : rowOK m true = true) (state : Bool)
    (k : Fin (if state then 24 else 16)) :
    let j := (if state then 1 else 26) + k.val
    let b := if state then 2 else 150
    let lo := std (load m b) + 4*k.val
    let a := leaf m j
    lo < 65536 ∧ a.1.addressLo = num lo ∧ a.2.addressLo = num lo ∧
      a.1.addressHi = load m (b+1) ∧ a.2.addressHi = load m (b+1) := by
  obtain ⟨a,b,c,d,_⟩ := (checked ok).2.2.2.2.1 rfl
  cases state <;> dsimp only [Bool.false_eq_true,↓reduceIte] at k ⊢
  · have hk : k.val < 16 := k.isLt
    have u : 26 + k.val ≠ 43 := by omega
    have v : ¬ 26 + k.val ≤ 24 := by omega
    have w : 26 + k.val ≤ 41 := by omega
    have z : 26 + k.val ≠ 25 := by omega
    simp [leaf,u,access,query,v,w,z,Access.cell,Ref.get,plus]
    omega
  · have hk : k.val < 24 := k.isLt
    have u : 1 + k.val ≠ 43 := by omega
    have v : 1 + k.val ≤ 24 := by omega
    simp [leaf,u,access,query,v,Access.cell,Ref.get,plus]
    omega

def ordinary (m : Flat) : List Entry :=
  if bit m 222 then List.ofFn fun j : Fin 44 => leaf m j.val else []

theorem execute (ok : rowOK m on = true) :
    ordinary m = if on then List.ofFn (fun j : Fin 44 => leaf m j.val) else [] := by
  rw [ordinary,(checked ok).2.2.2.1]

noncomputable def fromCache (e : Words) (m : Flat) (i : Nat) : L :=
  ((permutations[i-338]?).map
    (fun d => decode (Permutation.expected e (rowClaims m) d))).getD 0

/-- The product of the actual cache leaves under the generated mask
at a Boolean row, with both sides in exact access order. -/
theorem products (e : Words) (ok : rowOK m on = true) (wr : Bool) :
    let xs := tree 6 (if wr then 2 else 1)
    let z := (xs.map (fromCache e m)).prod
    (z - 1) * Native.liftWord (load m 222).val + 1 =
      ((ordinary m).map fun x => factor e (pick wr x)).prod := by
  have tree_eq : tree 6 (if wr then 2 else 1) = locations wr := by
    cases wr
    · exact wiring.2.1
    · exact wiring.2.2.1
  have key (j : Fin 44) : fromCache e m (338 + pos j.val wr) =
      factor e (pick wr (leaf m j.val)) := by
    rw [fromCache,Nat.add_sub_cancel_left,generated_factor]
    rfl
  dsimp only
  rw [tree_eq,locations,List.map_ofFn,execute ok,(checked ok).2.2.1,MemoryCells.lift_num]
  cases on <;> simp [Function.comp_def,key]


/-- Check the local cross-family transition on raw words only. The
caller matches this invocation to its actual Unified row. See
`riscv_transpiler/src/replayer/delegations/blake2_round_function.rs`
lines 91–124,210–256. The virtual register is touched in opposite order. -/
def callOK (u b : Flat) :=
  MemoryCells.rowOK u && bit u 21 && rowOK b true &&
  decide (load u 9 = num 0 ∧ load u 10 = num Delegation.kind ∧ load u 11 = num 0 ∧
    load u 5 = num 0 ∧ load u 6 = num 0 ∧ load u 7 = num 0 ∧ load u 8 = num 0 ∧
    load b 223 = num (MemoryCells.clock u % 524288 + 1) ∧
    load b 224 = num (MemoryCells.clock u / 524288))

theorem reversal {u b : Flat} (ok : callOK u b = true) :
    bit u 21 = true ∧ bit b 222 = true ∧ MemoryCells.entry u 1 = (port b).swap := by
  simp only [callOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨v,a⟩,w⟩,s,x,y,r,t,l,h,z,k⟩ := ok
  refine ⟨a,(checked w).2.2.2.1,?_⟩
  have valid := (MemoryCells.row_iff _).mp v
  change MemoryCells.entry u (Fin.castSucc (1 : Fin 3)) = _
  rw [MemoryCells.ram_eq valid]
  have flag : bit u 9 = false := by rw [bit,s]; rfl
  simp [MemoryCells.ram,MemoryCells.address,port,flag,x,y,r,t,l,h,z,k]

/-!
Chunk records for the two witnesses. In `circuit_defs/trace_and_split/src/lib.rs`
lines 269–290 and 340–365 take `witness_chunk.len()` and the pre-commitment
`memory_trace.column_major_trace`. For each consecutive block of 4096 rows,
emit each column's block in order as LE32 `as_u32_raw_repr()`. Use logical
rows, before packing, without bit reversal. A chunk may be checked and
released independently using `scan`. The tape is the indexed view of
the same chunks. No occurrence or list of emitted pairs is recorded.
-/
def height := 4096
def blocks (unified : Bool) := if unified then 4096 else 256
def width (unified : Bool) := if unified then 38 else 225

def unpack (n : Nat) (b : ByteArray) (r : Nat) : Flat :=
  Array.ofFn fun i : Fin n =>
    let k := 4 * (i.val * height + r)
    NC4.Sparse.quad (MemoryCells.octet b k) (MemoryCells.octet b (k+1))
      (MemoryCells.octet b (k+2)) (MemoryCells.octet b (k+3))

def accept (unified : Bool) (m : Flat) (on : Bool) :=
  if unified then MemoryCells.rowOK m && (bit m 21 == on) else rowOK m on

def scan (unified : Bool) (used block : Nat) (b : ByteArray) : Bool :=
  decide (block < blocks unified ∧ used ≤ blocks unified * height ∧
          b.size = 4 * (width unified * height)) &&
  MemoryCells.every (fun r => accept unified (unpack (width unified) b r)
    (decide (block * height + r < used))) height

private theorem every (f : Nat → Bool) (n : Nat) :
    MemoryCells.every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [MemoryCells.every]
  | succ n ih =>
    rw [MemoryCells.every]
    cases h : f n with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact iff_of_false id fun a => by simpa [h] using a n (Nat.lt_succ_self _)
    | true =>
      rw [ite_eq_left rfl,ih]
      exact ⟨fun a i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
        (a i) (fun e => e.symm ▸ h),fun a i hi => a i (Nat.lt_succ_of_lt hi)⟩

theorem scan_iff (u : Bool) (n k : Nat) (b : ByteArray) :
    scan u n k b = true ↔
      (k < blocks u ∧ n ≤ blocks u * height ∧ b.size = 4 * (width u * height)) ∧
      ∀ r < height, accept u (unpack (width u) b r) (decide (k*height + r < n)) = true := by
  rw [scan,Bool.and_eq_true,decide_eq_true_eq,every]

/-- In-bounds byte correspondence for both shapes. -/
theorem bytes_at {u : Bool} {n k : Nat} {b : ByteArray} (ok : scan u n k b = true)
    (r : Fin height) (c : Fin (width u)) :
    let i := 4 * (c.val * height + r.val)
    let m := unpack (width u) b r.val
    ∃ w : Word, m[c.val]? = some w ∧ NC4.Raw.check w = true ∧
      (load m c.val).val = w.toNat ∧
      ∃ h : i + 3 < b.size, NC4.Sparse.le w =
        [(b[i]'(by omega)).toBitVec,(b[i+1]'(by omega)).toBitVec,
         (b[i+2]'(by omega)).toBitVec,(b[i+3]'h).toBitVec] := by
  obtain ⟨⟨_,_,size⟩,rows⟩ := (scan_iff _ _ _ _).mp ok
  have h := rows r.val r.isLt
  have ok' : ∃ w : Word, (unpack (width u) b r.val)[c.val]? = some w ∧
      NC4.Raw.check w = true ∧ (load (unpack (width u) b r.val) c.val).val = w.toNat := by
    cases u <;> simp only [accept,Bool.false_eq_true,↓reduceIte] at h
    · obtain ⟨w,a,d,v,_⟩ := exact_word h c
      exact ⟨w,a,d,v⟩
    · obtain ⟨w,a,d,v,_⟩ := MemoryCells.read_exact
        ((MemoryCells.row_iff _).mp (Bool.and_eq_true_iff.mp h).1) c
      exact ⟨w,a,d,v⟩
  obtain ⟨w,hw,can,v⟩ := ok'
  have last : 4 * (c.val * height + r.val) + 3 < b.size := by
    have rc : r.val < 4096 := r.isLt
    have cc := c.isLt
    unfold height at size ⊢
    omega
  refine ⟨w,hw,can,v,last,?_⟩
  simp only [unpack,Array.getElem?_ofFn,c.isLt,↓reduceDIte,Option.some.injEq] at hw
  rw [← hw,NC4.Sparse.le_quad]
  have byte (j : Nat) (h : j < b.size) : MemoryCells.octet b j = (b[j]'h).toBitVec := by
    rw [MemoryCells.octet,getElem?_pos b j h]; rfl
  rw [byte _ (by omega),byte _ (by omega),byte _ (by omega),byte _ last]

structure Tape where
  used : Nat
  chunks : Array ByteArray

def Tape.chunk (a : Tape) (k : Nat) := a.chunks[k]?.getD ByteArray.empty
def Tape.row (a : Tape) (u : Bool) (r : Nat) :=
  unpack (width u) (a.chunk (r / height)) (r % height)

def Tape.check (a : Tape) (u : Bool) :=
  a.chunks.size == blocks u &&
  MemoryCells.every (fun k => scan u a.used k (a.chunk k)) (blocks u)

theorem tape_iff (a : Tape) (u : Bool) :
    a.check u = true ↔ a.chunks.size = blocks u ∧
      ∀ k < blocks u, scan u a.used k (a.chunk k) = true := by
  rw [Tape.check,Bool.and_eq_true,beq_iff_eq,every]

theorem row_at {a : Tape} {u : Bool} (ok : a.check u = true)
    (r : Fin (blocks u * height)) :
    a.used ≤ blocks u * height ∧ accept u (a.row u r.val) (decide (r.val < a.used)) = true := by
  have h := (tape_iff a u).mp ok
  have pos : 0 < height := by decide
  have k : r.val / height < blocks u := (Nat.div_lt_iff_lt_mul pos).mpr r.isLt
  obtain ⟨⟨_,sz,_⟩,rows⟩ := (scan_iff _ _ _ _).mp (h.2 _ k)
  have hr := rows _ (Nat.mod_lt r.val pos)
  rw [Nat.mul_comm (r.val / height) height,Nat.div_add_mod] at hr
  exact ⟨sz,hr⟩

theorem chunk_index {a : Tape} {u : Bool} (ok : a.check u = true)
    (r : Fin (blocks u * height)) :
    ∃! kr : Fin a.chunks.size × Fin height, r.val = kr.1.val * height + kr.2.val := by
  have sz := ((tape_iff a u).mp ok).1
  have bound : r.val < blocks u * 4096 := r.isLt
  refine ⟨(⟨r.val / 4096,by omega⟩,⟨r.val % 4096,by unfold height; omega⟩),?_,?_⟩
  · dsimp only [height]
    omega
  · rintro ⟨i,j⟩ h
    have hj : j.val < 4096 := j.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only [height] at * <;> omega

/-! One Unified sequence with two real windows and one delegation
sequence. Unlike a coset, each cap group contributes a component.
Only this two-component terminal shape is accepted here. -/
structure Frame where
  top0 : Word
  top1 : Word
  terminal : Words
  mainCap : Words
  blakeCap : Words

def Frame.caps (f : Frame) : CPU.Caps Words :=
  ⟨[(.unified_reduced_machine,[[f.mainCap]])],[],
    [(.blake2_with_extended_control,[[f.blakeCap]])]⟩

def Frame.ok (f : Frame) :=
  MemoryCells.tailOK f.terminal &&
  decide (f.top0.toNat < f.top1.toNat ∧ f.top1.toNat < topLimit ∧
    f.mainCap.length = 128 ∧ f.blakeCap.length = 128)

def shapes : List LayoutRead.Shape :=
  [⟨.unified_reduced_machine,0,2^24,3,2⟩,⟨.blake2_with_extended_control,0,2^20,43,0⟩]

theorem inventory_exact (f : Frame) :
    f.caps.count = 2 ∧
    CPU.indices f.caps.bins =
      [(.unified_reduced_machine,0),(.blake2_with_extended_control,0)] ∧
    LayoutRead.plan f.caps 0 = shapes := by
  exact ⟨rfl,rfl,rfl⟩

structure Job where
  frame : Frame
  main : Tape
  blake : Tape

def Job.piece (a : Job) : MemoryCells.Piece :=
  ⟨a.main.used,a.frame.top0,a.frame.top1,a.main.row true⟩

def Job.check (a : Job) := a.frame.ok && a.main.check true && a.blake.check false

def Job.columns (a : Job) : LayoutRead.Columns where
  shapes := shapes
  execute i r := if i = 0 then bit (a.piece.row r) 21 else bit (a.blake.row false r) 222
  ram i r j := if i = 0 then MemoryCells.entry (a.piece.row r) ⟨j%4,Nat.mod_lt _ (by decide)⟩
    else leaf (a.blake.row false r) j
  last i r := if i = 0 then MemoryCells.entry (a.piece.row r) 3 else port (a.blake.row false r)
  word _ w r := MemoryCells.window (a.piece.row r) r w (a.piece.top w)
  reg := MemoryCells.reg a.frame.terminal
  pc := MemoryCells.pc a.frame.terminal

variable {a : Job}
theorem valid (ok : a.check = true) :
    a.frame.ok = true ∧ a.piece.sound = true ∧
    ∀ r : Fin (2^20), rowOK (a.blake.row false r.val) (decide (r.val < a.blake.used)) = true := by
  simp only [Job.check,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,?_,fun r => (row_at ok.2 r).2⟩
  rw [MemoryCells.Piece.sound,Bool.and_eq_true,decide_eq_true_eq,every]
  exact ⟨(row_at ok.1.2 ⟨0,by decide⟩).1,fun r hr => (row_at ok.1.2 ⟨r,hr⟩).2⟩

theorem blake_columns (ok : a.check = true) (r : Fin (2^20)) :
    let m := a.blake.row false r.val
    (a.columns.execute 1 r.val = true ↔ r.val < a.blake.used) ∧
    (∀ j : Fin 44, LayoutRead.lane a.columns 1 r.val j = leaf m j.val) ∧
    (if a.columns.execute 1 r.val then
      List.ofFn (LayoutRead.lane (n := 44) a.columns 1 r.val) else []) = ordinary m := by
  have h := ((checked ((valid ok).2.2 r)).2.2.2.1)
  have all (j : Fin 44) :
      LayoutRead.lane a.columns 1 r.val j = leaf (a.blake.row false r.val) j.val := by
    rw [LayoutRead.lane]
    split
    · rfl
    · have hj : j.val = 43 := by omega
      rw [hj]
      rfl
  refine ⟨?_,all,?_⟩
  · change bit _ 222 = true ↔ _
    rw [h,decide_eq_true_eq]
  · rw [funext all]
    rfl

/-- The semantic lists are for the existing audit theorem. Run the
chunk checks instead of materializing the denotation. -/
def Job.emitted (a : Job) :=
  LayoutRead.serialization (inventory a.frame.caps.bins 0) a.columns
def Job.sides (a : Job) : LayoutRead.Sides :=
  ⟨a.emitted.map Prod.fst,a.emitted.map Prod.snd⟩

theorem audit (a : Job) :
    LayoutRead.audit a.frame.caps 0 a.columns a.emitted a.sides = true :=
  LayoutRead.audit_of_check ((LayoutRead.check_iff _ _ _ _).mpr
    ⟨(inventory_exact a.frame).2.2.symm,rfl⟩) (by rw [(inventory_exact a.frame).1]; decide)

noncomputable def Job.trace (a : Job) (_ok : a.check = true) := a.sides.trace (LayoutRead.fits (audit a))

theorem decodes (ok : a.check = true) :
    (LayoutRead.table (inventory a.frame.caps.bins 0) a.columns).Decodes (a.trace ok) := by
  obtain ⟨ix,h⟩ := LayoutRead.evidence (audit a)
  exact Rows.decodes_collected _ ix h

theorem memory_bound {J K : Type} (s : Blocks.Concrete.Scenario J K)
    {hdr : CPU.Bridge.Header J} (slot : hdr.slot = .memory) (i : Nat)
    (count : hdr.components = 2) (ok : a.check = true)
    (keyed : s.trace (hdr.key i) = a.trace ok)
    (action : s.test (hdr.key i) = NativeMemoryTrials.action (s.trace (hdr.key i))) :
    hdr.bound s i :=
  LayoutRead.memory_bound s slot i ((inventory_exact _).1.trans count.symm)
    (audit a) keyed action

private theorem prefix_card (n k : Nat) (f : Fin n → Bool) (size : k ≤ n)
    (h : ∀ i, f i = true ↔ i.val < k) :
    Fintype.card {i // f i = true} = k := by
  let eqv : {i // f i = true} ≃ Fin k :=
    ⟨fun i => ⟨i.val.val,(h i.val).mp i.property⟩,
      fun j => ⟨⟨j.val,lt_of_lt_of_le j.isLt size⟩,(h _).mpr j.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr eqv).trans (Fintype.card_fin _)

def Job.count (a : Job) := a.main.used * 4 + 2 * 2^24 + a.blake.used * 44 + 33

private theorem counted (ok : a.check = true) (proj : Pair → NativeSampler.Memory.Row L) :
    let d := LayoutRead.table (inventory a.frame.caps.bins 0) a.columns
    (d.side proj).card = a.count := by
  let cs : Fin 2 → Positions.Component := inventory a.frame.caps.bins 0
  let d := LayoutRead.table cs a.columns
  have h := ok
  simp only [Job.check,Bool.and_eq_true] at h
  have u := h.1.2
  have b := h.2
  have main : Fintype.card (d.Active ⟨0,by decide⟩) = a.main.used := by
    refine prefix_card (2^24) a.main.used (fun i => bit (a.main.row true i.val) 21)
      (row_at u ⟨0,by decide⟩).1 ?_
    intro i
    have bitEq := (row_at u i).2
    simp only [accept,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at bitEq
    rw [bitEq.2,decide_eq_true_eq]
  have bl : Fintype.card (d.Active ⟨1,by decide⟩) = a.blake.used :=
    prefix_card (2^20) a.blake.used (fun i => bit (a.blake.row false i.val) 222)
      (row_at b ⟨0,by decide⟩).1 fun i => (blake_columns ok i).1
  change (d.side proj).card = _
  rw [Table.side_card]
  rw [Fin.sum_univ_two]
  change Fintype.card (d.Active ⟨0,by decide⟩) * 4 + 2 * 2^24 +
    (Fintype.card (d.Active ⟨1,by decide⟩) * 44 + 0 * 2^24) + 33 = _
  rw [main,bl,Nat.zero_mul,Nat.add_zero]
  rfl

theorem cardinalities (ok : a.check = true) :
    (a.trace ok).reads.card = a.count ∧ (a.trace ok).writes.card = a.count ∧
      a.count ≤ 146800673 := by
  have dec := decodes ok
  rw [dec.1,dec.2]
  refine ⟨counted ok _,counted ok _,?_⟩
  simp only [Job.check,Bool.and_eq_true] at ok
  have u : a.main.used ≤ 2^24 := (row_at ok.1.2 ⟨0,by decide⟩).1
  have b : a.blake.used ≤ 2^20 := (row_at ok.2 ⟨0,by decide⟩).1
  unfold Job.count
  omega

/-! Boolean Unified reference inputs for `NativeWorkGkrOrigin`. The memory
trace fixes five of the 25 regular inputs. The other twenty (3 through
22) require independent lookup data, e.g. the regular layer-2 inputs after
layer 1 of `prover/src/gkr/prover/mod.rs` at lines 1253–1280. The vertex
order uses least significant coordinate first, as in `Generated.virtuals`.
The tables must be fixed before the corresponding replies. -/
section Vertex
open MemoryCells (Piece)
def index : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * index bs

theorem index_bound (bs : List Bool) : index bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [index,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem inline_wires :
    (placement 1).take 7 = List.range 7 ∧
    (MemoryCells.gates 1 0).drop 14 = [⟨.copy,6,0,0,0⟩,⟨.copy,5,0,0,0⟩] ∧
    (((MemoryCells.gates 1 0).take 14).map Simple.arity).sum = 23 := by
  decide +kernel

abbrev More := Nat → Fin 20 → Fin 6 → Word

def first (e : Words) (m : Flat) :=
  MemoryCells.nextLayer ((MemoryCells.gates 1 0).take 3) 5 (MemoryCells.pairs e m)

def injected (a : Piece) (e : Words) (r : Nat) (read : Bool) : Ext.Elem :=
  let q : Generated.Context := ⟨e,[a.top0,a.top1],[]⟩
  let w := MemoryCells.embed (MemoryCells.virtual (a.row r) r)
  Ext.mul (Generated.ramRow q w 0 read) (Generated.ramRow q w 1 read)

def tables (a : Piece) (e : Words) (rest : More) : GkrOrigin.Reference.Tables :=
  fun v j =>
    let r := index v
    if j.val < 3 then ((first e (a.row r))[j.val]?.getD Ext.zero).raw
    else if h : j.val < 23 then rest r ⟨j.val-3,by omega⟩
    else (injected a e r (j.val == 23)).raw

variable (a : Piece) (e : Words) (rest : More) (v : List Bool)

theorem remaining (i : Fin 20) :
    tables a e rest v ⟨i.val+3,by omega⟩ = rest (index v) i := by
  simp only [tables,show ¬i.val + 3 < 3 by omega,↓reduceIte,
    dite_eq_left (by omega : i.val + 3 < 23)]
  congr 1

private theorem fed (f : Nat → Ext.Elem) (i : Nat) (h : i < 3) :
    Ext.get (MemoryCells.feed 3 f) i = Ext.packed (f i).raw := by
  rw [Ext.get]
  apply congrArg Ext.packed
  funext j
  rw [RetainedEpilogue.atWord,MemoryCells.feed,List.getElem?_ofFn,dite_eq_left (by omega)]
  have x : (6*i+j.val) / 6 = i := by omega
  have y : (⟨(6*i+j.val) % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = j := by
    apply Fin.ext
    dsimp
    omega
  simp only [Option.getD,x,y]

private theorem wired (i : Nat) (hi : i < 3) :
    Ext.get (GkrOrigin.Reference.packed (tables a e rest) v) i =
      Ext.get (MemoryCells.feed 3 fun j => (first e (a.row (index v)))[j]?.getD Ext.zero) i := by
  rw [fed _ _ hi,GkrOrigin.Reference.read _ _ ⟨i,by omega⟩]
  simp only [tables,hi,↓reduceIte]

theorem masks (ctx : Generated.Context) :
    (GkrOrigin.Reference.vertex ctx (tables a e rest) v).take 2 =
      MemoryCells.masked e (a.row (index v)) := by
  rw [GkrOrigin.Reference.vertex,Generated.values,GkrOrigin.Reference.blocks2,
    MemoryCells.masked,MemoryCells.wiring.2.2.2.2]
  change _ = Simple.values _ Ext.zero (MemoryCells.feed 3 fun j =>
    (first e (a.row (index v)))[j]?.getD Ext.zero)
  simp (disch := decide) only [List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Generated.Block.values,Simple.values,Simple.eval,List.cons_append,
    List.nil_append,List.take_succ_cons,List.take_zero,wired]

private theorem repack (x : Ext.Elem) : decode (Ext.packed x.raw) = decode x := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2
  rw [Ext.packed_raw]

theorem window_columns (n : v.length = 24) :
    let f := GkrOrigin.staticCols (tables a e rest)
    let w := fun i => MemoryCells.window (a.row (index v)) (index v) i (a.top i)
    f 14 v = factor e (w 0).1 * factor e (w 1).1 ∧
    f 15 v = factor e (w 0).2 * factor e (w 1).2 := by
  have bound := index_bound v
  rw [n] at bound
  have h0 := MemoryCells.inline_factors a e ⟨index v,bound⟩ 0
  have h1 := MemoryCells.inline_factors a e ⟨index v,bound⟩ 1
  change GkrOrigin.Reference.source (tables a e rest) v 23 = _ ∧
    GkrOrigin.Reference.source (tables a e rest) v 24 = _
  rw [GkrOrigin.Reference.source_read _ _ ⟨23,by decide⟩,
    GkrOrigin.Reference.source_read _ _ ⟨24,by decide⟩]
  change decode (Ext.packed (injected a e (index v) true).raw) = _ ∧
    decode (Ext.packed (injected a e (index v) false).raw) = _
  rw [repack,repack,injected,injected,model_mul,model_mul]
  exact ⟨congrArg₂ (· * ·) h0.1 h1.1,congrArg₂ (· * ·) h0.2 h1.2⟩

theorem main_columns (ok : a.sound = true) (n : v.length = 24) :
    let f := GkrOrigin.staticCols (tables a e rest)
    let xs := MemoryCells.ordinary (a.row (index v))
    f 0 v = (xs.map fun x => factor e x.1).prod ∧
    f 1 v = (xs.map fun x => factor e x.2).prod := by
  have bound := index_bound v
  rw [n] at bound
  let ctx : Generated.Context := ⟨e,[a.top0,a.top1],[]⟩
  have h := congrArg (List.map decode) (masks a e rest v ctx)
  rw [List.map_take,GkrOrigin.Reference.generated16,
    MemoryCells.masked_products e (MemoryCells.piece_exact _ ok ⟨index v,bound⟩).1] at h
  simp only [GkrOrigin.Reference.expressions,List.take_succ_cons,List.take_zero] at h
  exact ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩

end Vertex

namespace Archive
open NC4.Sparse (Byte bytesOf)
open RetainedEpilogue (atWord)
open FinalizeRead (Sample)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

/-! The three input slices in `inspect_reader.lean:19–29,61–79` for
`fixtures/native/erc20_320.le32`. The counts and tops are ordinary words.
Verification and draw framing is `prover_pipeline/examples/ff09_reader.rs:10–43`.
Only three source segments are checked here. The intervening WHIR records
belong to VerifierReads.audit. No witness column is inferred from a cap. -/
def segment (w : Words) (i n : Nat) := (w.drop i).take n
def header (w : Words) := w.take 271
def frame (w : Words) : Frame :=
  ⟨atWord w 271,atWord w 272,segment (header w) 128 99,segment w 401 128,segment w 186274 128⟩

def machine (w : Words) :=
  [128,(frame w).top0,(frame w).top1] ++ List.replicate 13 0 ++ (frame w).mainCap

def memory (w : Words) : HashRead.Source :=
  .memory (header w) (atWord w 186145) (machine w) (frame w).blakeCap

def unified (w : Words) : HashRead.Source :=
  .lookup .unified_reduced_machine
    ⟨[(frame w).top0,(frame w).top1],segment w 273 128,(frame w).mainCap,segment w 529 128⟩
    (header w)
def blake (w : Words) : HashRead.Source :=
  .lookup .blake2_with_extended_control
    ⟨[],segment w 186146 128,(frame w).blakeCap,segment w 186402 128⟩ (header w)

def nonce (w : Words) (i : Nat) :=
  UInt64.ofNat (Statement.packedNonce (atWord w i) (atWord w (i+1)))

def shape (w : Words) :=
  decide (w.length = 351541 ∧ atWord w 269 = 1 ∧ atWord w 270 = 1 ∧ atWord w 186145 = 1)
    && (frame w).ok

theorem shape_exact {w : Words} (h : shape w = true) :
    w.length = 351541 ∧ atWord w 269 = 1 ∧ atWord w 270 = 1 ∧ atWord w 186145 = 1 ∧
    (frame w).ok = true ∧ (header w).length = 271 ∧
    (frame w).mainCap.length = 128 ∧ (frame w).blakeCap.length = 128 ∧
    LayoutRead.plan (frame w).caps 0 = shapes := by
  rw [shape,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := h.2
  rw [Frame.ok,Bool.and_eq_true,decide_eq_true_eq] at k
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2,by
    rw [header,List.length_take,h.1.1]; rfl,k.2.2.2.1,k.2.2.2.2,(inventory_exact _).2.2⟩

theorem boundaries {w : Words} (h : shape w = true) (i : Fin 32) :
    MemoryCells.reg (frame w).terminal i.val =
      (MemoryCells.finalCell 0 i.val (Statement.register (header w) i.val),
       MemoryCells.finalCell 0 i.val ⟨0,0,0⟩) ∧
    MemoryCells.pc (frame w).terminal =
      (MemoryCells.finalCell 2 0 (Statement.finalPC (header w)),
       MemoryCells.finalCell 2 0 Statement.initialPC) := by
  have k := (MemoryCells.header _ (shape_exact h).2.2.2.2.2.1 i).2
  exact ⟨congrArg (fun c => (MemoryCells.finalCell 0 i.val c,
    MemoryCells.finalCell 0 i.val ⟨0,0,0⟩)) k.1,
    congrArg (fun c => (MemoryCells.finalCell 2 0 c,
      MemoryCells.finalCell 2 0 Statement.initialPC)) k.2⟩

def part (b : ByteArray) (start stop : Nat) : List Byte :=
  (b.extract start stop).data.toList.map UInt8.toBitVec

def observe (s : HashRead.Source) (n : UInt64) (bs : List Byte) :
    Option (FinalizeRead.Row × Sample) := do
  let r ← FinalizeRead.decode ((bs.drop 4).take 76)
  let t ← VerifierReads.capture s n r bs
  return (r,t)

theorem observe_iff {s : HashRead.Source} {n : UInt64} {bs : List Byte}
    {r : FinalizeRead.Row} {t : Sample} :
    observe s n bs = some (r,t) ↔
      (bs.drop 4).take 76 = r.bytes ∧ VerifierReads.capture s n r bs = some t := by
  simp only [observe,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
    Prod.mk.injEq,FinalizeRead.decode_iff]
  constructor
  · rintro ⟨x,h,y,k,rfl,rfl⟩
    exact ⟨h,k⟩
  · exact fun h => ⟨r,h.1,t,h.2,rfl,rfl⟩

def check (w : Words) (reader : ByteArray) : Bool :=
  shape w && decide (reader.size = 17676) &&
  (observe (unified w) (nonce w 657) (part reader 0 168)).isSome &&
  (observe (blake w) (nonce w 186530) (part reader 8132 8300)).isSome &&
  match observe (memory w) (nonce w 351475) (part reader 15876 17676) with
  | some (_,t) => decide (externalWords (header w) = t.reduced)
  | none => false

variable {w : Words} {reader : ByteArray}

theorem sources (h : check w reader = true) :
    shape w = true ∧ reader.size = 17676 ∧
    (∃ r t, VerifierReads.capture (unified w) (nonce w 657) r (part reader 0 168) = some t) ∧
    (∃ r t, VerifierReads.capture (blake w) (nonce w 186530) r (part reader 8132 8300) = some t) ∧
    ∃ r t, VerifierReads.capture (memory w) (nonce w 351475) r
      (part reader 15876 17676) = some t ∧ ((part reader 15876 17676).drop 4).take 76 = r.bytes ∧
      externalWords (header w) = t.reduced ∧
      Statement.challengeOK (header w) (memory w).seed r.lo r.hi = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨shapeOK,len⟩,⟨⟨u,x⟩,hu⟩⟩,⟨⟨b,y⟩,hb⟩⟩,rest⟩ := h
  refine ⟨shapeOK,len,⟨u,x,(observe_iff.mp hu).2⟩,⟨b,y,(observe_iff.mp hb).2⟩,?_⟩
  split at rest
  · rename_i r t he
    have got := (observe_iff.mp he).2
    exact ⟨r,t,got,(observe_iff.mp he).1,of_decide_eq_true rest,VerifierReads.memory got (of_decide_eq_true rest)⟩
  · exact (Bool.false_ne_true rest).elim

/-- The 42 challenge limbs used by the physical row factors come from
the observed 43 iterator reads, dropping the work word. -/
theorem challenges (h : check w reader = true) (j : Fin 7) (i : Fin 6) :
    ∃ r : FinalizeRead.Row, ((part reader 15876 17676).drop 4).take 76 = r.bytes ∧
      ((externalWords (header w)).map BitVec.toNat)[j.val * 6 + i.val]? =
        some (NativeSampler.reduce
          (NativeSampler.DrawLayout.sample (Statement.result (memory w).seed r.lo r.hi) j.val i).val) := by
  obtain ⟨r,t,hc,bytes,eq,_⟩ := (sources h).2.2.2.2
  rw [eq]
  exact ⟨r,bytes,(VerifierReads.coefficients hc j.val j.isLt i).2⟩

def attach (w : Words) (u b : Tape) : Job := ⟨frame w,u,b⟩
def validate (w : Words) (reader : ByteArray) (u b : Tape) :=
  check w reader && u.check true && b.check false

theorem checked_job {u b : Tape} (h : validate w reader u b = true) :
    (attach w u b).check = true ∧
    LayoutRead.audit (frame w).caps 0 (attach w u b).columns
      (attach w u b).emitted (attach w u b).sides = true := by
  simp only [validate,Bool.and_eq_true] at h
  have frameOK := (shape_exact (sources h.1.1).1).2.2.2.2.1
  refine ⟨?_,audit (attach w u b)⟩
  simp only [attach,Job.check,Bool.and_eq_true]
  exact ⟨⟨frameOK,h.1.2⟩,h.2⟩

/-- Optional comparison against the independent verification, full draw,
reduced coefficients and last digest from `inspect_events.lean`. -/
structure Files where
  verification : List Byte
  draw : List Byte
  reduced : List Byte
  last : List Byte

def agrees (r : FinalizeRead.Row) (t : Sample) (f : Files) :=
  decide (f.verification = r.bytes ∧ f.draw = bytesOf t.padded ∧
    f.reduced = bytesOf t.reduced ∧ f.last = bytesOf (List.ofFn t.last))

def compareRun (s : HashRead.Source) (n : UInt64) (bs : List Byte) (f : Files) :=
  match observe s n bs with
  | some (r,t) => agrees r t f
  | none => false

theorem agreement {s : HashRead.Source} {n : UInt64} {bs : List Byte} {f : Files}
    (ok : compareRun s n bs f = true) :
    ∃ r t, VerifierReads.capture s n r bs = some t ∧ f.verification = r.bytes ∧
      f.draw = bytesOf t.padded ∧ f.reduced = bytesOf t.reduced ∧
      f.last = bytesOf (List.ofFn t.last) := by
  unfold compareRun at ok
  split at ok
  · rename_i r t h
    exact ⟨r,t,(observe_iff.mp h).2,of_decide_eq_true ok⟩
  · exact (Bool.false_ne_true ok).elim

def words (b : ByteArray) : Words :=
  (List.range (b.size / 4)).map fun i =>
    NC4.Sparse.quad (MemoryCells.octet b (4*i)) (MemoryCells.octet b (4*i+1))
      (MemoryCells.octet b (4*i+2)) (MemoryCells.octet b (4*i+3))

def files (dir : String) : IO Files := do
  let get := fun name => do
    let b ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".bin")
    pure (b.data.toList.map UInt8.toBitVec)
  return ⟨← get "verification",← get "draw",← get "reduced",← get "last"⟩

/-- Read-only smoke test on the public archive and four source exports.
The last argument is the directory containing primary, secondary,
parallel and minimum. This checks no physical witness file. -/
def replayFiles (archive log dir : String) : IO Bool := do
  let input ← IO.FS.readBinFile archive
  if input.size != 351541 * 4 then return false
  let w := words input
  let b ← IO.FS.readBinFile log
  unless check w b do return false
  let run := fun s n start stop name => do
    let f ← files (dir ++ "/" ++ name)
    pure (compareRun s (nonce w n) (part b start stop) f)
  return (← run (unified w) 657 0 168 "primary") &&
         (← run (blake w) 186530 8132 8300 "secondary") &&
         (← run (memory w) 351475 15876 17676 "parallel") &&
         (← run (memory w) 351475 15876 17676 "minimum")

end Archive

namespace Example
open MemoryCells.Example (word)

/-- A synthetic call crossing the PC timestamp boundary. Both pointer
low limbs are at their greatest aligned values. -/
def padding : Flat := Array.replicate 225 0
def active : Flat := padding
  |>.set! 2 (word 65408) |>.set! 3 (word 4)
  |>.set! 142 (word 13) |>.set! 144 (word 6) |>.set! 146 (word 8)
  |>.set! 150 (word 65472) |>.set! 151 (word 7)
  |>.set! 212 (word 22) |>.set! 214 (word 123)
  |>.set! 216 (word 31) |>.set! 218 (word 19) |>.set! 220 (word 23)
  |>.set! 222 (word 1) |>.set! 223 (word 524285)

def caller : Flat := MemoryCells.Example.vector
  |>.set! 5 0 |>.set! 6 0 |>.set! 7 0 |>.set! 8 0 |>.set! 9 0
  |>.set! 10 (word 1991) |>.set! 11 0

theorem positive :
    rowOK active true = true ∧ callOK caller active = true ∧
    leaf active 24 = (MemoryCells.Example.expected 1 65500 4 13 0 6 0,MemoryCells.Example.expected 1 65500 4 524287 0 8 0) ∧
    leaf active 41 = (MemoryCells.Example.expected 1 65532 7 22 0 123 0,MemoryCells.Example.expected 1 65532 7 524287 0 123 0) ∧
    leaf active 42 = (MemoryCells.Example.expected 0 12 0 31 0 19 0,MemoryCells.Example.expected 0 12 0 524287 0 23 0) ∧
    leaf active 43 = (MemoryCells.Example.expected 0 1991 0 524285 0 0 0,MemoryCells.Example.expected 0 1991 0 0 0 0 0) := by
  decide +kernel

theorem controls :
    rowOK padding false = true ∧ ordinary padding = [] ∧
    rowOK padding true = false ∧ rowOK active false = false ∧
    rowOK (padding.set! 0 1) false = false ∧ rowOK active.pop true = false ∧
    rowOK (active.set! 6 2013265921) true = false ∧
    rowOK (active.set! 2 (word 65409)) true = false ∧
    rowOK (active.set! 150 (word 65473)) true = false ∧
    rowOK (active.set! 223 (word 524286)) true = false ∧
    callOK caller (active.set! 223 (word 524281)) = false := by
  decide +kernel

#guard rowOK active true && (ordinary active).length == 44
#guard callOK caller active && !callOK caller padding
#guard !scan false 1 0 ByteArray.empty && !scan true 1 0 ByteArray.empty

end Example

#print axioms descriptors
#print axioms cache_index
#print axioms port_factor
#print axioms generated_factor
#print axioms wiring
#print axioms checked
#print axioms exact_word
#print axioms write_time
#print axioms indirect
#print axioms execute
#print axioms products
#print axioms reversal
#print axioms scan_iff
#print axioms bytes_at
#print axioms tape_iff
#print axioms row_at
#print axioms chunk_index
#print axioms inventory_exact
#print axioms valid
#print axioms blake_columns
#print axioms audit
#print axioms decodes
#print axioms memory_bound
#print axioms cardinalities
#print axioms index_bound
#print axioms inline_wires
#print axioms remaining
#print axioms masks
#print axioms window_columns
#print axioms main_columns
#print axioms Archive.shape_exact
#print axioms Archive.boundaries
#print axioms Archive.observe_iff
#print axioms Archive.sources
#print axioms Archive.challenges
#print axioms Archive.checked_job
#print axioms Archive.agreement
#print axioms Example.positive
#print axioms Example.controls
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.DelegationCells
