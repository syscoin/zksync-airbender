import NativeWorkLayoutRead
import NativeGateValues
import NativeHostRows
import NativeTowerField
import NativeHostField

/-!
Standard Unified FF09 memory coefficients at cf8e626, with the unchanged
LayoutRead API of 7f19cd2. The executable projection reads physical
base-layer columns before commitment. The semantic comparison uses
the cache descriptors already extracted from the native140 verifier.
It specializes those linear expressions to a Boolean row. Agreement of
the opened multilinear evaluations with committed data remains separate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryCells
open LayoutRead (Cell Entry Columns)
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open RetainedEpilogue (atWord)
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

/-- One physical row in column order, before GKR claim placement. -/
abbrev Flat := Array Word
abbrev Scalar := Fin p
def raw (n : Nat) : Scalar := ⟨n % p,Nat.mod_lt _ (by decide +kernel)⟩
def num (n : Nat) : Scalar := raw (n * Ext.R)
def load (m : Flat) (i : Nat) : Scalar := raw (m[i]?.getD 0).toNat
def std (x : Scalar) := x.val * Ext.Rinv % p
def add (x : Scalar) (n : Nat) : Scalar := raw (x.val + (num n).val)

theorem numeric (x : Word) :
    (num x.toNat).val = (Host.fromReduced x).toNat := by
  rw [Host.from_any,Ext.limb_val]
  rfl

theorem restore (x : Scalar) : num (std x) = x := by
  apply Fin.ext
  change (x.val * Ext.Rinv % prime * Ext.R) % prime = x.val
  rw [Nat.mod_mul_mod,Nat.mul_assoc,Nat.mul_comm Ext.Rinv,
    ← Nat.mul_mod_mod,Ext.radix.2,Nat.mul_one,Nat.mod_eq_of_lt (show x.val < prime from x.isLt)]

theorem shifted (x : Scalar) (n : Nat) :
    (add x n).val = (NC4.Sidecar.Coef.addWord (BitVec.ofNat 32 x.val)
      (BitVec.ofNat 32 (num n).val)).toNat := by
  have val (z : Scalar) : (BitVec.ofNat 32 z.val).toNat = z.val :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
      (lt_trans z.isLt (by decide +kernel : p < 2^32)))
  have good (z : Scalar) : (BitVec.ofNat 32 z.val).toNat < p := by
    rw [val]
    exact z.isLt
  rw [NC4.Sidecar.Coef.add_word (good _) (good _),val,val]
  rfl

/-- Constants are numeric. A selected tag is already Montgomery, with
one denoting RAM and zero denoting register. The two high address limbs
absent from the register-only and PC expressions are zero. -/
inductive Ref where
  | fixed (n : Nat)
  | atCol (i : Nat) (offset : Nat := 0)
  deriving DecidableEq

def Ref.column : Ref → Lookup.Col
  | .fixed n => Permutation.literal (num n).val
  | .atCol i k => Permutation.col i (num k).val

def Ref.get (m : Flat) : Ref → Scalar
  | .fixed n => num n
  | .atCol i k => add (load m i) k

structure Access where
  target : Nat
  space : Ref
  low : Ref
  high : Option Nat
  ts : Nat
  delta : Nat
  value : Nat
  deriving DecidableEq

def Access.check (d : Access) : Permutation.Check :=
  ⟨d.target,d.space.column,
   [(0,d.low.column)] ++ (match d.high with
    | none => []
    | some i => [(1,Permutation.col i)]) ++
   [(2,Permutation.col d.ts (num d.delta).val),(3,Permutation.col (d.ts+1)),
    (4,Permutation.col d.value),(5,Permutation.col (d.value+1))]⟩

def Access.cell (m : Flat) (d : Access) : Cell :=
  ⟨d.space.get m,d.low.get m,(d.high.map (load m)).getD (num 0),
   add (load m d.ts) d.delta,load m (d.ts+1),load m d.value,load m (d.value+1)⟩

/-- Read and write descriptors paired by access, independent of the
order of cache allocations. Accesses 0 and 1 keep the old value. -/
def lane : Fin 4 → Access × Access :=
  ![(⟨110,.fixed 0,.atCol 4,none,0,0,2⟩,⟨112,.fixed 0,.atCol 4,none,24,0,2⟩),
    (⟨111,.atCol 9,.atCol 10,some 11,5,0,7⟩,⟨113,.atCol 9,.atCol 10,some 11,24,1,7⟩),
    (⟨114,.atCol 16,.atCol 17,some 18,12,0,14⟩,⟨116,.atCol 16,.atCol 17,some 18,24,2,19⟩),
    (⟨115,.fixed 2,.fixed 0,none,24,0,22⟩,⟨117,.fixed 2,.fixed 0,none,28,0,26⟩)]

def ordered : List Access :=
  [(lane 0).1,(lane 1).1,(lane 0).2,(lane 1).2,(lane 2).1,(lane 3).1,(lane 2).2,(lane 3).2]

/-- NativeGateSource extracts exactly lines 8975–9390 of
`verifier/src/generated/unified_reduced_machine/native140/gkr.rs`.
This equality includes all coefficients, offsets, targets and omissions. -/
theorem descriptors :
    Generated.relations.perm = ordered.map Access.check ∧
    dims.traceLog = 24 ∧ dims.tops = 2 ∧ dims.linear = 6 := by decide +kernel

def gates (i j : Nat) :=
  match (Generated.blocks i)[j]? with
  | some (.simple gs) => gs
  | _ => []

/-- Layer-0 placement sends m21 to the mask source at 74. The next
layers combine the four reads and four writes and mask both products.
See the same generated file at 5565, 5804, 6074. -/
theorem wiring :
    (placement 0)[21]? = some 74 ∧
    ((placement 0).drop 110).take 8 = List.range' 95 8 ∧
    gates 0 123 = [⟨.copy,74,0,0,0⟩,⟨.product,95,96,0,0⟩,⟨.product,97,98,0,0⟩,
      ⟨.product,99,100,0,0⟩,⟨.product,101,102,0,0⟩] ∧
    (gates 1 0).take 3 = [⟨.copy,0,0,0,0⟩,⟨.product,1,3,0,0⟩,⟨.product,2,4,0,0⟩] ∧
    (gates 2 0).take 2 = [⟨.mask,1,0,0,0⟩,⟨.mask,2,0,0,0⟩] := by decide +kernel

def entry (m : Flat) (j : Fin 4) : Entry :=
  ((lane j).1.cell m,(lane j).2.cell m)

section Interpretation
open Host.Tower (decode model_mul norm interp cast_limb pair_add)
open Native (liftWord)
noncomputable section

private theorem triple_sum (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem model_add (x y : Ext.Elem) :
    decode (Ext.add x y) = decode x + decode y := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [norm,interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,pair_add,triple_sum]

private theorem scalar (n : Nat) : decode (Poly.raw n) = liftWord n := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Poly.raw
  rw [Ext.packed_raw]
  simp [norm,interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,cast_limb,
    liftWord,Native.fromRaw]

private theorem zero_raw : liftWord 0 = 0 := by
  simp [liftWord,Native.fromRaw]

private theorem model_zero : decode Ext.zero = 0 := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
  rw [Ext.packed_raw]
  simp [norm,interp,Native.triple_eq,Native.pair_eq]

theorem lift_num (n : Nat) : liftWord (num n).val = (n : L) := by
  have h : (Ext.R : F) = Native.R := (cast_limb (2^32)).trans rfl
  change liftWord (n * Ext.R % prime) = (n : L)
  simp only [liftWord,Native.fromRaw,cast_limb,Nat.cast_mul,h,
    mul_inv_cancel_right₀ Native.radix_ne_zero,map_natCast]

theorem lift_add (x : Scalar) (n : Nat) :
    liftWord (add x n).val = liftWord x.val + (n : L) := by
  change liftWord ((x.val + (num n).val) % prime) = _
  rw [← lift_num n]
  simp only [liftWord,Native.fromRaw,cast_limb,Nat.cast_add,add_mul,map_add]

/-- The first 38 inputs are memory columns at a row. The eight cache
equations read only these inputs. No polynomial opening is assumed. -/
def rowClaims (m : Flat) := m.toList.map fun w => Poly.raw w.toNat

private theorem claim (m : Flat) (i : Nat) :
    decode ((rowClaims m)[i]?.getD Ext.zero) = liftWord (load m i).val := by
  rw [rowClaims,List.getElem?_map,Array.getElem?_toList,load]
  cases m[i]? with
  | none => exact model_zero.trans zero_raw.symm
  | some w =>
    change decode (Poly.raw w.toNat) = liftWord (w.toNat % prime)
    rw [scalar]
    simp only [liftWord,Native.fromRaw,cast_limb]

private theorem ref_eq (m : Flat) (u : Ref) :
    decode (Lookup.evalCol u.column (rowClaims m)) = liftWord (u.get m).val := by
  cases u with
  | fixed n => exact scalar _
  | atCol i k =>
    have one : liftWord Ext.R = 1 := by
      have e := lift_num 1
      rw [Nat.cast_one] at e
      exact e
    simp only [Ref.column,Ref.get,Permutation.col,Lookup.evalCol,Lookup.linear,
      List.foldl_cons,List.foldl_nil,model_add,model_mul,claim,scalar,one,
      mul_one,lift_add,lift_num,add_comm]

private theorem plain (m : Flat) (i : Nat) :
    decode (Lookup.evalCol (Permutation.col i) (rowClaims m)) =
      liftWord (load m i).val := by
  have h := ref_eq m (.atCol i 0)
  rw [Ref.get,lift_add,Nat.cast_zero,add_zero] at h
  exact h

private theorem offset (m : Flat) (i n : Nat) :
    decode (Lookup.evalCol (Permutation.col i (num n).val) (rowClaims m)) =
      liftWord (add (load m i) n).val :=
  ref_eq m (.atCol i n)

/-- Exactly the row factor of `NativeSampler.Memory.accumulated`. -/
def factor (ext : Words) (c : Cell) : L :=
  NativeSampler.Memory.mix (fun i : Fin 6 => decode (Ext.get ext i.val)) id c.row +
    decode (Ext.get ext 6)

private theorem expand (e : Words) (c : Cell) :
    factor e c = liftWord c.space.val +
      (liftWord c.addressLo.val * decode (Ext.get e 0) +
      (liftWord c.addressHi.val * decode (Ext.get e 1) +
      (liftWord c.timeLo.val * decode (Ext.get e 2) +
      (liftWord c.timeHi.val * decode (Ext.get e 3) +
      (liftWord c.valueLo.val * decode (Ext.get e 4) +
       liftWord c.valueHi.val * decode (Ext.get e 5)))))) + decode (Ext.get e 6) := by
  unfold factor NativeSampler.Memory.mix
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem access_factor (e : Words) (m : Flat) (d : Access) :
    decode (Permutation.expected e (rowClaims m) d.check) = factor e (d.cell m) := by
  obtain ⟨target,tag,lo,hi,ts,delta,v⟩ := d
  cases hi <;>
    simp only [expand,Access.cell,Access.check,Option.map,Option.getD,
      Permutation.expected,List.cons_append,List.nil_append,List.foldl_cons,
      List.foldl_nil,model_add,model_mul,ref_eq,offset,plain,lift_num,Nat.cast_zero] <;>
    ring

/-- All eight generated checks, in Rust target order, evaluated at
arbitrary raw row inputs and arbitrary challenge words. -/
theorem generated_factors (e : Words) (m : Flat) :
    Generated.relations.perm.map
      (fun d => (d.target,decode (Permutation.expected e (rowClaims m) d))) =
    ordered.map (fun d => (d.target,factor e (d.cell m))) := by
  rw [descriptors.1,List.map_map]
  simp only [Function.comp_def,access_factor]
  rfl

end
end Interpretation

/-! Unified family witness. See `prover/src/gkr/witness_gen/oracles/unified.rs`
lines 29–89, 106–131, 201–269 and `family_circuits/memory.rs` lines
203–232, 335–422. The cycle timestamp comes from the row's witness.
A dense row number alone does not determine this timestamp. -/

def bit (m : Flat) (i : Nat) := load m i == num 1
def boolean (m : Flat) (i : Nat) := load m i == num 0 || bit m i

def clock (m : Flat) := std (load m 24) + 524288 * std (load m 25)

def atTime (m : Flat) (i t : Nat) : Bool :=
  load m i == num (t % 524288) && load m (i+1) == num (t / 524288)

/-- `cs/src/utils.rs:67–72` advances the PC clock by four, with carry.
For RAM the generated relation adds j to the low field coefficient only.
No per-cycle checks are used to infer which start won. -/
def rowOK (m : Flat) : Bool :=
  m.size == 38 && m.all (fun w => decide (w.toNat < p)) &&
  boolean m 9 && boolean m 16 && boolean m 21 &&
  decide (clock m % 4 = 0 ∧ clock m < 2^38) && atTime m 24 (clock m) && atTime m 28 (clock m + 4)

structure Valid (m : Flat) : Prop where
  size : m.size = 38
  canonical : ∀ i (hi : i < m.size), m[i].toNat < p
  second : load m 9 = num 0 ∨ load m 9 = num 1
  third : load m 16 = num 0 ∨ load m 16 = num 1
  mask : load m 21 = num 0 ∨ load m 21 = num 1
  aligned : clock m % 4 = 0
  bound : clock m < 2^38
  beginLo : load m 24 = num (clock m % 524288)
  beginHi : load m 25 = num (clock m / 524288)
  endLo : load m 28 = num ((clock m + 4) % 524288)
  endHi : load m 29 = num ((clock m + 4) / 524288)

theorem row_iff (m : Flat) : rowOK m = true ↔ Valid m := by
  simp only [rowOK,boolean,bit,atTime,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Array.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨n,c⟩,a⟩,b⟩,e⟩,s,t⟩,u,v⟩,x,y⟩ => ⟨n,c,a,b,e,s,t,u,v,x,y⟩,
    fun h => ⟨⟨⟨⟨⟨⟨⟨h.size,h.canonical⟩,h.second⟩,h.third⟩,h.mask⟩,h.aligned,h.bound⟩,
      h.beginLo,h.beginHi⟩,h.endLo,h.endHi⟩⟩

variable {m : Flat}

/-- Every consumed physical word has a genuine, canonical array read.
The fallback and modulo operation in `load` are inert here. -/
theorem read_exact (h : Valid m) (i : Fin 38) :
    ∃ w : Word, m[i.val]? = some w ∧ NC4.Raw.check w = true ∧
      (load m i.val).val = w.toNat ∧ (Host.toWord w).toNat = std (load m i.val) := by
  have hi : i.val < m.size := h.size.symm ▸ i.isLt
  have v := h.canonical i.val hi
  refine ⟨m[i.val],Array.getElem?_eq_getElem hi,(NC4.Raw.checked _).mpr v,?_⟩
  have val : (load m i.val).val = m[i.val].toNat := by
    rw [load,Array.getElem?_eq_getElem hi]
    exact Nat.mod_eq_of_lt v
  exact ⟨val,by rw [Host.to_std v,Ext.limb_val,std,val]; rfl⟩

private theorem plain_add (z : Scalar) : add z 0 = z := by
  apply Fin.ext
  change (z.val + 0) % p = z.val
  rw [Nat.add_zero,Nat.mod_eq_of_lt z.isLt]

private theorem num_add (t j : Nat) : add (num t) j = num (t+j) := by
  apply Fin.ext
  change (t * Ext.R % p + j * Ext.R % p) % p = (t+j)*Ext.R % p
  rw [← Nat.add_mod,Nat.add_mul]

private theorem select {x : Scalar} (h : x = num 0 ∨ x = num 1) :
    x = if x == num 1 then num 1 else num 0 := by
  rcases h with rfl|rfl <;> decide +kernel

/-- Address and value projections in the physical layout. The register
or RAM selector is the stored RAM flag (the complement of is_register).
The high address column is used in both branches of a mixed access. -/
def address (m : Flat) : Fin 3 → Scalar × Scalar × Scalar :=
  ![(num 0,load m 4,num 0),
    (if bit m 9 then num 1 else num 0,load m 10,load m 11),
    (if bit m 16 then num 1 else num 0,load m 17,load m 18)]

def ram (m : Flat) (j : Fin 3) : Entry :=
  let (s,a,b) := address m j
  let r := 5*j.val + (if j.val = 2 then 2 else 0)
  let w := if j.val = 2 then 19 else r+2
  (⟨s,a,b,load m r,load m (r+1),load m (r+2),load m (r+3)⟩,
   ⟨s,a,b,num (clock m % 524288 + j.val),num (clock m / 524288),load m w,load m (w+1)⟩)

theorem ram_eq (h : Valid m) (j : Fin 3) : entry m j.castSucc = ram m j := by
  have second : load m 9 = if bit m 9 then num 1 else num 0 := select h.second
  have third : load m 16 = if bit m 16 then num 1 else num 0 := select h.third
  fin_cases j <;>
    simp [entry,lane,Access.cell,Ref.get,ram,address,plain_add,h.beginLo,h.beginHi,
      num_add,second,third]

/-- With step-four alignment the compiler's low-limb addition agrees
with splitting the whole timestamp after adding the lane ordinal.
See `common_constants/src/timestamps.rs:5–19` and
`cs/src/definitions/mod.rs:70–82`. -/
theorem write_time (h : Valid m) (j : Fin 3) :
    let w := (entry m j.castSucc).2
    w.timeLo = num ((clock m + j.val) % 524288) ∧
    w.timeHi = num ((clock m + j.val) / 524288) := by
  rw [ram_eq h]
  have step := h.aligned
  change num (clock m % 524288 + j.val) = _ ∧ num (clock m / 524288) = _
  constructor <;> apply congrArg num <;> omega

def cyclePC (m : Flat) : Entry :=
  (⟨num 2,num 0,num 0,num (clock m % 524288),num (clock m / 524288),
    load m 22,load m 23⟩,
   ⟨num 2,num 0,num 0,num ((clock m + 4) % 524288),num ((clock m + 4) / 524288),
    load m 26,load m 27⟩)

theorem pc_eq (h : Valid m) : entry m 3 = cyclePC m := by
  simp [entry,lane,Access.cell,Ref.get,cyclePC,plain_add,h.beginLo,h.beginHi,h.endLo,h.endHi]

def ordinary (m : Flat) : List Entry :=
  if bit m 21 then List.ofFn (entry m) else []

theorem execute (h : Valid m) :
    (load m 21 = num 0 ∧ ordinary m = []) ∨
    (load m 21 = num 1 ∧ ordinary m = [ram m 0,ram m 1,ram m 2,cyclePC m]) := by
  rcases h.mask with off|on
  · left
    exact ⟨off,by rw [ordinary,bit,off]; rfl⟩
  · right
    refine ⟨on,?_⟩
    rw [ordinary,bit,on,beq_self_eq_true,ite_eq_left rfl,← ram_eq h,← ram_eq h,← ram_eq h,← pc_eq h]
    rfl

/-! Standard Unified I/T. Virtual addresses use the absolute word row,
independently of the execution mask. In `native140/gkr.rs:5403–5555,6853`
the address shift is ten. The separate statement top-word ceiling uses
eleven. `prover/src/gkr/virtual_polys/init_and_teardown_base.rs:64–73`
supplies the two unshifted address limbs. -/

def window (m : Flat) (x w : Nat) (top : Word) : Entry :=
  let lo := num (4*x % 65536)
  let hi := num (x / 16384 + (top <<< 10).toNat)
  let v := 30 + 4*w
  (⟨num 1,lo,hi,load m (v+2),load m (v+3),load m v,load m (v+1)⟩,
   ⟨num 1,lo,hi,num 0,num 0,num 0,num 0⟩)

theorem window_layout :
    ((placement 0).drop 30).take 8 = List.range' 83 8 ∧
    ((placement 0).drop 108).take 2 = [93,94] ∧
    (Generated.blocks 0)[121]? = some (.ram true) ∧
    (Generated.blocks 0)[122]? = some (.ram false) ∧
    dims.traceLog - 14 = 10 ∧ topLimit = 32 := by decide +kernel

theorem address_exact (x : Fin (2^24)) (top : Word) (h : top.toNat < topLimit) :
    (top <<< 10).toNat = 1024*top.toNat ∧
    x.val / 16384 + (top <<< 10).toNat < 65536 ∧
    4*x.val % 65536 + 65536*(x.val / 16384 + (top <<< 10).toNat) =
      4*x.val + 2^26 * top.toNat := by
  rw [window_layout.2.2.2.2.2] at h
  have t : (top <<< 10).toNat = 1024*top.toNat := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [t]
  omega

section WindowProof
open Host.Tower (decode model_mul)

/-- Embed only the eight physical I/T inputs and two virtual addresses
in their generated evaluation positions. The remaining slots are unused
by `Generated.ramRow`. Each base input occupies the first of six words. -/
def virtual (m : Flat) (x i : Nat) : Scalar :=
  if i = 93 then num (4*x % 65536) else if i = 94 then num (x / 16384)
  else load m (i-53)

def embed (f : Nat → Scalar) : Words :=
  List.ofFn fun i : Fin 570 =>
    if i.val % 6 = 0 then BitVec.ofNat 32 (f (i.val / 6)).val else 0

private theorem embed_get (f : Nat → Scalar) (i : Nat) (h : i < 95) :
    Ext.get (embed f) i = Poly.raw (f i).val := by
  unfold Ext.get Poly.raw
  apply congrArg Ext.packed
  funext j
  have v : (6*i+j.val) / 6 = i := by omega
  have r : (6*i+j.val) % 6 = j.val := by omega
  have l : (f i).val % prime = (f i).val := Nat.mod_eq_of_lt (f i).isLt
  rw [atWord,embed,List.getElem?_ofFn,dite_eq_left (by omega)]
  simp only [Option.getD,v,r,Ext.limb,l]

private theorem one : decode Ext.one = 1 := by
  have h := scalar (num 1).val
  rw [lift_num,Nat.cast_one] at h
  exact h

private theorem converted (n : Nat) : decode (Generated.converted n) = (n : L) := by
  have h := lift_num n
  change Native.liftWord (n * Ext.R % prime) = _ at h
  rw [Generated.converted,scalar]
  simpa only [Native.liftWord,Native.fromRaw,Host.Tower.cast_limb] using h

theorem window_factors (q : Generated.Context) (m : Flat) (x : Nat) (w : Fin 2) :
    let a := window m x w.val (atWord q.top w.val)
    let ws := embed (virtual m x)
    decode (Generated.ramRow q ws w.val true) = factor q.external a.1 ∧
    decode (Generated.ramRow q ws w.val false) = factor q.external a.2 := by
  dsimp only
  have get (i : Nat) (hi : i < 95) :
      decode (Ext.get (embed (virtual m x)) i) = Native.liftWord (virtual m x i).val := by
    rw [embed_get _ _ hi,scalar]
  fin_cases w <;>
    simp only [Generated.ramRow,show (1 : Nat) ≠ 0 by decide,Bool.false_eq_true,↓reduceIte,
      List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
      model_add,model_mul,converted,one,expand,window] <;>
    simp (disch := decide) [get,virtual,lift_num] <;> constructor <;> ring
end WindowProof

section Products
open Host.Tower (decode model_mul norm interp cast_limb pair_sub)
open Ext (Elem)

/-- Feed the simple evaluator in its six-word input format. -/
def feed (n : Nat) (f : Nat → Elem) : Words :=
  List.ofFn fun j : Fin (6*n) =>
    (f (j.val / 6)) ⟨j.val % 6,Nat.mod_lt _ (by decide)⟩

private theorem fed (n : Nat) (f : Nat → Elem) (i : Nat) (h : i < n) :
    decode (Ext.get (feed n f) i) = decode (f i) := by
  have same : (Ext.get (feed n f) i).raw = (f i).raw := by
    rw [Ext.get,Ext.packed_raw]
    funext j
    rw [atWord,feed,List.getElem?_ofFn,dite_eq_left (by omega)]
    have v : (6*i+j.val) / 6 = i := by omega
    have r : (⟨(6*i+j.val) % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = j := by
      apply Fin.ext
      dsimp
      omega
    simp only [Option.getD,v,r]
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2
  rw [same]

private theorem model_sub (x y : Elem) : decode (Ext.sub x y) = decode x - decode y := by
  have diff (a b : Nat) : ((a + prime - b % prime : Nat) : F) = (a : F) - b := by
    have bnd := (Nat.mod_lt b (by decide +kernel : 0 < prime)).le.trans (Nat.le_add_left prime a)
    rw [Nat.cast_sub bnd,Nat.cast_add,cast_limb,show (prime : F) = 0 from ZMod.natCast_self _,add_zero]
  have sub (a b c d e f : K) :
      Native.triple (a-d) (b-e) (c-f) = Native.triple a b c - Native.triple d e f := by
    simp only [Native.triple_eq,map_sub]
    ring
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.sub
  rw [Ext.packed_raw]
  simp only [norm,interp,Ext.limb_val,cast_limb,diff,sub_mul,pair_sub,sub]

/-- Only the simple gates using the eight caches and the execution bit.
The placement and the exact three gate slices are proved in `wiring`. -/
def pairs (e : Words) (m : Flat) :=
  let cache := Generated.relations.perm.map (Permutation.expected e (rowClaims m))
  Simple.values (gates 0 123) Ext.zero (feed 103 fun i =>
    if i = 74 then Poly.raw (load m 21).val else cache[i-95]?.getD Ext.zero)

def nextLayer (gs : List Simple.Gate) (n : Nat) (xs : List Elem) :=
  Simple.values gs Ext.zero (feed n fun i => xs[i]?.getD Ext.zero)

def masked (e : Words) (m : Flat) : List Elem :=
  nextLayer ((gates 2 0).take 2) 3 (nextLayer ((gates 1 0).take 3) 5 (pairs e m))

private theorem next_get (xs : List Elem) (i : Nat) :
    decode (xs[i]?.getD Ext.zero) = (xs.map decode)[i]?.getD 0 := by
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => exact model_zero
  | some _ => rfl

private theorem pair_products (e : Words) (m : Flat) :
    let f := fun i => factor e (entry m i).1
    let g := fun i => factor e (entry m i).2
    (pairs e m).map decode =
      [Native.liftWord (load m 21).val,f 0 * f 1,g 0 * g 1,f 2 * f 3,g 2 * g 3] := by
  dsimp only [pairs]
  rw [wiring.2.2.1]
  simp (disch := decide) only [Simple.values,List.flatMap_cons,List.flatMap_nil,Simple.eval,
    List.cons_append,List.nil_append,List.map_cons,List.map_nil,model_mul,fed,
    Nat.reduceEqDiff,↓reduceIte,Nat.reduceSub,scalar,next_get]
  simp [descriptors.1,ordered,access_factor,entry]

/-- Evaluating the extracted copy, product and mask gates at a physical
row gives the two side products. An inactive cycle gives two identities.
Repeated equal factors retain their multiplicities. -/
theorem masked_products (e : Words) (h : Valid m) :
    (masked e m).map decode =
      [((ordinary m).map fun a => factor e a.1).prod,
       ((ordinary m).map fun a => factor e a.2).prod] := by
  rw [masked,wiring.2.2.2.2,wiring.2.2.2.1]
  simp (disch := decide) only [nextLayer,Simple.values,List.flatMap_cons,List.flatMap_nil,
    Simple.eval,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    model_add,model_mul,model_sub,one,fed,next_get,pair_products]
  rcases h.mask with off|on
  · have no : num 0 ≠ num 1 := by decide +kernel
    simp [ordinary,bit,off,no,lift_num]
  · have yes : bit m 21 = true := by rw [bit,on]; rfl
    have acts : ordinary m = [entry m 0,entry m 1,entry m 2,entry m 3] := by
      rw [ordinary,yes]; rfl
    simp [acts,on,lift_num,mul_assoc]

end Products

/-! The terminal observation is 99 ordinary u32 words, not Montgomery
words. Read the 32 triples and then the final PC triple before any
later digest masking. `full_statement_verifier/src/unified_circuit_statement.rs`
lines 35–63 and 197–211, `prover/src/definitions/mod.rs:357–441`. -/

def triple (tail : Words) (i : Nat) := Statement.cell tail (3*i)

def finalCell (s a : Nat) (c : Statement.Cell) : Cell :=
  ⟨num s,num a,num 0,num c.low.toNat,num c.high.toNat,
    num (Statement.halves c.word).1,num (Statement.halves c.word).2⟩

def reg (tail : Words) (i : Nat) : Entry :=
  (finalCell 0 i (triple tail i),finalCell 0 i ⟨0,0,0⟩)

def pc (tail : Words) : Entry :=
  (finalCell 2 0 (triple tail 32),finalCell 2 0 Statement.initialPC)

def tailOK (tail : Words) := tail.length == 99 && atWord tail 0 == 0

theorem terminal_reads {tail : Words} (h : tailOK tail = true) (i : Fin 33) :
    (triple tail 0).word = 0 ∧
    tail[3*i.val]? = some (triple tail i.val).word ∧
    tail[3*i.val+1]? = some (triple tail i.val).low ∧
    tail[3*i.val+2]? = some (triple tail i.val).high := by
  simp only [tailOK,Bool.and_eq_true,beq_iff_eq] at h
  have read (n : Nat) (hn : n < tail.length) : tail[n]? = some (atWord tail n) := by
    rw [atWord,List.getElem?_eq_getElem hn]
    rfl
  exact ⟨h.2,read _ (by omega),read _ (by omega),read _ (by omega)⟩

/-- A 271-word header, when present, gives exactly the same locations.
The producer can supply the triples directly for a failed search. -/
theorem header (hdr : Words) (len : hdr.length = 271) (i : Fin 32) :
    let tail := (hdr.drop 128).take 99
    tail.length = 99 ∧ triple tail i.val = Statement.register hdr i.val ∧
      triple tail 32 = Statement.finalPC hdr := by
  have same (k : Nat) (hk : k < 99) :
      atWord ((hdr.drop 128).take 99) k = atWord hdr (128+k) := by
    rw [atWord,List.getElem?_take_of_lt hk,List.getElem?_drop]
    rfl
  dsimp only
  refine ⟨by rw [List.length_take,List.length_drop,len]; rfl,?_,?_⟩
  · unfold triple Statement.register Statement.cell
    rw [same _ (by omega),same _ (by omega),same _ (by omega),Nat.add_assoc 128,
      Nat.add_assoc 128 _ 2]
  · unfold triple Statement.finalPC Statement.cell
    rw [same _ (by decide),same _ (by decide),same _ (by decide)]

section TerminalFactors
open Host.Tower (decode model_mul)

private theorem numeral (n : Nat) : decode (Statement.numeral n) = (n : L) := converted n

private theorem time (w : Word) :
    decode (Statement.timestampLimb w) = (w.toNat : L) := by
  rw [Statement.timestampLimb,numeral,(reduce_raw w).1]
  conv => lhs; rw [← lift_num]
  conv => rhs; rw [← lift_num]
  change Native.liftWord ((w.toNat % prime * Ext.R) % prime) =
    Native.liftWord (w.toNat * Ext.R % prime)
  rw [Nat.mod_mul_mod]

theorem pc_term (e : Words) (c : Statement.Cell) :
    decode (Statement.pcTerm e c) = factor e (finalCell 2 0 c) := by
  simp only [Statement.pcTerm,Statement.withTime,Statement.withValue,model_add,
    model_mul,numeral,time,expand,finalCell,lift_num,Nat.cast_zero]
  ring

theorem registers (e : Words) (i : Nat) (c : Statement.Cell) :
    decode (Statement.lastRegister e i c) = factor e (finalCell 0 i c) ∧
    decode (Statement.firstRegister e i) = factor e (finalCell 0 i ⟨0,0,0⟩) := by
  simp only [Statement.firstRegister,Statement.lastRegister,Statement.addr,
    Statement.withTime,Statement.withValue,model_add,model_mul,numeral,time,
    expand,finalCell,lift_num,Nat.cast_zero]
  have z : (0 : Word).toNat = 0 := rfl
  have halves : Statement.halves 0 = (0,0) := rfl
  rw [z,halves]
  constructor <;> ring

theorem terminal_factors (e : Words) (safe : Host.safe e) (tail : Words) (i : Fin 32) :
    decode (Host.last e i.val (triple tail i.val)) = factor e (reg tail i.val).1 ∧
    decode (Host.first e i.val) = factor e (reg tail i.val).2 ∧
    decode (Host.pc e (triple tail 32)) = factor e (pc tail).1 ∧
    decode (Host.pc e Statement.initialPC) = factor e (pc tail).2 := by
  rw [Host.last_eq safe i.isLt,Host.first_eq safe i.isLt,Host.pc_eq safe,Host.pc_eq safe]
  exact ⟨(registers _ _ _).1,(registers e i.val (triple tail i.val)).2,
    pc_term _ _,pc_term _ _⟩

end TerminalFactors

/-!
Extractor boundary for a standard Unified sequence. In
`circuit_defs/trace_and_split/src/lib.rs:269–290`, between the memory
witness call and commitment, take `witness_chunk.len()` and
`memory_trace.column_major_trace[col][r].as_u32_raw_repr()` for columns
0 through 37. Preserve the sequence ID on joining the tops and caps in
`execution_prover/src/prover/baby_bear/proof_artifacts.rs:33–44,91–105,353–379`.
The first `leading` sequences have two dummy zero tops. The remaining
sequences supply the actual two tops, even if the first top is zero.
Use the same commitment's register values, PC and split timestamps.
No result, winning nonce or receipt is needed.
-/

structure Piece where
  used : Nat
  top0 : Word
  top1 : Word
  row : Nat → Flat

structure Input where
  parts : Array Piece
  leading : Nat
  tail : Words

def Input.part (o : Input) (i : Nat) : Piece :=
  o.parts[i]?.getD ⟨0,0,0,fun _ => #[]⟩

def Piece.top (a : Piece) (w : Nat) := if w = 0 then a.top0 else a.top1

/-- The executable input check is linear in physical rows and creates
no tag or product lists. Rows may be backed by a chunked capture. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => if f k then every f k else false

private theorem every_iff (f : Nat → Bool) (n : Nat) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every]
    cases h : f n with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact iff_of_false id fun a => by simpa [h] using a n (Nat.lt_succ_self _)
    | true =>
      rw [ite_eq_left rfl,ih]
      exact ⟨fun a i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
        (a i) (fun e => e.symm ▸ h),fun a i hi => a i (Nat.lt_succ_of_lt hi)⟩

def Piece.sound (a : Piece) : Bool :=
  decide (a.used ≤ 2^24) &&
  every (fun r => rowOK (a.row r) && (bit (a.row r) 21 == decide (r < a.used))) (2^24)

def Input.tops (o : Input) (i : Nat) : Bool :=
  let a := o.part i
  if i < o.leading then a.top0 == 0 && a.top1 == 0
  else decide (a.top0.toNat < a.top1.toNat ∧ a.top1.toNat < topLimit ∧
    (i = o.leading ∨ (o.part (i-1)).top1.toNat < a.top0.toNat))

def Input.columns (o : Input) : Columns where
  shapes := (List.range o.parts.size).map fun i =>
    ⟨.unified_reduced_machine,i,2^24,3,if i < o.leading then 0 else 2⟩
  execute i r := bit ((o.part i).row r) 21
  ram i r j := entry ((o.part i).row r) ⟨j % 4,Nat.mod_lt _ (by decide)⟩
  last i r := entry ((o.part i).row r) 3
  word i w x := window ((o.part i).row x) x w ((o.part i).top w)
  reg := reg o.tail
  pc := pc o.tail

variable {α J C : Type} {caps : CPU.Caps α} {o : Input}

/-- All components in this closed constructor are Unified. The shape
comparison rejects any unhandled slots. The per-piece coefficient lemmas also apply in a mixed launch. -/
def validate (caps : CPU.Caps α) (o : Input) : Bool :=
  tailOK o.tail && decide (o.leading ≤ o.parts.size) &&
  decide (o.columns.shapes = LayoutRead.plan caps o.leading) &&
  every (fun i => o.tops i && (o.part i).sound) o.parts.size

theorem input_ok (h : validate caps o = true) :
    tailOK o.tail = true ∧ o.leading ≤ o.parts.size ∧
    o.columns.shapes = LayoutRead.plan caps o.leading ∧
    ∀ i < o.parts.size, o.tops i = true ∧ (o.part i).sound = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,every_iff] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem part_read (o : Input) (i : Fin o.parts.size) :
    o.part i.val = o.parts[i.val] := by
  rw [Input.part,Array.getElem?_eq_getElem i.isLt]
  rfl

theorem columns_exact (h : validate caps o = true) (i : Fin o.parts.size)
    (r : Fin (2^24)) :
    let a := o.part i.val
    let x := a.row r.val
    Valid x ∧ (o.columns.execute i.val r.val = true ↔ r.val < a.used) ∧
    (∀ j : Fin 3, o.columns.ram i.val r.val j.val = ram x j) ∧
    o.columns.last i.val r.val = cyclePC x ∧
    (∀ w : Fin 2, o.columns.word i.val w.val r.val =
      window x r.val w.val (a.top w.val)) := by
  have good := ((input_ok h).2.2.2 i.val i.isLt).2
  rw [Piece.sound,Bool.and_eq_true,every_iff] at good
  obtain ⟨row,act⟩ := Bool.and_eq_true_iff.mp (good.2 r.val r.isLt)
  have v := (row_iff _).mp row
  refine ⟨v,?_,?_,pc_eq v,fun _ => rfl⟩
  · change bit _ 21 = true ↔ _
    rw [beq_iff_eq.mp act,decide_eq_true_eq]
  · intro j
    have same : (⟨j.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = j.castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (by omega : j.val < 4))
    change entry _ _ = _
    rw [same]
    exact ram_eq v j

/-- Denotation for the old audit. The Rust recorder only supplies
lower-level inputs, with no precomputed Cell, tag or side stream. -/
def emitted (caps : CPU.Caps α) (o : Input) : List Entry :=
  LayoutRead.serialization (inventory caps.bins o.leading) o.columns

def sides (caps : CPU.Caps α) (o : Input) : LayoutRead.Sides :=
  ⟨(emitted caps o).map Prod.fst,(emitted caps o).map Prod.snd⟩

theorem audit (ok : validate caps o = true) (small : caps.count ≤ 2^13 + 8) :
    LayoutRead.audit caps o.leading o.columns (emitted caps o) (sides caps o) = true :=
  LayoutRead.audit_of_check
    ((LayoutRead.check_iff _ _ _ _).mpr ⟨(input_ok ok).2.2.1,rfl⟩) small

theorem memory_bound (s : Blocks.Concrete.Scenario J C) {hdr : CPU.Bridge.Header J}
    (slot : hdr.slot = .memory) (i : Nat) (ok : validate caps o = true)
    (count : o.parts.size = hdr.components) (small : caps.count ≤ 2^13 + 8)
    (keyed : s.trace (hdr.key i) = (sides caps o).trace (LayoutRead.fits (audit ok small)))
    (action : s.test (hdr.key i) = NativeMemoryTrials.action (s.trace (hdr.key i))) :
    hdr.bound s i := by
  have size : caps.count = o.columns.shapes.length := by
    rw [(input_ok ok).2.2.1,LayoutRead.plan,List.length_ofFn,CPU.cap_count]
  simp only [Input.columns,List.length_map,List.length_range] at size
  exact LayoutRead.memory_bound s slot i (size.trans count) (audit ok small) keyed action

/-- The per-row theorem remains local to the Unified component and
can be used before constructing a complete component inventory. -/
theorem piece_exact (a : Piece) (h : a.sound = true) (r : Fin (2^24)) :
    Valid (a.row r.val) ∧
    ordinary (a.row r.val) =
      if r.val < a.used then
        [ram (a.row r.val) 0,ram (a.row r.val) 1,ram (a.row r.val) 2,cyclePC (a.row r.val)]
      else [] := by
  rw [Piece.sound,Bool.and_eq_true,every_iff] at h
  obtain ⟨ok,mask⟩ := Bool.and_eq_true_iff.mp (h.2 _ r.isLt)
  have v := (row_iff _).mp ok
  refine ⟨v,?_⟩
  rw [ordinary,beq_iff_eq.mp mask,← ram_eq v,← ram_eq v,← ram_eq v,← pc_eq v]
  simp only [decide_eq_true_eq]
  rfl

open Host.Tower (decode) in
theorem inline_factors (a : Piece) (e : Words) (r : Fin (2^24)) (w : Fin 2) :
    let q : Generated.Context := ⟨e,[a.top0,a.top1],[]⟩
    let m := a.row r.val
    let ws := embed (virtual m r.val)
    let pair := window m r.val w.val (a.top w.val)
    decode (Generated.ramRow q ws w.val true) = factor e pair.1 ∧
    decode (Generated.ramRow q ws w.val false) = factor e pair.2 := by
  have t : atWord [a.top0,a.top1] w.val = a.top w.val := by fin_cases w <;> rfl
  have u := window_factors ⟨e,[a.top0,a.top1],[]⟩ (a.row r.val) r.val w
  dsimp only at u ⊢
  rw [t] at u
  exact u

/-! Optional packed capture for a single sequence. Exactly 38 complete
columns in `column_major_trace` order, no stride padding. Each raw u32
occupies four bytes, least significant first. The height parameter in
`unpackRow` also permits testing the decoder with short vectors. -/

structure Capture where
  used : Nat
  top0 : Word
  top1 : Word
  bytes : ByteArray

def octet (b : ByteArray) (i : Nat) := (b[i]?.getD 0).toBitVec

def unpackRow (b : ByteArray) (height r : Nat) : Flat :=
  Array.ofFn fun c : Fin 38 =>
    let i := 4 * (c.val * height + r)
    NC4.Sparse.quad (octet b i) (octet b (i+1)) (octet b (i+2)) (octet b (i+3))

def Capture.piece (a : Capture) : Piece :=
  ⟨a.used,a.top0,a.top1,
    if a.bytes.size = 4 * (38 * 2^24) then unpackRow a.bytes (2^24) else fun _ => #[]⟩

theorem capture_size (a : Capture) (ok : a.piece.sound = true) :
    a.bytes.size = 4 * (38 * 2^24) := by
  have h := (piece_exact _ ok 0).1.size
  by_contra wrong
  simp only [Capture.piece,wrong,↓reduceIte] at h
  change 0 = 38 at h
  omega

/-- Exact byte origin, with no fallback and no reduction of a malformed
word modulo the field prime. No `Array` of emitted entries is needed. -/
theorem capture_read (a : Capture) (ok : a.piece.sound = true)
    (r : Fin (2^24)) (c : Fin 38) :
    let i := 4 * (c.val * 2^24 + r.val)
    let m := a.piece.row r.val
    ∃ w : Word, m[c.val]? = some w ∧ NC4.Raw.check w = true ∧
      (load m c.val).val = w.toNat ∧
      ∃ h : i + 3 < a.bytes.size, NC4.Sparse.le w =
        [(a.bytes[i]'(by omega)).toBitVec,(a.bytes[i+1]'(by omega)).toBitVec,
         (a.bytes[i+2]'(by omega)).toBitVec,(a.bytes[i+3]'h).toBitVec] := by
  obtain ⟨w,hw,can,exactVal,_⟩ := read_exact (piece_exact _ ok r).1 c
  have len := capture_size _ ok
  have last : 4 * (c.val * 2^24 + r.val) + 3 < a.bytes.size := by omega
  refine ⟨w,hw,can,exactVal,last,?_⟩
  simp only [Capture.piece,len,↓reduceIte,unpackRow,Array.getElem?_ofFn,
    c.isLt,↓reduceDIte,Option.some.injEq] at hw
  rw [← hw,NC4.Sparse.le_quad]
  have byte (n : Nat) (h : n < a.bytes.size) : octet a.bytes n = (a.bytes[n]'h).toBitVec := by
    rw [octet,getElem?_pos a.bytes n h]; rfl
  rw [byte _ (by omega),byte _ (by omega),byte _ (by omega),byte _ last]

/-- Every u32 of a checked capture belongs to exactly one row and column. -/
theorem capture_index (a : Capture) (ok : a.piece.sound = true)
    (k : Fin (a.bytes.size / 4)) :
    ∃! cr : Fin 38 × Fin (2^24), k.val = cr.1.val * 2^24 + cr.2.val := by
  have len := capture_size _ ok
  refine ⟨(⟨k.val / 2^24,by omega⟩,⟨k.val % 2^24,by omega⟩),?_,?_⟩
  · dsimp only
    omega
  · rintro ⟨c,r⟩ h
    apply Prod.ext <;> apply Fin.ext <;> dsimp only at * <;> omega

/-- The sequence array is indexed by the Unified cap sequence ID. -/
def fromCaptures (xs : Array Capture) (leading : Nat) (tail : Words) : Input :=
  ⟨xs.map Capture.piece,leading,tail⟩

theorem capture_checked {xs : Array Capture} {leading : Nat} {tail : Words}
    (ok : validate caps (fromCaptures xs leading tail) = true) (i : Fin xs.size) :
    (fromCaptures xs leading tail).part i.val = xs[i.val].piece ∧
    xs[i.val].piece.sound = true := by
  have hi : i.val < (fromCaptures xs leading tail).parts.size := by
    simpa only [fromCaptures,Array.size_map] using i.isLt
  have hp : (fromCaptures xs leading tail).part i.val = xs[i.val].piece := by
    rw [part_read _ ⟨i.val,hi⟩]
    simp only [fromCaptures,Array.getElem_map]
  exact ⟨hp,hp ▸ ((input_ok ok).2.2.2 i.val hi).2⟩

namespace Example

/-- Synthetic load in the exact 38-word format. Standard values before
Montgomery encoding, in physical order are
  [101,0,0x3344,0x1122,3,113,0,0xcdef,0x89ab,1,0x5678,0x1234,
   17,0,0x2222,0x1111,0,5,0,0xcdef,0x89ab,1,0xfffc,1,524284,0,
   0,2,0,1,0x4444,0x3333,63,0,0xabcd,1,5,1].
Prior timestamps are independent. The PC clock crosses the 19-bit split.
-/
def vector : Flat :=
  #[939523881,0,1744802467,1610603380,805306362,134217487,0,
    402540717,134142543,268435454,939476873,671078699,536870876,0,
    134199087,1073732504,0,1342177270,0,402540717,134142543,
    268435454,1207819751,268435454,1072623352,0,0,536870908,
    0,268435454,268398174,1207931591,805306234,0,268341630,
    268435454,1342177270,268435454]

def word (n : Nat) : Word := BitVec.ofNat 32 (num n).val

def expected (s a b t u v z : Nat) : Cell :=
  ⟨num s,num a,num b,num t,num u,num v,num z⟩

def rows : List Entry :=
  [(expected 0 3 0 101 0 0x3344 0x1122,expected 0 3 0 524284 0 0x3344 0x1122),
   (expected 1 0x5678 0x1234 113 0 0xcdef 0x89ab,
    expected 1 0x5678 0x1234 524285 0 0xcdef 0x89ab),
   (expected 0 5 0 17 0 0x2222 0x1111,expected 0 5 0 524286 0 0xcdef 0x89ab),
   (expected 2 0 0 524284 0 0xfffc 1,expected 2 0 0 0 1 0 2)]

def terminal : Words := List.replicate 93 0 ++ [0xdeadbeef,42,3,0x20000,0,1]

theorem positive :
    rowOK vector = true ∧ ordinary vector = rows ∧
    window vector 16384 1 31 =
      (expected 1 0 31745 5 1 0xabcd 1,expected 1 0 31745 0 0 0 0) ∧
    tailOK terminal = true ∧
    reg terminal 31 =
      (expected 0 31 0 42 3 0xbeef 0xdead,expected 0 31 0 0 0 0 0) ∧
    pc terminal =
      (expected 2 0 0 0 1 0 2,expected 2 0 0 4 0 0 0) := by
  decide +kernel

def padding : Flat := (Array.replicate 38 (0 : Word)) |>.set! 24 (word 524280)
  |>.set! 25 (word 524287) |>.set! 28 (word 524284) |>.set! 29 (word 524287)

def storeRow : Flat :=
  vector |>.set! 9 0 |>.set! 10 (word 7) |>.set! 11 0
    |>.set! 16 (word 1) |>.set! 17 (word 0x5678) |>.set! 18 (word 0x1234)

theorem branches :
    rowOK padding = true ∧ ordinary padding = [] ∧
    rowOK storeRow = true ∧
    (entry storeRow 1).1 = expected 0 7 0 113 0 0xcdef 0x89ab ∧
    (entry storeRow 2).2 = expected 1 0x5678 0x1234 524286 0 0xcdef 0x89ab ∧
    (window vector (2^24-1) 0 0).1 = expected 1 65532 1023 63 0 0x4444 0x3333 := by
  decide +kernel

theorem reject :
    rowOK (vector.pop) = false ∧ rowOK (vector.push 0) = false ∧
    rowOK (vector.set! 0 2013265921) = false ∧
    rowOK (vector.set! 9 (word 2)) = false ∧ rowOK (vector.set! 21 1) = false ∧
    rowOK ((vector.set! 24 (word 524285)).set! 28 (word 1)) = false ∧
    rowOK (vector.set! 29 0) = false ∧ tailOK (terminal.drop 1) = false ∧
    tailOK (1 :: terminal.drop 1) = false := by
  decide +kernel

#guard rowOK vector && decide (ordinary vector = rows)
#guard rowOK padding && (ordinary padding).isEmpty
#guard !rowOK (vector.set! 29 0)

/-- One synthetic sequence with two inline windows. The proof covers
all 2^24 physical positions by cases and does not allocate the side lists. -/
def demo : Piece := ⟨1,0,1,fun r => if r = 0 then vector else padding⟩
def observation : Input := ⟨#[demo],0,terminal⟩
def demoCaps : CPU.Caps Unit := ⟨[(.unified_reduced_machine,[[()]])],[],[]⟩

theorem complete : validate demoCaps observation = true := by
  rw [validate,Bool.and_eq_true,every_iff]
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  have zi : i = 0 := by omega
  subst i
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change demo.sound = true
  rw [Piece.sound,Bool.and_eq_true,every_iff]
  refine ⟨by decide +kernel,?_⟩
  intro r _
  by_cases z : r = 0
  · subst r
    decide +kernel
  · have h : ¬r < 1 := by omega
    simp only [demo,z,h,↓reduceIte,decide_false]
    decide +kernel

theorem layout :
    LayoutRead.audit demoCaps observation.leading observation.columns
      (emitted demoCaps observation) (sides demoCaps observation) = true :=
  audit complete (by decide +kernel)

def bytes : ByteArray :=
  ((NC4.Sparse.bytesOf vector.toList).map UInt8.ofBitVec).toByteArray

#guard bytes.size == 152 && unpackRow bytes 1 0 == vector
#guard !(Capture.piece ⟨1,0,1,bytes⟩).sound

/-- Two distinct rows interleaved by column, exercising the stride. -/
def interleaved : ByteArray :=
  let ws := (vector.toList.zip padding.toList).flatMap fun p => [p.1,p.2]
  ((NC4.Sparse.bytesOf ws).map UInt8.ofBitVec).toByteArray

#guard unpackRow interleaved 2 0 == vector && unpackRow interleaved 2 1 == padding
#guard !({ observation with parts := #[{ demo with top1 := 32 }] }).tops 0
#guard !({ observation with parts := #[{ demo with top1 := 0 }] }).tops 0
#guard !({ observation with leading := 1 }).tops 0
#guard !({ demo with used := 2^24 + 1 }).sound

end Example

#print axioms numeric
#print axioms restore
#print axioms shifted
#print axioms descriptors
#print axioms wiring
#print axioms lift_num
#print axioms lift_add
#print axioms access_factor
#print axioms generated_factors
#print axioms row_iff
#print axioms read_exact
#print axioms ram_eq
#print axioms write_time
#print axioms pc_eq
#print axioms execute
#print axioms window_layout
#print axioms address_exact
#print axioms window_factors
#print axioms masked_products
#print axioms terminal_reads
#print axioms header
#print axioms pc_term
#print axioms registers
#print axioms terminal_factors
#print axioms input_ok
#print axioms part_read
#print axioms columns_exact
#print axioms audit
#print axioms memory_bound
#print axioms piece_exact
#print axioms inline_factors
#print axioms capture_size
#print axioms capture_read
#print axioms capture_index
#print axioms capture_checked
#print axioms Example.positive
#print axioms Example.branches
#print axioms Example.reject
#print axioms Example.complete
#print axioms Example.layout
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryCells
