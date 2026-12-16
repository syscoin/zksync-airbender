import SHA4Ports
import SHA4Guards

/-!
SYSCOIN. Decoded BabyBear base columns of the compiled SHA group4 layout.
The Rust export check independently validates the physical indices and the
normalized polynomials. The field equations are hypotheses about a row,
not a claim that the proof verifier has already established them.
-/
set_option autoImplicit false
namespace V33.Group4.Columns

open Airbender hiding Fp
open Airbender.Trace
open SHA4.Worker SHA4.Selected Syscoin.SHA256Group4.E39610A6
open Ports Execution

local instance bbPrime : Fact Syscoin.BabyBear6.E39610A6.p.Prime :=
  ⟨Syscoin.BabyBear6.E39610A6.prime_p⟩

structure RowData where
  m : Nat → Fp
  w : Nat → Fp

def base (i : Fin 24) : Nat :=
  if i.val < 8 then 4 + 6 * i.val else 56 + 6 * (i.val - 8)

def wordAt (m : Nat → Fp) (j : Nat) : RV.Word :=
  joinLimbs (m j).val (m (j+1)).val

def project (d : RowData) : PortRow where
  x10 := wordAt d.m 2
  x11 := wordAt d.m 54
  x12 := wordAt d.m 154
  reads i := wordAt d.m (base i + 2)
  writes i := wordAt d.m (base i + 4)

/-- Range conditions for the state and schedule ports. The x12 bounds follow
from the selector constraints below, without a separate x12 range premise. -/
def InRange (m : Nat → Fp) (j : Nat) : Prop :=
  (m j).val < 65536 ∧ (m (j+1)).val < 65536

structure DataRanges (d : RowData) : Prop where
  state : InRange d.m 2
  schedule : InRange d.m 54
  inputs : ∀ i : Fin 24, InRange d.m (base i+2)
  outputs : ∀ i : Fin 24, InRange d.m (base i+4)

def linear (w : Nat → Fp) (coeff : Nat → Nat) : Nat → Fp
  | 0 => 0
  | n+1 => linear w coeff n + (coeff n : Fp) * w n

/-- Linear constraints 0 through 2 and quadratic constraints 54 through 69,
after converting the exported Montgomery coefficients to field elements. -/
structure SelectorGates (d : RowData) : Prop where
  high : d.m 155 = 0
  count : linear d.w ones 16 - 1 = 0
  index : linear d.w id 16 - d.m 154 = 0
  bits : ∀ i < 16, d.w i * d.w i - d.w i = 0

def selector (d : RowData) (i : Nat) : Bool := decide (d.w i = 1)

variable {d : RowData}

theorem bit (h : SelectorGates d) {i : Nat} (hi : i < 16) :
    d.w i = if selector d i then 1 else 0 := by
  have e : d.w i * (d.w i - 1) = 0 := by
    rw [mul_sub, mul_one, h.bits i hi]
  rcases mul_eq_zero.mp e with z | u
  · simp [selector,z]
  · simp [selector,sub_eq_zero.mp u]

theorem linear_eq (h : SelectorGates d) (c : Nat → Nat) {n : Nat} (hn : n ≤ 16) :
    linear d.w c n = sumBits (selector d) c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [linear,sumBits,ih (Nat.le_of_succ_le hn),bit h hn]

private theorem weight_bound (sel : Nat → Bool) {n : Nat} (hn : n ≤ 16) :
    weighted sel id n ≤ 16 * n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have t := ih (Nat.le_of_succ_le hn)
    rw [weighted]
    split
    · change weighted sel id n + n ≤ 16 * (n+1)
      omega
    · omega

/-- The weighted selector is too small to wrap the field. -/
theorem group_limb (h : SelectorGates d) :
    (d.m 154).val = weighted (selector d) id 16 ∧ (d.m 155).val = 0 := by
  have small : weighted (selector d) id 16 < Syscoin.BabyBear6.E39610A6.p :=
    lt_of_le_of_lt (weight_bound (selector d) (le_refl 16)) (by decide)
  have e := sub_eq_zero.mp h.index
  rw [linear_eq h id (le_refl 16),sum_bits_cast] at e
  rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt small, h.high, ZMod.val_zero]
  exact ⟨rfl, rfl⟩

theorem x12_range (h : SelectorGates d) : InRange d.m 154 := by
  obtain ⟨lo,hi⟩ := group_limb h
  unfold InRange
  rw [lo,show 154+1=155 from rfl,hi]
  exact ⟨lt_of_le_of_lt (weight_bound _ (le_refl 16)) (by decide), by decide⟩

theorem decoded {m : Nat → Fp} {j : Nat} (h : InRange m j) :
    (wordAt m j).toNat % 65536 = (m j).val ∧
    (wordAt m j).toNat / 65536 = (m (j+1)).val := by
  rw [wordAt,join_exact h.1 h.2]
  have low := h.1
  omega

theorem select (h : SelectorGates d) :
    Select (selector d) ((project d).x12.toNat % 65536) ((project d).x12.toNat / 65536) := by
  have hr := x12_range h
  obtain ⟨lo,hi⟩ := decoded hr
  change Select (selector d) ((wordAt d.m 154).toNat % 65536) ((wordAt d.m 154).toNat / 65536)
  rw [lo,hi]
  refine ⟨hr.1,hr.2,?_,?_,?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact h.high
  · rw [← linear_eq h ones (le_refl 16)]
    exact h.count
  · rw [← linear_eq h id (le_refl 16), ZMod.natCast_zmod_val]
    exact h.index

theorem group (h : SelectorGates d) :
    (project d).x12.toNat < 16 ∧
    ∀ j : Fin 4, rowWord (selector d) j = SHA4.constants (SHA4.index (project d).x12.toNat j.val) := by
  obtain ⟨zero,lt,table⟩ := selectedWords ((select_iff _ _ _).mp (select h))
  have eq : (project d).x12.toNat % 65536 = (project d).x12.toNat := by omega
  rw [eq] at lt table
  exact ⟨lt,table⟩

/-- No truncation when a memory port is interpreted as a 32-bit VM word. -/
def Encodes (m : Nat → Fp) (j : Nat) (x : RV.Word) : Prop :=
  Guards.low x.toNat = m j ∧ Guards.high x.toNat = m (j+1)

theorem encode {m : Nat → Fp} {j : Nat} (h : InRange m j) :
    Encodes m j (wordAt m j) := by
  obtain ⟨a,b⟩ := decoded h
  simp only [Encodes, Guards.low, Guards.high, a, b, ZMod.natCast_zmod_val, and_self]

theorem data_ports (bounds : DataRanges d) (h : SelectorGates d) :
    Encodes d.m 2 (project d).x10 ∧ Encodes d.m 54 (project d).x11 ∧
    Encodes d.m 154 (project d).x12 ∧ ∀ i : Fin 24,
    Encodes d.m (base i+2) ((project d).reads i) ∧
    Encodes d.m (base i+4) ((project d).writes i) :=
  ⟨encode bounds.state, encode bounds.schedule, encode (x12_range h),
    fun i => ⟨encode (bounds.inputs i),encode (bounds.outputs i)⟩⟩

/-- The pointer gates on the original memory and witness columns. -/
structure PointerGates (d : RowData) : Prop where
  active : d.m 156 = 1
  floor10 : d.m 156 * d.m 3 - 64 * d.m 156 - d.w 16 = 0
  floor11 : d.m 156 * d.m 55 - 64 * d.m 156 - d.w 17 = 0
  range10 : Guards.Range 16 (d.w 16)
  range11 : Guards.Range 16 (d.w 17)
  shift10 : Guards.Range 19 ((32 : Fp)⁻¹ * d.m 2)
  shift11 : Guards.Range 19 ((64 : Fp)⁻¹ * d.m 54)
  bits10 : Guards.Bits d.w 18 16
  bits11 : Guards.Bits d.w 34 16
  word10 : Guards.pack d.w 18 16 - d.m 2 = 0
  word11 : Guards.pack d.w 34 16 - d.m 54 = 0
  delta : (1024 * d.m 55 + Guards.pack d.w 40 10) -
    (1024 * d.m 3 + Guards.pack d.w 24 10) - d.w 50 = 0
  inverse : d.w 50 * d.w 51 + d.w 52 - 1 = 0
  separate : d.m 156 * d.w 52 = 0

theorem pointers (bounds : DataRanges d) (h : PointerGates d) :
    Guards.Equations (project d).layout d.w := by
  have e10 : Encodes d.m 2 (project d).x10 := encode bounds.state
  have e11 : Encodes d.m 54 (project d).x11 := encode bounds.schedule
  refine ⟨?_,?_,h.range10,h.range11,?_,?_,h.bits10,h.bits11,?_,?_,?_,h.inverse,?_⟩
  · simpa only [PortRow.layout,e10.2,h.active,one_mul,mul_one] using h.floor10
  · simpa only [PortRow.layout,e11.2,h.active,one_mul,mul_one] using h.floor11
  · simpa only [PortRow.layout,e10.1] using h.shift10
  · simpa only [PortRow.layout,e11.1] using h.shift11
  · simpa only [PortRow.layout,e10.1] using h.word10
  · simpa only [PortRow.layout,e11.1] using h.word11
  · simpa only [Guards.block,PortRow.layout,e10.2,e11.2] using h.delta
  · simpa only [h.active,one_mul] using h.separate

variable {limit time : Nat} {s t : RV.State} {cells : List Cell} {es : List MemoryAccess}

/-- Neither a supplied selector, pre-computed output state nor a frame
condition is needed. The projection still needs a realized call history. -/
theorem step_iff (bounds : DataRanges d) (h : PointerGates d) (g : SelectorGates d)
    (cap : min limit (2^30) % 64 = 0)
    (h10 : (project d).x10.toNat < min limit (2^30))
    (h11 : (project d).x11.toNat < min limit (2^30))
    (hist : RVHistory cells es s t) (ports : es.Perm ((project d).events time))
    (hh : hit full s s.pc) :
    step limit s = some t.nextInstr ↔
      Active (selector d) (project d).reads (project d).writes :=
  projected_iff (Guards.valid_bases (pointers bounds h) cap h10 h11) hist ports hh (select g)

theorem guest_step {earlier later : List MemoryAccess} {pc : PC} {bin text : ByteArray}
    (ok : Guest.accepts bin text) (loaded : s.rom = Guest.rom bin) (member : pc ∈ sites)
    (bounds : DataRanges d) (h : PointerGates d) (g : SelectorGates d)
    (cap : min limit (2^30) % 64 = 0)
    (h10 : (project d).x10.toNat < min limit (2^30))
    (h11 : (project d).x11.toNat < min limit (2^30))
    (hist : RVHistory cells (later ++ es ++ earlier) s t)
    (ports : es.Perm ((project d).events time))
    (active : Active (selector d) (project d).reads (project d).writes) :
    ∃ b a, RVHistory cells earlier s b ∧ RVHistory cells es b a ∧ RVHistory cells later a t ∧
      step limit { b with pc := pc } = some ({ a with pc := pc } : RV.State).nextInstr :=
  Ports.guest_slice ok loaded member (Guards.valid_bases (pointers bounds h) cap h10 h11)
    hist ports (select g) active

end V33.Group4.Columns

#print axioms V33.Group4.Columns.bit
#print axioms V33.Group4.Columns.linear_eq
#print axioms V33.Group4.Columns.group_limb
#print axioms V33.Group4.Columns.x12_range
#print axioms V33.Group4.Columns.decoded
#print axioms V33.Group4.Columns.select
#print axioms V33.Group4.Columns.group
#print axioms V33.Group4.Columns.encode
#print axioms V33.Group4.Columns.data_ports
#print axioms V33.Group4.Columns.pointers
#print axioms V33.Group4.Columns.step_iff
#print axioms V33.Group4.Columns.guest_step
