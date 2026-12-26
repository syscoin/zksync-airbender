import Std

/-!
An algorithmic refinement of the four-round SHA-256 delegation at
syscoin/zksync-airbender e39610a689442d72f86576f8684bf3753fe11019.
This file models words and bytes. Field constraints are outside its scope.
-/
namespace SHA4

abbrev W := BitVec 32
abbrev B := BitVec 8

section Bitwise
variable {n : Nat}

private theorem noCarry (u v z : BitVec n) (ho : u ||| v = z) (ha : u &&& v = 0#n) :
    u + v = z ∧ u.toNat + v.toNat = z.toNat := by
  rw [← BitVec.toNat_add_of_and_eq_zero ha, BitVec.add_eq_or_of_and_eq_zero u v ha, ho]
  exact ⟨rfl, rfl⟩

private theorem partition (x y : BitVec n) :
    (x &&& y) + (~~~x &&& y) = y ∧
    (x &&& y).toNat + (~~~x &&& y).toNat = y.toNat := by
  apply noCarry
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, BitVec.getElem_not]
    cases x[i] <;> cases y[i] <;> rfl

private theorem select (e f g : BitVec n) :
    (e &&& f) + (~~~e &&& g) = (e &&& f) ^^^ (~~~e &&& g) ∧
    (e &&& f).toNat + (~~~e &&& g).toNat = ((e &&& f) ^^^ (~~~e &&& g)).toNat := by
  apply noCarry
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero,
      BitVec.getElem_not, BitVec.getElem_xor]
    cases e[i] <;> cases f[i] <;> cases g[i] <;> rfl

private theorem either (a b : BitVec n) :
    (~~~a &&& b) + (~~~b &&& a) = a ^^^ b ∧
    (~~~a &&& b).toNat + (~~~b &&& a).toNat = (a ^^^ b).toNat := by
  apply noCarry
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero,
      BitVec.getElem_not, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> rfl

private theorem majority (a b c : BitVec n) :
    (a &&& b) + (c &&& (a ^^^ b)) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) ∧
    (a &&& b).toNat + (c &&& (a ^^^ b)).toNat =
      ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)).toNat := by
  apply noCarry
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

/-- The linear byte formulas hold as exact identities in the natural numbers.
    The balanced forms avoid assuming truncating subtraction or byte overflow. -/
theorem byteArithmetic (a b c : B) :
    (a &&& b).toNat + c.toNat =
      ((a &&& b) ^^^ (~~~a &&& c)).toNat + (a &&& c).toNat ∧
    a.toNat + b.toNat = (a ^^^ b).toNat + 2 * (a &&& b).toNat ∧
    (a &&& b).toNat + (c &&& (a ^^^ b)).toNat =
      ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)).toNat := by
  refine ⟨?_, ?_, (majority a b c).2⟩
  · have := (select a b c).2
    have := (partition a c).2
    omega
  · have p := (partition b a).2
    rw [BitVec.and_comm b a] at p
    have := (partition a b).2
    have := (either a b).2
    omega

theorem choiceEq (e f g : BitVec n) :
    (e &&& f) + g - (e &&& g) = (e &&& f) ^^^ (~~~e &&& g) := by
  have p : (e &&& f) + g = ((e &&& f) + (~~~e &&& g)) + (e &&& g) := by
    rw [BitVec.add_assoc, BitVec.add_comm (~~~e &&& g), (partition e g).1]
  rw [p, BitVec.add_sub_cancel, (select e f g).1]

theorem xorEq (a b : BitVec n) :
    a + b - 2#n * (a &&& b) = a ^^^ b := by
  have p : a + b = (a ^^^ b) + ((a &&& b) + (a &&& b)) := by
    calc
      _ = ((b &&& a) + (~~~b &&& a)) + ((a &&& b) + (~~~a &&& b)) := by
        rw [(partition b a).1, (partition a b).1]
      _ = _ := by rw [BitVec.and_comm b a, ← (either a b).1]; ac_rfl
  rw [p, BitVec.two_mul, BitVec.add_sub_cancel]

theorem majorityEq (a b c : BitVec n) :
    (a &&& b) + (c &&& (a + b - 2#n * (a &&& b))) =
      (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  rw [xorEq, (majority a b c).1]

end Bitwise

/- Little-endian byte lanes inside an already parsed u32. -/
def byte (x : W) (j : Nat) : B := x.extractLsb' (8*j) 8

def pack (f : Nat → B) : W := f 3 ++ f 2 ++ f 1 ++ f 0

theorem repack (x : W) : pack (byte x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack, byte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals
    rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

private theorem byteShift (a b : B) (k : Nat) :
    (a >>> k) + (b <<< (8-k)) = (a >>> k) ||| (b <<< (8-k)) := by
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero]
  by_cases h : i < 8-k
  · simp [h]
  · rw [BitVec.getLsbD_of_ge a _ (by omega), Bool.false_and]

/-- For a shift, extracting any byte past the high end returns zero. For a
    rotation, the source lane index wraps modulo four. -/
def moved (x : W) (r : Nat) (shift : Bool) (j : Nat) : B :=
  let lane := fun t => byte x (if shift then t else t % 4)
  let a := j + r / 8
  let k := r % 8
  (lane a >>> k) + (lane (a+1) <<< (8-k))

theorem moved_eq (x : W) (r : Nat) (hr : r < 32) (shift : Bool) (j : Nat) (hj : j < 4) :
    moved x r shift j = byte (if shift then x >>> r else x.rotateRight r) j := by
  unfold moved
  dsimp only
  rw [byteShift]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byte, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  by_cases lo : i < 8-r%8
  case' pos =>
    have h : r%8+i < 8 := by omega
    simp only [lo, h, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false]
  case' neg =>
    have h : ¬ r%8+i < 8 := by omega
    have h' : i - (8-r%8) < 8 := by omega
    simp only [lo, h, h', decide_false, decide_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_or]
  all_goals
    cases shift
    · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_rotateRight,
        Nat.mod_eq_of_lt hr, decide_eq_true (show 8*j+i < 32 by omega), Bool.true_and]
      split <;> congr 1 <;> omega
    · simp only [ite_true, BitVec.getLsbD_ushiftRight]
      congr 1
      omega

def byteChoice (e f g : W) : W := pack fun i =>
  (byte e i &&& byte f i) + byte g i - (byte e i &&& byte g i)

def byteMajority (a b c : W) : W := pack fun i =>
  let ab := byte a i &&& byte b i
  ab + (byte c i &&& (byte a i + byte b i - 2#8 * ab))

private theorem pack_eq (f : Nat → B) (x : W)
    (h : ∀ i, i < 4 → f i = byte x i) : pack f = x := by
  rw [← repack x]
  unfold pack
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem byte_not (x : W) (i : Nat) (hi : i < 4) :
    byte (~~~x) i = ~~~byte x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_not,
    decide_eq_true hj, decide_eq_true (show 8*i+j < 32 by omega), Bool.true_and]

theorem byteChoice_eq (e f g : W) :
    byteChoice e f g = (e &&& f) ^^^ (~~~e &&& g) := by
  apply pack_eq
  intro i hi
  have h := byte_not e i hi
  unfold byte at h
  simp only [choiceEq, byte, BitVec.extractLsb'_xor, BitVec.extractLsb'_and, h]

theorem byteMajority_eq (a b c : W) :
    byteMajority a b c = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply pack_eq
  intro i _
  simp only [majorityEq, byte, BitVec.extractLsb'_xor, BitVec.extractLsb'_and]

def byteSigma (x : W) (a b c : Nat) (small : Bool) : W := pack fun i =>
  moved x a false i ^^^ moved x b false i ^^^ moved x c small i

theorem byteSigma_eq (x : W) (a b c : Nat) (small : Bool)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    byteSigma x a b c small =
      x.rotateRight a ^^^ x.rotateRight b ^^^ (if small then x >>> c else x.rotateRight c) := by
  apply pack_eq
  intro i hi
  simp only [moved_eq x a ha false i hi, moved_eq x b hb false i hi,
    moved_eq x c hc small i hi, Bool.false_eq_true, ite_false, byte, BitVec.extractLsb'_xor]

structure State where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W
  g : W
  h : W

/-- FIPS 180-4 §6.2.2, also the VM scalar transition. -/
def scalar (s : State) (k w : W) : State :=
  let ⟨a,b,c,d,e,f,g,h⟩ := s
  let big0 := a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22
  let big1 := e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25
  let ch := (e &&& f) ^^^ (~~~e &&& g)
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t1 := h + big1 + ch + k + w
  let t2 := big0 + maj
  ⟨t1 + t2, a, b, c, d + t1, e, f, g⟩

/-- Decoded byte formulas and register order of the delegation. -/
def step (s : State) (k w : W) : State :=
  let ⟨a,b,c,d,e,f,g,h⟩ := s
  let t := h + byteSigma e 6 11 25 false + byteChoice e f g + k + w
  ⟨t + byteSigma a 2 13 22 false + byteMajority a b c, a, b, c, d + t, e, f, g⟩

theorem step_eq (s : State) (k w : W) : step s k w = scalar s k w := by
  cases s
  simp only [step, scalar]
  rw [byteSigma_eq _ 6 11 25 false (by decide) (by decide) (by decide),
    byteSigma_eq _ 2 13 22 false (by decide) (by decide) (by decide),
    byteChoice_eq, byteMajority_eq]
  simp only [Bool.false_eq_true, ite_false, BitVec.add_assoc]

abbrev Window := Fin 16 → W

def small0 (x : W) := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def small1 (x : W) := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- Absolute-index message expansion. The extra terms beyond 63 only describe the
    final schedule returned by the VM, and are never compressed. -/
def expanded (m : Window) (i : Nat) : W :=
  if h : i < 16 then m ⟨i, h⟩ else
    small1 (expanded m (i-2)) + expanded m (i-7) +
    small0 (expanded m (i-15)) + expanded m (i-16)
termination_by i
decreasing_by all_goals omega

def window (m : Window) (n : Nat) : Window := fun i => expanded m (n+i.val)

def appendWord (u x v y : W) :=
  u + byteSigma x 7 18 3 true + v + byteSigma y 17 19 10 true

theorem append_eq (m : Window) (n : Nat) :
    appendWord (expanded m n) (expanded m (n+1))
      (expanded m (n+9)) (expanded m (n+14)) = expanded m (n+16) := by
  conv => rhs; rw [expanded, dite_eq_right (by omega)]
  unfold appendWord
  rw [byteSigma_eq _ 7 18 3 true (by decide) (by decide) (by decide),
      byteSigma_eq _ 17 19 10 true (by decide) (by decide) (by decide)]
  simp only [ite_true, small0, small1, show n+16-2 = n+14 by omega,
    show n+16-7 = n+9 by omega, show n+16-15 = n+1 by omega, Nat.add_sub_cancel]
  ac_rfl

/-- Shift one entry, using only the pre-shift sixteen words. -/
def slide (s : Window) : Window := fun j =>
  if h : j.val + 1 < 16 then s ⟨j.val+1, h⟩ else appendWord (s 0) (s 1) (s 9) (s 14)

theorem slide_window (m : Window) (n : Nat) :
    slide (window m n) = window m (n+1) := by
  funext j
  unfold slide window
  split
  · simp only
    congr 1
    omega
  · have last : j.val = 15 := by omega
    rw [last]
    exact append_eq m n

/-- Simultaneous schedule update in the group4 circuit. Terms 18 and 19
    already depend on 16 and 17, not just on the incoming window. -/
def appendFour (s : Window) : Window :=
  let w16 := appendWord (s 0) (s 1) (s 9) (s 14)
  let w17 := appendWord (s 1) (s 2) (s 10) (s 15)
  let w18 := appendWord (s 2) (s 3) (s 11) w16
  let w19 := appendWord (s 3) (s 4) (s 12) w17
  fun j => if h : j.val + 4 < 16 then s ⟨j.val+4, h⟩ else
    if j.val = 12 then w16 else if j.val = 13 then w17 else if j.val = 14 then w18 else w19

theorem appendFour_eq (s : Window) :
    appendFour s = slide (slide (slide (slide s))) := by
  funext i
  obtain ⟨i,h⟩ := i
  iterate 16
    cases i
    case zero => rfl
    rename_i i
  omega

theorem appendFour_window (m : Window) (n : Nat) :
    appendFour (window m n) = window m (n+4) := by
  rw [appendFour_eq, slide_window, slide_window, slide_window, slide_window]

abbrev Constants := Nat → W

/-- An independent one-round-at-a-time specification indexed by absolute round. -/
def reference (k : Constants) (m : Window) (iv : State) : Nat → State
  | 0 => iv
  | t+1 => scalar (reference k m iv t) (k t) (expanded m t)

def index (g pos : Nat) : Nat := g*4 + pos

def visits (n : Nat) : List Nat :=
  (List.range n).flatMap fun g => [index g 0, index g 1, index g 2, index g 3]

theorem visits_eq (n : Nat) : visits n = List.range (n*4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold visits at *
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]
    rfl

theorem all_rounds : visits 16 = List.range 64 ∧ (visits 16).Nodup := by
  rw [visits_eq]
  exact ⟨rfl, List.nodup_range⟩

/-- Single group in the byte-oriented model. The input schedule remains
    readable during all four state transitions and is replaced at output. -/
def group4 (k : Constants) (g : Nat) (input : State × Window) : State × Window :=
  let (s,w) := input
  let s1 := step s  (k (index g 0)) (w 0)
  let s2 := step s1 (k (index g 1)) (w 1)
  let s3 := step s2 (k (index g 2)) (w 2)
  let s4 := step s3 (k (index g 3)) (w 3)
  (s4, appendFour w)

def vmRound (k : W) (input : State × Window) : State × Window :=
  (scalar input.1 k (input.2 0), slide input.2)

theorem group4_vm (k : Constants) (g : Nat) (input : State × Window) :
    group4 k g input = vmRound (k (index g 3)) (vmRound (k (index g 2))
      (vmRound (k (index g 1)) (vmRound (k (index g 0)) input))) := by
  cases input
  simp only [group4, vmRound, step_eq, appendFour_eq]
  rfl

def groupRun (k : Constants) (m : Window) (iv : State) : Nat → State × Window
  | 0 => (iv,m)
  | g+1 => group4 k g (groupRun k m iv g)

theorem group4_refines (k : Constants) (m : Window) (iv : State) (g : Nat) :
    group4 k g (reference k m iv (g*4), window m (g*4)) =
      (reference k m iv (g*4+4), window m (g*4+4)) := by
  simp only [group4, step_eq, appendFour_window]
  rfl

/-- The working registers and all sixteen schedule slots agree after *each*
    group. No intermediate step feeds the initial chaining value back in. -/
theorem invariant (k : Constants) (m : Window) (iv : State) (g : Nat) :
    groupRun k m iv g = (reference k m iv (g*4), window m (g*4)) := by
  induction g with
  | zero =>
    have h : window m 0 = m := by
      funext i
      unfold window
      rw [Nat.zero_add, expanded, dite_eq_left i.isLt]
    rw [Nat.zero_mul, h]
    rfl
  | succ g ih =>
    rw [groupRun, ih, Nat.succ_mul]
    exact group4_refines k m iv g

def feed (initial working : State) : State :=
  ⟨initial.a + working.a, initial.b + working.b, initial.c + working.c,
   initial.d + working.d, initial.e + working.e, initial.f + working.f,
   initial.g + working.g, initial.h + working.h⟩

def compress (k : Constants) (m : Window) (iv : State) : State :=
  feed iv (reference k m iv 64)

def guestBlock (k : Constants) (m : Window) (iv : State) : State × Window :=
  let (working, tail) := groupRun k m iv 16
  (feed iv working, tail)

theorem block_eq (k : Constants) (m : Window) (iv : State) :
    guestBlock k m iv = (compress k m iv, fun i => expanded m (64+i.val)) := by
  unfold guestBlock
  rw [invariant]
  rfl

/-- FIPS 180-4 §4.2.2 in the order given by common_constants/src/delegation_types/sha256_group4.rs. -/
def table : Vector W 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def constants (i : Nat) : W := table.get ⟨i % 64, Nat.mod_lt _ (by decide)⟩

theorem within_table (g p : Nat) (hg : g < 16) (hp : p < 4) :
    index g p < 64 ∧ constants (index g p) = table.get ⟨index g p, by unfold index; omega⟩ := by
  have h : index g p < 64 := by unfold index; omega
  exact ⟨h, congrArg table.get (Fin.ext (Nat.mod_eq_of_lt h))⟩

theorem constant_traversal : (visits 16).map constants = table.toList := by
  rw [all_rounds.1]
  decide +kernel

theorem sha256_compression (m : Window) (iv : State) :
    guestBlock constants m iv = (compress constants m iv, fun i => expanded m (64+i.val)) :=
  block_eq constants m iv

#print axioms all_rounds
#print axioms constant_traversal
#print axioms within_table
#print axioms byteArithmetic
#print axioms group4_vm
#print axioms step_eq
#print axioms appendFour_eq
#print axioms invariant
#print axioms sha256_compression

end SHA4
