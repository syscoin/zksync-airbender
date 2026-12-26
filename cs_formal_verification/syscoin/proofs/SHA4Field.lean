import SHA4Carried
import BabyBear6

/-! SHA group4 on 06ce4450. Interpret the active byte equations over BabyBear.
    Bit vectors represent the decoded bytes obtained from exact fixed lookups. -/
namespace SHA4.Field

open Syscoin.BabyBear6.E39610A6
open Carried
local instance bbPrime : Fact p.Prime := ⟨prime_p⟩

def f (a : B) : F := a.toNat

private theorem cast_inj {a b : Nat} (ha : a < p) (hb : b < p) :
    (a : F) = (b : F) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem f_inj {a b : B} : f a = f b ↔ a = b := by
  have lt (x : B) : x.toNat < p := Nat.lt_trans x.isLt (by decide)
  rw [f, f, cast_inj (lt a) (lt b)]
  exact ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

private theorem pow_unit (k : Nat) (hk : k ≤ 8) : ((2^k : Nat) : F) ≠ 0 := by
  have bound := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    (by decide : 2^8 < p)
  intro h
  exact (Nat.ne_of_gt (Nat.two_pow_pos k)) ((cast_inj bound (by decide : 0 < p)).mp
    (by simpa only [Nat.cast_zero] using h))

def pair (a b : B) : F := f a + 256 * f b

theorem pair_inj {a b c d : B} : pair a b = pair c d ↔ a = c ∧ b = d := by
  have cast (u v : B) : pair u v = ((u.toNat + 256*v.toNat : Nat) : F) := by
    simp only [pair, f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have bound (u v : B) : u.toNat + 256*v.toNat < p := by
    have := u.isLt
    have := v.isLt
    unfold p
    omega
  rw [cast, cast, cast_inj (bound a b) (bound c d)]
  constructor
  · have := a.isLt
    have := c.isLt
    intro h
    exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- One inverse-256 split, with the high and low coordinates range-checked
    by the byte tables that consume them. -/
def Split (l : F) (lo hi : B) : Prop := f hi = (l - f lo) * (256 : F)⁻¹

theorem split_iff (l : F) (lo hi : B) : Split l lo hi ↔ l = pair lo hi := by
  have h : (256 : F) ≠ 0 := by
    simpa only [show (2^8 : Nat) = 256 by decide, Nat.cast_ofNat] using pow_unit 8 (by decide)
  rw [Split, eq_mul_inv_iff_mul_eq₀ h, eq_sub_iff_add_eq, mul_comm, add_comm, pair, eq_comm]

def fst16 (x : W) : F := (limbs x).1
def snd16 (x : W) : F := (limbs x).2

theorem byte_limbs (x : W) :
    fst16 x = pair (byte x 0) (byte x 1) ∧ snd16 x = pair (byte x 2) (byte x 3) := by
  have h := x.isLt
  have hl : (limbs x).1 = (byte x 0).toNat + 256 * (byte x 1).toNat := by
    simp only [limbs, byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hh : (limbs x).2 = (byte x 2).toNat + 256 * (byte x 3).toNat := by
    simp only [limbs, byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [fst16, snd16, hl, hh, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pair, f, and_self]

theorem split_word (x : W) (a b c d : B) :
    (Split (fst16 x) a b ∧ Split (snd16 x) c d) ↔
    ((a = byte x 0 ∧ b = byte x 1) ∧ (c = byte x 2 ∧ d = byte x 3)) := by
  rw [split_iff, split_iff, (byte_limbs x).1, (byte_limbs x).2, pair_inj, pair_inj]
  simp only [eq_comm]

theorem rebuild {x y : W} :
    (fst16 x = fst16 y ∧ snd16 x = snd16 y) ↔ x = y := by
  have h (w : W) := split_valid w
  have hp : 65536 < p := by decide
  rw [fst16, fst16, snd16, snd16, cast_inj (Nat.lt_trans (h x).1 hp) (Nat.lt_trans (h y).1 hp),
    cast_inj (Nat.lt_trans (h x).2 hp) (Nat.lt_trans (h y).2 hp)]
  constructor
  · rintro ⟨a,b⟩
    exact (packed x).symm.trans ((congrArg word32 (Prod.ext a b)).trans (packed y))
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Semantic relation of an exact fixed byte table. -/
def Table (op : B → B → B) (x y z : F) : Prop :=
  ∃ a b, x = f a ∧ y = f b ∧ z = f (op a b)

theorem table_iff (op : B → B → B) (a b : B) (z : F) :
    Table op (f a) (f b) z ↔ z = f (op a b) := by
  constructor
  · rintro ⟨u,v,hx,hy,hz⟩
    rw [f_inj] at hx hy
    exact hx ▸ hy ▸ hz
  · exact fun hz => ⟨a,b,rfl,rfl,hz⟩

def low (b : B) (k : Nat) : F := ((b.toNat &&& (2^k-1) : Nat) : F)
def high (b : B) (k : Nat) : F := (f b - low b k) * ((2^k : Nat) : F)⁻¹

theorem mask_lookup (b : B) (k : Nat) (hk : k ≤ 8) (z : F) :
    Table (· &&& ·) (f b) ((2^k-1 : Nat) : F) z ↔ z = low b k := by
  have lt : 2^k - 1 < 2^8 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have h : f (BitVec.ofNat 8 (2^k-1)) = ((2^k-1 : Nat) : F) := by
    rw [f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  rw [← h, table_iff]
  simp only [f, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, low]

theorem high_eq (b : B) (k : Nat) (hk : k ≤ 8) :
    high b k = ((b.toNat / 2^k : Nat) : F) := by
  rw [high, low, Nat.and_two_pow_sub_one_eq_mod, f, eq_comm,
      eq_mul_inv_iff_mul_eq₀ (pow_unit k hk), eq_sub_iff_add_eq, mul_comm,
      ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]

/-- The two pieces have disjoint bits, and adding them is exact even before
    reducing to a byte. -/
private theorem combined_nat (a b : B) (k : Nat) (hk : k ≤ 8) :
    ((a >>> k) + (b <<< (8-k))).toNat =
      a.toNat / 2^k + b.toNat % 2^k * 2^(8-k) := by
  have size : 2^k * 2^(8-k) = (2:Nat)^8 := by
    rw [Nat.mul_comm, Nat.pow_sub_mul_pow _ hk]
  have hi : a.toNat / 2^k < 2^(8-k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.pow_sub_mul_pow _ hk]
    exact a.isLt
  have lt : a.toNat / 2^k + b.toNat % 2^k * 2^(8-k) < 2^8 := by
    have h := Nat.mul_le_mul_right (2^(8-k))
      (Nat.succ_le_of_lt (Nat.mod_lt b.toNat (Nat.two_pow_pos k)))
    rw [Nat.succ_mul, size] at h
    omega
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmul : b.toNat * 2^(8-k) % 2^8 = b.toNat % 2^k * 2^(8-k) := by
    rw [← size, Nat.mul_mod_mul_right]
  rw [hmul, Nat.mod_eq_of_lt lt]

theorem combine (a b : B) (k : Nat) (hk : k ≤ 8) :
    high a k + ((2^(8-k) : Nat) : F) * low b k = f ((a >>> k) + (b <<< (8-k))) := by
  rw [high_eq _ _ hk, low, Nat.and_two_pow_sub_one_eq_mod, f, combined_nat _ _ _ hk,
    Nat.cast_add, Nat.cast_mul, mul_comm]

/-- The two high-end tests match the branches in the circuit, including
    the partial last byte of a logical shift. -/
def lane (x : W) (r : Nat) (shift : Bool) (j : Nat) : F :=
  let k := r % 8
  let idx := j + r / 8
  if shift = true ∧ idx ≥ 4 then 0 else
  let a := idx % 4
  let upper := high (byte x a) k
  if shift = true ∧ idx ≥ 3 then upper else
  upper + ((2^(8-k) : Nat) : F) * low (byte x ((a+1)%4)) k

private theorem past (x : W) (n : Nat) (hn : n ≥ 4) : byte x n = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [byte, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_of_ge x _ (show 32 ≤ 8*n+i by omega), Bool.and_false]
  change false = (0#8).getLsbD i
  exact BitVec.getLsbD_zero.symm

theorem lane_eq (x : W) (r : Nat) (shift : Bool) (j : Nat) :
    lane x r shift j = f (moved x r shift j) := by
  unfold lane moved
  dsimp only
  generalize j + r / 8 = a
  have hk : r%8 ≤ 8 := by omega
  have reduce : (a%4+1)%4 = (a+1)%4 := by omega
  cases shift
  · simp only [Bool.false_eq_true, false_and, ite_false, reduce]
    exact combine _ _ _ hk
  · simp only [true_and, ite_true]
    by_cases top : a ≥ 4
    · simp [top, past x a top, past x (a+1) (by omega), f]
    by_cases edge : a ≥ 3
    · have h := combine (byte x a) 0 (r%8) hk
      rw [ite_eq_right top, ite_eq_left edge, Nat.mod_eq_of_lt (by omega : a < 4),
        past x (a+1) (by omega)]
      simpa [low] using h
    · rw [ite_eq_right top, ite_eq_right edge, Nat.mod_eq_of_lt (by omega : a < 4),
          Nat.mod_eq_of_lt (by omega : a+1 < 4)]
      exact combine _ _ _ hk

def Packed (v : Nat → F) (out : W) : Prop :=
  fst16 out = v 0 + 256 * v 1 ∧ snd16 out = v 2 + 256 * v 3

theorem unpack (b : Nat → B) (i : Nat) (hi : i < 4) : byte (pack b) i = b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [byte, pack, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    decide_eq_true hj, Bool.true_and]
  repeat' split
  all_goals congr 2 <;> omega

/-- The affine repack is already a pair of canonical limbs. The construction
    needs no independent range check on the result of word_from_bytes. -/
theorem packed_fields {v : Nat → F} {b : Nat → B} (h : ∀ i, i < 4 → v i = f (b i))
    (lo hi : F) :
    (lo = v 0 + 256 * v 1 ∧ hi = v 2 + 256 * v 3) ↔
      (lo = fst16 (pack b) ∧ hi = snd16 (pack b)) := by
  rw [(byte_limbs (pack b)).1, (byte_limbs (pack b)).2,
    unpack b 0 (by decide), unpack b 1 (by decide), unpack b 2 (by decide),
    unpack b 3 (by decide), h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rfl

theorem packed_iff {v : Nat → F} {b : Nat → B} (h : ∀ i, i < 4 → v i = f (b i))
    (out : W) : Packed v out ↔ out = pack b :=
  (packed_fields h _ _).trans rebuild

/-- Interpreting two range-checked field components as W loses no choices. -/
theorem from_fields (lo hi : Nat) (hl : lo < 65536) (hh : hi < 65536) :
    ∃! x : W, fst16 x = (lo : F) ∧ snd16 x = (hi : F) := by
  have e : limbs (word32 (lo,hi)) = (lo,hi) := split_back ⟨hl,hh⟩
  refine ⟨word32 (lo,hi),?_,?_⟩
  · simp only [fst16,snd16,e,and_self]
  · intro y he
    apply rebuild.mp
    simp only [fst16,snd16,e]
    exact he

private theorem byLanes (v : Nat → B) (P : Nat → F → Prop) (out : W)
    (law : ∀ j z, P j z ↔ z = f (v j)) :
    (∃ z : Nat → F, Packed z out ∧ ∀ j, j < 4 → P j (z j)) ↔ out = pack v := by
  constructor
  · rintro ⟨z,h,e⟩
    exact (packed_iff (b := v) (fun j hj => (law j (z j)).mp (e j hj)) out).mp h
  · rintro rfl
    exact ⟨fun j => f (v j), (packed_iff (b := v) (fun _ _ => rfl) _).mpr rfl,
      fun j _ => (law j _).mpr rfl⟩

abbrev Lanes := Nat → F

def Read4 (x : W) (v : Lanes) : Prop :=
  v 1 = (fst16 x - v 0) * (256 : F)⁻¹ ∧ v 3 = (snd16 x - v 2) * (256 : F)⁻¹

def exact4 (x : W) (v : Lanes) := ∀ j, j < 4 → v j = f (byte x j)
def Ranged (v : Lanes) := ∀ j, j < 4 → ∃ b, v j = f b

/-- Neither low-byte witness is assumed to be honest. Both it and the affine
    high byte occur as inputs to the lookup model below. -/
theorem read4_iff (x : W) (v : Lanes) : Read4 x v ∧ Ranged v ↔ exact4 x v := by
  constructor
  · rintro ⟨⟨l,h⟩,r⟩
    obtain ⟨a,ha⟩ := r 0 (by decide)
    obtain ⟨b,hb⟩ := r 1 (by decide)
    obtain ⟨c,hc⟩ := r 2 (by decide)
    obtain ⟨d,hd⟩ := r 3 (by decide)
    rw [ha,hb] at l
    rw [hc,hd] at h
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := (split_word x a b c d).mp ⟨l,h⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl|rfl|rfl|rfl <;> assumption
  · intro h
    refine ⟨?_,fun i hi => ⟨_,h i hi⟩⟩
    rw [Read4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    exact (split_word _ _ _ _ _).mpr ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem table_inputs {op : B → B → B} {x y z : F} (t : Table op x y z) :
    (∃ a, x = f a) ∧ (∃ b, y = f b) := by
  obtain ⟨a,b,hx,hy,_⟩ := t
  exact ⟨⟨a,hx⟩,b,hy⟩

def maskRows (v : Lanes) (r : Nat) (m : Lanes) :=
  ∀ i, i < 4 → Table (· &&& ·) (v i) ((2^(r%8)-1 : Nat) : F) (m i)

theorem masks_iff (x : W) (v : Lanes) (r : Nat) (m : Lanes) :
    Read4 x v ∧ maskRows v r m ↔
      exact4 x v ∧ ∀ i, i < 4 → m i = low (byte x i) (r%8) := by
  have bound : r % 8 ≤ 8 := by omega
  constructor
  · rintro ⟨read,rows⟩
    have e := (read4_iff x v).mp ⟨read,fun i hi => (table_inputs (rows i hi)).1⟩
    refine ⟨e,?_⟩
    intro i hi
    have a := rows i hi
    rw [e i hi,mask_lookup _ _ bound] at a
    exact a
  · rintro ⟨e,h⟩
    refine ⟨((read4_iff x v).mpr e).1,?_⟩
    intro i hi
    rw [e i hi,mask_lookup _ _ bound]
    exact h i hi

def maskedLane (v m : Lanes) (r : Nat) (shift : Bool) (j : Nat) : F :=
  let k := r % 8
  let idx := j + r / 8
  if shift = true ∧ idx ≥ 4 then 0 else
  let a := idx % 4
  let upper := (v a - m a) * ((2^k : Nat) : F)⁻¹
  if shift = true ∧ idx ≥ 3 then upper else
  upper + ((2^(8-k) : Nat) : F) * m ((a+1)%4)

theorem maskedLane_eq {x : W} {v m : Lanes} {r : Nat}
    (rd : Read4 x v) (msk : maskRows v r m) (sh : Bool) (j : Nat) :
    maskedLane v m r sh j = f (moved x r sh j) := by
  obtain ⟨e,h⟩ := (masks_iff _ _ _ _).mp ⟨rd,msk⟩
  rw [← lane_eq]
  unfold lane maskedLane
  dsimp only
  rw [e _ (Nat.mod_lt _ (by decide)), h _ (Nat.mod_lt _ (by decide)),
      h _ (Nat.mod_lt _ (by decide))]
  rfl

def canonical (x : W) : Lanes := fun i => f (byte x i)
def masked (x : W) (r : Nat) : Lanes := fun i => low (byte x i) (r%8)

def SigmaRaw (v : Lanes) (a b c : Nat) (small : Bool) (out : W) : Prop :=
  ∃ ma mb mc, maskRows v a ma ∧ maskRows v b mb ∧ maskRows v c mc ∧
  ∃ z : Lanes, Packed z out ∧ ∀ j, j < 4 → ∃ t,
    Table (· ^^^ ·) (maskedLane v ma a false j) (maskedLane v mb b false j) t ∧
    Table (· ^^^ ·) t (maskedLane v mc c small j) (z j)

theorem sigma_raw_iff (x : W) (v : Lanes) (a b c : Nat) (small : Bool) (out : W) :
    Read4 x v ∧ SigmaRaw v a b c small out ↔
      exact4 x v ∧ out = byteSigma x a b c small := by
  let u := fun j => moved x a false j ^^^ moved x b false j ^^^ moved x c small j
  have law (rd : Read4 x v) {ma mb mc : Lanes}
      (ha : maskRows v a ma) (hb : maskRows v b mb) (hc : maskRows v c mc) (j : Nat) (z : F) :
      (∃ t, Table (· ^^^ ·) (maskedLane v ma a false j) (maskedLane v mb b false j) t ∧
        Table (· ^^^ ·) t (maskedLane v mc c small j) z) ↔ z = f (u j) := by
    simp only [maskedLane_eq rd ha, maskedLane_eq rd hb, maskedLane_eq rd hc, table_iff,
      exists_eq_left, u]
  constructor
  · rintro ⟨rd,ma,mb,mc,ha,hb,hc,rows⟩
    exact ⟨((masks_iff _ _ _ _).mp ⟨rd,ha⟩).1, (byLanes u _ out (law rd ha hb hc)).mp rows⟩
  · rintro ⟨e,h⟩
    have ok (r : Nat) : Read4 x v ∧ maskRows v r (masked x r) :=
      (masks_iff _ _ _ _).mpr ⟨e, fun _ _ => rfl⟩
    obtain ⟨rd,ha⟩ := ok a
    exact ⟨rd, _, _, _, ha, (ok b).2, (ok c).2,
      (byLanes u _ out (law rd ha (ok b).2 (ok c).2)).mpr h⟩

theorem choice_field (a b c : B) :
    f (a &&& b) + f c - f (a &&& c) = f ((a &&& b) + c - (a &&& c)) := by
  rw [choiceEq, sub_eq_iff_eq_add]
  simpa only [Nat.cast_add, f] using congrArg (fun n : Nat => (n:F)) (byteArithmetic a b c).1

theorem xor_field (a b : B) :
    f a + f b - 2*f (a &&& b) = f (a ^^^ b) := by
  rw [sub_eq_iff_eq_add]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, f] using
    congrArg (fun n : Nat => (n:F)) (byteArithmetic a b 0).2.1

theorem majority_field (a b c : B) :
    f (a &&& b) + f (c &&& (a ^^^ b)) =
      f ((a &&& b) + (c &&& (a + b - 2#8 * (a &&& b)))) := by
  rw [majorityEq]
  simpa only [Nat.cast_add, f] using congrArg (fun n : Nat => (n:F)) (byteArithmetic a b c).2.2


abbrev Gate := F → F → F → F → Prop

def Choice : Gate := fun e y g z =>
  ∃ ey, Table (· &&& ·) e y ey ∧
    ∃ eg, Table (· &&& ·) e g eg ∧ z = ey + g - eg

def Majority : Gate := fun a b c z =>
  ∃ ab, Table (· &&& ·) a b ab ∧
    ∃ part, Table (· &&& ·) c (a + b - 2 * ab) part ∧ z = ab + part

def Ternary (gate : Gate) (u v w : Lanes) (out : W) : Prop :=
  ∃ z : Lanes, Packed z out ∧ ∀ j, j < 4 → gate (u j) (v j) (w j) (z j)

def InputsBytes (gate : Gate) :=
  ∀ a b c z, gate a b c z → (∃ x, a = f x) ∧ (∃ y, b = f y) ∧ (∃ r, c = f r)

private theorem ternary_iff (gate : Gate) (op : B → B → B → B)
    (ran : InputsBytes gate) (law : ∀ a b c z, gate (f a) (f b) (f c) z ↔ z = f (op a b c))
    (x y r : W) (u v w : Lanes) (out : W) :
    Read4 x u ∧ Read4 y v ∧ Read4 r w ∧ Ternary gate u v w out ↔
    exact4 x u ∧ exact4 y v ∧ exact4 r w ∧ out = pack (fun i => op (byte x i) (byte y i) (byte r i)) := by
  let q := fun i => op (byte x i) (byte y i) (byte r i)
  have eqs (a : exact4 x u) (b : exact4 y v) (c : exact4 r w) (i : Nat) (hi : i < 4) (z : F) :
      gate (u i) (v i) (w i) z ↔ z = f (q i) := by
    rw [a i hi,b i hi,c i hi]
    exact law _ _ _ _
  constructor
  · rintro ⟨hx,hy,hr,z,po,rows⟩
    have rng (i : Nat) (hi : i < 4) := ran _ _ _ _ (rows i hi)
    have a := (read4_iff _ _).mp ⟨hx,fun i hi => (rng i hi).1⟩
    have b := (read4_iff _ _).mp ⟨hy,fun i hi => (rng i hi).2.1⟩
    have c := (read4_iff _ _).mp ⟨hr,fun i hi => (rng i hi).2.2⟩
    exact ⟨a,b,c,(packed_iff (b := q) (fun i hi => (eqs a b c i hi _).mp (rows i hi)) out).mp po⟩
  · rintro ⟨a,b,c,ho⟩
    exact ⟨((read4_iff _ _).mpr a).1,((read4_iff _ _).mpr b).1,((read4_iff _ _).mpr c).1,
      fun i => f (q i),(packed_iff (b := q) (fun _ _ => rfl) out).mpr ho,
      fun i hi => (eqs a b c i hi _).mpr rfl⟩

theorem choice_iff (x y r : W) (u v w : Lanes) (out : W) :
    Read4 x u ∧ Read4 y v ∧ Read4 r w ∧ Ternary Choice u v w out ↔
    exact4 x u ∧ exact4 y v ∧ exact4 r w ∧ out = byteChoice x y r := by
  refine ternary_iff Choice (fun a b c => (a &&& b) + c - (a &&& c)) ?_ ?_ x y r u v w out
  · rintro a b c z ⟨_,ab,_,ac,_⟩
    exact ⟨(table_inputs ab).1,(table_inputs ab).2,(table_inputs ac).2⟩
  · intro a b c z
    simp only [Choice, table_iff, exists_eq_left, choice_field]

theorem majority_iff (x y r : W) (u v w : Lanes) (out : W) :
    Read4 x u ∧ Read4 y v ∧ Read4 r w ∧ Ternary Majority u v w out ↔
    exact4 x u ∧ exact4 y v ∧ exact4 r w ∧ out = byteMajority x y r := by
  refine ternary_iff Majority
    (fun a b c => (a &&& b) + (c &&& (a + b - 2#8 * (a &&& b)))) ?_ ?_ x y r u v w out
  · rintro a b c z ⟨_,ab,_,part,_⟩
    exact ⟨(table_inputs ab).1,(table_inputs ab).2,(table_inputs part).1⟩
  · intro a b c z
    simp only [Majority, table_iff, exists_eq_left, xor_field, majority_field]

#print axioms from_fields
#print axioms packed_fields
#print axioms split_word
#print axioms read4_iff
#print axioms maskedLane_eq
#print axioms sigma_raw_iff
#print axioms choice_iff
#print axioms majority_iff

end SHA4.Field
