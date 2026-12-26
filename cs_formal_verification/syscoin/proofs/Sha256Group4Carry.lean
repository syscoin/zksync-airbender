import Std

/-!
Airbender e39610a689442d72f86576f8684bf3753fe11019, CSR 0x7d2.
Independent arithmetic model of cs/src/gkr_circuits/delegation/sha256_group4/mod.rs:96–141.
Natural numbers represent reduced field values. The input bounds, output ranges and
correct fixed-table lookup semantics are explicit premises, not imported circuit claims.
-/

namespace Syscoin.SHA256Group4.E39610A6.Carry

abbrev Word := Nat × Nat

def p : Nat := 2013265921
def valid (w : Word) : Prop := w.1 < 65536 ∧ w.2 < 65536
def pack (w : Word) : Nat := w.1 + 65536 * w.2
def low (xs : List Word) : Nat := (xs.map Prod.fst).sum
def high (xs : List Word) : Nat := (xs.map Prod.snd).sum

structure Inputs (xs : List Word) : Prop where
  min : 2 ≤ xs.length
  max : xs.length ≤ 5
  words : ∀ w ∈ xs, valid w

/-- Tuple (v, 7, v) in the byte AND table, with constant key 7. -/
def lookup (v : Nat) : Prop := v < 256 ∧ v &&& 7 = v

theorem lookup_iff (v : Nat) : lookup v ↔ v < 8 := by
  constructor
  · intro h
    have h7 : (v &&& 7) ≤ 7 := Nat.and_le_right
    rw [h.2] at h7
    exact Nat.lt_succ_of_le h7
  · intro h
    refine ⟨Nat.lt_trans h (by decide : 8 < 256), ?_⟩
    change (v &&& (2 ^ 3 - 1)) = v
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt h

/-- Entries are in little-endian limb order. Only the low carry enters
the next sum. Both carry cells have their own AND tuple. -/
structure Row (xs : List Word) (out carry : Word) : Prop where
  output : valid out
  lowLookup : lookup carry.1
  highLookup : lookup carry.2
  lowEq : low xs % p = (out.1 + 65536 * carry.1) % p
  highEq : (high xs + carry.1) % p = (out.2 + 65536 * carry.2) % p

private theorem columnBounds (xs : List Word) (h : ∀ w ∈ xs, valid w) :
    low xs ≤ 65535 * xs.length ∧ high xs ≤ 65535 * xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | cons w rest ih =>
    obtain ⟨hl, hh⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨wl, wh⟩ := h w List.mem_cons_self
    unfold low high at *
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
    omega

private theorem column {a b c : Nat} (ha : a ≤ 327682) (hb : b < 65536)
    (hc : lookup c) (he : a % p = (b + 65536 * c) % p) :
    a / 65536 = c ∧ a % 65536 = b := by
  have hv := (lookup_iff c).mp hc
  have lhs : a < p := by unfold p; omega
  have rhs : b + 65536 * c < p := by unfold p; omega
  rw [Nat.mod_eq_of_lt lhs, Nat.mod_eq_of_lt rhs] at he
  exact (Nat.div_mod_unique (by decide : 0 < 65536)).mpr ⟨he.symm, hb⟩

/-- The witness algorithm emits exactly these outputs and carries. -/
def reference (xs : List Word) : Word × Word :=
  let a := low xs
  let b := high xs + a / 65536
  ((a % 65536, b % 65536), (a / 65536, b / 65536))

private theorem sums {xs : List Word} (h : Inputs xs) :
    low xs ≤ 327675 ∧ high xs ≤ 327675 := by
  obtain ⟨hl, hh⟩ := columnBounds xs h.words
  have hx := h.max
  omega

theorem row_iff {xs : List Word} {out carry : Word} (h : Inputs xs) :
    Row xs out carry ↔ (out, carry) = reference xs := by
  obtain ⟨hl, hh⟩ := sums h
  constructor
  · intro row
    have hc := (lookup_iff _).mp row.lowLookup
    obtain ⟨cl, ol⟩ := column (by omega : low xs ≤ 327682)
      row.output.1 row.lowLookup row.lowEq
    obtain ⟨ch, oh⟩ := column (by omega : high xs + carry.1 ≤ 327682)
      row.output.2 row.highLookup row.highEq
    unfold reference
    dsimp only
    rw [cl, ol, ch, oh]
  · intro he
    have hfirst := congrArg Prod.fst he
    have hsecond := congrArg Prod.snd he
    change out = (reference xs).1 at hfirst
    change carry = (reference xs).2 at hsecond
    rw [hfirst, hsecond]
    unfold reference
    constructor
    · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    · apply (lookup_iff _).mpr
      dsimp only
      omega
    · apply (lookup_iff _).mpr
      dsimp only
      omega
    · dsimp only
      rw [Nat.mod_add_div]
    · dsimp only
      rw [Nat.mod_add_div]

private theorem pack_sum (xs : List Word) :
    (xs.map pack).sum = low xs + 65536 * high xs := by
  induction xs with
  | nil => rfl
  | cons w rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    unfold low high
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    unfold pack
    omega

/-- Dropping the high carry is exactly reduction modulo 2^32. The last
carry is the actual quotient, so this also records the full sum. -/
theorem addWords {xs : List Word} {out carry : Word}
    (h : Inputs xs) (row : Row xs out carry) :
    (xs.map pack).sum = pack out + 4294967296 * carry.2 ∧
    (xs.map pack).sum / 4294967296 = carry.2 ∧
    (xs.map pack).sum % 4294967296 = pack out := by
  have ho := row.output
  have whole : (xs.map pack).sum = pack out + 4294967296 * carry.2 := by
    rw [pack_sum]
    have he := (row_iff h).mp row
    have ho' := congrArg Prod.fst he
    have hc' := congrArg Prod.snd he
    change out = (reference xs).1 at ho'
    change carry = (reference xs).2 at hc'
    rw [ho', hc']
    unfold pack reference
    dsimp only
    omega
  have bound : pack out < 4294967296 := by
    unfold valid at ho
    unfold pack
    omega
  exact ⟨whole, (Nat.div_mod_unique (by decide : 0 < 4294967296)).mpr ⟨whole.symm, bound⟩⟩

private theorem words_sum (xs : List Word) :
    (xs.map (fun w => BitVec.ofNat 32 (pack w))).sum =
    BitVec.ofNat 32 (xs.map pack).sum := by
  induction xs with
  | nil => rfl
  | cons w rest ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, BitVec.ofNat_add]

theorem addWords32 {xs : List Word} {out carry : Word}
    (h : Inputs xs) (row : Row xs out carry) :
    (xs.map (fun w => BitVec.ofNat 32 (pack w))).sum = BitVec.ofNat 32 (pack out) := by
  rw [words_sum, ← (addWords h row).2.2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.mod_mod _ 4294967296).symm

#print axioms lookup_iff
#print axioms row_iff
#print axioms addWords
#print axioms addWords32

end Syscoin.SHA256Group4.E39610A6.Carry
