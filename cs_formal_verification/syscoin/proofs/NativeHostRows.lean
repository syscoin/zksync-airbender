import NativeHostBase
import NativeInitialBounds

/-! SYSCOIN. Use the executable word-width routines for the base-field
multiplications and additions in every register and PC contribution of
prover/src/definitions/mod.rs:346–442. The product *between* rows remains
the existing Ext.mul model. This separates scalar work from the full
extension-by-extension multiplication. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host
open NC4.Sidecar (Word Words)
open Ext (Elem get mul_valid add_valid packed_raw)
open Statement (Cell halves numeral timestampLimb split_word)

def num (n : Nat) : Word := fromWord (BitVec.ofNat 32 n)
def addScaled (a c : Elem) (d : Word) := add a (scale c d)
def address (ext : Words) (i : Nat) :=
  addScaled (inject (num 0)) (get ext 0) (num i)
def time (ext : Words) (a : Elem) (c : Cell) :=
  let low := addScaled a (get ext 2) (fromReduced c.low)
  addScaled low (get ext 3) (fromReduced c.high)
def value (ext : Words) (a : Elem) (c : Cell) :=
  let low := addScaled a (get ext 4) (num (halves c.word).1)
  addScaled low (get ext 5) (num (halves c.word).2)
def first (ext : Words) (i : Nat) := add (address ext i) (get ext 6)
def last (ext : Words) (i : Nat) (c : Cell) :=
  add (value ext (time ext (address ext i) c) c) (get ext 6)
def pc (ext : Words) (c : Cell) :=
  add (time ext (value ext (inject (num 2)) c) c) (get ext 6)

def safe (ext : Words) := ∀ j : Nat, j < 7 → good (get ext j)

theorem safe_of_valid {h : Words} (len : h.length = 271) (ok : validHead h) :
    safe (externalWords h) := fun j hj i => (Statement.header_challenge_at len ok ⟨j,hj⟩ i).2

theorem number {n : Nat} (hn : n < prime) :
    valid (num n) ∧ inject (num n) = numeral n := by
  have lt : n < 2^32 := Nat.lt_trans hn (by decide +kernel)
  have hw : valid (BitVec.ofNat 32 n) := by
    rw [valid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    exact hn
  refine ⟨stable hw const_r2.2.2.2,?_⟩
  rw [num,from_std hw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  rfl

theorem timestamp (w : Word) : valid (fromReduced w) ∧
    inject (fromReduced w) = timestampLimb w := by
  refine ⟨stable (reduction w).2 const_r2.2.2.2,?_⟩
  rw [fromReduced,from_std (reduction w).2,raw]
  rfl

theorem inject_valid {w : Word} (hw : valid w) : good (inject w) := by
  intro i
  rw [inject,packed_raw]
  split
  · exact hw
  · decide +kernel

theorem scale_add {a c : Elem} {d : Word} {r : Elem} (ha : good a) (hc : good c)
    (hd : valid d ∧ inject d = r) :
    addScaled a c d = Ext.add a (Ext.mul c r) := by
  rw [addScaled,scalar_product hc hd.1,plus ha (mul_valid _ _),hd.2]

theorem address_eq {ext : Words} (ok : safe ext) {i : Nat} (hi : i < prime) :
    address ext i = Statement.addr ext i := by
  have z := number (show 0 < prime by decide +kernel)
  rw [address,scale_add (inject_valid z.1) (ok 0 (by decide +kernel)) (number hi),z.2]
  rfl

theorem time_eq {ext : Words} (ok : safe ext) {a : Elem} (ha : good a) (c : Cell) :
    time ext a c = Statement.withTime ext a c := by
  unfold time
  dsimp only
  rw [scale_add ha (ok 2 (by decide +kernel)) (timestamp _),scale_add (add_valid _ _) (ok 3 (by decide +kernel)) (timestamp _)]
  rfl

theorem value_eq {ext : Words} (ok : safe ext) {a : Elem} (ha : good a) (c : Cell) :
    value ext a c = Statement.withValue ext a c := by
  have low := Nat.lt_trans (split_word c.word).1 (show 65536 < prime by decide +kernel)
  have high := Nat.lt_trans (split_word c.word).2.1 (show 65536 < prime by decide +kernel)
  unfold value
  dsimp only
  rw [scale_add ha (ok 4 (by decide +kernel)) (number low),scale_add (add_valid _ _) (ok 5 (by decide +kernel)) (number high)]
  rfl

theorem validAddress (ext : Words) (i : Nat) : good (Statement.addr ext i) := add_valid _ _
theorem validTime (ext : Words) (a : Elem) (c : Cell) : good (Statement.withTime ext a c) := add_valid _ _
theorem validValue (ext : Words) (a : Elem) (c : Cell) : good (Statement.withValue ext a c) := add_valid _ _

theorem first_eq {ext : Words} (ok : safe ext) {i : Nat} (hi : i < 32) :
    first ext i = Statement.firstRegister ext i := by
  rw [first,address_eq ok (Nat.lt_trans hi (by decide +kernel)),plus (validAddress _ _) (ok 6 (by decide +kernel))]
  rfl

theorem last_eq {ext : Words} (ok : safe ext) {i : Nat} (hi : i < 32) (c : Cell) :
    last ext i c = Statement.lastRegister ext i c := by
  rw [last,address_eq ok (Nat.lt_trans hi (by decide +kernel)),time_eq ok (validAddress _ _),
    value_eq ok (validTime _ _ _),plus (validValue _ _ _) (ok 6 (by decide +kernel))]
  rfl

theorem pc_eq {ext : Words} (ok : safe ext) (c : Cell) :
    pc ext c = Statement.pcTerm ext c := by
  have n := number (show 2 < prime by decide +kernel)
  rw [pc,value_eq ok (inject_valid n.1),time_eq ok (validValue _ _ _),
    plus (validTime _ _ _) (ok 6 (by decide +kernel)),n.2]
  rfl

#print axioms safe_of_valid
#print axioms number
#print axioms timestamp
#print axioms scale_add
#print axioms address_eq
#print axioms time_eq
#print axioms value_eq
#print axioms first_eq
#print axioms last_eq
#print axioms pc_eq
end RetainedEpilogue.Unified.Host
