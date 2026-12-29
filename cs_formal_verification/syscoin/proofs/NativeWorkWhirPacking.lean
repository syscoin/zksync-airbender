import NativeWorkWhirLocal

/-!
The native query schedule consumes 201 little-endian fields of 25 bits
after the work word. Reindex all 159 remaining words, including the
63 unused bits. This is a bijection of finite spaces. No distribution
on the emitted words is inferred from the bit layout.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal.Packing
open RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Words)
open scoped Classical

abbrev Word := Fin (2^32)
abbrev Input := Fin 159 → Word
abbrev Query := Fin (2^25)
abbrev Fields := Fin 201 → Query
abbrev Buffer := Fin ((2^32)^159)

def words (w : Input) : Words := List.ofFn fun i => BitVec.ofFin (w i)

theorem length (w : Input) : (words w).length = 159 := List.length_ofFn

theorem digit {m n : Nat} (x : Fin (m^n)) (i : Fin n) :
    (finFunctionFinEquiv.symm x i).val = x.val / m^i.val % m := rfl

def split : Buffer ≃ Fin (2^63) × Fields :=
  (finProdFinEquiv (m := 2^63) (n := (2^25)^201)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)

def unpack : Input ≃ Fin (2^63) × Fields := finFunctionFinEquiv.trans split

theorem extract (x r : Nat) (hr : r < 32) :
    (x % (2^32 * 2^32)) / 2^r % 2^25 = x / 2^r % 2^25 := by
  have dvd : 2^r * 2^25 ∣ (2^32 * 2^32 : Nat) := by
    rw [← pow_add,← pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self]

private theorem combine (m i x : Nat) :
    x / m^i % m + (x / m^(i+1) % m) * m = x / m^i % (m*m) := by
  rw [Nat.mod_mul (x := x / m^i) (a := m) (b := m),
    Nat.div_div_eq_div_mul,← pow_succ,Nat.mul_comm _ m]

private theorem at_word (w : Input) (i : Nat) (h : i < 159) :
    ((words w)[i]?.getD 0).toNat = (w ⟨i,h⟩).val := by
  have hit : i < (words w).length := (length w).symm ▸ h
  rw [List.getElem?_eq_getElem hit]
  simp only [words,List.getElem_ofFn,Option.getD_some]
  rfl

theorem window (x : Buffer) (i : Nat) (hi : i+1 < 159) :
    let ws := words (finFunctionFinEquiv.symm x)
    (ws[i]?.getD 0).toNat + (ws[i+1]?.getD 0).toNat * 2^32 =
      x.val / (2^32)^i % (2^32 * 2^32) := by
  intro ws
  rw [at_word _ i (Nat.lt_of_succ_lt hi),at_word _ (i+1) hi]
  exact combine (2^32) i x.val

theorem packed_field (x : Buffer) (j : Fin 201) :
    ((split x).2 j).val = x.val / 2^(j.val * 25) % 2^25 := by
  change (x.val % ((2^25)^201)) / (2^25)^j.val % 2^25 = _
  have dvd : (2^25)^j.val * 2^25 ∣ ((2^25)^201 : Nat) := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow _ j.isLt
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self,← pow_mul (2:Nat) 25 j.val,Nat.mul_comm 25 j.val]

theorem address (w : Input) (j : Fin 201) :
    bitsAt (words w) j.val = ((unpack w).2 j).val := by
  let x : Buffer := finFunctionFinEquiv w
  have h : offset j.val + 1 < 159 := by
    change j.val * 25 / 32 + 1 < 159
    omega
  have pair := window x (offset j.val) h
  simp only [x,Equiv.symm_apply_apply] at pair
  change _ = ((split x).2 j).val
  rw [packed_field,bitsAt]
  rw [pair,show cfg.width = 25 by rfl,extract _ (startBit j.val % 32) (Nat.mod_lt _ (by decide)),Nat.div_div_eq_div_mul,
    ← pow_mul (2:Nat) 32 (offset j.val),← pow_add (2:Nat) (32 * offset j.val)]
  have pos : 32 * offset j.val + startBit j.val % 32 = j.val * 25 := by
    change 32 * (j.val * 25 / 32) + j.val * 25 % 32 = j.val * 25
    omega
  rw [pos]

#print axioms length
#print axioms digit
#print axioms split
#print axioms unpack
#print axioms extract
#print axioms window
#print axioms packed_field
#print axioms address
end Ledger.NativeAdaptiveOracle.WhirLocal.Packing
end
