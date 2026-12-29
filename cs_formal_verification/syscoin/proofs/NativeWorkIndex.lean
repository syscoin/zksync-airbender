import NativeWorkSchedule

/-!
Invert the CPU chunk schedule. The capture check can decide recheck
membership in constant time without materializing the issued nonces.
-/
set_option autoImplicit false
namespace Ledger.NativeWorkSchedule

def owner (workers n : Nat) := n / 65536 % workers
def offset (workers n : Nat) := n / 65536 / workers * 65536 + n % 65536

theorem reconstruct {workers : Nat} (pos : 0 < workers) (n : Nat) :
    owner workers n < workers ∧ nonce workers (owner workers n) (offset workers n) = n := by
  refine ⟨Nat.mod_lt _ pos,?_⟩
  have chunk : owner workers n + n / 65536 / workers * workers = n / 65536 := by
    rw [owner,Nat.mul_comm,Nat.mod_add_div]
  have low := Nat.mod_lt n (by decide : 0 < 65536)
  unfold nonce offset
  rw [show (n / 65536 / workers * 65536 + n % 65536) / 65536 =
      n / 65536 / workers by omega,chunk]
  omega

theorem position_bound (workers n : Nat) :
    offset workers n ≤ n := by
  have := Nat.div_le_self (n / 65536) workers
  unfold offset
  omega

def issued (ns : List Nat) (n : Nat) : Bool :=
  if hw : owner ns.length n < ns.length then
    decide (offset ns.length n < ns[owner ns.length n])
  else false

theorem issued_iff (ns : List Nat) (n : Nat) :
    issued ns n = true ↔ n ∈ candidates ns := by
  rw [mem_candidates]
  by_cases pos : 0 < ns.length
  · obtain ⟨hw,eq⟩ := reconstruct pos n
    simp only [issued,dite_eq_left hw,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨_,hw,_,h,eq⟩
    · rintro ⟨w,hw',i,small,hit⟩
      obtain ⟨same,index⟩ := nonce_injective hw hw' (eq.trans hit.symm)
      subst w
      subst i
      exact small
  · have empty : ns = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty,issued]

theorem rechecks_iff (ns checks : List Nat) :
    checks.all (issued ns) = true ↔ ∀ i ∈ checks, i ∈ candidates ns := by
  simp only [List.all_eq_true,issued_iff]

theorem sample_positions :
    issued [325057,291296] 587200 = true ∧ issued [325057,291296] 618975 = true ∧
    issued [325057,291296] 587201 = false ∧ issued [325057,291296] 618976 = false ∧
    issued [0,291296] 587200 = false ∧ issued [] 0 = false := by decide +kernel

#print axioms reconstruct
#print axioms position_bound
#print axioms issued_iff
#print axioms rechecks_iff
#print axioms sample_positions
end Ledger.NativeWorkSchedule
