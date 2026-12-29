import NativeWorkReceipt

/-!
Count positions in the two permutation products of one standard FF09
program. Both sides must be emitted from the same component inventory.
The witness concerns the trace of the tested job, including discarded
work. The final receipt by itself supplies no such witness.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset NativeSampler

namespace Positions

structure Component where
  kind : Kind
  attached : Bool

/-- The execution and delegation loops count four factors per machine
cycle or one delegation factor plus one for each RAM access set. The
standalone initialization circuit contributes only windows. -/
def factors : Kind → Nat × Nat
  | .add_sub_lui_auipc_mop | .jump_branch_slt | .shift_binop
  | .mem_word_only | .mem_subword_only | .unified_reduced_machine => (2^24, 4)
  | .unsigned_mul_div => (2^23, 4)
  | .inits_and_teardowns => (2^24, 0)
  | .blake2_with_extended_control => (2^20, 1 + 43)
  | .bigint_with_extended_control => (2^22, 1 + 19)
  | .keccak_special5 | .keccak_column_parity => (2^22, 1 + 14)
  | .keccak_theta_rho => (2^22, 1 + 16)
  | .keccak_chi5 => (2^22, 1 + 12)
  | .sha256_group4 => (2^20, 1 + 27)
  | .blake2_g_function => (2^22, 1 + 9)

/-- Only the trailing Unified instances contribute their inline pair.
Every standalone instance contributes all eight windows. -/
def windows (c : Component) : Nat :=
  match c.kind with
  | .inits_and_teardowns => 8
  | .unified_reduced_machine => if c.attached then 2 else 0
  | _ => 0

def ordinary (k : Kind) := (factors k).1 * (factors k).2

theorem component_limit (c : Component) :
    ordinary c.kind + windows c * 2^24 ≤ 2^27 := by
  obtain ⟨k,b⟩ := c
  cases k <;> cases b <;> decide +kernel

variable {m : Nat}

abbrev Window (cs : Fin m → Component) := Σ i, Fin (windows (cs i))

/-- A cycle and factor, a word inside a window, or a boundary register
or program counter. Distinct occurrences survive repeated row values. -/
abbrev Source (cs : Fin m → Component) :=
  ((Σ i, Fin (factors (cs i).kind).1 × Fin (factors (cs i).kind).2) ⊕
    (Window cs × Fin (2^24))) ⊕ (Fin 32 ⊕ Unit)

def Emits {α : Type} (cs : Fin m → Component) (xs : Multiset α) : Prop :=
  ∃ (used : Finset (Source cs)) (emit : Source cs → α), xs = used.val.map emit

def Both (cs : Fin m → Component) (t : Memory.Trace) : Prop :=
  Emits cs t.reads ∧ Emits cs t.writes

theorem emitted {α : Type} {cs : Fin m → Component} {xs : Multiset α} (h : Emits cs xs) :
    xs.card ≤ Fintype.card (Source cs) := by
  obtain ⟨used,emit,rfl⟩ := h
  rw [Multiset.card_map,card_val]
  exact card_le_univ used

theorem source_count (cs : Fin m → Component) :
    Fintype.card (Source cs) = (∑ i, ordinary (cs i).kind) +
      Fintype.card (Window cs) * 2^24 + 33 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_sum]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,ordinary]

theorem both_count {cs : Fin m → Component} {t : Memory.Trace} (h : Both cs t) :
    rows t ≤ (∑ i, ordinary (cs i).kind) + Fintype.card (Window cs) * 2^24 + 33 :=
  (max_le (emitted h.1) (emitted h.2)).trans_eq (source_count cs)

/-- The unrolled recursion machine uses four families and standalone
initialization. The bridge and later machines use Unified instead.
Their only permitted delegation is the full BLAKE2s circuit. -/
def recursive : Kind → Bool
  | .add_sub_lui_auipc_mop | .jump_branch_slt | .shift_binop | .mem_word_only
  | .inits_and_teardowns | .unified_reduced_machine | .blake2_with_extended_control => true
  | _ => false

theorem recursive_limit (k : Kind) (h : recursive k = true) : ordinary k ≤ 2^26 := by
  cases k <;> first | exact absurd h (by decide) | decide +kernel

end Positions
open Positions

def Geometry (t : Memory.Trace) (n : Nat) : Prop :=
  ∃ (m : Nat) (cs : Fin m → Component), m ≤ n ∧ Both cs t

theorem geometry_limit (t : Memory.Trace) (n : Nat) (g : Geometry t n) :
    rows t ≤ n * 2^27 + 33 := by
  obtain ⟨m,cs,hm,h⟩ := g
  refine (both_count h).trans (Nat.add_le_add_right ?_ _)
  unfold Window
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_mul,← sum_add_distrib]
  refine (sum_le_sum fun i _ => component_limit (cs i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hm

/-- Distinct initialization windows have distinct indices in the
2^30-word address space. This includes standalone and attached windows. -/
def RecursiveGeometry (t : Memory.Trace) (n : Nat) : Prop :=
  ∃ (m : Nat) (cs : Fin m → Component), m ≤ n ∧ Both cs t ∧
    (∀ i, recursive (cs i).kind = true) ∧
    ∃ index : Window cs → Fin 64, Function.Injective index

theorem recursive_geometry_limit (t : Memory.Trace) (n : Nat) (g : RecursiveGeometry t n) :
    rows t ≤ recursionRows n := by
  obtain ⟨m,cs,hm,h,allowed,index,unique⟩ := g
  have count := Fintype.card_le_of_injective index unique
  rw [Fintype.card_fin] at count
  have reg := sum_le_sum (s := univ) fun i _ => recursive_limit (cs i).kind (allowed i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at reg
  exact (both_count h).trans (Nat.add_le_add_right (Nat.add_le_add
    (reg.trans (Nat.mul_le_mul_right _ hm)) (Nat.mul_le_mul_right (2^24) count)) 33)

#print axioms Positions.component_limit
#print axioms Positions.emitted
#print axioms Positions.source_count
#print axioms Positions.both_count
#print axioms Positions.recursive_limit
#print axioms geometry_limit
#print axioms recursive_geometry_limit
end Ledger.NativeAdaptiveOracle.WorkStops
end
