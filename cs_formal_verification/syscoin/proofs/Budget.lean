import NC1
import BudgetInputs
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-!
The unit is 2⁻²⁰⁹. Each term supplied as b bits costs 2^(209-b) units.
The modeled field mass is 729/2^192. The shared term is paid per program.
All bounds below are exact integer comparisons. They make no claim about
whether the Row assumptions apply to the implementation or real protocol.
-/
namespace Ledger

def target : Nat := 2 ^ (209 - 140)
def program : Nat := 729 * (2 ^ 40 + 2 ^ 30 + 33)
def whir (floors : List Nat) := (floors.map (fun b => 2 ^ (209 - b))).sum
def cost (m : Mode) (k : Kind) : Nat :=
  let r := table m k
  whir r.floors + 729 * (r.layer * 2 ^ 17 + r.lookup * 2 ^ (17 - r.work))

def valid (r : Row) : Bool :=
  !r.floors.isEmpty && r.floors.all (fun n => 152 ≤ n && n ≤ 209) &&
    r.work ≤ 17 && (r.lookup != 0 || r.work == 0)

theorem inputs_in_range (m : Mode) (k : Kind) : valid (table m k) = true := by
  cases m <;> cases k <;> decide +kernel

theorem whir_single_exact (b : Nat) (h : b ≤ 209) : 2 ^ (209 - b) * 2 ^ b = (2:Nat) ^ 209 := by
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

theorem component_scale (r : Row) (h : r.work ≤ 17) :
    (729 * (r.layer * 2 ^ 17 + r.lookup * 2 ^ (17 - r.work))) * 2 ^ r.work =
      729 * ((r.layer * 2 ^ r.work + r.lookup) * 2 ^ 17) := by
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc r.lookup, ← Nat.pow_add,
    Nat.sub_add_cancel h, Nat.add_mul, Nat.mul_right_comm r.layer]

theorem shared_scale : program * 2 ^ 19 =
    4 * 729 * (2 ^ 40 + 2 ^ 30 + 33) * 2 ^ 17 := by decide +kernel

def worst : Mode → Kind
  | .baseline => .sha256_group4
  | .ff09 => .add_sub_lui_auipc_mop

def peak (m : Mode) := cost m (worst m)

theorem all_rows_bounded (m : Mode) (k : Kind) : cost m k ≤ peak m := by
  cases m <;> cases k <;> decide +kernel

def charge (m : Mode) (ks : List Kind) (p : Nat) :=
  (ks.map (cost m)).sum + p * program

def envelope (m : Mode) (n p : Nat) := n * peak m + p * program

theorem ledger_bound (m : Mode) (ks : List Kind) {n p cap : Nat}
    (hn : ks.length ≤ n) (hp : p ≤ cap) : charge m ks p ≤ envelope m n cap := by
  have h : (ks.map (cost m)).sum ≤ ks.length * peak m := by
    clear hn
    induction ks with
    | nil => simp
    | cons k rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (all_rows_bounded m k)
  exact Nat.add_le_add (Nat.le_trans h (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hp)

def subtotal := envelope .ff09 4095 10
def remaining := target - subtotal

theorem precise_units :
    target = 590295810358705651712 ∧
    subtotal = 446280248749810232250 ∧
    remaining = 144015561608895419462 ∧
    envelope .baseline 1024 10 = 2125579067721332796346 := by decide +kernel

theorem comparison :
    3 * target < envelope .baseline 1024 10 ∧
    1000 * subtotal < 757 * target ∧
    243 * target < 1000 * remaining ∧ subtotal + remaining = target := by decide +kernel

/-- No independence assumption. The list must cover each charged occurrence,
including repeats. Other error terms must be bounded separately. -/
theorem within_budget {ks : List Kind} {p extra : Nat}
    (hn : ks.length ≤ 4095) (hp : p ≤ 10) (hx : extra ≤ remaining) :
    charge .ff09 ks p + extra ≤ target := by
  exact Nat.le_trans (Nat.add_le_add (ledger_bound .ff09 ks hn hp) hx)
    (Nat.le_of_eq comparison.2.2.2)

/-- The bridge between models is explicit: each unit counted by the abstract
NC1 meter is assigned exactly one family from the cost table. -/
theorem metered_run {layers : List (List Nat)} {wire : NC1.Regs} {ks : List Kind}
    (run : NC1.Run layers wire) (cover : ks.length = layers.flatten.sum) :
    charge .ff09 ks layers.length ≤ subtotal := by
  exact ledger_bound .ff09 ks (cover ▸ run.limits.2.1) run.limits.2.2

theorem conditional_bound {layers : List (List Nat)} {wire : NC1.Regs}
    {ks : List Kind} {extra total : Nat} (run : NC1.Run layers wire)
    (cover : ks.length = layers.flatten.sum)
    (bound : total ≤ charge .ff09 ks layers.length + extra)
    (additional : extra ≤ remaining) : total ≤ target := by
  exact Nat.le_trans bound (within_budget (cover ▸ run.limits.2.1) run.limits.2.2 additional)

#print axioms inputs_in_range
#print axioms whir_single_exact
#print axioms component_scale
#print axioms shared_scale
#print axioms all_rows_bounded
#print axioms precise_units
#print axioms comparison
#print axioms metered_run
#print axioms conditional_bound

end Ledger
