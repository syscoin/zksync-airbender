import NativeAdaptiveOracle
import NativeReceiptMachine

/-!
The finite adaptive vector oracle feeds the modeled direct adapter.
Derive the exact correspondence loss on tables. Hash reduction, carrier
provenance and application semantics remain open.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Adapter
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle QueryOracle.History FreshTrials Finset
open scoped Classical
attribute [local irreducible] draws hits

variable {J K M : Type} [DecidableEq J] [Fintype J]
    {space : Finset M} {v : Release} {key : Boundary.Hash} {bits : Nat}

abbrev Reader := NC4.Sidecar.Word → NC4.Sidecar.Word

def actual (ask : Strategy J (Reply M)) (q : Nat)
    (finish : Past J (Reply M) → Input K) (f : J → Answer space) :=
  finish (Procedure.terminal ask (fun i => (f i).val) q [])

def ideal (ask : Strategy J (Reply M)) (finish : Past J (Reply M) → Input K)
    (h : List (Reply M)) := finish (transcript ask h)

def discrepancy (v : Release) (key : Boundary.Hash) (bits : Nat) (fallback : Reader)
    (x : Input K) (runs : Digest → Prop) : Prop :=
  hit v key x ∧ (¬ carrier v key bits fallback x ∨
    (v.valid (trial v x).claim ∧ ¬ runs (trial v x).claim))

theorem diagonal (fallback : Reader) (x : Input K) (runs : Digest → Prop) :
    ¬ aligned v key bits fallback x x runs ↔ discrepancy v key bits fallback x runs := by
  unfold aligned discrepancy
  by_cases yes : hit v key x
  · simp only [yes,true_implies, true_and]
    tauto
  · simp [yes]

variable (ask : Strategy J (Reply M)) (q : Nat)
    (finish : Past J (Reply M) → Input K)
    (executes : (J → Answer space) → Digest → Prop)

theorem exact_loss (fallback : Reader) (p : Profile v key bits)
    (live : (draws space).Nonempty) :
    let j := pairing (route ask) q live
    let impl := fun f => outcome v key (actual ask q finish f) (executes f)
    let o := fun h => trial v (ideal ask finish h)
    (gaps j v impl o).card * (tables J space).card =
      ((tables J space).filter fun f =>
        discrepancy v key bits fallback (actual ask q finish f) (executes f)).card * j.pool.card := by
  let j := pairing (route ask) q live
  dsimp only
  rw [gaps_eq fallback _ p (actual ask q finish) executes (ideal ask finish)]
  let loss := fun f => discrepancy v key bits fallback (actual ask q finish f) (executes f)
  refine Eq.trans ?_ (j.left loss)
  have same (w : (J → Answer space) × Pads (Answer space) q) :
      ideal ask finish (j.tape w) = actual ask q finish (j.implementation w) :=
    congrArg finish (from_table ask q live w)
  congr 2
  ext w
  unfold j at same
  simp only [mem_filter,same,diagonal,loss]
  rfl

theorem wrong_iff (p : Profile v key bits) (x : Input K) (runs : Digest → Prop) :
    wrong v (outcome v key x runs) ↔ hit v key x ∧ ¬ runs (trial v x).claim := by
  by_cases ok : hit v key x
  · simp [wrong,outcome,ok,p.keyEq]
  · simp [wrong,outcome,ok]

/-- Charge an adapter success missing its own checked carrier, or a gap
between statement validity and actual execution, in the same finite table
experiment as the conclusion. No external choice of pairing is needed. -/
theorem table_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (allowance : Accepted c s ls out seen)
    (fallback : Reader) (p : Profile v key bits)
    (live : (draws space).Nonempty) (tests : J → Action space)
    (extra : List (Reply M) → Bool) {l m r d : Nat}
    (covered : Covered (billed ask tests) q [] (slots (components ls) ls.length) l m)
    (localBound : NativeAttempts.count (draws space)
      (algebra v (fun h => trial v (ideal ask finish h)) extra (billed ask tests)) q [] * 2^209 ≤
      ((components ls).map other).sum * (draws space).card ^ q)
    (outside : NativeAttempts.count (draws space)
      (residual v (fun h => trial v (ideal ask finish h)) extra) q [] * 2^209 ≤
      r * (draws space).card ^ q)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes f)).card * 2^209 ≤
      d * (tables J space).card)
    (room : extraCost l m + r + d ≤ remaining) :
    0 < (tables J space).card ∧
    ((tables J space).filter fun f => hit v key (actual ask q finish f) ∧
      ¬ executes f (trial v (actual ask q finish f)).claim).card * 2^140 ≤ (tables J space).card := by
  let j := pairing (route ask) q live
  let impl := fun f => outcome v key (actual ask q finish f) (executes f)
  let o := fun h => trial v (ideal ask finish h)
  have loss : (gaps j v impl o).card * 2^209 ≤ d * j.pool.card := by
    have eq : (gaps j v impl o).card * (tables J space).card =
        ((tables J space).filter fun f =>
          discrepancy v key bits fallback (actual ask q finish f) (executes f)).card * j.pool.card :=
      exact_loss ask q finish executes fallback p live
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (have_table J live))
    rw [Nat.mul_right_comm,eq,Nat.mul_right_comm _ j.pool.card,Nat.mul_right_comm d]
    exact Nat.mul_le_mul_right _ transport
  have bound := ff09_140 allowance j v impl o extra (billed ask tests)
    (have_table J live) live covered localBound outside loss room
  simpa only [impl,wrong_iff p] using bound

#print axioms diagonal
#print axioms exact_loss
#print axioms wrong_iff
#print axioms table_140
end Ledger.NativeAdaptiveOracle.Adapter
end
