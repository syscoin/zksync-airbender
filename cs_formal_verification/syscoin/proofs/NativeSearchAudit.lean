import NativeSearchMeter
import NativeStreamAudit

/-!
SYSCOIN. The meter bounds only funded prefixes. Compare with the unrestricted
q-call strategy on the same shared table and padding. Any wrong acceptance
outside the meter must be accounted for separately, on the original experiment.
A quota on a local prover cannot establish this premise for general strategies.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle FreshTrials Finset Adapter Audit Search
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space Fintype.card NativeSampler.limit

variable {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)

def unfunded (start : Bank) (bad : Log J → Prop) (h : Log J) : Prop :=
  balance test start h = none ∧ bad h

theorem split_runs (start : Bank) (e : Nat) (bad : Log J → Prop) :
    (sharedBad req (modeOf ∘ test) ask q e bad).card ≤
      (sharedBad req (modeOf ∘ test) (guarded test start ask) q e bad).card +
      (sharedBad req (modeOf ∘ test) ask q e (unfunded test start bad)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  let m := modeOf ∘ test
  let h := run req m ask q w.1 w.2
  have yes : bad h := (mem_filter.mp hw).2
  apply mem_union.mpr
  cases b : balance test start h with
  | none => exact .inr (mem_filter.mpr ⟨mem_univ _,b,yes⟩)
  | some t =>
    left
    apply mem_filter.mpr
    have eq : run req m (guarded test start ask) q w.1 w.2 = h := by
      apply same
      exact Option.isSome_iff_exists.mpr ⟨_,b⟩
    exact ⟨mem_univ _,eq.symm ▸ yes⟩

variable (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)

def account (ls : List Layer) (l m : Nat) : Bank :=
  ⟨slots (components ls) ls.length,l,m⟩

def limited (ls : List Layer) (l m : Nat) :=
  guarded test (account ls l m) ask

/-- The vector event bounds concern the stopped strategy. The overflow
event and conclusion concern the original, possibly over-budget strategy.
The guard never consults the candidate answer before charging for it. -/
theorem metered_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (witness : Accepted c s ls out seen)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {l m r d u : Nat}
    (localBound : ((tables J space).filter
      (pending (limited ask test ls l m) q test finish v extra)).card * 2^209 ≤
      ((components ls).map other).sum * (tables J space).card)
    (outside : ((tables J space).filter
      (rest (limited ask test ls l m) q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual (limited ask test ls l m) q finish f)
        (executes (calls (limited ask test ls l m) q f))).card * 2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (overflow : (sharedBad req (modeOf ∘ test) ask q e
      (unfunded test (account ls l m) fun h =>
        hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim)).card * 2^209 ≤
        u * Fintype.card (Joint J e))
    (room : extraCost l m + r + d + overlapUnits q + u ≤ remaining) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  have ok := Search.coverage test (account ls l m) ask q
  obtain ⟨pos,cost,fit,bound⟩ := shared_units req (limited ask test ls l m) q test finish
    executes v extra witness fallback p live (l := l) (m := m) ok localBound outside
    transport e unique room
  refine ⟨pos,to_140 ?_ fit⟩
  let fail := fun h => hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim
  have both := Nat.mul_le_mul_right (2^209) (split_runs req ask q test (account ls l m) e fail)
  rw [Nat.add_mul] at both
  rw [Nat.add_mul]
  exact both.trans (Nat.add_le_add bound overflow)

/-- One unit for overlap, no other residual cost. Each row spends the entire
remaining allowance on ONE retry class. These are accounting limits only. -/
theorem retry_limits :
    extraCost 5662 0 + 1 ≤ remaining ∧ remaining < extraCost 5663 0 + 1 ∧
    extraCost 0 179497 + 1 ≤ remaining ∧ remaining < extraCost 0 179498 + 1 ∧
    remaining < extraCost 0 (2^19 - 1) := by decide +kernel

#print axioms split_runs
#print axioms metered_140
#print axioms retry_limits
end Ledger.NativeAdaptiveOracle.Blocks
end
