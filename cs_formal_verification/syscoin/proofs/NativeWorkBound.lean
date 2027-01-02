import NativeWorkTraffic
import NativeWorkOverlap

/-!
Use the peak and mean distinct-key counts for the overlap term. The
fuel in the conclusion can be chosen by CPU.common_fuel. Its numerical
value does not enter the ledger, even for repeated verification calls.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle FreshTrials Finset Adapter Audit
open NativeMemoryTrials (Draw space)
open WorkStops.CPU
open scoped Classical
attribute [local irreducible] draws hits space Fintype.card NativeSampler.limit

def cpuOverlap (width lookups programs : Nat) :=
  (meanLimit width lookups programs * (5 * (5 * distinctLimit lookups programs + 4)) +
    (2^47 - 1)) / 2^47

variable {J K : Type} [Fintype J] (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space) (trace : J → NativeSampler.Memory.Trace)
    {width lookups components programs : Nat}

theorem cpu_rounded (hist : Histories test trace req ask q width lookups components programs)
    (e : Nat) (unique : Function.Injective req) :
    (overlap req (modeOf ∘ test) ask q e).card * 2^209 ≤
      cpuOverlap width lookups programs * Fintype.card (J → Raw) := by
  have bound := mean_overlap req (modeOf ∘ test) ask q e unique
    (fun f => (history_counts test trace f req ask q (hist f)).1)
    (mean_keys test trace req ask q hist)
  have round : meanLimit width lookups programs * (5 * (5 * distinctLimit lookups programs + 4))
      ≤ cpuOverlap width lookups programs * 2^47 := by
    unfold cpuOverlap
    omega
  have h := bound.trans (Nat.mul_le_mul_right _ round)
  rw [show 256 = 209 + 47 by rfl,Nat.pow_add,← Nat.mul_assoc,
    Nat.mul_right_comm (cpuOverlap width lookups programs)] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

/-- All tables, including rejected histories, use the same limits on
the launches, the total component inventory and the worker width. The
local fault, residual and implementation bounds remain separate inputs. -/
theorem cpu_units
    (hist : Histories test trace req ask q width lookups components programs)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {a r d : Nat}
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^209 ≤
        (WorkStops.CPU.allowance width lookups components programs + a + r + d +
        cpuOverlap width lookups programs) * Fintype.card (Joint J e) :=
  from_charges_units req ask q test finish executes v extra fallback p
    (WorkStops.CPU.unchecked test trace req ask q hist) localBound outside transport e
    (cpu_rounded req ask q test trace hist e unique)

theorem cpu_140
    (hist : Histories test trace req ask q width lookups components programs)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {a r d : Nat}
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : WorkStops.CPU.allowance width lookups components programs + a + r + d +
      cpuOverlap width lookups programs ≤ target) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  obtain ⟨pos,priced⟩ := cpu_units req ask q test trace hist finish executes v extra fallback p
    localBound outside transport e unique
  exact ⟨pos,to_140 priced room⟩

/-- The example reserves a place for every worker in every memory
launch. The final addend is available for residual and transport costs. -/
theorem cpu_example :
    meanLimit workers 54 5 = 531628032 ∧
    distinctLimit 54 5 = 59 * 2^64 ∧
    cpuOverlap workers 54 5 = 102780285380198401 ∧
    WorkStops.CPU.allowance workers 54 54 5 + 54 * localPrice + cpuOverlap workers 54 5 +
      30084127145704030207 = target ∧
    WorkStops.CPU.allowance 1 54 54 5 + 54 * localPrice + cpuOverlap 1 54 5 +
      559276911973744771071 = target := by decide +kernel

#print axioms cpu_rounded
#print axioms cpu_units
#print axioms cpu_140
#print axioms cpu_example
end Ledger.NativeAdaptiveOracle.Blocks
end
