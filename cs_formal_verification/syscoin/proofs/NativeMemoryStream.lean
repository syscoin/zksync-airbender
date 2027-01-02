import NativeTableAudit
import NativeStatementSampler

/-!
SYSCOIN. Specialize the charged memory action to the executable ten-round
BLAKE2s model. Check the 19-bit work word and all seven Ext6 columns of
the supplied header against the six chained digests. No claim about the
distribution of that chain, its query history or the source of the seed.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
noncomputable section
namespace Ledger.NativeMemoryStream
open NC4.Sidecar (Word Words)
open RetainedEpilogue.Unified (Seed)
open RetainedEpilogue.Unified.Statement
open NativeSampler NativeSampler.Memory
open Syscoin.BabyBear6.E39610A6
open NativeMemoryTrials FreshTrials Finset
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit support LookupWork.all space

def batch (s : Seed) (lo hi : Word) : Batch :=
  fun i => result s lo hi i.val

theorem batch_eq (s : Seed) (lo hi : Word) :
    batch s lo hi = fun i : Fin 6 =>
      DrawLayout.stream RetainedEpilogue.Unified.Statement.hash (digest s) (nonce lo hi) i.val := rfl

theorem digest_at (s : Seed) (lo hi : Word) (i : Fin 6) :
    batch s lo hi i = digest (advance (workSeed s lo hi) i.val) :=
  concrete s lo hi i.val

def reply (left : Nat × LookupWork.Pair) (s : Seed) (lo hi : Word) :
    Reply NativeMemoryTrials.Draw := (left,(view (batch s lo hi)).1)

variable {left : Nat × LookupWork.Pair} {s : Seed} {lo hi : Word} {hdr : Words}

theorem live (ok : left ∈ LookupWork.all) :
    reply left s lo hi ∈ draws space := by
  rw [draws,mem_product,mem_product,mem_range,space]
  exact ⟨ok,((batch s lo hi) 0 0).isLt,mem_univ _⟩

theorem work (left : Nat × LookupWork.Pair) (h : challengeOK hdr s lo hi) :
    (reply left s lo hi).2.1 ≤ (limit - 1) >>> 19 :=
  (DrawLayout.memory_gate (result s lo hi)).mpr (accepted_work h)

/-- All used positions precede the wrap in the periodic projection. -/
theorem sampled (s : Seed) (lo hi : Word) (j : Fin 7) :
    DrawLayout.sample (extend (batch s lo hi)) j.val =
      DrawLayout.sample (result s lo hi) j.val := by
  funext i
  simp only [DrawLayout.sample,DrawLayout.position,extend,batch]
  rw [Nat.mod_eq_of_lt (by omega : (1 + j.val * 6 + i.val) / 8 < 6)]

def header (hdr : Words) : Challenges L :=
  (fun i => Native.point (stored hdr i.castSucc), Native.point (stored hdr 6))

def decode (d : NativeMemoryTrials.Draw) : Challenges L :=
  (fun i => value Native.encoding (d.1 i),value Native.encoding d.2)

theorem columns (left : Nat × LookupWork.Pair) (h : challengeOK hdr s lo hi) :
    header hdr = decode (reply left s lo hi).2.2 := by
  have get (j : Fin 7) : Native.point (stored hdr j) =
      value Native.encoding (DrawLayout.sample (extend (batch s lo hi)) j.val) := by
    rw [sampled]
    exact (tower h j).2
  exact Prod.ext (funext fun i => get i.castSucc) (get 6)

theorem product_eq (left : Nat × LookupWork.Pair) (h : challengeOK hdr s lo hi) (xs : Rows L) :
    accumulated id (header hdr) xs =
      accumulated (value Native.encoding) (reply left s lo hi).2.2 xs := by
  rw [columns left h]
  rfl

def equalProducts (hdr : Words) (t : Trace) : Prop :=
  accumulated id (header hdr) t.reads = accumulated id (header hdr) t.writes

theorem agrees_iff (left : Nat × LookupWork.Pair) (t : Trace) (h : challengeOK hdr s lo hi) :
    NativeMemoryTrials.agrees t (reply left s lo hi).2.2 ↔ equalProducts hdr t := by
  rw [equalProducts,product_eq left h,product_eq left h,NativeMemoryTrials.agrees]

/-- A passing header and product test on unequal rows land in exactly the
exception charged for this action, whatever the unused lookup padding. -/
theorem charged (ok : left ∈ LookupWork.all) (t : Trace) (h : challengeOK hdr s lo hi) :
    reply left s lo hi ∈ hits (action t).choice ↔
      t.reads ≠ t.writes ∧ equalProducts hdr t := by
  rw [hit_iff _ _ (live ok),and_iff_right (work left h),agrees_iff left t h]

/-- The same criterion on the six digests alone, without padding the
reply with unused lookup coordinates. -/
theorem paid_iff (t : Trace) (h : challengeOK hdr s lo hi) :
    batch s lo hi ∈ paid t ↔ t.reads ≠ t.writes ∧ equalProducts hdr t := by
  have ok := DrawLayout.lookup_trial (result s lo hi)
  exact (projected_hit t (batch s lo hi) ok).symm.trans (charged ok t h)

open Syscoin.DelegationCoverage in
theorem coverage {t : NativeSampler.Memory.Trace} {logical : Syscoin.DelegationCoverage.Trace}
    (ports : Ports t logical) (ok : left ∈ LookupWork.all) (h : challengeOK hdr s lo hi)
    (eq : equalProducts hdr t) (clean : reply left s lo hi ∉ hits (action t).choice) :
    (calls logical.machine).Perm (events logical.workers) ∧
    (logical.machine.Pairwise (fun a b => a.cycle ≠ b.cycle) →
      ∀ c ∈ logical.machine, ((events logical.workers).map Request.time).count (c.start + 1) = 1) := by
  have valid := ports.valid (Classical.byContradiction fun ne =>
    clean ((charged ok t h).mpr ⟨ne,eq⟩))
  exact ⟨Syscoin.DelegationCoverage.coverage valid,exactly_once valid⟩

/-- Apply the table audit directly to any recorded visit, including a
repeated key. Matching requires the same memory test and actual draw. -/
theorem recorded {J : Type} {test : J → NativeAttempts.Action space}
    {past : List (J × Reply NativeMemoryTrials.Draw)} {key : J} {t : Trace}
    (checked : NativeAdaptiveOracle.Audit.checkedRows test past)
    (mem : (key,reply left s lo hi) ∈ past) (chosen : test key = action t)
    (h : challengeOK hdr s lo hi) (eq : equalProducts hdr t) :
    t.reads = t.writes :=
  (checked _ mem).2 t chosen (work left h) ((agrees_iff left t h).mpr eq)

#print axioms batch_eq
#print axioms digest_at
#print axioms live
#print axioms work
#print axioms sampled
#print axioms columns
#print axioms product_eq
#print axioms agrees_iff
#print axioms charged
#print axioms paid_iff
#print axioms coverage
#print axioms recorded
end Ledger.NativeMemoryStream
end
