import NativeWorkEventWire
import NativeWorkHashRead

/-!
Verify the reported successes of the one-worker pow_chain regression.
The prefix is synthetic. The last 68 checks come from the historical
fixture. Neither part certifies the origins of a deployed receipt.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.CombinedWork
open Observed
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open EventWire.Combined (events winners)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash

abbrev Choice := Words × UInt64 × Nat

def reported : Event → Choice
  | .verification seed n bits | .search seed bits _ _ n => (seed,n,bits)

def succeeds (c : Choice) : Bool :=
  let n := c.2.1.toNat
  let words := c.1 ++ [BitVec.ofNat 32 n,BitVec.ofNat 32 (n / 2^32)]
  decide (c.1.length = 8 ∧ c.2.2 ≤ 32) &&
    HashRead.passes (Blake.hashes.hash words 0) c.2.2

def jobs : List Choice :=
  (StartWire.Joined2.rows.zip winners).map fun (r,n) => (r.seed,n,r.bits)

/-- Each search finalization precedes its report. The final verifier
checks the shared memory work last, after the other 67 calls. -/
theorem order :
    events.map reported =
      jobs.flatMap (fun c => [c,c]) ++ jobs.drop 57 ++ (jobs.drop 56).take 1 := by
  decide +kernel

-- Limit the number of ten-round evaluations in each kernel check.
private theorem batch0 : ((jobs.drop 0).take 6).all succeeds = true := by decide +kernel
private theorem batch6 : ((jobs.drop 6).take 6).all succeeds = true := by decide +kernel
private theorem batch12 : ((jobs.drop 12).take 6).all succeeds = true := by decide +kernel
private theorem batch18 : ((jobs.drop 18).take 6).all succeeds = true := by decide +kernel
private theorem batch24 : ((jobs.drop 24).take 6).all succeeds = true := by decide +kernel
private theorem batch30 : ((jobs.drop 30).take 6).all succeeds = true := by decide +kernel
private theorem batch36 : ((jobs.drop 36).take 6).all succeeds = true := by decide +kernel
private theorem batch42 : ((jobs.drop 42).take 6).all succeeds = true := by decide +kernel
private theorem batch48 : ((jobs.drop 48).take 6).all succeeds = true := by decide +kernel
private theorem batch54 : ((jobs.drop 54).take 6).all succeeds = true := by decide +kernel
private theorem batch60 : ((jobs.drop 60).take 6).all succeeds = true := by decide +kernel
private theorem batch66 : ((jobs.drop 66).take 6).all succeeds = true := by decide +kernel
private theorem batch72 : ((jobs.drop 72).take 6).all succeeds = true := by decide +kernel
private theorem batch78 : ((jobs.drop 78).take 6).all succeeds = true := by decide +kernel
private theorem batch84 : ((jobs.drop 84).take 6).all succeeds = true := by decide +kernel
private theorem batch90 : ((jobs.drop 90).take 6).all succeeds = true := by decide +kernel
private theorem batch96 : ((jobs.drop 96).take 6).all succeeds = true := by decide +kernel
private theorem batch102 : ((jobs.drop 102).take 6).all succeeds = true := by decide +kernel
private theorem batch108 : ((jobs.drop 108).take 6).all succeeds = true := by decide +kernel
private theorem batch114 : ((jobs.drop 114).take 6).all succeeds = true := by decide +kernel
private theorem batch120 : ((jobs.drop 120).take 6).all succeeds = true := by decide +kernel

theorem winners_pass : jobs.all succeeds = true := by
  have split : jobs =
      (jobs.drop 0).take 6 ++
      (jobs.drop 6).take 6 ++
      (jobs.drop 12).take 6 ++
      (jobs.drop 18).take 6 ++
      (jobs.drop 24).take 6 ++
      (jobs.drop 30).take 6 ++
      (jobs.drop 36).take 6 ++
      (jobs.drop 42).take 6 ++
      (jobs.drop 48).take 6 ++
      (jobs.drop 54).take 6 ++
      (jobs.drop 60).take 6 ++
      (jobs.drop 66).take 6 ++
      (jobs.drop 72).take 6 ++
      (jobs.drop 78).take 6 ++
      (jobs.drop 84).take 6 ++
      (jobs.drop 90).take 6 ++
      (jobs.drop 96).take 6 ++
      (jobs.drop 102).take 6 ++
      (jobs.drop 108).take 6 ++
      (jobs.drop 114).take 6 ++
      (jobs.drop 120).take 6 := by decide +kernel
  rw [split]
  simp only [List.all_append,batch0,batch6,batch12,batch18,batch24,batch30,
    batch36,batch42,batch48,batch54,batch60,batch66,batch72,
    batch78,batch84,batch90,batch96,batch102,batch108,
    batch114,batch120,Bool.and_true]

theorem event_pass (e : Event) (h : e ∈ events) : succeeds (reported e) = true := by
  have mem := List.mem_map_of_mem (f := reported) h
  rw [order] at mem
  apply List.all_eq_true.mp winners_pass
  rcases List.mem_append.mp mem with left | last
  · rcases List.mem_append.mp left with first | middle
    · obtain ⟨c,hc,eq⟩ := List.mem_flatMap.mp first
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at eq
      exact eq.symm ▸ hc
    · exact List.mem_of_mem_drop middle
  · exact List.mem_of_mem_drop (List.mem_of_mem_take last)

def prefixes : Event → Nat
  | .search _ _ ns _ _ => ns.sum
  | .verification .. => 0

/-- A single worker polls once on entering each chunk and publishes
once on success in the parallel path. The serial path has no atomics. -/
def polls (c : Choice) : Nat :=
  if 16 < c.2.2 then c.2.1.toNat / 65536 + 1 else 0

theorem worker_counts :
    (jobs.map polls).sum = 175 ∧
    (jobs.filter (fun c => 16 < c.2.2)).length = 33 ∧
    (jobs.filter (fun c => c.2.2 = 16)).length = 4 ∧
    (jobs.filter (fun c => c.2.2 = 17)).length = 14 := by
  decide +kernel

/-- Counts in the reports only. Correctness of the preceding work
words needs the observations as well as the start and event files. -/
theorem totals :
    jobs.length = 124 ∧ (events.map prefixes).sum = 11164355 ∧
    ((events.take 112).map prefixes).sum = 2775318 ∧
    ((events.drop 112).map prefixes).sum = 8389037 ∧
    (events.map prefixes).sum - jobs.length = 11164231 := by
  decide +kernel

theorem files {a b : ByteArray}
    (ok : EventWire.compareFiles StartWire.Joined2.rows events a b = true) :
    EventWire.decode (ArchiveReader.bytes b) = some events ∧
    (events.map prefixes).sum = 11164355 ∧
    ∀ (i : Nat) (e : Event), events[i]? = some e → succeeds (reported e) = true := by
  have bytes := ((EventWire.compare_exact EventWire.Combined.joined.1).mp ok).2
  rw [bytes]
  exact ⟨EventWire.Combined.joined.2.1,totals.2.1,
    fun _ e h => event_pass e (List.mem_of_getElem? h)⟩

#print axioms order
#print axioms winners_pass
#print axioms event_pass
#print axioms worker_counts
#print axioms totals
#print axioms files
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.CombinedWork
