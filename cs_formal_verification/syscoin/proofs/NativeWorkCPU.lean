import NativeWorkGeometry
import NativeWorkLedger

/-!
The CPU search is serial through 16 work bits. All FF09 lookups use
that branch. The 19-bit memory search can have a passing result from
each worker. Bound the sum over all launches, including restarts, by
the total size of their component inventories and their boundary rows.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU
open Finset QueryOracle NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
open NativeSampler
open NativeWorkSchedule (Recorded recorded_exact)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

def workers : Nat := 192
def lookupPrice := (Place.lookup .unified_reduced_machine).work
def localPrice := other .blake2_with_extended_control
def memoryPrice (width rowsPerSide : Nat) := width * (729 * rowsPerSide * 2^19)

theorem serial_lookups (k : Kind) :
    (table .ff09 k).work ≤ 16 ∧ (Place.lookup k).work ≤ lookupPrice ∧
    other k ≤ localPrice := by
  cases k <;> decide +kernel

/-- The counts here concern jobs issued before and after publication.
A restart counts as a new launch even if it uses the same trace. -/
structure Launch (J : Type) where
  job : Meter.Job J
  found : List (Option Nat)
  components : Nat

variable {J : Type} (test : J → Action space) (trace : J → Memory.Trace) (f : J → Answer space)

def Launch.run (l : Launch J) : Run J :=
  ⟨l.job,l.found,match l.job.slot with
    | .lookup k => .lookup k
    | .memory => .memory (l.components * 2^27 + 33)⟩

def Launch.lookup (l : Launch J) : Nat :=
  match l.job.slot with
  | .lookup _ => 1
  | .memory => 0

def Launch.memory (l : Launch J) : Nat :=
  match l.job.slot with
  | .lookup _ => 0
  | .memory => 1

def Launch.size (l : Launch J) := l.memory * l.components

/-- Bind the memory action to the actual two multisets used by that
candidate. Geometry may vary, subject to the launch's component count. -/
def Launch.Realizes (width : Nat) (l : Launch J) : Prop :=
  Recorded (okAt test f ∘ l.job.key) l.job.prefixes l.found ∧
    match l.job.slot with
    | .lookup k => l.job.prefixes.length = 1 ∧
        ∀ n ∈ NativeWorkSchedule.candidates l.job.prefixes, (test (l.job.key n)).slot = some (.lookup k)
    | .memory => l.job.prefixes.length ≤ width ∧
        ∀ n ∈ NativeWorkSchedule.candidates l.job.prefixes,
          test (l.job.key n) = NativeMemoryTrials.action (trace (l.job.key n)) ∧
          Geometry (trace (l.job.key n)) l.components

variable {width : Nat}

theorem valid (l : Launch J) (ok : l.Realizes test trace f width) : l.run.Valid test trace f := by
  refine ⟨ok.1,?_⟩
  have emitted := ok.2
  unfold Launch.run
  cases h : l.job.slot with
  | lookup k =>
    rw [h] at emitted
    exact emitted.2
  | memory =>
    rw [h] at emitted
    intro n hn
    obtain ⟨eq,geom⟩ := emitted.2 n hn
    exact ⟨eq,geometry_limit _ _ geom⟩

def allowance (width lookups components programs : Nat) :=
  lookups * lookupPrice + memoryPrice width (components * 2^27 + programs * 33)

theorem launch_le (l : Launch J) (ok : l.Realizes test trace f width) :
    l.run.total ≤ allowance width l.lookup l.size l.memory := by
  have len := (List.length_filterMap_le id l.found).trans_eq (recorded_exact ok.1).1
  have emitted := ok.2
  unfold Run.total Launch.run allowance Launch.size Launch.memory Launch.lookup
  cases h : l.job.slot with
  | lookup k =>
    rw [h] at emitted
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,memoryPrice,Nat.mul_zero]
    exact (Nat.mul_le_mul len (serial_lookups k).2.1).trans_eq
      (by rw [emitted.1,Nat.one_mul])
  | memory =>
    rw [h] at emitted
    simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add,memoryPrice]
    exact Nat.mul_le_mul_right _ (len.trans emitted.1)

theorem launches_le (ls : List (Launch J)) (ok : ∀ l ∈ ls, l.Realizes test trace f width) :
    ((ls.map Launch.run).map Run.total).sum ≤
      allowance width (ls.map Launch.lookup).sum (ls.map Launch.size).sum
        (ls.map Launch.memory).sum := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons]
    have le := Nat.add_le_add (launch_le test trace f l (ok _ (List.mem_cons_self ..)))
      (ih (fun x h => ok _ (List.mem_cons_of_mem _ h)))
    apply le.trans_eq
    unfold allowance memoryPrice
    ring

/-- Searches use the scheduled nonce. A separately billed verification
has a single logical position and uses the supplied physical nonce. -/
def Launch.Encoded (req : J → Blocks.Request) (l : Launch J) : Prop :=
  ∃ seed base, (base = 0 ∨ l.job.prefixes = [1]) ∧
    ∀ n ∈ NativeWorkSchedule.candidates l.job.prefixes,
      (req (l.job.key n)).1 = seed ∧ (req (l.job.key n)).2.val = base + n

/-- This also covers an unmatched finalization with nonce u64::MAX.
The job still consumes a launch and must satisfy Realizes. -/
theorem singleton_encoded (req : J → Blocks.Request) (l : Launch J)
    (one : l.job.prefixes = [1]) : l.Encoded req := by
  refine ⟨(req (l.job.key 0)).1,(req (l.job.key 0)).2.val,.inr one,?_⟩
  intro n hn
  rw [one,NativeWorkSchedule.serial,List.mem_range] at hn
  rw [show n = 0 by omega]
  exact ⟨rfl,rfl⟩

variable (req : J → Blocks.Request) (ask : Strategy J (Reply Draw)) (q : Nat)

/-- One complete history. An abandoned job is part of the same
permutation. The three size limits count launches, including restarts.
Rechecks are included in the permutation, with no limit on repetitions. -/
def History (width lookups components programs : Nat) : Prop :=
  ∃ ls : List (Launch J),
    let h := Audit.calls ask q f
    ask h = none ∧ (h.map Prod.fst).Perm (ls.flatMap fun l => l.job.keys) ∧
    (∀ l ∈ ls, l.Realizes test trace f width) ∧ (∀ l ∈ ls, l.Encoded req) ∧
    (ls.map Launch.lookup).sum ≤ lookups ∧ (ls.map Launch.size).sum ≤ components ∧
    (ls.map Launch.memory).sum ≤ programs

def Histories (width lookups components programs : Nat) : Prop :=
  ∀ g : J → Answer space, History test trace g req ask q width lookups components programs

variable {lookups components programs : Nat}

/-- On a finite table space an individual stop on each table determines
common fuel. No numerical bound on that fuel is assumed or charged. -/
theorem common_fuel [Fintype J]
    (stops : ∀ g, ∃ n, History test trace g req ask n width lookups components programs) :
    ∃ q, Histories test trace req ask q width lookups components programs := by
  choose fuel done using stops
  let q := (tables J space).sup fuel
  refine ⟨q,?_⟩
  intro g
  obtain ⟨ls,stop,perm,rest⟩ := done g
  have le : fuel g ≤ q := Finset.le_sup (f := fuel) (mem_univ g)
  have short : (Audit.calls ask (fuel g) g).length ≤ q :=
    (Procedure.length_bound ask (fun i => (g i).val) (fuel g) []).trans le
  have eq : Audit.calls ask q g = Audit.calls ask (fuel g) g :=
    Meter.finished ask (fun i => (g i).val) [] (fuel g) q stop short
  refine ⟨ls,?_⟩
  rw [eq]
  exact ⟨stop,perm,rest⟩

theorem unchecked [Fintype J]
    (hist : Histories test trace req ask q width lookups components programs) :
    ((tables J space).filter fun g => ¬ Audit.checkedRows test (Audit.calls ask q g)).card *
      2^209 ≤ allowance width lookups components programs * (tables J space).card := by
  apply ledger_unchecked test trace
  intro g
  obtain ⟨ls,stop,order,runs,_,a,b,c⟩ := hist g
  refine ⟨ls.map Launch.run,?_,(launches_le test trace g ls runs).trans ?_⟩
  · unfold Complete
    rw [List.flatMap_map]
    refine ⟨stop,order,?_⟩
    intro r hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    exact valid test trace g l (runs l hl)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ a)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul_right _ c)))))

/-- At maximum constructor width this reserves 192 passes for each
memory launch. Each lookup is priced at the uncredited maximum.
The local term uses its own maximum, independently of the lookup kind. -/
theorem fixture_budget :
    allowance workers 54 54 5 + 54 * localPrice + 30186907431084228608 = target ∧
    allowance 1 54 54 5 + 54 * localPrice + 559282892286207721472 = target := by
  decide +kernel

#print axioms serial_lookups
#print axioms valid
#print axioms launch_le
#print axioms launches_le
#print axioms singleton_encoded
#print axioms common_fuel
#print axioms unchecked
#print axioms fixture_budget
end Ledger.NativeAdaptiveOracle.WorkStops.CPU
end
