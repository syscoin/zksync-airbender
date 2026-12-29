import NativeAdapterBound
import NativeLookupTrials
import NativeMemoryTrials

/-!
Finite vector-oracle corollary of the FF09 error ledger. All remaining
event bounds are stated on full oracle tables. Correct lookup and memory
consequences are required only for recorded calls with successful work.
The selection of keys, tests and the concrete event bounds remain inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Audit
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle QueryOracle.History FreshTrials Finset Adapter
open NativeMemoryTrials (Draw space)
open NativeSampler.LookupWork (Tuple)
open Syscoin.BabyBear6.E39610A6 (L)
open scoped Classical
attribute [local irreducible] draws hits NativeMemoryTrials.space

variable {J K M : Type} [DecidableEq J] [Fintype J]

/-- Charge any tape event by an event on the uniform table that occurs
whenever the tape event does. The implication is pointwise for every pad. -/
theorem pullback {D : Finset M} (ask : Strategy J (Reply M)) (q : Nat)
    (live : (draws D).Nonempty) (event : List (Reply M) → Bool)
    (onTable : (J → Answer D) → Prop) (b : Nat)
    (bound : ((tables J D).filter onTable).card * 2^209 ≤ b * (tables J D).card)
    (lift : ∀ w, event ((pairing (route ask) q live).tape w) = true → onTable w.1) :
    NativeAttempts.count (draws D) event q [] * 2^209 ≤ b * (draws D).card ^ q := by
  let j := pairing (route ask) q live
  have le : (j.pool.filter fun w => event (j.tape w) = true).card ≤
      (j.pool.filter fun w => onTable (j.implementation w)).card := by
    apply card_le_card
    intro w hw
    obtain ⟨mem,yes⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem,lift w yes⟩
  have paid : (j.pool.filter fun w => onTable (j.implementation w)).card * 2^209 ≤
      b * j.pool.card := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (have_table J live))
    rw [Nat.mul_right_comm,j.left onTable,Nat.mul_right_comm _ j.pool.card,Nat.mul_right_comm b]
    exact Nat.mul_le_mul_right _ bound
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr j.live)
  rw [Nat.mul_right_comm,← j.right event,Nat.mul_right_comm _ ((draws D).card ^ q),
    Nat.mul_right_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ le).trans paid)

/-- All visited lookup and memory tests, including repeats, satisfy the
following implications. This does not make failed nonce attempts free. -/
def checkedRows (test : J → Action space) (h : Past J (Reply Draw)) : Prop :=
  ∀ z ∈ h,
    (∀ (k : Kind) (xs : List (L × Tuple k)) (sz : xs.length ≤ (lookupLayout k).fractions),
      test z.1 = .lookup k xs sz →
      Lookup.work k z.2 → Lookup.cleared xs z.2 → Lookup.Balanced xs z.2) ∧
    (∀ t, test z.1 = NativeMemoryTrials.action t →
      z.2.2.1 ≤ (NativeSampler.limit - 1) >>> 19 → NativeMemoryTrials.agrees t z.2.2.2 →
      t.reads = t.writes)

variable (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space) (finish : Past J (Reply Draw) → Input K)
    (executes : (J → Answer space) → Digest → Prop)

def calls (f : J → Answer space) :=
  Procedure.terminal ask (fun i => (f i).val) q []

theorem checked (live : (draws space).Nonempty)
    (w : (J → Answer space) × Pads (Answer space) q)
    (good : clean (billed ask test) ((pairing (route ask) q live).tape w)) :
    checkedRows test (calls ask q w.1) := by
  have ok := all_visits ask test good
  rw [from_table] at ok
  have log := Procedure.recorded ask (fun i => (w.1 i).val) q [] (by simp [Procedure.records])
  intro z mem
  have draw : z.2 ∈ draws space := (log z mem) ▸ (w.1 z.1).property
  have miss := ok z mem
  constructor
  · intro k xs sz chosen paid eq
    rw [chosen] at miss
    exact Lookup.paid_clean (size := sz) draw paid miss eq
  · intro t chosen paid eq
    rw [chosen,NativeMemoryTrials.hit_iff _ _ draw] at miss
    exact Classical.byContradiction fun ne => miss ⟨paid,ne,eq⟩


variable (v : Release) (extra : Past J (Reply Draw) → Bool)

/-- A residual event can depend on the whole visible transcript. -/
def rest (f : J → Answer space) : Prop :=
  let t := trial v (actual ask q finish f)
  extra (calls ask q f) = true ∨ (accepted v t ∧ boundaryFault v t)

def pending (f : J → Answer space) : Prop :=
  let t := trial v (actual ask q finish f)
  checkedRows test (calls ask q f) ∧ ¬ rest ask q finish v extra f ∧
    accepted v t ∧ localFault v t

omit [DecidableEq J] [Fintype J] in
open NativeSampler.LookupWork NativeSampler.LookupWork.Component in
/-- At every matching recorded call in the remaining local event, even a
reread, a passing checked component has the claimed integer multiplicities. -/
theorem remaining_counts {f : J → Answer space} {i : J} {x : Reply Draw}
    {k : Kind} {rows : List (List (Tuple k))} {ms : List (Nat × Tuple k)}
    {xs : List (L × Tuple k)} {u : L}
    (unpaid : pending ask q test finish v extra f)
    (mem : (i,x) ∈ calls ask q f) (component : Component rows (tableTerms ms u) xs u)
    (chosen : test i = .lookup k xs component.size)
    (work : Lookup.work k x) (eq : Lookup.cleared xs x)
    (t : Tuple k) (rangeOK : tableCount ms t < Syscoin.BabyBear6.E39610A6.p) :
    occurrences rows t = tableCount ms t :=
  Lookup.exact_counts component ((unpaid.1 (i,x) mem).1 k xs _ chosen work eq) t rangeOK

omit [DecidableEq J] [Fintype J] in
open Syscoin.DelegationCoverage in
/-- No exact multiset premise in this corollary. The caller supplies the
projection from actual reads and writes into the same logical token space. -/
theorem remaining_delegation {f : J → Answer space} {i : J} {x : Reply Draw}
    {t : NativeSampler.Memory.Trace} {logical : Trace}
    (unpaid : pending ask q test finish v extra f)
    (mem : (i,x) ∈ calls ask q f) (ports : NativeMemoryTrials.Ports t logical)
    (chosen : test i = NativeMemoryTrials.action t)
    (work : x.2.1 ≤ (NativeSampler.limit - 1) >>> 19)
    (eq : NativeMemoryTrials.agrees t x.2.2) :
    (Syscoin.DelegationCoverage.calls logical.machine).Perm (events logical.workers) ∧
    (logical.machine.Pairwise (fun a b => a.cycle ≠ b.cycle) →
      ∀ c ∈ logical.machine, ((events logical.workers).map Request.time).count (c.start + 1) = 1) := by
  have valid := ports.valid ((unpaid.1 (i,x) mem).2 t chosen work eq)
  exact ⟨Syscoin.DelegationCoverage.coverage valid,exactly_once valid⟩

theorem remaining_iff (live : (draws space).Nonempty)
    (w : (J → Answer space) × Pads (Answer space) q) :
    residual v (fun h => trial v (ideal ask finish h)) (fun h => extra (transcript ask h))
      ((pairing (route ask) q live).tape w) = true ↔ rest ask q finish v extra w.1 := by
  simp only [residual,decide_eq_true_eq,ideal,from_table,rest,actual,calls]

theorem pending_of_algebra (live : (draws space).Nonempty)
    (w : (J → Answer space) × Pads (Answer space) q)
    (bad : algebra v (fun h => trial v (ideal ask finish h)) (fun h => extra (transcript ask h))
      (billed ask test) ((pairing (route ask) q live).tape w) = true) :
    pending ask q test finish v extra w.1 := by
  obtain ⟨cleanTape,no,yes,fault⟩ := of_decide_eq_true bad
  refine ⟨checked ask q test live w cleanTape,?_,?_⟩
  · intro r
    have eq := (remaining_iff ask q finish v extra live w).mpr r
    rw [no] at eq
    contradiction
  · simp only [ideal,from_table] at yes fault
    exact ⟨yes,fault⟩

/-- The finite table result charges all outstanding events on the same
sample space. It requires a single covered schedule. The release profile,
trace projection, remaining error counts and the mapping of concrete hash
queries to these independent vector keys must be justified separately. -/
theorem audit_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (allowance : Accepted c s ls out seen)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {l m r d : Nat}
    (covered : Covered (billed ask test) q [] (slots (components ls) ls.length) l m)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      ((components ls).map other).sum * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes f)).card * 2^209 ≤
      d * (tables J space).card)
    (room : extraCost l m + r + d ≤ remaining) :
    0 < (tables J space).card ∧
    ((tables J space).filter fun f => hit v key (actual ask q finish f) ∧
      ¬ executes f (trial v (actual ask q finish f)).claim).card * 2^140 ≤ (tables J space).card := by
  apply table_140 ask q finish executes allowance fallback p live test
    (fun h => extra (transcript ask h)) covered _ _ transport room
  · exact pullback ask q live _ _ _ localBound (pending_of_algebra ask q test finish v extra live)
  · exact pullback ask q live _ _ _ outside (fun w => (remaining_iff ask q finish v extra live w).mp)

#print axioms pullback
#print axioms checked
#print axioms remaining_counts
#print axioms remaining_delegation
#print axioms remaining_iff
#print axioms pending_of_algebra
#print axioms audit_140
end Ledger.NativeAdaptiveOracle.Audit
end
