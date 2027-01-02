import Init

/-!
Delegation accounting, conditional on exact memory matching.

The token view keeps the complete CSR and both canonical BabyBear residues of the
timestamp. A machine row reads a zero token and writes its request. An executing
worker does the reverse. The low-limb lookup is modeled as a modular equality
and a range check, without assuming the worker clock is nonzero.

This is a logical interface to the trace. It does not infer a multiset equality
from a field product, prove caller decoding, or check the worker's computation.
-/
set_option autoImplicit false
namespace Syscoin.DelegationCoverage

abbrev prime : Nat := 2013265921
abbrev invFour : Nat := 1509949441
abbrev radix : Nat := 524288

structure Request where
  csr : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Request.time (r : Request) : Nat := radix * r.hi + r.lo

/-- A selected delegation instruction. Cycle indices start at zero. -/
structure Call where
  csr : Nat
  cycle : Nat
  deriving DecidableEq, Repr

def Call.start (c : Call) : Nat := 4 + 4 * c.cycle
def Call.request (c : Call) : Request :=
  ⟨c.csr, c.start % radix + 1, c.start / radix⟩

def Call.Valid (c : Call) : Prop := 31 < c.csr ∧ c.start + 4 < 2^38

theorem caller_clock (c : Call) :
    c.request.time = c.start + 1 ∧ 0 < c.request.lo ∧ c.request.lo + 2 < radix := by
  simp only [Request.time, Call.request, Call.start, radix]
  omega

structure Worker where
  execute : Bool
  request : Request
  deriving DecidableEq, Repr

/-- Canonical representative of (invocation_low - execute) / 4 in BabyBear.
See cs/src/gkr_compiler/delegation_circuit.rs, lookup slot 0. -/
def Worker.lookup (w : Worker) : Nat :=
  ((w.request.lo + prime - w.execute.toNat) * invFour) % prime

def Worker.Valid (w : Worker) : Prop :=
  31 < w.request.csr ∧ w.request.lo < prime ∧ w.lookup < radix

theorem lookup_equation (l : Nat)
    (checked : ((l + 2013265921 - 1) * 1509949441) % 2013265921 < 524288)
    (canonical : l < 2013265921) :
    l = 4 * (((l + 2013265921 - 1) * 1509949441) % 2013265921) + 1 := by
  omega

theorem active_nonzero (w : Worker) (ok : w.Valid) (active : w.execute = true) :
    0 < w.request.lo ∧ 0 < w.request.time := by
  obtain ⟨_, lower, checked⟩ := ok
  unfold Worker.lookup at checked
  rw [active, Bool.toNat_true] at checked
  have h := lookup_equation w.request.lo checked lower
  unfold Request.time
  omega

/-- The other addresses are kept explicitly so that the multiset premise can
include the entire memory, not just matched delegation ports. -/
inductive Space where
  | reg | ram | pc
  deriving DecidableEq, Repr

structure Token where
  space : Space
  address : Nat
  lo : Nat
  hi : Nat
  value : Nat
  deriving DecidableEq, Repr

def issued (r : Request) : Token := ⟨.reg, r.csr, r.lo, r.hi, 0⟩
def empty (r : Request) : Token := ⟨.reg, r.csr, 0, 0, 0⟩

/-- Architectural GPRs and all RAM/PC traffic lie outside the virtual CSRs. -/
def Ordinary (t : Token) : Prop := t.space = .reg → t.address ≤ 31

def project (t : Token) : Option Request :=
  if t.space = .reg ∧ 31 < t.address ∧ t.value = 0 ∧ 0 < t.lo then
    some ⟨t.address, t.lo, t.hi⟩
  else none

def calls (cs : List Call) : List Request := cs.map Call.request
def events (ws : List Worker) : List Request := (ws.filter Worker.execute).map Worker.request

/-- Inactive rows are masked on *both* sides of the request channel. -/
theorem inert_padding (a b : List Worker) (w : Worker) (off : w.execute = false) :
    events (a ++ w :: b) = events (a ++ b) := by
  simp [events, off]

structure Trace where
  machine : List Call
  workers : List Worker
  otherReads : List Token
  otherWrites : List Token

def Trace.reads (t : Trace) : List Token :=
  t.otherReads ++ (calls t.machine).map empty ++ (events t.workers).map issued

def Trace.writes (t : Trace) : List Token :=
  t.otherWrites ++ (calls t.machine).map issued ++ (events t.workers).map empty

structure Valid (t : Trace) : Prop where
  machine : ∀ c ∈ t.machine, c.Valid
  workers : ∀ w ∈ t.workers, w.Valid
  reads : ∀ x ∈ t.otherReads, Ordinary x
  writes : ∀ x ∈ t.otherWrites, Ordinary x
  matching : t.writes.Perm t.reads

theorem erased_ordinary (ts : List Token) (h : ∀ t ∈ ts, Ordinary t) :
    ts.filterMap project = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro t mem
  simp only [project]
  split
  · next h' => exact False.elim ((Nat.not_lt_of_ge (h t mem h'.1)) h'.2.1)
  · rfl

theorem erased_empty (rs : List Request) :
    (rs.map empty).filterMap project = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [project, empty] at ih ⊢

theorem projected_issued (rs : List Request) (h : ∀ r ∈ rs, 31 < r.csr ∧ 0 < r.lo) :
    (rs.map issued).filterMap project = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have head : project (issued r) = some r := by simp [issued, project, hr.1, hr.2]
    rw [List.map_cons, List.filterMap_cons, head]
    exact congrArg (List.cons r) (ih (fun x hx => h x (List.mem_cons_of_mem r hx)))

/-- Project full memory matching to the exact multiset of active requests. No
worker-live filter or worker-coverage premise is used. -/
theorem coverage {t : Trace} (ok : Valid t) :
    (calls t.machine).Perm (events t.workers) := by
  have hc : ∀ r ∈ calls t.machine, 31 < r.csr ∧ 0 < r.lo := by
    intro r hr
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hr
    exact ⟨(ok.machine c mem).1, (caller_clock c).2.1⟩
  have hw : ∀ r ∈ events t.workers, 31 < r.csr ∧ 0 < r.lo := by
    intro r hr
    obtain ⟨w, mem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨inRows, active⟩ := List.mem_filter.mp mem
    have valid := ok.workers w inRows
    exact ⟨valid.1, (active_nonzero w valid active).1⟩
  have matched := ok.matching.filterMap project
  simpa only [Trace.writes, Trace.reads, List.filterMap_append, erased_ordinary _ ok.reads,
    erased_ordinary _ ok.writes, erased_empty, projected_issued _ hc, projected_issued _ hw,
    List.nil_append, List.append_nil] using matched

theorem multiplicities {t : Trace} (ok : Valid t) (r : Request) :
    (calls t.machine).count r = (events t.workers).count r :=
  (coverage ok).count_eq r

theorem all_callers_fulfilled {t : Trace} (ok : Valid t) (c : Call) (mem : c ∈ t.machine) :
    ∃ w ∈ t.workers, w.execute = true ∧ w.request = c.request := by
  have m : c.request ∈ events t.workers :=
    (coverage ok).mem_iff.mp (List.mem_map_of_mem mem)
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp m
  obtain ⟨row, active⟩ := List.mem_filter.mp hw
  exact ⟨w, row, active, eq⟩

/-- Clock slot +1 is the invocation and +3 is the effective worker write.
The low limb cannot carry at +2. The high limb bound follows from the caller. -/
theorem all_workers_issued {t : Trace} (ok : Valid t)
    (w : Worker) (mem : w ∈ t.workers) (active : w.execute = true) :
    ∃ c ∈ t.machine, w.request = c.request ∧ w.request.csr = c.csr ∧
      w.request.time = c.start + 1 ∧ w.request.time + 2 = c.start + 3 ∧
      w.request.lo + 2 < radix ∧ w.request.hi < radix ∧ c.start + 4 < 2^38 := by
  have m : w.request ∈ calls t.machine :=
    (coverage ok).mem_iff.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, active⟩))
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp m
  obtain ⟨clock, _, room⟩ := caller_clock c
  have limit := (ok.machine c hc).2
  refine ⟨c, hc, eq.symm, ?_⟩
  rw [← eq, clock]
  refine ⟨rfl, rfl, ?_, room, ?_, limit⟩
  · omega
  · simp only [Call.request, radix]; omega

/-- Distinct machine cycle indices are a schedule input, not a worker assumption.
The same invocation cannot be fulfilled twice, even under a different CSR. -/
theorem unique_slots {t : Trace} (ok : Valid t)
    (separate : t.machine.Pairwise (fun a b => a.cycle ≠ b.cycle)) :
    ((events t.workers).map Request.time).Nodup := by
  apply ((coverage ok).map Request.time).nodup
  rw [calls, List.map_map]
  apply List.Pairwise.map _ _ separate
  intro a b neq
  change a.request.time ≠ b.request.time
  rw [(caller_clock a).1, (caller_clock b).1]
  unfold Call.start
  omega

/-- The zero-caller case forces every worker's execute flag off. -/
theorem no_workers_without_calls {t : Trace} (ok : Valid t) (noneIssued : t.machine = []) :
    ∀ w ∈ t.workers, w.execute = false := by
  intro w hw
  cases e : w.execute with
  | false => rfl
  | true =>
    obtain ⟨c, inMachine, _⟩ := all_workers_issued ok w hw e
    simp [noneIssued] at inMachine

/-- Inserting a masked row anywhere changes neither memory-token list. -/
theorem padding_traffic (m : List Call) (a b : List Worker)
    (reads writes : List Token) (w : Worker) (off : w.execute = false) :
    let t : Trace := ⟨m, a ++ b, reads, writes⟩
    let u : Trace := ⟨m, a ++ w :: b, reads, writes⟩
    u.reads = t.reads ∧ u.writes = t.writes := by
  simp only [Trace.reads, Trace.writes, inert_padding a b w off, and_self]

/-- FullUnsigned example, with the SHA worker in the next high-limb window.
The SHA CSR is not part of the reduced recursion machine's six-family set.
Ordinary RAM and GPR tokens appear on both sides. Workers are reordered. -/
def exampleTrace : Trace :=
  let extra : List Token := [⟨.reg, 10, 0, 0, 7⟩, ⟨.ram, 0x7c7, 5, 0, 0⟩]
  ⟨[⟨0x7c7, 0⟩, ⟨0x7d2, 131071⟩],
   [⟨true, ⟨0x7d2, 1, 1⟩⟩, ⟨false, ⟨0x7c7, 0, 0⟩⟩, ⟨true, ⟨0x7c7, 5, 0⟩⟩],
   extra, extra⟩

theorem example_valid : Valid exampleTrace := by
  constructor
  · simp only [exampleTrace, List.mem_cons, List.not_mem_nil, or_false]
    intro c hc
    rcases hc with rfl | rfl <;> unfold Call.Valid <;> decide
  · simp only [exampleTrace, List.mem_cons, List.not_mem_nil, or_false]
    intro w hw
    rcases hw with rfl | rfl | rfl <;> unfold Worker.Valid <;> decide
  · simp [exampleTrace, Ordinary]
  · simp [exampleTrace, Ordinary]
  · decide

theorem example_coverage :
    (calls exampleTrace.machine).Perm (events exampleTrace.workers) ∧
    (events exampleTrace.workers).map Request.time = [524289, 5] ∧
    ((events exampleTrace.workers).map Request.time).Nodup := by
  refine ⟨coverage example_valid, by decide, unique_slots example_valid ?_⟩
  decide

theorem channel {t : Trace} (h : (calls t.machine).Perm (events t.workers)) :
    ((calls t.machine).map issued ++ (events t.workers).map empty).Perm
    ((calls t.machine).map empty ++ (events t.workers).map issued) :=
  ((h.map issued).append (h.symm.map empty)).trans List.perm_append_comm

/-- The ordinary ledger and the delegation ledger can be balanced separately,
and these two properties together are sufficient to balance the full ledger. -/
theorem matching_iff {t : Trace}
    (cm : ∀ c ∈ t.machine, c.Valid)
    (wk : ∀ w ∈ t.workers, w.Valid)
    (rd : ∀ x ∈ t.otherReads, Ordinary x)
    (wr : ∀ x ∈ t.otherWrites, Ordinary x) :
    t.writes.Perm t.reads ↔
    t.otherWrites.Perm t.otherReads ∧ (calls t.machine).Perm (events t.workers) := by
  constructor
  · intro hm
    have h := coverage (t:=t) ⟨cm,wk,rd,wr,hm⟩
    refine ⟨?_,h⟩
    simp only [Trace.writes, Trace.reads, List.append_assoc] at hm
    have cancel := hm.trans ((channel (t:=t) h).symm.append_left t.otherReads)
    exact (List.perm_append_right_iff _).mp cancel
  · rintro ⟨a,h⟩
    simpa only [Trace.writes, Trace.reads, List.append_assoc] using a.append (channel (t:=t) h)

theorem count_single {xs : List Nat} (nd : xs.Nodup) (n : Nat) (mem : n ∈ xs) : xs.count n = 1 := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨h,tail⟩ := List.nodup_cons.mp nd
    by_cases e : x = n
    · subst x
      simp [List.count_eq_zero_of_not_mem h]
    · rw [List.count_cons_of_ne e]
      exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

theorem exactly_once {t : Trace} (ok : Valid t)
    (separate : t.machine.Pairwise (fun a b => a.cycle ≠ b.cycle))
    (c : Call) (hc : c ∈ t.machine) :
    ((events t.workers).map Request.time).count (c.start + 1) = 1 := by
  rw [← (caller_clock c).1]
  apply count_single (unique_slots ok separate)
  exact List.mem_map_of_mem ((coverage ok).mem_iff.mp (List.mem_map_of_mem hc))

theorem total_active {t : Trace} (ok : Valid t) :
    t.machine.length = (t.workers.filter Worker.execute).length := by
  simpa only [calls, events, List.length_map] using (coverage ok).length_eq

/-- Family order in full_statement_verifier/src/definitions.rs. -/
def reducedCSRs : List Nat := [0x7c7, 0x7ca, 0x7cb, 0x7cc, 0x7cd, 0x7ce]
def unsignedCSRs : List Nat := reducedCSRs ++ [0x7d2]

theorem native_profiles :
    unsignedCSRs.Nodup ∧ unsignedCSRs.all (fun x => 31 < x) = true ∧
    reducedCSRs.length = 6 ∧ unsignedCSRs.length = 7 ∧ 0x7d2 ∉ reducedCSRs ∧
    (exampleTrace.machine.map Call.csr).all (unsignedCSRs.contains ·) = true ∧
    (invFour * 4) % prime = 1 := by decide

theorem worker_profile {t : Trace} (ok : Valid t) (profile : List Nat)
    (allowed : ∀ c ∈ t.machine, c.csr ∈ profile) :
    ∀ w ∈ t.workers, w.execute = true → w.request.csr ∈ profile := by
  intro w mem active
  obtain ⟨c, hc, _, csr, _⟩ := all_workers_issued ok w mem active
  rw [csr]
  exact allowed c hc

#print axioms native_profiles
#print axioms worker_profile
#print axioms matching_iff
#print axioms exactly_once
#print axioms total_active
#print axioms caller_clock
#print axioms lookup_equation
#print axioms active_nonzero
#print axioms coverage
#print axioms multiplicities
#print axioms all_callers_fulfilled
#print axioms all_workers_issued
#print axioms unique_slots
#print axioms no_workers_without_calls
#print axioms padding_traffic
#print axioms example_valid
#print axioms example_coverage
end Syscoin.DelegationCoverage
