import NativeWorkReleaseIndependent
import NativeWorkAppReplay

/-!
FF09, d83a84b22ab4b6a0f2799f638d8033dbec3d54ae. Prices are in units of 2⁻²⁰⁹.

A start buys a reservation, even if the attempt has no output. The receipt
keeps the entire CPU reservation. No difference between it and observed
work is added to publicRoom. Within the separate outside ledger, a full
read supplies an executable name for a seven-word cell. Pay for each such
name once per coin and channel, retaining every other possible stopped
tag as a separate obligation. No law for the fixed hash is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseDebits
open scoped Classical
open Finset WorkView WorkStops.CPU WorkStops.CPU.Bridge
open NativeMemoryTrials (space Draw)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open NativeChain (Digest)
open FixedInputs (Family Selection Program)
open BudgetProjection (Journal Result Evidence)
open ReleaseIndependent (checkAt prepare)
open ReleaseReadback (model)
open ReleaseCertificate (observation)
open V33.Guest (receiptId queryBytes)
open FixedExecution (App Bound)
open GuestPublication (Command)
open Ledger.NativeReceiptBudget (wrong)
open LocalPrices (Tag Assignment)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak V33.NativeRoute.Release.output ReleaseReadback.model
  RetainedEpilogue.Unified.Statement.hash

variable {U B C T W S K α β J : Type}

/-! ## The CPU summand of MeasuredBudget.full_ledger -/

def startCost : Start → Nat
  | .lookup => 436403490784542720
  | .memory n => 192 * (729 * (n * 2^27 + 33) * 2^19)

def cpu (xs : List Start) : Nat := (xs.map startCost).sum

theorem lookup_price : lookupPrice = 436403490784542720 := by decide +kernel

theorem cpu_eq (xs : List Start) :
    cpu xs = WorkStops.CPU.allowance workers (xs.map Start.lookupCount).sum
      (xs.map Start.size).sum (xs.map Start.memoryCount).sum := by
  induction xs with
  | nil => simp [cpu,WorkStops.CPU.allowance,memoryPrice]
  | cons x xs ih =>
    change startCost x + cpu xs = _
    rw [ih]
    cases x <;> simp only [List.map_cons,List.sum_cons,Start.lookupCount,Start.size,
      Start.memoryCount,startCost,WorkStops.CPU.allowance,memoryPrice,workers,lookup_price] <;> ring

theorem cpu_perm {xs ys : List Start} (same : xs.Perm ys) : cpu xs = cpu ys :=
  (same.map startCost).sum_eq

/-- Even a rejected or abandoned entry contributes its entire list. -/
def attemptCost (x : Reservation.Attempt β) := cpu (x.events.filterMap Matches.charge)

theorem attempts_eq (xs : List (Reservation.Attempt β)) :
    (xs.map attemptCost).sum = cpu (Reservation.launches xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [attemptCost,Reservation.launches,Reservation.observed,List.flatMap_cons,
      List.filterMap_append,cpu,List.map_append,List.sum_append]

def starts (rs : Journal) := (Chronology.events rs).filterMap Matches.charge

def journalCost (rs : Journal) := cpu (starts rs)

theorem journal_eq (i : Selection W) (p : Program S K α) (rs : Journal)
    (h : BudgetProjection.audit i p rs = true) :
    journalCost rs = cpu (issued (FixedInputs.plan p) (Chronology.seen rs)) := by
  rw [BudgetProjection.audit_eq] at h
  have ok := (ReadCheck.audit_iff _ _ _).mp h
  exact (cpu_perm (aligned_starts _ (Chronology.aligned _ _ ok.1).1)).symm

/-- This is an upper bound on the sum in the original stopped ledger.
The permutation is on starts, with multiplicity. Realizes supplies the
per-launch scheduler and geometry premises of the original bound. -/
theorem runs_le (s : Scenario J K) (f : VectorTable J)
    (ls : List (Launch J)) (xs : List Start)
    (order : (ls.map Launch.start).Perm xs)
    (real : ∀ l ∈ ls, l.Realizes s.test s.trace f workers) :
    ((ls.map Launch.run).map WorkStops.Run.total).sum ≤ cpu xs := by
  have size : Start.size ∘ Launch.start (J := J) = Launch.size := by
    funext l
    simp only [Function.comp_apply,Launch.start,Launch.size,Launch.memory]
    cases l.job.slot <;> simp [Start.size]
  have lu : Start.lookupCount ∘ Launch.start (J := J) = Launch.lookup := by
    funext l
    simp only [Function.comp_apply,Launch.start,Launch.lookup]
    cases l.job.slot <;> rfl
  have mem : Start.memoryCount ∘ Launch.start (J := J) = Launch.memory := by
    funext l
    simp only [Function.comp_apply,Launch.start,Launch.memory]
    cases l.job.slot <;> rfl
  rw [← cpu_perm order,cpu_eq]
  simpa only [List.map_map,size,lu,mem] using launches_le s.test s.trace f ls real

def cpuLimit : Nat := 555431909403850702848

theorem cpu_le {xs : List Start} (ok : check Integrated.quota xs = true) :
    cpu xs ≤ cpuLimit := by
  obtain ⟨l,n,m⟩ := (check_spec _ _).mp ok
  rw [cpu_eq,cpuLimit,← MeasuredBudget.full_ledger.1]
  unfold WorkStops.CPU.allowance memoryPrice
  exact Nat.add_le_add (Nat.mul_le_mul_right _ l)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ n)
        (Nat.mul_le_mul_right _ m)))))

/-- This bound is per stopped table, including tables unlike the recording. -/
theorem all_tables (i : Selection W) (p : Program S K α) (f : VectorTable Request) :
    let s := FixedInputs.stopped i p
    cpu (issued (FixedInputs.plan p) (visible s (trace s f))) ≤ cpuLimit :=
  cpu_le (every_table Integrated.quota (FixedInputs.plan p) (FixedInputs.game i p) f)

theorem verified_cost {i : Selection W} {p : Program S K α} {rs : Journal}
    {r : V33.NativeRoute.Finalized.Provider} {o : HistoryRead.Observation β}
    {v : BudgetProjection.Witness β} (ok : BudgetProjection.verify i p rs r o = some v) :
    journalCost rs = (o.attempts.map attemptCost).sum ∧
    journalCost rs = WorkStops.CPU.allowance workers v.2.2.components v.2.2.components (v.2.2.rounds + 3) ∧
    journalCost rs ≤ cpuLimit := by
  obtain ⟨t,h,d⟩ := v
  have chk := (BudgetProjection.checked ok).1
  obtain ⟨ad,events,_,_,run,_⟩ := HistoryRead.checks chk
  obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked run
  have hit : t ∈ Reservation.returned o.attempts := by rw [only]; simp
  have endAt := FixedInputs.captured_stop i p
    (HistoryRead.capture (bits := 32) le_rfl (fun _ => 0) chk)
  have au : BudgetProjection.audit i p rs = true := by
    rw [BudgetProjection.audit_eq]
    exact ad
  obtain ⟨l,n,m,_⟩ := BudgetProjection.inventory ok
  refine ⟨?_,?_,?_⟩
  · simpa only [journalCost,starts,events,Reservation.launches] using
      (attempts_eq o.attempts).symm
  · rw [journal_eq i p rs au,endAt,cpu_eq,l,n,m]
  · rw [journalCost,starts,events]
    exact cpu_le (Reservation.sole_output scope hit).2.2.2.2.2.2

/-- A last batch with no read is invisible to Chronology.events. Recover
it with the policy's actual gate. Do not require Sequence.Joined. -/
def lastBatch (p : Program S K α) (v : Seen Request) :=
  Sequence.limitTail Integrated.quota (Sequence.chain (FixedInputs.policy p) p.count []) v

def settled (p : Program S K α) (v : Seen Request) :=
  lastBatch p v ++ issued (FixedInputs.plan p) v

def completeCost (p : Program S K α) (rs : Journal) :=
  journalCost rs + cpu (lastBatch p (Chronology.seen rs))

theorem complete_eq (i : Selection W) (p : Program S K α) (rs : Journal)
    (checked : GuestPublication.auditAt i p rs = true) :
    completeCost p rs = cpu (settled p (Chronology.seen rs)) := by
  have ok : BudgetProjection.audit i p rs = true := by
    rw [BudgetProjection.audit_eq,← GuestPublication.audit_exact]
    exact checked
  rw [completeCost,journal_eq i p rs ok,settled]
  simp only [cpu,List.map_append,List.sum_append,add_comm]

/-- Independently recover the ungated read depths on an admitted prefix. -/
theorem gate_projection (s : Scenario Request K) (p : Plan Request)
    (g : VectorTable Request) {h : Log Request} {cs : List (WorkStops.CPU.Bridge.Cursor Request)}
    (run : WorkStops.CPU.Bridge.Prefix (gated Integrated.quota p s) workers g p h cs) :
    visible (gated Integrated.quota p s) h = visible s h := by
  let t := gated Integrated.quota p s
  induction run with
  | nil => rfl
  | @reply h xs ys j _ go _ ih =>
    change (t.next (visible t h)).map Prod.fst = some j at go
    have askEq : t.next (visible t h) = s.next (visible s h) := by
      by_cases paid : check Integrated.quota (p (visible t h) ++ issued p (visible t h)) = true
      · have eq : t.next (visible t h) = s.next (visible t h) := ite_eq_left paid
        exact eq.trans (congrArg s.next ih)
      · have eq : t.next (visible t h) = none := ite_eq_right paid
        rw [eq] at go
        contradiction
    change visible t h = visible s h at ih
    change (j,WorkView.reveal (mode s j) (((t.next (visible t h)).map Prod.snd).getD .probe)
      (g j).val) :: visible t h = (j,WorkView.reveal (mode s j)
        (((s.next (visible s h)).map Prod.snd).getD .probe) (g j).val) :: visible s h
    rw [askEq,ih]

private theorem stop_part {base : Scenario Request K} {n : Nat} {part : Sequence.Segment Request}
    (safe : Sequence.Safe base workers [] n part) (g : VectorTable Request) :
    let s := gated Integrated.quota part.plan (part.game base n)
    let v := visible s (trace s g)
    Execution s.test s.trace s.req (ask s) g s.fuel workers
      (Sequence.limitTail Integrated.quota part v ++ issued part.plan v) ∧
    cpu (Sequence.limitTail Integrated.quota part v ++ issued part.plan v) ≤ cpuLimit := by
  intro s v
  let tree := (Sequence.gatedInvariant safe Integrated.quota).tree g
  obtain ⟨_,_,_,pref,_⟩ := tree.stopped g
  have same : v = part.view base (trace s g) :=
    gate_projection (part.game base n) part.plan g pref
  constructor
  · have run : Execution s.test s.trace s.req (ask s) g s.fuel workers
        (Sequence.limitTail Integrated.quota part (part.view base (trace s g)) ++
          issued part.plan v) := tree.execution g
    rw [← same] at run
    exact run
  · have paid : check Integrated.quota (issued part.plan v) = true :=
      every_table Integrated.quota part.plan (part.game base n) g
    apply cpu_le
    unfold Sequence.limitTail
    split
    · exact paid
    · split
      · assumption
      · exact paid

/-- All-table correspondence, including zero-probe tails and failed
launches. The proof uses the original physical selector and gate. -/
theorem stopped_jobs (i : Selection W) (p : Program S K α) (g : VectorTable Request) :
    let s := FixedInputs.stopped i p
    let v := visible s (trace s g)
    Execution s.test s.trace s.req (ask s) g s.fuel workers (settled p v) ∧
      cpu (settled p v) ≤ cpuLimit := by
  exact stop_part (Sequence.chainSafe
    (Sequence.Physical.valid (FixedInputs.template i p) p.book p.select) p.count []) g

/-- For *any* stopped table with that visible journal there is a full
launch witness. Its total including losing worker passes is bounded by
the executable invoice. No certificate for a publication is used. -/
theorem observed_jobs (i : Selection W) (p : Program S K α) (rs : Journal)
    (checked : GuestPublication.auditAt i p rs = true) (g : VectorTable Request)
    (same : visible (FixedInputs.stopped i p) (trace (FixedInputs.stopped i p) g) =
      Chronology.seen rs) :
    let s := FixedInputs.stopped i p
    completeCost p rs ≤ cpuLimit ∧ ∃ ls : List (Launch Request),
      ((trace s g).map Prod.fst).Perm (ls.flatMap fun l => l.job.keys) ∧
      (ls.map Launch.start).Perm (settled p (Chronology.seen rs)) ∧
      ((ls.map Launch.run).map WorkStops.Run.total).sum ≤ completeCost p rs := by
  intro s
  obtain ⟨run,le⟩ := stopped_jobs i p g
  rw [same] at run le
  obtain ⟨ls,_,keys,jobs,_,order⟩ := run
  rw [complete_eq i p rs checked]
  exact ⟨le,ls,keys,order,runs_le s g ls _ order jobs⟩

/-- The input check does not ask whether the process returned a proof. -/
def confirm (i : Selection W) (p : Program S K α) (rs : Journal) : Bool :=
  GuestPublication.auditAt i p rs && check Integrated.quota (starts rs)

theorem confirm_stop (i : Selection W) (p : Program S K α) (rs : Journal)
    (ok : confirm i p rs = true) :
    Chronology.seen rs = fixed (FixedInputs.stopped i p) := by
  obtain ⟨audit,cap⟩ := Bool.and_eq_true_iff.mp ok
  rw [GuestPublication.audit_exact] at audit
  obtain ⟨order,valid,fuel⟩ := (ReadCheck.audit_iff _ _ _).mp audit
  obtain ⟨agree,halt⟩ := Chronology.aligned _ _ order
  have ev : HashRead.Evidence (FixedInputs.game i p) (Chronology.seen rs) := by
    refine ⟨_,rfl,?_,Chronology.ordered _ _ order⟩
    intro e he
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp he
    exact valid u m
  have len : (Chronology.seen rs).length = rs.length := by
    simp [Chronology.seen,HashRead.history]
  have paid := (check_perm Integrated.quota (aligned_starts _ agree)).mpr cap
  exact full_play _ _ (gated_complete Integrated.quota _ _ _
    (HashRead.complete_log ev (len.le.trans fuel) halt) paid)

/-- Produce the matching stop for all auxiliary paddings, instead of
requiring the fixed-vector equality or a published result. -/
theorem confirmed_jobs (i : Selection W) (p : Program S K α) (rs : Journal)
    (ok : confirm i p rs = true) (e : Nat) (padding : Request → Raw) :
    let s := FixedInputs.stopped i p
    let g := FixedInputs.fixedVector i p e padding
    visible s (trace s g) = Chronology.seen rs ∧
    completeCost p rs ≤ cpuLimit ∧ ∃ ls : List (Launch Request),
      ((trace s g).map Prod.fst).Perm (ls.flatMap fun l => l.job.keys) ∧
      (ls.map Launch.start).Perm (settled p (Chronology.seen rs)) ∧
      ((ls.map Launch.run).map WorkStops.Run.total).sum ≤ completeCost p rs := by
  intro s g
  have same : visible s (trace s g) = Chronology.seen rs :=
    (WorkView.blake s.next s.req s.fuel s.test (e := e) padding).trans
      (confirm_stop i p rs ok).symm
  exact ⟨same,observed_jobs i p rs (Bool.and_eq_true_iff.mp ok).1 g same⟩

theorem joined_cost (p : Program S K α) (rs : Journal)
    (flush : Sequence.Joined (FixedInputs.policy p) p.count []) :
    completeCost p rs = journalCost rs := by
  have nil : lastBatch p (Chronology.seen rs) = [] := by
    unfold lastBatch Sequence.limitTail
    split
    · rfl
    · rename_i stop
      simp only [Sequence.closed p.count [] flush _ stop,ite_self]
  rw [completeCost,nil]
  exact Nat.add_zero _

/-! ## Local charges, kept inside the fixed 54-position ledger -/

/-- A lookup start counts on issuance. Memory and WHIR have other prices. -/
def unifiedStarts (rs : Journal) : Nat :=
  ((Chronology.events rs).filter fun e =>
    match e with
    | .lookup (k,_) _ => decide (k = .unified_reduced_machine)
    | _ => false).length

/-- Compute from the per-position limits and generated rows. No
polynomial or table enumeration, no inference of a slot from a winner. -/
def postCost {n : Nat} (s : LocalPrices.Sheet Request n) : Nat :=
  (∑ j : Fin n, 729 * min (s.limit (.inl j))
    ((table .ff09 .unified_reduced_machine).layer + 24 * 202) * 2^17) +
  (∑ j : Fin (54-n), 729 * min (s.limit (.inr j))
    (table .ff09 (s.other j)).layer * 2^17)

theorem post_eq {n : Nat} (s : LocalPrices.Sheet Request n) :
    postCost s = s.cost := by
  rw [LocalPrices.Sheet.cost,Fintype.sum_sum_type]
  have gen (k : Kind) := (LocalPrices.generated k).1
  simp [postCost,LocalPrices.Sheet.cap,LocalPrices.unifiedLimit,LocalPrices.units,gen]

def unifiedCost (n : Nat) := n * (14709529342636350 + 220150628352)

def localBill (rs : Journal) (a : Assignment) :=
  unifiedCost (unifiedStarts rs) + unifiedCost (a.n - unifiedStarts rs) + postCost a.sheet

/-- If the two counts disagree, retain the larger. Count equality is
enough for this arithmetic, never a proof of positional assignment. -/
theorem local_split (rs : Journal) (a : Assignment) :
    localBill rs a = MeasuredBudget.reserved a.n + LocalPrices.debit a.sheet +
      unifiedCost (unifiedStarts rs - a.n) := by
  rw [localBill,post_eq,MeasuredBudget.reserved_linear,LocalPrices.debit]
  unfold unifiedCost
  omega

theorem local_exact (rs : Journal) (a : Assignment)
    (h : unifiedStarts rs ≤ a.n) :
    localBill rs a = MeasuredBudget.reserved a.n + LocalPrices.debit a.sheet ∧
    MeasuredBudget.available a.n - localBill rs a =
      MeasuredBudget.remaining a.n - LocalPrices.debit a.sheet := by
  rw [local_split,Nat.sub_eq_zero_of_le h,unifiedCost,Nat.zero_mul,Nat.add_zero]
  exact ⟨rfl,(Nat.sub_sub _ _ _).symm⟩

/-! ## Multiplicity across original coins and across repeated starts -/

def total (cs : Finset C) (obs : C → Evidence β) (price : C → Evidence β → Nat) :=
  ∑ c ∈ cs, price c (obs c)

theorem by_label [DecidableEq T] (cs : Finset C) (labels : C → T)
    (obs : C → Evidence β) (price : C → Evidence β → Nat) :
    (∑ t ∈ cs.image labels, total (cs.filter fun c => labels c = t) obs price) =
      total cs obs price := by
  unfold total
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp [Finset.mem_image_of_mem labels hc]

/-- The journal and the optional reservation record are two views of
one coin. On a mismatch conservatively retain both lists in the joint
diagnostic. Equality of the lists is not evidence of their origin. -/
def supplement (rs : Journal) (o : Option (HistoryRead.Observation β)) : Nat :=
  match o with
  | none => 0
  | some x =>
    if Chronology.events rs = Reservation.observed x.attempts then 0
    else (x.attempts.map attemptCost).sum

def work (f : Family C T W S K α) (c : C) (ev : Evidence β) :=
  completeCost (f.program c) ev.journal + supplement ev.journal ev.capture

theorem attempts_le (f : Family C T W S K α) (c : C) (ev : Evidence β)
    (x : HistoryRead.Observation β) (present : ev.capture = some x) :
    (x.attempts.map attemptCost).sum ≤ work f c ev := by
  rw [work,present,supplement]
  split
  · rename_i eq
    rw [attempts_eq,completeCost,journalCost,starts,eq,Reservation.launches]
    omega
  · exact Nat.le_add_left _ _

theorem verified_work (f : Family C T W S K α) (c : C) (ev : Evidence β)
    (x : HistoryRead.Observation β) (present : ev.capture = some x)
    (v : BudgetProjection.Witness β)
    (ok : BudgetProjection.verify (f.selected c) (f.program c) ev.journal ev.provider x = some v) :
    work f c ev = WorkStops.CPU.allowance workers v.2.2.components v.2.2.components (v.2.2.rounds + 3) +
      cpu (lastBatch (f.program c) (Chronology.seen ev.journal)) := by
  obtain ⟨t,h,d⟩ := v
  have events := (HistoryRead.checks (BudgetProjection.checked ok).1).2.1
  rw [work,present,supplement,ite_eq_left events,Nat.add_zero,completeCost,(verified_cost ok).2.1]

def spare (f : Family C T W S K α) (c : C) (ev : Evidence β) := cpuLimit - work f c ev
def overrun (f : Family C T W S K α) (c : C) (ev : Evidence β) := work f c ev - cpuLimit

/-- Conserve the CPU allocation on the complete population. Even on
malformed data this identity records the overrun instead of clipping it. -/
theorem population_balance (f : Family C T W S K α) (cs : Finset C) (obs : C → Evidence β) :
    total cs obs (work f) + total cs obs (spare f) +
      cs.card * (54 * localPrice + cpuOverlap workers 54 5 + MeasuredBudget.publicRoom) =
      cs.card * 2^69 + total cs obs (overrun f) := by
  have keep : cpuLimit + (54 * localPrice + cpuOverlap workers 54 5 +
      MeasuredBudget.publicRoom) = 2^69 := by
    rw [cpuLimit,← MeasuredBudget.full_ledger.1,← Nat.add_assoc,← Nat.add_assoc]
    exact MeasuredBudget.full_ledger.2.2.2
  have each : total cs obs (work f) + total cs obs (spare f) =
      cs.card * cpuLimit + total cs obs (overrun f) := by
    unfold total
    rw [← Finset.sum_add_distrib,← smul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold spare overrun
    omega
  rw [each,add_right_comm,← Nat.mul_add,keep]

/-! ## Executable outside covers from the original journal -/

abbrev Code := List NativeSampler.DrawLayout.Word × Bool × Nat × List Nat

def address (j : Request) := NativeSampler.DrawLayout.input j.1 j.2

theorem address_inj : Function.Injective address := by
  intro x y h
  obtain ⟨s,n⟩ := NativeSampler.DrawLayout.input_injective h
  exact Prod.ext s n

/-- Keep the physical ten-word input, mode, raw work word and raw lane.
The memory projection uses the additive column, the lookup its first lane. -/
def code (u : Tag Request) : Code :=
  (address u.1, match u.2 with
    | .inl a => (true,a.1.val,NativeSampler.words a.2)
    | .inr a => (false,a.1.val,a.2.val))

theorem code_inj : Function.Injective code := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  have keys : address j = address k := congrArg Prod.fst h
  obtain rfl := address_inj keys
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨w,l⟩ := a
    obtain ⟨v,r⟩ := b
    have hw : w.val = v.val := congrArg (fun x : Code => x.2.2.1) h
    have hl : NativeSampler.words l = NativeSampler.words r :=
      congrArg (fun x : Code => x.2.2.2) h
    have ww : w = v := Fin.ext hw
    have ll : l = r := NativeSampler.words_injective _ hl
    rw [ww,ll]
  · have bad : true = false := congrArg (fun x : Code => x.2.1) h
    contradiction
  · have bad : false = true := congrArg (fun x : Code => x.2.1) h
    contradiction
  · obtain ⟨w,l⟩ := a
    obtain ⟨v,r⟩ := b
    have hw : w.val = v.val := congrArg (fun x : Code => x.2.2.1) h
    have hl : l.val = r.val := congrArg (fun x : Code => x.2.2.2) h
    have ww : w = v := Fin.ext hw
    have ll : l = r := Subtype.ext hl
    rw [ww,ll]

def readCode : Request × Visible → Option Code
  | (_,.word _) => none
  | (j,.lookup x) => some (address j,false,x.1,x.2.1)
  | (j,.memory x) => some (address j,true,x.1,NativeSampler.words x.2.2)

def fullRows (rs : Journal) := (Chronology.seen rs).filterMap readCode

def names (rs : Journal) := (fullRows rs).toFinset

def exposes (rs : Journal) (j : Request) : Prop :=
  ∃ x u, (j,x) ∈ Chronology.seen rs ∧ readCode (j,x) = some u

/-- All occurrences, including a late repeat, reflect the same answer.
A word alone cannot enter the set of fully exposed names. -/
theorem visible_name (s : Scenario Request K) (g : VectorTable Request)
    (j : Request) (x : Visible) (u : Code)
    (seen : (j,x) ∈ visible s (trace s g))
    (full : readCode (j,x) = some u) :
    code (LocalPrices.tagAt s g j) = u := by
  let read := fun (k : Request) (d : Read) => WorkView.reveal (mode s k) d (g k).val
  have run : visible s (trace s g) = play s.next read s.fuel [] :=
    WorkView.simulate (mode s) s.next (fun k => (g k).val) read (fun _ _ => rfl) _ []
  have past (q : Nat) (h : Seen Request)
      (init : (j,x) ∈ h → ∃ d, x = read j d)
      (found : (j,x) ∈ play s.next read q h) : ∃ d, x = read j d := by
    induction q generalizing h with
    | zero => exact init found
    | succ q ih =>
      rw [play] at found
      cases step : s.next h with
      | none => rw [step] at found; exact init found
      | some p =>
        obtain ⟨k,d⟩ := p
        rw [step] at found
        refine ih _ ?_ found
        intro mem
        rcases List.mem_cons.mp mem with eq | old
        · obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
          exact ⟨d,eq⟩
        · exact init old
  rw [run] at seen
  obtain ⟨d,rfl⟩ := past _ [] (by simp) seen
  cases d <;> cases m : mode s j <;>
    simp only [read,m,WorkView.reveal,readCode,reduceCtorEq,Option.some.injEq] at full
  · simp only [LocalPrices.tagAt,m]
    exact full
  · simp only [LocalPrices.tagAt,m,↓reduceIte]
    exact full

theorem represented (s : Scenario Request K) (g : VectorTable Request)
    (rs : Journal) (j : Request) (same : visible s (trace s g) = Chronology.seen rs)
    (hit : exposes rs j) : code (LocalPrices.tagAt s g j) ∈ names rs := by
  obtain ⟨x,u,mem,eq⟩ := hit
  rw [visible_name s g j x u (same.symm ▸ mem) eq]
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨(j,x),mem,eq⟩)

/-- No success test is needed to use a finite cover. A spurious row
can enlarge a bill but cannot discharge a missing name by fiat. -/
def registered (i : Selection W) : Bool :=
  decide (List.ofFn (receiptId i.batch) ≠ List.ofFn V33.NativeRoute.zero ∧
    i.ctx.active = true ∧ V33.NativeRoute.readAt i.db (V33.NativeRoute.prior i.ctx)
      (NativeChain.Boundary.typed (receiptId i.batch)) = some true)

theorem registered_iff (i : Selection W) :
    registered i = true ↔ LocalPrices.indexed i := by
  simp only [registered,decide_eq_true_eq,Ne,List.ofFn_inj,LocalPrices.indexed]

def wire (i : Selection W) (p : Program S K α) (rs : Journal)
    (bits : Nat) (fallback : Adapter.Reader) : Bool :=
  decide (V33.NativeRoute.Release.output bits fallback
    (FixedInputs.finish i p (Chronology.seen rs)).wire = some (queryBytes i.batch))

theorem wire_iff (i : Selection W) (p : Program S K α) (rs : Journal)
    (bits : Nat) (fallback : Adapter.Reader) (h : Log Request)
    (same : visible (FixedInputs.stopped i p) h = Chronology.seen rs) :
    wire i p rs bits fallback = true ↔ LocalPrices.wireOK i p bits fallback h := by
  have hEq : LocalPrices.chosenOutput i p h = FixedInputs.finish i p (Chronology.seen rs) :=
    congrArg (FixedInputs.finish i p) same
  rw [wire,decide_eq_true_eq,LocalPrices.wireOK,hEq]

/-- Derive both flags from the original replay. No supplied success
flag, guest output assertion or semantic assumption about the hash. -/
theorem replay_flags (f : Family C T W S K α) (obs : C → Evidence β)
    (c : C) (bits : Nat) (fallback : Adapter.Reader) (width : 32 ≤ bits)
    (live : BudgetProjection.replay f obs c ≠ none) :
    registered (f.selected c) = true ∧
    wire (f.selected c) (f.program c) (obs c).journal bits fallback = true := by
  obtain ⟨_,_,o,⟨t,h,d⟩,_,ok,_⟩ := BudgetProjection.replay_stop f obs c live
  have chk := (BudgetProjection.checked ok).1
  obtain ⟨_,run,_,_,_,_,active,entry,_⟩ := HistoryRead.correspondence width fallback chk
  have valid := (ReleaseStream.cpu_checked run).1
  obtain ⟨reply,tag,nz,_⟩ :=
    ReleaseReadback.layout (ReleaseStream.inspect_stream width fallback valid).1
  rw [tag] at entry
  rw [registered_iff,LocalPrices.indexed,wire,decide_eq_true_eq]
  let y := FixedInputs.finish (f.selected c) (f.program c) (Chronology.seen (obs c).journal)
  have keep : y.batch = (f.selected c).batch ∧ y.db = (f.selected c).db ∧ y.ctx = (f.selected c).ctx := by
    dsimp only [y]
    rw [FixedInputs.finish_eq]
    exact ⟨rfl,rfl,rfl⟩
  change y.ctx.active = true at active
  change receiptId y.batch ≠ V33.NativeRoute.zero at nz
  change V33.NativeRoute.readAt y.db (V33.NativeRoute.prior y.ctx)
    (NativeChain.Boundary.typed (receiptId y.batch)) = some true at entry
  change V33.NativeRoute.Release.output bits fallback y.wire = some (queryBytes y.batch) at reply
  rw [keep.1] at nz reply
  rw [keep.2.2] at active
  rw [keep.1,keep.2.1,keep.2.2] at entry
  exact ⟨⟨nz,active,entry⟩,reply⟩

structure Covers where
  extra : Finset Code
  boundary : Finset Code
  transfer : Finset Code

def bill (i : Selection W) (p : Program S K α) (rs : Journal)
    (bits : Nat) (fallback : Adapter.Reader) : Covers :=
  let z := names rs
  let active := registered i
  ⟨z,if active then z else ∅,if active && !wire i p rs bits fallback then z else ∅⟩

/-- Compute three distinct shortfalls before taking maxima. Here and
below a shortfall is a set of unrepresented *tags*, never a count of
failed verifications or a sample of stopped tables. -/
def missing (z : Finset (Tag Request)) (paid : Finset Code) := z.image code \ paid

theorem split_exact (z : Finset (Tag Request)) (paid : Finset Code) :
    z.card + (paid \ z.image code).card = paid.card + (missing z paid).card := by
  have left := Finset.card_sdiff_add_card_inter (z.image code) paid
  have right := Finset.card_sdiff_add_card_inter paid (z.image code)
  rw [Finset.inter_comm paid] at right
  rw [Finset.card_image_of_injective z code_inj] at left
  unfold missing
  omega

theorem split_le (z : Finset (Tag Request)) (paid : Finset Code) :
    z.card ≤ paid.card + (missing z paid).card :=
  (Nat.le_add_right _ _).trans_eq (split_exact z paid)

private theorem mem_tags [Fintype J] {s : Scenario J K} {pick : Log J → J}
    {E : Log J → Prop} {x : Tag J} :
    x ∈ LocalPrices.tags s pick E ↔ ∃ g : VectorTable J, E (trace s g) ∧
      LocalPrices.tagAt s g (pick (trace s g)) = x := by
  simp only [LocalPrices.tags,Finset.mem_image,Finset.mem_filter,tables,Finset.mem_univ,true_and]

/-- Characterize the remaining event without any coverage premise. -/
theorem missing_iff (s : Scenario Request K) (pick : Log Request → Request)
    (E : Log Request → Prop) (paid : Finset Code) (u : Code) :
    u ∈ missing (LocalPrices.tags s pick E) paid ↔
      u ∉ paid ∧ ∃ g : VectorTable Request, E (trace s g) ∧
        code (LocalPrices.tagAt s g (pick (trace s g))) = u := by
  rw [missing,Finset.mem_sdiff]
  constructor
  · rintro ⟨mem,out⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨g,hg,rfl⟩ := mem_tags.mp hx
    exact ⟨out,g,hg,rfl⟩
  · rintro ⟨out,g,event,rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨_,mem_tags.mpr ⟨g,event,rfl⟩,rfl⟩,out⟩

section One
variable (i : Selection W) (p : Program S K α) (rs : Journal)
    (bits : Nat) (fallback : Adapter.Reader) (a : Assignment) (valid : Digest → Prop)

local notation "stopGame" => FixedInputs.stopped i p
local notation "invoice" => bill i p rs bits fallback

/-- The caller may choose a key never read, or only probed. Such a
choice is not certified by a match on the visible history alone. -/
def unexposed (s : Scenario Request K) (rs : Journal) (pick : Log Request → Request)
    (h : Log Request) : Prop :=
  visible s h ≠ Chronology.seen rs ∨ ¬ exposes rs (pick h)

theorem extra_left {u : Code}
    (m : u ∈ missing (LocalPrices.extraTags i p a) (invoice).extra) :
    ∃ g : VectorTable Request,
      let h := trace stopGame g
      p.extra h = true ∧ unexposed stopGame rs a.extraPick h ∧
      code (LocalPrices.tagAt stopGame g (a.extraPick h)) = u := by
  obtain ⟨out,g,yes,eq⟩ := (missing_iff stopGame a.extraPick
    (fun h => p.extra h = true) (invoice).extra u).mp m
  refine ⟨g,yes,or_iff_not_imp_left.mpr ?_,eq⟩
  intro agree hit
  rw [← eq] at out
  exact out (represented stopGame g rs _ (not_not.mp agree) hit)

theorem boundary_left {u : Code}
    (m : u ∈ missing (LocalPrices.boundaryTags i p valid a bits fallback) (invoice).boundary) :
    ∃ g : VectorTable Request,
      let h := trace stopGame g
      LocalPrices.boundaryCheck i p valid bits fallback h ∧
      unexposed stopGame rs a.boundaryPick h ∧
      code (LocalPrices.tagAt stopGame g (a.boundaryPick h)) = u := by
  obtain ⟨out,g,yes,eq⟩ := (missing_iff stopGame a.boundaryPick
    (LocalPrices.boundaryCheck i p valid bits fallback) (invoice).boundary u).mp m
  have active := (registered_iff i).mpr yes.2.1
  simp [bill,active] at out
  refine ⟨g,yes,or_iff_not_imp_left.mpr ?_,eq⟩
  intro agree hit
  rw [← eq] at out
  exact out (represented stopGame g rs _ (not_not.mp agree) hit)

theorem transfer_left {u : Code}
    (m : u ∈ missing (LocalPrices.transferTags i p a bits fallback) (invoice).transfer) :
    ∃ g : VectorTable Request,
      let h := trace stopGame g
      LocalPrices.transportCheck i p bits fallback h ∧
      unexposed stopGame rs a.transferPick h ∧
      code (LocalPrices.tagAt stopGame g (a.transferPick h)) = u := by
  obtain ⟨out,g,yes,eq⟩ := (missing_iff stopGame a.transferPick
    (LocalPrices.transportCheck i p bits fallback) (invoice).transfer u).mp m
  refine ⟨g,yes,or_iff_not_imp_left.mpr ?_,eq⟩
  intro agree hit
  have same := not_not.mp agree
  have active := (registered_iff i).mpr yes.1
  have off : wire i p rs bits fallback = false :=
    Bool.eq_false_iff.mpr fun ok => yes.2 ((wire_iff i p rs bits fallback _ same).mp ok)
  simp [bill,active,off] at out
  rw [← eq] at out
  exact out (represented stopGame g rs _ same hit)

/-- The fixed public decision can discharge two entire channels. -/
theorem inactive (no : registered i = false) :
    LocalPrices.boundaryTags i p valid a bits fallback = ∅ ∧
    LocalPrices.transferTags i p a bits fallback = ∅ := by
  have absent : ¬ LocalPrices.indexed i := fun h =>
    Bool.false_ne_true (no.symm.trans ((registered_iff i).mpr h))
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    intro x mem
    obtain ⟨g,hg,_⟩ := mem_tags.mp mem
    exact absent hg.2.1
  · apply Finset.eq_empty_of_forall_notMem
    intro x mem
    obtain ⟨g,hg,_⟩ := mem_tags.mp mem
    exact absent hg.1

/-- On wire agreement, even a selector outside the history cannot
contribute a transfer tag from a matching transcript. -/
theorem different_only (pass : wire i p rs bits fallback = true) :
    LocalPrices.transferTags i p a bits fallback =
      LocalPrices.tags stopGame a.transferPick (fun h =>
        LocalPrices.transportCheck i p bits fallback h ∧
          visible stopGame h ≠ Chronology.seen rs) := by
  have eq : LocalPrices.transportCheck i p bits fallback =
      (fun h => LocalPrices.transportCheck i p bits fallback h ∧
        visible stopGame h ≠ Chronology.seen rs) := by
    funext h
    apply propext
    exact ⟨fun yes => ⟨yes,fun same =>
      yes.2 ((wire_iff i p rs bits fallback h same).mp pass)⟩,And.left⟩
  exact congrArg (LocalPrices.tags stopGame a.transferPick) eq

end One

/-! ## Price per coin first, then take three maxima and three ceilings -/

structure Counts where
  extra : Nat
  boundary : Nat
  transfer : Nat

def perCoin (f : Family C T W S K α) (obs : C → Evidence β)
    (bits : Nat) (fallback : Adapter.Reader) (c : C) : Covers :=
  bill (f.selected c) (f.program c) (obs c).journal bits fallback

def prices (cs : Finset C) (b : C → Covers) (left : C → Counts) : Nat :=
  ReceiptCoverage.outside
    (cs.sup fun c => (b c).extra.card + (left c).extra)
    (cs.sup fun c => (b c).boundary.card + (left c).boundary)
    (cs.sup fun c => (b c).transfer.card + (left c).transfer)

/-- The three remaining sets, before any cardinality bound. Their
members have the witnesses given by extra_left, boundary_left and
transfer_left. No classification of a sampled outcome as typical. -/
noncomputable def residual (f : Family C T W S K α) (valid : Digest → Prop)
    (a : C → Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (b : C → Covers) (c : C) : Counts :=
  let i := f.selected c
  let p := f.program c
  ⟨(missing (LocalPrices.extraTags i p (a c)) (b c).extra).card,
   (missing (LocalPrices.boundaryTags i p valid (a c) bits fallback) (b c).boundary).card,
   (missing (LocalPrices.transferTags i p (a c) bits fallback) (b c).transfer).card⟩

def Bounds (cs : Finset C) (need left : C → Counts) : Prop :=
  ∀ c ∈ cs, (need c).extra ≤ (left c).extra ∧
    (need c).boundary ≤ (left c).boundary ∧ (need c).transfer ≤ (left c).transfer

theorem dominates (f : Family C T W S K α) (valid : Digest → Prop)
    (cs : Finset C) (a : C → Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (b : C → Covers) (left : C → Counts)
    (h : Bounds cs (residual f valid a bits fallback b) left) :
    ReceiptCoverage.actualDebit f valid cs a bits fallback ≤ prices cs b left := by
  unfold prices
  apply ReceiptCoverage.actualDebit_le
  constructor
  · intro c hc
    refine (split_le _ (b c).extra).trans ?_
    exact (Nat.add_le_add_left (h c hc).1 _).trans
      (Finset.le_sup (f := fun k => (b k).extra.card + (left k).extra) hc)
  · intro c hc
    refine (split_le _ (b c).boundary).trans ?_
    exact (Nat.add_le_add_left (h c hc).2.1 _).trans
      (Finset.le_sup (f := fun k => (b k).boundary.card + (left k).boundary) hc)
  · intro c hc
    refine (split_le _ (b c).transfer).trans ?_
    exact (Nat.add_le_add_left (h c hc).2.2 _).trans
      (Finset.le_sup (f := fun k => (b k).transfer.card + (left k).transfer) hc)

theorem exact_residual_bound (f : Family C T W S K α) (valid : Digest → Prop)
    (cs : Finset C) (a : C → Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (obs : C → Evidence β) :
    let b := perCoin f obs bits fallback
    ReceiptCoverage.actualDebit f valid cs a bits fallback ≤
      prices cs b (residual f valid a bits fallback b) :=
  dominates f valid cs a bits fallback _ _ (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)

section Population
variable [DecidableEq U]
  (labels : C → T) (jobs : T → Bound U)
  (build : C → App U → FixedExecution.Engine B K α)
  (obs : C → Evidence β) (slot : C → Option Nat)
  (bits : Nat) (fallback : Adapter.Reader) (raw : C → ReleaseIndependent.Readback)
  (result : C → Result) (qs : List (Command U)) (cs : Finset C)

local notation "fam" => FixedExecution.family labels jobs build
local notation "bills" => perCoin fam obs bits fallback

/-- Executable residual-cap test. The caller provides per-coin raw
capacities for the three missing sets, never a total spending number. -/
def assess (left : C → Counts) : Bool :=
  let xs := prepare qs
  let faults := cs.filter fun c =>
    (checkAt labels jobs build obs xs slot bits fallback raw result c).review = true
  ReleaseIndependent.fits cs.card faults.card (prices cs bills left)

local notation "test" => assess labels jobs build obs slot bits fallback raw result qs cs

theorem assess_iff (left : C → Counts) :
    test left = true ↔ ReceiptCoverage.countsFit cs.card
      (AcceptedClasses.audit fam obs cs (AcceptedClasses.collect qs) result).card
      (prices cs bills left) :=
  ReleaseIndependent.fits_iff labels jobs build obs slot bits fallback raw result qs cs _

/-- Expand the test into the whole population ledger. Under-cap starts
leave reserved capacity, and an over-cap receipt is never used to
infer a rebate. Overrun occurs on the right only as the correction for
truncated natural subtraction in population_balance. -/
theorem whole_ledger (left : C → Counts) :
    test left = true ↔
      total cs obs (work fam) + total cs obs (spare fam) +
        cs.card * (54 * localPrice + cpuOverlap workers 54 5) +
        prices cs bills left * cs.card +
        (AcceptedClasses.audit fam obs cs (AcceptedClasses.collect qs) result).card * 2^209 ≤
      cs.card * 2^69 + total cs obs (overrun fam) := by
  rw [assess_iff,ReceiptCoverage.countsFit,← population_balance fam cs obs,
    Nat.mul_add cs.card (54 * localPrice + cpuOverlap workers 54 5),
    Nat.mul_comm MeasuredBudget.publicRoom cs.card]
  omega

/-- Optional, stronger cross-check. Put the full CPU cost on the
left, including any overrun, and allow no refund for unused slots.
On data without an overrun this is exactly the original count check. -/
def joint (left : C → Counts) : Bool :=
  let xs := prepare qs
  let faults := cs.filter fun c =>
    (checkAt labels jobs build obs xs slot bits fallback raw result c).review = true
  decide (total cs obs (work fam) + total cs obs (spare fam) +
    cs.card * (54 * 86610991180939264 + 102780285380198401) +
    prices cs bills left * cs.card + faults.card * 2^209 ≤ cs.card * 2^69)

theorem joint_eq (left : C → Counts) :
    joint labels jobs build obs slot bits fallback raw result qs cs left = true ↔
      total cs obs (work fam) + total cs obs (spare fam) +
        cs.card * (54 * localPrice + cpuOverlap workers 54 5) +
        prices cs bills left * cs.card +
        (AcceptedClasses.audit fam obs cs (AcceptedClasses.collect qs) result).card * 2^209 ≤
      cs.card * 2^69 := by
  simp only [joint,decide_eq_true_eq,MeasuredBudget.mixed.1,MeasuredBudget.full_ledger.2.2.1,
    ReleaseIndependent.audit_eq]

theorem joint_link (left : C → Counts) :
    (joint labels jobs build obs slot bits fallback raw result qs cs left = true →
      test left = true) ∧
    (total cs obs (overrun fam) = 0 → (test left = true →
      joint labels jobs build obs slot bits fallback raw result qs cs left = true)) := by
  rw [joint_eq,whole_ledger]
  exact ⟨fun h => h.trans (Nat.le_add_right _ _),fun zero h => by rwa [zero,Nat.add_zero] at h⟩

open scoped Classical

theorem receipt (valid : Digest → Prop) (a : C → Assignment) (left : C → Counts)
    (live : cs.Nonempty)
    (uncovered : Bounds cs (residual fam valid a bits fallback bills) left)
    (paid : test left = true) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (model valid)
        (observation (jobs (labels c)).guest (result c))).card * 2^140 ≤ cs.card := by
  have h := (assess_iff labels jobs build obs slot bits fallback raw result qs cs left).mp paid
  have cost := dominates fam valid cs a bits fallback bills left uncovered
  exact AcceptedClasses.production obs cs result labels jobs build qs valid a bits fallback live
    (ReceiptCoverage.countsFit_mono le_rfl cost h)

/-- Substitution of the actual remaining sets eliminates even the cap
premise. Computing their cardinalities still requires all-table work. -/
theorem receipt_exact (valid : Digest → Prop) (a : C → Assignment)
    (live : cs.Nonempty)
    (paid : test (residual fam valid a bits fallback bills) = true) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (model valid)
        (observation (jobs (labels c)).guest (result c))).card * 2^140 ≤ cs.card :=
  receipt labels jobs build obs slot bits fallback raw result qs cs valid a _ live
    (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩) paid

end Population

/-! ## Isolated registered Unrolled memory input

Read the original owner, reservation/event pair, challenges and worker
observations. This is an optional local diagnostic. Failed parses yield
none and never delete a coin or remove its start from either ledger.
-/
section Memory
open WorkStops.Emission.CommitmentBook.App
  (View Run decode seed readRun replay owner_count launch_words epilogue split_replay
    exact_workers config registerJoin canonical_owner)
open NC4.Sidecar (Words)
open NC4.Sparse (Byte)
open Sequence.Observed (Observation)

def pieces (x : View) := x.main.length + 1 + 1 + x.rest.length

structure MemoryBill where
  components : Nat
  passes : List (Option Nat)
  workerCost : Nat
  reservation : Nat

def memoryBill (n : Nat) (ps : List (Option Nat)) : MemoryBill :=
  ⟨n,ps,(ps.filterMap id).length * (729 * (n * 2^27 + 33) * 2^19),startCost (.memory n)⟩

def read5757 (ws : Words) (st ev : List Byte) (out : Words)
    (obs : List Observation) : Option MemoryBill :=
  (WorkStops.Emission.CommitmentBook.App.decode ws).bind fun x =>
    (readRun st ev).bind fun r =>
      if WorkStops.Emission.CommitmentBook.App.replay
        (WorkStops.Emission.CommitmentBook.App.seed x) r st ev out obs then
        some (memoryBill (pieces x) r.passing) else none

/-- The owner supplies the count. The worker scan supplies the entire
pass vector, including any pass that did not win publication. The
identity with Run.total holds independently of its job metadata.
This does not construct the job's geometry or its Realizes proof. -/
theorem from_packets {ws out : Words} {st ev : List Byte} {obs : List Observation}
    {b : MemoryBill} (ok : read5757 ws st ev out obs = some b) :
    registerJoin ws = true ∧ b.components = 11 ∧ b.passes.length = 2 ∧
    1 ≤ (b.passes.filterMap id).length ∧ (b.passes.filterMap id).length ≤ 2 ∧
    b.workerCost ≤ 1128573944346968064 ∧ b.reservation = 108343098657308934144 ∧
    ∃ (x : View) (r : Run) (os : List Sequence.Observed.Op),
      WorkStops.Emission.CommitmentBook.App.decode ws = some x ∧ readRun st ev = some r ∧
      WorkStops.Emission.CommitmentBook.App.replay (WorkStops.Emission.CommitmentBook.App.seed x) r st ev out obs = true ∧
      obs = .start 0 :: (os.map Observation.work ++ epilogue (WorkStops.Emission.CommitmentBook.App.seed x) r) ∧
      Sequence.Observed.passing 2 (Sequence.Observed.packets os) = b.passes ∧
      b.reservation = startCost (WorkStops.Emission.CommitmentBook.App.config (WorkStops.Emission.CommitmentBook.App.seed x)).header.charge ∧
      ∀ j : Meter.Job Request,
        b.workerCost = WorkStops.Run.total
          ⟨j,Sequence.Observed.passing 2 (Sequence.Observed.packets os),
            .memory (pieces x * 2^27 + 33)⟩ := by
  unfold read5757 at ok
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,hr,yes⟩ := Option.bind_eq_some_iff.mp rest
  rw [Option.ite_none_right_eq_some,Option.some.injEq] at yes
  obtain ⟨pass,rfl⟩ := yes
  obtain ⟨draw,os,record,good,_⟩ := split_replay pass
  obtain ⟨_,_,reports,_⟩ := exact_workers good
  obtain ⟨_,_,_,_,len,hit,_⟩ := launch_words draw
  have n : pieces x = 11 := (owner_count hx).1
  have lo : 1 ≤ (r.passing.filterMap id).length :=
    List.length_pos_of_mem (List.mem_filterMap.mpr
      ⟨some r.winner.toNat,hit,rfl⟩ : r.winner.toNat ∈ r.passing.filterMap id)
  have hi := (List.length_filterMap_le id r.passing).trans_eq len
  refine ⟨(canonical_owner hx).2.1,n,len,lo,hi,?_,?_,x,r,os,hx,hr,pass,record,reports,?_,?_⟩
  · change (r.passing.filterMap id).length * (729 * (pieces x * 2^27 + 33) * 2^19) ≤ _
    rw [n]
    exact Nat.mul_le_mul_right (729 * (11 * 2^27 + 33) * 2^19) hi
  · exact (congrArg (fun k => startCost (.memory k)) n).trans (by decide +kernel)
  · exact congrArg (fun k => startCost (.memory k)) n
  · intro j
    rw [reports]
    rfl

end Memory

/-! ## Pinned finite controls

The two local registrations are from the historical terminal test. Their
concatenation below is an inventory only. It makes no assertion about
intervening calls, a common schedule, or a registered release.
-/

/-- Reconstruct the physical request from each entry's own arguments.
A worker-local nonce alone is not a key shared across launches. -/
def physical (r : Chronology.Record J) : Chronology.Record Request :=
  ⟨⟨r.read.args.request,r.read.args,r.read.reading,r.read.discarded⟩,r.starts⟩

def window (x : ReaderChecks.Registration) : Journal :=
  (x.prior ++ x.after).map physical

def historical := window ReaderChecks.primary ++ window ReaderChecks.secondary

def inventory (rs : Journal) : List Nat :=
  [rs.length,(rs.filter fun r => r.read.discarded).length,
   (rs.map fun r => address r.read.key).toFinset.card,
   (fullRows rs).length,(names rs).card,(starts rs).length,
   unifiedStarts rs,journalCost rs,unifiedCost (unifiedStarts rs)]

/-- Reads, discarded reads, distinct addresses, full occurrences,
distinct full names, starts, Unified starts, CPU charge and the
Unified reservation plus reset component (before sheet offers). -/
theorem two_lookups :
    inventory historical = [25,15,17,4,2,2,1,872806981569085440,14709749493264702] := by
  decide +kernel

/-- Synthetic multiplicity control only. Repeating an input doubles
the charged starts and the ordered full visits, not the tag set. -/
theorem twice (rs : Journal) :
    journalCost (rs ++ rs) = 2 * journalCost rs ∧
    (fullRows (rs ++ rs)).length = 2 * (fullRows rs).length ∧
    names (rs ++ rs) = names rs := by
  have rows : fullRows (rs ++ rs) = fullRows rs ++ fullRows rs := by
    simp only [fullRows,Chronology.seen,HashRead.history,List.map_append,
      List.reverse_append,List.filterMap_append]
  refine ⟨?_,?_,?_⟩
  · simp only [journalCost,starts,Chronology.events,List.flatMap_append,
      List.filterMap_append,cpu,List.map_append,List.sum_append,two_mul]
  · rw [rows,List.length_append,two_mul]
  · simp [names,rows]

/-- At two reads the worker has already consumed the full start cost.
There is no six-limb cell yet. At three reads there is exactly one.
The retry rule and payload are the pinned controls, not a deployment. -/
theorem secondary (i : Selection W) :
    let p := FixedInputs.Retry.program
    let rs := BudgetProjection.secondary
    confirm i p rs = true ∧ confirm i p (rs.take 2) = false ∧
    completeCost p rs = 436403490784542720 ∧
    journalCost (rs.take 2) = 436403490784542720 ∧
    fullRows (rs.take 2) = [] ∧ fullRows rs = [code LocalPrices.Secondary.tag] := by
  intro p rs
  have good := (BudgetProjection.secondary_audit i).1
  have short := (BudgetProjection.secondary_audit i).2.1
  rw [BudgetProjection.audit_eq,← GuestPublication.audit_exact] at good short
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change confirm i FixedInputs.Retry.program BudgetProjection.secondary = true
    rw [confirm,good,starts,(BudgetProjection.secondary_audit i).2.2.2]
    decide +kernel
  · change confirm i FixedInputs.Retry.program (BudgetProjection.secondary.take 2) = false
    rw [confirm,short,Bool.false_and]
  · exact (joined_cost p rs FixedInputs.Retry.joined).trans (by rfl)
  · rfl
  · rfl
  · change fullRows BudgetProjection.secondary = _
    simp only [fullRows,BudgetProjection.secondary_stop i,FixedInputs.Retry.secondary_run i]
    rfl

/-- An exact, nonempty witnessed tag set from that same physical input.
This is the seven-word window price. It is not an extra fault. -/
theorem secondary_image (i : Selection W) (g : VectorTable Request) :
    let s := FixedInputs.stopped i FixedInputs.Retry.program
    let z := LocalPrices.tags s (fun _ => LocalPrices.Secondary.request)
      (fun h => LocalPrices.Secondary.window (visible s h))
    z.image code = names BudgetProjection.secondary ∧
      ReceiptCoverage.tagUnits (names BudgetProjection.secondary).card = 1 := by
  intro s z
  have single : z = {LocalPrices.Secondary.tag} := (LocalPrices.Secondary.projected i g).1
  have rows := (secondary i).2.2.2.2.2
  simp [names,rows,single,ReceiptCoverage.tagUnits]

theorem retry_extra (i : Selection W) (a : Assignment) :
    LocalPrices.extraTags i FixedInputs.Retry.program a = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x mem
  obtain ⟨g,hg,_⟩ := mem_tags.mp mem
  have impossible : false = true := hg
  contradiction

#print axioms startCost
#print axioms cpu
#print axioms lookup_price
#print axioms cpu_eq
#print axioms cpu_perm
#print axioms attemptCost
#print axioms attempts_eq
#print axioms starts
#print axioms journalCost
#print axioms journal_eq
#print axioms runs_le
#print axioms cpuLimit
#print axioms cpu_le
#print axioms all_tables
#print axioms verified_cost
#print axioms lastBatch
#print axioms settled
#print axioms completeCost
#print axioms complete_eq
#print axioms gate_projection
#print axioms stopped_jobs
#print axioms observed_jobs
#print axioms confirm
#print axioms confirm_stop
#print axioms confirmed_jobs
#print axioms joined_cost
#print axioms unifiedStarts
#print axioms postCost
#print axioms post_eq
#print axioms unifiedCost
#print axioms localBill
#print axioms local_split
#print axioms local_exact
#print axioms total
#print axioms by_label
#print axioms supplement
#print axioms work
#print axioms attempts_le
#print axioms verified_work
#print axioms spare
#print axioms overrun
#print axioms population_balance
#print axioms Code
#print axioms address
#print axioms address_inj
#print axioms code
#print axioms code_inj
#print axioms readCode
#print axioms fullRows
#print axioms names
#print axioms exposes
#print axioms visible_name
#print axioms represented
#print axioms registered
#print axioms registered_iff
#print axioms wire
#print axioms wire_iff
#print axioms replay_flags
#print axioms Covers
#print axioms bill
#print axioms missing
#print axioms split_exact
#print axioms split_le
#print axioms missing_iff
#print axioms unexposed
#print axioms extra_left
#print axioms boundary_left
#print axioms transfer_left
#print axioms inactive
#print axioms different_only
#print axioms Counts
#print axioms perCoin
#print axioms prices
#print axioms residual
#print axioms Bounds
#print axioms dominates
#print axioms exact_residual_bound
#print axioms assess
#print axioms assess_iff
#print axioms whole_ledger
#print axioms joint
#print axioms joint_eq
#print axioms joint_link
#print axioms receipt
#print axioms receipt_exact
#print axioms pieces
#print axioms MemoryBill
#print axioms memoryBill
#print axioms read5757
#print axioms from_packets
#print axioms physical
#print axioms window
#print axioms historical
#print axioms inventory
#print axioms two_lookups
#print axioms twice
#print axioms secondary
#print axioms secondary_image
#print axioms retry_extra

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseDebits
