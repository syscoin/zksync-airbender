import NativeWorkMeasuredBudget
import NativeWorkReaderChecks
import NativeWorkFixedInputs
import NativeWorkTranscriptSteps

/-!
Project measured outcomes into the FF09 ledger. The observed result is an
independent argument, including on failure of every replay check. A replay
can certify a reported return, but cannot remove it from the denominator.

The fixed-input program keeps the modeled public ticket even at an abort.
The split construction below is an existence proof for the R6 interface.
The accounting and replay test do not materialize that tree.

The log comparison uses only usable visible values. Deployment, log
provenance and the choice of request routing remain external.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.BudgetProjection
open Finset WorkView WorkStops.CPU Bridge NativeChain NativeReceiptBudget
open NativeSampler.DrawLayout.Paired
open PublicMass (Box Cell Split Tracks Certified Reports Ticket den)
open FixedInputs (Family Program Selection)
open MeasuredBudget (Run LocalEvidence)
open ResidualPrices (ReturnData exceptions boundReturn missing)
open V33.NativeRoute.Finalized (Provider)
open Integrated (quota)
open V33.Guest (key)
open scoped Classical
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  ReleaseReadback.model RetainedEpilogue.Unified.Statement.hash

variable {W S K α β C L J A : Type} {e : Nat}

/-! Build a split certificate in the original PublicMass language.
A branch where requests agree needs no split, even if replies differ.
Each genuinely ambiguous request splits the current box into two
strictly smaller populations. Neither branch drops its unobserved stops. -/
section Splits

private theorem shrink (b : Box e) (i : Cell e) (n : Nat) (side : Bool)
    (f : Table e) (inside : b.Holds f) (opp : decide ((PublicMass.read f i).val < n) ≠ side) :
    (b.cut i n side).rows.card < b.rows.card := by
  apply card_lt_card
  refine ⟨fun g hg => mem_filter.mpr ⟨mem_univ _,((b.split i n side g).mp
    (mem_filter.mp hg).2).1⟩,fun incl => ?_⟩
  exact opp ((b.split i n side f).mp
    (mem_filter.mp (incl (mem_filter.mpr ⟨mem_univ _,inside⟩))).2).2

private theorem split_rows (b : Box e) (q : Table e → Option A)
    (varies : ¬ ∃ a, ∀ f, b.Holds f → q f = a) :
    ∃ (i : Cell e) (n : Nat), (b.cut i n true).rows.card < b.rows.card ∧
      (b.cut i n false).rows.card < b.rows.card := by
  have bad : ∀ a, ∃ f, b.Holds f ∧ q f ≠ a := by
    intro a
    by_contra! h
    exact varies ⟨a,h⟩
  obtain ⟨f,hf,_⟩ := bad none
  obtain ⟨g,hg,hne⟩ := bad (q f)
  have diff : ∃ i : Cell e, (PublicMass.read g i).val ≠ (PublicMass.read f i).val := by
    by_contra! same
    exact hne (congrArg q (funext fun x => funext fun j => Fin.ext (same (x,j))))
  obtain ⟨i,hi⟩ := diff
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨i,(PublicMass.read f i).val,shrink b i _ true f hf (by simp),
      shrink b i _ false g hg (by simp [h])⟩
  · exact ⟨i,(PublicMass.read g i).val,shrink b i _ true g hg (by simp),
      shrink b i _ false f hf (by simp [h])⟩

private theorem build (s : Scenario J K) (out : Seen J → A)
    (same : ∀ h, out [] = out h) (cap : Nat) (b : Box e) (size : b.rows.card ≤ cap)
    (fuel : Nat) (h : Table e → Seen J) :
    ∃ t : Split e A, Tracks s out Eq b fuel h t ∧ t.depth ≤ cap := by
  induction cap using Nat.strong_induction_on generalizing b fuel h with
  | h cap smaller =>
    induction fuel generalizing h with
    | zero =>
      exact ⟨.leaf (out []),.stop (fun _ _ => .inl rfl) (fun _ _ => same _),Nat.zero_le _⟩
    | succ n ih =>
      by_cases uniform : ∃ a, ∀ f, b.Holds f → s.next (h f) = a
      · obtain ⟨_|⟨j,k⟩,request⟩ := uniform
        · exact ⟨.leaf (out []),.stop (fun f hf => .inr (request f hf)) (fun _ _ => same _),
            Nat.zero_le _⟩
        · obtain ⟨t,rest,depth⟩ := ih (fun f => (j,PublicMass.replyAt s f j k) :: h f)
          exact ⟨t,.step j k request rest,depth⟩
      · obtain ⟨i,z,left,right⟩ := split_rows b (fun f => s.next (h f)) uniform
        obtain ⟨l,lo,dl⟩ := smaller _ (left.trans_le size) _ le_rfl (n+1) h
        obtain ⟨r,hi,dr⟩ := smaller _ (right.trans_le size) _ le_rfl (n+1) h
        exact ⟨.test i z l r,.branch lo hi,
          Nat.succ_le_of_lt (max_lt (dl.trans_lt (left.trans_le size))
            (dr.trans_lt (right.trans_le size)))⟩

theorem certificate (s : Scenario J K) (out : Seen J → A) (same : ∀ h, out [] = out h) :
    ∃ t : Split e A, Certified s out Eq t ∧ t.depth ≤ Fintype.card (Table e) :=
  build s out same _ (Box.start e) (card_le_univ _) s.fuel (fun _ => [])

end Splits


section Fixed
variable (a : Family C L W S K α)
    (joined : ∀ c, Sequence.Joined (FixedInputs.policy (a.program c)) (a.program c).count [])

/-- The very same physical policy, request map, finish and quota in
both interfaces. There is no second choice of selection or guest. -/
def runOf (c : C) : Run K α :=
  ⟨FixedInputs.template (a.selected c) (a.program c),(a.program c).book,(a.program c).select,
    (a.program c).count,joined c⟩

theorem run_eq :
    Run.game ∘ runOf a joined = a.caller ∧ Run.plan ∘ runOf a joined = a.plans := ⟨rfl,rfl⟩

open OptimalSwitch (fixedAt publicAt)
variable (v : Release) (addr : Boundary.Hash)

theorem exact_trees (e : Nat) :
    ∃ trees : C → Split e (Option (Ticket L)), ∀ c,
      Certified (TableMass.stopped a.caller a.plans c)
        (publicAt v addr a.caller a.plans a.tag c) Eq (trees c) ∧
      (trees c).depth ≤ Fintype.card (Table e) := by
  exact Classical.axiomOfChoice fun c => certificate _ _ (a.public_eq v addr c [])

private theorem exact_count [DecidableEq L] (c : C)
    (t : Split e (Option (Ticket L))) (d : Nat) (ticket : Option (Ticket L))
    (cert : Certified (TableMass.stopped a.caller a.plans c)
      (publicAt v addr a.caller a.plans a.tag c) Eq t) (depth : t.depth ≤ d) :
    t.count ticket d = if fixedAt v addr a.caller a.plans a.tag c = ticket then den d else 0 := by
  have pos : 0 < Fintype.card (Table e) :=
    Fintype.card_pos_iff.mpr ⟨pin e RetainedEpilogue.Unified.Statement.hash⟩
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [cert.exact ticket d depth]
  have stable (f : Table e) :
      publicAt v addr a.caller a.plans a.tag c
        (DecisionTransfer.tablePlay e (TableMass.stopped a.caller a.plans c) f) =
        fixedAt v addr a.caller a.plans a.tag c := (a.pointwise v addr c e f).symm
  simp only [stable]
  split <;> rename_i h <;> simp [h,Nat.mul_comm]

/-- In the R6 comparison itself, including the full tagged output,
no sparse witness or histogram is required for these fixed selections. -/
theorem uncovered_zero [DecidableEq L] (cs : Finset C)
    (trees : C → Split e (Option (Ticket L))) (d : Nat)
    (cert : ∀ c ∈ cs, Certified (TableMass.stopped a.caller a.plans c)
      (publicAt v addr a.caller a.plans a.tag c) Eq (trees c))
    (depth : ∀ c ∈ cs, (trees c).depth ≤ d) :
    MeasuredBudget.uncovered cs v addr a.caller a.plans a.tag (fun _ => []) trees d = 0 := by
  rw [MeasuredBudget.uncovered,MeasuredBudget.no_patches,PublicMass.upper]
  apply sum_eq_zero
  intro ticket _
  have eq := sum_congr (s₁ := cs) rfl (fun c hc =>
    exact_count a v addr c (trees c) d ticket (cert c hc) (depth c hc))
  rw [eq,← sum_filter,sum_const,smul_eq_mul,Nat.sub_self]

end Fixed

section Replay
open FixedInputs (game plan policy template status)
variable (i : Selection W) (p : Program S K α)

def machine := Sequence.scenario (template i p) (policy p) p.count

private theorem scan_eq (h : Seen Request) (rs : List (Chronology.Record Request)) :
    Chronology.scan (machine i p) (plan p) h rs =
    Chronology.scan (game i p) (plan p) h rs := by
  induction rs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    rw [Chronology.scan,Chronology.scan,ih]
    rfl

def audit (rs : List (Chronology.Record Request)) : Bool :=
  decide (rs.length ≤ (machine i p).fuel) &&
  ReadCheck.recordsAt id (fun j => some (p.book j.1).slot) rs &&
  Chronology.scan (machine i p) (plan p) [] rs

theorem audit_eq (rs : List (Chronology.Record Request)) :
    audit i p rs = ReadCheck.audit (game i p) (plan p) rs := by
  have slot : (fun j => ((game i p).test j).slot) = fun j => some (p.book j.1).slot := by
    funext j
    change ((p.book j.1).test ((p.book j.1).rows (p.rows j) j.2) j.2).slot = _
    cases p.book j.1 <;> rfl
  rw [audit,ReadCheck.audit,ReadCheck.records,slot,scan_eq]
  rfl

abbrev Witness (β : Type) := Reservation.Output β × ReleaseStream.History × ReleaseStream.Report

/-- Executable replay of the fixed program. The audit needs the slot
at the recorded key, never the unobserved auxiliary table rows. -/
def verify (rs : List (Chronology.Record Request)) (r : Provider)
    (o : HistoryRead.Observation β) : Option (Witness β) :=
  let y := (machine i p).finish (Chronology.seen rs)
  if o.call.requestId = i.batchId ∧ status i p (Chronology.seen rs) = .candidate then
    if audit i p rs = true ∧ Chronology.events rs = Reservation.observed o.attempts ∧
        HistoryRead.batchOK i.guest o.call y.batch = true ∧ HistoryRead.routeOK r y o.call = true
    then (HistoryRead.cpu o.pipeline o.files y.wire y.batch o.used o.attempts).filter fun v =>
      HistoryRead.framesOK o.call.requestId o.frames.reverse v.1.layers v.1.runs.reverse
    else none
  else none

theorem verify_eq (rs : List (Chronology.Record Request)) (r : Provider)
    (o : HistoryRead.Observation β) :
    verify i p rs r o = FixedInputs.checkReturn i p rs r o := by
  unfold verify
  rw [audit_eq]
  rfl


def pack (o : HistoryRead.Observation β) (v : Witness β) : ReturnData β :=
  ⟨o.files,v.2.1,o.used,o.attempts,v.1,v.2.2⟩

abbrev Result := Option (Digest × Digest)
abbrev Journal := List (Chronology.Record Request)

def serialize (z : Result) := z.map fun v => Boundary.payload v.1 v.2

/-- Optional evidence belongs to this occurrence. Absence is allowed.
The independently observed result is never synthesized by this function. -/
def packet (rs : Journal) (r : Provider) (o : Option (HistoryRead.Observation β)) :=
  o.bind fun x => (verify i p rs r x).map (pack x)

def acceptedBytes (rs : Journal) (r : Provider) (o : Option (HistoryRead.Observation β)) :=
  o.bind fun x => (verify i p rs r x).map (fun _ => x.call.core)

def failed (rs : Journal) (r : Provider) (o : Option (HistoryRead.Observation β))
    (z : Result) : Bool :=
  z.isSome && decide (serialize z ≠ acceptedBytes i p rs r o)

variable {i p} {rs : Journal} {r : Provider} {o : HistoryRead.Observation β} {v : Witness β}

theorem checked (ok : verify i p rs r o = some v) :
    HistoryRead.check (game i p) (plan p) rs i.guest r o = some v ∧
    o.call.requestId = i.batchId ∧ status i p (Chronology.seen rs) = .candidate := by
  rw [verify_eq,FixedInputs.checkReturn] at ok
  split at ok
  · exact ⟨ok,by assumption⟩
  contradiction

/-- The CPU and runtime checks imply all eight R5 fields. Width 32 here
only eliminates the auxiliary reader from the correspondence lemma.
The receipt theorem below retains the caller's original width and reader. -/
theorem operational (ok : verify i p rs r o = some v) :
    boundReturn (game i p) (plan p) rs (pack o v) (HistoryRead.fromCore o.call.core) ∧
    serialize (some (pack o v).report.pair) = some o.call.core := by
  obtain ⟨t,h,d⟩ := v
  have chk := (checked ok).1
  obtain ⟨auditOk,events,_,_,cpu,_⟩ := HistoryRead.checks chk
  obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked cpu
  have hit : t ∈ Reservation.returned o.attempts := by rw [only]; simp
  obtain ⟨_,run,_,_,_,_,active,entry,_,core,pair,_⟩ :=
    HistoryRead.correspondence (bits := 32) le_rfl (fun _ => 0) chk
  refine ⟨⟨auditOk,events,scope,hit,run,active,entry,pair⟩,?_⟩
  rw [core,ReleaseStream.Report.value,V33.NativeRoute.copy_exact]
  rfl

theorem bound_iff (ok : verify i p rs r o = some v) (z : Result) :
    boundReturn (game i p) (plan p) rs (pack o v) z ↔ serialize z = some o.call.core := by
  obtain ⟨record,bytes⟩ := operational ok
  constructor
  · rintro ⟨_,_,_,_,_,_,_,eq⟩
    exact (congrArg serialize eq).trans bytes
  · intro h
    rw [HistoryRead.paired h]
    exact record

/-- Exact exceptions on arbitrary external outcomes, not just returns
accepted by the replay. In particular a checker failure never silently
turns a reported pair into a rejection. -/
theorem failed_iff (i : Selection W) (p : Program S K α) (rs : Journal) (r : Provider)
    (o : Option (HistoryRead.Observation β)) (z : Result) :
    failed i p rs r o z = true ↔
    z ≠ none ∧ missing (game i p) (plan p) rs (packet i p rs r o) z := by
  rw [failed,Bool.and_eq_true,Option.isSome_iff_ne_none,decide_eq_true_eq]
  apply and_congr_right
  intro yes
  cases z with
  | none => contradiction
  | some zz =>
    cases o with
    | none => simp [serialize,acceptedBytes,packet,missing]
    | some x =>
      cases hv : verify i p rs r x with
      | none => simp [serialize,acceptedBytes,packet,missing,hv]
      | some v => simp only [acceptedBytes,packet,Option.bind_some,Option.map_some,hv,missing,
          Option.some.injEq,exists_eq_left',bound_iff hv,ne_eq]

/-- The checker's own admitted byte stream. An external delivery channel
may lose a return. Any new or changed return is tested independently. -/
def replayed (i : Selection W) (p : Program S K α) (rs : Journal) (r : Provider)
    (o : Option (HistoryRead.Observation β)) : Result :=
  (acceptedBytes i p rs r o).bind HistoryRead.fromCore

theorem encoded (i : Selection W) (p : Program S K α) (rs : Journal) (r : Provider)
    (o : Option (HistoryRead.Observation β)) :
    serialize (replayed i p rs r o) = acceptedBytes i p rs r o := by
  cases o with
  | none => rfl
  | some x =>
    simp only [replayed,acceptedBytes,Option.bind_some]
    cases hv : verify i p rs r x with
    | none => rfl
    | some v =>
      obtain ⟨⟨_,_,_,_,_,_,_,eq⟩,raw⟩ := operational hv
      exact (congrArg serialize eq).trans raw

theorem failed_exact (i : Selection W) (p : Program S K α) (rs : Journal) (r : Provider)
    (o : Option (HistoryRead.Observation β)) (z : Result) :
    failed i p rs r o z = true ↔ z ≠ none ∧ z ≠ replayed i p rs r o := by
  rw [failed,Bool.and_eq_true,Option.isSome_iff_ne_none,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · intro eq
    unfold replayed
    rw [← eq]
    cases z with
    | none => rfl
    | some zz => exact HistoryRead.paired rfl
  · rintro rfl
    exact encoded _ _ _ _ _

end Replay


section Population

/-- The projection holds neither a claimed return nor a security rate.
The result of the external process remains a separate observation. -/
structure Evidence (β : Type) where
  journal : Journal
  provider : Provider
  capture : Option (HistoryRead.Observation β)

variable (a : Family C L W S K α) (obs : C → Evidence β)

def packets (c : C) :=
  packet (a.selected c) (a.program c) (obs c).journal (obs c).provider (obs c).capture

def replay (c : C) :=
  replayed (a.selected c) (a.program c) (obs c).journal (obs c).provider (obs c).capture

/-- Count one occurrence per external coin. Duplicate byte payloads
on distinct coins must not be deduplicated. -/
def errors (cs : Finset C) (result : C → Result) :=
  (cs.filter fun c => failed (a.selected c) (a.program c) (obs c).journal
    (obs c).provider (obs c).capture (result c) = true).card

theorem exceptions_eq (cs : Finset C) (result : C → Result) :
    exceptions cs a.caller a.plans (Evidence.journal ∘ obs) (packets a obs) result =
      errors a obs cs result := by
  unfold exceptions errors
  congr 1
  ext c
  rw [mem_filter,mem_filter,failed_iff]
  rfl

theorem errors_eq (cs : Finset C) (result : C → Result) :
    errors a obs cs result =
      (cs.filter fun c => result c ≠ none ∧ result c ≠ replay a obs c).card := by
  unfold errors
  congr 1
  ext c
  rw [mem_filter,mem_filter,failed_exact]
  rfl

/-- A successful replay fixes the candidate status at the unique stopped
history. In particular no stale report can certify a later aborted run. -/
theorem replay_stop (c : C) (ok : replay a obs c ≠ none) :
    let i := a.selected c
    let p := a.program c
    let h := fixed (FixedInputs.stopped i p)
    FixedInputs.status i p h = .candidate ∧ Chronology.seen (obs c).journal = h ∧
      ∃ o v, (obs c).capture = some o ∧ verify i p (obs c).journal (obs c).provider o = some v ∧
        replay a obs c = some v.2.2.pair := by
  intro i p h
  change replayed i p _ _ _ ≠ none at ok
  unfold replayed acceptedBytes at ok
  obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr ok)
  obtain ⟨bs,found,_⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨o,mem,get⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v,pass,rfl⟩ := Option.map_eq_some_iff.mp get
  have check := (checked pass).1
  have cap := HistoryRead.capture (bits := 32) le_rfl (fun _ => 0) check
  have stop := FixedInputs.captured_stop i p cap
  have cand := (checked pass).2.2
  rw [stop] at cand
  refine ⟨cand,stop,o,v,mem,pass,?_⟩
  change replayed i p _ _ _ = _
  rw [replayed,acceptedBytes,mem,Option.bind_some,pass,Option.map_some,Option.bind_some]
  exact (operational pass).1.2.2.2.2.2.2.2

/-- For arbitrary reported outcomes, every apparent success on an
unsuccessful stop is charged, whether or not evidence was supplied. -/
theorem unsuccessful (cs : Finset C) (result : C → Result) :
    (cs.filter fun c => result c ≠ none ∧
      FixedInputs.status (a.selected c) (a.program c)
        (fixed (FixedInputs.stopped (a.selected c) (a.program c))) ≠ .candidate).card ≤
      errors a obs cs result := by
  rw [errors_eq]
  refine card_le_card (fun c mem => ?_)
  obtain ⟨hc,ret,bad⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨hc,ret,fun eq => bad (replay_stop a obs c (eq ▸ ret)).1⟩

/-- The admitted channel delivers the checked Core pair or loses it.
The gate may fail. Both outcomes remain in the original population.
This defines a client, never a replacement for observed production results. -/
def deliver (send : C → Bool) (c : C) : Result :=
  if send c then replay a obs c else none

theorem admitted (cs : Finset C) (send : C → Bool) :
    errors a obs cs (deliver a obs send) = 0 := by
  rw [errors_eq,card_eq_zero,filter_eq_empty_iff]
  intro c _
  unfold deliver
  split <;> simp

open ReleaseCertificate (observation)
open ReleaseReadback (model)
variable {bits r₁ r₂ transport : Nat} {fallback : Adapter.Reader}
variable (joined : ∀ c, Sequence.Joined (FixedInputs.policy (a.program c)) (a.program c).count [])

/-- Apply the original MeasuredBudget receipt theorem. The only public
debit beyond the outside estimates is now the count from executable
per-occurrence replays. No histogram, tree, public estimate, packet,
capture proof or success-conditioned denominator is supplied. -/
theorem receipt_140 [DecidableEq L] (valid : Digest → Prop) (width : 32 ≤ bits)
    (cs : Finset C) (live : cs.Nonempty) (result : C → Result) (e : Nat)
    (localData : ∀ c ∈ cs, LocalEvidence (runOf a joined c) (a.input (a.tag c))
      valid bits fallback r₁ r₂ transport)
    (paid : r₁ + r₂ + transport + ReleaseCertificate.cost (errors a obs cs result) cs.card ≤
      MeasuredBudget.publicRoom) :
    0 < cs.card ∧ (cs.filter fun c => wrong (model valid)
      (observation (a.input (a.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  obtain ⟨trees,exactTrees⟩ := exact_trees a (model valid) key e
  have full := fun c (_ : c ∈ cs) => (exactTrees c).1
  have depths := fun c (_ : c ∈ cs) => (exactTrees c).2
  refine MeasuredBudget.receipt_140 (fallback := fallback) (r₁ := r₁) (r₂ := r₂)
    (transport := transport) valid width cs live (runOf a joined) (Evidence.journal ∘ obs)
    (packets a obs) result e a.tag a.input localData (fun _ => []) trees (Fintype.card (Table e))
    (fun c hc => (full c hc).reports) depths ?_
  rw [(run_eq a joined).1,(run_eq a joined).2,
    uncovered_zero a _ _ cs trees _ full depths,exceptions_eq,
    MeasuredBudget.fits_iff _ _ _ _ _ (card_pos.mpr live)]
  exact ⟨paid,Nat.zero_le _⟩

theorem admitted_140 [DecidableEq L] (valid : Digest → Prop) (width : 32 ≤ bits)
    (cs : Finset C) (live : cs.Nonempty) (send : C → Bool) (e : Nat)
    (localData : ∀ c ∈ cs, LocalEvidence (runOf a joined c) (a.input (a.tag c))
      valid bits fallback r₁ r₂ transport)
    (paid : r₁ + r₂ + transport ≤ MeasuredBudget.publicRoom) :
    0 < cs.card ∧ (cs.filter fun c => wrong (model valid)
      (observation (a.input (a.tag c)) (deliver a obs send c))).card * 2^140 ≤ cs.card := by
  refine receipt_140 a obs joined valid width cs live (deliver a obs send) e localData ?_
  have lt := card_pos.mpr live
  rw [admitted,ReleaseCertificate.cost,Nat.zero_mul,Nat.zero_add,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  exact paid

end Population


section Inventory
open FixedInputs (game plan)
variable {i : Selection W} {p : Program S K α} {rs : Journal} {r : Provider}
    {o : HistoryRead.Observation β} {v : Witness β}

theorem registered (ok : verify i p rs r o = some v) :
    ReleaseStream.release ((game i p).finish (Chronology.seen rs)).wire o.files = some v.2.2 := by
  obtain ⟨_,_,_,_,cpu,_⟩ := (operational ok).1
  obtain ⟨pass,id,_⟩ := ReleaseStream.validate_iff.mp (ReleaseStream.cpu_checked cpu).1
  exact Option.filter_eq_some_iff.mpr ⟨pass,(ReleaseStream.registered_iff _).mpr id⟩

/-- Runtime work counts are determined on the fixed stopped caller.
Use the checked reservation for every quota, then specialize in both
directions to identify all three totals without counting nonce trials. -/
theorem inventory (ok : verify i p rs r o = some v) :
    let starts := issued (plan p) (fixed (FixedInputs.stopped i p))
    (starts.map Start.lookupCount).sum = v.2.2.components ∧
    (starts.map Start.size).sum = v.2.2.components ∧
    (starts.map Start.memoryCount).sum = v.2.2.rounds + 3 ∧
    (v.2.2.rounds = 1 ∨ v.2.2.rounds = 2) := by
  intro starts
  obtain ⟨t,h,d⟩ := v
  have chk := (checked ok).1
  obtain ⟨logOK,events,_,_,cpu,_⟩ := HistoryRead.checks chk
  obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked cpu
  have hit : t ∈ Reservation.returned o.attempts := by rw [only]; simp
  obtain ⟨_,_,_,_,_,total,_,rounds,_⟩ := HistoryRead.reserved cpu
  have stop := FixedInputs.captured_stop i p
    (HistoryRead.capture (bits := 32) le_rfl (fun _ => 0) chk)
  have aligned := (Chronology.aligned _ _ ((ReadCheck.audit_iff _ _ _).mp logOK).1).1
  rw [events,stop] at aligned
  have perm : starts.Perm (Reservation.launches o.attempts) := aligned_starts _ aligned
  have all (q : Quota) := (check_perm q perm).trans (Reservation.quota scope hit q)
  simp only [check_spec,Quota.fits,total,ReleaseStream.Report.totals] at all
  obtain ⟨a,b,c⟩ := (all ⟨d.components,d.components,d.rounds + 3⟩).mpr ⟨le_rfl,le_rfl,le_rfl⟩
  obtain ⟨u,w,z⟩ := (all ⟨(starts.map Start.lookupCount).sum,(starts.map Start.size).sum,
    (starts.map Start.memoryCount).sum⟩).mp ⟨le_rfl,le_rfl,le_rfl⟩
  exact ⟨le_antisymm a u,le_antisymm b w,le_antisymm c z,rounds⟩

theorem no_short_release
    (short : ((issued (plan p) (fixed (FixedInputs.stopped i p))).map Start.memoryCount).sum < 4) :
    verify i p rs r o = none := by
  cases eq : verify i p rs r o with
  | none => rfl
  | some w =>
    obtain ⟨_,_,count,rounds⟩ := inventory eq
    rw [count] at short
    omega

end Inventory

section Secondary
open FixedInputs (game plan)
local notation "retryJob" => FixedInputs.Retry.program
open Bridge.Worker (encode)

/-- Reindex the pinned CPU worker by its physical request. All arguments,
read depths, discard flags and preceding starts are retained. -/
def physical (x : Chronology.Record Worker.Key) : Chronology.Record Request :=
  ⟨⟨ReaderChecks.job.req x.read.key,x.read.args,x.read.reading,x.read.discarded⟩,x.starts⟩

def secondary : Journal := ReaderChecks.workerRecords.map physical

theorem secondary_records :
    ReadCheck.recordsAt (J := Request) id (fun j => some ((retryJob).book j.1).slot) secondary = true :=
  ReaderChecks.entries

/-- Compute the scheduling check directly on the bounded chain. -/
private def scan : Seen Request → Journal → Bool
  | h,[] => ((Sequence.chain (FixedInputs.policy retryJob) 2 []).call h).isNone
  | h,x::xs =>
    decide ((Sequence.chain (FixedInputs.policy retryJob) 2 []).call h =
      some (x.read.key,x.read.reading.depth)) &&
    decide (x.starts.filterMap Matches.charge = plan retryJob h) &&
    scan (x.read.pair :: h) xs

private theorem scan_correct (i : Selection W) (h : Seen Request) (rs : Journal) :
    Chronology.scan (machine i retryJob) (plan retryJob) h rs = scan h rs := by
  induction rs generalizing h with
  | nil => rfl
  | cons x xs ih => rw [Chronology.scan,scan,ih]; rfl

theorem secondary_audit (i : Selection W) :
    audit i retryJob secondary = true ∧
    audit i retryJob (secondary.take 2) = false ∧
    FixedInputs.status i retryJob (Chronology.seen secondary) = .candidate ∧
    Chronology.events secondary = [ReaderChecks.startLabel] := by
  have good : scan [] secondary = true := by decide +kernel
  have bad : scan [] (secondary.take 2) = false := by decide +kernel
  refine ⟨?_,?_,?_,rfl⟩
  · rw [audit,secondary_records,scan_correct,good]
    rfl
  · rw [audit,scan_correct,bad,Bool.and_false]
  · rw [(FixedInputs.Retry.final_state i _).1]
    rfl

/-- This exact physical journal, with the independently checked delegated
packet and digest, reaches the fixed stop even under the original gate. -/
theorem secondary_stop (i : Selection W) :
    Chronology.seen secondary = fixed (FixedInputs.stopped i retryJob) := by
  have ok := (secondary_audit i).1
  rw [audit_eq] at ok
  obtain ⟨order,valid,fuel⟩ := (ReadCheck.audit_iff _ _ _).mp ok
  obtain ⟨agree,halt⟩ := Chronology.aligned _ _ order
  have ev : HashRead.Evidence (game i retryJob) (Chronology.seen secondary) := by
    refine ⟨_,rfl,?_,Chronology.ordered _ _ order⟩
    intro e he
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp he
    exact valid u m
  have len : (Chronology.seen secondary).length = secondary.length := by
    simp [Chronology.seen,HashRead.history]
  have paid := (check_perm quota (aligned_starts _ agree)).mpr
    (by rw [(secondary_audit i).2.2.2]; decide +kernel)
  exact full_play _ _ (gated_complete quota _ _ _
    (HashRead.complete_log ev (len.le.trans fuel) halt) paid)

theorem secondary_starts (i : Selection W) :
    issued (plan retryJob) (fixed (FixedInputs.stopped i retryJob)) = [.lookup] := by
  rw [FixedInputs.Retry.secondary_run]
  decide +kernel

theorem secondary_failure (i : Selection W) (rs : Journal) (r : Provider)
    (o : HistoryRead.Observation β) :
    verify i retryJob rs r o = none := by
  apply no_short_release
  rw [secondary_starts]
  decide +kernel

/-- Even a true candidate on this short policy has insufficient inventory.
A purported receipt costs one exception, while an abort costs none. -/
theorem secondary_charge (i : Selection W) (rs : Journal) (r : Provider)
    (o : Option (HistoryRead.Observation β)) (z : Result) :
    failed i retryJob rs r o z = z.isSome := by
  cases o <;> cases z <;>
    simp [failed,serialize,acceptedBytes,secondary_failure]

theorem retry_public (i : Selection W) (v : Release) (addr : Boundary.Hash) (e : Nat) :
    let a := FixedInputs.Retry.client i
    ∃ ts : Unit → Split e (Option (Ticket Unit)),
      (∀ c, Certified (TableMass.stopped a.caller a.plans c)
        (OptimalSwitch.publicAt v addr a.caller a.plans a.tag c) Reports (ts c)) ∧
      MeasuredBudget.uncovered {()} v addr a.caller a.plans a.tag (fun _ => []) ts
        (Fintype.card (Table e)) = 0 := by
  intro a
  obtain ⟨ts,h⟩ := exact_trees a v addr e
  exact ⟨ts,fun c => (h c).1.reports,
    uncovered_zero a v addr _ ts _ (fun c _ => (h c).1) (fun c _ => (h c).2)⟩

end Secondary


section VisibleReads
open WhirLocal.Draws (WordsRead)
open WhirLocal.Transcript (Port)
open WhirLocal.Draws (wordPorts lanePorts recordedWord compareLog)
open WhirLocal.Packing (Slots)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open NativeMemoryTrials (Draw)
open NC4.Sidecar (Word Words)

/-- WHIR ports read the memory half of a reply. A lookup-only answer
cannot supply that half. A probe in memory mode suffices for a word,
but not for a limb. -/
def expose (m : Bool) (d : Port J) : Visible → Option Nat
  | .word x => match d with
    | .word _ => if m then some x else none
    | .limb .. => none
  | .memory x => match d with
    | .word _ => some x.1
    | .limb _ k => some (x.2.2 k).val
  | .lookup _ => none

private theorem expose_sound {m : Bool} {d : Port J} {k : Read} {z : FreshTrials.Reply Draw}
    {n : Nat} (yes : expose m d (WorkView.reveal m k z) = some n) :
    d.select z = n := by
  cases m <;> cases k <;> cases d <;> simp [expose,WorkView.reveal,Port.select] at yes ⊢ <;> exact yes

variable [DecidableEq J]

def readPort (m : J → Bool) (d : Port J) : Seen J → Option Nat
  | [] => none
  | (j,v)::h =>
    if j = d.key then (expose (m j) d v).or (readPort m d h)
    else readPort m d h

private theorem port_mem (s : Scenario J K) (d : Port J) (h : Log J) {n : Nat}
    (yes : readPort (mode s) d (visible s h) = some n) :
    ∃ z, (d.key,z) ∈ h ∧ d.select z = n := by
  induction h with
  | nil => contradiction
  | cons x h ih =>
    obtain ⟨j,z⟩ := x
    change readPort (mode s) d (WorkView.project (mode s) s.next ((j,z)::h)) = some n at yes
    rw [WorkView.project,readPort] at yes
    have tail (back : readPort (mode s) d (visible s h) = some n) :
        ∃ y, (d.key,y) ∈ (j,z)::h ∧ d.select y = n := by
      obtain ⟨y,mem,eq⟩ := ih back
      exact ⟨y,List.mem_cons_of_mem _ mem,eq⟩
    split at yes
    · rename_i eq
      subst j
      cases view : expose (mode s d.key) d (WorkView.reveal (mode s d.key)
        (((s.next (visible s h)).map Prod.snd).getD .probe) z) with
      | none =>
        change (expose (mode s d.key) d (WorkView.reveal (mode s d.key)
          (((s.next (visible s h)).map Prod.snd).getD .probe) z)).or _ = _ at yes
        rw [view] at yes
        exact tail yes
      | some y =>
        change (expose (mode s d.key) d (WorkView.reveal (mode s d.key)
          (((s.next (visible s h)).map Prod.snd).getD .probe) z)).or _ = _ at yes
        rw [view] at yes
        exact ⟨z,List.mem_cons_self,expose_sound (view.trans yes)⟩
    · exact tail yes

theorem port_sound (s : Scenario J K) (f : VectorTable J) (d : Port J) {n : Nat}
    (yes : readPort (mode s) d (visible s (Bridge.trace s f)) = some n) :
    recordedWord (Bridge.trace s f) d = some n := by
  obtain ⟨z,mem,eq⟩ := port_mem s d _ yes
  have valid : QueryOracle.Procedure.records (fun j => (f j).val) (Bridge.trace s f) :=
    QueryOracle.Procedure.recorded (ask s) (fun j => (f j).val) s.fuel []
      (by simp [QueryOracle.Procedure.records])
  unfold recordedWord
  cases found : (Bridge.trace s f).find? (fun x => decide (x.1 = d.key)) with
  | none =>
    have bad := List.find?_eq_none.mp found _ mem
    simp at bad
  | some x =>
    obtain ⟨j,y⟩ := x
    have pred := List.find?_some found
    have same : j = d.key := of_decide_eq_true pred
    subst j
    exact congrArg some ((congrArg d.select ((valid (d.key,y) (List.mem_of_find?_eq_some found)).symm.trans
      (valid (d.key,z) mem))).trans eq)

private theorem ports_sound (s : Scenario J K) (f : VectorTable J) (ps : List (Port J)) (ws : Words)
    (hit : ps.map (fun d => readPort (mode s) d (visible s (Bridge.trace s f))) =
      ws.map (fun u => some u.toNat)) :
    ps.map (recordedWord (Bridge.trace s f)) = ws.map (fun u => some u.toNat) := by
  induction ps generalizing ws with
  | nil => exact hit
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨one,rest⟩ := List.cons.inj hit
      exact congrArg₂ List.cons (port_sound s f p one) (ih ws rest)

/-- Compare the *visible* journal, preserving slot order and aliases.
A later probe cannot hide an earlier usable full reply. -/
def whirCheck (m : J → Bool) (h : Seen J) (sl : Slots J) (d : WordsRead) : Bool :=
  decide ((wordPorts sl).map (fun p => readPort m p h) = d.raw.map fun w => some w.toNat) &&
  decide ((lanePorts sl).map (fun p => readPort m p h) =
    (d.delta.take 6).map fun w => some w.toNat)

theorem whir_log (s : Scenario J K) (f : VectorTable J) (h : Seen J) (sl : Slots J)
    (d : WordsRead) (history : visible s (Bridge.trace s f) = h)
    (ok : whirCheck (mode s) h sl d = true) :
    compareLog sl (Bridge.trace s f) d = true := by
  subst h
  simp only [whirCheck,compareLog,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨ports_sound s f _ _ ok.1,ports_sound s f _ _ ok.2⟩

end VisibleReads


section VisibleGkr
attribute [local semireducible] NativeSampler.limit
open NativeMemoryTrials (Draw)
open NC4.Sidecar (Word)
open GkrReads (Past)

/-- The routing decision sees only older visible replies and the current
key. Both residual words must be computed from the observed memory reply
and key. The first six are fixed by the pinned GKR interface. -/
structure Routing (J : Type) where
  select : Seen J → J → Option GkrReads.Key
  suffix : J → (Nat × Draw) → Fin 2 → Word

def Routing.route (a : Routing J) (s : Scenario J K) : GkrReads.Route J where
  select h j := a.select (visible s h) j
  suffix j x := a.suffix j x.2

def Routing.block (a : Routing J) (j : J) (x : Nat × Draw) : HashRead.Block :=
  fun k => if h : k.val < 6 then BitVec.ofFin (x.2.2 ⟨k.val,h⟩)
    else a.suffix j x ⟨k.val - 6,by omega⟩

/-- Refuse a selected short read. Unselected calls still enter the older
history used to route every subsequent read, including repeated keys. -/
def collect (a : Routing J) : Seen J → Option Past
  | [] => some []
  | (j,v)::h =>
    match a.select h j with
    | none => collect a h
    | some k => match v with
      | .memory x => (collect a h).map (List.cons (k,a.block j x))
      | _ => none

theorem collect_sound (a : Routing J) (s : Scenario J K) (h : Log J) (rows : Past)
    (ok : collect a (visible s h) = some rows) :
    GkrReads.project (a.route s) h = rows := by
  induction h generalizing rows with
  | nil => exact (Option.some.inj ok)
  | cons x h ih =>
    obtain ⟨j,z⟩ := x
    let k := ((s.next (visible s h)).map Prod.snd).getD .probe
    change collect a ((j,WorkView.reveal (mode s j) k z) :: visible s h) = some rows at ok
    rw [collect] at ok
    rw [GkrReads.project]
    have pick : (a.route s).select h j = a.select (visible s h) j := rfl
    rw [pick]
    cases eq : a.select (visible s h) j with
    | none =>
      rw [eq] at ok
      exact ih rows ok
    | some key =>
      rw [eq] at ok
      cases hk : k <;> cases hm : mode s j <;> rw [hk,hm] at ok
      all_goals try contradiction
      simp only [WorkView.reveal] at ok
      obtain ⟨ps,prev,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [ih ps prev]
      rfl

theorem gkr_log (a : Routing J) (s : Scenario J K) (h : Log J) (journal : Seen J)
    (rows : Past) (history : visible s h = journal)
    (ok : collect a journal = some rows.reverse) :
    GkrReads.project (a.route s) h = rows.reverse := by
  subst journal
  exact collect_sound a s h rows.reverse ok

end VisibleGkr


section Transcript
open WhirLocal
open Draws (WordsRead)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open NC4.Sidecar (Words)
open V33.Guest (Buf)
open TranscriptSteps (Action)
open ReleaseStream (Files Report)
open ArchiveReader (bytes)
attribute [local irreducible] TranscriptSteps.check TranscriptRead.run ReleaseStream.check
  GkrReads.Archive.read GkrReads.recover Draws.inspect

def memoryMode (p : Program S K α) (j : Request) : Bool :=
  match (p.book j.1).slot with
  | .memory => true
  | _ => false

theorem mode_eq (i : Selection W) (p : Program S K α) :
    mode (FixedInputs.stopped i p) = memoryMode p := by
  funext j
  change modeOf ((p.book j.1).test ((p.book j.1).rows (p.rows j) j.2) j.2) = _
  rw [memoryMode]
  cases p.book j.1 <;> rfl

/-- Use raw words for equality on block functions. -/
def dataOf (u : GkrReads.Call) := (List.ofFn u.1.1,u.1.2,List.ofFn u.2)

private theorem data_inj : Function.Injective dataOf := by
  rintro ⟨⟨k,m⟩,z⟩ ⟨⟨k',m'⟩,z'⟩ eq
  simp only [dataOf,Prod.mk.injEq,List.ofFn_inj] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

/-- Only the ordered native reader part is fed to the two decoders.
The action check establishes its ordered positions relative to the
supplied bytes. It cannot authenticate the recording process. -/
def compareSeen [DecidableEq J] (mem : J → Bool) (h : Seen J) (a : Routing J)
    (sl : Packing.Slots J) (d : WordsRead) (stream : Words) (data : Buf) : Bool :=
  whirCheck mem h sl d &&
    match GkrReads.recover data stream, collect a h with
    | some rows,some got => decide (got.map dataOf = rows.reverse.map dataOf)
    | _,_ => false

private theorem compared [DecidableEq J] {m : J → Bool} {h : Seen J} {a : Routing J}
    {sl : Packing.Slots J} {d : WordsRead} {ws : Words} {bs : Buf} {rows : GkrReads.Past}
    (ok : compareSeen m h a sl d ws bs = true) (found : GkrReads.recover bs ws = some rows) :
    whirCheck m h sl d = true ∧ collect a h = some rows.reverse := by
  rw [compareSeen,found,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  have yes := ok.2
  cases seen : collect a h with
  | none => rw [seen] at yes; contradiction
  | some got =>
    rw [seen] at yes
    have eq : got.map dataOf = rows.reverse.map dataOf := of_decide_eq_true yes
    exact congrArg some (List.map_injective_iff.mpr data_inj eq)

/-- Same stopped log and same report for both interfaces. This does
not assert the source of any message or realization of commitments. -/
structure Linked [DecidableEq J] (s : Scenario J K) (f : VectorTable J) (a : Routing J)
    (sl : Packing.Slots J) (wire : Buf) (r : Report) (d : WordsRead)
    (as : List Action) (last : Words) (reader steps : ByteArray) : Prop where
  size : as.length = 1894
  count : TranscriptSteps.reads as = 350
  observations : bytes reader = NC4.Sparse.bytesOf (as.flatMap Action.read)
  ordered : bytes steps = NC4.Sparse.bytesOf (TranscriptSteps.steps 0 as)
  replay : TranscriptSteps.run r.a.stream 0 [] as = some last
  whir : Draws.compareLog sl (Bridge.trace s f) d = true
  indices : ∀ lists : Packing.Lists (Packing.Context sl),
    let q := Packing.sample sl lists f
    d.raw[0]?.map BitVec.toNat = some q.workWord ∧
    (∀ j < 201, q.raw j = d.index j) ∧ q.block = (d.delta.take 6).map BitVec.toNat
  main : ∃ (x : GkrOrigin.Site r.tr.events 0) (rows : GkrReads.Past),
    GkrReads.recover (bytes reader) r.a.stream = some rows ∧ rows = GkrReads.ordered x ∧
    rows.length = 24 ∧ GkrReads.project (a.route s) (Bridge.trace s f) = rows.reverse ∧
    ∃ u, GkrReads.prepare (a.route s) x.pre = some u ∧
      GkrOrigin.checkFeed u (Bridge.trace s f) 0 wire = true ∧
      ∀ cols : GkrOrigin.Columns,
        StageBinding.Origin (GkrOrigin.reader 0 cols u) (Bridge.trace s f) x.cut.s
          (GkrOrigin.terms x.cut.s cols) ∧
        StageBinding.checkWire (StageBinding.config 0) x.cut.s (GkrOrigin.reader 0 cols u)
          (Bridge.trace s f) wire x.pre.length = true

variable {wire : Buf} {files : Files} {reader steps : ByteArray} {as : List Action} {last : Words}
    {report : Report} {d : WordsRead} {release : Bool}

/-- The journal comparison suffices on every table with this visible
history. No hidden reply, unused coordinate or padding is compared. -/
theorem transcript [DecidableEq J] (s : Scenario J K) (f : VectorTable J) (h : Seen J)
    (a : Routing J) (sl : Packing.Slots J)
    (history : visible s (Bridge.trace s f) = h)
    (read : TranscriptRead.run release wire files (bytes reader) = some (report,d))
    (actions : TranscriptSteps.check report.a.stream reader steps = some (as,last))
    (matchLog : compareSeen (mode s) h a sl d report.a.stream (bytes reader) = true) :
    Linked s f a sl wire report d as last reader steps := by
  obtain ⟨_,shape,obs,order,run,_⟩ := TranscriptSteps.evidence actions
  have sizes := of_decide_eq_true shape
  obtain ⟨arch,_,draw⟩ := TranscriptRead.accepted read
  obtain ⟨_,_,_,_,g⟩ := GkrReads.Archive.read_iff.mp arch
  obtain ⟨x,rows,recov,eq,len,_,_,bind⟩ := GkrReads.binding (J := J) g
  obtain ⟨ports,past⟩ := compared matchLog recov
  have hit := whir_log s f h sl d history ports
  have calls := gkr_log a s _ h rows history past
  obtain ⟨part,_,loc,_,_,_,_⟩ := Draws.fromFiles (GkrReads.Archive.feed_checked arch).1 draw
  refine ⟨sizes.1,sizes.2.1,obs,order,run,hit,?_,x,rows,recov,eq,len,calls,
    bind _ _ calls⟩
  intro lists
  obtain ⟨_,word,fields,delta,_⟩ := Draws.sample loc draw hit lists
  exact ⟨word,fields,delta⟩

/-- At a verified return the visible branch is established by replay,
not supplied by the user. Both file checkers use the very same wire
and files. Even archive-mode parsing must agree with the registered
report of verify here. -/
theorem stopped_link {i : Selection W} {p : Program S K α} {rs : Journal} {r : Provider}
    {o : HistoryRead.Observation β} {v : Witness β}
    (a : Routing Request) (sl : Packing.Slots Request)
    (ok : verify i p rs r o = some v)
    (read : TranscriptRead.run release (FixedInputs.finish i p (Chronology.seen rs)).wire
      o.files (bytes reader) = some (report,d))
    (actions : TranscriptSteps.check report.a.stream reader steps = some (as,last))
    (matchLog : compareSeen (memoryMode p) (Chronology.seen rs) a sl d report.a.stream
      (bytes reader) = true) :
    report = v.2.2 ∧ ReleaseStream.registered report = true ∧
    ∀ (e : Nat) (padding : Request → Raw),
      Linked (FixedInputs.stopped i p) (FixedInputs.fixedVector i p e padding) a sl
        (FixedInputs.finish i p (Chronology.seen rs)).wire report d as last reader steps := by
  have actual := (TranscriptRead.coupled read).1
  obtain ⟨check,identity⟩ := Option.filter_eq_some_iff.mp (registered ok)
  have same : report = v.2.2 := Option.some.inj (actual.symm.trans check)
  refine ⟨same,same.symm ▸ identity,?_⟩
  intro e padding
  have cap := HistoryRead.capture (bits := 32) le_rfl (fun _ => 0) (checked ok).1
  have history := (FixedInputs.captured_trace i p cap e padding).2.1
  rw [← mode_eq i] at matchLog
  exact transcript _ _ _ a sl history read actions matchLog

end Transcript


section Controls
open WhirLocal

/-- A successful comparison outside E gives the exact underlying
operational witness, including the independently serialized Core reply. -/
theorem witness {i : Selection W} {p : Program S K α} {rs : Journal} {r : Provider}
    {o : Option (HistoryRead.Observation β)} {z : Result}
    (returned : z ≠ none) (ok : failed i p rs r o z = false) :
    ∃ x v, o = some x ∧ verify i p rs r x = some v ∧ serialize z = some x.call.core ∧
      boundReturn (FixedInputs.game i p) (FixedInputs.plan p) rs (pack x v) z := by
  have yes : serialize z = acceptedBytes i p rs r o := by
    by_contra ne
    have t : failed i p rs r o z = true :=
      Bool.and_eq_true_iff.mpr ⟨Option.isSome_iff_ne_none.mpr returned,decide_eq_true ne⟩
    rw [ok] at t
    contradiction
  have live : serialize z ≠ none := by
    cases z with
    | none => contradiction
    | some => exact Option.some_ne_none _
  rw [yes] at live
  obtain ⟨_,bytes⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr live)
  obtain ⟨x,hx,t⟩ := Option.bind_eq_some_iff.mp bytes
  obtain ⟨v,pass,rfl⟩ := Option.map_eq_some_iff.mp t
  exact ⟨x,v,hx,pass,yes.trans bytes,(bound_iff pass z).mpr (yes.trans bytes)⟩

/-- A file that replays with the wrong registered identity cannot earn
coverage. A claimed pair is charged even when all worker checks pass. -/
theorem identity_failure {i : Selection W} {p : Program S K α} {rs : Journal}
    (r : Provider) (o : HistoryRead.Observation β) (z : Result) {d : ReleaseStream.Report}
    (pass : ReleaseStream.check (FixedInputs.finish i p (Chronology.seen rs)).wire
      o.files = some d) (other : ReleaseStream.registered d = false) :
    failed i p rs r (some o) z = z.isSome := by
  have no : ReleaseStream.release (FixedInputs.finish i p (Chronology.seen rs)).wire
      o.files = none := by rw [ReleaseStream.release,pass]; simp [other]
  have denied : verify i p rs r o = none := by
    cases h : verify i p rs r o with
    | none => rfl
    | some v => exact False.elim (Option.some_ne_none _ ((registered h).symm.trans no))
  cases z <;> simp [failed,serialize,acceptedBytes,denied]

/-- An executable control on the two-attempt client. Equal purported
payloads on distinct coins each incur one charge. The third outcome
is an abort. No particular guest or guessed report is required. -/
theorem three_coins (i : Selection W) (obs : Fin 3 → Evidence β) (pair : Digest × Digest) :
    let a : Family (Fin 3) Unit W Nat Unit Unit :=
      ⟨fun _ => (),fun _ => i,fun _ _ => FixedInputs.Retry.program⟩
    let result := fun j : Fin 3 => if j.val < 2 then some pair else none
    (univ : Finset (Fin 3)).card = 3 ∧
      exceptions univ a.caller a.plans (Evidence.journal ∘ obs) (packets a obs) result = 2 := by
  intro a result
  rw [exceptions_eq]
  refine ⟨by decide +kernel,?_⟩
  unfold errors
  have eq (j : Fin 3) :
      failed (a.selected j) (a.program j) (obs j).journal (obs j).provider
        (obs j).capture (result j) = true ↔ j.val < 2 := by
    rw [show a.program j = FixedInputs.Retry.program from rfl,secondary_charge]
    unfold result
    split <;> simp_all
  have set : (univ.filter fun j => failed (a.selected j) (a.program j) (obs j).journal
      (obs j).provider (obs j).capture (result j) = true) =
      (univ.filter fun j : Fin 3 => j.val < 2) := by
    ext j
    rw [mem_filter,mem_filter,eq]
  rw [set]
  decide +kernel

/-- The delegated lookup cannot supply even the WHIR work port.
Memory-mode values are never filled from arbitrary padding. -/
theorem secondary_no_ports (sl : Packing.Slots Request) (d : Draws.WordsRead) :
    whirCheck (memoryMode FixedInputs.Retry.program) (Chronology.seen secondary) sl d = false := by
  have miss (j : Request) :
      readPort (memoryMode FixedInputs.Retry.program) (.word j)
        (Chronology.seen secondary) = none := by
    change readPort (fun _ => false) (.word j)
      [(_, .lookup _),(_, .word _),(_, .word _)] = none
    simp [readPort,expose]
  have bad : (Draws.wordPorts sl).map (fun p => readPort (memoryMode FixedInputs.Retry.program)
      p (Chronology.seen secondary)) ≠ d.raw.map (fun w => some w.toNat) := by
    rw [Draws.wordPorts,List.map_cons,miss]
    cases d.raw <;> simp
  rw [whirCheck,decide_eq_false bad,Bool.false_and]

end Controls

#print axioms certificate
#print axioms runOf
#print axioms run_eq
#print axioms exact_trees
#print axioms uncovered_zero
#print axioms machine
#print axioms audit
#print axioms audit_eq
#print axioms Witness
#print axioms verify
#print axioms verify_eq
#print axioms pack
#print axioms Result
#print axioms Journal
#print axioms serialize
#print axioms packet
#print axioms acceptedBytes
#print axioms failed
#print axioms checked
#print axioms operational
#print axioms bound_iff
#print axioms failed_iff
#print axioms replayed
#print axioms encoded
#print axioms failed_exact
#print axioms Evidence
#print axioms packets
#print axioms replay
#print axioms errors
#print axioms exceptions_eq
#print axioms errors_eq
#print axioms replay_stop
#print axioms unsuccessful
#print axioms deliver
#print axioms admitted
#print axioms receipt_140
#print axioms admitted_140
#print axioms registered
#print axioms inventory
#print axioms no_short_release
#print axioms physical
#print axioms secondary
#print axioms secondary_records
#print axioms secondary_audit
#print axioms secondary_stop
#print axioms secondary_starts
#print axioms secondary_failure
#print axioms secondary_charge
#print axioms retry_public
#print axioms expose
#print axioms readPort
#print axioms port_sound
#print axioms whirCheck
#print axioms whir_log
#print axioms Routing
#print axioms Routing.route
#print axioms Routing.block
#print axioms collect
#print axioms collect_sound
#print axioms gkr_log
#print axioms memoryMode
#print axioms mode_eq
#print axioms dataOf
#print axioms compareSeen
#print axioms Linked
#print axioms transcript
#print axioms stopped_link
#print axioms witness
#print axioms identity_failure
#print axioms three_coins
#print axioms secondary_no_ports
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.BudgetProjection
end
