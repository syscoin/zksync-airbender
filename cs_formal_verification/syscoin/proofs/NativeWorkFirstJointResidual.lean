import NativeWorkFirstResidual
import NativeWorkMemoryTail
import NativeWorkPollEnvelope
import NativeWorkPollBudget
import NativeWorkFirstSelection
import NativeWorkFirstAdaptive
import NativeWorkFirstAdmission
import NativeWorkFirstAgreement
import NativeWorkFirstChronology
import NativeWorkFirstCoverage
import NativeWorkFirstJoint
import NativeWorkFirstExternal
import NativeWorkMemoryOccurrence
import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkSubmissionBinding
import NativeWorkReducedLimits
import NativeWorkReducedCapture
import NativeWorkTranscriptSteps
import NativeWorkObservedSequence
import NativeWorkWorkerEvents
import NativeWorkAppDenseSpill
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseCaller
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseDriver
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDomain
import NativeWorkAppDenseMix
import NativeWorkAppDenseMixedRetry
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseQuerySender
import NativeWorkAppDensePrefixRead
import NativeWorkAppDensePrefixCuts
import NativeWorkAppDensePrefixFold
import NativeWorkAppDensePrefixProject
import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseHarvest
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseFirstRound
import NativeWorkAppDenseKeptTransfer
import NativeWorkAppDenseQuadratic
import NativeWorkAppDenseMixing
import NativeWorkAppDenseParabola
import NativeWorkAppDenseOpening
import NativeWorkAppDenseProposal
import NativeWorkAppDenseReceived
import NativeWorkAppDenseVisitLabels
import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseSignal
import NativeWorkAppDenseBatch
import NativeWorkAppDenseAffineBase
import NativeWorkAppDensePrefixOnly
import NativeWorkAppDenseBill
import NativeWorkAppDenseLaunch
import NativeWorkAppDensePassage

/-!
FF09 v33. Lean 4.35.0. Pinned at e9a09a1777933504878976856ff174d21779c138
with the returned108 NativeWorkFirstResidual supplement, SHA-256
65069a2bf33769fb2f7b54a501e44e33c328798625fe53b6d325b844d1642b38.

The first route and the fifth schedule are separate inputs. The charged
table union is the live first offer, the all-seed fifth window once,
and the registered memory tails. A larger carrier also handles the
unfiltered MemoryTail.risk. Both use the same single comparison.
The archive is a comparator. No policy is fitted to a recorded run.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstJointResidual

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open CPU.Bridge.Worker.Events (Schedule)
open DenseDispatch (Oracle concrete)
open DenseDomain (oracle)
open DenseVisitLabels (Offer)
open DenseFirstJoint (Population sample chance units)
open DenseFirstAdaptive (Spec Route whole idleAt)
open DenseFirstExternal (Commitment)
open DenseFirstPopulation (Receipt)
open DenseFirstChronology (Source clearing)
open DenseFirstSelection (Calendars Certified current Clash)
open DenseFirstResidual (Records Row readRow observed project Slot book input calendars)
open DenseFirstAdmission (JobTable Opening)
open DenseFirstCoverage (Recipe History)
open DenseCausalSchedule.Budget (Registry anywhere)
open DenseKeptTransfer (clears)
open GuestPublication (Command)
open MemoryOccurrence (Block)
open Finset
open scoped Classical

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.registered
attribute [local irreducible] DenseMix.run DenseJournal.search DenseLaunch.gkr
attribute [local irreducible] DenseDepot.build DenseSerialFFT.columns DenseOutside.run
attribute [local irreducible] DenseFirstSelection.paid DenseSpill.Window.rare
attribute [local irreducible] DenseFirstAdaptive.run DenseFirstAdaptive.ownerRoute
attribute [local irreducible] DenseFirstChronology.combined DenseCaller.execute

variable {U B K A D : Type} {m : Nat} {t : Blocks.Table m} {x : Population m}
  {a : Commitment} {r : Route} {idle : Offer} {xs : List Commitment}

/-! ## One comparison for both search widths -/

def paid (m : Nat) (idle : Offer) (r : Route) (xs : List Commitment) :=
  DenseFirstResidual.pool m idle r ∪ MemoryTail.many m xs

theorem factored (m : Nat) (idle : Offer) (r : Route) (xs : List Commitment) :
    let first := DenseFirstResidual.active m idle r
    let old := DenseFirstResidual.pool m idle r
    paid m idle r xs = first ∪ MemoryTail.extra m xs ∧
    (paid m idle r xs).card = old.card + (MemoryTail.many m xs \ old).card := by
  intro first old
  exact ⟨Finset.union_assoc first (DenseSpill.Window.rare m) (MemoryTail.many m xs),
    DenseCallerCharge.union_count old (MemoryTail.many m xs)⟩

/-- The unfiltered carrier also contains the test of the idle offer
on a stop. Such an offer never justifies a successful attachment. -/
theorem carrier_iff :
    t ∈ MemoryTail.together m idle r xs ↔ t ∈ paid m idle r xs ∨
      ((r (oracle t)).value = none ∧
       t ∈ DenseFirstSelection.paid m (whole m idle r)) := by
  simp only [MemoryTail.together,MemoryTail.extra,paid,DenseFirstResidual.pool,
    DenseFirstResidual.active,mem_union,mem_filter]
  by_cases live : (r (oracle t)).value = none <;> tauto

def coefficient (n : Nat) := DenseFirstResidual.coefficient + 2^33 * n
def rate (n : Nat) : ℚ := ((coefficient n : ℚ) + 2) / 2^256

theorem mass (spec : Spec m 5 r) (room : 1712 ≤ m+10) (idle : Offer) (xs : List Commitment) :
    (MemoryTail.together m idle r xs).card * 2^256 ≤
      coefficient xs.length * Fintype.card (Blocks.Table m) := by
  have space : 192 ≤ m+10 := by omega
  have one := DenseFirstSelection.paidPrice (DenseFirstAdaptive.combinedSpec spec idle space)
  have mem := MemoryTail.scale _ _ 223 33 rfl (MemoryTail.many_cost room xs)
  rw [← Nat.mul_assoc] at mem
  let first := DenseFirstSelection.paid m (whole m idle r)
  have old : (first ∪ DenseSpill.Window.rare m).card * 2^256 ≤
      DenseFirstResidual.coefficient * Fintype.card (Blocks.Table m) := by
    refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
    rw [DenseFirstResidual.coefficient,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add one (DenseFirstResidual.rare_mass m)
  rw [MemoryTail.together,MemoryTail.extra,← Finset.union_assoc]
  refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
  rw [coefficient,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add old mem

theorem margin {n : Nat} (small : n ≤ 4096) :
    coefficient n + 2 + (2^46 - 1772 - 2^33*n) = DenseFirstJoint.units 1 * 2^47 ∧
      rate n ≤ (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  have eq : coefficient n + 2 + (2^46 - 1772 - 2^33*n) = DenseFirstJoint.units 1 * 2^47 := by
    unfold coefficient DenseFirstResidual.coefficient DenseFirstJoint.units
    omega
  refine ⟨eq,?_⟩
  have cap : coefficient n + 2 ≤ DenseFirstJoint.units 1 * 2^47 := by omega
  have h : (coefficient n : ℚ) + 2 ≤ (DenseFirstJoint.units 1 : ℚ) * 2^47 := by exact_mod_cast cap
  rw [rate,show (256 : Nat) = 47 + 209 by rfl,pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) (by positivity)

/-- Apply the restricted comparison to just the debit, even if it
depends on the original pair. The residual never enters this transfer. -/
theorem invoice (carrier : Finset (Blocks.Table m)) (c : Nat)
    (cap : carrier.card * 2^256 ≤ c * Fintype.card (Blocks.Table m))
    (event rest : Population m → Prop)
    (inc : ∀ x, event x → rest x ∨ sample x ∈ carrier) :
    let debit := fun x => event x ∧ ¬ rest x
    (∀ x, ¬ (debit x ∧ rest x)) ∧
    chance debit ≤ ((c : ℚ) + 2) / 2^256 ∧
    chance event ≤ chance rest + ((c : ℚ) + 2) / 2^256 := by
  intro debit
  have sub (x : Population m) (e : event x) : rest x ∨ debit x := by
    by_cases h : rest x
    · exact Or.inl h
    · exact Or.inr ⟨e,h⟩
  have bound := DenseFirstJoint.transfer carrier debit
    (fun x h => (inc x h.1).resolve_left h.2) c cap
  exact ⟨fun _ pair => pair.1.2 pair.2,bound,
    (DenseCallerCharge.Admission.subadd event rest debit sub).trans (add_le_add le_rfl bound)⟩

theorem carrierPrice (spec : Spec m 5 r) (room : 1712 ≤ m+10) (idle : Offer)
    (xs : List Commitment) :
    chance (fun x : Population m => sample x ∈ MemoryTail.together m idle r xs) ≤
      rate xs.length :=
  by
    let carrier := MemoryTail.together m idle r xs
    let E := fun x : Population m => sample x ∈ carrier
    have sub := (invoice carrier (coefficient xs.length) (mass spec room idle xs) E
      (fun _ => False) (fun _ h => Or.inr h)).2.1
    simpa only [rate, E, carrier, not_false_eq_true, and_true] using sub

/-- The paid slice excludes every residual pair, even in the presence
of overlapping alarms or a hit by the auxiliary idle offer. -/
theorem debit_once (spec : Spec m 5 r) (room : 1712 ≤ m+10) (idle : Offer)
    (xs : List Commitment) (event rest : Population m → Prop)
    (inc : ∀ x, event x → rest x ∨ sample x ∈ MemoryTail.together m idle r xs) :
    chance event ≤ chance rest + rate xs.length :=
  (invoice _ _ (mass spec room idle xs) event rest inc).2.2

/-- Both observations and residuals can depend on the complete pair.
Only the dominating finite union is a function of the table. -/
theorem price (spec : Spec m 5 r) (room : 1712 ≤ m+10) (idle : Offer)
    (xs : List Commitment) (event rest : Population m → Prop)
    (inc : ∀ x, event x → sample x ∉ paid m idle r xs → rest x) :
    chance event ≤ chance rest + rate xs.length := by
  have sub (x : Population m) (h : event x) :
      rest x ∨ sample x ∈ MemoryTail.together m idle r xs := by
    by_cases inside : sample x ∈ paid m idle r xs
    · exact Or.inr (carrier_iff.mpr (.inl inside))
    · exact Or.inl (inc x h inside)
  exact debit_once spec room idle xs _ _ sub

theorem depth (p : Option DenseFirstSelection.Plan) :
    (MemoryTail.owners p).length = if p.isSome then 1 else 0 := by
  cases p <;> rfl


/-! ## Preserve the actual occurrences of every declared owner

The auxiliary list below takes all occupied standalone cells before
decoding a recipe. The selected program still inspects just slot zero.
This list can extend the memory cover without extending the first-offer
menu. Empty and malformed inputs have not been removed from the book. -/

section Owners
open DenseFirstAdmission (Stage orderAt jobBook standaloneKey)
variable {qs : List (Command U)} {table : JobTable} {scope : Nat}

def ownerOf (o : Opening) : Commitment := ⟨o.owner,o.witness⟩

def roster (ss : List Stage) :=
  (jobBook ss).choices.filterMap (fun cell => cell.map ownerOf)

theorem roster_cell (s : Stage) (ss : List Stage) (i : Nat) (o : Opening)
    (cell : (s.cached ++ s.replay)[i]? = some (standaloneKey,some o)) :
    ownerOf o ∈ roster (s :: ss) :=
  List.mem_filterMap.mpr ⟨some o,(DenseFirstAdmission.job_cell s ss (some o)).mpr
    ⟨i,cell⟩,rfl⟩

theorem roster_limit {ss : List Stage} (ord : orderAt qs scope table = some ss)
    (ok : DenseFirstAdmission.preflight qs scope table = true) :
    (roster ss).length ≤ 54 := by
  obtain ⟨j,idx,cell⟩ := (DenseFirstAdmission.order_iff ..).mp ord
  have pos := (SubmissionBinding.index_iff ..).mp idx
  simp only [DenseFirstAdmission.preflight,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ok
  have valid := ok.2 j (by rw [pos]; exact List.mem_cons_self)
  rw [DenseFirstAdmission.book_at (DenseFirstAdmission.registered_at cell)] at valid
  have cap := DenseFirstAdmission.first_bound valid
  have sub : (roster ss).length ≤ (jobBook ss).choices.length := by
    unfold roster
    apply List.length_filterMap_le
  rw [DenseFirstAdmission.job_count] at sub
  exact sub.trans ((DenseFirstAdmission.queue_length _).trans cap)

theorem registered_member {ss : List Stage} {p : DenseFirstSelection.Plan}
    (ord : orderAt qs scope table = some ss)
    (idx : DenseFirstSelection.register qs scope table = some p) :
    p.input ∈ roster ss := by
  unfold DenseFirstSelection.register at idx
  obtain ⟨ys,atY,rest⟩ := Option.bind_eq_some_iff.mp idx
  have eq := Option.some.inj (atY.symm.trans ord)
  subst ys
  obtain ⟨o,cell,ready⟩ := Option.bind_eq_some_iff.mp rest
  have atO : (jobBook ss).choices[0]? = some (some o) := by
    cases h : (jobBook ss).choices[0]? with
    | none => rw [h] at cell; contradiction
    | some a =>
      rw [h] at cell
      change a = some o at cell
      exact congrArg some cell
  unfold DenseFirstSelection.prepare at ready
  split at ready
  · cases Option.some.inj ready
    exact List.mem_filterMap.mpr ⟨some o,List.mem_of_getElem? atO,rfl⟩
  · contradiction

theorem roster_price {ss : List Stage} (ord : orderAt qs scope table = some ss)
    (ok : DenseFirstAdmission.preflight qs scope table = true)
    (spec : Spec m 5 r) (room : 1712 ≤ m+10) (idle : Offer) :
    chance (fun x : Population m => sample x ∈ MemoryTail.together m idle r (roster ss)) ≤
      (DenseFirstJoint.units 1 : ℚ) / 2^209 :=
  (carrierPrice spec room idle (roster ss)).trans
    (margin ((roster_limit ord ok).trans (by decide : 54 ≤ 4096))).2

end Owners

section Probes
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture
  (File)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedLimits
  (usage total issue obsBytes)
open Observed (Observation Op)
open DenseLaneBounds (Log)
open DenseWorkers (Pool)
open MemoryTail (budget)

/-- The registered seed is read on this very table. No fixed seed
or probability distribution on clocks is assumed. -/
theorem short (off : t ∉ paid m idle r xs) (mem : a ∈ xs) (ok : a.valid = true) :
    ¬ MemoryTail.Long (oracle t) (MemoryTail.active a (oracle t)) :=
  MemoryTail.short ok (fun hit => off (mem_union_right _ (MemoryTail.covered mem hit)))

theorem owner_limits (off : t ∉ paid m idle r xs) (mem : a ∈ xs) (ok : a.valid = true) :
    let H := oracle t
    let c := MemoryTail.active a H
    (∀ sid tick os, MemoryTail.Source.Cut H c sid tick c.initial os →
      MemoryTail.Source.FitsBody os) ∧
    (∀ pol start id,
      let z := DenseCaller.execute H c start id pol
      total issue z.records ≤ MemoryTail.budget ∧ z.reads.length ≤ MemoryTail.budget+1 ∧
      z.records.length ≤ 2*MemoryTail.budget + MemoryTail.budget/65536 + 8 ∧
      obsBytes z.records ≤ 40*MemoryTail.budget + 28*(MemoryTail.budget/65536+4) + 64) ∧
    (∀ g, (DenseFirstAdaptive.ownerRoute g a H).log.length ≤ MemoryTail.budget+8) := by
  intro H c
  have good := short off mem ok
  exact ⟨fun _ _ _ path => MemoryTail.Source.stopped (by decide : 16 < 19) good path,
    fun pol start id => (MemoryTail.Source.launch a H pol start id).2 good,
    fun g => MemoryTail.Clocked.owner_cost a g H good⟩

/-- Specialization of the generic poll relation to the 19-bit input.
Its segment number 4 is a model tag. No identification of this path
with a particular production poll order is made. -/
theorem poll_prefix (off : t ∉ paid m idle r xs) (mem : a ∈ xs) (ok : a.valid = true)
    {i j k : Nat} {s z : Pool} {ops more : List Op} {es fs : Log}
    (path : let c := MemoryTail.active a (oracle t)
            PollEnvelope.Path (oracle t) c i c.initial ops es j s)
    (tail : PollEnvelope.Path (oracle t) (MemoryTail.active a (oracle t)) j s more fs k z) :
    DenseCallerCharge.fee fs es = fs.length ∧ es.length + fs.length ≤ MemoryTail.budget ∧
    fs.length ≤ MemoryTail.budget - es.length := by
  have wide : 16 < (MemoryTail.active a (oracle t)).bits := (by decide : 16 < 19)
  obtain ⟨_,_,_,_,_,seg⟩ := PollEnvelope.extend_path wide (PollEnvelope.append path tail)
  have bill := DenseLaneBounds.from_segment wide seg
  have lim := MemoryTail.capped (short off mem ok) bill
  have count := bill.account.count
  rw [List.length_append,List.length_append] at count
  exact ⟨PollEnvelope.incremental path tail,by omega,by omega⟩

/-- A concrete block is a comparator, including the probes before and
after its actual position. Even outside the memory tail, a discrepancy
with the ideal table is possible. -/
theorem recorded (off : t ∉ paid m idle r xs) (mem : a ∈ xs)
    {s : Schedule} {z : Block} (cert : Certified a s z)
    (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs)
    (f : File) (actions : List TranscriptSteps.Action) :
    let H := oracle t
    let c := App.config (current a H)
    let run := DenseFirstSelection.route a s cal jobs H
    (∃ obs : Observed.Capture, z.accept obs true = true ∧
      (usage f obs actions).probes = total issue (obs.obs.take z.base) + z.ps.length +
        total issue ((obs.obs.drop z.base).drop z.chunk.obs.length)) ∧
    (z.ps.length ≤ MemoryTail.budget ∨ Clash c H z run.log) ∧
    ((DenseFirstAdaptive.run c s z.ps.length [] H).log = DenseFirstResidual.capture c z.ps →
      z.ps.length ≤ MemoryTail.budget ∧ ¬ Clash c H z run.log ∧
        ∃ d, run.value = some d ∧
          d.extra = DenseFirstSelection.draw (current a H) z.job.winner H) := by
  intro H c run
  obtain ⟨obs,pass⟩ := cert.passed
  have alt := MemoryTail.Recorded.observed pass cert.cores (current a H) (short off mem cert.valid)
  rw [MemoryTail.Recorded.local_bill] at alt
  refine ⟨⟨obs,pass,MemoryTail.Recorded.file_bill pass f actions⟩,
    alt.imp_right (DenseFirstResidual.prefix_iff cert t cal jobs).2.mpr,?_⟩
  intro generated
  have same := (DenseFirstResidual.generated_iff cert t cal jobs).1.mpr generated
  exact ⟨alt.resolve_right (DenseFirstResidual.agrees_noDrift same),
    DenseFirstResidual.prefixDispatch cert t cal jobs same⟩

end Probes


/-! ## First proposal on the registered route

The caller can already form this packet at the second return. Work
through the independent verifier's own session. All three evaluations
below use its fold challenge, never a substituted winner. -/

open Syscoin.BabyBear6.E39610A6
open DenseBatch (gamma)
open DensePrefixRead (chunk)
open DenseBatchPosting (Setup Header Returns sent batchInput fromBatch)
open DenseHarvest (answer)
open DenseReceived (Session)
open DenseQuadratic (proposed)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] DenseWhir.foldOne DenseWhir.update DenseWhir.begin?
attribute [local irreducible] DenseBatch.mix DenseBatch.gamma DenseQuadratic.line
attribute [local irreducible] DenseMixing.mix Host.Tower.decode
attribute [local irreducible] DenseFirstRound.targetTable DensePrefixOnly.recover
local notation "dec6" => Host.Tower.decode

variable {jobs : Masks.Jobs} {q : Receipt} {H : Oracle} {b₀ : Setup}

structure Early where
  layer : Layer
  nonce : Nat
  seed : Seed

def early (b : Setup) (H : Oracle) : Option Early :=
  match (sent b H).status with
  | .stopped .. => none
  | .ready l =>
    (answer (DenseJournal.search (batchInput l) H).value).map fun p => ⟨l,p.1,p.2⟩

def batch (b : Setup) (H : Oracle) (u : Early) :=
  fromBatch b H u.layer u.nonce u.seed

theorem early_iff (b : Setup) (H : Oracle) (u : Early) :
    early b H = some u ↔
      (sent b H).status = .ready u.layer ∧
      answer (DenseJournal.search (batchInput u.layer) H).value = some (u.nonce,u.seed) := by
  constructor
  · intro e
    unfold early at e
    cases state : (sent b H).status with
    | stopped => rw [state] at e; contradiction
    | ready l =>
      rw [state] at e
      obtain ⟨⟨n,d⟩,win,eq⟩ := Option.map_eq_some_iff.mp e
      subst u
      exact ⟨rfl,win⟩
  · rintro ⟨ready,win⟩
    rw [early,ready]
    change (answer (DenseJournal.search (batchInput u.layer) H).value).map
      (fun p => (⟨u.layer,p.1,p.2⟩ : Early)) = some u
    rw [win,Option.map_some]

theorem early_stop (b : Setup) (H : Oracle) :
    early b H = none ↔
      (∀ l, (sent b H).status ≠ .ready l) ∨
      ∃ l, (sent b H).status = .ready l ∧
        answer (DenseJournal.search (batchInput l) H).value = none := by
  constructor
  · intro off
    by_cases ready : ∃ l, (sent b H).status = .ready l
    · obtain ⟨l,ok⟩ := ready
      refine Or.inr ⟨l,ok,?_⟩
      cases win : answer (DenseJournal.search (batchInput l) H).value with
      | none => rfl
      | some p =>
        have e := (early_iff b H ⟨l,p.1,p.2⟩).mpr ⟨ok,win⟩
        cases off.symm.trans e
    · exact Or.inl fun l ok => ready ⟨l,ok⟩
  · intro stop
    cases on : early b H with
    | none => rfl
    | some u =>
      obtain ⟨ready,win⟩ := (early_iff ..).mp on
      rcases stop with no | ⟨l,atL,off⟩
      · exact (no _ ready).elim
      · rw [atL] at ready
        injection ready with eq
        subst l
        cases off.symm.trans win

/-- Derive the chronological span and the report at the earlier cut.
The slot conditions are used only for the posting projection of Span. -/
theorem second_report (m : Nat) (hdr : Header b₀ H) {u : Early}
    (on : early b₀ H = some u) :
    let c := batchInput u.layer
    let f := DenseMixedRetry.result H c 6 1 (DenseBatchPosting.startFrame b₀ H) u.nonce
    let slots : DenseBatchPosting.Condition := fun js =>
      DenseBatchPosting.First b₀ js ∧ DenseBatchPosting.Slot js 1 c
    DenseBatchPosting.Span (DenseBatchPosting.prior m b₀) H slots DenseMix.boot f
      (DenseBatchPosting.startRows b₀ H ++ DenseBatchPosting.serialRows H c 1 6 u.nonce)
      (DenseBatchPosting.startLog b₀ H ++ DenseMixedRetry.jobLog H c u.nonce) ∧
    DenseBatchPosting.batchAt b₀ f.history = some (batch b₀ H u) := by
  intro c f slots
  obtain ⟨ready,win⟩ := (early_iff ..).mp on
  have init := DenseBatchPosting.restrict (DenseBatchPosting.boot m hdr)
    (B := slots) (fun _ h => h.1)
  have start := DenseBatchPosting.begin_batch m hdr ready (A := slots) (fun _ h => h.2)
  exact ⟨DenseBatchPosting.join init (DenseBatchPosting.serial start win),
    DenseBatchPosting.batch_seen (DenseBatchPosting.start_port hdr).2 ready win⟩

def target (jobs : Masks.Jobs) (l : Layer) (d : Seed) :=
  DenseQuadratic.line (DenseBatch.mix jobs (dec6 (gamma d))) (l.point.tail.map dec6)
    (dec6 (l.point.headD Ext.zero)) (dec6 Ext.one)

def evalAt (s : Session) (ws : Words) :=
  (proposed ws).eval (dec6 (gamma s.foldSeed))

def expected (jobs : Masks.Jobs) (s : Session) :=
  (target jobs s.gkr.layer s.batchSeed).eval (dec6 (gamma s.foldSeed))

theorem proposal_target (job : b₀.job = jobs 6) (H : Oracle) (u : Early) :
    proposed (batch b₀ H u).q = target jobs u.layer u.seed := by
  change proposed (DenseProposal.packet (DenseMixing.mix b₀.job (gamma u.seed))
    (DenseOpening.resume b₀.v b₀.e u.layer DenseProposal.blank u.nonce u.seed)) = _
  rw [job,DenseProposal.packet,DenseParabola.generated,DenseMixing.value,
    DenseQuadratic.honest]
  simp only [DenseOpening.resume,DenseOpening.initial,DenseQuadratic.lines,add_zero,target]

/-- An exact test even for an independent return. The post-state test
and a difference at the actual fold argument are both necessary. -/
theorem clearing_iff (jobs : Masks.Jobs) (q : Receipt) :
    clears q.session jobs ↔
      evalAt q.session q.session.words ≠ expected jobs q.session ∧
      DenseAffineBase.gap (DenseFirstRound.targetTable q.session jobs) q.session.post = 0 := by
  have pt := q.verified.batch.point.symm.trans q.verified.draw.shape
  obtain ⟨one,empty,_⟩ := q.verified.batch.init
  have bal := DenseFirstRound.balance q.verified jobs
  rw [DenseFirstRound.atFold,DenseFirstRound.quadratic,DenseQuadratic.delta,
    DenseQuadratic.honest,one,empty,DenseQuadratic.lines,add_zero,Polynomial.eval_sub] at bal
  rw [clears,← bal,ne_eq,sub_eq_zero]
  unfold expected target
  rw [pt]
  rfl

def sameInputs (s : Session) (u : Early) :=
  dec6 (gamma s.batchSeed) = dec6 (gamma u.seed) ∧
  s.gkr.layer.point.tail.map dec6 = u.layer.point.tail.map dec6 ∧
  dec6 (s.gkr.layer.point.headD Ext.zero) = dec6 (u.layer.point.headD Ext.zero)

theorem inputs_suffice (job : b₀.job = jobs 6) (s : Session) {u : Early}
    (same : sameInputs s u) (H : Oracle) :
    evalAt s (batch b₀ H u).q = expected jobs s := by
  rw [evalAt,proposal_target job,expected,target,target,same.1,same.2.1,same.2.2]

/-- The fallback tests are disjoint. A failure of the semantic input
comparison alone is never treated as a rare event. -/
def failure (jobs : Masks.Jobs) (s : Session) (b : Setup) (H : Oracle) :=
  early b H = none ∨ ∃ u, early b H = some u ∧
    let value := evalAt s (batch b H u).q
    (value ≠ expected jobs s ∧ ¬ sameInputs s u) ∨
    (value = expected jobs s ∧ evalAt s s.words ≠ value ∧ s.words ≠ (batch b H u).q)

theorem necessary (job : b₀.job = jobs 6) (c : clears q.session jobs) (H : Oracle) :
    failure jobs q.session b₀ H := by
  unfold failure
  cases early b₀ H with
  | none => exact Or.inl rfl
  | some u =>
    refine Or.inr ⟨u,rfl,?_⟩
    intro value
    by_cases eq : value = expected jobs q.session
    · have ne : evalAt q.session q.session.words ≠ value :=
        fun h => ((clearing_iff jobs q).mp c).1 (h.trans eq)
      exact Or.inr ⟨eq,ne,fun e => ne (congrArg (evalAt q.session) e)⟩
    · exact Or.inl ⟨eq,fun same => eq (inputs_suffice job q.session same H)⟩


/-- For the concrete generator, copying the first two returns and the
first proposal suffices. The next search need never have started.
The view and external input here are the independently received ones. -/
theorem concrete_cut (q : Receipt) (jobs : Masks.Jobs) (b : Setup)
    (j : b.job = jobs 6) (v : b.v = q.view) (e : b.e = q.external)
    (top : Masks.TopOK b.v.tops = true) (wide : (DenseCausal.lead b.v).length = 138)
    {u : Early} (on : early b concrete = some u)
    (front : q.words.take 9294 = (sent b concrete).sent.take 9294)
    (nonce : chunk q.words 9294 2 = DenseQuerySender.nonce u.nonce) :
    sameInputs q.session u ∧
    (clears q.session jobs → evalAt q.session (chunk q.words 9296 18) ≠
      evalAt q.session (batch b concrete u).q) := by
  obtain ⟨ready,win⟩ := (early_iff ..).mp on
  unfold DenseBatchPosting.sent at front ready
  rw [j] at front ready
  have layer : DensePrefixOnly.recover q.view q.external q.words = u.layer := by
    rw [← v,← e]
    exact (DensePrefixProject.local_to_prefix b.v b.e front).trans
      (DenseGenReturn.complete (jobs := jobs) top wide ready).2.2
  have digest := (DenseHarvest.concrete_return (c := batchInput u.layer)
    (by decide : 11 ≤ 16) win).1
  have key : q.session.batchSeed = u.seed := by
    rw [(DensePrefixFold.batch_at q.verified).1,DensePrefixFold.batch,DensePrefixRead.work,
      layer,nonce,digest]
    rfl
  have point := (DensePrefixProject.reconstruct q.verified.front).symm.trans layer
  have same : sameInputs q.session u := by
    rw [sameInputs,key,point]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨same,?_⟩
  intro c
  rw [← (DensePrefixFold.folded q.verified).1,inputs_suffice j _ same concrete]
  exact ((clearing_iff jobs q).mp c).1

/-- Custody ends at word count 9314. This uses the received inputs
and two concrete returns. Every suffix remains possible. -/
def custody (jobs : Masks.Jobs) (q : Receipt) :=
  ∃ (b : Setup) (u : Early) (tail : Words),
    b.job = jobs 6 ∧ b.v = q.view ∧ b.e = q.external ∧
    Masks.TopOK b.v.tops = true ∧ (DenseCausal.lead b.v).length = 138 ∧
    early b concrete = some u ∧
    q.words = (sent b concrete).sent ++
      (DenseQuerySender.nonce u.nonce ++ ((batch b concrete u).q ++ tail))

theorem no_copy (c : clears q.session jobs) : ¬ custody jobs q := by
  rintro ⟨b,u,tail,j,v,e,top,wide,on,wire⟩
  let lead := (sent b concrete).sent
  let key := DenseQuerySender.nonce u.nonce
  let msg := (batch b concrete u).q
  have len : lead.length = 9294 := by
    have start := DenseLaunch.through b.v b.e jobs concrete top wide
    have ready : (DenseLaunch.gkr b.job b.v b.e concrete).value.status = .ready u.layer :=
      ((early_iff ..).mp on).1
    rw [← j,DensePassage.Reaches,ready] at start
    exact start.1
  have two : key.length = 2 := rfl
  have cut : (lead ++ key).length = 9296 := by rw [List.length_append,len,two]
  have size : msg.length = 18 :=
    DenseProposal.width (DenseMixing.mix b.job (gamma u.seed))
      (DenseOpening.resume b.v b.e u.layer DenseProposal.blank u.nonce u.seed)
  change q.words = lead ++ (key ++ (msg ++ tail)) at wire
  have front : q.words.take 9294 = lead.take 9294 := by
    rw [wire,List.take_left' len,List.take_of_length_le len.le]
  have nonce : chunk q.words 9294 2 = key := by
    rw [wire,chunk,← len,List.drop_left,List.take_left' two]
  have body : chunk q.words 9296 18 = msg := by
    rw [wire,chunk,← List.append_assoc,← cut,List.drop_left,List.take_left' size]
  exact (concrete_cut q jobs b j v e top wide on front nonce).2 c
    (congrArg (evalAt q.session) body)

/-! ## Identify the earlier proposal inside the actual live call -/

def setup (p : DenseFirstSelection.Plan) (d : Source) (H : Oracle) :=
  DenseBatchPosting.config p.jobs p.input.view d.extra false H

variable {qs : List (Command U)} {table : JobTable} {b : FixedExecution.Bound U}
  {eng : FixedExecution.Engine B K Word} {cal : Calendars}
  {p : DenseFirstSelection.Plan} {d : Source} {o : Opening} {w : Recipe}

theorem from_slot (h : Slot qs b.app.scope table o w) :
    Masks.TopOK (input o w).input.view.tops = true := by
  obtain ⟨n,ok,_⟩ := (DenseFirstAdmission.opening_iff o w).mp h.read
  exact ((DenseFirstAdmission.good_iff o n).mp ok).2.2.1

theorem live (idx : DenseFirstSelection.register qs b.app.scope table = some p)
    (on : (DenseFirstSelection.execute qs table b eng cal H).value = some d)
    (m : Nat) (idle : Offer) :
    let s := DenseFirstSelection.clock b eng
    let cfg := App.config (current p.input H)
    let sel := DenseFirstSelection.fifth (cal p.code)
    let r := DenseFirstSelection.execute qs table b eng cal
    p.input.valid = true ∧ d.jobs = p.jobs ∧ d.base = p.input.view ∧
    d.select = sel ∧ Header (setup p d H) H ∧
    (∃ stage, DenseFirstAdaptive.closed cfg s
      (DenseFirstAdaptive.run cfg s (cfg.fuel+1) [] H).value = some stage ∧
      DenseFirstExternal.delivered stage = some d.extra) ∧
    (whole m idle r H).value =
      (DenseFirstChronology.publicOffer m p.jobs p.input.view d.extra sel
        (DenseFirstCoverage.retained p.jobs p.input.view d.extra) H).value := by
  intro s cfg sel route
  have eq : route = DenseFirstSelection.route p.input s (cal p.code) p.jobs := by
    change route = DenseFirstSelection.choose b eng cal p
    unfold route DenseFirstSelection.execute
    rw [idx]
  change (route H).value = some d at on
  have val := (DenseFirstAdaptive.executed on m idle).1
  rw [eq] at on
  obtain ⟨ok,j,v,sched,choose,stage⟩ := DenseFirstSelection.routedFields on
  have len := (DenseFirstExternal.committed ok).2.1
  refine ⟨ok,j,v,sched,⟨rfl,DenseGkrPosted.lead_size p.jobs p.input.view H len⟩,stage,?_⟩
  rw [val,DenseFirstChronology.Source.caller,j,v,sched,choose]

theorem four_packet (idx : DenseFirstSelection.register qs b.app.scope table = some p)
    (on : (DenseFirstSelection.execute qs table b eng cal H).value = some d)
    (top : Masks.TopOK p.input.view.tops = true) (space : 192 ≤ m+10) (idle : Offer)
    {z : DenseBatchPosting.Receipt} (four : Returns (setup p d H) H z) :
    let u : Early := ⟨z.l,z.n,z.d⟩
    let r := DenseFirstSelection.execute qs table b eng cal
    let o := (whole m idle r H).value
    early (setup p d H) H = some u ∧ o.jobs = p.jobs ∧
    o.view = (setup p d H).v ∧ o.external = d.extra ∧
    chunk o.words 9296 18 = (batch (setup p d H) H u).q := by
  intro u r out
  obtain ⟨ok,_,_,_,hdr,_,val⟩ := live idx on m idle
  have len := (DenseFirstExternal.committed ok).2.1
  have offer := DenseFirstAgreement.offered_prefix (jobs := p.jobs) (v := p.input.view)
    (e := d.extra) (H := H) space (DenseFirstSelection.fifth (cal p.code)) top len four
  obtain ⟨j,v,e,pre⟩ := offer
  have msg := (DenseRetainedPrior.chronology (jobs := p.jobs) hdr rfl top four).1.2.1
  have eq : out = (DenseFirstChronology.publicOffer m p.jobs p.input.view d.extra
      (DenseFirstSelection.fifth (cal p.code))
      (DenseFirstCoverage.retained p.jobs p.input.view d.extra) H).value := val
  rw [eq]
  refine ⟨(early_iff ..).mpr ⟨four.ready,four.batch⟩,j,v,e,?_⟩
  rw [← DensePrefixRead.restrict_chunk _ (i := 9296) (n := 18)
    (show 9296 + 18 ≤ 9452 by decide),pre]
  exact msg.symm

/-- Compare actual evaluations, including unequal encodings. There
is no requirement of a copied tape, equal fifth winner, or equal later
transcript. The four-return premise identifies the actual caller chunk. -/
theorem live_discrepancy (idx : DenseFirstSelection.register qs b.app.scope table = some p)
    (on : (DenseFirstSelection.execute qs table b eng cal H).value = some d)
    (top : Masks.TopOK p.input.view.tops = true) (space : 192 ≤ m+10) (idle : Offer)
    {z : DenseBatchPosting.Receipt} (four : Returns (setup p d H) H z)
    (q : Receipt) (c : clears q.session p.jobs) :
    let call := whole m idle (DenseFirstSelection.execute qs table b eng cal)
    let actual := chunk (call H).value.words 9296 18
    let v := evalAt q.session actual
    (v ≠ expected p.jobs q.session ∧ ¬ sameInputs q.session ⟨z.l,z.n,z.d⟩) ∨
    (v = expected p.jobs q.session ∧
      evalAt q.session (chunk q.words 9296 18) ≠ v ∧ chunk q.words 9296 18 ≠ actual) := by
  intro call actual v
  have fields := four_packet idx on top space idle four
  have packet : actual = (batch (setup p d H) H ⟨z.l,z.n,z.d⟩).q :=
    fields.2.2.2.2
  by_cases eq : v = expected p.jobs q.session
  · have ne : evalAt q.session (chunk q.words 9296 18) ≠ v := by
      rw [← (DensePrefixFold.folded q.verified).1,eq]
      exact ((clearing_iff p.jobs q).mp c).1
    exact Or.inr ⟨eq,ne,fun e => ne (congrArg (evalAt q.session) e)⟩
  · refine Or.inl ⟨eq,fun same => eq ?_⟩
    change evalAt q.session actual = _
    rw [packet]
    exact inputs_suffice (jobs := p.jobs) (b₀ := setup p d H) rfl q.session same H


/-! ## Registered rows and independent histories -/

open DenseCausalSchedule.Budget (family)

def sameRecord (q q' : Receipt) :=
  q.view = q'.view ∧ q.external = q'.external ∧ q.reference = q'.reference ∧
    q.words = q'.words ∧ q.calls = q'.calls ∧ q.reads = q'.reads ∧ q.actions = q'.actions

theorem transport {q q' : Receipt} (eq : sameRecord q q') (jobs : Masks.Jobs) :
    clears q.session jobs ↔ clears q'.session jobs := by
  obtain ⟨v,e,ref,ws,cs,rs,act⟩ := eq
  have h := q.verified
  rw [v,e,ref,ws,cs,rs,act] at h
  exact DenseFirstSelection.sameClear h q'.verified jobs

/-- Only the first 9316 words enter these four verifier projections.
This statement concerns a verified return, with no generator premise. -/
theorem first_fields (q : Receipt) :
    let xs := q.words.take 9316
    q.session.gkr.layer = DensePrefixOnly.recover q.view q.external xs ∧
    q.session.batchSeed = DensePrefixFold.batch q.view q.external xs ∧
    q.session.words = chunk xs 9296 18 ∧
    q.session.foldSeed = DensePrefixFold.foldKey q.view q.external xs := by
  intro xs
  unfold xs
  rw [DensePrefixCuts.layer _ _ _ (by decide : 9294 ≤ 9316),
    DensePrefixCuts.previous _ _ _ (by decide : 9296 ≤ 9316),
    DensePrefixRead.restrict_chunk _ (i := 9296) (n := 18) (by decide : 9296+18 ≤ 9316),
    DensePrefixCuts.alpha _ _ _ (le_refl 9316)]
  exact ⟨(DensePrefixProject.reconstruct q.verified.front).symm,
    (DensePrefixFold.batch_at q.verified).1,(DensePrefixFold.folded q.verified).1,
    (DensePrefixFold.folded q.verified).2.1⟩

/-- An alternative to matching every call, action and suffix. The
post-update comparison contains only the fields used by gap. Each
receipt still has its own successful verifier derivation. -/
def sameReturn (q q' : Receipt) :=
  q.view = q'.view ∧ q.external = q'.external ∧ q.words.take 9316 = q'.words.take 9316 ∧
    dec6 q.session.post.claim = dec6 q'.session.post.claim ∧
    q.session.post.z.map dec6 = q'.session.post.z.map dec6 ∧
    dec6 q.session.post.scale = dec6 q'.session.post.scale ∧
    q.session.post.entries = q'.session.post.entries

theorem returned {q q' : Receipt} (eq : sameReturn q q') (jobs : Masks.Jobs) :
    clears q.session jobs ↔ clears q'.session jobs := by
  obtain ⟨v,e,ws,claim,point,scale,entries⟩ := eq
  have len := congrArg List.length point
  rw [List.length_map,List.length_map] at len
  obtain ⟨l₁,b₁,w₁,f₁⟩ := first_fields q
  obtain ⟨l₂,b₂,w₂,f₂⟩ := first_fields q'
  rw [v,e,ws] at l₁ b₁ f₁
  rw [ws] at w₁
  rw [clearing_iff jobs q,clearing_iff jobs q']
  unfold evalAt expected DenseAffineBase.gap DenseFirstRound.targetTable DenseQuadratic.truth
  rw [l₁.trans l₂.symm,b₁.trans b₂.symm,w₁.trans w₂.symm,f₁.trans f₂.symm,
    claim,point,scale,len,entries]

/-- The job family and the input streams suffice even if the return
carries a different verification witness. The ordinal is preserved
in the source records. Any occurrence can cover an existential event. -/
theorem independent_absence {h : Records m A} {k : History m D}
    (gap : DenseFirstResidual.unlinked idle r cal p h k x) :
    ∀ (j : Nat) row i q, (k x).rows[j]? = some row →
      row.work = some i → row.receipt = some q → clears q.session (family i) →
      family i = p.jobs → ∀ y ∈ (h x).rows, ∀ v q',
        readRow cal p y x = some (v,q') → ¬ (sameRecord q q' ∨ sameReturn q q') := by
  intro _ _ i q _ _ _ c eq y mem v q' hit copied
  have absent := ((DenseFirstResidual.independent_iff idle r cal p h k x).mp gap).2.1
  obtain ⟨_,_,_,_,_,_,jobs',_⟩ := DenseFirstSelection.observedAt
    (cal := cal) (p := p) (raw := fun _ => y.file) (x := x) hit
  refine absent ⟨y,mem,v,q',hit,?_⟩
  rw [jobs',← eq]
  rcases copied with full | localEq
  · exact (transport full (family i)).mp c
  · exact (returned localEq (family i)).mp c

/-- The registered file is unpacked independently. A raw comparison
failure without an actual clearing and a verified ledger is insufficient. -/
def explained (cal : Calendars) (p : DenseFirstSelection.Plan) (r : Route)
    (y : DenseFirstResidual.Row A) (x : Population m) :=
  let H := oracle (sample x)
  ∃ v q, readRow cal p y x = some (v,q) ∧ v.jobs = p.jobs ∧
    clears q.session p.jobs ∧
    evalAt q.session q.session.words ≠ expected p.jobs q.session ∧
    DenseFirstAgreement.survives p.jobs q ∧ ¬ custody p.jobs q ∧
    ((r H).value = none ∨
      ∃ d, (r H).value = some d ∧ failure p.jobs q.session (setup p d H) H)

theorem explain {y : DenseFirstResidual.Row A} (c : clearing (readRow cal p y) x) (r : Route) :
    explained cal p r y x := by
  unfold explained
  intro H
  obtain ⟨v,q,hit,yes⟩ := c
  obtain ⟨_,_,_,_,_,_,j,_⟩ := DenseFirstSelection.observedAt
    (cal := cal) (p := p) (raw := fun _ => y.file) (x := x) hit
  rw [j] at yes
  refine ⟨v,q,hit,j,yes,((clearing_iff p.jobs q).mp yes).1,
    DenseFirstAgreement.necessary (r := q) yes,no_copy (q := q) yes,?_⟩
  cases on : (r H).value with
  | none => exact Or.inl rfl
  | some e =>
    exact Or.inr ⟨e,rfl,necessary (q := q) (b₀ := setup p e H) rfl yes H⟩

/-- On the actual registered route, return the receipt, posting and
disagreement in a single witness, with the same jobs and scheduler.
The case of an absent second report is characterized by early_stop. -/
theorem remainder (idx : DenseFirstSelection.register qs b.app.scope table = some p)
    {y : DenseFirstResidual.Row A}
    (rem : DenseFirstSelection.event idle (DenseFirstSelection.execute qs table b eng cal)
      (readRow cal p y) .remainder x) :
    let H := oracle (sample x)
    let r := DenseFirstSelection.execute qs table b eng cal
    let call := whole m idle r
    ∃ v q d, readRow cal p y x = some (v,q) ∧ v.jobs = p.jobs ∧
      (r H).value = some d ∧ d.jobs = p.jobs ∧ d.base = p.input.view ∧
      d.select = DenseFirstSelection.fifth (cal p.code) ∧
      clears q.session p.jobs ∧ DenseFirstSelection.exception call H p.jobs q ∧
      failure p.jobs q.session (setup p d H) H ∧
      (∀ u, early (setup p d H) H = some u →
        sameInputs q.session u →
        evalAt q.session (chunk q.words 9296 18) ≠ evalAt q.session (batch (setup p d H) H u).q) ∧
      (Masks.TopOK p.input.view.tops = true → 192 ≤ m+10 →
        ∀ z, Returns (setup p d H) H z →
          sameInputs q.session ⟨z.l,z.n,z.d⟩ →
          evalAt q.session (chunk q.words 9296 18) ≠
            evalAt q.session (chunk (call H).value.words 9296 18)) := by
  intro H r call
  obtain ⟨_,_,v,q,d,hit,on,yes,_,_,exceptional⟩ := DenseFirstSelection.remainderFields rem
  obtain ⟨_,_,_,_,_,_,j,_⟩ := DenseFirstSelection.observedAt
    (cal := cal) (p := p) (raw := fun _ => y.file) (x := x) hit
  rw [j] at yes exceptional
  obtain ⟨_,dj,base,sel,_⟩ := live idx on m idle
  refine ⟨v,q,d,hit,j,on,dj,base,sel,yes,exceptional,
    necessary (q := q) (b₀ := setup p d H) rfl yes H,?_,?_⟩
  · intro u _ same
    rw [← (DensePrefixFold.folded q.verified).1,
      inputs_suffice (jobs := p.jobs) (b₀ := setup p d H) rfl _ same H]
    exact ((clearing_iff p.jobs q).mp yes).1
  · intro top space z four same
    have split := live_discrepancy idx on top space idle four q yes
    exact (split.resolve_left (fun bad => bad.2 same)).2.1

/-! ## A single union with the original preflight and independent route -/

def memory (r : Route) (xs : List Commitment) (t : Blocks.Table m) :=
  let H := oracle t
  (∃ a ∈ xs, MemoryTail.excess a H ∨ MemoryTail.Recorded.over a H ∨
    (a.valid = true ∧ MemoryTail.Long H (MemoryTail.active a H))) ∨
  MemoryTail.budget + 8 < (r H).log.length

def registered (qs : List (Command U)) (scope : Nat) (table : JobTable) :=
  MemoryTail.owners (DenseFirstSelection.register qs scope table)

theorem memory_iff (qs : List (Command U)) (table : JobTable) (b : FixedExecution.Bound U)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (t : Blocks.Table m) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    memory r xs t ↔ t ∈ MemoryTail.many m xs := by
  intro r xs
  constructor
  · rintro (⟨a,mem,hit⟩ | big)
    · apply MemoryTail.covered mem
      rcases hit with excess | over | ⟨valid,long⟩
      · exact MemoryTail.excess_paid excess
      · exact MemoryTail.Recorded.charged over
      · exact DenseLaneBounds.mem_bucket.mpr ⟨mem_univ _,valid,long⟩
    · exact Classical.byContradiction fun off =>
        Nat.not_lt_of_ge (MemoryTail.route_length qs table b eng cal t off) big
  · intro hit
    left
    unfold xs registered at hit ⊢
    cases h : DenseFirstSelection.register qs b.app.scope table with
    | none =>
      rw [h,MemoryTail.owners,MemoryTail.many] at hit
      simp at hit
    | some p =>
      rw [h,MemoryTail.owners,MemoryTail.many,MemoryTail.many,union_empty] at hit
      exact ⟨p.input,List.mem_cons_self,Or.inr (Or.inr (DenseLaneBounds.mem_bucket.mp hit).2)⟩

def alarms (r : Route) (xs : List Commitment) (g : Registry) (mix : DenseMix.Policy m)
    (n : Nat) (b₀ : DenseFirstCoverage.Plan U) (t : Blocks.Table m) :=
  DenseFirstResidual.alarm g mix n b₀ t ∨ memory r xs t ∨ PollBudget.pollAlarm g m (oracle t)

theorem alarms_paid (qs : List (Command U)) (table : JobTable) (b : FixedExecution.Bound U)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars)
    {g : Registry} {mix : DenseMix.Policy m} {n : Nat} {archive : DenseFirstCoverage.Plan U}
    (space : 192 ≤ m+10) (idle : Offer) (t : Blocks.Table m) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    alarms r xs g mix n archive t → t ∈ paid m idle r xs := by
  intro r xs hit
  rcases hit with fifth | first | poll
  · exact mem_union_left _ (mem_union_right _ (DenseFirstResidual.spillOnly space fifth))
  · exact mem_union_right _ ((memory_iff qs table b eng cal t).mp first)
  · exact mem_union_left _ (mem_union_right _ (PollBudget.poll_sub g space t poll))

def debt (idle : Offer) (r : Route) (xs : List Commitment) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (x : Population m) :=
  sample x ∉ MemoryTail.many m xs ∧ DenseFirstResidual.residual idle r cal p h x ∧
    ∃ y ∈ (h x).rows, DenseFirstResidual.unpaidRow idle r cal p y x ∧ explained cal p r y x

def attached (idle : Offer) (r : Route) (xs : List Commitment) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (x : Population m) :=
  sample x ∉ MemoryTail.many m xs ∧ DenseFirstResidual.due idle r cal p h x ∧
    ∃ y ∈ (h x).rows, y.requested = true ∧
      DenseFirstSelection.event idle r (readRow cal p y) .remainder x ∧
      DenseFirstResidual.unpaidRow idle r cal p y x ∧ explained cal p r y x

def gap (idle : Offer) (r : Route) (xs : List Commitment) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (k : History m D) (x : Population m) :=
  sample x ∉ MemoryTail.many m xs ∧ DenseFirstResidual.unlinked idle r cal p h k x

/-- An independent exception supplies an actual ordinal, the two
verifier tests, and failure of both ways to identify a registered
clearing. Rows are compared across the whole log, including retries. -/
theorem gap_witness {h : Records m A} {k : History m D}
    (miss : gap idle r xs cal p h k x) :
    ∃ (j : Nat), ∃ row i q, (k x).rows[j]? = some row ∧ row.work = some i ∧
      row.receipt = some q ∧ clears q.session (family i) ∧ ¬ custody (family i) q ∧
      evalAt q.session q.session.words ≠ expected (family i) q.session ∧
      DenseAffineBase.gap (DenseFirstRound.targetTable q.session (family i)) q.session.post = 0 ∧
      (family i ≠ p.jobs ∨
        ∀ y ∈ (h x).rows, ∀ v q', readRow cal p y x = some (v,q') →
          ¬ (sameRecord q q' ∨ sameReturn q q')) := by
  obtain ⟨j,row,i,q,atJ,work,recpt,c⟩ :=
    ((DenseFirstResidual.independent_iff idle r cal p h k x).mp miss.2).2.2
  have test := (clearing_iff (family i) q).mp c
  refine ⟨j,row,i,q,atJ,work,recpt,c,no_copy (q := q) c,test.1,test.2,?_⟩
  by_cases same : family i = p.jobs
  · exact Or.inr (independent_absence miss.2 j row i q atJ work recpt c same)
  · exact Or.inl same

theorem debt_iff (idle : Offer) (r : Route) (xs : List Commitment) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (x : Population m) :
    debt idle r xs cal p h x ↔ observed cal p h x ∧ sample x ∉ paid m idle r xs := by
  have old := DenseFirstResidual.residual_iff idle r cal p h x
  constructor
  · rintro ⟨out,rest,_⟩
    exact ⟨(old.mp rest).1,fun hit => (mem_union.mp hit).elim (old.mp rest).2 out⟩
  · rintro ⟨obs,off⟩
    have prev : sample x ∉ DenseFirstResidual.pool m idle r :=
      fun hit => off (mem_union_left _ hit)
    refine ⟨fun hit => off (mem_union_right _ hit),old.mpr ⟨obs,prev⟩,?_⟩
    obtain ⟨y,mem,c⟩ := obs
    exact ⟨y,mem,DenseFirstResidual.uncovered (fun hit => prev (mem_union_left _ hit)) c,
      explain c r⟩

/-- Specialize an unpaid observation to the actual owner, scheduler,
and block. Either a specific issued probe differs on this table or the
same block's prefix identifies the draw and eliminates every stopped
dispatch explanation. The discrepancy branch carries no rarity claim. -/
theorem owner_debt (slot : Slot qs b.app.scope table o w)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (space : 192 ≤ m+10)
    {z : Block} (cert : Certified (input o w).input (DenseFirstSelection.clock b eng) z)
    (h : Records m A) (x : Population m) :
    let p := input o w
    let s := DenseFirstSelection.clock b eng
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    let H := oracle (sample x)
    let cfg := App.config (current p.input H)
    let idle := idleAt p.input.view
    let call := whole m idle r
    debt idle r xs cal p h x →
    Clash cfg H z (r H).log ∨
      (¬ Clash cfg H z (r H).log ∧ z.ps.length ≤ MemoryTail.budget ∧
       (DenseFirstAdaptive.run cfg s z.ps.length [] H).log =
         DenseFirstResidual.capture cfg z.ps ∧
       ∃ y ∈ (h x).rows, ∃ v q d, readRow cal p y x = some (v,q) ∧
         DenseFirstSelection.event idle r (readRow cal p y) .remainder x ∧
         (r H).value = some d ∧ d.jobs = p.jobs ∧ d.base = p.input.view ∧
         d.select = DenseFirstSelection.fifth (cal p.code) ∧
         d.extra = DenseFirstAdaptive.words (DenseFirstResidual.reply p.input z.job.winner H) ∧
         clears q.session p.jobs ∧ DenseFirstSelection.exception call H p.jobs q ∧
         failure p.jobs q.session (setup p d H) H ∧
         ∀ a, Returns (setup p d H) H a → sameInputs q.session ⟨a.l,a.n,a.d⟩ →
           evalAt q.session (chunk q.words 9296 18) ≠
             evalAt q.session (chunk (call H).value.words 9296 18)) := by
  intro p s r xs H cfg idle call owing
  by_cases clash : Clash cfg H z (r H).log
  · exact Or.inl clash
  right
  have eq : r = DenseFirstSelection.choose b eng cal p :=
    DenseFirstResidual.live_eq (b := b) slot eng cal
  have same : DenseFirstResidual.agreesAt p.input s z (sample x) := by
    apply (DenseFirstResidual.prefix_iff cert (sample x) (cal p.code) p.jobs).1.mpr
    rw [eq] at clash
    exact clash
  have sub : p.input ∈ xs := by
    unfold xs registered
    rw [slot.index,MemoryTail.owners]
    exact List.mem_cons_self
  have off := ((debt_iff idle r xs cal p h x).mp owing).2
  obtain ⟨_,pass⟩ := cert.passed
  have probes := MemoryTail.Recorded.observed pass cert.cores (current p.input H)
    (short off sub cert.valid)
  rw [MemoryTail.Recorded.local_bill] at probes
  have count := probes.resolve_right (DenseFirstResidual.agrees_noDrift same)
  have gen := (DenseFirstResidual.generated_iff cert (sample x) (cal p.code) p.jobs).1.mp same
  obtain ⟨_,_,y,mem,unpaid,_⟩ := owing
  have rem : DenseFirstSelection.event idle r (readRow cal p y) .remainder x := by
    rcases unpaid.2 with miss | later
    · exact (DenseFirstResidual.noMiss (b := b) (eng := eng) slot cert same idle cal y miss.1).elim
    · exact later.1
  obtain ⟨v,q,d,hit,_,on,j,base,sel,c,exceptional,fault,_,compare⟩ :=
    remainder (b := b) (eng := eng) (cal := cal) (p := p) slot.index rem
  refine ⟨clash,count,gen,y,mem,v,q,d,hit,rem,on,j,base,sel,?_,c,exceptional,fault,
    compare (from_slot (b := b) slot) space⟩
  have actual : (r H).value = some d := on
  rw [eq] at actual
  obtain ⟨d',on',draw⟩ :=
    (DenseFirstResidual.prefixDispatch cert (sample x) (cal p.code) p.jobs same).2
  have ident : d = d' := Option.some.inj (actual.symm.trans on')
  rw [ident,DenseFirstResidual.reply_eq]
  exact draw

theorem attached_iff (slot : Slot qs b.app.scope table o w)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (idle : Offer)
    (xs : List Commitment) (h : Records m A) (x : Population m) :
    let p := input o w
    let r := DenseFirstSelection.execute qs table b eng cal
    attached idle r xs cal p h x ↔
      anywhere (project cal p r h) x ∧ sample x ∉ paid m idle r xs := by
  intro p r
  have old := DenseFirstResidual.due_iff (b := b) slot eng cal idle h x
  constructor
  · rintro ⟨out,rest,_⟩
    exact ⟨(old.mp rest).1,fun hit => (mem_union.mp hit).elim (old.mp rest).2 out⟩
  · rintro ⟨yes,off⟩
    have prev : sample x ∉ DenseFirstResidual.pool m idle r :=
      fun hit => off (mem_union_left _ hit)
    have due := old.mpr ⟨yes,prev⟩
    refine ⟨fun hit => off (mem_union_right _ hit),due,?_⟩
    obtain ⟨_,y,mem,req,rem,u⟩ := due
    exact ⟨y,mem,req,rem,u,explain (DenseFirstSelection.remainder_iff.mp rem).1 r⟩


theorem disjoint_split (idle : Offer) (r : Route) (xs : List Commitment)
    (cal : Calendars) (p : DenseFirstSelection.Plan) (h : Records m A) (k : History m D)
    (x : Population m) :
    let first := debt idle r xs cal p h x
    let second := gap idle r xs cal p h k x
    (first ∨ second ↔ (anywhere k x ∨ observed cal p h x) ∧ sample x ∉ paid m idle r xs) ∧
      ¬ (first ∧ second) := by
  intro first second
  have d₁ := debt_iff idle r xs cal p h x
  have d₂ := DenseFirstResidual.independent_iff idle r cal p h k x
  refine ⟨⟨?_,?_⟩,fun both => (d₂.mp both.2.2).2.1 (d₁.mp both.1).1⟩
  · rintro (yes | ⟨out,rest⟩)
    · exact ⟨Or.inr (d₁.mp yes).1,(d₁.mp yes).2⟩
    · obtain ⟨prev,_,yes⟩ := d₂.mp rest
      exact ⟨Or.inl yes,fun hit => (mem_union.mp hit).elim prev out⟩
  · rintro ⟨yes,off⟩
    by_cases obs : observed cal p h x
    · exact Or.inl (d₁.mpr ⟨obs,off⟩)
    exact Or.inr ⟨fun hit => off (mem_union_right _ hit),
      d₂.mpr ⟨fun hit => off (mem_union_left _ hit),obs,yes.resolve_right obs⟩⟩

/-- Also cover the full auxiliary CPU risk on the same carrier. A
stopped route retains its missed receipt even if its idle test happens
to be in that larger carrier. No observation is dropped on that basis. -/
theorem registered_price (qs : List (Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) (idle : Offer) (room : 1712 ≤ m+10)
    (E R : Population m → Prop) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    (∀ x, E x → sample x ∉ paid m idle r xs → R x) →
      chance (fun x => E x ∨ MemoryTail.risk idle r xs x) ≤ chance R + rate xs.length := by
  intro r xs inc
  have spec : Spec m 5 r := DenseFirstSelection.executionSpec qs table b eng cal room
  have sub (x : Population m) (hit : E x ∨ MemoryTail.risk idle r xs x) :
      R x ∨ sample x ∈ MemoryTail.together m idle r xs := by
    rcases hit with yes | risk
    · by_cases inside : sample x ∈ paid m idle r xs
      · exact Or.inr (carrier_iff.mpr (.inl inside))
      · exact Or.inl (inc x yes inside)
    · exact Or.inr (MemoryTail.registered_risk qs table b eng cal idle x risk)
  exact debit_once spec room idle xs _ _ sub

/-- The independent history may have any focus, number of rows and
receipt stream. Compare with all files, including unrequested ones.
The fifth registry g need not be the first caller's calendar adapter. -/
theorem independent_price (qs : List (Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (room : 1712 ≤ m+10) (cal : Calendars) (g : Registry) (mix : DenseMix.Policy m)
    (n : Nat) (h : Records m A) (k : History m D) (p : DenseFirstSelection.Plan)
    (idx : DenseFirstSelection.register qs b.app.scope table = some p) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    let idle := idleAt p.input.view
    let archive := book qs b.app.scope table
    let rest := fun x => debt idle r xs cal p h x ∨ gap idle r xs cal p h k x
    let cases₀ := fun x => DenseFirstResidual.left g mix n archive k x ∨
      DenseFirstResidual.other g mix n archive k x
    let event := fun x => anywhere k x ∨ observed cal p h x ∨ alarms r xs g mix n archive (sample x)
    xs = [p.input] ∧
    (∀ x, cases₀ x → rest x ∨ sample x ∈ paid m idle r xs) ∧
    (∀ x, rest x ↔ event x ∧ sample x ∉ paid m idle r xs) ∧
    chance event ≤ chance rest + rate 1 ∧
    chance (fun x => event x ∨ MemoryTail.risk idle r xs x) ≤
      chance rest + (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  intro r xs idle archive rest cases₀ event
  have owners : xs = [p.input] := by
    unfold xs registered
    rw [idx,MemoryTail.owners]
  have len : xs.length = 1 := congrArg List.length owners
  have spec : Spec m 5 r := DenseFirstSelection.executionSpec qs table b eng cal room
  have space : 192 ≤ m+10 := by omega
  have cut (x : Population m) : rest x ↔ event x ∧ sample x ∉ paid m idle r xs := by
    have split := (disjoint_split idle r xs cal p h k x).1
    constructor
    · intro hit
      obtain ⟨yes,off⟩ := split.mp hit
      exact ⟨yes.imp_right (fun ob => Or.inl ob),off⟩
    · rintro ⟨yes,off⟩
      apply split.mpr
      refine ⟨?_,off⟩
      rcases yes with old | seen | high
      · exact Or.inl old
      · exact Or.inr seen
      · exact (off (alarms_paid qs table b eng cal space idle (sample x) high)).elim
  have inc (x : Population m) (e : event x) (off : sample x ∉ paid m idle r xs) : rest x :=
    (cut x).mpr ⟨e,off⟩
  refine ⟨owners,?_,cut,?_,?_⟩
  · intro x hit
    by_cases inside : sample x ∈ paid m idle r xs
    · exact Or.inr inside
    have old := ((DenseFirstResidual.preflight_iff g mix n archive k x).mp hit).2
    exact Or.inl (inc x (Or.inl old) inside)
  · have h₁ := price spec room idle xs event rest inc
    rw [len] at h₁
    exact h₁
  · exact (registered_price qs table b eng cal idle room event rest inc).trans
      (add_le_add le_rfl (margin (MemoryTail.one (DenseFirstSelection.register qs b.app.scope table))).2)

/-- The proper release. The attached event needs only a live remainder.
The larger event includes the independent follow-up files and retains
the possibility of a miss. Both statements use the same carrier. -/
theorem preflight (slot : Slot qs b.app.scope table o w) (room : 1712 ≤ m+10)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (g : Registry)
    (mix : DenseMix.Policy m) (n : Nat) (h : Records m A) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    let p := input o w
    let idle := idleAt p.input.view
    let reg := calendars cal g
    let archive := book qs b.app.scope table
    let hist := project cal p r h
    let actual := fun x => anywhere hist x ∨
      DenseCallerCharge.Admission.overrun reg mix n archive
        (DenseSpill.threshold archive n) (sample x)
    let event := fun x => actual x ∨ alarms r xs reg mix n archive (sample x)
    let rest := attached idle r xs cal p h
    DenseFirstAdmission.preflight qs b.app.scope table = true ∧
    DenseSpill.threshold archive n = DenseSpill.allowance n ∧
    xs = [p.input] ∧
    (∀ t : Blocks.Table m, (DenseFirstAdaptive.unionAt m idle r (oracle t)).card ≤ 729) ∧
    (∀ x, rest x ↔ event x ∧ sample x ∉ paid m idle r xs) ∧
    chance event ≤ chance rest + rate 1 ∧
    chance event ≤ chance rest +
      (DenseFirstJoint.units (DenseFirstResidual.count qs b.app.scope table) : ℚ) / 2^209 ∧
    chance (fun x => event x ∨ observed cal p h x ∨ MemoryTail.risk idle r xs x) ≤
      chance (debt idle r xs cal p h) + rate 1 := by
  intro r xs p idle reg archive hist actual event rest
  have spec : Spec m 5 r := DenseFirstSelection.executionSpec qs table b eng cal room
  have space : 192 ≤ m+10 := by omega
  have owners : xs = [p.input] := by
    unfold xs registered
    rw [slot.index,MemoryTail.owners]
  have len : xs.length = 1 := congrArg List.length owners
  have cut (x : Population m) : rest x ↔ event x ∧ sample x ∉ paid m idle r xs := by
    have split := attached_iff (b := b) slot eng cal idle xs h x
    have sub : alarms r xs reg mix n archive (sample x) → sample x ∈ paid m idle r xs :=
      alarms_paid qs table b eng cal space idle (sample x)
    constructor
    · intro u
      obtain ⟨yes,off⟩ := split.mp u
      exact ⟨Or.inl (Or.inl yes),off⟩
    · rintro ⟨(yes | alert),off⟩
      · rcases yes with cleared | high
        · exact split.mpr ⟨cleared,off⟩
        · exact (off (sub (Or.inl (Or.inr (Or.inl high))))).elim
      · exact (off (sub alert)).elim
  have direct := price spec room idle xs event rest
    (fun x yes off => (cut x).mpr ⟨yes,off⟩)
  rw [len] at direct
  refine ⟨slot.valid,?_,owners,DenseFirstAdaptive.unionBound spec idle space,cut,
    direct,?_,?_⟩
  · have entries : (DenseFirstCoverage.entries archive).length = 1 :=
      (DenseFirstAdmission.entry_count qs b.app.scope (DenseFirstAdmission.register table)).trans
        slot.number
    rw [DenseSpill.threshold,entries,Nat.one_mul]
  · rw [slot.number]
    exact direct.trans (add_le_add le_rfl (margin (by decide : 1 ≤ 4096)).2)
  · let all := fun x => event x ∨ observed cal p h x ∨ MemoryTail.risk idle r xs x
    have inc (x : Population m) (yes : all x) :
        debt idle r xs cal p h x ∨ sample x ∈ MemoryTail.together m idle r xs := by
      by_cases inside : sample x ∈ paid m idle r xs
      · exact Or.inr (carrier_iff.mpr (.inl inside))
      rcases yes with hit | obs | risk
      · have due := (cut x).mpr ⟨hit,inside⟩
        obtain ⟨_,_,y,mem,_,rem,_⟩ := due
        exact Or.inl ((debt_iff idle r xs cal p h x).mpr
          ⟨⟨y,mem,(DenseFirstSelection.remainder_iff.mp rem).1⟩,inside⟩)
      · exact Or.inl ((debt_iff idle r xs cal p h x).mpr ⟨obs,inside⟩)
      · exact Or.inr (MemoryTail.registered_risk qs table b eng cal idle x risk)
    have bound := debit_once spec room idle xs all (debt idle r xs cal p h) inc
    rw [len] at bound
    exact bound


/-- When registration fails there is no initial route log and no
owner tail to charge. Preserve every independently supplied clearing.
No registered receipt comparison is manufactured in this branch. -/
theorem missing (qs : List (Command U)) (table : JobTable) (b : FixedExecution.Bound U)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (room : 1712 ≤ m+10)
    (noneAt : DenseFirstSelection.register qs b.app.scope table = none)
    (idle : Offer) (g : Registry) (mix : DenseMix.Policy m) (n : Nat) (k : History m D) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := registered qs b.app.scope table
    let archive := book qs b.app.scope table
    xs = [] ∧ (∀ H, (r H).value = none ∧ (r H).log = []) ∧
    (∀ t : Blocks.Table m, ¬ memory r xs t) ∧
    (∀ t : Blocks.Table m, t ∈ paid m idle r xs ↔ t ∈ DenseSpill.Window.rare m) ∧
    chance (fun x => anywhere k x ∨ alarms r xs g mix n archive (sample x)) ≤
      chance (fun x => anywhere k x ∧ sample x ∉ DenseSpill.Window.rare m) +
        (((2^46 : Nat) : ℚ) + 2) / 2^256 := by
  intro r xs archive
  have empty : xs = [] := by unfold xs registered; rw [noneAt,MemoryTail.owners]
  have off (H : Oracle) : (r H).value = none ∧ (r H).log = [] := by
    unfold r DenseFirstSelection.execute
    rw [noneAt]
    exact ⟨rfl,rfl⟩
  have no (t : Blocks.Table m) : ¬ memory r xs t := by
    intro hit
    have mem : t ∈ MemoryTail.many m xs := (memory_iff qs table b eng cal t).mp hit
    rw [empty,MemoryTail.many] at mem
    simp at mem
  have only (t : Blocks.Table m) : t ∈ paid m idle r xs ↔ t ∈ DenseSpill.Window.rare m := by
    simp [paid,DenseFirstResidual.pool,DenseFirstResidual.active,empty,MemoryTail.many,
      (off (oracle t)).1]
  refine ⟨empty,off,no,only,?_⟩
  let rest := fun x => anywhere k x ∧ sample x ∉ DenseSpill.Window.rare m
  let high := fun x : Population m => sample x ∈ DenseSpill.Window.rare m
  have sub (x : Population m) (hit : anywhere k x ∨ alarms r xs g mix n archive (sample x)) :
      rest x ∨ high x := by
    by_cases inside : high x
    · exact Or.inr inside
    rcases hit with old | fifth | first | poll
    · exact Or.inl ⟨old,inside⟩
    · exact Or.inr (DenseFirstResidual.spillOnly (by omega) fifth)
    · exact (no _ first).elim
    · exact Or.inr (PollBudget.poll_sub g (by omega) (sample x) poll)
  exact (invoice (DenseSpill.Window.rare m) (2^46) (DenseFirstResidual.rare_mass m)
    (fun x => anywhere k x ∨ alarms r xs g mix n archive (sample x)) rest sub).2.2

#print axioms factored
#print axioms carrier_iff
#print axioms mass
#print axioms margin
#print axioms invoice
#print axioms carrierPrice
#print axioms debit_once
#print axioms price
#print axioms depth
#print axioms roster_cell
#print axioms roster_limit
#print axioms registered_member
#print axioms roster_price
#print axioms short
#print axioms owner_limits
#print axioms poll_prefix
#print axioms recorded
#print axioms early_iff
#print axioms early_stop
#print axioms second_report
#print axioms proposal_target
#print axioms clearing_iff
#print axioms inputs_suffice
#print axioms necessary
#print axioms concrete_cut
#print axioms no_copy
#print axioms from_slot
#print axioms live
#print axioms four_packet
#print axioms live_discrepancy
#print axioms transport
#print axioms first_fields
#print axioms returned
#print axioms independent_absence
#print axioms explain
#print axioms remainder
#print axioms memory_iff
#print axioms alarms_paid
#print axioms gap_witness
#print axioms debt_iff
#print axioms owner_debt
#print axioms attached_iff
#print axioms disjoint_split
#print axioms registered_price
#print axioms independent_price
#print axioms preflight
#print axioms missing

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstJointResidual
end
