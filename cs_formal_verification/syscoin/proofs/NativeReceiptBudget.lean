import NativeAttempts
import NativeReceipt

/-!
Conditional error bound at the modeled NC4 and typed-index boundary.
The reader, release keys and application validity relation are fixed before
sampling. The wire, projection, local checks and claim can vary by history.
The tape, interpretation of the verifier, and bounds on the two remaining
events are inputs. This is a finite classical experiment.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Ledger.NativeReceiptBudget
open NativeChain NativeChain.Boundary NativeAttempts FreshTrials
open scoped Classical

structure Release where
  app : Digest
  unrolled : Digest
  bridge : Digest
  unified : Digest
  chainHash : Image → Digest
  carrierHash : Keccak
  setup : NC4.Sidecar.Setup.Cache
  reader : NC4.Sidecar.Plan Receipt
  valid : Digest → Prop

def Release.image (v : Release) := trusted v.app v.unrolled v.bridge v.unified
def Release.id (v : Release) := v.chainHash v.image

/-- The index includes the selected block context. The local verification
relation concerns the realized calls in this experiment, with their children. -/
structure Trial (K : Type) where
  wire : NC4.Wire.Bytes
  record : NC4.Sidecar.Receipt Receipt
  claim : Digest
  index : Boundary.Hash → Boundary.Hash
  projected : Projection K
  root : K
  localCheck : Stage → Layer → Option Receipt → Digest → Prop

variable {K M : Type} {space : Finset M}

def checks (v : Release) (t : Trial K) : Checks := ⟨v.chainHash, t.localCheck⟩

def accepted (v : Release) (t : Trial K) : Prop :=
  found v.carrierHash t.index v.id t.claim ∧
  checked v.setup v.reader v.carrierHash t.wire
    (typed (t.index (v.carrierHash (payload v.id t.claim)))) t.record

/-- These obligations include the origin of the selected root and binding
of the *particular* images and ABI payloads used by this receipt. -/
def boundaryFault (v : Release) (t : Trial K) : Prop :=
  ¬ t.projected.admitted t.root ∨
  t.projected.receipt t.root ≠ t.record.answer ∨
  Different v.carrierHash t.record.answer v.id t.claim ∨
  Collision (checks v t) v.image t.projected t.root

/-- A missing local opening along the admitted path, or an invalid
application execution checked under the approved program. -/
def localFault (v : Release) (t : Trial K) : Prop :=
  Missing (checks v t) t.projected t.root ∨
  (BaseChecked (checks v t) v.app t.claim ∧ ¬ v.valid t.claim)

theorem recover (v : Release) (t : Trial K) (ok : accepted v t)
    (bound : ¬ boundaryFault v t) (opened : ¬ Missing (checks v t) t.projected t.root) :
    NC4.Wire.encode v.setup v.reader t.record.full = some t.wire ∧
    t.record.rest = [] ∧ BaseChecked (checks v t) v.app t.claim ∧
    ∃ a n, Complete (checks v t) v.image t.projected t.root a n := by
  have admitted : t.projected.admitted t.root :=
    Classical.byContradiction fun h => bound (.inl h)
  have same : t.projected.receipt t.root = t.record.answer :=
    Classical.byContradiction fun h => bound (.inr (.inl h))
  obtain ⟨⟨enc, _, rest⟩, alternatives⟩ :=
    indexed (p := t.projected) (root := t.root) (c := checks v t)
      (app := v.app) (unrolled := v.unrolled) (bridge := v.bridge) (unified := v.unified)
      ok.1 ok.2 rfl admitted same
  refine ⟨enc,rest,?_⟩
  rcases alternatives with diff | miss | clash | complete
  · exact (bound (.inr (.inr (.inl diff)))).elim
  · exact (opened miss).elim
  · exact (bound (.inr (.inr (.inr clash)))).elim
  · exact complete

theorem false_acceptance (v : Release) (t : Trial K)
    (ok : accepted v t) (bad : ¬ v.valid t.claim) :
    boundaryFault v t ∨ localFault v t := by
  by_cases b : boundaryFault v t
  · exact .inl b
  right
  by_cases m : Missing (checks v t) t.projected t.root
  · exact .inl m
  exact .inr ⟨(recover v t ok b m).2.2.1,bad⟩

def clean (plan : Plan space) : List (Reply M) → Prop
  | [] => True
  | x :: h => clean plan h ∧ x ∉ hits (plan h).choice

abbrev Observe (K M : Type) := List (Reply M) → Trial K

def bad (v : Release) (o : Observe K M) (h : List (Reply M)) : Bool :=
  decide (accepted v (o h) ∧ ¬ v.valid (o h).claim)

/-- 'extra' can include further residual events such as an unsuccessful
implementation coupling. The algebraic reduction must cover *all* remaining
local faults on clean histories, including the opening of recursive calls. -/
def residual (v : Release) (o : Observe K M) (extra : List (Reply M) → Bool)
    (h : List (Reply M)) : Bool :=
  decide (extra h = true ∨ (accepted v (o h) ∧ boundaryFault v (o h)))

def algebra (v : Release) (o : Observe K M) (extra : List (Reply M) → Bool)
    (plan : Plan space) (h : List (Reply M)) : Bool :=
  decide (clean plan h ∧ residual v o extra h = false ∧ accepted v (o h) ∧ localFault v (o h))

theorem classify (v : Release) (o : Observe K M) (extra : List (Reply M) → Bool)
    (plan : Plan space) (n : Nat) (past : List (Reply M)) (h : clean plan past) :
    Classified plan (bad v o) (algebra v o extra plan) (residual v o extra) n past := by
  induction n generalizing past with
  | zero =>
    rw [Classified]
    intro fail
    obtain ⟨ok, invalid⟩ := of_decide_eq_true fail
    cases e : residual v o extra past with
    | true => exact .inr rfl
    | false =>
      left
      apply decide_eq_true
      refine ⟨h, e, ok, ?_⟩
      rcases false_acceptance v (o past) ok invalid with fault | fault
      · have pos : residual v o extra past = true := decide_eq_true (.inr ⟨ok, fault⟩)
        rw [e] at pos
        contradiction
      · exact fault
  | succ n ih =>
    rw [Classified]
    exact fun x _ missed => ih (x :: past) ⟨h,missed⟩

/-- The metered trace supplies a single cost allowance for the entire
strategy. Covered must fit that same allowance on every clean prefix,
including retries. It does not follow from the final receipt's count. -/
theorem receipt_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (allowance : Accepted c s ls out seen)
    (v : Release) (o : Observe K M) (extra : List (Reply M) → Bool)
    (plan : Plan space) {q l m r : Nat} (nonempty : (draws space).Nonempty)
    (covered : Covered plan q [] (slots (components ls) ls.length) l m)
    (localBound : count (draws space) (algebra v o extra plan) q [] * 2^209 ≤
      ((components ls).map other).sum * (draws space).card ^ q)
    (outside : count (draws space) (residual v o extra) q [] * 2^209 ≤
      r * (draws space).card ^ q)
    (room : extraCost l m + r ≤ remaining) :
    0 < (draws space).card ^ q ∧
    count (draws space) (bad v o) q [] * 2^140 ≤ (draws space).card ^ q :=
  classified_140 allowance plan _ _ _ nonempty covered
    (classify v o extra plan q [] trivial) localBound outside room

#print axioms recover
#print axioms false_acceptance
#print axioms classify
#print axioms receipt_140
end Ledger.NativeReceiptBudget
end
