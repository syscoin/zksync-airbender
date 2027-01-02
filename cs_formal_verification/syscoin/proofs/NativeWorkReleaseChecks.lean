import NativeWorkJointBound

/-!
Independent release client for cf8e626aeffa349aaa7c2ff97892ec0d55da6e22.
Two equiprobable external rows. The synthetic one-word lookup seed
messages are hashed by the pinned implementation. The two callers share
one guest input and cannot publish. A lookup start on a discarded probe
is still charged. These records have no claim to a production dispatch,
winner, reservation ticket, application execution or release return.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseChecks
open Finset WorkView WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open NativeMemoryTrials (space)
open QueryOracle FreshTrials
open CertificateChecks.Example
open GuestInput (Data gatedGame)
open ReleaseReadback (model)
open V33.Guest (key)
open Integrated (quota)
open Bridge.Adaptive (Invariant)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open scoped Classical

/-- The seed preimages are respectively one LE32 zero and one LE32 one. -/
def source (c : Bool) : HashRead.Source :=
  .lookup .unified_reduced_machine ⟨[if c then 1 else 0],[],[],[]⟩ []

def visit (c : Bool) (op : HashRead.Op) : HashRead.Visit Bool :=
  ⟨false,source c,0,op,true⟩

def raw (c : Bool) : Nat := ((visit c .probe).args.root 0).toNat

/-- The start label records the candidate nonce for the charge projection.
It is never consumed as a winner or a reservation certificate. -/
def probe (c : Bool) : Chronology.Record Bool :=
  ⟨(visit c .probe).entry,[.lookup (.unified_reduced_machine,0) 0]⟩

def reread (c : Bool) : Chronology.Record Bool := ⟨(visit c .full).entry,[]⟩

def logs (c : Bool) :=
  if raw c < 2^27 then [probe c,reread c] else [probe c]

def salt (c : Bool) := RetainedEpilogue.Unified.Statement.digest (source c).seed

def requests (a : Bridge.Seed) (i : Bool) : Request :=
  (a,⟨i.toNat,by cases i <;> decide⟩)

/-- Computable projection for the independent input driver. -/
def recordsOK (c : Bool) :=
  ReadCheck.recordsAt (requests (salt c)) (fun _ => some (.lookup .unified_reduced_machine)) (logs c)

/-- Two ten-round seed hashes and the corresponding nonce-zero roots.
The work words are checked by kernel reduction. -/
theorem fixed_words : raw false = 103052985 ∧ raw true = 2536570806 := by
  decide +kernel

theorem fixed_records :
    logs false = [probe false,reread false] ∧ logs true = [probe true] := by
  unfold logs
  rw [fixed_words.1,fixed_words.2]
  exact ⟨ite_eq_left (by decide),ite_eq_right (by decide)⟩

noncomputable section
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card model
  RetainedEpilogue.Unified.Statement.hash RetainedEpilogue.Unified.Blake.hashes

def callerWith (a : Bridge.Seed) (op : Seen Bool → Digest → Prop) : Scenario Bool Unit :=
  {demo with req := requests a, executes := op}

def game (c : Bool) := callerWith (salt c) demo.executes
def plans (_ : Bool) := plan
def tag (_ : Bool) := ()
def input (p : Data) (_ : Unit) := p
def coins : Finset Bool := univ
def stoppedGame (p : Data) := gatedGame game tag (input p) quota plans

theorem one_start (h : Seen Bool) : plan h ++ issued plan h = [.lookup] := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem gate (s : Scenario Bool Unit) : gated quota plan s = s := by
  have keep : (fun h => if check quota (plan h ++ issued plan h) then s.next h else none) =
      s.next := by
    funext h
    rw [one_start]
    rfl
  unfold gated
  rw [keep]

theorem specialization (p : Data) (c : Bool) :
    stoppedGame p c = callerWith (salt c) (fun _ => GuestInput.runs p) :=
  gate (GuestInput.fixedInput (game c) p)

theorem unique (c : Bool) : Function.Injective (game c).req := by
  intro i j eq
  have same := congrArg (fun q : Request => q.2) eq
  exact request_injective (Prod.ext rfl same)

section Transport
open Bridge (Cursor Batch Step Prefix)

/-- A change of the common seed preserves worker counters and checks.
A standalone verification (no search seed) stays standalone. -/
private def replaceSeed (a : Bridge.Seed) (x : Cursor Bool) : Cursor Bool :=
  {x with seed := x.seed.map (fun _ => a)}

variable {a : Bridge.Seed} {op : Seen Bool → Digest → Prop}
  {f : VectorTable Bool} {xs ys : List (Cursor Bool)}

private theorem batchWith (b : Bridge.Seed) (nextOp : Seen Bool → Digest → Prop)
    {ss : List Start} {ks : List Bool} (run : Batch (callerWith a op) workers f xs ss ks ys) :
    Batch (callerWith b nextOp) workers f (xs.map (replaceSeed b)) ss ks
      (ys.map (replaceSeed b)) := by
  induction run with
  | idle => exact .idle
  | @openJob xs ys ss ks d prev count shape _ ih =>
    exact Batch.openJob (seed := b) shape ih
  | @use pre post x y j step =>
    rw [List.map_append,List.map_append,List.map_cons,List.map_cons]
    apply Batch.use (pre := pre.map _) (post := post.map _)
    cases step with
    | @probe d old l r checks n live bound enc =>
      exact Step.probe (d := d) (seed := b) (a := l) (b := r) (n := n) (checks := checks)
        live bound ⟨rfl,enc.2⟩
    | @recheck x i seen => exact Step.recheck (c := replaceSeed b x) (i := i) seen
  | verify shape bind => exact .verify shape bind

private theorem prefixBack {h : Log Bool}
    (run : Prefix (callerWith a op) workers f plan h xs) :
    Prefix demo workers f plan h (xs.map (replaceSeed seed)) := by
  induction run with
  | nil => exact .nil
  | reply _ read step ih => exact .reply ih read (batchWith seed demo.executes step)

private theorem cutBack {h : Log Bool} (b : Bridge.Seed) (ok : Cut h xs) :
    (xs.map (replaceSeed b)).map (replaceSeed seed) = xs := by
  cases ok <;> rfl

/-- Reuse the original local progress proof. Only seed fields are
rebound, before any answer. No global tree or progress premise is added. -/
def seededRule (b : Bridge.Seed) (exec : Seen Bool → Digest → Prop) :
    Invariant (callerWith b exec) workers plan (fun _ => []) where
  holds := fun h cs => ∃ xs, localRule.holds h xs ∧ cs = xs.map (replaceSeed b)
  init := ⟨[],localRule.init,rfl⟩
  stop := fun _ _ _ => ⟨_,.idle⟩
  progress := by
    intro g h cs j run ok read
    obtain ⟨xs,cut,rfl⟩ := ok
    have old := prefixBack run
    rw [cutBack b cut] at old
    obtain ⟨le,ds,step,cont⟩ := localRule.progress old cut read
    exact ⟨le,_,batchWith (a := seed) (op := demo.executes) b exec step,
      fun z hz => ⟨ds,cont z hz,rfl⟩⟩

def rule (p : Data) (c : Bool) :
    Invariant (stoppedGame p c) workers plan (fun _ => []) := by
  rw [specialization]
  exact seededRule _ _

theorem all_tables (p : Data) (c : Bool) (f : VectorTable Bool) :
    Bridge.Simulates (stoppedGame p c) workers f plan :=
  (rule p c).simulates f

theorem branches (p : Data) (c : Bool) :
    Bridge.trace (stoppedGame p c) (constTable win) = CertificateChecks.Example.twice win ∧
    Bridge.trace (stoppedGame p c) (constTable miss) = CertificateChecks.Example.first miss := by
  rw [specialization]
  exact ⟨two_branches.1,two_branches.2.1⟩

end Transport

section Fixed

attribute [local semireducible] NativeSampler.limit in
private theorem record (c : Bool) (op : HashRead.Op) :
    ReadCheck.entry (game c) (visit c op).entry = true := by
  apply (ReadCheck.visit_iff (game c) (visit c op)).mpr
  exact ⟨rfl,rfl⟩

theorem records_ok (c : Bool) : recordsOK c = true := by
  change ReadCheck.records (game c) (logs c) = true
  unfold logs
  split
  · exact Bool.and_eq_true_iff.mpr ⟨record c .probe,
      Bool.and_eq_true_iff.mpr ⟨record c .full,rfl⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨record c .probe,rfl⟩

private theorem next (c : Bool) :
    (game c).next [(probe c).read.pair] =
      if raw c < 2^27 then some (false,Read.full) else none := rfl

/-- Both branches have an authentic first probe. A passing word leads
to a full read of the same request. No reply authorizes its own start. -/
theorem audited_reads (c : Bool) : ReadCheck.audit (game c) plan (logs c) = true := by
  apply (ReadCheck.audit_iff _ _ _).mpr
  have entries := (ReadCheck.records_iff (game c) (logs c)).mp (records_ok c)
  refine ⟨?_,entries,?_⟩
  · unfold logs
    split
    · next pass =>
      apply (Chronology.step _ _).mpr
      refine ⟨⟨rfl,rfl⟩,?_⟩
      apply (Chronology.step _ _).mpr
      exact ⟨⟨(next c).trans (ite_eq_left pass),rfl⟩,rfl⟩
    · next fail =>
      apply (Chronology.step _ _).mpr
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change ((game c).next [(probe c).read.pair]).isNone = true
      rw [next,ite_eq_right fail]
      rfl
  · change (logs c).length ≤ 3
    unfold logs
    split <;> simp

theorem replay (p : Data) (c : Bool) :
    Chronology.seen (logs c) = fixed (stoppedGame p c) ∧
    (stoppedGame p c).next (Chronology.seen (logs c)) = none ∧
    issued plan (Chronology.seen (logs c)) = [.lookup] := by
  have ok : ReadCheck.audit (stoppedGame p c) plan (logs c) = true := by
    change ReadCheck.audit (gated quota plan (GuestInput.fixedInput (game c) p)) _ _ = true
    rw [gate,ReadCheck.audit_fixed]
    exact audited_reads c
  obtain ⟨sc,valid,len⟩ := (ReadCheck.audit_iff _ _ _).mp ok
  have ev : HashRead.Evidence (stoppedGame p c) (Chronology.seen (logs c)) := by
    refine ⟨_,rfl,?_,Chronology.ordered _ _ sc⟩
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact valid _ hr
  have le : (Chronology.seen (logs c)).length ≤ (stoppedGame p c).fuel := by
    simpa only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map] using len
  have stop := (Chronology.aligned _ _ sc).2
  refine ⟨full_play _ _ (HashRead.complete_log ev le stop),stop,?_⟩
  unfold logs
  split <;> rfl

/-- The values below are on the actual fixed-hash play, before the
adapter refuses publication. Neither trace reaches the fuel cutoff. -/
theorem fixed_lengths (p : Data) :
    (fixed (stoppedGame p false)).length = 2 ∧
    (fixed (stoppedGame p true)).length = 1 := by
  rw [← (replay p false).1,← (replay p true).1,fixed_records.1,fixed_records.2]
  exact ⟨rfl,rfl⟩

end Fixed

section Ideal
open RetainedEpilogue.Unified.Statement (iterations)

def fallback : Adapter.Reader := fun _ => 0

private theorem empty_event {J K : Type} [Fintype J] {s : Scenario J K}
    {pl : Plan J} {f : VectorTable J} (t : TreeReceipt.Full s pl f)
    (P : Log J → Prop) (absent : ∀ h, ¬ P h) : t.tally P = 0 := by
  rw [← t.observed_count,card_eq_zero,filter_eq_empty_iff]
  exact fun {_} _ => absent _

private theorem free_event {J K : Type} [Fintype J] {s : Scenario J K}
    {pl : Plan J} {f : VectorTable J} (t : TreeReceipt.Full s pl f)
    (P : Log J → Prop) (u : Nat) (absent : ∀ h, ¬ P h) : TreeReceipt.fits t P u := by
  rw [TreeReceipt.fits,empty_event t P absent,zero_mul]
  exact Nat.zero_le _

def tree (p : Data) (c : Bool) := (rule p c).tree (constTable miss)

variable (p : Data) (c : Bool) (valid : Digest → Prop)

theorem no_pending (g : VectorTable Bool) :
    ¬ ResidualRows.pending (stoppedGame p c) (model valid) g :=
  fun h => no_accept (model valid) h.2.2.1

theorem estimates :
    TreeReceipt.Estimates iterations (tree p c) (model valid) key 32 fallback 0 0 0 where
  extra := free_event _ _ _ (fun _ => Bool.false_ne_true)
  boundary := free_event _ _ _ (fun _ h => no_accept (model valid) h.2.1)
  transfer := free_event _ _ _ (fun _ h => no_hit (model valid) key h.1)

def sources : GkrVisit.Sources Bool 0 := fun i => Fin.elim0 i.1
def labels : Finset Empty := ∅
def event (i : Empty) : Log Bool → Prop := Empty.elim i

theorem no_residual :
    (tree p c).tally (fun h => ∃ i ∈ labels, event i h) = 0 :=
  empty_event _ _ (fun _ h => Empty.elim h.choose)

/-- Empty schedules are justified here by the absence of a pending
event on every table. No estimate on accepted GKR or WHIR is used. -/
theorem prepared :
    ReleaseCertificate.Prepared (stoppedGame p c) plan valid 32 fallback 0 0 0 := by
  refine JointBound.prepare (rule p c) (constTable miss) emptySchedule sources
    (funext fun i => Fin.elim0 i.1.1) (by decide) (by change (∅ : Finset Empty).card ≤ 0; simp)
    (fun i => Empty.elim i) (fun i => Empty.elim i) labels event ?_ ?_ (estimates p c valid)
  · intro g _ pending _
    exact (no_pending p c valid g pending).elim
  · exact free_event (tree p c) _ _ (fun _ h => Empty.elim h.choose)

end Ideal

section Public
open SwitchCoupling (Walk fixedTicket tableTicket)
open ReleaseCertificate (Capture observation)

theorem live : coins.Nonempty := ⟨false,mem_univ _⟩

theorem population : coins.card = 2 := card_univ.trans Fintype.card_bool

variable (valid : Digest → Prop)

/-- Derive the external pair from the outcome on the checked log.
No result literal is supplied to the receipt theorem. -/
def result (c : Bool) :=
  (DecisionTransfer.model (model valid) key (game c) (Chronology.seen (logs c))).result

theorem rejected (c : Bool) : result valid c = none :=
  ite_eq_right (no_hit (model valid) key)

theorem no_capture (c : Bool) (rs : List (Chronology.Record Bool))
    (out : Option (Digest × Digest)) : ¬ Capture (game c) plan 32 fallback rs out := by
  intro cap
  obtain ⟨_,_,_,_,_,active,_,_⟩ := cap.capture
  exact Bool.false_ne_true active

/-- This is the full product row with the pinned fixed play on one side
and the shared-table play on the other. Neither marginal drops a row. -/
theorem tickets (w : DecisionTransfer.Row coins 0) :
    fixedTicket coins 0 (model valid) key game plans tag w = none ∧
    tableTicket coins 0 (model valid) key game plans tag w = none := by
  have empty := congrArg (Option.map (fun pair => (tag w.1.val,pair))) (rejected valid w.1.val)
  exact ⟨empty,empty⟩

private def oneStep {Ω A : Type} [Fintype Ω] {x y : Ω → Option A} {b : Nat}
    (h : SwitchCoupling.Coupled x y 1 b) : Walk x y where
  steps := 1
  play := fun i => if i = 0 then x else y
  copies := fun _ => 1
  missed := fun _ => b
  start := rfl
  finish := rfl
  links := by
    intro i hi
    have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact h

private theorem oneStep_bill {Ω A : Type} [Fintype Ω] {x y : Ω → Option A} {b : Nat}
    (h : SwitchCoupling.Coupled x y 1 b) :
    (oneStep h).total = b ∧ (oneStep h).common = 1 := by
  simp [oneStep,Walk.total,Walk.common]

def walk : Walk (fixedTicket coins 0 (model valid) key game plans tag)
    (tableTicket coins 0 (model valid) key game plans tag) :=
  oneStep (SwitchCoupling.permuted (Equiv.refl _) ∅ (fun w _ _ =>
    (tickets valid w).2.trans (tickets valid w).1.symm))

theorem walk_cost : (walk valid).total = 0 ∧ (walk valid).common = 1 :=
  oneStep_bill _

theorem zero_comparison_cost :
    ReleaseCertificate.cost (walk valid).total
      (coins.card * Fintype.card (Table 0) * (walk valid).common) = 0 := by
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  have pos : 0 < Fintype.card (Table 0) := Fintype.card_pos
  have den := Nat.mul_pos (Nat.mul_pos (card_pos.mpr live) pos) (walk valid).positive
  apply Nat.eq_zero_of_le_zero
  apply (ReleaseCertificate.cost_iff _ _ _ den).mpr
  rw [(walk_cost valid).1,zero_mul]
  exact Nat.zero_le _

theorem comparison (p : Data) :
    DecisionTransfer.Comparison coins 0 (model valid) key (stoppedGame p)
      tag (GuestInput.runs ∘ input p) 0 0 := by
  apply SwitchCoupling.comparison coins 0 (model valid) key game plans tag
    (walk valid) (input p)
  rw [(walk_cost valid).1,zero_mul]
  exact Nat.zero_le _

def exceptional (_ : Bool) : Prop := False

theorem no_exception_cost :
    ReleaseCertificate.cost (coins.filter fun c => result valid c ≠ none ∧ exceptional c).card
      coins.card = 0 := by
  have none : (coins.filter fun c => result valid c ≠ none ∧ exceptional c) = ∅ :=
    filter_eq_empty_iff.mpr (fun {c} _ h => h.1 (rejected valid c))
  rw [none,card_empty,population]
  decide +kernel

def bound (p : Data) : Prop :=
  0 < coins.card ∧ (coins.filter fun c => wrong (model valid)
    (observation (input p (tag c)) (result valid c))).card * 2^140 ≤ coins.card

/-- Direct application, for every checked guest input and every application
validity predicate. Coverage is owed only on returns. The audit, invariant
and comparison above still include both rejections. -/
theorem receipt (p : Data) : bound valid p := by
  refine JointBound.receipt_140 (bits := 32) (fallback := fallback) (r₁ := 0) (r₂ := 0)
    (d := 0) valid le_rfl coins live game plans logs (result valid) exceptional 0 tag (input p)
    (fun c _ => unique c) (fun c _ => prepared p c valid) (walk valid) ?_ ?_ ?_
  · intro c _ _ ret
    exact (ret (rejected valid c)).elim
  · rw [no_exception_cost]
    decide
  · rw [(walk_cost valid).1]
    exact Nat.zero_le _

end Public

/-! Separate synthetic comparison with one unmatched non-rejection.
Use the true population as denominator. One exceptional return is
charged against the same budget in the arithmetic check below. -/
namespace Edge
open SwitchCoupling (Walk)
open CertificateChecks (Fits)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def left (a : Ω) (w : Ω) : Option Unit := if w = a then some () else none
def right (_ : Ω) : Option Unit := none

private theorem oneMiss (a : Ω) : SwitchCoupling.Coupled (left a) right 1 1 :=
  SwitchCoupling.permuted (Equiv.refl _) {a} (by
    intro i free yes
    have ne : i ≠ a := fun eq => free (mem_singleton.mpr eq)
    exact (yes (ite_eq_right ne)).elim)

def marked (a : Ω) : Walk (left a) right := oneStep (oneMiss a)

theorem exact_mark (a : Ω) :
    DecisionTransfer.shortfall (left a) right = 1 ∧
    (marked a).total = 1 ∧ (marked a).common = 1 := by
  have h := oneMiss a
  have lower := PublicTest.maximal (left a) right {some ()} (by simp)
  have live : 0 < PublicTest.mass (left a) {some ()} := by
    apply card_pos.mpr
    refine ⟨a,?_⟩
    simp [left]
  have zero : PublicTest.mass (@right Ω) {some ()} = 0 := by
    simp [PublicTest.mass,right]
  rw [zero,zero_add] at lower
  have upper := h.bound
  rw [mul_one] at upper
  exact ⟨Nat.le_antisymm upper (live.trans_le lower),oneStep_bill h⟩

/-- One of each charge fits exactly. One extra base unit, exceptional
return or marked copy is over budget. These are synthetic counts. -/
def EdgeTest (T D : Nat) : Prop :=
    T = 1 ∧ D = 2^146 ∧
    ReleaseCertificate.cost T D = 2^63 ∧
    JointBound.limit (2^146) 1 11637383071994478591 D = T ∧
    Fits (2^146) 1 (11637383071994478591 + ReleaseCertificate.cost T D) ∧
    ¬ Fits (2^146) 1 (11637383071994478592 + ReleaseCertificate.cost T D) ∧
    ¬ Fits (2^146) 2 (11637383071994478591 + ReleaseCertificate.cost T D) ∧
    ¬ Fits (2^146) 1 (11637383071994478591 + ReleaseCertificate.cost (T + 1) D)

private theorem accounting (a : Ω) (size : Fintype.card Ω = 2^146) :
    EdgeTest (marked a).total (Fintype.card Ω * (marked a).common) := by
  rw [(exact_mark a).2.1,(exact_mark a).2.2,size,mul_one]
  unfold EdgeTest JointBound.limit CertificateChecks.Fits ReleaseCertificate.cost
  decide +kernel

def chosen : Fin (2^146) := ⟨0,by decide⟩

theorem joint_edge :
    EdgeTest (marked chosen).total (Fintype.card (Fin (2^146)) * (marked chosen).common) :=
  accounting chosen (Fintype.card_fin _)

end Edge
end

/-- Construct the guest input from the actual byte arrays and serialized
tape. The proof is for every validity predicate. The IO driver chooses
the files. It does not supply any logical premise to the receipt proof. -/
def load (image text : ByteArray) (budget : Nat) (bytes : V33.Guest.Buf) :
    Option {p : Data // ∀ valid : Digest → Prop, bound valid p} :=
  if ok : V33.Group4.Guest.accepts image text = true then
    match h : NC4.Sparse.wordsOf bytes with
    | none => none
    | some tape =>
      let p : Data := ⟨image,text,budget,bytes,tape,h,ok⟩
      some ⟨p,fun valid => receipt valid p⟩
  else none

theorem load_iff (image text : ByteArray) (budget : Nat) (bytes : V33.Guest.Buf) :
    (load image text budget bytes).isSome = true ↔
      V33.Group4.Guest.accepts image text = true ∧ (NC4.Sparse.wordsOf bytes).isSome = true := by
  unfold load
  split
  · rename_i ok
    split <;> simp_all
  · rename_i no
    simp [no]

theorem load_binding {image text : ByteArray} {budget : Nat} {bytes : V33.Guest.Buf}
    {z : {p : Data // ∀ valid : Digest → Prop, bound valid p}}
    (ok : load image text budget bytes = some z) :
    z.val.image = image ∧ z.val.text = text ∧ z.val.budget = budget ∧
      z.val.raw = bytes ∧ NC4.Sparse.bytesOf z.val.tape = bytes := by
  unfold load at ok
  split at ok
  · split at ok
    · contradiction
    · rename_i tape decoded
      cases Option.some.inj ok
      exact ⟨rfl,rfl,rfl,rfl,NC4.Sparse.bytes_words decoded⟩
  · contradiction

#print axioms fixed_words
#print axioms fixed_records
#print axioms one_start
#print axioms gate
#print axioms specialization
#print axioms unique
#print axioms seededRule
#print axioms rule
#print axioms all_tables
#print axioms branches
#print axioms records_ok
#print axioms audited_reads
#print axioms replay
#print axioms fixed_lengths
#print axioms tree
#print axioms no_pending
#print axioms estimates
#print axioms no_residual
#print axioms prepared
#print axioms live
#print axioms population
#print axioms rejected
#print axioms no_capture
#print axioms tickets
#print axioms walk
#print axioms walk_cost
#print axioms zero_comparison_cost
#print axioms comparison
#print axioms no_exception_cost
#print axioms receipt
#print axioms Edge.marked
#print axioms Edge.exact_mark
#print axioms Edge.joint_edge
#print axioms load
#print axioms load_iff
#print axioms load_binding
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseChecks
