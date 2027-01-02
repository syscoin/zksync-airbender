import NativeWorkTerminalReturn
import NativeWorkTerminalChecks
import NativeWorkWhirContinuation
import NativeWorkGkrDigestSteps
import NativeWorkTranscriptRead
import NativeWorkTranscriptSteps
import NativeWorkTranscriptCertificate
import NativeWorkArchiveReader
import NativeWorkVerifierReads
import NativeWorkReducedLimits
import NativeWorkReleaseStream
import NativeWorkReleaseBinding
import NativeWorkGuestPublication
import NativeWorkFixedExecution
import NativeWorkHistoryRead
import NativeSubmissionTrace
import NativeCounted
import NativeBlakeComplete
import NativeWorkHashRead
import NativeStatementFold
import NativeStatementTrace
import NativeLaterMeasure
import NativeWorkWhirOpenings
import NativeWhirRound
import NativeBlakeScan
import NativeWhirLeaf
import NativeWorkSuffixWire
import NativeWorkGkrReads
import NativeWorkWhirDraws
import NativeWorkReleaseDebits
import NativeWorkBudgetProjection
import NativeWorkReservation
import NativeWorkFixedInputs
import NativeWorkMatches
import NativeWorkDispatch
import NativeWorkSlots
import NativeWorkWidths
import NativeWorkFinalizeRead
import NC4Walk
import NC4Path
import NC4Stream

/-!
FF09 v33 at 26d73f4df72d1b2d405241a291b69f2a5613efbc.

The final product and the last reserved layer are independently accessible.
The driver checks convergence on the former. HistoryRead checks the latter
against the actual NC1 delta and Unified header. Row.frame does not transport
either product count. Compare the two inventories before using convergence.

Rust sites at this pin
* prover_pipeline/src/lib.rs 1033–1057, 1124–1128, 1533–1565, 2103–2145
* full_statement_verifier/src/program_proof.rs 255–330,
  unified_circuit_statement.rs 215–296, 365–405 and native_count.rs 5–53
* verifier_common/src/gkr/flatten.rs 247–307, whir/multiproof.rs 11–34
* transcript/src/pow/audit/reader.rs 28–62, 90–143

A pruned opening still reads the leaf. Its shipped siblings depend on
query indices. Derive the delegation cursor by consumption. Never guess
it from total bytes, and never use the archival identity in this module.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3200000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalCoverage

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Counted (Call words words_cons)
open NC4.Sidecar (Word Words stream)
open NC4.Sparse (bytesOf wordsOf bytes_words)
open V33.NativeRoute.Finalized (Provider)
open V33.Guest (Buf key)
open ReleaseStream (Files Report)
open TranscriptSteps (Action reads steps)
open TerminalReturn (Four)
open WhirLocal
open ReducedReader.BankReadback.ParentCapture
open ArchiveReader (bytes)

attribute [local irreducible] ReleaseStream.check ReleaseStream.readWire
  V33.Pinned.digest V33.Guest.keccak Blake.hashes Statement.hash
  Continuation.readMain Continuation.readSecond Continuation.check
  GkrDigestSteps.inspect NativeMemoryTrials.space

variable {wire : Buf} {f : Files} {r : Report}
  {sl : Statement.CompleteSlice} {u : Call Statement.Main} {b : Call Statement.Totals}
  {m n k : Nat}

/-- Return the position of the delegation count, before the first cap. -/
def cursor (w : Words) : Option Nat :=
  (Continuation.readMain true (w.take 271) (w.drop 271)).map fun z =>
    271 + ((w.drop 271).length - z.2.length)

def width {α : Type} (a : Call α) := (words true [a]).length

/-- Invert the replay in the opposite direction to Continuation.replay.
Both calls are recovered without taking a successful WHIR decode as input. -/
theorem recover_pair (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    cursor r.tr.full = some (271 + width u) ∧
    ∃ d, ∀ mode, Continuation.decode mode (r.tr.source mode) = some d := by
  have header : r.tr.retained.take 271 = sl.h := by
    rw [rp.kept,List.append_assoc,List.take_left' rp.calls.matched.headlen]
  obtain ⟨_,a,h,cut⟩ := Openings.fromReplay (d := r) rp ⟨0,by simp⟩
  change Openings.Located _ 271 a at h
  change u.events = _ at cut
  obtain ⟨fs,_,_,main⟩ := Continuation.main_origin h
  rw [header] at main
  have first (mode : Bool) (tail : Words) :
      Continuation.readMain mode sl.h (words mode [u] ++ tail) = some (fs,tail) := by
    rw [words_cons,show words mode ([] : List (Call Statement.Main)) = [] from rfl,
      List.append_nil,cut,main]
  constructor
  · change cursor (r.tr.source true) = _
    rw [cursor,rp.calls.source rp.events]
    simp only [List.append_assoc,List.take_left' rp.calls.matched.headlen,
      List.drop_left' rp.calls.matched.headlen,first,Option.map_some,List.length_append,
      Nat.add_sub_cancel,width]
  · obtain ⟨_,ins,_⟩ := rp.delegated _ _ _ (V33.NativeRoute.Finalized.Submission.splitAtCall [b] ⟨0,by simp⟩)
    obtain ⟨second,_,rd⟩ := Continuation.second_origin ins
    change ∀ mode tail, Continuation.readSecond mode sl.h
      (stream mode b.events ++ tail) = some second at rd
    refine ⟨⟨fs,second⟩,?_⟩
    intro mode
    have start : Continuation.decode mode (r.tr.source mode) =
        (Continuation.readSecond mode sl.h (words mode [b] ++ sl.last)).bind
          (fun y => some ⟨fs,y⟩) := by
      rw [Continuation.decode,rp.calls.source rp.events]
      simp only [List.append_assoc,List.take_left' rp.calls.matched.headlen,
        List.drop_left' rp.calls.matched.headlen,← rp.calls.machineCount,List.length_singleton,
        first]
      change (if sl.b.toNat = 1 then
        (Continuation.readSecond mode sl.h (words mode [b] ++ sl.last)).bind
          (fun y => some (⟨fs,y⟩ : Continuation.Both)) else none) = _
      rw [ite_eq_left (show sl.b.toNat = 1 from rp.calls.blakeCount.symm)]
    rw [start,words_cons,show words mode ([] : List (Call Statement.Totals)) = [] from rfl,
      List.append_nil,rd]
    rfl

/-- The word at the cut participates in both encodings and the local NC1
charge. The fixed 343 includes header, count and the 71-word suffix. -/
theorem extent (pass : ReleaseStream.check wire f = some r)
    (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    cursor r.a.stream = some (271 + width u) ∧
    r.a.stream[271 + width u]? = some sl.b ∧ sl.b.toNat = 1 ∧
    trailing sl.h = 1 ∧ n = k + 2 ∧
    r.a.stream.length = 343 + width u + width b ∧
    160733 ≤ r.a.stream.length ∧ r.a.stream.length ≤ 524288 ∧
    156227 ≤ r.tr.retained.length ∧
    ((r.a.stream.length = 351541 ∧ cursor r.a.stream = some 186145) ↔
      width u = 185874 ∧ width b = 165324) := by
  rw [(ReleaseStream.verified pass).full]
  have cut := (recover_pair rp).1
  have atCut := (rp.calls.totals rp.events true).1
  have len : r.tr.full.length = 343 + width u + width b :=
    (rp.calls.totals rp.events true).2.1
  have lo := rp.size.expanded
  have kept := rp.size.decoded
  have last := rp.size.suffixCount
  have charge := rp.charge
  simp only [List.length_singleton] at lo kept last charge
  refine ⟨cut,atCut,rp.calls.blakeCount.symm,by omega,by omega,len,
    by omega,rp.size.cap,by omega,?_⟩
  rw [cut,Option.some.injEq]
  omega

section Production
open WorkView WorkStops.CPU WorkStops.CPU.Bridge
open BudgetProjection (Journal)
open FixedExecution (Engine Bound selection driver atView)
open GuestPublication (Command Run Site)
open ReleaseBinding (checkJob)
variable {U B K A D : Type} {q : Command U} {s : Site} {e : Engine B K A}
  {rs : Journal} {provider : Provider} {y : ReleaseBinding.Capture D}
  {g : Run} {a : Bound U} {t : Reservation.Output D} {h : ReleaseStream.History}
  {x : ReleaseBinding.Switches} {p : ReleaseBinding.ExportArgs}

/-- Compare the newest producer product with all seven ordered bins of
the newest reserved layer. Neither side is filled in from a terminal log. -/
def inventories (a : Bound U) (e : Engine B K A) (rs : Journal)
    (t : Reservation.Output D) : Bool :=
  match (atView (driver a.app e) (Chronology.seen rs)).state.frames, t.layers with
  | row :: _, l :: _ =>
      decide (l.bins = HistoryRead.bins row.product.machines row.product.delegations)
  | _, _ => false

/-- The last layer comparison is exactly a test of the parsed call
multiplicities, including the cases with no delegated proof or extra calls.
In particular it cannot count two Unified calls as the converged pair. -/
theorem inventory_iff
    (ok : checkJob x p q s e rs provider y = some (g,a,t,h,r))
    {us : List (Call Statement.Main)} {bs : List (Call Statement.Totals)}
    (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl us bs m n k) :
    m = r.rounds ∧ n = r.components ∧
    (inventories a e rs t = true ↔ us.length = 1 ∧ bs.length = 1) := by
  obtain ⟨_,_,_,z,_,admitted,pub,_⟩ := ReleaseBinding.job_witness ok
  have val := ((ReleaseBinding.admitWire_iff p (selection a)).mp admitted).2.1
  have v := ReleaseStream.verified (ReleaseStream.validate_iff.mp val).1
  obtain ⟨state,number⟩ := Prod.mk.inj (Option.some.inj (rp.final.2.symm.trans v.profile.2))
  have round : m = r.rounds := congrArg NC1.Regs.unified state
  refine ⟨round,number,?_⟩
  have hdr : HistoryRead.header r = sl.h := by
    rw [HistoryRead.header,v.full]
    change (r.tr.source true).take 271 = _
    rw [rp.calls.source rp.events]
    simp only [List.append_assoc,List.take_left' rp.calls.matched.headlen]
  have prior := rp.inherited
  rw [← hdr] at prior
  rw [GuestPublication.validate_exact] at pub
  obtain ⟨_,_,pub0,_⟩ := GuestPublication.checks pub
  obtain ⟨_,_,body,done,_⟩ := GuestPublication.published pub0
  let d := driver a.app e
  let view := Chronology.seen rs
  have vis : (atView d view).state.phase.visible = some body := by
    change (atView d view).state.phase = .complete body at done
    simp only [done,FixedExecution.Phase.visible]
  obtain ⟨row,rows,front,_,_,_,_,_,_,_,one,two⟩ :=
    FixedExecution.source (FixedExecution.handoff a d view).1 vis
  obtain ⟨_,_,_,_,cpu,_⟩ := GuestPublication.joined pub
  have aligned := (HistoryRead.cpu_checked cpu).2.2.2.1
  cases layers : t.layers with
  | nil => simp [HistoryRead.aligns,layers] at aligned
  | cons l ls =>
    rw [HistoryRead.aligns,layers,prior] at aligned
    obtain ⟨_,bin,_⟩ := of_decide_eq_true aligned
    have len := rp.charge
    have tally : r.components - k - RetainedEpilogue.unified sl.h = bs.length := by
      rw [← rp.calls.machineCount]
      omega
    rw [hdr,tally,← rp.calls.machineCount] at bin
    unfold inventories
    rw [front,layers]
    change decide (l.bins = HistoryRead.bins row.product.machines row.product.delegations) =
      true ↔ _
    rw [decide_eq_true_eq,one,two,bin]
    simp [HistoryRead.bins]

/-- Eliminate the submitted partition, reader success, count delta,
and registered release premises using one actual job. The only extra bit
is a comparison of independent inventories. -/
theorem job_pair (ok : checkJob x p q s e rs provider y = some (g,a,t,h,r))
    (agree : inventories a e rs t = true) :
    ∃ z sl u b k, y.completion = some z ∧
      ReleaseBinding.admitWire p (selection a) y.wire = some ((y.fill z).files,r) ∧
      V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] r.rounds r.components k ∧
      r.components = k + 2 ∧ (r.rounds = 1 ∨ r.rounds = 2) ∧
      Reservation.jobs y.attempts = r.components ∧ r.components ≤ 54 ∧
      ReleaseDebits.journalCost rs = (y.attempts.map ReleaseDebits.attemptCost).sum ∧
      ReleaseDebits.journalCost rs ≤ ReleaseDebits.cpuLimit := by
  obtain ⟨_,bill,cap,z,completion,admitted,_⟩ := ReleaseBinding.job_witness ok
  have val := ((ReleaseBinding.admitWire_iff p (selection a)).mp admitted).2.1
  have pass := (ReleaseStream.validate_iff.mp val).1
  obtain ⟨sl,us,bs,m,n,k,rp⟩ := V33.NativeRoute.Finalized.Submission.replay (ReleaseStream.verified pass).source
  obtain ⟨roundEq,num,eq⟩ := inventory_iff ok rp
  obtain ⟨hu,hb⟩ := eq.mp agree
  obtain ⟨u,eu⟩ := List.length_eq_one_iff.mp hu
  obtain ⟨b,eb⟩ := List.length_eq_one_iff.mp hb
  rw [eu,eb,roundEq,num] at rp
  obtain ⟨_,_,_,jobs,limit,_,_,rounds,_⟩ := ReleaseBinding.job_inventory ok
  refine ⟨z,sl,u,b,k,completion,admitted,rp,?_,rounds,jobs,limit,bill,cap⟩
  have add := rp.charge
  simp only [List.length_singleton] at add
  omega

end Production

/-! Ordered hook projection. Erase values, retaining every length, work
width, raw batch index and memory iterator index. The raw comparison
below still uses the unmodified actions (including every value). -/

inductive Mark where
  | commit (seed payload : Nat)
  | digest (seed : Nat)
  | advance (seed next : Nat)
  | verify (bits : Nat)
  | raw (index count len : Nat)
  | iter (offset len : Nat)
  deriving DecidableEq

def mark : Action → Mark
  | .commit s ws => .commit s.length ws.length
  | .digest s => .digest s.length
  | .advance s t => .advance s.length t.length
  | .verify x => .verify x.bits.toNat
  | .raw i c ws => .raw i.toNat c.toNat ws.length
  | .iter i ws => .iter i.toNat ws.length

def blocks (n : Nat) : List Mark := (List.range n).map fun i => .raw i n 8

def compression (n len draws : Nat) : List Mark :=
  (List.replicate n [.commit 8 24, .digest 8] : List (List Mark)).flatten ++
    [.commit 8 len] ++ blocks draws

def front (profile : RetainedEpilogue.Unified.Widths) (ls : List (Nat × Nat))
    (len : Nat) (cs : List Gkr.Config) : List Mark :=
  [.verify profile.lookupBits] ++ blocks 2 ++
  [.commit 8 (profile.evals * profile.degree)] ++ blocks 4 ++
  (ls.flatMap fun z => compression z.2 len 2) ++
  (cs.flatMap fun c => compression profile.traceLog c.count 1)

def gate (len bits count : Nat) : List Mark :=
  [.commit 8 len,.verify bits] ++ blocks count

def folds (n bits : Nat) := (List.replicate n (gate 18 bits 1)).flatten

def query (ood bits count : Nat) : List Mark :=
  gate 128 ood 1 ++ gate 6 bits count ++ [.advance 8 8] ++ blocks 1

def later (s : Whir.Later.Scheme) : List Mark :=
  (s.inner.flatMap fun z => folds 4 z.foldBits ++ query z.oodBits z.bits (z.draws/8)) ++
  folds 4 s.last.foldBits ++ gate (s.monomials*6) s.last.bits (s.last.draws/8)

def unifiedActions : List Mark :=
  front dims Gkr.schedule 120 Gkr.stages ++
  [.verify dims.batchingBits] ++ blocks 1 ++
  folds Whir.cfg.steps Whir.cfg.foldBits ++
  query Whir.cfg.oodBits Whir.cfg.queryBits (Whir.cfg.drawWords/8) ++
  later Whir.Later.unified

/-- Delegation.close packs two extra coordinates after the last main
stage. The initial pair is Continuation.initialJobs, with no skip fold. -/
def blakeActions : List Mark :=
  front Delegation.dimensions Delegation.reductions 72 Delegation.mains ++
  [.advance 8 8] ++ blocks 2 ++ [.verify Delegation.dimensions.batchingBits] ++
  blocks 1 ++ query 9 19 17 ++ later Whir.Later.blake

def memoryActions : List Mark :=
  .verify 19 :: (List.range ReducedLimits.nextCount).map fun j => .iter (j%8) 8

def plan : List Mark := unifiedActions ++ blakeActions ++ memoryActions

def Mark.work : Mark → Option Nat
  | .verify i => some i
  | _ => none

def Mark.inc : Mark → Nat
  | .raw .. | .iter .. | .verify .. => 1
  | _ => 0

def Mark.input : Mark → Nat
  | .verify _ => 20
  | .raw _ _ w => 3+w
  | .iter _ w => 2+w
  | _ => 0

def Mark.sent : Mark → Nat
  | .commit s w | .advance s w => 3+s+w
  | .digest s => 3+s
  | _ => 0

def Mark.kind : Mark → Nat
  | .commit .. => 0
  | .digest .. => 1
  | .advance .. => 2
  | .verify .. => 3
  | .raw .. => 4
  | .iter .. => 5

def count (xs : List Mark) (j : Nat) :=
  (xs.filter fun z => z.kind == j).length

def Shape (xs : List Mark) : Prop :=
  xs.length = 1894 ∧ (xs.map Mark.inc).sum = 350 ∧
  count xs 0 = 823 ∧ count xs 1 = 710 ∧ count xs 2 = 11 ∧
  count xs 3 = 68 ∧ count xs 4 = 239 ∧ count xs 5 = 43

/-- An independent comparison with both generated width schedules,
including the two separate lookup calls and the final memory call. -/
theorem generated :
    plan.filterMap Mark.work = VerifierReads.schedule ∧
    (unifiedActions.map Mark.inc).sum = 157 ∧
    (blakeActions.map Mark.inc).sum = 149 ∧
    (memoryActions.map Mark.inc).sum = 44 ∧
    (unifiedActions.map Mark.sent).sum = ReducedLimits.unifBill.steps ∧
    (blakeActions.map Mark.sent).sum = ReducedLimits.blakeBill.steps ∧
    (memoryActions.map Mark.sent).sum = 0 := by
  rw [ReducedLimits.terminal_components.1,ReducedLimits.terminal_components.2]
  decide +kernel

theorem plan_shape : Shape plan := by
  unfold Shape
  decide +kernel

theorem plan_words :
    (plan.map Mark.input).sum = 4419 ∧ (plan.map Mark.sent).sum = 53698 := by
  constructor
  · decide +kernel
  · obtain ⟨_,_,_,_,hu,hb,hm⟩ := generated
    simp only [plan,List.map_append,List.sum_append,hu,hb,hm,Nat.add_zero]
    exact ReducedLimits.terminal_limits.2.2.2.2.2.2.2.1

variable {as : List Action}

theorem counts_of_map (order : as.map mark = plan) (j : Nat) (p : Action → Bool)
    (test : ∀ a, p a = ((mark a).kind == j)) :
    (as.filter p).length = count plan j := by
  rw [← order,count]
  clear order
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons,test]
    split <;> simp only [List.length_cons,ih]

theorem reads_of_map (order : as.map mark = plan) : reads as = 350 := by
  have inc : Action.inc = Mark.inc ∘ mark := by
    funext a
    cases a <;> rfl
  rw [reads,inc,← List.map_map,order]
  exact plan_shape.2.1

/-- Recover the older aggregate gate as a theorem. It does not, by
itself, specify the sum of the unpadded commitment payloads. -/
theorem shaped (order : as.map mark = plan) :
    TranscriptSteps.shaped as = true := by
  obtain ⟨len,_,c,d,a,v,r,i⟩ := plan_shape
  rw [← order,List.length_map] at len
  unfold TranscriptSteps.shaped
  apply decide_eq_true
  refine ⟨len,reads_of_map order,?_,?_,?_,?_,?_,?_⟩
  · rw [← c]
    apply counts_of_map order
    intro z
    cases z <;> rfl
  · rw [← d]
    apply counts_of_map order
    intro z
    cases z <;> rfl
  · rw [← a]
    apply counts_of_map order
    intro z
    cases z <;> rfl
  · rw [← v]
    apply counts_of_map order
    intro z
    cases z <;> rfl
  · rw [← r]
    apply counts_of_map order
    intro z
    cases z <;> rfl
  · rw [← i]
    apply counts_of_map order
    intro z
    cases z <;> rfl

theorem accounting (order : as.map mark = plan) :
    as.length = 1894 ∧ reads as = 350 ∧ as.length - reads as = 1544 ∧
    ReducedLimits.total ReducedLimits.readWords as = 4419 ∧
    ReducedLimits.total ReducedLimits.stepWords as = 53698 := by
  have input : ReducedLimits.readWords = Mark.input ∘ mark := by
    funext a
    cases a <;> simp [Function.comp,ReducedLimits.readWords,Action.read,
      FinalizeRead.Row.words,Mark.input,mark] <;> omega
  have sent : ReducedLimits.stepWords = Mark.sent ∘ mark := by
    funext a
    cases a <;> simp [Function.comp,ReducedLimits.stepWords,Action.step,
      Mark.sent,mark,Nat.add_comm,Nat.add_assoc] <;> omega
  have len := plan_shape.1
  rw [← order,List.length_map] at len
  have nr := reads_of_map order
  refine ⟨len,nr,by omega,?_⟩
  rw [ReducedLimits.total,ReducedLimits.total,input,sent,← List.map_map,← List.map_map,order]
  exact plan_words

theorem recorder (order : as.map mark = plan) (l : ReducedLimits.Left) :
    ((ReducedLimits.record l as).failed = false ↔
      l.failed = false ∧ 350 ≤ l.reads ∧ 53698 ≤ l.words) ∧
    (ReducedLimits.record l as).reads = l.reads - 350 ∧
    ((ReducedLimits.record l as).failed = false →
      (ReducedLimits.record l as).words + 53698 = l.words) := by
  have nr : ReducedLimits.total Action.inc as = 350 := reads_of_map order
  have ns := (accounting order).2.2.2.2
  refine ⟨?_,?_,?_⟩
  · rw [ReducedLimits.reader_success,nr,ns]
  · rw [ReducedLimits.retained_reads,nr]
  · intro clean
    rw [← ns]
    exact ReducedLimits.reader_spent l as clean

/-! Full-stream accounting at depth 21. The Later.path_width lemma
requires a different depth. A hit here contributes eight expanded words
even though it needs no retained words. -/
section Paths
open NC4.Sidecar (Event Walk Digest)
open NC4.Sidecar.Setup (Cache sibling)
open NC4.Sidecar.Stack (Item climb decideLevel)
open RetainedEpilogue.Counted (explicit_stream)

variable {t : Cache} {es : List Event} {i j : Nat} {ws : Words}
  {z : Whir.Leaf} {st : Whir.Saved} {prev : Option Nat} {init : Initial}

theorem request_full {q : NC4.Sidecar.Setup.Query} {f : Words → NC4.Sidecar.Plan Whir.Leaf}
    (w : Walk t (NC4.Sidecar.Path.request q f) es z) :
    ∃ x tail, Walk t (f x) tail z ∧
      (stream true es).length = 8 + (stream true tail).length := by
  unfold NC4.Sidecar.Path.request at w
  cases w with
  | @cached _ _ rest _ next =>
    cases eq : sibling t q with
    | none =>
      rw [eq,NC4.Sidecar.Path.follow,Whir.path_read] at next
      obtain ⟨x,tail,len,rfl,after⟩ := splitRead next
      refine ⟨x,tail,after,?_⟩
      change (stream true (x.map Event.explicit ++ tail)).length = _
      rw [stream_cat,List.length_append,explicit_stream,len]
    | some a =>
      rw [eq,NC4.Sidecar.Path.follow] at next
      refine ⟨List.ofFn a,_,next,?_⟩
      change (List.ofFn a ++ stream true rest).length = _
      rw [List.length_append,List.length_ofFn]

theorem climb_full {l depth : Nat} {s : List Item} {d : Digest} {data : Words}
    (w : Walk t (climb Whir.parent (Whir.nodes ws) i j
      (fun after => .done (Whir.Leaf.mk ⟨after,none⟩ data)) depth l s d) es z) :
    ∃ h, h ≤ depth ∧ (stream true es).length = 8*h := by
  induction depth generalizing l s d es with
  | zero =>
    rw [climb] at w
    split at w <;> cases w
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rw [climb] at w
    cases act : decideLevel i j l s with
    | reuse left rest =>
      simp only [act] at w
      obtain ⟨h,le,size⟩ := ih w
      exact ⟨h,by omega,size⟩
    | defer =>
      simp only [act] at w
      split at w <;> cases w
      exact ⟨0,by omega,rfl⟩
    | ask =>
      simp only [act] at w
      obtain ⟨_,_,after,len⟩ := request_full w
      obtain ⟨h,le,size⟩ := ih after
      exact ⟨h+1,by omega,by omega⟩

theorem leaf_full {c : Nat}
    (w : Walk t (readFields c (Whir.path ws i j prev st)) es z) :
    ∃ h, h ≤ 21 ∧ (stream true es).length = c + 8*h := by
  obtain ⟨xs,tail,len,_,rfl,follow⟩ := fields_iff.mp w
  rw [stream_cat,List.length_append,explicit_stream,len]
  unfold Whir.path at follow
  obtain ⟨_,path⟩ := splitGuard follow
  split at path
  · cases path
    exact ⟨0,by decide,rfl⟩
  · rw [Whir.rise_eq] at path
    obtain ⟨h,le,size⟩ := climb_full path
    exact ⟨h,le,by rw [size]⟩

theorem unified_scan {s : Whir.Starting} {qs : List Whir.Query}
    {a v : Whir.Pending} {xs : List Whir.Opening}
    (w : Whir.History t init s qs a xs v) :
    ∃ h, h ≤ 63*qs.length ∧
      (stream true (xs.flatMap Whir.Opening.events)).length = 212*qs.length + 8*h := by
  induction w with
  | done => exact ⟨0,by decide,rfl⟩
  | step read _ ih =>
    obtain ⟨e0,e1,e2,eq,m0,m1,m2⟩ := (Whir.interleaved read).split
    obtain ⟨a,ha,la⟩ := leaf_full m0
    obtain ⟨b,hb,lb⟩ := leaf_full m1
    obtain ⟨c,hc,lc⟩ := leaf_full m2
    obtain ⟨d,hd,ld⟩ := ih
    have fixed : 2*Whir.cfg.memory + (2*Whir.cfg.witness + 2*Whir.cfg.setup) = 212 := by
      decide +kernel
    refine ⟨a+b+c+d,?_,?_⟩
    · rw [List.length_cons]; omega
    · simp only [List.flatMap_cons,List.length_cons,eq,stream_cat,List.length_append,la,lb,lc,ld]
      omega

theorem delegated_scan {s : Delegation.Begin} {qs : List Whir.Query}
    {a v : Whir.Pending} (w : Walk t (Delegation.scan init s qs a) es v) :
    ∃ h, h ≤ 63*qs.length ∧ (stream true es).length = 194*qs.length + 8*h := by
  induction qs generalizing a es with
  | nil =>
    rw [Delegation.scan] at w
    cases w
    exact ⟨0,by decide,rfl⟩
  | cons q qs ih =>
    rw [Delegation.scan] at w
    obtain ⟨_,_,_,rfl,first,rest⟩ := splitBind w
    obtain ⟨_,_,_,rfl,m0,w0⟩ := splitBind first
    obtain ⟨_,_,_,rfl,m1,w1⟩ := splitBind w0
    obtain ⟨_,_,_,rfl,m2,last⟩ := splitBind w1
    cases last
    obtain ⟨a,ha,la⟩ := leaf_full m0
    obtain ⟨b,hb,lb⟩ := leaf_full m1
    obtain ⟨c,hc,lc⟩ := leaf_full m2
    obtain ⟨d,hd,ld⟩ := ih rest
    refine ⟨a+b+c+d,?_,?_⟩
    · rw [List.length_cons]; omega
    · simp only [List.append_nil,stream_cat,List.length_append,la,lb,lc,ld,List.length_cons]
      omega

theorem unified_width (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    ∃ i j, i ≤ 12663 ∧ 270 ≤ j ∧ j ≤ 3792 ∧ width u = 81098 + 8*(i+j) := by
  obtain ⟨_,a,h,cut⟩ := Openings.fromReplay (d := r) rp ⟨0,by simp⟩
  change u.events = _ at cut
  obtain ⟨i,hi,li⟩ := unified_scan h.evidence.openings
  have number : (Whir.setupRound a.o a.x).queries.length = 201 := Whir.length _
  rw [number] at hi li
  obtain ⟨j,lo,high,_,full⟩ := Whir.Later.unified_extent h.following
  refine ⟨i,j,hi,lo,high,?_⟩
  rw [width,words_cons,show words true ([] : List (Call Statement.Main)) = [] from rfl,
    List.append_nil,cut,Openings.Segment.leading,h.evidence.trace]
  simp only [stream_cat,List.length_append,explicit_stream,read_length h.shape,
    h.readout.full,(Whir.span h.evidence.input a.o).1,li,full]
  omega

theorem delegated_width (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    ∃ i j, i ≤ 10332 ∧ j ≤ 3318 ∧ width b = 77132 + 8*(i+j) := by
  obtain ⟨_,_,front,first,later,_,_,_,cut,_,read,_,ini,after,_⟩ :=
    Delegation.Complete.accepted_one (v := Statement.fixed) rp.calls rp.events
      (left := []) (right := []) (x := b) rfl
  obtain ⟨_,_,_,_,len,split,walk,_,count,_⟩ := Delegation.initial_read ini
  obtain ⟨i,hi,li⟩ := delegated_scan walk
  rw [count] at hi li
  obtain ⟨j,_,high,_,full⟩ := Whir.Later.blake_extent after
  refine ⟨i,j,hi,high,?_⟩
  rw [width,words_cons,show words true ([] : List (Call Statement.Totals)) = [] from rfl,
    List.append_nil,cut,split]
  simp only [stream_cat,List.length_append,explicit_stream,read.full,len,li,full]
  omega

/-- Necessary widths. Realizability within the interval remains open.
Total width fixes only a sum. The first summand locates BLAKE. -/
theorem stream_width (pass : ReleaseStream.check wire f = some r)
    (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    ∃ i j, 270 ≤ i ∧ i ≤ 16455 ∧ j ≤ 13650 ∧
      cursor r.a.stream = some (81369 + 8*i) ∧
      r.a.stream.length = 158573 + 8*(i+j) ∧
      160733 ≤ r.a.stream.length ∧ r.a.stream.length ≤ 399413 ∧
      r.a.stream.length % 8 = 5 ∧
      (r.a.stream.length = 351541 ↔ i+j = 24121) ∧
      (cursor r.a.stream = some 186145 ↔ i = 13097) := by
  obtain ⟨a,c,ha,lc,hc,uw⟩ := unified_width rp
  obtain ⟨d,e,hd,he,bw⟩ := delegated_width rp
  obtain ⟨pos,_,_,_,_,size,_⟩ := extent pass rp
  refine ⟨a+c,d+e,?_⟩
  simp only [pos,Option.some.injEq]
  omega

end Paths

/-! Only the start of the delegated caps moves. Preserve the lookup
and memory source construction, the nonce checks and the read counter.
Here d is the count-word position, so that cap zero starts at d+1. -/

def source (d : Nat) (w : Words) (role : String) : Option HashRead.Source :=
  let segment := fun i j => (w.drop i).take j
  let hdr := w.take 271
  match role with
  | "unified" => some (.lookup .unified_reduced_machine
      ⟨segment 271 2, segment 273 128, segment 401 128, segment 529 128⟩ hdr)
  | "blake" => some (.lookup .blake2_with_extended_control
      ⟨[], segment (d+1) 128, segment (d+129) 128, segment (d+257) 128⟩ hdr)
  | "memory" => some (.memory hdr 1
      ([128] ++ segment 271 2 ++ List.replicate 13 0 ++ segment 401 128) (segment (d+129) 128))
  | _ => none

def location (d : Nat) (w : Words) : String → Option (Nat × Nat)
  | "unified" => some (0,657)
  | "blake" => some (34,d+385)
  | "memory" => some (67,w.length-66)
  | _ => none

def roots (d : Nat) (w : Words) (es : List VerifierReads.Entry) : Bool :=
  ["unified","blake","memory"].all fun role => Id.run do
    let some (idx,offset) := location d w role | return false
    let some src := source d w role | return false
    let some e := es[idx]? | return false
    let some lo := w[offset]? | return false
    let some hi := w[offset+1]? | return false
    let n := UInt64.ofNat (Statement.packedNonce lo hi)
    return (ArchiveReader.checkEntry src w n e).isSome

def initial (d : Nat) (w : Words) (n : Nat) : Option Words := do
  let role ← match n with
    | 0 => some "unified"
    | 157 => some "blake"
    | 306 => some "memory"
    | _ => none
  let src ← source d w role
  return List.ofFn src.seed.get

def transition (d : Nat) (w : Words) (n : Nat) (s : Words) : Action → Option Words
  | .verify row => do
    let k := (initial d w n).getD s
    guard (List.ofFn row.seed == k &&
      TranscriptSteps.digestOf (k ++ [row.lo,row.hi]) == List.ofFn row.output && row.passed)
    return List.ofFn row.output
  | a => TranscriptSteps.transition w n s a

def run (d : Nat) (w : Words) : Nat → Words → List Action → Option Words
  | _, s, [] => some s
  | n,s,a::xs => do
    let t ← transition d w n s a
    run d w (n+a.inc) t xs

section Transcript
variable {d : Nat} {w s t : Words} {rs ss : ByteArray}

theorem run_split {bs : List Action} (ok : run d w n s (as ++ bs) = some t) :
    ∃ v, run d w n s as = some v ∧ run d w (n + reads as) v bs = some t := by
  induction as generalizing n s with
  | nil => exact ⟨s,rfl,by simpa [reads] using ok⟩
  | cons a as ih =>
    rw [List.cons_append,run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,z⟩ := ok
    obtain ⟨u,left,right⟩ := ih z
    exact ⟨u,by rw [run,h]; exact left,by simpa [reads,Nat.add_assoc] using right⟩

theorem work_at {bs : List Action} {row : FinalizeRead.Row}
    (ok : run d w 0 [] (as ++ .verify row :: bs) = some t) :
    ∃ v, run d w 0 [] as = some v ∧
      List.ofFn row.seed = (initial d w (reads as)).getD v ∧
      TranscriptSteps.digestOf (List.ofFn row.seed ++ [row.lo,row.hi]) = List.ofFn row.output ∧
      row.passed = true ∧ run d w (reads as + 1) (List.ofFn row.output) bs = some t := by
  obtain ⟨v,pre,h⟩ := run_split ok
  rw [Nat.zero_add,run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨next,step,post⟩ := h
  simp only [transition,guard,Bool.and_eq_true,beq_iff_eq] at step
  split at step
  · rename_i cond
    obtain ⟨⟨eq,dig⟩,pass⟩ := cond
    cases Option.some.inj step
    exact ⟨v,pre,eq,by rw [eq]; exact dig,pass,post⟩
  · contradiction

/-- No prior size test on either byte array. Fuel comes from the ordered
source schedule. Re-encoding checks both buffers down to the last byte. -/
def scan (d : Nat) (w : Words) (rs ss : ByteArray) : Option (List Action × Words) := do
  let p ← ArchiveReader.decode rs
  let raw ← wordsOf (bytes rs)
  let data ← wordsOf (bytes ss)
  let xs ← TranscriptSteps.parse plan.length 0 raw data
  if roots d w (p.1 ++ [p.2]) = true ∧ xs.map mark = plan ∧
      bytes rs = bytesOf (xs.flatMap Action.read) ∧ bytes ss = bytesOf (steps 0 xs) then
    let last ← run d w 0 [] xs
    return (xs,last)
  else none

attribute [local irreducible] plan ArchiveReader.decode TranscriptSteps.parse
  roots

theorem scan_iff :
    scan d w rs ss = some (as,t) ↔
    ∃ es mem raw data, ArchiveReader.decode rs = some (es,mem) ∧
      wordsOf (bytes rs) = some raw ∧ wordsOf (bytes ss) = some data ∧
      TranscriptSteps.parse plan.length 0 raw data = some as ∧
      roots d w (es ++ [mem]) = true ∧ as.map mark = plan ∧
      bytes rs = bytesOf (as.flatMap Action.read) ∧
      bytes ss = bytesOf (steps 0 as) ∧ run d w 0 [] as = some t := by
  simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨⟨es,mem⟩,dec,raw,ra,data,da,xs,pr,⟨ro,ord,rb,sb⟩,last,run0,eq⟩
    change some (xs,last) = some (as,t) at eq
    cases Option.some.inj eq
    exact ⟨es,mem,raw,data,dec,ra,da,pr,ro,ord,rb,sb,run0⟩
  · rintro ⟨es,mem,raw,data,dec,ra,da,pr,ro,ord,rb,sb,run0⟩
    exact ⟨(es,mem),dec,raw,ra,data,da,as,pr,⟨ro,ord,rb,sb⟩,t,run0,rfl⟩

theorem scan_size (ok : scan d w rs ss = some (as,t)) :
    rs.size = 17676 ∧ ss.size = 214792 ∧
    as.length = 1894 ∧ reads as = 350 ∧ as.length - reads as = 1544 ∧
    TranscriptSteps.shaped as = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,order,rb,sb,_⟩ := scan_iff.mp ok
  obtain ⟨len,nr,na,ir,iw⟩ := accounting order
  rw [← TerminalReturn.buffer_size rs,← TerminalReturn.buffer_size ss,rb,sb,
    TerminalReturn.word_bytes,TerminalReturn.word_bytes,ReducedLimits.read_account,
    ReducedLimits.step_account,ir,iw]
  exact ⟨rfl,rfl,len,nr,na,shaped order⟩

/-- Recover the former run at the exact old cursor, for arbitrary values. -/
theorem old_run (w : Words) (n : Nat) (s : Words) (xs : List Action) :
    run 186145 w n s xs = TranscriptSteps.run w n s xs := by
  have trans (i : Nat) (v : Words) (a : Action) :
      transition 186145 w i v a = TranscriptSteps.transition w i v a := by
    cases a <;> rfl
  induction xs generalizing n s with
  | nil => rfl
  | cons a xs ih =>
    simp only [run,TranscriptSteps.run,trans,ih]

theorem old_scan (ok : scan 186145 w rs ss = some (as,t)) (len : w.length = 351541) :
    TranscriptSteps.check w rs ss = some (as,t) := by
  obtain ⟨es,mem,raw,data,dec,ra,da,pr,ro,ord,rb,sb,run0⟩ := scan_iff.mp ok
  have oldRoots : TranscriptSteps.roots w (es ++ [mem]) = true := by
    unfold roots at ro
    exact ro
  rw [plan_shape.1] at pr
  rw [old_run] at run0
  simp only [TranscriptSteps.check,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some]
  exact ⟨(es,mem),dec,raw,ra,data,da,as,pr,⟨len,oldRoots,shaped ord,rb,sb⟩,t,run0,rfl⟩

end Transcript

/-! The residual verifier log is not present in checkJob. Check its
contents against the recovered report, without replaying a second wire.
The older TranscriptRead and GkrDigestSteps results will be derived. -/

open TerminalChecks (Result)
open ReleaseBinding (ExportArgs admitWire)
open FixedInputs (Selection)
open NativeChain.Boundary (typed)

variable {W : Type} {p : ExportArgs} {i : Selection W}
  {q : Four} {receipt meter : Buf} {x : Result} {d : Nat} {ph : Continuation.Both}

def traces (r : Report) (d : Nat) (ph : Continuation.Both) (q : Four) :
    Option Result := do
  let (xs,last) ← scan d r.a.stream q.reader q.steps
  let bs := bytes q.reader
  let (next,others,mem) ← GkrReads.Archive.decode bs
  let site ← GkrOrigin.enter 0 r.tr.retained
  if GkrReads.audit site.header site.batch r.a.stream next others mem bs = true ∧
      Continuation.check r.tr.retained ph bs = true then
    let draws ← Draws.inspect r.tr.retained bs
    let calls ← GkrDigestSteps.inspect r bs (bytes q.steps)
    return ⟨⟨r,draws,xs,last⟩,calls,ph⟩
  else none

def MatchesFiles (f : Files) (receipt meter : Buf) (q : Four) : Prop :=
  q.words = f.full ∧ q.reply.take 64 = f.registers ∧
  q.reply.drop 64 = f.counts ∧ receipt = f.carrier ∧ meter = f.counts

instance (f : Files) (receipt meter : Buf) (q : Four) :
    Decidable (MatchesFiles f receipt meter q) := by
  unfold MatchesFiles
  infer_instance

/-- The receipt and meter come from the caller. No reconstruction of
either is accepted in lieu of an input. No historical mode. -/
def inspect (p : ExportArgs) (i : Selection W) (wire receipt meter : Buf)
    (q : Four) : Option Result := do
  let (f,r) ← admitWire p i wire
  if MatchesFiles f receipt meter q then
    let d ← cursor r.a.stream
    let ph ← Continuation.decode false r.tr.retained
    traces r d ph q
  else none

attribute [local irreducible] scan GkrReads.Archive.decode GkrOrigin.enter
  GkrReads.audit Draws.inspect Continuation.decode admitWire cursor

theorem matches_iff :
    MatchesFiles f receipt meter q ↔ f = q.files receipt ∧ q.reply.drop 64 = meter := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨?_,c.trans e.symm⟩
    rw [TerminalReturn.Four.files,a,b,c,d]
  · rintro ⟨rfl,eq⟩
    exact ⟨rfl,rfl,rfl,rfl,eq.symm⟩

theorem inspect_iff :
    inspect p i wire receipt meter q = some x ↔
      ∃ r d ph, admitWire p i wire = some (q.files receipt,r) ∧
        q.reply.drop 64 = meter ∧ cursor r.a.stream = some d ∧
        Continuation.decode false r.tr.retained = some ph ∧ traces r d ph q = some x := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨⟨f,r⟩,adm,matched,d,pos,ph,dec,found⟩
    obtain ⟨rfl,tag⟩ := matches_iff.mp matched
    exact ⟨r,d,ph,adm,tag,pos,dec,found⟩
  · rintro ⟨r,d,ph,adm,tag,pos,dec,found⟩
    exact ⟨(q.files receipt,r),adm,matches_iff.mpr ⟨rfl,tag⟩,d,pos,ph,dec,found⟩

theorem trace_evidence (valid : ReleaseStream.release wire f = some r)
    (ok : traces r d ph q = some x) :
    x.cert.report = r ∧ x.phases = ph ∧
    scan d r.a.stream q.reader q.steps = some (x.cert.actions,x.cert.last) ∧
    TranscriptRead.run true wire f (bytes q.reader) = some (r,x.cert.draws) ∧
    GkrDigestSteps.inspect r (bytes q.reader) (bytes q.steps) = some x.calls ∧
    Continuation.check r.tr.retained ph (bytes q.reader) = true := by
  obtain ⟨pass,reg⟩ := Option.filter_eq_some_iff.mp valid
  simp only [traces,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some] at ok
  obtain ⟨⟨xs,last⟩,log,⟨next,others,mem⟩,read,site,enter,⟨audit,whir⟩,
    draws,shift,calls,test,eq⟩ := ok
  change some (TerminalChecks.Result.mk ⟨r,draws,xs,last⟩ calls ph) = some x at eq
  cases Option.some.inj eq
  refine ⟨rfl,rfl,log,?_,test,whir⟩
  have file : GkrReads.Archive.read wire f (bytes q.reader) = some r := by
    refine GkrReads.Archive.read_iff.mpr ⟨next,others,mem,read,?_⟩
    simp only [GkrReads.check,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some]
    exact ⟨r,pass,site,enter,audit,rfl⟩
  simp only [TranscriptRead.run,file,reg,Bool.not_true,Bool.false_or,
    guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some,shift]


structure Checked (p : ExportArgs) (i : Selection W) (wire receipt meter : Buf)
    (q : Four) (x : Result) : Prop where
  admitted : admitWire p i wire = some (q.files receipt,x.cert.report)
  valid : ReleaseStream.validate wire (q.files receipt) i.batch = some x.cert.report
  active : i.ctx.active = true
  indexed : V33.NativeRoute.readAt i.db (V33.NativeRoute.prior i.ctx) receipt = some true
  tag : q.reply.drop 64 = meter
  log : ∃ d, cursor x.cert.report.a.stream = some d ∧
    scan d x.cert.report.a.stream q.reader q.steps = some (x.cert.actions,x.cert.last)
  reads : TranscriptRead.run true wire (q.files receipt) (bytes q.reader) =
    some (x.cert.report,x.cert.draws)
  digest : GkrDigestSteps.inspect x.cert.report (bytes q.reader) (bytes q.steps) = some x.calls
  phases : Continuation.decode false x.cert.report.tr.retained = some x.phases
  later : Continuation.check x.cert.report.tr.retained x.phases (bytes q.reader) = true

theorem checked (ok : inspect p i wire receipt meter q = some x) :
    Checked p i wire receipt meter q x := by
  obtain ⟨r,d,ph,adm,tag,pos,dec,hit⟩ := inspect_iff.mp ok
  obtain ⟨_,valid,reg⟩ := (ReleaseBinding.admitWire_iff p i).mp adm
  obtain ⟨active,db⟩ := (ReleaseBinding.registration i valid).mp reg
  obtain ⟨pass,id,_⟩ := ReleaseStream.validate_iff.mp valid
  have rel : ReleaseStream.release wire (q.files receipt) = some r :=
    Option.filter_eq_some_iff.mpr ⟨pass,(ReleaseStream.registered_iff r).mpr id⟩
  obtain ⟨er,ep,log,rd,gi,wh⟩ := trace_evidence rel hit
  subst r ph
  exact ⟨adm,valid,active,db,tag,⟨d,pos,log⟩,rd,gi,dec,wh⟩

/-- The same checked GKR window and both continuation origins as in
TerminalChecks.aligned, now for every measured pair of stream spans. -/
theorem aligned (ok : inspect p i wire receipt meter q = some x) :
    (∃ s : GkrOrigin.Site x.cert.report.tr.events 0,
      GkrDigestSteps.Bound x.cert.report (bytes q.reader) (bytes q.steps) x.calls s) ∧
    ∃ a c l b, Continuation.Aligned x.cert.report x.phases a c l b (bytes q.reader) := by
  have ev := checked ok
  have g : GkrDigestSteps.run true wire (q.files receipt) (bytes q.reader) (bytes q.steps) =
      some (x.cert.report,x.cert.draws,x.calls) := by
    simp only [GkrDigestSteps.run,ev.reads,Option.bind_eq_bind,Option.bind_some,ev.digest]
    rfl
  obtain ⟨site,window,_⟩ := GkrDigestSteps.associated g
  exact ⟨⟨site,window⟩,Continuation.terminal (ReleaseStream.validate_iff.mp ev.valid).1
    ev.phases ev.later⟩

theorem supported (ok : inspect p i wire receipt meter q = some x) :
    ∃ sl u b m n k, V33.NativeRoute.Finalized.Submission.Replay x.cert.report.tr sl [u] [b] m n k ∧
      cursor x.cert.report.a.stream = some (271 + width u) ∧
      x.cert.report.a.stream.length = 343 + width u + width b ∧
      scan (271 + width u) x.cert.report.a.stream q.reader q.steps =
        some (x.cert.actions,x.cert.last) ∧
      x.phases.firstJobs.length = 29 ∧ x.phases.secondJobs.length = 31 ∧
      (x.phases.main.flatMap Continuation.Frame.opened).length = 243 ∧
      (x.phases.delegated.phases.flatMap Continuation.Frame.opened).length = 239 := by
  obtain ⟨_,_,_,_,_,h⟩ := aligned ok
  obtain ⟨_,_,_,sl,u,b,m,n,k,rp,_⟩ := h.source
  have v := checked ok
  obtain ⟨cur,_,_,_,_,len,_⟩ := extent (ReleaseStream.validate_iff.mp v.valid).1 rp
  obtain ⟨d,pos,log⟩ := v.log
  rw [Option.some.inj (pos.symm.trans cur)] at log
  exact ⟨sl,u,b,m,n,k,rp,cur,len,log,h.firstCount,h.secondCount,h.laterOpenings⟩

theorem direct (ok : inspect p i wire receipt meter q = some x) :
    TerminalReturn.direct q.reply = some (TerminalReturn.result x.cert) ∧
    q.reply = (TerminalReturn.result x.cert).emit ∧
    q.reply.take 64 = List.ofFn (V33.Guest.outputStatement i.batch) ++ List.ofFn key ∧
    x.cert.report.value = List.ofFn key ++ List.ofFn (V33.Guest.outputStatement i.batch) ∧
    q.reply.drop 64 = meter ∧ ReleaseStream.stateOf meter = some x.cert.report.a.meter ∧
    x.cert.report.a.meter = NC1.encoded ⟨0,x.cert.report.rounds,0,3⟩ x.cert.report.components ∧
    receipt = typed (V33.Guest.receiptId i.batch) ∧
    V33.NativeRoute.readAt i.db (V33.NativeRoute.prior i.ctx) receipt = some true ∧
    (∀ j : Fin 8, x.cert.report.a.stream[128 + 3 * (10 + j.val)]? =
      some (x.cert.report.a.output ⟨j.val,by omega⟩)) := by
  have ev := checked ok
  have pass := (ReleaseStream.validate_iff.mp ev.valid).1
  have v := ReleaseStream.verified pass
  have o : ReleaseStream.vector 16 (q.reply.take 64) = some x.cert.report.a.output :=
    ReleaseStream.vector_iff.mpr v.parsed.output
  have t : ReleaseStream.vector 4 (q.reply.drop 64) = some x.cert.report.a.counts :=
    ReleaseStream.vector_iff.mpr v.parsed.counts
  have parsed : TerminalReturn.direct q.reply = some (TerminalReturn.result x.cert) := by
    unfold TerminalReturn.direct
    exact Option.bind_eq_some_iff.mpr ⟨_,o,Option.bind_eq_some_iff.mpr ⟨_,t,rfl⟩⟩
  obtain ⟨out,value⟩ := FixedExecution.export_order (widthBits := 32) le_rfl (fun _ => 0) ev.valid
  obtain ⟨_,receiptEq,_⟩ :=
    ReleaseBinding.admitted_bytes p i (bits := 32) le_rfl (fun _ => 0) ev.admitted
  exact ⟨parsed,TerminalReturn.direct_iff.mp parsed,out,value,ev.tag,
    by rw [← ev.tag,ReleaseStream.stateOf,t]; rfl,
    (ReleaseStream.counts pass).2.2.2.1,receiptEq,ev.indexed,v.copies⟩

theorem reassembled (ok : inspect p i wire receipt meter q = some x) :
    q = TerminalReturn.reconstruct x.cert ∧ q.words.length = 4*x.cert.report.a.stream.length ∧
    q.reader.size = 17676 ∧ q.steps.size = 214792 ∧ q.reply.length = 80 ∧
    receipt.length = 33 ∧ meter.length = 16 ∧
    (∀ l : ReducedLimits.Left, (ReducedLimits.record l x.cert.actions).failed = false ↔
      l.failed = false ∧ 350 ≤ l.reads ∧ 53698 ≤ l.words) := by
  have ev := checked ok
  have pass := (ReleaseStream.validate_iff.mp ev.valid).1
  have parsed := (ReleaseStream.verified pass).parsed
  have full : bytesOf x.cert.report.a.stream = q.words := bytes_words parsed.stream
  have count : (q.reply.drop 64).length = 16 := (ReleaseStream.byte_sizes parsed).2.2
  have reply := (direct ok).2.1
  obtain ⟨_,_,log⟩ := ev.log
  obtain ⟨_,_,_,_,_,_,_,_,_,ord,rb,sb,_⟩ := scan_iff.mp log
  obtain ⟨ir,isize,_⟩ := scan_size log
  refine ⟨?_,(ReleaseStream.byte_sizes parsed).1,ir,isize,?_,(ReleaseStream.layout pass).2.2.2,
    by rw [← ev.tag,count],fun l => (recorder ord l).1⟩
  · rw [TerminalReturn.reconstruct,full,← rb,← sb,SuffixWire.toArray_bytes,
      SuffixWire.toArray_bytes,← reply]
  · rw [reply,(TerminalReturn.direct_sizes _).2.1]

/-- Compatibility is one-way. Equal total length alone does not justify
replacing a consumed cursor with the old constant. -/
theorem compatible (ok : inspect p i wire receipt meter q = some x)
    (len : x.cert.report.a.stream.length = 351541)
    (pos : cursor x.cert.report.a.stream = some 186145) :
    TerminalReturn.inspect true wire receipt meter q = some x.cert ∧
    TerminalChecks.validate true wire (q.files receipt) q.reader q.steps = some x := by
  have ev := checked ok
  obtain ⟨d,cut,log⟩ := ev.log
  have ed : d = 186145 := Option.some.inj (cut.symm.trans pos)
  subst d
  have old := old_scan log len
  have v : TranscriptCertificate.validate true wire (q.files receipt) q.reader q.steps =
      some x.cert := by
    simp only [TranscriptCertificate.validate,ev.reads,Option.bind_eq_bind,Option.bind_some,old]
    rfl
  obtain ⟨_,full,rs,ss,out,tag,meterSize,_⟩ := reassembled ok
  constructor
  · rw [len] at full
    exact TerminalReturn.inspected.mpr
      ⟨⟨full,rs,ss,out,tag,meterSize,ev.tag⟩,Or.inl rfl,v⟩
  · simp only [TerminalChecks.validate,v,Option.bind_eq_bind,Option.bind_some,
      ev.digest,ev.phases,ev.later,ite_true]


theorem other_size (ok : inspect p i wire receipt meter q = some x)
    (len : x.cert.report.a.stream.length ≠ 351541) :
    TerminalReturn.inspect true wire receipt meter q = none := by
  have size := (reassembled ok).2.1
  apply TerminalReturn.wrong_geometry
  intro geom
  have wide := geom.1
  omega

theorem missing (off : i.ctx.active ≠ true ∨
    V33.NativeRoute.readAt i.db (V33.NativeRoute.prior i.ctx) receipt ≠ some true) :
    inspect p i wire receipt meter q = none := by
  cases h : inspect p i wire receipt meter q with
  | none => rfl
  | some z =>
    have ev := checked h
    rcases off with inactive | absent
    · exact (inactive ev.active).elim
    · exact (absent ev.indexed).elim

theorem historical (old : q.reply.take 64 = ReleaseBinding.ercRegisters) :
    inspect p i wire receipt meter q = none := by
  cases h : inspect p i wire receipt meter q with
  | none => rfl
  | some z =>
    have rel := TranscriptRead.registered (checked h).reads
    have high : (q.reply.take 64).drop 32 = List.ofFn key := ReleaseBinding.release_high rel
    rw [old] at high
    exact (ReleaseBinding.historical_mismatch high).elim

/- Once a real registered job has passed, its independent four files
face only byte comparisons and verifier-log tests. No release, partition,
cursor, decode or meter success is postulated on the right. -/
section Job
open WorkView WorkStops.CPU WorkStops.CPU.Bridge
open BudgetProjection (Journal)
open FixedExecution (Engine Bound selection)
open GuestPublication (Command Run Site)
variable {U B K A D : Type} {cmd : Command U} {site : Site} {engine : Engine B K A}
  {journal : Journal} {provider : Provider} {y : ReleaseBinding.Capture D}
  {g : Run} {a : Bound U} {ticket : Reservation.Output D} {hist : ReleaseStream.History}
  {flags : ReleaseBinding.Switches}

theorem job_reduction
    (ok : ReleaseBinding.checkJob flags p cmd site engine journal provider y =
      some (g,a,ticket,hist,r)) (agree : inventories a engine journal ticket = true) :
    ∃ z sl u b k ph, y.completion = some z ∧
      V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] r.rounds r.components k ∧
      r.components = k+2 ∧ (r.rounds = 1 ∨ r.rounds = 2) ∧
      Reservation.jobs y.attempts = r.components ∧ r.components ≤ 54 ∧
      ReleaseDebits.journalCost journal = (y.attempts.map ReleaseDebits.attemptCost).sum ∧
      ReleaseDebits.journalCost journal ≤ ReleaseDebits.cpuLimit ∧
      ReleaseStream.cpu y.wire (y.fill z).files g.result.b hist ticket.final = some r ∧
      cursor r.a.stream = some (271 + width u) ∧
      Continuation.decode false r.tr.retained = some ph ∧
      Continuation.decode true r.a.stream = some ph ∧
      ∀ (input : Four) (out : Result),
        inspect p (selection a) y.wire y.carrier y.counts input = some out ↔
          (input.words = z.1 ∧ input.reply.take 64 = z.2 ∧ input.reply.drop 64 = y.counts) ∧
          traces r (271 + width u) ph input = some out := by
  obtain ⟨z,sl,u,b,k,completion,adm,rp,delta,rounds,paid,cap,bill,cpuCap⟩ := job_pair ok agree
  obtain ⟨_,val,_⟩ := (ReleaseBinding.admitWire_iff p (selection a)).mp adm
  have pass := (ReleaseStream.validate_iff.mp val).1
  have eq := (ReleaseStream.verified pass).full
  obtain ⟨cut,ph,both⟩ := recover_pair rp
  have pos : cursor r.a.stream = some (271 + width u) := by rw [eq]; exact cut
  have dec : Continuation.decode false r.tr.retained = some ph := both false
  have exp : Continuation.decode true r.a.stream = some ph := by rw [eq]; exact both true
  obtain ⟨_,_,_,v,done,_,pub,_⟩ := ReleaseBinding.job_witness ok
  have vz : v = z := Option.some.inj (done.symm.trans completion)
  subst v
  rw [GuestPublication.validate_exact] at pub
  obtain ⟨_,_,_,_,cpu,_⟩ := GuestPublication.joined pub
  have last := (HistoryRead.cpu_checked cpu).2.2.2.2.2.2.2
  refine ⟨z,sl,u,b,k,ph,completion,rp,delta,rounds,paid,cap,bill,cpuCap,last,
    pos,dec,exp,?_⟩
  intro input out
  have agreeFiles : MatchesFiles (y.fill z).files y.carrier y.counts input ↔
      input.words = z.1 ∧ input.reply.take 64 = z.2 ∧ input.reply.drop 64 = y.counts := by
    change (input.words = z.1 ∧ input.reply.take 64 = z.2 ∧ input.reply.drop 64 = y.counts ∧
      y.carrier = y.carrier ∧ y.counts = y.counts) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,rfl,rfl⟩⟩
  simp only [inspect,adm,Option.bind_eq_bind,Option.bind_some,
    Option.ite_none_right_eq_some,agreeFiles,pos,dec]

/-- A claimed interruption still consumes the reservation. A later,
perfectly framed log cannot create a successful publication here. -/
theorem interrupted {att : Reservation.Attempt D}
    (mem : att ∈ y.attempts) (claim : att.claimed = true) (absent : att.output = none) :
    ReleaseBinding.checkJob flags p cmd site engine journal provider y = none := by
  cases h : ReleaseBinding.checkJob flags p cmd site engine journal provider y with
  | none => rfl
  | some tuple =>
    obtain ⟨g0,a0,t0,h0,r0⟩ := tuple
    obtain ⟨_,_,_,_,_,_,pub,_⟩ := ReleaseBinding.job_witness h
    rw [GuestPublication.validate_exact] at pub
    obtain ⟨_,_,_,_,cpu,_⟩ := GuestPublication.joined pub
    obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked cpu
    have empty : Reservation.returned y.attempts = [] :=
      (Reservation.interrupted scope mem claim absent).2
    change Reservation.returned y.attempts = [t0] at only
    rw [empty] at only
    contradiction

end Job

/-! Resolve the three dynamic roots against counted callback events.
The two lookup nonces come before the evaluation vectors. The memory
nonce precedes the 64-word recursion payload. -/
section Sources
open RetainedEpilogue.Counted (explicit_stream)
open NC4.Sidecar (Event)

def piece (w : Words) (base len : Nat) := (w.drop base).take len

theorem pieces {w tail : Words} {x : RetainedEpilogue.Unified.Batch} {base tops : Nat}
    (cut : w.drop base = x.reads ++ tail) (top : x.init.tops.length = tops)
    (setup : x.init.setup.length = 128) (mem : x.init.memory.length = 128)
    (wit : x.init.witness.length = 128) (nonce : x.nonce.length = 2) :
    piece w base tops = x.init.tops ∧ piece w (base+tops) 128 = x.init.setup ∧
    piece w (base+tops+128) 128 = x.init.memory ∧
    piece w (base+tops+128+128) 128 = x.init.witness ∧
    piece w (base+tops+128+128+128) 2 = x.nonce := by
  simp only [Batch.reads,Initial.reads,List.append_assoc] at cut
  unfold piece
  simp only [← List.drop_drop,cut,List.drop_left' top,List.drop_left' setup,
    List.drop_left' mem,List.drop_left' wit,List.take_left' top,List.take_left' setup,
    List.take_left' mem,List.take_left' wit,List.take_left' nonce,and_self]

theorem single_words {α : Type} (a : Call α) :
    words true [a] = stream true a.events := by
  rw [words_cons,show words true ([] : List (Call α)) = [] from rfl,List.append_nil]

theorem cuts (pass : ReleaseStream.check wire f = some r)
    (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    let w := r.a.stream
    let start := 271 + width u
    w.take 271 = sl.h ∧
    w.drop 271 = stream true u.events ++ ([sl.b] ++ (stream true b.events ++ sl.last)) ∧
    w.drop (start+1) = stream true b.events ++ sl.last ∧
    w.drop (w.length-66) = [sl.lo,sl.hi] ++ sl.xs := by
  intro w start
  have frame : w = sl.h ++
      (words true [u] ++ ([sl.b] ++ (words true [b] ++ sl.last))) := by
    rw [show w = r.tr.full from (ReleaseStream.verified pass).full]
    change r.tr.source true = _
    rw [rp.calls.source rp.events]
    simp only [List.append_assoc]
  have first : w.drop 271 = words true [u] ++ ([sl.b] ++ (words true [b] ++ sl.last)) := by
    rw [frame,List.drop_left' rp.calls.matched.headlen]
  have second : w.drop (start+1) = words true [b] ++ sl.last := by
    change w.drop (271 + (words true [u]).length + 1) = _
    rw [← List.drop_drop,← List.drop_drop,first,List.drop_left]; rfl
  have len : w.length = 343 + width u + width b := (extent pass rp).2.2.2.2.2.1
  have endAt : w.length-66 = start+1+(words true [b]).length+5 := by
    change w.length-66 = 271 + width u + 1 + width b + 5
    omega
  refine ⟨by rw [frame,List.take_left' rp.calls.matched.headlen],?_,?_,?_⟩
  · rw [first,single_words,single_words]
  · rw [second,single_words]
  · rw [endAt,← List.drop_drop,← List.drop_drop,second,List.drop_left]; rfl

theorem lookup_sources (pass : ReleaseStream.check wire f = some r)
    (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    let w := r.a.stream
    let start := 271 + width u
    ∃ x y : RetainedEpilogue.Unified.Batch,
      x.shape ∧ Delegation.Preamble Blake.hashes sl.h y ∧
      (∃ uf bf : List Event, u.events = x.reads.map Event.explicit ++ uf ∧
        b.events = y.reads.map Event.explicit ++ bf) ∧
      source start w "unified" = some (.lookup .unified_reduced_machine x.init sl.h) ∧
      piece w 657 2 = x.nonce ∧
      source start w "blake" = some (.lookup .blake2_with_extended_control y.init sl.h) ∧
      piece w (start+385) 2 = y.nonce := by
  intro w start
  obtain ⟨hdr,main,second,_⟩ := cuts pass rp
  obtain ⟨_,a,loc,cut⟩ := Openings.fromReplay (d := r) rp ⟨0,by simp⟩
  have ue : u.events = a.batch.reads.map Event.explicit ++
      (a.front ++ (a.events ++ a.later)) := by
    change u.events = _ at cut
    rw [cut,Openings.Segment.leading,List.append_assoc]
  obtain ⟨_,_,front,first,later,_,_,_,eq,_,_,read,_⟩ :=
    Delegation.Complete.accepted_one (v := Statement.fixed) rp.calls rp.events
      (left := []) (right := []) (x := b) rfl
  unfold Delegation.reader Delegation.gkr at read
  obtain ⟨y,tail,split,pre,_⟩ :=
    Delegation.starts_size (h := Blake.hashes) (header := sl.h) read
  have be : b.events = y.reads.map Event.explicit ++ (tail ++ (first ++ later)) := by
    rw [eq,split,List.append_assoc]
  rw [ue,stream_cat,explicit_stream,List.append_assoc] at main
  rw [be,stream_cat,explicit_stream,List.append_assoc] at second
  have h := loc.shape
  obtain ⟨t0,t1,t2,t3,t4⟩ := pieces (x := a.batch) (tops := 2) main
    h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1
  obtain ⟨_,v1,v2,v3,v4⟩ := pieces (x := y) (tops := 0) second
    (by rw [pre.tops]; rfl) pre.setup pre.memory pre.witness pre.nonce
  refine ⟨a.batch,y,h,pre,⟨_,_,ue,be⟩,?_,t4,?_,v4⟩
  · change some (HashRead.Source.lookup .unified_reduced_machine
      ⟨piece w 271 2,piece w 273 128,piece w 401 128,piece w 529 128⟩ (w.take 271)) = _
    change piece w 273 128 = _ at t1
    change piece w 401 128 = _ at t2
    change piece w 529 128 = _ at t3
    rw [hdr,t0,t1,t2,t3]
  · change some (HashRead.Source.lookup .blake2_with_extended_control
      ⟨[],piece w (start+1) 128,piece w (start+129) 128,piece w (start+257) 128⟩
      (w.take 271)) = _
    change piece w (start+1) 128 = _ at v1
    change piece w (start+129) 128 = _ at v2
    change piece w (start+257) 128 = _ at v3
    rw [hdr,v1,v2,v3,← pre.tops]

theorem piece_before {w xs tail : Words} {base off len : Nat}
    (cut : w.drop base = xs ++ tail) (room : off+len ≤ xs.length) :
    piece w (base+off) len = piece xs off len := by
  rw [piece,piece,← List.drop_drop,cut,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem memory_source (pass : ReleaseStream.check wire f = some r)
    (rp : V33.NativeRoute.Finalized.Submission.Replay r.tr sl [u] [b] m n k) :
    let w := r.a.stream
    let start := 271 + width u
    let src := HashRead.fromPartition sl true [u] [b]
    source start w "memory" = some src ∧
    w.drop (w.length-66) = [sl.lo,sl.hi] ++ sl.xs ∧ sl.xs.length = 64 ∧
    src.message = sl.d.message ∧ src.message.length = 400 ∧
    Statement.challengeOK sl.h src.seed sl.lo sl.hi = true := by
  intro w start src
  obtain ⟨hdr,main,second,suffix⟩ := cuts pass rp
  obtain ⟨_,_,_,_,_,uw⟩ := unified_width rp
  obtain ⟨_,_,_,_,bw⟩ := delegated_width rp
  rw [width,single_words] at uw bw
  have top : piece w 271 2 = (stream true u.events).take 2 := by
    rw [piece,main,List.take_append_of_le_length (by omega)]
  have ht : ((stream true u.events).take 2).length = 2 := by rw [List.length_take]; omega
  have pair (xs : Words) (len : xs.length = 2) :
      xs = [atWord xs 0,atWord xs 1] := by
    cases xs with
    | nil => contradiction
    | cons a tail =>
      have one : tail.length = 1 := Nat.succ.inj len
      obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp one
      rfl
  have mc : piece w 401 128 = piece (stream true u.events) 130 128 :=
    piece_before (off := 130) main (by omega)
  have dc : piece w (start+129) 128 = piece (stream true b.events) 128 128 :=
    piece_before (off := 128) second (by omega)
  have one : sl.b = 1 := BitVec.eq_of_toNat_eq rp.calls.blakeCount.symm
  obtain ⟨msg,_,challenge,_⟩ := HashRead.memory_seed rp.calls true
  refine ⟨?_,suffix,rp.calls.matched.tailLen,msg,?_,challenge⟩
  · change some (HashRead.Source.memory (w.take 271) 1
      ([128] ++ piece w 271 2 ++ List.replicate 13 0 ++ piece w 401 128)
      (piece w (start+129) 128)) = some (HashRead.fromPartition sl true [u] [b])
    rw [hdr,top,pair _ ht,mc,dc,HashRead.fromPartition,one]
    simp only [Statement.machines,Statement.blakes,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Statement.machineBlock,Statement.delegationBlock,piece]
   ; rfl
  · change (HashRead.fromPartition sl true [u] [b]).message.length = _
    rw [msg,(Statement.exact_message true rp.calls).2]; rfl

end Sources

section Dispatches
open WorkView WorkStops.CPU WorkStops.CPU.Bridge
open BudgetProjection (Journal)
open FixedExecution (Engine Bound selection)
open GuestPublication (Command Run Site)
variable {U B K A D : Type} {cmd : Command U} {site : Site} {engine : Engine B K A}
  {journal : Journal} {provider : Provider} {y : ReleaseBinding.Capture D}
  {g : Run} {a : Bound U} {ticket : Reservation.Output D} {hist : ReleaseStream.History}
  {flags : ReleaseBinding.Switches}

def required : Slots := [(.unified_reduced_machine,0),(.blake2_with_extended_control,0)]

/-- Do not sort the runs or identify equal slots across programs. The
last actual dispatch has one response per required sequence, whether
cached or replayed. The conditional last clause is the separate check
of the physical WHIR operands in chronological order within each slot. -/
theorem registered_occurrences
    (ok : ReleaseBinding.checkJob flags p cmd site engine journal provider y =
      some (g,a,ticket,hist,r)) (agree : inventories a engine journal ticket = true) :
    Reservation.returned y.attempts = [ticket] ∧
    Reservation.observed y.attempts = ticket.runs.flatMap Matches.Capture.events ∧
    ∃ last older, ticket.runs.reverse = last :: older ∧
      (last.dispatch.cached ++ last.dispatch.replay).Perm required ∧
      (Matches.results last).Nodup ∧ (Matches.results last).Perm required ∧
      (indices last.dispatch.caps.bins).Perm required ∧
      (∃ es, last.events = .memory 2 last.memory :: es) ∧
      (∀ key ∈ required, (last.dispatch.cached ++ last.dispatch.replay).count key = 1 ∧
        (Matches.results last).count key = 1 ∧
        (indices last.dispatch.caps.bins).count key = 1) ∧
      (∀ es, Widths.captureOK Widths.ff09 last es = true →
        es.Perm (required.flatMap (Widths.plan Widths.ff09)) ∧
        (last.events.filterMap Widths.whir).length = 65 ∧
        ∀ key ∈ required, Widths.forSlot key es = Widths.plan Widths.ff09 key) := by
  obtain ⟨_,_,_,_,_,_,_,rp,delta,_⟩ := job_pair ok agree
  obtain ⟨_,_,_,_,_,adm,pub,_⟩ := ReleaseBinding.job_witness ok
  have val := ((ReleaseBinding.admitWire_iff p (selection a)).mp adm).2.1
  have v := ReleaseStream.verified (ReleaseStream.validate_iff.mp val).1
  rw [GuestPublication.validate_exact] at pub
  obtain ⟨_,_,_,_,cpu,_⟩ := GuestPublication.joined pub
  obtain ⟨scope,only,_,align,_⟩ := HistoryRead.cpu_checked cpu
  change Reservation.returned y.attempts = [ticket] at only
  have hit : ticket ∈ Reservation.returned y.attempts := by rw [only]; simp
  obtain ⟨_,_,_,_,events,matched,_⟩ := Reservation.sole_output scope hit
  refine ⟨only,events,?_⟩
  obtain ⟨stages,runOK⟩ := Bool.and_eq_true_iff.mp matched
  have chain := ((run_spec _ _ _ _ _).mp runOK).1
  rw [← List.map_reverse,← List.map_reverse] at chain
  have head := congrArg (List.take 271) (v.full.trans (rp.calls.source rp.events true))
  simp only [List.append_assoc,List.take_left' rp.calls.matched.headlen] at head
  change HistoryRead.header r = _ at head
  have prior := rp.inherited
  rw [← head] at prior
  cases layers : ticket.layers with
  | nil => simp [HistoryRead.aligns,layers] at align
  | cons l ls =>
    rw [HistoryRead.aligns,layers,prior] at align
    obtain ⟨_,bin,_⟩ := of_decide_eq_true align
    rw [head,← rp.calls.machineCount,List.length_singleton,delta] at bin
    have slots : indices l.bins = required := by
      rw [bin,Nat.add_sub_cancel_left]; rfl
    rw [layers] at chain
    cases runs : ticket.runs.reverse with
    | nil =>
      rw [runs] at chain
      contradiction
    | cons last older =>
      rw [runs,List.map_cons,List.map_cons,chainOK] at chain
      have dispatch := (Bool.and_eq_true_iff.mp chain).1
      have mem : last ∈ ticket.runs := List.mem_reverse.mp (by rw [runs]; simp)
      have stage := List.all_eq_true.mp stages last mem
      obtain ⟨ev,_,_⟩ := Matches.stage_matches stage dispatch
      obtain ⟨xs,distinct,cap,keys⟩ := (dispatch_spec _ _ _).mp dispatch
      have size := (dispatch_count ((dispatch_linked _ _).mpr ⟨_,dispatch⟩)).1
      rw [← index_count,slots] at size
      change last.dispatch.caps.count = 2 at size
      rw [size] at ev
      rw [slots] at keys
      refine ⟨last,older,rfl,xs.trans keys,distinct,keys,cap.symm.trans keys,ev,?_,?_⟩
      · intro key need
        apply exactly_once dispatch
        rw [slots]
        exact need
      · intro es log
        obtain ⟨perm,len,each⟩ := Widths.program log dispatch
        rw [slots] at perm len each
        exact ⟨perm,len.trans (by decide +kernel),each⟩

/-- Missing files, a rejected publication, a mismatched product and a
failed recorder have no successful value. Keep the entire originating
row, including the journal and repeated or discarded attempts. -/
structure Trial (T U B K A D : Type) where
  original : T
  flags : ReleaseBinding.Switches
  args : ExportArgs
  command : Command U
  site : Site
  engine : Engine B K A
  journal : Journal
  provider : Provider
  capture : ReleaseBinding.Capture D
  phase : TerminalReturn.Phase
  parts : Option (List TerminalReturn.Part)
  capacity : Option ReducedLimits.Left

variable {T : Type}

def assess (row : Trial T U B K A D) : Option Result := do
  if row.phase = .published then
    let job ← ReleaseBinding.checkJob row.flags row.args row.command row.site
      row.engine row.journal row.provider row.capture
    if inventories job.2.1 row.engine row.journal job.2.2.1 then
      let parts ← row.parts
      let raw ← TerminalReturn.unpack parts
      let l ← row.capacity
      let out ← inspect row.args (selection job.2.1) row.capture.wire row.capture.carrier
        row.capture.counts raw
      if (ReducedLimits.record l out.cert.actions).failed = false then some out else none
    else none
  else none

theorem assessed (row : Trial T U B K A D) :
    assess row = some x ↔
      row.phase = .published ∧
      ∃ job, ReleaseBinding.checkJob row.flags row.args row.command row.site row.engine
        row.journal row.provider row.capture = some job ∧
      inventories job.2.1 row.engine row.journal job.2.2.1 = true ∧
      ∃ raw l, row.parts = some (TerminalReturn.Four.parts raw) ∧ row.capacity = some l ∧
        inspect row.args (selection job.2.1) row.capture.wire row.capture.carrier
          row.capture.counts raw = some x ∧
        l.failed = false ∧ 350 ≤ l.reads ∧ 53698 ≤ l.words := by
  simp only [assess,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq,TerminalReturn.unpack_iff]
  constructor
  · rintro ⟨phase,job,pass,agree,parts,present,raw,eq,l,cap,out,ok,clean,rfl⟩
    rw [eq] at present
    exact ⟨phase,job,pass,agree,raw,l,present,cap,ok,
      ((reassembled ok).2.2.2.2.2.2.2 l).mp clean⟩
  · rintro ⟨phase,job,pass,agree,raw,l,present,cap,ok,room⟩
    exact ⟨phase,job,pass,agree,raw.parts,present,raw,rfl,l,cap,x,ok,
      ((reassembled ok).2.2.2.2.2.2.2 l).mpr room,rfl⟩

theorem absent (row : Trial T U B K A D)
    (no : row.phase ≠ .published ∨ row.parts = none ∨ row.capacity = none ∨
      ReleaseBinding.checkJob row.flags row.args row.command row.site row.engine row.journal
        row.provider row.capture = none) :
    assess row = none := by
  cases h : assess row with
  | none => rfl
  | some result =>
    obtain ⟨active,_,ok,_,_,_,present,cap,_⟩ := (assessed row).mp h
    rcases no with off | missing | missing | failed
    · exact (off active).elim
    · rw [missing] at present; contradiction
    · rw [missing] at cap; contradiction
    · rw [failed] at ok; contradiction

def annotate (row : Trial T U B K A D) :=
  (row,assess row,(row.capture.attempts.map ReleaseDebits.attemptCost).sum)

theorem population (rows : List (Trial T U B K A D)) (weight : T → Nat) (j : Nat) :
    (rows.map annotate).map Prod.fst = rows ∧
    (rows.map annotate).length = rows.length ∧
    (rows.map annotate)[j]? = (rows[j]?).map annotate ∧
    ((rows.map annotate).map (fun z => weight z.1.original)).sum =
      (rows.map (fun row => weight row.original)).sum ∧
    ((rows.map annotate).map (fun z => z.2.2)).sum =
      (rows.map (fun row => ReleaseDebits.cpu (Reservation.launches row.capture.attempts))).sum := by
  refine ⟨?_,by rw [List.length_map],by rw [List.getElem?_map],?_,?_⟩
  · rw [List.map_map]
    change rows.map id = rows
    exact List.map_id rows
  · rw [List.map_map]
    rfl
  · simp only [List.map_map,Function.comp_def,annotate,ReleaseDebits.attempts_eq]

end Dispatches

/-! Completeness of the chronological merge on ordered hook occurrences.
The step words record the prior read counts. In particular, repeated digests do not select an occurrence. -/
section Merge
open TranscriptSteps (takeRead takeStep)
open NC4.Sparse (words_bytes)

def Mark.legal : Mark → Bool
  | .commit s w => decide (s = 8 ∧ w < 2^32)
  | .digest s => decide (s = 8)
  | .advance s t => decide (s = 8 ∧ t = 8)
  | .verify _ => true
  | .raw _ _ w | .iter _ w => decide (w = 8)

theorem plan_legal : plan.all Mark.legal = true := by decide +kernel

theorem later_stamp (xs : List Action) {early now : Nat} (lt : early < now)
    (room : now + xs.length < 2^32) :
    ((steps now xs)[1]?).map BitVec.toNat ≠ some early := by
  induction xs generalizing now with
  | nil => simp [steps]
  | cons a xs ih =>
    rw [List.length_cons] at room
    have neq : some (BitVec.ofNat 32 now).toNat ≠ some early := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact fun h => (Nat.ne_of_lt lt) (Option.some.inj h).symm
    have later := ih (now := now+1) (by omega) (by omega)
    cases a with
    | commit | digest | advance => exact neq
    | verify | raw | iter => exact later

theorem action_split (a : Action) (pos : Nat) (room : pos < 2^32)
    (legal : (mark a).legal = true) (rr ss : Words) :
    (a.inc = 1 ∧ a.step pos = [] ∧ (a.read ++ rr).isEmpty = false ∧
      takeRead (a.read ++ rr) = some (a,rr)) ∨
    (a.inc = 0 ∧ a.read = [] ∧ (a.step pos ++ ss).isEmpty = false ∧
      ((a.step pos ++ ss)[1]?).map BitVec.toNat = some pos ∧
      takeStep pos (a.step pos ++ ss) = some (a,ss)) := by
  have stamp : (BitVec.ofNat 32 pos).toNat = pos := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt room]
  cases a with
  | verify row =>
    refine Or.inl ⟨rfl,rfl,rfl,?_⟩
    have len := (FinalizeRead.size row).1
    change ((FinalizeRead.unpack ((row.words ++ rr).take 19)).bind fun x =>
      some (Action.verify x,(row.words ++ rr).drop 19)) = _
    rw [List.take_left' len,List.drop_left' len,(FinalizeRead.unpack_iff _ row).mpr rfl]
   ; rfl
  | raw i c ws =>
    have len : ws.length = 8 := of_decide_eq_true legal
    refine Or.inl ⟨rfl,rfl,rfl,?_⟩
    change some (Action.raw i c ((ws ++ rr).take 8),(ws ++ rr).drop 8) = _
    rw [List.take_left' len,List.drop_left' len]
  | iter i ws =>
    have len : ws.length = 8 := of_decide_eq_true legal
    refine Or.inl ⟨rfl,rfl,rfl,?_⟩
    change some (Action.iter i ((ws ++ rr).take 8),(ws ++ rr).drop 8) = _
    rw [List.take_left' len,List.drop_left' len]
  | commit s data =>
    have h : s.length = 8 ∧ data.length < 2^32 := of_decide_eq_true legal
    refine Or.inr ⟨rfl,rfl,rfl,congrArg some stamp,?_⟩
    have size : (BitVec.ofNat 32 data.length).toNat = data.length := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.2]
    change takeStep pos (0 :: BitVec.ofNat 32 pos :: BitVec.ofNat 32 data.length ::
      ((s ++ data) ++ ss)) = _
    rw [List.append_assoc,takeStep]
    simp only [stamp,beq_self_eq_true,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some,
      List.take_left' h.1,List.drop_left' h.1,size,List.take_left,List.drop_left]
   ; rfl
  | digest s =>
    have len : s.length = 8 := of_decide_eq_true legal
    refine Or.inr ⟨rfl,rfl,rfl,congrArg some stamp,?_⟩
    change takeStep pos (1 :: BitVec.ofNat 32 pos :: 0 :: (s ++ ss)) = _
    rw [takeStep]
    simp only [stamp,beq_self_eq_true,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some,
      List.take_left' len,List.drop_left' len]
   ; rfl
  | advance s v =>
    have h : s.length = 8 ∧ v.length = 8 := of_decide_eq_true legal
    refine Or.inr ⟨rfl,rfl,rfl,congrArg some stamp,?_⟩
    change takeStep pos (2 :: BitVec.ofNat 32 pos :: 8 :: ((s ++ v) ++ ss)) = _
    rw [List.append_assoc,takeStep]
    simp only [stamp,beq_self_eq_true,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some,
      List.take_left' h.1,List.drop_left' h.1,List.take_left' h.2,List.drop_left' h.2]
   ; rfl

theorem parse_actions (xs : List Action) (pos : Nat)
    (legal : (xs.map mark).all Mark.legal = true) (room : pos + xs.length < 2^32) :
    TranscriptSteps.parse xs.length pos (xs.flatMap Action.read) (steps pos xs) = some xs := by
  induction xs generalizing pos with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons] at room
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at legal
    rw [List.length_cons,List.flatMap_cons,steps,TranscriptSteps.parse]
    rcases action_split a pos (by omega) legal.1 (xs.flatMap Action.read)
        (steps (pos+a.inc) xs) with ⟨inc,empty,ne,read⟩ | ⟨inc,empty,ne,stamp,step⟩
    · rw [inc]
      have later := later_stamp xs (early := pos) (now := pos+1) (by omega) (by omega)
      simp only [ne,Bool.false_and,empty,List.nil_append,beq_iff_eq,later,
        Bool.false_eq_true,↓reduceIte,read,Option.bind_eq_bind,Option.bind_some,
        ih (pos+1) legal.2 (by omega)]
     ; rfl
    · rw [inc,Nat.add_zero] at ne stamp step ⊢
      simp only [ne,Bool.and_false,empty,List.nil_append,stamp,beq_self_eq_true,
        Bool.false_eq_true,↓reduceIte,step,Option.bind_eq_bind,Option.bind_some,
        ih pos legal.2 (by omega)]
     ; rfl

/-- Local semantic checks and faithful serialization suffice for scan.
No input bound on reader, step bytes, action count or full width.
The converse is useful for locating the first unsupported observation. -/
theorem scan_exact {w t : Words} {rs ss : ByteArray} :
    scan d w rs ss = some (as,t) ↔
      as.map mark = plan ∧ bytes rs = bytesOf (as.flatMap Action.read) ∧
      bytes ss = bytesOf (steps 0 as) ∧ run d w 0 [] as = some t ∧
      ∃ es mem, ArchiveReader.decode rs = some (es,mem) ∧
        roots d w (es ++ [mem]) = true := by
  constructor
  · intro ok
    obtain ⟨es,mem,_,_,dec,_,_,_,ro,ord,rb,sb,run0⟩ := scan_iff.mp ok
    exact ⟨ord,rb,sb,run0,es,mem,dec,ro⟩
  · rintro ⟨ord,rb,sb,run0,es,mem,dec,ro⟩
    have legal : (as.map mark).all Mark.legal = true := by rw [ord,plan_legal]
    have parsed := parse_actions as 0 legal (by rw [(accounting ord).1]; decide)
    have len := congrArg List.length ord
    rw [List.length_map] at len
    rw [len] at parsed
    exact scan_iff.mpr ⟨es,mem,as.flatMap Action.read,steps 0 as,dec,
      by rw [rb,words_bytes],by rw [sb,words_bytes],parsed,ro,ord,rb,sb,run0⟩

end Merge

/-- Exhaustive residual on the right of job_reduction. In particular
there is no inferred transport of steps from the NC4 stream. The byte
equations may be instantiated with the unaltered hook actions of a run.
The GKR decoder's fixed size test follows from the hook schedule. Its
remaining row and value comparisons are still real tests. -/
theorem traces_exact :
    traces r d ph q = some x ↔
      x.cert.report = r ∧ x.phases = ph ∧
      x.cert.actions.map mark = plan ∧
      bytes q.reader = bytesOf (x.cert.actions.flatMap Action.read) ∧
      bytes q.steps = bytesOf (steps 0 x.cert.actions) ∧
      run d r.a.stream 0 [] x.cert.actions = some x.cert.last ∧
      (∃ es mem, ArchiveReader.decode q.reader = some (es,mem) ∧
        roots d r.a.stream (es ++ [mem]) = true) ∧
      (∃ next others mem site,
        GkrReads.Archive.decode (bytes q.reader) = some (next,others,mem) ∧
        GkrOrigin.enter 0 r.tr.retained = some site ∧
        GkrReads.audit site.header site.batch r.a.stream next others mem (bytes q.reader) = true) ∧
      Continuation.check r.tr.retained ph (bytes q.reader) = true ∧
      Draws.inspect r.tr.retained (bytes q.reader) = some x.cert.draws ∧
      GkrDigestSteps.inspect r (bytes q.reader) (bytes q.steps) = some x.calls := by
  simp only [traces,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨⟨xs,last⟩,log,⟨next,others,mem⟩,read,site,entry,⟨audit,whir⟩,
      draws,shift,calls,test,eq⟩
    change some (TerminalChecks.Result.mk ⟨r,draws,xs,last⟩ calls ph) = some x at eq
    cases Option.some.inj eq
    obtain ⟨ord,rb,sb,trans,decoder⟩ := scan_exact.mp log
    exact ⟨rfl,rfl,ord,rb,sb,trans,decoder,⟨next,others,mem,site,read,entry,audit⟩,
      whir,shift,test⟩
  · rintro ⟨er,ep,ord,rb,sb,trans,decoder,⟨next,others,mem,site,read,entry,audit⟩,
      whir,shift,test⟩
    subst r ph
    exact ⟨(x.cert.actions,x.cert.last),scan_exact.mpr ⟨ord,rb,sb,trans,decoder⟩,
      (next,others,mem),read,site,entry,⟨audit,whir⟩,x.cert.draws,shift,x.calls,test,rfl⟩

/-- A fresh log cannot make up for a missing producer/registration link.
No equality of hashes is used to conclude identity of submissions. -/
theorem no_splice {q' : Four} {p' : ExportArgs} {W' : Type} {i' : Selection W'}
    {receipt' meter' : Buf} {x' : Result}
    (left : inspect p i wire receipt meter q = some x)
    (right : inspect p' i' wire receipt' meter' q' = some x') :
    q.words = q'.words ∧ q.reply = q'.reply ∧ receipt = receipt' ∧ meter = meter' ∧
    x.cert.report = x'.cert.report := by
  have a := checked left
  have b := checked right
  obtain ⟨eq,report⟩ := ReleaseBinding.unique_files (ReleaseStream.validate_iff.mp a.valid).1
    (ReleaseStream.validate_iff.mp b.valid).1
  have o : q.reply.take 64 = q'.reply.take 64 := congrArg ReleaseStream.Files.registers eq
  have t : q.reply.drop 64 = q'.reply.drop 64 := congrArg ReleaseStream.Files.counts eq
  refine ⟨congrArg ReleaseStream.Files.full eq,?_,congrArg ReleaseStream.Files.carrier eq,
    a.tag.symm.trans (t.trans b.tag),report⟩
  calc
    q.reply = q.reply.take 64 ++ q.reply.drop 64 := (List.take_append_drop _ _).symm
    _ = q'.reply.take 64 ++ q'.reply.drop 64 := by rw [o,t]
    _ = q'.reply := List.take_append_drop _ _

/-!
Scope of the result

* job_reduction, registered_occurrences and traces_exact are the production
  interface. They use one selected guest, journal, admitted wire and ticket.
  inventory_iff describes exactly when a driver/export discrepancy blocks
  the singleton specialization. It gives no success to an unregistered job.
* scan_exact, accounting and recorder concern ordered terminal verifier hooks.
  Widths.captureOK checks a separate prover log. Neither reconstructs any
  unobserved search, abort, provider transaction or deployment.
* Trial is an annotation of the supplied population. Its caller still has
  to supply complete trials, original multiplicities, authentic transport,
  truthful hook/driver/dispatch refinements, and the independent index and
  receipt evidence. A missing terminal file has no positive verdict.
* The private fixed-batch F9PC attachment, opening authenticity and the
  work-gate probability analysis are separate obligations. No analytic
  bound, hash model or computational assumption is strengthened here.
-/

#print axioms recover_pair
#print axioms extent
#print axioms inventory_iff
#print axioms job_pair
#print axioms generated
#print axioms plan_shape
#print axioms plan_words
#print axioms counts_of_map
#print axioms reads_of_map
#print axioms shaped
#print axioms accounting
#print axioms recorder
#print axioms request_full
#print axioms climb_full
#print axioms leaf_full
#print axioms unified_scan
#print axioms delegated_scan
#print axioms unified_width
#print axioms delegated_width
#print axioms stream_width
#print axioms run_split
#print axioms work_at
#print axioms scan_iff
#print axioms scan_size
#print axioms old_run
#print axioms old_scan
#print axioms matches_iff
#print axioms inspect_iff
#print axioms trace_evidence
#print axioms checked
#print axioms aligned
#print axioms supported
#print axioms direct
#print axioms reassembled
#print axioms compatible
#print axioms other_size
#print axioms missing
#print axioms historical
#print axioms job_reduction
#print axioms interrupted
#print axioms pieces
#print axioms single_words
#print axioms cuts
#print axioms lookup_sources
#print axioms piece_before
#print axioms memory_source
#print axioms registered_occurrences
#print axioms assessed
#print axioms absent
#print axioms population
#print axioms plan_legal
#print axioms later_stamp
#print axioms action_split
#print axioms parse_actions
#print axioms scan_exact
#print axioms traces_exact
#print axioms no_splice

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalCoverage
