import NativeWorkReducedCapture
import NativeWorkWorkerRecords
import NativeWorkTranscriptSteps
import NativeWorkTranscriptCertificate
import NativeWorkWidths
import NativeWorkCounters
import NativeWorkSchedule
import NativeWorkAppDenseCaller
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseSerialMass
import NativeWorkFirstExternal
import NativeUnifiedLayout
import NativeBlakeSource
import NativeLaterProfile

/-!
FF09 v33, 7051d5d1567035cbf4e3880b0fe091664a27adcb.
F9PC-1 in parent_capture_test.patch. The five private limits bound
storage. Counts below are natural numbers before narrowing or allocation.

Source map
* prover_pipeline/src/lib.rs, work_history.rs, work_dispatch.rs, work_schedule.rs
* transcript/src/pow.rs and pow/audit/{packets,reader,owners}.rs
* execution_prover/src/prover/baby_bear/{ownership,proof_artifacts}.rs
* full_statement_verifier/src/{program_proof,unified_circuit_statement}.rs
* verifier/src/generated/{unified_reduced_machine,blake2_with_extended_control,
  common_native140} and verifier_common/src/whir/mod.rs

The obstruction uses the deterministic two-worker caller with arbitrary
policy. The extreme tables are model inputs. They give neither a fixed-hash
claim nor an estimate of the frequency of a history.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedLimits

open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf)
open V33.Guest (Buf)
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.WorkStops
open CPU.Bridge.Sequence
open Observed (Observation)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open DenseDispatch (Input Oracle key)
open DenseDriver (Exposure Signal)
open DenseRank (cap)
open DenseMinimum (addr sentinel endIndex)
open DenseCaller (Policy Segment)
open DenseLaneBounds (atLane)
open DenseWorkers (Pool Lane)
attribute [local irreducible] Blake.hashes Statement.hash DenseCaller.execute
  DenseDispatch.concrete NativeMemoryTrials.space

def GiB : Nat := 2^30

def issue : Observation → Nat
  | .work (.probe ..) => 1
  | _ => 0

def complete : Observation → Nat
  | .work (.complete _) => 1
  | _ => 0

def control : Observation → Nat
  | .work (.poll ..) | .work (.publish ..) => 1
  | _ => 0

def marker : Observation → Nat
  | .start _ | .event _ => 1
  | _ => 0

def digest : Observation → Nat
  | .digest .. => 1
  | _ => 0

def passing : Observation → Nat
  | .work (.probe _ p) => p.passed.toNat
  | _ => 0

def total {α : Type} (g : α → Nat) (xs : List α) := (xs.map g).sum

private theorem total_nil {α : Type} (g : α → Nat) : total g [] = 0 := rfl

theorem total_cons {α : Type} (g : α → Nat) (x : α) (xs : List α) :
    total g (x::xs) = g x + total g xs := by
  simp only [total,List.map_cons,List.sum_cons]

theorem total_append {α : Type} (g : α → Nat) (xs ys : List α) :
    total g (xs ++ ys) = total g xs + total g ys := by
  simp only [total,List.map_append,List.sum_append]

private theorem byteCount (ws : Words) : (bytesOf ws).length = 4*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

def obsBytes (os : List Observation) :=
  28 * total issue os + 12 * total complete os + 28 * total control os +
    8 * total marker os + 40 * total digest os

private theorem single (o : Observation) (h : ObservationWire.fits o = true) :
    (ObservationWire.frame o).length =
      28 * issue o + 12 * complete o + 28 * control o + 8 * marker o + 40 * digest o ∧
    issue o + complete o + control o + marker o + digest o = 1 ∧ passing o ≤ issue o := by
  rw [ObservationWire.frame,byteCount]
  cases o with
  | work op =>
    cases op with
    | probe i p =>
      change 4*7 = 28*1+12*0+28*0+8*0+40*0 ∧ 1+0+0+0+0 = 1 ∧ p.passed.toNat ≤ 1
      cases p.passed <;> decide
    | poll | publish | complete =>
      simp [ObservationWire.words,issue,complete,control,marker,digest,passing]
  | digest i ws =>
    simp only [ObservationWire.fits,decide_eq_true_eq] at h
    simp [ObservationWire.words,issue,complete,control,marker,digest,passing,h.2]
  | start | event => simp [ObservationWire.words,issue,complete,control,marker,digest,passing]

theorem physical {os : List Observation} (fit : os.all ObservationWire.fits = true) :
    (ObservationWire.wire os).length = obsBytes os ∧
    os.length = total issue os + total complete os + total control os +
      total marker os + total digest os ∧ total passing os ≤ total issue os := by
  induction os with
  | nil => simp [ObservationWire.wire,obsBytes,total]
  | cons o os ih =>
    rw [List.all_cons,Bool.and_eq_true] at fit
    obtain ⟨a,b,c⟩ := single o fit.1
    obtain ⟨d,e,g⟩ := ih fit.2
    change (ObservationWire.frame o ++ ObservationWire.wire os).length = _ ∧ _
    unfold obsBytes at d ⊢
    simp only [List.length_append,List.length_cons,total_cons]
    omega

/-! Exact conservation in the generative worker. A live ticket contributes
one issue and zero completions until it is popped. -/

section Caller

variable {c : Input} {H : Oracle} {s u : Pool} {sid t last : Nat}
  {ns : List Signal} {os : List Observation} {es : List Exposure}

private theorem one_step (H : Oracle) {cmd : DenseDispatch.Command} {v : DenseDispatch.Plan}
    (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    issue (.work (v.action.run H).op) =
        ((DenseDriver.worker ⟨t,sid,.live c s⟩ c v).see H).length ∧
    complete (.work (v.action.run H).op) + (v.action.run H).pool.pending.length =
        issue (.work (v.action.run H).op) + s.pending.length ∧
    issue (.work (v.action.run H).op) + complete (.work (v.action.run H).op) ≤ 1 := by
  cases cmd with
  | issue w =>
    obtain ⟨x,_,_,_,rfl⟩ := DenseDispatch.issue step
    change 1 = 1 ∧ 0 + (s.pending.length + 1) = 1 + s.pending.length ∧ 1+0 ≤ 1
    omega
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨x,_,_,_,out⟩ := step
    cases out
    exact ⟨rfl,rfl,show 0+0 ≤ 1 by decide⟩
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨x,_,_,_,_,_,out⟩ := step
    cases out
    exact ⟨rfl,rfl,show 0+0 ≤ 1 by decide⟩
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨p,ys⟩,pop,x,_,_,_,out⟩ := step
    cases out
    have len := (Observed.pop_perm pop).length_eq
    rw [List.length_cons] at len
    change 0 = 0 ∧ 1 + ys.length = 0 + s.pending.length ∧ 0+1 ≤ 1
    omega

theorem segment_counts (path : Segment H c sid t s ns os es last u) :
    total issue os = es.length ∧ total complete os = es.length + s.pending.length ∧
    2 * es.length + s.pending.length ≤ os.length := by
  induction path with
  | done stop =>
    simp only [DenseDriver.close,Bool.and_eq_true,List.isEmpty_iff] at stop
    simp [total,stop.1.1]
  | more step _ ih =>
    obtain ⟨one,bal,small⟩ := one_step H step
    simp only [total_cons,List.length_append,List.length_cons]
    omega

/-- Exact issue and completion counts for a whole parallel launch and
its additional full digest, including finalization at the sentinel. -/
theorem caller_exact (H : Oracle) (policy : Policy) (wide : 16 < c.bits)
    (bits : c.bits ≤ 32) (start id : Nat) :
    let z := DenseCaller.execute H c start id policy
    ∃ counts es best, DenseLaneBounds.Slice H c best counts es ∧
      z.reads = es ++ [.full (key c best) (H (key c best))] ∧
      total issue z.records = counts.sum ∧ total complete z.records = counts.sum ∧
      2*counts.sum + 3 ≤ z.records.length ∧
      z.reason = if DenseSerial.passes H c best then .stopped else .rejected := by
  dsimp only
  obtain ⟨notices,records,reads,finish,pool,path,eq⟩ :=
    DenseCaller.all_tables H policy wide bits start id
  have bill := DenseLaneBounds.from_segment wide path
  obtain ⟨p,q,r⟩ := segment_counts path
  change total complete records = reads.length + 0 at q
  change 2*reads.length + 0 ≤ records.length at r
  refine ⟨_,_,_,bill,?_⟩
  rw [eq,← bill.account.count]
  simp only [DenseCaller.before,DenseCaller.terminal,DenseSerial.passes]
  by_cases ps : HashRead.passes (H (key c pool.best) 0) c.bits = true <;>
    simp [ps,total_append,total_cons,issue,complete,p,q,total_nil] <;> omega

/-- An exact finite extreme, independent of the address seed and the
arbitration rule. Only the last eligible nonce can pass, or none can.
This specifies abstract word responses, never a concrete hash. -/
def lastN := endIndex - 1

def extreme (c : Input) (success : Bool) : Oracle :=
  fun xs _ => if success = true ∧ xs = key c lastN then 0 else 0xffffffff

theorem parallel_space :
    endIndex = 18446744073709420544 ∧ lastN < endIndex ∧
    endIndex < NativeWorkSchedule.limit ∧ lastN < sentinel := by
  decide +kernel

private theorem extreme_early (b : Bool) (bits : c.bits = 19)
    {n : Nat} (lt : n < lastN) :
    DenseSerial.passes (extreme c b) c n = false := by
  have small := parallel_space.2.1.trans parallel_space.2.2.1
  have diff : key c n ≠ key c lastN := fun eq =>
    (Nat.ne_of_lt lt) ((DenseSerial.Mass.key_iff (c := c) (d := c) (lt.trans small) small).mp eq).2
  have bad : ¬(b = true ∧ key c n = key c lastN) := fun h => diff h.2
  simp only [DenseSerial.passes,extreme,ite_eq_right bad,bits]; decide +kernel

private theorem extreme_end (bits : c.bits = 19) :
    DenseSerial.passes (extreme c true) c lastN = true ∧
    ∀ n, DenseSerial.passes (extreme c false) c n = false := by
  constructor
  · simp [DenseSerial.passes,extreme,bits]; decide +kernel
  · intro n
    simp only [DenseSerial.passes,extreme,bits,Bool.false_eq_true,false_and,↓reduceIte]; decide +kernel

theorem peak (bits : c.bits = 19) {b : Bool} {best : Nat} {counts : List Nat}
    (bill : DenseLaneBounds.Slice (extreme c b) c best counts es) :
    counts.sum = endIndex ∧ best = (if b then lastN else sentinel) ∧
      DenseSerial.passes (extreme c b) c best = b := by
  have prior : lastN ≤ best := by
    by_contra! lt
    rcases bill.best.best_ok with eq | ⟨_,_,yes⟩
    · have h := parallel_space.2.2.2
      omega
    · rw [extreme_early b bits lt] at yes
      contradiction
  have full : ∀ i < 2, atLane counts i = DenseRank.cap := by
    intro i lane
    have room : DenseRank.cap-1 < DenseRank.cap := by rw [DenseRank.constants.1]; decide
    have small := DenseMinimum.bound lane room
    have le : addr i (DenseRank.cap-1) ≤ best := by unfold lastN at prior; omega
    have lower := DenseLaneBounds.lower bill.wide bill.account bill.best lane room le
    have upper := DenseLaneBounds.full_upper (n := DenseRank.cap) bill lane (Or.inl rfl)
    omega
  refine ⟨by rw [DenseLaneBounds.total_two bill.len,full 0 (by decide),
    full 1 (by decide),endIndex,two_mul],?_⟩
  cases b with
  | false =>
    have all := (extreme_end bits).2 best
    rcases bill.best.best_ok with eq | ⟨_,_,yes⟩
    · exact ⟨eq,all⟩
    · rw [all] at yes
      contradiction
  | true =>
    have pass := (extreme_end bits).1
    have le : best ≤ lastN := by
      by_contra! lt
      rw [(bill.best.smaller lastN parallel_space.2.1 lt).2] at pass
      contradiction
    have eq := Nat.le_antisymm le prior
    exact ⟨eq,by rw [eq]; exact pass⟩

def firstInput (a : DenseFirstExternal.Commitment) : Input := ⟨a.seed,19⟩

def firstRun (a : DenseFirstExternal.Commitment) (b : Bool) (p : Policy) :=
  DenseCaller.execute (extreme (firstInput a) b) (firstInput a) 0 0 p

theorem first_memory (a : DenseFirstExternal.Commitment) (b : Bool) (p : Policy) :
    let z := firstRun a b p
    total issue z.records = endIndex ∧ total complete z.records = endIndex ∧
    z.reads.length = endIndex+1 ∧ 2*endIndex+3 ≤ z.records.length ∧
    z.reason = (if b then .stopped else .rejected) := by
  let c := firstInput a
  have bits : c.bits = 19 := rfl
  obtain ⟨counts,reads,w,bill,eq,issues,done,len,stop⟩ :=
    caller_exact (c := c) (extreme c b) p (by rw [bits]; decide) (by rw [bits]; decide) 0 0
  obtain ⟨n,_,yes⟩ := peak bits bill
  rw [n] at issues done len
  rw [yes] at stop
  refine ⟨issues,done,?_,len,stop⟩
  change (DenseCaller.execute (extreme c b) c 0 0 p).reads.length = _
  rw [eq,List.length_append,List.length_singleton,bill.account.count,n]

/-- Minimum live enum payload on a 64-bit target is the usize and eight
u32 words of Digest. No exact ABI or allocation growth rule is assumed. -/
def ram := 26 * GiB
def disk := 80 * GiB

theorem obstruction (a : DenseFirstExternal.Commitment) (b : Bool) (p : Policy) :
    let z := firstRun a b p
    ram < 40 * z.records.length ∧ disk < obsBytes z.records ∧
    18446744073709420545 = z.reads.length := by
  obtain ⟨probe,done,reads,len,_⟩ := first_memory a b p
  have n := parallel_space.1
  dsimp only
  unfold obsBytes ram disk GiB
  omega

end Caller

/-! Rust counter projections. A width is a bucket, never a filter on
the success of the winner. The extras in Linked are ordered, with
multiplicity. In particular a covered recheck adds a check but no probe. -/
section Counters
open Ledger.NativeWorkSchedule
open Ledger.NativeWorkSchedule.Counters (Width Event Predicate Counts otherPasses tally work
  zero add Linked reconcile checked_counts selected)

def issuedAt (w : Width) : Event → Nat
  | .search r => if r.bits = w then r.prefixes.sum else 0
  | .verification .. => 0

def jobsAt (w : Width) : Event → Nat
  | .search r => if r.bits = w then 1 else 0
  | .verification .. => 0

def surplusAt (wins : Predicate) (w : Width) : Event → Nat
  | .search r => if r.bits = w then (otherPasses wins r).length else 0
  | .verification .. => 0

private theorem quantities (wins : Predicate) (w : Width) (es : List Event) :
    tally (work wins w) es =
      ⟨total (issuedAt w) es,total (surplusAt wins w) es + total (jobsAt w) es,
        total (jobsAt w) es⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [tally,ih,total_cons]
    cases e with
    | verification => simp [work,zero,add,issuedAt,surplusAt,jobsAt]
    | search r =>
      by_cases hit : r.bits = w <;>
        simp [work,zero,add,issuedAt,surplusAt,jobsAt,hit,length_candidates]; omega

theorem snapshots {wins : Predicate} {es : List Event} {extra : List Width}
    {lo hi : Width → Counts} (linked : Linked wins es extra)
    (ok : reconcile lo hi es = true) (w : Width) :
    (hi w).tested = (lo w).tested + total (issuedAt w) es ∧
    (hi w).passing = (lo w).passing + total (jobsAt w) es + total (surplusAt wins w) es ∧
    (hi w).checks = (lo w).checks + total (jobsAt w) es + extra.count w := by
  rw [(checked_counts linked).mp ok w,quantities]
  simp only [add]
  omega

theorem losing_work {r : Ledger.NativeWorkSchedule.Counters.Report} {xs : List Nat} {wins : Predicate}
    (order : xs.Perm (candidates r.prefixes))
    (ok : NativeWorkSchedule.Recorded (wins r.seed r.bits) r.prefixes r.passes)
    (won : r.winner ∈ r.passes.filterMap id) :
    (xs.erase r.winner).length + 1 = r.prefixes.sum ∧
    (xs ++ [r.winner]).length = r.prefixes.sum + 1 ∧
    (otherPasses wins r).length + 1 = (r.passes.filterMap id).length := by
  have member := won
  rw [(recorded_exact ok).2] at member
  have win := order.mem_iff.mpr (List.mem_filter.mp member).1
  have h := discarded order win
  exact ⟨h.1,h.2.2,(selected ok won).2.1⟩

end Counters

/-! Byte balances of the actual F9PC parent and the separate observation
stream. The eight field tags/indices/lengths cost 24 words per program.
The other 23 words include the length, header, EOF and four global fields.
A program's owner is billed separately from its dispatch copies. -/

def dispatchWords (p : Program) :=
  p.image.length + p.text.length + p.nd.length + p.caps.length + p.regs.length
def ownerWords (p : Program) := p.owner.length
def auxiliary (p : Program) := 24 + p.metadata.length + p.frame.length
def launchWords (ws : Words) := 3 + ws.length

def fixedWords (f : File) :=
  23 + total auxiliary f.programs + total launchWords f.launches +
  f.starts.length + f.events.length + f.producer.length + f.cuts.length

def parentWords (f : File) :=
  fixedWords f + total dispatchWords f.programs + total ownerWords f.programs

private theorem field_length (tag : Word) (i : Nat) (x y : Words) :
    (field tag i x y).length = 3 + x.length + y.length := by
  simp only [field,List.length_cons,List.length_append]
  omega

private theorem programs_length (ps : List Program) (i : Nat) (tail : Words) :
    (series Program.put i ps tail).length = total auxiliary ps +
      total dispatchWords ps + total ownerWords ps + tail.length := by
  induction ps generalizing i with
  | nil => simp [series,total]
  | cons p ps ih =>
    simp only [series,Program.put,field_length,total_cons,ih]
    unfold auxiliary dispatchWords ownerWords
    omega

private theorem launches_length (ls : List Words) (i : Nat) (tail : Words) :
    (series (field 20) i ls tail).length = total launchWords ls + tail.length := by
  induction ls generalizing i with
  | nil => simp [series,total]
  | cons l ls ih =>
    rw [series,field_length,ih,total_cons]
    unfold launchWords
    omega

theorem parent_size {raw : Buf} {f : File} (ok : load raw = some f) :
    raw.length = 4 * parentWords f := by
  obtain ⟨frame,eq,_⟩ := loaded ok
  have size := congrArg List.length eq
  rw [List.length_append,List.length_take,Nat.min_eq_left frame.1,byteCount] at size
  simp only [File.body,List.length_cons,programs_length,launches_length,
    field_length,List.length_nil] at size
  unfold parentWords fixedWords
  omega

private theorem events_length {es : List Observed.Event} (fit : es.all EventWire.fits = true) :
    (EventWire.stream es).length = total EventWire.width es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at fit
    change (EventWire.record e ++ EventWire.stream es).length = _
    rw [List.length_append,EventWire.record_width fit.1,ih fit.2,total_cons]

theorem worker_files {f : File} {ob : Buf} {t : Observed.Capture}
    (ok : WorkerRecords.read f.archive.starts f.archive.events ob = some t) :
    f.starts.length = 13*t.starts.length ∧
    f.events.length = total EventWire.width t.events ∧
    ob.length = obsBytes t.obs ∧
    t.obs.length = total issue t.obs + total complete t.obs + total control t.obs +
      total marker t.obs + total digest t.obs ∧ total passing t.obs ≤ total issue t.obs := by
  obtain ⟨inv,events,obs⟩ := WorkerRecords.read_iff.mp ok
  have a := StartWire.decoded_length (StartWire.decode_iff.mpr (StartWire.inventory_iff.mp inv).1)
  obtain ⟨fit,eq⟩ := EventWire.encode_iff.mp events
  have b := congrArg List.length eq
  change (bytesOf f.starts).length = _ at a
  change (bytesOf (EventWire.stream t.events)).length = (bytesOf f.events).length at b
  rw [byteCount] at a
  rw [byteCount,byteCount,events_length fit] at b
  obtain ⟨width,rfl⟩ := ObservationWire.encode_iff.mp obs
  exact ⟨by omega,by omega,physical width⟩


section Scan
open Observed (Flat Job Hint Frame Capture Op)
open SuffixProjection (before terminal)
open VerifierSuffix (Work)

def demand : Observed.Event → Nat
  | .search _ _ ns _ _ => ns.sum
  | .verification .. => 0

/-- Search reports and their own checks are distinct events. Rechecks
have one marker and one digest, with no corresponding search start. -/
def balanced (t : Capture) : Prop :=
  total issue t.obs = total demand t.events ∧
  total complete t.obs = total demand t.events ∧
  total marker t.obs = t.starts.length + t.events.length ∧
  total digest t.obs + t.starts.length = t.events.length

private theorem join_balance {x y : Capture} (a : balanced x) (b : balanced y) :
    balanced (x.add y) := by
  unfold balanced at *
  simp only [Capture.add,total_append,List.length_append]
  omega

private theorem op_counts (os : List Op) (n : Nat) :
    total issue (os.map Observation.work) = (Observed.packets os).length ∧
    (Observed.issues n os).length = (Observed.packets os).length ∧
    total complete (os.map Observation.work) = (Observed.completions os).length ∧
    total marker (os.map Observation.work) = 0 ∧ total digest (os.map Observation.work) = 0 := by
  induction os generalizing n with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons o os ih =>
    have h := ih (n+1)
    unfold Observed.completions at h ⊢
    cases o <;> simp only [List.map_cons,total_cons,Observed.issues,Observed.packets,
      List.length_cons,List.filterMap_cons,issue,complete,marker,digest] <;> omega

variable {J : Type} {det : Bool} {hs : List (Hint J)} {prev : List (Job J)}
  {b e : Nat} {t : Capture} {fs : List (Frame J)}

theorem prefix_balance (flat : Flat det hs prev b e t fs) : balanced t := by
  induction flat with
  | stop => exact ⟨rfl,rfl,rfl,rfl⟩
  | @again _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine join_balance ?_ ih
    exact ⟨rfl,rfl,rfl,rfl⟩
  | @search _ prev b e _ _ os _ j _ order done _ ih =>
    have count := (Observed.checked_report done).1.order.length_eq
    rw [List.length_map,NativeWorkSchedule.length_candidates] at count
    have ticket := order.tickets.2.length_eq
    obtain ⟨a,c,d,m,g⟩ := op_counts os (b+1)
    refine join_balance ?_ ih
    simp only [balanced,Job.block,Job.report,total_append,total_cons,issue,complete,
      marker,digest,demand,List.length_cons,List.length_nil,a,d,m,g,total_nil]
    simp [count,ticket,c]

private theorem tail_balance (j : Nat) (rs : List Work) :
    balanced (terminal j rs) := by
  induction rs generalizing j with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    have h := ih (j+1)
    simp only [balanced,terminal,SuffixProjection.pairs,List.map_cons,List.length_cons,List.length_nil,
      total_cons,demand,SuffixProjection.event,issue,complete,marker,digest] at h ⊢
    omega

/-- Allow additional earlier rechecks. Count every verification digest
and every occurrence of a repeated search. -/
theorem with_rechecks {st ev ob : Buf} {rs suffix : ByteArray}
    {w : VerifierSuffix.Window} {es : List VerifierReads.Entry} {m : VerifierReads.Entry}
    (rd : WorkerRecords.read st ev ob = some t)
    (tail : SuffixProjection.checkCapture t rs suffix = some (w,es,m))
    (flat : Flat det hs [] 0 0 (before t) fs) :
    balanced t ∧
    t.obs.length = 2*total demand t.events + total control t.obs +
      2*t.starts.length + 2*total digest t.obs ∧
    ob.length = 40*total demand t.events + 28*total control t.obs +
      16*t.starts.length + 48*total digest t.obs := by
  have bal : balanced t := by
    rw [(SuffixProjection.split_capture tail).1]
    exact join_balance (prefix_balance flat) (tail_balance _ _)
  obtain ⟨fit,wire⟩ := ObservationWire.encode_iff.mp (WorkerRecords.read_iff.mp rd).2.2
  obtain ⟨sz,len,_⟩ := physical fit
  refine ⟨bal,?_⟩
  rw [wire,sz]
  unfold balanced at bal
  unfold obsBytes
  omega

/-- Combined is the existing consecutive-job certificate. The result
on its suffix is specific to that check. It does not restrict physical
captures with additional interleavings or earlier replays. -/
theorem whole [DecidableEq J] {release : Bool} {buf : Buf} {files : ReleaseStream.Files}
    {rs ss st suffix ev ob : ByteArray} {z : CursorEvidence.Recording}
    (ok : WorkerRecords.combined release buf files rs ss st suffix ev ob det hs =
      some (z,t,fs)) :
    balanced t ∧ t.events.length = 2*t.starts.length + 68 ∧
    total issue t.obs = total demand t.events ∧
    t.obs.length = 2*total demand t.events + total control t.obs + 4*t.starts.length + 136 ∧
    (ArchiveReader.bytes ob).length =
      40*total demand t.events + 28*total control t.obs + 64*t.starts.length + 3264 := by
  obtain ⟨cert,read,attach,v⟩ := WorkerRecords.combined_iff.mp ok
  obtain ⟨tail,_⟩ := (SuffixProjection.attach_iff cert).mp attach
  have flat : Flat det hs [] 0 0 (before t) fs := by
    unfold Observed.validate at v
    split at v
    · exact Observed.flat (Option.filter_eq_some_iff.mp v).1
    · contradiction
  obtain ⟨bal,len,sz⟩ := with_rechecks read tail flat
  have evs : t.events.length = 2*t.starts.length + 68 := by
    rw [← (SuffixProjection.projected tail).1,← (SuffixProjection.split_capture tail).2.1,
      (WorkerRecords.complete ok).2.2.2.1]
  refine ⟨bal,evs,bal.1,?_⟩
  unfold balanced at bal
  omega

end Scan


/-! Independent terminal preflight. One final verifier, not a reader
for every prover. reader.rs records a Verify before its assertion, Raw
per generated eight-word batch and Next per iterator pull. Step words
include tag, prior-read cursor, payload length and eight seed words.
The ledger below projects source loops, without looking at a winning
artifact. Match it to real actions separately, since shaped alone does
not specify commit payload lengths. -/

open TranscriptSteps (Action)

def stepWords (a : Action) : Nat := (a.step 0).length
def readWords (a : Action) : Nat := a.read.length

private theorem step_width (n : Nat) (a : Action) :
    (a.step n).length = stepWords a := by
  cases a <;> rfl

theorem step_account (as : List Action) (n : Nat) :
    (TranscriptSteps.steps n as).length = total stepWords as := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih =>
    rw [TranscriptSteps.steps,List.length_append,step_width,ih,total_cons]

theorem read_account (as : List Action) :
    (as.flatMap Action.read).length = total readWords as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,ih,total_cons]; rfl

structure TerminalBill where
  commits : Nat
  digests : Nat
  advances : Nat
  payload : Nat
  verifies : Nat
  batches : Nat
  deriving DecidableEq

/-- R sumcheck digests, D dimension layers, N main layers. 24 words
are committed per sumcheck including the reconstructed coefficient.
WHIR commits 18 per fold, five cap/value pairs, then the monomials.
Packed counts the additional raw batches for packed coordinates and
causes one extra fresh advance when present.
The first draw size 136 is firstRows[17], checked in NativeBlakeSource. -/
def projectBill (r d n evals perDim mains packed first : Nat) (s : Whir.Later.Scheme) :
    TerminalBill :=
  let folds := s.skip + 4*s.phases.length
  let draws := first + total Whir.Later.Phase.draws s.phases
  ⟨r+1+d+n+folds+11, r, 5 + (if packed = 0 then 0 else 1),
   24*r+evals+d*perDim+mains+18*folds+5*(128+6)+6*s.monomials,
   2+folds+5+6, 2+4+2*d+n+packed+1+folds+5+5+draws/8⟩

def unifBill := projectBill Gkr.Source.requests Gkr.schedule.length Gkr.stages.length
  evalWords 120 (Gkr.totalEvals Gkr.stages) 0 Whir.cfg.drawWords Whir.Later.unified
def blakeBill := projectBill Delegation.calls Delegation.reductions.length Delegation.mains.length
  Delegation.evalWords 72 (Gkr.totalEvals Delegation.mains) 2 136 Whir.Later.blake

def TerminalBill.steps (x : TerminalBill) :=
  11*(x.commits+x.digests)+19*x.advances+x.payload

theorem terminal_components :
    unifBill = ⟨423,366,5,14704,34,123⟩ ∧ blakeBill = ⟨400,344,6,21922,33,116⟩ := by
  decide +kernel

/-- Memory iterates once for the discarded word, then 6*6+6 times.
The last nonce verification belongs to the suffix as well. -/
def nextCount := 1+6*6+6
def verifies := unifBill.verifies + blakeBill.verifies + 1
def batches := unifBill.batches + blakeBill.batches
def readLimit := verifies + batches + nextCount
def stepLimit := unifBill.steps + blakeBill.steps
def readerWire := 20*verifies + 11*batches + 10*nextCount

theorem terminal_limits :
    verifies = 68 ∧ batches = 239 ∧ nextCount = 43 ∧
    readLimit = 350 ∧ readerWire = 4419 ∧
    unifBill.steps = 23478 ∧ blakeBill.steps = 30220 ∧ stepLimit = 53698 ∧
    4*readerWire = 17676 ∧ 4*stepLimit = 214792 := by
  unfold readLimit readerWire verifies batches stepLimit
  rw [terminal_components.1,terminal_components.2]
  decide +kernel

theorem actual_terminal {release : Bool} {buf : Buf} {files : ReleaseStream.Files}
    {rs ss : ByteArray} {c : TranscriptCertificate.Certificate}
    (ok : TranscriptCertificate.validate release buf files rs ss = some c) :
    total Action.inc c.actions = readLimit ∧
    (ArchiveReader.bytes rs).length = 4 * total readWords c.actions ∧
    (ArchiveReader.bytes ss).length = 4 * total stepWords c.actions ∧
    ((ArchiveReader.bytes ss).length ≤ 214792 ↔ total stepWords c.actions ≤ stepLimit) := by
  obtain ⟨_,_,_,_,n,r,s,_⟩ := TranscriptCertificate.return_and_actions ok
  obtain ⟨_,_,_,nr,_,_,_,ns,_,_⟩ := terminal_limits
  rw [r,s,byteCount,byteCount,read_account,step_account,nr,ns]
  exact ⟨n,rfl,rfl,by omega⟩


/-! Limits are in different units. One probe credit is one candidate
issue, one read credit is one Read enum. The other three are u32 words.
The following predicate tests storage only. Earlier failures, busy,
non-u32 lengths, failed allocation, missing evidence, postchecks and
provenance remain independent reasons for rejecting an attempt. -/

structure Limits where
  probes : Nat
  reads : Nat
  steps : Nat
  dispatch : Nat
  owners : Nat
  deriving Repr, DecidableEq

def Limits.within (u k : Limits) : Bool :=
  decide (u.probes ≤ k.probes ∧ u.reads ≤ k.reads ∧ u.steps ≤ k.steps ∧
    u.dispatch ≤ k.dispatch ∧ u.owners ≤ k.owners)

def Limits.excess (u k : Limits) : Limits :=
  ⟨u.probes-k.probes,u.reads-k.reads,u.steps-k.steps,
    u.dispatch-k.dispatch,u.owners-k.owners⟩

theorem misses (u k : Limits) :
    u.within k = false ↔
      k.probes < u.probes ∨ k.reads < u.reads ∨ k.steps < u.steps ∨
        k.dispatch < u.dispatch ∨ k.owners < u.owners := by
  simp only [Limits.within,decide_eq_false_iff_not]
  omega

/-- Debit sequence for one dispatch. On failure of begin earlier
subtractions stick, though no cloned request is installed. Exit has
one assignment after the two checked subtractions. -/
def debits (p : Program) :=
  [p.image.length,p.text.length,p.nd.length,p.caps.length+p.regs.length]

theorem dispatch_debits (ps : List Program) :
    (ps.flatMap debits).sum = total dispatchWords ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.sum_append,ih,total_cons]
    simp [dispatchWords,debits,Nat.add_assoc]

/-- First shortage for any ordered, atomic, nonnegative sequence of
debits. At equality a debit still succeeds, even when it is the last. -/
def spend : Nat → List Nat → Option Nat
  | k, [] => some k
  | k, x::xs => if x ≤ k then spend (k-x) xs else none

theorem spend_iff (k : Nat) (xs : List Nat) :
    spend k xs = some (k-xs.sum) ↔ xs.sum ≤ k := by
  induction xs generalizing k with
  | nil => simp [spend]
  | cons x xs ih =>
    rw [spend,List.sum_cons]
    split
    · rw [← Nat.sub_sub,ih]
      omega
    · simp only [reduceCtorEq, false_iff]; omega

theorem first_shortage (k : Nat) (xs : List Nat) (short : k < xs.sum) :
    spend k xs = none ∧ ∃ pre x post, xs = pre ++ x :: post ∧
      spend k pre = some (k-pre.sum) ∧ pre.sum ≤ k ∧ k < pre.sum + x := by
  induction xs generalizing k with
  | nil => simp at short
  | cons x xs ih =>
    rw [List.sum_cons] at short
    rw [spend]
    split
    · rename_i fits
      obtain ⟨err,pre,y,post,eq,_,paid,over⟩ := ih (k-x) (by omega)
      refine ⟨err,x::pre,y,post,by simp [eq],(spend_iff ..).mpr ?_,?_,?_⟩ <;>
        rw [List.sum_cons] <;> omega
    · rename_i over
      exact ⟨rfl,[],x,xs,rfl,rfl,Nat.zero_le _,by simpa using Nat.lt_of_not_ge over⟩

/-- Owner debits are for a dense complete export, one snapshot per
successful seal. Reservation and reuse do not debit the book. A bad
seal latches failure but need not suppress later successful seals.
In that case no dense balance is imputed from any file. -/
def usage (f : File) (t : Observed.Capture) (as : List Action) : Limits :=
  ⟨total issue t.obs,total Action.inc as,total stepWords as,
    total dispatchWords f.programs,total ownerWords f.programs⟩

theorem debited (k : Limits) (f : File) (t : Observed.Capture) (as : List Action) :
    (usage f t as).within k = true ↔
      total issue t.obs ≤ k.probes ∧ TranscriptSteps.reads as ≤ k.reads ∧
      (TranscriptSteps.steps 0 as).length ≤ k.steps ∧
      spend k.dispatch (f.programs.flatMap debits) =
        some (k.dispatch-(f.programs.flatMap debits).sum) ∧
      spend k.owners (f.programs.map ownerWords) =
        some (k.owners-(f.programs.map ownerWords).sum) := by
  rw [Limits.within,decide_eq_true_eq,step_account,spend_iff,spend_iff,dispatch_debits]; rfl

/-- Existing consecutive profile. The parent and worker checks consume
the same start/event bytes. Reader, suffix and return must be supplied
separately. F9PC-1 alone cannot satisfy this interface. -/
def analyze {J : Type} [DecidableEq J] (raw buf : Buf) (files : ReleaseStream.Files)
    (rs ss suffix ob : ByteArray) (det : Bool) (hs : List (Observed.Hint J)) :
    Option Limits := do
  let f ← load raw
  let _ ← recover f
  let (z,t,_) ← WorkerRecords.combined true buf files rs ss
    (SuffixWire.toArray f.archive.starts) suffix (SuffixWire.toArray f.archive.events) ob det hs
  return usage f t z.terminal.cert.actions

theorem analyzed {J : Type} [DecidableEq J] {raw buf : Buf} {files : ReleaseStream.Files}
    {rs ss suffix ob : ByteArray} {det : Bool} {hs : List (Observed.Hint J)} {u : Limits}
    (ok : analyze raw buf files rs ss suffix ob det hs = some u) :
    ∃ f t, load raw = some f ∧ (recover f).isSome = true ∧
      WorkerRecords.read f.archive.starts f.archive.events (ArchiveReader.bytes ob) = some t ∧
      u.probes = total demand t.events ∧ u.reads = 350 ∧
      (ArchiveReader.bytes ss).length = 4*u.steps ∧
      u.dispatch = total dispatchWords f.programs ∧ u.owners = total ownerWords f.programs ∧
      raw.length = 4 * (fixedWords f + u.dispatch + u.owners) ∧
      (ArchiveReader.bytes ob).length =
        40*u.probes + 28*total control t.obs + 64*t.starts.length + 3264 := by
  unfold analyze at ok
  obtain ⟨f,file,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bank,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨z,t,fs⟩,run,ret⟩ := Option.bind_eq_some_iff.mp rest
  change some (usage f t z.terminal.cert.actions) = some u at ret
  cases Option.some.inj ret
  obtain ⟨cursor,r,_,_⟩ := WorkerRecords.combined_iff.mp run
  rw [SuffixWire.bytes_toArray,SuffixWire.bytes_toArray] at r
  obtain ⟨_,_,n,_,sz⟩ := whole run
  have cert := (TerminalChecks.accepted (CursorEvidence.accepted cursor).1).1
  obtain ⟨a,_,b,_⟩ := actual_terminal cert
  refine ⟨f,t,file,by simp [bank],r,n,a.trans terminal_limits.2.2.2.1,b,rfl,rfl,
    parent_size file,?_⟩
  simp only [usage,n,sz]


/-! Count both kinds of atomic observation on the actual two-worker
transition system. For a finished lane, a partially used block costs a
poll as well. A losing publication or a final stopping poll costs one
more. Only full exhaustion without a hit omits that last record.
For a prefix, ready has already polled and busy has already issued. -/

section Atomics
open DenseLocks (Safe Valid)
open DenseDispatch (reservation)
variable {c : Input} {s u : Pool} {sid t last i : Nat} {x : Lane}
  {H : Oracle} {ns : List Signal} {os : List Observation} {es : List Exposure}

def blocks (n : Nat) := (n+65535)/65536

def laneCost (c : Input) (x : Lane) : Nat :=
  match x.phase with
  | .poll => x.count/65536
  | .ready => x.count/65536+1
  | .busy .. | .offer => blocks x.count
  | .done => blocks x.count + if x.count < c.cap ∨ x.hit.isSome = true then 1 else 0

theorem lane_bound (c : Input) (x : Lane) : laneCost c x ≤ x.count/65536+2 := by
  unfold laneCost blocks
  split <;> (try split_ifs) <;> omega

private theorem change_lane {xs : List Lane} {y : Lane} {n : Nat}
    (pos : xs[i]? = some x) (cost : laneCost c y = laneCost c x + n) :
    total (laneCost c) (xs.set i y) = total (laneCost c) xs + n := by
  induction xs generalizing i with
  | nil => simp at pos
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst a
      simp [total_cons,cost,Nat.add_right_comm]
    | succ j =>
      simp only [List.getElem?_cons_succ] at pos
      simp [total_cons,ih pos,Nat.add_assoc]

private theorem resume_cost (wide : 16 < c.bits) (n : Nat) :
    laneCost c ⟨c.resume n,n,none⟩ = blocks n := by
  by_cases lt : n < c.cap
  · by_cases boundary : n % 65536 = 0
    · simp [DenseDispatch.Input.resume,lt,show ¬ c.bits ≤ 16 by omega,boundary,laneCost,blocks]
      omega
    · simp [DenseDispatch.Input.resume,lt,show ¬ c.bits ≤ 16 by omega,boundary,laneCost,blocks]
      omega
  · simp [DenseDispatch.Input.resume,lt,laneCost]

theorem control_step (H : Oracle) {cmd : DenseDispatch.Command} {v : DenseDispatch.Plan}
    (wide : 16 < c.bits) (safe : Safe c t s)
    (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    total (laneCost c) (v.action.run H).pool.lanes =
      total (laneCost c) s.lanes + control (.work (v.action.run H).op) := by
  cases cmd with
  | issue w =>
    obtain ⟨x,lane,ready,_,rfl⟩ := DenseDispatch.issue step
    simp only [reservation,DenseDispatch.Request.run]
    apply change_lane lane
    simp only [laneCost,ready,blocks,control]
    omega
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    have room := safe.lanes _ _ lane
    simp only [Valid,poll] at room
    apply change_lane lane
    split
    · simp [laneCost,poll,control,DenseDispatch.Request.run]
    · simp [laneCost,poll,control,DenseDispatch.Request.run,room.1,blocks]
      omega
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,_,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have offer := of_decide_eq_true h
    cases out
    have hit := safe.lanes _ _ lane
    simp only [Valid,offer] at hit
    apply change_lane lane
    simp [laneCost,offer,control,DenseDispatch.Request.run,hit]
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,found,x,lane,_,_,out⟩ := step
    obtain ⟨_,⟨y,other,busy⟩,_⟩ := DenseLocks.popped safe found
    rw [lane] at other
    cases other
    cases out
    apply change_lane lane
    cases q.passed
    · simpa only [DenseDispatch.Request.run,control,Nat.add_zero,laneCost,busy,
        Bool.false_eq_true,↓reduceIte] using resume_cost wide x.count
    · simp [DenseDispatch.Request.run,control,laneCost,busy,show ¬ c.bits ≤ 16 by omega]

theorem control_segment (wide : 16 < c.bits)
    (path : Segment H c sid t s ns os es last u) (safe : Safe c t s) :
    total (laneCost c) u.lanes = total (laneCost c) s.lanes + total control os := by
  induction path with
  | done => rfl
  | more step _ ih =>
    rw [ih (DenseLocks.advance H safe step),control_step H wide safe step,total_cons,
      Nat.add_assoc]

private theorem all_lanes (c : Input) (xs : List Lane) :
    total (laneCost c) xs ≤ (xs.map Lane.count).sum / 65536 + 2*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have h := lane_bound c x
    rw [total_cons,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem control_launch (wide : 16 < c.bits)
    (path : Segment H c sid t c.initial ns os es last u) :
    total control os = total (laneCost c) u.lanes ∧
    total control os ≤ es.length/65536 + 4 := by
  have width : c.width = 2 := ite_eq_right (by omega)
  have first : total (laneCost c) c.initial.lanes = 0 := by
    rw [DenseDispatch.Input.initial]
    simp only [width]
    change laneCost c ⟨c.resume 0,0,none⟩ +
      (laneCost c ⟨c.resume 0,0,none⟩ + 0) = 0
    rw [resume_cost wide]; rfl
  have eq := control_segment wide path (DenseLocks.start c t)
  rw [first,Nat.zero_add] at eq
  have bill := DenseLaneBounds.from_segment wide path
  have n := bill.len
  rw [List.length_map] at n
  have h := all_lanes c u.lanes
  rw [n,← bill.account.count] at h
  exact ⟨eq.symm,by rw [← eq]; exact h⟩

/-- One physical cut can be inside a block or between issue and completion.
It need not be a valid report. Derive the two balances and the exact
control count from the cursor before the next observed operation. -/
private theorem cut_pool (wide : 16 < c.bits)
    (path : Segment H c sid t s ns os es last u) (safe : Safe c t s)
    {pre : List Exposure} (bill : DenseBill.Account H c (s.lanes.map Lane.count) pre)
    (k : Nat) :
    ∃ q : Pool, q.lanes.length = c.width ∧
      total (laneCost c) q.lanes = total (laneCost c) s.lanes + total control (os.take k) ∧
      (q.lanes.map Lane.count).sum = pre.length + total issue (os.take k) ∧
      total complete (os.take k) + q.pending.length =
        s.pending.length + total issue (os.take k) := by
  induction path generalizing pre k with
  | @done _ state _ =>
    refine ⟨state,safe.width,?_⟩
    simp [total,bill.count]
  | @more _ _ state _ _ _ _ _ _ step _ ih =>
    cases k with
    | zero =>
      refine ⟨state,safe.width,?_⟩
      simp [total,bill.count]
    | succ k =>
      obtain ⟨q,w,a,b,d⟩ := ih (DenseLocks.advance H safe step)
        (DenseBill.next safe bill step) k
      obtain ⟨one,two,_⟩ := one_step H step
      rw [List.length_append,← one] at b
      rw [control_step H wide safe step] at a
      refine ⟨q,w,?_⟩
      simp only [List.take_succ_cons,total_cons]
      omega

theorem control_cut (wide : 16 < c.bits)
    (path : Segment H c sid t c.initial ns os es last u) (k : Nat) :
    total complete (os.take k) ≤ total issue (os.take k) ∧
    total control (os.take k) ≤ total issue (os.take k)/65536 + 4 := by
  obtain ⟨q,w,a,b,d⟩ := cut_pool wide path (DenseLocks.start c t) (DenseBill.initial H c) k
  have width : c.width = 2 := ite_eq_right (by omega)
  have le := all_lanes c q.lanes
  rw [b,w,width,List.length_nil,Nat.zero_add] at le
  change total complete (os.take k) + q.pending.length = 0 + total issue (os.take k) at d
  omega

/-- Sum the prefix inequalities over launches, including stopped jobs.
Later completions of pending tickets do not create control records. -/
theorem aggregate_controls (rows : List (Nat × Nat))
    (priced : ∀ r ∈ rows, r.2 ≤ r.1 / 65536 + 4) :
    total Prod.snd rows ≤ total Prod.fst rows / 65536 + 4*rows.length := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    have one := priced r List.mem_cons_self
    have rest := ih (fun j h => priced j (List.mem_cons_of_mem r h))
    rw [total_cons,total_cons,List.length_cons]
    omega

end Atomics


/-! Counts on the original reservation. No inference from the quota
on a return to the work preceding a failed or absent return. -/

private theorem launches_length_eq (xs : List CPU.Matches.Event) :
    xs.length = total CPU.Start.lookupCount (xs.filterMap CPU.Matches.charge) +
      total CPU.Start.memoryCount (xs.filterMap CPU.Matches.charge) +
      (xs.filterMap CPU.Widths.whir).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.length_cons,List.filterMap_cons,CPU.Matches.charge,
      CPU.Widths.whir,total_cons,CPU.Start.lookupCount,CPU.Start.memoryCount] <;> omega

theorem reserved_starts {α : Type} {used : Bool} {xs : List (CPU.Reservation.Attempt α)}
    {out : CPU.Reservation.Output α} {logs : List (List CPU.Widths.Entry)}
    (ok : CPU.Reservation.replay ⟨54,54,5⟩ used xs = true)
    (hit : out ∈ CPU.Reservation.returned xs)
    (logged : List.Forall₂ (fun r es => CPU.Widths.captureOK CPU.Widths.ff09 r es = true)
      out.runs.reverse logs.reverse) :
    CPU.Reservation.jobs xs ≤ 54 ∧ (CPU.Reservation.observed xs).length ≤ 1949 := by
  obtain ⟨_,_,_,jobs,_,_,paid⟩ := CPU.Reservation.sole_output ok hit
  have lim : out.final.2 ≤ 54 := ((CPU.Reservation.quota ok hit _).mp paid).2.1
  have counts := (CPU.check_spec _ _).mp paid
  change total CPU.Start.lookupCount ((CPU.Reservation.observed xs).filterMap CPU.Matches.charge)
      ≤ 54 ∧ _ ∧ total CPU.Start.memoryCount
        ((CPU.Reservation.observed xs).filterMap CPU.Matches.charge) ≤ 5 at counts
  have h := CPU.Widths.ff09_scope ok hit logged
  rw [launches_length_eq]
  omega

theorem abort_spent {α : Type} {used : Bool} {xs : List (CPU.Reservation.Attempt α)}
    {a : CPU.Reservation.Attempt α}
    (ok : CPU.Reservation.replay ⟨54,54,5⟩ used xs = true)
    (mem : a ∈ xs) (claim : a.claimed = true) (failed : a.output = none) :
    CPU.Reservation.claims xs = [a] ∧ CPU.Reservation.returned xs = [] :=
  CPU.Reservation.interrupted ok mem claim failed

def wideStarts (k : Ledger.Kind) :=
  ((CPU.Widths.ff09 k).filter (fun n => decide (16 < n))).length

theorem width_profile (k : Ledger.Kind) :
    (CPU.Widths.ff09 k).length ≤ 35 ∧ wideStarts k ≤ 28 ∧
    wideStarts .unified_reduced_machine = 18 ∧ wideStarts .blake2_with_extended_control = 10 := by
  cases k <;> decide +kernel

/-- Last two slots are Unified and delegation. Earlier slots may repeat.
In prover_pipeline/src/work_schedule.rs:35-100 all lookups have width
0 through 5 and only memory (19) and wide WHIR jobs can be parallel. -/
theorem converged (ks : List Ledger.Kind) (size : ks.length + 2 ≤ 54) :
    5 + 54 + total (fun k => (CPU.Widths.ff09 k).length) ks +
      (CPU.Widths.ff09 .unified_reduced_machine).length +
      (CPU.Widths.ff09 .blake2_with_extended_control).length ≤ 1944 ∧
    5 + total wideStarts ks + wideStarts .unified_reduced_machine +
      wideStarts .blake2_with_extended_control ≤ 1489 := by
  have bound : total (fun k => (CPU.Widths.ff09 k).length) ks ≤ 35*ks.length ∧
      total wideStarts ks ≤ 28*ks.length := by
    clear size
    induction ks with
    | nil => decide
    | cons k ks ih =>
      have h := width_profile k
      rw [total_cons,total_cons,List.length_cons]
      omega
  have ends := CPU.Widths.terminal
  have wide := (width_profile .unified_reduced_machine).2.2
  omega

/-! Dispatch planning envelope. These are arithmetic inputs transcribed
from the generated native140 constants, gkr and whir schedules for each
Kind and the order in verifier_common/src/gkr/flatten.rs. They are not a
proof of correspondence to an arbitrary Rust Vec. Use only for canonical
full shapes. No padding, depth or pruning is inferred from a saved trace.

Columns are prefix through explicit evals, cubic rounds, remaining Ext6
evaluations, WHIR non-path words (including batching nonce), all base
leaves with full paths and all later leaves with full paths. A shared
sibling omitted by push_siblings saves eight words. -/

def pathWords (h rounds evals metaWords base later : Nat) :=
  h + 24*rounds + 6*evals + metaWords + base + later

def fullPaths : Ledger.Kind → Nat
  | .add_sub_lui_auipc_mop => pathWords 1154 366 442 1166 194176 77328
  | .bigint_with_extended_control => pathWords 1154 357 1036 988 234848 77496
  | .blake2_g_function => pathWords 962 335 509 988 189256 77496
  | .blake2_with_extended_control => pathWords 962 344 2006 1118 114472 49488
  | .inits_and_teardowns => pathWords 330 342 126 1166 73472 77328
  | .jump_branch_slt => pathWords 1154 366 459 1166 200080 77328
  | .keccak_chi5 => pathWords 962 335 542 988 215168 77496
  | .keccak_column_parity => pathWords 962 335 612 988 206968 77496
  | .keccak_special5 => pathWords 962 357 776 988 239440 77496
  | .keccak_theta_rho => pathWords 962 357 670 988 217792 77496
  | .mem_subword_only => pathWords 1154 366 462 1166 193520 77328
  | .mem_word_only => pathWords 1154 366 443 1166 189584 77328
  | .sha256_group4 => pathWords 1154 364 2710 940 659936 33648
  | .shift_binop => pathWords 1154 366 499 1166 202048 77328
  | .unified_reduced_machine => pathWords 1348 366 644 1162 143916 53664
  | .unsigned_mul_div => pathWords 1154 339 476 1004 188272 57640

theorem full_ceiling (k : Ledger.Kind) :
    fullPaths k ≤ 720674 ∧ fullPaths .sha256_group4 = 720674 := by
  cases k <;> decide +kernel

/-- ProgramProof::{build_unrolled_stream,build_unified_stream},
empty-region counts included. First tape is the registered 3886 words.
The first parent has no chain preimage, the subsequent ones have 64.
Exit caps are charged again with all 99 register/time words. -/
def appND := 768+99+42+6+1+7+2
def reducedND := 512+99+42+4+1+6+2+64
def unifiedND := 128+99+42+2+6+2+64
def headers (n : Nat) :=
  3886+appND+reducedND+(n-3)*unifiedND + 768+512+(n-2)*128+99*n
def dispatchLimit := 47969194
def ownerLimit := 8632

theorem stream_headers :
    appND = 925 ∧ reducedND = 730 ∧ unifiedND = 343 ∧
    headers 4 = 7816 ∧ headers 5 = 8386 := by decide +kernel

/-- Two Standard ROM-sized arrays per call. The app arrays must be
checked independently before reservation. The terminal two proofs
are not copied into a further dispatch. -/
theorem dispatch_plan {n images : Nat} (calls : n = 4 ∨ n = 5)
    (rom : images ≤ n * 2^21) (ks : List Ledger.Kind) (size : ks.length + 2 ≤ 54) :
    images + headers n + total fullPaths ks ≤ dispatchLimit := by
  have bound : total fullPaths ks ≤ 720674*ks.length := by
    clear size
    induction ks with
    | nil => decide
    | cons k ks ih =>
      rw [total_cons,List.length_cons]
      have h := (full_ceiling k).1
      omega
  have h := stream_headers
  unfold dispatchLimit
  rcases calls with rfl | rfl <;> omega

/-- ownership.rs. Fixed 112 includes the 99 register words, tops count
and three map/vector counts. Each family bin costs two. Allow all
6+4+3 machine bins and up to 54 nonempty delegation bins. Each cap
costs at most 1+8+128 and each top row at most 2+8. This deliberately
allows top rows even on delegation components. -/
def ownerPlan (calls bins caps tops : Nat) := 112*calls + 2*bins + 137*caps + 10*tops

theorem owner_plan {calls bins caps tops : Nat}
    (c : calls ≤ 5) (b : bins ≤ 13+54) (p : caps ≤ 54) (t : tops ≤ caps) :
    ownerPlan calls bins caps tops ≤ ownerLimit := by
  unfold ownerPlan ownerLimit
  omega


/-! Cutoff accounting. The first K legal candidate issues acquire tickets.
An issue with zero credit latches Truncated and has no ticket. The hash
and its counters still execute. Completions for earlier tickets may still
append. The recorder suppresses subsequent atomics, not all later event
and digest records. capture_inner returns an error, never a successful
shortened tape. The equality below isolates this limit from other errors.
A stop before a reservation, hash or completion uses the corresponding
actual prefix, not an inferred successful report. -/

def ticketed : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 0
  | k+1, n+1 => ticketed k n + 1

theorem tickets (k n : Nat) :
    ticketed k n = min k n ∧ ticketed k n + (n-k) = n ∧
    (ticketed k n < n ↔ k < n) := by
  induction n generalizing k with
  | zero => simp [ticketed]
  | succ n ih =>
    cases k with
    | zero => simp [ticketed]
    | succ k =>
      rw [ticketed]
      have h := ih k
      omega

theorem extreme_loss (a : DenseFirstExternal.Commitment) (p : Policy) (b : Bool)
    {k : Nat} (short : k < endIndex) :
    let n := total issue (firstRun a b p).records
    ticketed k n = k ∧ n-k = 18446744073709420544-k ∧ k < n ∧
    (firstRun a b p).reads.length = k+(n-k)+1 := by
  dsimp only
  obtain ⟨n,_,r,_,_⟩ := first_memory a b p
  rw [n,r,(tickets ..).1]
  have h := parallel_space.1
  omega

noncomputable section
open scoped Classical
attribute [local irreducible] Fintype.card

/-- Every table is counted, including those that fail the final digest.
This is an isolated launch with fixed input and policy. The table can
be shared with an enclosing caller, but this lemma does not fix the
launch seed after observing an earlier answer in that caller. -/
def firstDebit {m : Nat} (a : DenseFirstExternal.Commitment) (p : Policy)
    (f : Blocks.Table m) :=
  total issue (DenseCaller.execute (DenseDomain.oracle f) (firstInput a) 0 0 p).records

def cylinder (m : Nat) (a : DenseFirstExternal.Commitment) (p : Policy) (b : Bool) :=
  DenseDomain.matching m (extreme (firstInput a) b)
    (DenseCaller.control (firstInput a) 0 p) DenseCaller.fuelBound

theorem cylinder_mass (m : Nat) (a : DenseFirstExternal.Commitment) (p : Policy) (b : Bool) :
    (cylinder m a p b).Nonempty ∧
    (cylinder m a p b).card * (2^32)^(endIndex + if b then 7 else 8) =
      Fintype.card (Blocks.Table m) ∧
    ∀ f ∈ cylinder m a p b, firstDebit a p f = endIndex := by
  let c := firstInput a
  let H := extreme c b
  have bits : c.bits = 19 := rfl
  obtain ⟨_,_,_,_,u,path,_,_,eq⟩ := DenseBill.exact_count (c := c) m H p
    (by rw [bits]; decide) (by rw [bits]; decide)
  obtain ⟨n,best,_⟩ := peak (c := c) (b := b) bits
    (DenseLaneBounds.from_segment (by rw [bits]; decide) path)
  have mass : DenseBill.cost (u.lanes.map Lane.count) u.best =
      endIndex + if b then 7 else 8 := by
    rw [DenseBill.cost,n,best]
    have ne := Nat.ne_of_lt parallel_space.2.2.2
    cases b <;> simp [ne]
  rw [mass] at eq
  refine ⟨?_,eq,?_⟩
  · unfold cylinder DenseDomain.matching
    refine ⟨DenseDomain.restrict m H,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact DenseDomain.same m H _ _
  · intro f hf
    unfold cylinder DenseDomain.matching at hf
    have same := (Finset.mem_filter.mp hf).2
    have sameRun : DenseCaller.execute (DenseDomain.oracle f) c 0 0 p =
        DenseCaller.execute H c 0 0 p := by
      unfold DenseCaller.execute
      exact same
    change total issue (DenseCaller.execute (DenseDomain.oracle f) c 0 0 p).records = _
    rw [sameRun]
    exact (first_memory a b p).1

theorem sharp_first (m : Nat) (a : DenseFirstExternal.Commitment) (p : Policy) (k : Nat) :
    (∀ f : Blocks.Table m, firstDebit a p f ≤ k) ↔ endIndex ≤ k := by
  constructor
  · intro all
    obtain ⟨⟨f,mem⟩,_,cost⟩ := cylinder_mass m a p true
    rw [← cost f mem]
    exact all f
  · intro fits f
    obtain ⟨ns,_,_,bill,_,pay,_,_,_⟩ :=
      caller_exact (c := firstInput a) (DenseDomain.oracle f) p
        (show 16 < 19 by decide) (show 19 ≤ 32 by decide) 0 0
    unfold firstDebit
    rw [pay,DenseLaneBounds.total_two bill.len]
    have lo := DenseLaneBounds.full_upper (n := DenseRank.cap) (i := 0) bill (by decide) (Or.inl rfl)
    have hi := DenseLaneBounds.full_upper (n := DenseRank.cap) (i := 1) bill (by decide) (Or.inl rfl)
    unfold endIndex at fits
    omega

/-- Exact additional exception charge on the original denominator.
Use none for absent, aborted, unmatched or otherwise uncertified records.
The input is the original per-table outcome, never a resampled population.
If the omitted histories are independently proved safe the respective
event may be intersected with the actual bad event before charging. -/
def uncovered (k : Limits) : Option Limits → Prop
  | none => True
  | some u => u.within k = false

theorem additional_charge {m : Nat} (k : Limits)
    (result : Blocks.Table m → Option Limits) (already : Blocks.Table m → Prop) :
    DenseLaneBounds.number (fun f => already f ∨ uncovered k (result f)) =
      DenseLaneBounds.number already +
        DenseLaneBounds.number (fun f => ¬ already f ∧ uncovered k (result f)) :=
  DenseLaneBounds.disjoint_count already (fun f => uncovered k (result f))

theorem charge_first {m : Nat} (a : DenseFirstExternal.Commitment) (p : Policy)
    (k : Nat) (short : k < endIndex) (b : Bool) :
    Fintype.card (Blocks.Table m) ≤
      DenseLaneBounds.number (fun f : Blocks.Table m => k < firstDebit a p f) *
        (2^32)^(endIndex + if b then 7 else 8) := by
  have h := cylinder_mass m a p b
  have sub : cylinder m a p b ⊆
      DenseLaneBounds.bucket (fun f : Blocks.Table m => k < firstDebit a p f) := by
    intro f mem
    exact DenseLaneBounds.mem_bucket.mpr ⟨Finset.mem_univ _,by

      rw [h.2.2 f mem]
      exact short⟩
  exact h.2.1.symm.le.trans (Nat.mul_le_mul_right _ (Finset.card_le_card sub))

end


/-! reader.rs:90-143, single verifier thread. A successful read is
appended even after step failure. No step is appended after an error.
A step is all-or-nothing. Busy and conversion failure may additionally
reject. This fold isolates the two storage tests on representable inputs.
It applies as well to an aborted transcript ending with a Verify and
to an incomplete final draw. -/

structure Left where
  reads : Nat
  words : Nat
  failed : Bool
  deriving DecidableEq, Repr

def Left.after (r : Left) (a : Action) : Left :=
  if a.inc = 1 then
    ⟨r.reads-1,r.words,r.failed || decide (r.reads = 0)⟩
  else if r.failed || decide (r.words < stepWords a) then
    {r with failed := true}
  else {r with words := r.words-stepWords a}

def record (r : Left) (as : List Action) := as.foldl Left.after r

private theorem record_cons (r : Left) (a : Action) (as : List Action) :
    record r (a::as) = record (r.after a) as := rfl

private theorem read_or_step (a : Action) :
    (a.inc = 1 ∧ stepWords a = 0) ∨ a.inc = 0 := by
  cases a <;> simp [stepWords,Action.inc,Action.step]

theorem retained_reads (r : Left) (as : List Action) :
    (record r as).reads = r.reads - total Action.inc as := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih =>
    rw [record_cons,ih,total_cons]
    rcases read_or_step a with ⟨h,_⟩ | h
    · simp [Left.after,h,Nat.sub_sub]
    · have skip : ¬a.inc = 1 := by omega
      rw [Left.after,ite_eq_right skip,h,Nat.zero_add]
      split <;> rfl

theorem reader_success (r : Left) (as : List Action) :
    (record r as).failed = false ↔ r.failed = false ∧
      total Action.inc as ≤ r.reads ∧ total stepWords as ≤ r.words := by
  induction as generalizing r with
  | nil => simp [record,total]
  | cons a as ih =>
    rw [record_cons,ih,total_cons,total_cons]
    rcases read_or_step a with ⟨h,v⟩ | h
    · cases fail : r.failed <;> simp [Left.after,h,v,fail]; omega
    · cases fail : r.failed <;> by_cases small : r.words < stepWords a <;>
        simp [Left.after,h,fail,small] <;> omega

theorem reader_spent (r : Left) (as : List Action) (clean : (record r as).failed = false) :
    (record r as).words + total stepWords as = r.words := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨no,_,space⟩ := (reader_success _ _).mp clean
    rw [total_cons] at space
    rw [record_cons] at clean ⊢
    have h := ih _ clean
    rw [total_cons]
    have room : ¬r.words < stepWords a := by omega
    rcases read_or_step a with ⟨u,v⟩ | u
    · simpa [Left.after,u,v] using h
    · simp [Left.after,u,no,room] at h ⊢
      omega

/-! Physical preflight. Slot and byte bounds below use the fixed
65,536 limit, not the accepted-run start bound, so a latched error
cannot accidentally refund the prefix. Each two-worker lane contributes
at most floor(issued/65536)+2 controls, including a poll immediately
before a refused issue. Once truncated, no more atomics are appended.

These estimates require valid source threads and IDs, at most two lanes
per parallel start and unique completion of a reserved ticket. They
are independent of the particular winners. The storage ceilings do
not cap proof creation, authorization to retry or the original work. -/

def eventLimit := 65536
def maxControls (k : Nat) := k/65536 + 4*eventLimit
def slots (k : Nat) := 2*k + maxControls k + 3*eventLimit
def obsCeiling (k : Nat) := 40*k + 28*maxControls k + 56*eventLimit

theorem recording_bound {os : List Observation} {k : Nat}
    (fit : os.all ObservationWire.fits = true) (probes : total issue os ≤ k)
    (closedOrPending : total complete os ≤ total issue os)
    (atomics : total control os ≤ maxControls k)
    (marks : total marker os ≤ 2*eventLimit) (digests : total digest os ≤ eventLimit) :
    os.length ≤ slots k ∧ (ObservationWire.wire os).length ≤ obsCeiling k := by
  obtain ⟨sz,len,_⟩ := physical fit
  unfold obsBytes at sz
  unfold slots obsCeiling
  omega

/-- Input to the disk preflight for a dense, conforming export. This
overcounts the first frame by four words and allows every event to be
a two-lane Search. The producer stream is duplicated in the parent
file in addition to being charged as ND. Cuts cover eleven counts.
Unrolled JSON, history, artifact, reservation, filesystem overhead
and other taps are separate. -/
def producerLimit := 730 + 52*720674
def fixedLimit := 23 + 49*5 + 12*1949 + 13*1949 + 23*eventLimit + producerLimit + (11+52)
def parentLimit := 4*(fixedLimit+dispatchLimit+ownerLimit)

theorem disk_terms {f : File} {raw : Buf} (loadedFile : load raw = some f)
    (aux : total auxiliary f.programs ≤ 49*5)
    (launch : total launchWords f.launches ≤ 12*1949)
    (startRows : f.starts.length ≤ 13*1949) (events : f.events.length ≤ 23*eventLimit)
    (stream : f.producer.length ≤ producerLimit) (cuts : f.cuts.length ≤ 11+52)
    (dispatch : total dispatchWords f.programs ≤ dispatchLimit)
    (owners : total ownerWords f.programs ≤ ownerLimit) :
    raw.length ≤ parentLimit := by
  rw [parent_size loadedFile]
  unfold parentLimit parentWords fixedLimit fixedWords
  omega

/-- A storage illustration only. Use a 2^26 slot envelope and solve
for K independently of all traces. No reservation or run is authorized
by this value. A different slot envelope must be priced separately. -/
def diagnostic : Limits := ⟨33324802,readLimit,stepLimit,dispatchLimit,ownerLimit⟩
def slotCapacity := 2^26
def movingPeak (slotSize capacity : Nat) := slotSize*(capacity + capacity/2)

theorem diagnostic_size :
    slots diagnostic.probes = slotCapacity ∧
    slotCapacity < slots (diagnostic.probes+1) ∧
    obsCeiling diagnostic.probes = 1344016352 ∧
    4*dispatchLimit = 191876776 ∧ 4*ownerLimit = 34528 ∧
    4*producerLimit = 149903112 ∧ parentLimit = 348039952 ∧
    obsCeiling diagnostic.probes + parentLimit = 1692056304 ∧
    48*slotCapacity = 3*GiB ∧ movingPeak 48 slotCapacity = 9*GiB/2 ∧
    endIndex-diagnostic.probes = 18446744073676095742 := by
  decide +kernel

theorem diagnostic_max (k : Nat) : slots k ≤ slotCapacity ↔ k ≤ diagnostic.probes := by
  change 2*k + (k/65536 + 4*65536) + 3*65536 ≤ 67108864 ↔ k ≤ 33324802
  omega

/-- Optimistic ceilings ignoring every other byte, growth and even
the caller's mandatory start and finalization. A single earlier full
search can already exceed both. -/
theorem optimistic :
    ram / 80 = 348966092 ∧ disk / 40 = 2147483648 ∧
    80*endIndex + 120 = 1475739525896753643640 ∧
    40*endIndex = 737869762948376821760 ∧
    2^64-1 < 2*endIndex + 3 := by decide +kernel

/-!
Scope of the storage verdict

* parent_capture_test.patch::real_parent fixes two workers, a 3886-word
  tape, 65536 events and quota (5 programs, 54 components, 54 lookups).
  It creates its durable attempt before entering the prover. Capture
  limits are positive usize values, not early exit budgets for hashing.
  In prover_pipeline/src/lib.rs:1470-1576, checked_inventory and widths
  follow the closure, which runs the prover and then verifies its artifact.
  No successful-return quota bounds arbitrary prior failures.
* packets.rs retains a single Vec<Observation>. It starts empty. Each
  retained probe contributes one slot at issue, mutated in place, then
  one more at completion. k is not the Vec length. At 64 bits its Digest
  variant alone needs 40 bytes. An ABI with 48-byte slots and doubling
  to 2^26 needs 3 GiB for the final allocation and up to 4.5 GiB for
  simultaneous old and new allocations at the last move. These two
  numbers depend on ABI and allocator. Even ignoring all overhead, the
  extreme log exceeds usize record count and Rust's isize byte limit.
  No such allocation or production run is asserted to have happened.
* The terminal side retains capacity(Read)*size_of::<Read>() plus
  4*capacity(step words). For example 512 slots at 80 bytes and 65536
  words occupy 303104 bytes. The step buffer grows in parts, so check
  its actual capacity independently. Byte streams of 17676 and 214792
  are projections only. Neither is written by this F9PC exporter.
* At export, in addition to observations, the history, proof, inventory,
  owner Arcs, dispatch inputs and exits, reader and steps remain live.
  Count 4*(D+O) for filled dispatch and owner payloads and 4*P for the
  retained producer stream, 4*C for cuts. rows.as_flattened() borrows
  52*S bytes of new rows. At field 31 the event byte vector and words
  conversion coexist, 8*E bytes for E event words, plus original event
  structs and their lane vectors. The observation wire is streamed.
  At earlier times request arrays coexist with dispatch clones, and
  conversion of an owner's Vec to Arc may copy before the seal check.
  Exit::measured checks space for setup+99 before collection. Reserve
  is free, failed or empty seals and abandoned ordinals cannot be
  credited as a dense export. No total heap bound follows.
* Binary disk cost is exact by parent_size and worker_files. Add the
  actual reservation.json, unrolled.json, history.json and proof.json,
  filesystem allocation, unfinished pending files and any separate taps.
  The parent JSON can precede a late rejection. No disk bound for those
  files or for external witnesses is implied by the five limits.
* A smaller K omits n-K issues on a legal n>K path, but invalidates
  the entire history as evidence. Failure to capture is not evidence
  of failure to deliver. Count the affected original outcomes or
  discharge them independently. No change to the original 2^-209
  accounting, exposure or reservation, no fixed-hash or QROM claim.
* Verdict for 26 GiB job memory and 80 GiB free disk: no guaranteed
  full-history recording. Even the illustrative limited binary budget
  does not establish a safe live run. The pinned README's distinct
  registered_app memory-only test reports about 41 GiB peak. This is
  a warning, not a lower bound for this invocation. No fresh run,
  physical footprints, peak concurrency, stack residency, allocator
  capacities, authenticated input or production execution are assumed.
-/


/- Exact serial counterpart for the other operand widths. Exhaustion
is a live stopped model state with no final digest. In the Rust loop
it leads to the exhaustion panic, never a reported winner. -/
section Serial
open DenseSerial.Run (prefixOf expected ending success addPair)

private theorem serial_prefix (H : Oracle) (c : Input) (start sid : Nat)
    (z : DenseDriver.Result) (i n : Nat) :
    let os := (prefixOf H c start sid z i n).records
    total issue os = n + total issue z.records ∧
    total complete os = n + total complete z.records ∧
    total control os = total control z.records ∧ total digest os = total digest z.records := by
  induction n generalizing i with
  | zero => simp [prefixOf]
  | succ n ih =>
    obtain ⟨a,b,d,e⟩ := ih (i+1)
    simp only [prefixOf,addPair,total_cons,issue,complete,control,digest,a,b,d,e]
    omega

theorem serial_exact {c : Input} (small : c.bits ≤ 16) (H : Oracle) (start sid : Nat) :
    let z := DenseDriver.run H (DenseSerial.pick c start) DenseSerial.Run.fuelBound
      ⟨start,sid,.idle⟩ []
    ∃ n, DenseSerial.EndAt H c n ∧
      total issue z.records = DenseSerial.Mass.count n ∧
      total complete z.records = DenseSerial.Mass.count n ∧
      total control z.records = 0 ∧
      total digest z.records = (if n < NativeWorkSchedule.limit then 1 else 0) := by
  dsimp only
  obtain ⟨n,stop,eq⟩ := DenseSerial.Run.all_tables small H start sid
  refine ⟨n,stop,?_⟩
  rw [eq]
  obtain ⟨a,b,d,e⟩ := serial_prefix H c start sid (DenseSerial.Run.ending H c start sid n) 0 n
  simp only [DenseSerial.Run.expected,total_cons,issue,complete,control,digest,a,b,d,e]
  by_cases lt : n < NativeWorkSchedule.limit <;>
    simp [DenseSerial.Run.ending,lt,addPair,success,DenseSerial.Mass.count,total_cons,issue,complete,
      control,digest,total_nil]

end Serial

private theorem included {α : Type} {x : α} {xs : List α} {i : Nat}
    (g : α → Nat) (pos : xs[i]? = some x) : g x ≤ total g xs := by
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp (List.mem_of_getElem? pos)
  rw [eq,total_append,total_cons]
  omega

/-- Duplicate coverage is forced by the actual bank readback. The
producer vector contributes once to field 32 and again to dispatch 2.
Only the latter consumes dispatch credit. -/
theorem duplicated_parent {raw : Buf} {f : File} {s : Source} {z : Layout}
    (file : load raw = some f) (bank : recover f = some (s,z)) :
    f.producer.length + 99 ≤ total dispatchWords f.programs ∧
    8*f.producer.length + 4*(99 + total ownerWords f.programs) ≤ raw.length := by
  have aligned := recovered bank
  obtain ⟨_,d,_,pos,_,_,_,_,_,_,_,copy,_⟩ := host_pair aligned
  have pass := (ordinal aligned pos).1
  simp only [Program.ok,decide_eq_true_eq] at pass
  have debit := included dispatchWords pos
  have shape : d.regs.length = 99 := pass.2.2.2.2.1
  have le : f.producer.length + 99 ≤ total dispatchWords f.programs := by
    change d.image.length + d.text.length + d.nd.length + d.caps.length +
      d.regs.length ≤ _ at debit
    rw [copy,shape] at debit
    omega
  refine ⟨le,?_⟩
  rw [parent_size file]
  unfold parentWords fixedWords
  omega

/-- Independent owner check of the registered application and its
commitment message, before any reference to candidate values. -/
theorem app_owner {f : File} {p : Program} {witness : Words}
    (pos : f.programs[0]? = some p)
    (valid : DenseFirstExternal.Commitment.valid ⟨p.owner,witness⟩ = true) :
    1589 ≤ total ownerWords f.programs ∧
    (DenseFirstExternal.Commitment.msg ⟨p.owner,witness⟩).length = 1712 := by
  obtain ⟨len,_,_,_,width,_,_,_⟩ := DenseFirstExternal.committed valid
  change p.owner.length = 1589 at len
  rw [← len]
  exact ⟨included ownerWords pos,width⟩


/-! Projection into transcript/src/pow.rs::reconcile. Widths beyond
the actual counter array are errors. Physical snapshots must belong
to the same capture epoch. They are not exported in capture.le32.
Use this comparison on independently supplied snapshots, never on a
snapshot manufactured by summing the reports. -/
section Reconciliation
open Ledger.NativeWorkSchedule.Counters (Counts Width Event delta tally reconcile
  reconcile_iff)

def counterSeed (ws : Words) : Ledger.NativeWorkSchedule.Counters.Seed :=
  fun i => UInt32.ofNat ((ws[i.val]?).getD 0).toNat

def counterRow : Observed.Event → Option Event
  | .search s b ns ps n =>
    if h : b < 33 then
      if s.length = 8 then some (.search ⟨counterSeed s,⟨b,h⟩,ns,ps,n.toNat⟩) else none
    else none
  | .verification s n b =>
    if h : b < 33 then
      if s.length = 8 then some (.verification (counterSeed s) ⟨b,h⟩ n.toNat) else none
    else none

def counterRows : List Observed.Event → Option (List Event)
  | [] => some []
  | e::es => do
    let x ← counterRow e
    let xs ← counterRows es
    return x::xs

def representable (x : Counts) : Bool :=
  decide (x.tested < 2^64 ∧ x.passing < 2^64 ∧ x.checks < 2^64)

def checkCounters (lo hi : Width → Counts) (t : Observed.Capture) : Bool :=
  match counterRows t.events with
  | none => false
  | some xs =>
    (List.finRange 33).all (fun w => representable (lo w) && representable (hi w)) &&
      reconcile lo hi xs

private theorem bucket_cost {e : Observed.Event} {x : Event}
    (ok : counterRow e = some x) :
    (∑ w : Width, (delta w x).tested) = demand e := by
  cases e with
  | search s b ns ps n =>
    simp only [counterRow] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases Option.some.inj ok
    simp [delta,demand,Ledger.NativeWorkSchedule.Counters.zero,apply_ite Counts.tested]
  | verification s n b =>
    simp only [counterRow] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases Option.some.inj ok
    simp [delta,demand,Ledger.NativeWorkSchedule.Counters.zero,apply_ite Counts.tested]

private theorem bucket_sum {es : List Observed.Event} {xs : List Event}
    (ok : counterRows es = some xs) :
    (∑ w : Width, (tally (delta w) xs).tested) = total demand es := by
  induction es generalizing xs with
  | nil =>
    rw [counterRows] at ok
    cases Option.some.inj ok
    simp [tally,Ledger.NativeWorkSchedule.Counters.zero,total]
  | cons e es ih =>
    rw [counterRows] at ok
    obtain ⟨x,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,rest,ret⟩ := Option.bind_eq_some_iff.mp more
    change some (x::ys) = some xs at ret
    cases Option.some.inj ret
    simp only [tally,Ledger.NativeWorkSchedule.Counters.add,Finset.sum_add_distrib,
      bucket_cost one,ih rest,total_cons]

theorem physical_counters {lo hi : Width → Counts} {t : Observed.Capture}
    (ok : checkCounters lo hi t = true) :
    (∑ w : Width, (hi w).tested) = (∑ w : Width, (lo w).tested) + total demand t.events ∧
    ∃ xs, counterRows t.events = some xs ∧ ∀ w,
      (hi w).tested = (lo w).tested + (tally (delta w) xs).tested ∧
      (hi w).passing = (lo w).passing + (tally (delta w) xs).passing ∧
      (hi w).checks = (lo w).checks + (tally (delta w) xs).checks := by
  unfold checkCounters at ok
  cases rows : counterRows t.events with
  | none => simp [rows] at ok
  | some xs =>
    rw [rows] at ok
    have all := ((reconcile_iff lo hi xs).mp (Bool.and_eq_true_iff.mp ok).2).2
    constructor
    · calc
        _ = ∑ w : Width, ((lo w).tested + (tally (delta w) xs).tested) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [all w]; rfl
        _ = _ := by rw [Finset.sum_add_distrib,bucket_sum rows]
    · refine ⟨xs,rfl,?_⟩
      intro w
      rw [all w]
      exact ⟨rfl,rfl,rfl⟩

theorem missing_report {lo hi : Width → Counts} {t : Observed.Capture}
    (extra : (∑ w : Width, (lo w).tested) + total demand t.events <
      ∑ w : Width, (hi w).tested) : checkCounters lo hi t = false := by
  cases eq : checkCounters lo hi t with
  | false => rfl
  | true => exact (Nat.ne_of_lt extra (physical_counters eq).1.symm).elim

theorem probe_delta {lo hi : Width → Counts} {t : Observed.Capture}
    (ok : checkCounters lo hi t = true) (bal : balanced t) :
    (∑ w : Width, (hi w).tested) =
      (∑ w : Width, (lo w).tested) + total issue t.obs ∧
    total complete t.obs = total issue t.obs := by
  rw [bal.1,bal.2.1]
  exact ⟨(physical_counters ok).1,rfl⟩

end Reconciliation

#print axioms total_nil
#print axioms total_cons
#print axioms total_append
#print axioms byteCount
#print axioms single
#print axioms physical
#print axioms one_step
#print axioms segment_counts
#print axioms caller_exact
#print axioms parallel_space
#print axioms extreme_early
#print axioms extreme_end
#print axioms peak
#print axioms first_memory
#print axioms obstruction
#print axioms quantities
#print axioms snapshots
#print axioms losing_work
#print axioms field_length
#print axioms programs_length
#print axioms launches_length
#print axioms parent_size
#print axioms events_length
#print axioms worker_files
#print axioms join_balance
#print axioms op_counts
#print axioms prefix_balance
#print axioms tail_balance
#print axioms with_rechecks
#print axioms whole
#print axioms step_width
#print axioms step_account
#print axioms read_account
#print axioms terminal_components
#print axioms terminal_limits
#print axioms actual_terminal
#print axioms misses
#print axioms dispatch_debits
#print axioms spend_iff
#print axioms first_shortage
#print axioms debited
#print axioms analyzed
#print axioms lane_bound
#print axioms change_lane
#print axioms resume_cost
#print axioms control_step
#print axioms control_segment
#print axioms all_lanes
#print axioms control_launch
#print axioms cut_pool
#print axioms control_cut
#print axioms aggregate_controls
#print axioms launches_length_eq
#print axioms reserved_starts
#print axioms abort_spent
#print axioms width_profile
#print axioms converged
#print axioms full_ceiling
#print axioms stream_headers
#print axioms dispatch_plan
#print axioms owner_plan
#print axioms tickets
#print axioms extreme_loss
#print axioms cylinder_mass
#print axioms sharp_first
#print axioms additional_charge
#print axioms charge_first
#print axioms record_cons
#print axioms read_or_step
#print axioms retained_reads
#print axioms reader_success
#print axioms reader_spent
#print axioms recording_bound
#print axioms disk_terms
#print axioms diagnostic_size
#print axioms diagnostic_max
#print axioms optimistic
#print axioms serial_prefix
#print axioms serial_exact
#print axioms included
#print axioms duplicated_parent
#print axioms app_owner
#print axioms bucket_cost
#print axioms bucket_sum
#print axioms physical_counters
#print axioms missing_report
#print axioms probe_delta

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedLimits
