import NativeWorkVerifierReads
import NativeWorkRepeatReads

/-! Join a completed CPU launch and the selected native reader entry.
The verifier job can have a different pool size. A verifier draw is a new
physical occurrence, and its work input was already in the issued set. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReaderReplay
open WorkStops.CPU.Bridge Worker.RecordedRun WorkView
open RetainedEpilogue.Unified FinalizeRead RepeatReads
open NC4.Sparse (Byte bytesOf)
open NC4.Sidecar (Words)
open ProbePacket (Launch Packet)
open VerifierReads (Entry)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

variable {J K : Type} {c : Worker.Config J} {s : Scenario J K} {width : Nat}
  {l : Launch} {ns : List Nat} {ps : List Packet} {xs : List Input}
  {n : UInt64} {r : FinalizeRead.Row} {packets verify : List Byte}
  {padded reduced : Words} {last : HashRead.Block} {a : Sample} {e : Entry}

def form (l : Launch) : Form := if l.src.isMemory then .iterator else .padded
def draw (l : Launch) (e : Entry) (a : Sample) : RepeatReads.Draw :=
  ⟨form l,(form l).words e.row a,a.reduced,a.last⟩
def call (l : Launch) (e : Entry) (a : Sample) (n : UInt64) : RepeatReads.Call :=
  ⟨.verifier,n,false,some (draw l e a)⟩
def visit (l : Launch) (e : Entry) (a : Sample) (n : UInt64) : RepeatReads.Visit :=
  ⟨call l e a n,e.row⟩

theorem issued (done : finish c l ns ps packets xs n verify padded reduced last = some r) :
    NativeWorkSchedule.issued ns n.toNat = true := by
  unfold finish at done
  split at done
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at done
    obtain ⟨_,f,_⟩ := done
    exact (Option.ite_none_right_eq_some.mp f).1
  contradiction

theorem recheck (done : finish c l ns ps packets xs n verify padded reduced last = some r)
    (got : VerifierReads.sample l.src n e.row = some a) :
    RepeatReads.replay l ns [call l e a n] e.row.bytes = some [visit l e a n] := by
  obtain ⟨ok,d⟩ := VerifierReads.sample_iff.mp got
  have live := (finished done).2.2.1.launch
  apply (RepeatReads.replay_iff ..).mpr
  refine ⟨live,rfl,by simp [RepeatReads.wire,visit],?_⟩
  intro v mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨issued done,⟨live,ok.nonce,ok.args,ok.verify⟩,?_⟩
  intro z hz
  change some (draw l e a) = some z at hz
  cases Option.some.inj hz
  exact ⟨a,d,rfl,rfl,rfl⟩

theorem match_launch (done : finish c l ns ps packets xs n verify padded reduced last = some r)
    (got : VerifierReads.sample l.src n e.row = some a) :
    e.row = r ∧ e.row.post = r.post ∧ e.row.passed = true ∧
    a.padded = padded ∧ a.reduced = reduced ∧ a.last = last := by
  have ok := recheck done got
  obtain ⟨eq,post,pass,_⟩ := post_state done ok
    (List.mem_singleton_self (visit l e a n)) rfl
  obtain ⟨_,_,_,_,b,db,p,q,z⟩ := finished done
  have da : e.row.sample? l = some a := (VerifierReads.sample_iff.mp got).2
  change e.row = r at eq
  rw [eq,db] at da
  cases Option.some.inj da
  exact ⟨eq,post,pass,p.symm,q.symm,z.symm⟩

theorem suffix {es : List Entry} {bs : List Byte}
    (ok : VerifierReads.audit es e bs = true)
    (mem : l.src.isMemory = true)
    (got : VerifierReads.sample l.src n e.row = some a) :
    bs = bytesOf (es.flatMap (fun x => x.words false) ++
      (0 :: e.row.words ++ VerifierReads.nextWords a.padded)) := by
  have b : e.first = if l.src.isMemory then 6 else 2 := by
    rw [ite_eq_left mem]
    exact (VerifierReads.accounted ok).2.2.1
  have d := (VerifierReads.sample_iff.mp got).2
  rw [FinalizeRead.Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq] at d
  rw [VerifierReads.complete ok,← d.2,VerifierReads.Entry.body,VerifierReads.Entry.padded,b]
  cases src : l.src with
  | memory => rfl
  | lookup => rw [src] at mem; contradiction

theorem combined [DecidableEq J] (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (done : finish c l ns ps packets xs n verify padded reduced last = some r)
    (got : VerifierReads.sample l.src n e.row = some a) :
    let t := Worker.Events.job c (scheduler xs) s
    let u := initialReads c l xs n r
    let rs := records c l [visit l e a n]
    let h := Chronology.seen rs ++ u
    let combined := joined c t u.length [call l e a n]
    verify = e.row.bytes ∧ complete combined h ∧ h = fixed combined ∧
      h.length = 2 + u.length ∧
      ∃ p ∈ ps, p.value = n.toNat ∧ p.lo = e.row.lo ∧ p.hi = e.row.hi ∧
        p.raw = e.row.output 0 ∧ p.passed = e.row.passed := by
  have back := recheck done got
  obtain ⟨_,_,bytes,_,all,history,count⟩ := recorded_rechecks bind role root cores done back
  have val := ((replay_iff ..).mp back).2.2.2 (visit l e a n) (List.mem_singleton_self _)
  have p := (val.issued_probe (finished done).1).2
  exact ⟨bytes.trans (congrArg FinalizeRead.Row.bytes (match_launch done got).1.symm),
    all,history,count,p⟩

#print axioms suffix
#print axioms combined

#print axioms issued
#print axioms recheck
#print axioms match_launch
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReaderReplay
