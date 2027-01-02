import NativeWorkWorkerSample
import NativeWorkWorkerRecords
import NativeWorkFiniteReturns

/-!
Value replay for the bare starts, events and observations streams. Check
every occurrence against its own index, even on overlapping launches.
This check complements scheduling, role and completeness checks. It cannot
recover a missing record or prove that a stream came from this execution.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.ValueReplay
open Observed
open Blocks.Concrete Blocks.WorkView
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte)
open ProbePacket (Packet)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash Blake.hashes

def digest (seed : Words) (n : UInt64) : Words :=
  List.ofFn (Blake.hashes.hash (seed ++ [BitVec.ofNat 32 n.toNat,
    BitVec.ofNat 32 (n.toNat / 2^32)])).get

def probe (r : StartRow) (p : Packet) : Bool :=
  decide (r.seed.length = 8 ∧ r.bits ≤ 32 ∧
    p.raw = Blake.hashes.hash (r.seed ++ [p.lo,p.hi]) 0 ∧
    p.passed = HashRead.passes p.raw r.bits)

def accepts (rs : List StartRow) (es : List Event) : Observation → Bool
  | .work (.probe i p) =>
    match rs[i]? with
    | some r => probe r p
    | none => false
  | .digest i ws =>
    match es[i]? with
    | some (.verification seed n bits) =>
      decide (seed.length = 8 ∧ bits ≤ 32 ∧ ws = digest seed n)
    | _ => false
  | _ => true

def join (rs : List StartRow) (es : List Event) (os : List Observation) : Option Capture :=
  (some (Capture.mk rs es os)).filter fun t => t.obs.all (accepts t.starts t.events)

def read (st ev : List Byte) (chunks : List (List Byte)) : Option Capture := do
  let (rs,es) ← EventWire.checkPair st ev
  let os ← ObservationWire.batches ObservationWire.initial chunks
  join rs es os

variable {st ev : List Byte} {chunks : List (List Byte)} {t : Capture}
  {i k : Nat} {p : Packet} {ws : Words}

theorem read_iff :
    read st ev chunks = some t ↔
      EventWire.checkPair st ev = some (t.starts,t.events) ∧
      ObservationWire.encode t.obs = some chunks.flatten ∧
      ∀ o ∈ t.obs, accepts t.starts t.events o = true := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,ObservationWire.batches_iff,join,
    Option.filter_eq_some_iff,Option.some.injEq,List.all_eq_true]
  constructor
  · rintro ⟨⟨rs,es⟩,h,os,w,rfl,ok⟩
    exact ⟨h,w,ok⟩
  · rintro ⟨h,w,ok⟩
    exact ⟨_,h,t.obs,w,rfl,ok⟩

theorem rechunk {ds : List (List Byte)} (same : chunks.flatten = ds.flatten) :
    read st ev chunks = read st ev ds := by
  apply Option.ext
  intro t
  rw [read_iff,read_iff,same]

theorem positions (ok : read st ev chunks = some t) :
    (StartWire.refs t.starts).Nodup ∧
    ∀ r ∈ t.starts, ∃ v q u xs ys,
      r.verification = some v ∧ r.report = some q ∧
      t.events[v]? = some (.verification r.seed u r.bits) ∧
      t.events[q]? = some (.search r.seed r.bits xs ys u) := by
  obtain ⟨inv,paired⟩ := EventWire.paired (read_iff.mp ok).1
  exact ⟨(StartWire.inventory_iff.mp inv).2.2,paired⟩

theorem occurrence (ok : read st ev chunks = some t) {o : Observation}
    (hit : ObservationWire.At chunks.flatten k o) :
    t.obs[k]? = some o ∧ accepts t.starts t.events o = true := by
  obtain ⟨_,wire,all⟩ := read_iff.mp ok
  have h := (ObservationWire.at_iff (ObservationWire.decode_iff.mpr wire)).mp hit
  exact ⟨h,all _ (List.mem_of_getElem? h)⟩

theorem probe_at (ok : read st ev chunks = some t)
    (hit : ObservationWire.At chunks.flatten k (.work (.probe i p))) :
    ∃ r, t.starts[i]? = some r ∧ r.seed.length = 8 ∧ r.bits ≤ 32 ∧
      p.raw = Blake.hashes.hash (r.seed ++ [p.lo,p.hi]) 0 ∧
      p.passed = HashRead.passes p.raw r.bits := by
  have h := (occurrence ok hit).2
  cases e : t.starts[i]? with
  | none => simp [accepts,e] at h
  | some r =>
    refine ⟨r,rfl,?_⟩
    simpa only [accepts,e,probe,decide_eq_true_eq] using h

theorem digest_at (ok : read st ev chunks = some t)
    (hit : ObservationWire.At chunks.flatten k (.digest i ws)) :
    ∃ seed n bits, t.events[i]? = some (.verification seed n bits) ∧
      seed.length = 8 ∧ bits ≤ 32 ∧ ws = digest seed n := by
  have h := (occurrence ok hit).2
  cases e : t.events[i]? with
  | none => simp [accepts,e] at h
  | some x =>
    cases x with
    | search => simp [accepts,e] at h
    | verification seed n bits =>
      refine ⟨seed,n,bits,rfl,?_⟩
      simpa only [accepts,e,decide_eq_true_eq] using h

/-- A source is supplied only for a genuinely identified launch. -/
theorem probe_read (ok : read st ev chunks = some t)
    (hit : ObservationWire.At chunks.flatten k (.work (.probe i p)))
    {r : StartRow} (row : t.starts[i]? = some r)
    {l : ProbePacket.Launch} (valid : l.Valid)
    (seed : r.seed = List.ofFn l.seed) (width : r.bits = l.bits) :
    HashRead.Reading.Checked (p.args l) (.probe p.raw p.passed) ∧
      NativeRead (p.args l).request l.src.isMemory .probe (.word p.raw.toNat) := by
  obtain ⟨r',atRow,_,_,raw,flag⟩ := probe_at ok hit
  cases Option.some.inj (atRow.symm.trans row)
  rw [seed] at raw
  rw [width] at flag
  have value : HashRead.Reading.Checked (p.args l) (.probe p.raw p.passed) := ⟨raw,flag⟩
  exact ⟨value,HashRead.native (ProbePacket.valid_args valid p) value⟩

theorem full_digest {a : HashRead.Args} (valid : a.Valid) :
    digest (List.ofFn a.seed) a.nonce = List.ofFn a.root.get := by
  have lo : BitVec.ofNat 32 a.nonce.toNat = a.lo :=
    BitVec.eq_of_toNat_eq valid.low.symm
  have hi : BitVec.ofNat 32 (a.nonce.toNat / 2^32) = a.hi := by
    rw [← valid.high]
    simp
  rw [digest,lo,hi]
  rfl

/-- Only the first word is a public read here, including on failure.
The entire recorded pre-assertion digest is nevertheless checked. -/
theorem verification_read (ok : read st ev chunks = some t)
    {d : HashRead.Block} (hit : ObservationWire.At chunks.flatten k (.digest i (List.ofFn d)))
    {a : HashRead.Args} (valid : a.Valid)
    (event : t.events[i]? = some (.verification (List.ofFn a.seed) a.nonce a.bits)) :
    HashRead.Reading.Checked a (.verify d (HashRead.passes (d 0) a.bits)) ∧
      NativeRead a.request a.src.isMemory .probe (.word (d 0).toNat) := by
  obtain ⟨seed,n,bits,atEvent,_,_,value⟩ := digest_at ok hit
  cases Option.some.inj (atEvent.symm.trans event)
  rw [full_digest valid] at value
  have chk : HashRead.Reading.Checked a (.verify d (HashRead.passes (d 0) a.bits)) :=
    ⟨List.ofFn_inj.mp value,rfl⟩
  exact ⟨chk,HashRead.native valid chk⟩

section
open ObservationWire.Sample

private theorem sample_issues (sid base : Nat) (small : sid < 2) :
    ((ops sid base).map Observation.work).all (accepts ObservationWire.Sample.trace.starts events) = true := by
  apply List.all_eq_true.mpr
  intro o mem
  obtain ⟨op,hop,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨w,j⟩,pair,h⟩ := List.mem_flatMap.mp hop
  have atJ : raw[j]? = some w := List.mem_zipIdx_iff_getElem?.mp pair
  have lt : j < 114 := lengths.1 ▸ (List.getElem?_eq_some_iff.mp atJ).choose
  have eq : w = WorkerSample.computed j :=
    Option.some.inj (atJ.symm.trans (WorkerSample.word_at j lt))
  subst w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · have row : ∃ r : StartRow, ObservationWire.Sample.trace.starts[sid]? = some r ∧ r.seed = seed ∧ r.bits = 9 := by
      rcases (by omega : sid = 0 ∨ sid = 1) with rfl | rfl
      · exact ⟨_,rfl,rfl,rfl⟩
      · exact ⟨_,rfl,rfl,rfl⟩
    obtain ⟨r,atRow,key,width⟩ := row
    simp only [accepts,atRow,probe,key,width,decide_eq_true_eq,packet]
    refine ⟨rfl,by decide,?_,?_⟩
    · unfold WorkerSample.computed WorkerSample.work
      rw [Nat.div_eq_of_lt (by omega : j < 2^32)]
      rfl
    · rw [WorkerSample.passes_at j lt]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
  · rfl

/-- All 228 actual probe positions, three digest records and intervening
controls are accepted. No recomputation of 228 hashes in one kernel
invocation is needed, since the two loops share the checked word list. -/
theorem sample (same : chunks.flatten = bytes) :
    read startBytes EventWire.Tests.bytes chunks = some ObservationWire.Sample.trace := by
  apply read_iff.mpr
  rw [same]
  refine ⟨EventWire.Tests.sample.1,ObservationWire.decode_iff.mp decoded,?_⟩
  apply List.all_eq_true.mp
  change observations.all (accepts ObservationWire.Sample.trace.starts events) = true
  simp only [observations,run,List.all_append,List.all_cons,List.all_nil,
    sample_issues 0 0 (by decide),sample_issues 1 234 (by decide)]
  decide +kernel

end

/-- These are ten LE32 words, with the low limb first. The last two
inputs share the high limb. The second has zero low limb. -/
theorem nonce_vectors :
    digest [0,1,2,3,4,5,6,7] 4294967295 =
      [2959807207,462837673,32493310,415772666,2862804851,2194428009,132126406,3173483733] ∧
    digest [0,1,2,3,4,5,6,7] 4294967296 =
      [978958291,3321593211,624448376,878703731,3012959868,2711746401,820682926,759100642] ∧
    digest [0,1,2,3,4,5,6,7] 4294967297 =
      [917723956,3693215282,2616150804,2548853592,1887843554,1157056354,1476381475,874518968] := by
  decide +kernel

/-- A failed standalone check between two successful verifications.
There is no claim that width nine is a configured protocol source. -/
theorem recorded_failure :
    accepts [] [.verification [0,1,2,3,4,5,6,7] 0 9]
      (.digest 0 (List.ofFn WorkerSample.failure.output)) = true ∧
    HashRead.passes (WorkerSample.failure.output 0) 9 = false ∧
    accepts [] [.verification [0,1,2,3,4,5,6,7] 0 9]
      (.digest 0 (List.ofFn WorkerSample.winner.output)) = false := by
  decide +kernel

open NativeReceiptBudget NativeChain
open scoped Classical

/-- Only the existing result can be released. This model deliberately
excludes re-execution on rejection or sampling another input. -/
def publish (ok : Bool) (x : Outcome) : Outcome :=
  { x with result := if ok then x.result else none }

theorem published_wrong (v : Release) (ok : Bool) (x : Outcome) :
    wrong v (publish ok x) ↔ ok = true ∧ wrong v x := by
  cases ok <;> simp [wrong,publish]

theorem counted {C : Type} (v : Release) (coins : Finset C) (impl : C → Outcome)
    (audit : C → Bool) :
    (coins.filter fun c => wrong v (publish (audit c) (impl c))).card ≤
      (coins.filter fun c => wrong v (impl c)).card := by
  apply Finset.card_le_card
  intro c h
  obtain ⟨mem,bad⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨mem,((published_wrong _ _ _).mp bad).2⟩

section
open SuffixProjection (label labels)

def recorded : Observation → Option (Nat × Words)
  | .digest i ws => some (i,ws)
  | _ => none

def expected : Nat → List Event → List (Nat × Words)
  | _,[] => []
  | j,.verification seed n _ :: es => (j,digest seed n) :: expected (j+1) es
  | j,.search .. :: es => expected (j+1) es

private def recover (es : List Event) : Nat ⊕ Nat → Option (Nat × Words)
  | .inl _ => none
  | .inr j =>
    match es[j]? with
    | some (.verification seed n _) => some (j,digest seed n)
    | _ => none

private theorem recover_at (ok : read st ev chunks = some t) {o : Observation} (mem : o ∈ t.obs) :
    recorded o = (label o).bind (recover t.events) := by
  cases o with
  | digest j words =>
    obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp mem
    have hit := (ObservationWire.at_iff (ObservationWire.decode_iff.mpr
      (read_iff.mp ok).2.1)).mpr atK
    obtain ⟨seed,n,bits,pos,_,_,rfl⟩ := digest_at ok hit
    simp only [recorded,label,Option.bind_some,recover,pos]
  | _ => rfl

private theorem collect (es : List Event) {j : Nat} {tail : List Event}
    (drop : es.drop j = tail) :
    (labels j tail).filterMap (recover es) = expected j tail := by
  induction tail generalizing j with
  | nil => rfl
  | cons e tail ih =>
    have atJ : es[j]? = some e := by
      have h := congrArg (fun l => l[0]?) drop
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using h
    have next : es.drop (j+1) = tail := by
      rw [← List.drop_drop,drop]
      rfl
    cases e with
    | verification =>
      simp only [labels,expected,List.filterMap_cons,recover,atJ]
      exact congrArg (List.cons _) (ih next)
    | search => exact ih next

/-- The label check supplies completeness and multiplicity. A check on
the values of records that happen to be present would not suffice. -/
theorem all_digests (ok : read st ev chunks = some t)
    (complete : t.obs.filterMap label = labels 0 t.events) :
    t.obs.filterMap recorded = expected 0 t.events := by
  rw [← collect t.events List.drop_zero,← complete,List.filterMap_filterMap]
  exact List.filterMap_congr (fun _ mem => recover_at ok mem)

/-- Keep the full terminal and prefix validators. Check the values on
the very same capture, with no choice of another reader or another run. -/
def checked {J : Type} [DecidableEq J] (release : Bool) (buf : V33.Guest.Buf)
    (files : ReleaseStream.Files) (reader steps starts suffix events obs : ByteArray)
    (det : Bool) (hs : List (Hint J)) :=
  (WorkerRecords.combined release buf files reader steps starts suffix events obs det hs).filter
    fun r => r.2.1.obs.all (accepts r.2.1.starts r.2.1.events)

open ArchiveReader (bytes)
variable {J : Type} [DecidableEq J] {release det : Bool} {buf : V33.Guest.Buf}
  {files : ReleaseStream.Files} {reader steps starts suffix events obs : ByteArray}
  {z : CursorEvidence.Recording} {hs : List (Hint J)} {fs : List (Frame J)}

theorem checked_iff (pieces : chunks.flatten = bytes obs) :
    checked release buf files reader steps starts suffix events obs det hs = some (z,t,fs) ↔
      WorkerRecords.combined release buf files reader steps starts suffix events obs det hs =
        some (z,t,fs) ∧ read (bytes starts) (bytes events) chunks = some t := by
  rw [checked,Option.filter_eq_some_iff,read_iff,pieces]
  constructor
  · rintro ⟨ok,all⟩
    obtain ⟨paired,decoded,_⟩ := WorkerRecords.complete ok
    exact ⟨ok,paired,ObservationWire.decode_iff.mp decoded,List.all_eq_true.mp all⟩
  · rintro ⟨ok,_,_,all⟩
    exact ⟨ok,List.all_eq_true.mpr all⟩

theorem complete_digests
    (ok : checked release buf files reader steps starts suffix events obs det hs = some (z,t,fs)) :
    t.obs.filterMap recorded = expected 0 t.events := by
  obtain ⟨full,values⟩ := (checked_iff (chunks := [bytes obs]) (by simp)).mp ok
  exact all_digests values (WorkerRecords.complete full).2.2.1

end

#print axioms read_iff
#print axioms rechunk
#print axioms positions
#print axioms occurrence
#print axioms probe_at
#print axioms digest_at
#print axioms probe_read
#print axioms full_digest
#print axioms verification_read
#print axioms sample
#print axioms nonce_vectors
#print axioms recorded_failure
#print axioms published_wrong
#print axioms counted
#print axioms all_digests
#print axioms checked_iff
#print axioms complete_digests
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.ValueReplay
