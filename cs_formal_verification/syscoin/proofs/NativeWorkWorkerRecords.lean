import NativeWorkObservationWire
import NativeWorkEventWire
import NativeWorkSuffixProjection

/-! A single set of buffers for the worker scan and the terminal certificate.
The three raw files are supplied independently. Re-encoding binds every byte
even if an event was never referenced by a successful search. The terminal
profile permits only consecutive searches and the verifier suffix. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.WorkerRecords
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
open Ledger.NativeAdaptiveOracle.WorkStops.CPU (workers)
open Observed SuffixProjection
open NC4.Sparse (Byte)
open ArchiveReader (bytes)
open CursorEvidence (Recording)
open RetainedEpilogue.Unified
attribute [local irreducible] EventWire.decode ObservationWire.decode
  CursorEvidence.validate Observed.validate SuffixProjection.attach

variable {st ev ob : List Byte} {t : Capture}
  {J K : Type} {det : Bool} {hs : List (Hint J)} {fs : List (Frame J)}

def read (starts events obs : List Byte) : Option Capture :=
  (EventWire.decode events).bind fun es => ObservationWire.capture starts es obs

theorem read_iff :
    read st ev ob = some t ↔
      StartWire.inventory t.events.length st = some t.starts ∧
      EventWire.encode t.events = some ev ∧ ObservationWire.encode t.obs = some ob := by
  simp only [read,Option.bind_eq_some_iff,ObservationWire.capture_iff,EventWire.decode_iff]
  constructor
  · rintro ⟨_,h,i,rfl,o⟩
    exact ⟨i,h,o⟩
  · rintro ⟨i,h,o⟩
    exact ⟨_,h,i,rfl,o⟩

theorem unique (ok : read st ev ob = some t) {s e o : List Byte}
    (again : read s e o = some t) : st = s ∧ ev = e ∧ ob = o := by
  obtain ⟨i,h,w⟩ := read_iff.mp ok
  obtain ⟨i',h',w'⟩ := read_iff.mp again
  exact ⟨Option.some.inj ((StartWire.inventory_iff.mp i).1.symm.trans
    (StartWire.inventory_iff.mp i').1), Option.some.inj (h.symm.trans h'),
    Option.some.inj (w.symm.trans w')⟩

def scan [DecidableEq J] (det : Bool) (hs : List (Hint J)) (st ev ob : List Byte) := do
  let t ← read st ev ob
  let fs ← Observed.validate det hs t
  return (t,fs)

theorem scan_iff [DecidableEq J] :
    scan det hs st ev ob = some (t,fs) ↔
      read st ev ob = some t ∧ Observed.validate det hs t = some fs := by
  simp [scan,Option.bind_eq_some_iff]

theorem exact_scan [DecidableEq J] (ok : scan det hs st ev ob = some (t,fs)) :
    EventWire.checkPair st ev = some (t.starts,t.events) ∧
    EventWire.replay det hs st ev t.obs = some (t,fs) ∧
    ObservationWire.replay det hs st t.events ob = some (t,fs) := by
  obtain ⟨r,v⟩ := scan_iff.mp ok
  obtain ⟨i,h,w⟩ := read_iff.mp r
  have both := EventWire.replay_iff.mpr ⟨h,i,rfl,v⟩
  exact ⟨EventWire.replay_pair both,both,ObservationWire.replay_iff.mpr
    ⟨ObservationWire.capture_iff.mpr ⟨i,rfl,w⟩,v⟩⟩

theorem sample :
    read ObservationWire.Sample.startBytes EventWire.Tests.bytes
      ObservationWire.Sample.bytes = some ObservationWire.Sample.trace := by
  unfold read
  rw [EventWire.Tests.sample.2.1]
  exact ObservationWire.Sample.assembled.1

variable {release : Bool} {buf : V33.Guest.Buf} {files : ReleaseStream.Files}
  {reader steps starts suffix events obs : ByteArray} {z : Recording}

def combined [DecidableEq J] (release : Bool) (buf : V33.Guest.Buf)
    (files : ReleaseStream.Files) (reader steps starts suffix events obs : ByteArray)
    (det : Bool) (hs : List (Hint J)) := do
  let z ← CursorEvidence.validate release buf files reader steps starts suffix
  let t ← read (bytes starts) (bytes events) (bytes obs)
  guard (attach t z)
  let fs ← Observed.validate det hs (before t)
  return (z,t,fs)

theorem combined_iff [DecidableEq J] :
    combined release buf files reader steps starts suffix events obs det hs = some (z,t,fs) ↔
    CursorEvidence.validate release buf files reader steps starts suffix = some z ∧
    read (bytes starts) (bytes events) (bytes obs) = some t ∧ attach t z = true ∧
    Observed.validate det hs (before t) = some fs := by
  simp [combined,Option.bind_eq_some_iff,guard]

theorem complete [DecidableEq J]
    (ok : combined release buf files reader steps starts suffix events obs det hs = some (z,t,fs)) :
    EventWire.checkPair (bytes starts) (bytes events) = some (t.starts,t.events) ∧
    ObservationWire.decode (bytes obs) = some t.obs ∧
    t.obs.filterMap label = labels 0 t.events ∧
    (before t).events.length = 2 * t.starts.length ∧
    (StartWire.refs t.starts ++ List.range' (before t).events.length 68).Perm
      (List.range t.events.length) := by
  obtain ⟨cert,r,a,v⟩ := combined_iff.mp ok
  obtain ⟨_,e,w⟩ := read_iff.mp r
  obtain ⟨wire,paired⟩ := (attach_iff cert).mp a
  obtain ⟨n,p,_⟩ := cursor cert a
  refine ⟨EventWire.checkPair_iff.mpr ⟨e,paired⟩,ObservationWire.decode_iff.mpr w,
    whole_log (det := det) (hs := hs) (fs := fs) wire ?_,n,p⟩
  unfold Observed.validate at v
  split at v
  · exact Observed.flat (Option.filter_eq_some_iff.mp v).1
  · contradiction

theorem fixed_calls [DecidableEq J] {g : Scenario J K}
    (keys : ∀ j, Hint.search j ∈ hs → Worker.Binding j.c g workers)
    (ok : combined release buf files reader steps starts suffix events obs det hs = some (z,t,fs)) :
    Observed.Evidence g det hs (before t) fs ∧
    ∀ i, i < 68 → ∃ pre r post, z.terminal.cert.actions = pre ++ .verify r :: post ∧
      (pre.filterMap SuffixWire.work).length = i ∧
      (VerifierSuffix.rows z.entries z.memory)[i]? = some r ∧ Located t i r ∧
      Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  obtain ⟨cert,_,a,v⟩ := combined_iff.mp ok
  exact ⟨Observed.validated keys v,(cursor cert a).2.2.2⟩

#print axioms read_iff
#print axioms unique
#print axioms scan_iff
#print axioms exact_scan
#print axioms sample
#print axioms combined_iff
#print axioms complete
#print axioms fixed_calls
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.WorkerRecords
