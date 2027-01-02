import NativeWorkCursorEvidence
import NativeWorkGkrVisible
import NativeWorkWhirVisible

/-! Compare both challenge windows on one recorder. The physical
check needs no journal or artificial keys. Using an external journal
requires a common caller, its visible history and both port checks. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.VisibleRecording
open V33.Guest (Buf)
open ArchiveReader (bytes)
open CursorEvidence (Recording)
open WhirLocal NativeSampler WorkView WorkStops.CPU
open ReleaseStream (Files)
open GkrVisible (schedule selected routing ports window comparePorts)
attribute [local irreducible] CursorEvidence.validate GkrVisible.schedule
  WhirLocal.Visible.join WhirLocal.Visible.check TerminalChecks.validate TranscriptSteps.check

def check (x : Recording) (rs ss suffix : ByteArray) : Option Request := do
  if schedule x.terminal.cert.actions (bytes ss) then
    let _ ← WhirLocal.Visible.join x.terminal rs suffix
    WhirLocal.Visible.check x.terminal
  else none

variable {release : Bool} {wire : Buf} {files : Files} {rs ss starts suffix : ByteArray}
  {x : Recording} {q : Request}

theorem parts (ok : CursorEvidence.validate release wire files rs ss starts suffix = some x)
    (h : check x rs ss suffix = some q) :
    GkrVisible.replay release wire files rs ss =
      some (x.terminal.cert.report,x.terminal.cert.draws,x.terminal.calls,
        x.terminal.cert.actions,x.terminal.cert.last) ∧
    WhirLocal.Visible.join x.terminal rs suffix = some x.window ∧
    WhirLocal.Visible.check x.terminal = some q := by
  obtain ⟨term,suf,_⟩ := CursorEvidence.accepted ok
  obtain ⟨cert,g,_⟩ := TerminalChecks.accepted term
  unfold check at h
  split at h
  · rename_i yes
    obtain ⟨w,joined,matched⟩ := Option.bind_eq_some_iff.mp h
    have eq : x.window = w := by
      unfold WhirLocal.Visible.join at joined
      simp only [suf,Option.bind_eq_bind,Option.bind_some] at joined
      split at joined
      · exact Option.some.inj joined
      contradiction
    exact ⟨GkrVisible.replay_iff.mpr ⟨g,(TranscriptCertificate.accepted cert).2,yes⟩,
      eq.symm ▸ joined,matched⟩
  contradiction

theorem physical (ok : CursorEvidence.validate release wire files rs ss starts suffix = some x)
    (h : check x rs ss suffix = some q) :
    GkrVisible.compareGkr (selected x.terminal.cert.actions)
      x.terminal.cert.report.a.stream (bytes rs) = true ∧
    x.terminal.cert.draws = WhirLocal.Visible.projected q ∧
    x.window.events[4]?.bind WhirLocal.Visible.eventKey = some q ∧
    x.window.observations[8]? = some (.event (x.window.total-68+4)) := by
  obtain ⟨g,joined,m⟩ := parts ok h
  have t := (CursorEvidence.accepted ok).1
  obtain ⟨_,_,_,_,w⟩ := WhirLocal.Visible.accepted t m
  have e := WhirLocal.Visible.cpu_request t w joined
  exact ⟨(GkrVisible.checked (J := Unit) g).2.2.1,w.payload,e.2.1,e.2.2.1⟩

variable {J K : Type} [DecidableEq J]

theorem linked (ok : CursorEvidence.validate release wire files rs ss starts suffix = some x)
    (h : check x rs ss suffix = some q) (s : Scenario J K)
    (f : Composition.VectorTable J) (history : Seen J) (sl : Packing.Slots J)
    (src : GkrVisible.Source J) (off : Nat)
    (seen : visible s (Bridge.trace s f) = history)
    (gkr : comparePorts (window off (ports src history)) (selected x.terminal.cert.actions) = true)
    (whir : WhirLocal.Visible.associate (mode s) s.next history sl (WhirLocal.Visible.projected q) = true) :
    BudgetProjection.Linked s f (routing src off) sl wire x.terminal.cert.report
      x.terminal.cert.draws x.terminal.cert.actions x.terminal.cert.last rs ss := by
  obtain ⟨g,_,m⟩ := parts ok h
  have t := (CursorEvidence.accepted ok).1
  obtain ⟨_,_,_,_,w⟩ := WhirLocal.Visible.accepted t m
  have calls := ((GkrVisible.checked g).2.2.2 src off history).mpr gkr
  exact (WhirLocal.Visible.linked t w seen whir (routing src off) calls).1

#print axioms parts
#print axioms physical
#print axioms linked
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.VisibleRecording
