import NativeWorkStartWire
import NativeWorkSuffixWire
import NativeWorkTerminalChecks

/-! The terminal marker and every absolute digest ID can move together
without changing the independent reader. For captures consisting of
completed searches followed by the terminal verifier, the start rows
supply a separate check of that cursor. Unrelated verifier calls in the
prefix require a different inventory and are rejected by this profile. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CursorEvidence
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Observed (StartRow)
open ArchiveReader (bytes)
open V33.Guest (Buf)
open VerifierReads (Entry)
open ReleaseStream (Files)
attribute [local irreducible] StartWire.inventory SuffixWire.check TerminalChecks.validate

structure Recording where
  terminal : TerminalChecks.Result
  window : VerifierSuffix.Window
  entries : List Entry
  memory : Entry
  starts : List StartRow

def prefixOK (n : Nat) (rs : List StartRow) : Bool :=
  decide (n = 2 * rs.length + 68 ∧
    (StartWire.refs rs).mergeSort (· ≤ ·) = List.range (2 * rs.length))

def validate (release : Bool) (wire : Buf) (f : Files)
    (rs ss starts suffix : ByteArray) : Option Recording := do
  let t ← TerminalChecks.validate release wire f rs ss
  let (w,es,m) ← SuffixWire.check rs suffix
  let rows ← StartWire.inventory w.total (bytes starts)
  if prefixOK w.total rows then some ⟨t,w,es,m,rows⟩ else none

variable {release : Bool} {wire : Buf} {f : Files} {rs ss starts suffix : ByteArray}
  {x : Recording}

theorem accepted (ok : validate release wire f rs ss starts suffix = some x) :
    TerminalChecks.validate release wire f rs ss = some x.terminal ∧
    SuffixWire.check rs suffix = some (x.window,x.entries,x.memory) ∧
    StartWire.inventory x.window.total (bytes starts) = some x.starts ∧
    prefixOK x.window.total x.starts = true := by
  simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨t,a,w,es,m,b,st,c,h⟩ := ok
  split at h
  · next pass =>
    cases Option.some.inj h
    exact ⟨a,b,c,pass⟩
  contradiction

theorem complete (ok : validate release wire f rs ss starts suffix = some x) :
    x.window.total = 2 * x.starts.length + 68 ∧
    (StartWire.refs x.starts ++ List.range' (2 * x.starts.length) 68).Perm
      (List.range x.window.total) := by
  obtain ⟨n,s⟩ := of_decide_eq_true (accepted ok).2.2.2
  refine ⟨n,?_⟩
  rw [n,List.range_add,← s]
  exact (List.mergeSort_perm _ _).symm.append_right _

theorem coordinates (ok : validate release wire f rs ss starts suffix = some x) :
    (bytes starts).length = x.starts.length * 52 ∧
    26 * (x.window.total - 68) = (bytes starts).length ∧
    suffix = SuffixWire.reference x.window.total
      (x.terminal.cert.actions.filterMap SuffixWire.work) := by
  obtain ⟨t,w,inv,_⟩ := accepted ok
  have pass := (TerminalChecks.accepted t).1
  have sz := StartWire.decoded_length (StartWire.decode_iff.mpr (StartWire.inventory_iff.mp inv).1)
  have total := (complete ok).1
  exact ⟨sz,by omega,(SuffixWire.step_window w (TranscriptCertificate.accepted pass).2).2.2⟩

theorem no_shift (ok : validate release wire f rs ss starts suffix = some x)
    {other : ByteArray} {y : Recording}
    (also : validate release wire f rs ss starts other = some y) :
    x.window.total = y.window.total ∧ suffix = other := by
  obtain ⟨_,p,v⟩ := coordinates ok
  obtain ⟨_,q,w⟩ := coordinates also
  have a := (complete ok).1
  have b := (complete also).1
  have n : x.window.total = y.window.total := by omega
  have same := Option.some.inj ((accepted ok).1.symm.trans (accepted also).1)
  rw [v,w,n,same]
  exact ⟨rfl,rfl⟩

theorem identity (ok : validate true wire f rs ss starts suffix = some x) :
    ReleaseStream.release wire f = some x.terminal.cert.report :=
  TerminalChecks.registered (accepted ok).1

#print axioms accepted
#print axioms complete
#print axioms coordinates
#print axioms no_shift
#print axioms identity

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CursorEvidence
