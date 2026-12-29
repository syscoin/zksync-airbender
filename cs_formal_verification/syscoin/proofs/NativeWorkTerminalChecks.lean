import NativeWorkTranscriptCertificate
import NativeWorkGkrDigestSteps
import NativeWorkWhirContinuation

/-! Check the first GKR digest window and the continuation of both WHIR
recordings on the very same return, reader and chronological transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalChecks
open V33.Guest (Buf)
open ReleaseStream (Files)
open ArchiveReader (bytes)
open WhirLocal
open RetainedEpilogue.Unified
attribute [local irreducible] TranscriptCertificate.validate TranscriptRead.run
  GkrDigestSteps.inspect Continuation.decode Continuation.check ReleaseStream.check

structure Result where
  cert : TranscriptCertificate.Certificate
  calls : List GkrReads.Call
  phases : Continuation.Both

def validate (release : Bool) (wire : Buf) (f : Files) (rs ss : ByteArray) : Option Result := do
  let c ← TranscriptCertificate.validate release wire f rs ss
  let calls ← GkrDigestSteps.inspect c.report (bytes rs) (bytes ss)
  let phases ← Continuation.decode false c.report.tr.retained
  if Continuation.check c.report.tr.retained phases (bytes rs) then
    some ⟨c,calls,phases⟩
  else none

variable {release : Bool} {wire : Buf} {f : Files} {rs ss : ByteArray} {x : Result}

theorem accepted (ok : validate release wire f rs ss = some x) :
    TranscriptCertificate.validate release wire f rs ss = some x.cert ∧
    GkrDigestSteps.run release wire f (bytes rs) (bytes ss) =
      some (x.cert.report,x.cert.draws,x.calls) ∧
    Continuation.decode false x.cert.report.tr.retained = some x.phases ∧
    Continuation.check x.cert.report.tr.retained x.phases (bytes rs) = true := by
  simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨c,first,calls,second,phases,third,last⟩ := ok
  split at last
  · next check =>
    cases Option.some.inj last
    refine ⟨first,?_,third,check⟩
    have h := (TranscriptCertificate.accepted first).1
    simp only [GkrDigestSteps.run,h,Option.bind_eq_bind,Option.bind_some,second]
    rfl
  · contradiction

theorem registered (ok : validate true wire f rs ss = some x) :
    ReleaseStream.release wire f = some x.cert.report :=
  TranscriptCertificate.identity (accepted ok).1

theorem aligned (ok : validate release wire f rs ss = some x) :
    (∃ s : GkrOrigin.Site x.cert.report.tr.events 0,
      GkrDigestSteps.Bound x.cert.report (bytes rs) (bytes ss) x.calls s) ∧
    ∃ a c l b, Continuation.Aligned x.cert.report x.phases a c l b (bytes rs) := by
  obtain ⟨v,g,d,h⟩ := accepted ok
  obtain ⟨s,row,_⟩ := GkrDigestSteps.associated g
  exact ⟨⟨s,row⟩,Continuation.terminal (TranscriptCertificate.return_and_actions v).1 d h⟩

theorem counts (ok : validate release wire f rs ss = some x) :
    x.phases.firstJobs.length = 29 ∧ x.phases.secondJobs.length = 31 ∧
    (x.phases.main.flatMap Continuation.Frame.opened).length = 243 ∧
    (x.phases.delegated.phases.flatMap Continuation.Frame.opened).length = 239 := by
  obtain ⟨_,a,c,l,b,h⟩ := aligned ok
  exact ⟨h.firstCount,h.secondCount,h.laterOpenings⟩

#print axioms accepted
#print axioms registered
#print axioms aligned
#print axioms counts

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalChecks
