import NativeWorkTranscriptSteps

/-! One return, one verifier read log and one ordered transcript.
The registered form uses the existing program identity check. The
certificate never reuses the archival identity for a deployed receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptCertificate
open V33.Guest (Buf)
open ReleaseStream (Report Files)
open NC4.Sidecar (Words)
open TranscriptSteps (Action reads transition)
open WhirLocal.Draws (WordsRead)
open ArchiveReader (bytes)
attribute [local irreducible] TranscriptSteps.check TranscriptRead.run ReleaseStream.check

structure Certificate where
  report : Report
  draws : WordsRead
  actions : List Action
  last : Words

def validate (release : Bool) (wire : Buf) (f : Files) (rs ss : ByteArray) :
    Option Certificate := do
  let (r,d) ← TranscriptRead.run release wire f (bytes rs)
  let (as,t) ← TranscriptSteps.check r.a.stream rs ss
  return ⟨r,d,as,t⟩

variable {wire : Buf} {release : Bool} {f : Files} {rs ss : ByteArray} {c : Certificate}

theorem accepted (ok : validate release wire f rs ss = some c) :
    TranscriptRead.run release wire f (bytes rs) = some (c.report,c.draws) ∧
    TranscriptSteps.check c.report.a.stream rs ss = some (c.actions,c.last) := by
  simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨r,d,h,as,t,v,w⟩ := ok
  cases Option.some.inj w
  exact ⟨h,v⟩

theorem identity (ok : validate true wire f rs ss = some c) :
    ReleaseStream.release wire f = some c.report :=
  TranscriptRead.registered (accepted ok).1

theorem return_and_actions (ok : validate release wire f rs ss = some c) :
    ReleaseStream.check wire f = some c.report ∧
    GkrReads.localCheck wire c.report (bytes rs) = true ∧
    WhirLocal.Draws.inspect c.report.tr.retained (bytes rs) = some c.draws ∧
    c.actions.length = 1894 ∧ reads c.actions = 350 ∧
    bytes rs = NC4.Sparse.bytesOf (c.actions.flatMap Action.read) ∧
    bytes ss = NC4.Sparse.bytesOf (TranscriptSteps.steps 0 c.actions) ∧
    TranscriptSteps.run c.report.a.stream 0 [] c.actions = some c.last := by
  obtain ⟨h,v⟩ := accepted ok
  obtain ⟨r,g,_⟩ := TranscriptRead.coupled h
  obtain ⟨_,shape,rbytes,sbytes,run,_⟩ := TranscriptSteps.evidence v
  have z := of_decide_eq_true shape
  exact ⟨r,g,(TranscriptRead.accepted h).2.2,z.1,z.2.1,rbytes,sbytes,run⟩

theorem work (ok : validate release wire f rs ss = some c)
    (pre post : List Action) (r : FinalizeRead.Row)
    (atCheck : c.actions = pre ++ .verify r :: post) :
    let w := c.report.a.stream
    ∃ u, TranscriptSteps.run w 0 [] pre = some u ∧
      List.ofFn r.seed = (TranscriptSteps.initial w (reads pre)).getD u ∧
      TranscriptSteps.digestOf (List.ofFn r.seed ++ [r.lo,r.hi]) = List.ofFn r.output ∧
      r.passed = true ∧ TranscriptSteps.run w (reads pre + 1) (List.ofFn r.output) post = some c.last := by
  have v := (accepted ok).2
  rw [atCheck] at v
  exact TranscriptSteps.checked_work v

#print axioms accepted
#print axioms identity
#print axioms return_and_actions
#print axioms work
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptCertificate
