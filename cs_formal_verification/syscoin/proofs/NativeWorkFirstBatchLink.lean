import NativeWorkFirstBatch
import NativeWorkFirstBatchSource

/-!
The independent first-request files must agree with the dispatch tape.
Derive the agreement from the two decoders on the original bytes. The
terminal comparison still requires its own reader and registration.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FirstBatch
open NC4.Sidecar (Words)
open NC4.Sparse (bytesOf wordsOf)
open ReducedReader.BankReadback
open ReducedReader.BankReadback.ParentCapture
open ReducedLimits (Left)

variable {U B K A D : Type} [DecidableEq U]
variable {i : Input U B K A D} {d : Disk} {l : Left} {r : Run U D}
  {req : FirstBatchSource.Request} {files : ReducedSource.Inputs}
  {f : ParentCapture.File} {s : ReducedReader.BankReadback.Source}
  {z : ParentCapture.Layout} {ys : FirstBatchSource.Series}

/-- Independently accepted sections cannot disagree on the input tape.
No pre-dispatch equality or correspondence of the two parsers is assumed. -/
theorem request_match (ok : authorize i d l = some r)
    (found : FirstBatchSource.checkSources req d.parent files = some (f,s,z,ys)) :
    f = r.data.pair.parent ∧
    requestCheck req.idLE64 req.wordsLE32 d.app = true ∧
    wordsOf req.wordsLE32 = some i.b.guest.tape ∧
    req.wordsLE32.length = 15544 ∧
    f.frames = r.data.info.history.frames := by
  have c := FirstBatchSource.covered found
  have raw := (authorized ok).raw
  have same := Option.some.inj (c.parent.symm.trans (acquired raw).file)
  subst f
  obtain ⟨lab,_,_,_,p,pos,_,tape,len,_⟩ := FirstBatchSource.selection c.request
  have call := (ordinal c.aligned pos).2.2.1
  obtain ⟨⟨x,first,_,_,file,words⟩,_,_⟩ := FirstBatch.dispatch ok
  rw [List.getElem?_map,call,Option.map_some] at first
  have eq := Option.some.inj first
  have bytes : req.wordsLE32 = x.tape := tape.trans (congrArg (fun a => a.tape) eq)
  refine ⟨rfl,(requestCheck_iff _ _ _).mpr ⟨?_,bytes.trans file⟩,?_,len,
    (identifiers raw).2.2.2.2⟩
  · exact lab
  · rw [bytes,words]

theorem different_request (ok : authorize i d l = some r)
    (diff : requestCheck req.idLE64 req.wordsLE32 d.app = false) :
    FirstBatchSource.check req d.parent files = none := by
  cases h : FirstBatchSource.check req d.parent files with
  | none => rfl
  | some out =>
    obtain ⟨a,b,c,ds⟩ := out
    have rejected := (request_match ok (FirstBatchSource.checked h).1).2.1
    rw [diff] at rejected
    contradiction

/-- Regenerated commitments and terminal authorization refer to the
same history, including the producer body used by the subsequent call. -/
theorem same_bridge {j : Input U B K A Words} {out : Run U Words}
    (ok : authorize j d l = some out)
    (found : FirstBatchSource.check req d.parent files = some (f,s,z,ys))
    (book : OpeningTrace.Book) (trial : Ledger.NativeReceiptBudget.Trial Nat) :
    f = out.data.pair.parent ∧ j.b.app.id = 1 ∧
    req.wordsLE32 = bytesOf j.b.app.nd ∧
    j.b.app.nd.length = 3886 ∧
    bytesOf (ReducedCommitment.proposed s z (FirstBatchSource.capsOf ys)) =
      s.bridge.input.tape ∧
    ∃ a b c rest, rowsOf (context j book trial) = a :: b :: c :: rest ∧
      a.task = .app ∧ b.task = .unrolled a.product.body ∧ c.task = .bridge b.product.body ∧
      f.frames[0]? = some (a.frame 1) ∧
      wordsOf s.fromCall.input.tape = some (j.m.fsv.input .unrolled a.product.body) ∧
      wordsOf s.bridge.input.tape = some (j.m.fsv.input .bridge b.product.body) := by
  obtain ⟨src,bridge⟩ := FirstBatchSource.checked found
  have eq := (request_match ok src).1
  subst f
  obtain ⟨id,_,tape,len,hist⟩ :=
    FirstBatchSource.application_input src (association ok book trial)
  exact ⟨rfl,id,tape,len,bridge,hist⟩

#print axioms request_match
#print axioms different_request
#print axioms same_bridge
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FirstBatch
