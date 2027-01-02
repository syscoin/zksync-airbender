import NativeWorkAppDenseStrata

/-!
Specialize the count to the standalone job with serial CPU layout.
Use the projected opening bytes at the checkpoint. Earlier comparison
inputs must be fixed by the checkpoint. The matching conditions for
a separately supplied verifier receipt are stated explicitly.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJobCut
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseBeforeFresh (Stage pause)
open DenseBoundary (base)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseDispatch (Oracle concrete)
open DenseContest (Policy)
open DenseFreshMass (Selector)
open DenseReceived (Session Verified)
open DenseTerminal (Rows)
open Polynomial
open scoped Classical
attribute [local irreducible] DenseBaseCall.run DenseWhir.ordered DenseBeforeFresh.pause
attribute [local irreducible] DenseBeforeFresh.before DenseBaseComplete.view DenseSerialFFT.columns
attribute [local irreducible] Host.Tower.decode DenseWhir.fresh DenseWireShift.fromWire
local notation "dec6" => Host.Tower.decode
noncomputable section

structure Comparison where
  rows : Rows
  old : Fold
  alpha : Elem
  outside : Words
  data : Words

def prior (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :=
  pause (DenseAffineBase.leaves jobs) a (jobs 6)
    (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e

def bytes (jobs : Masks.Jobs) (b : Stage) :=
  (DenseBeforeFresh.before (DenseAffineBase.leaves jobs) b.image b.query).payload

def raw : DenseCheckpoint.State → Words
  | .halt _ => []
  | .ready _ _ _ xs _ => xs

def pick (jobs : Masks.Jobs) (early : Stage → Comparison) : Selector :=
  fun u =>
    let p := early u.value
    DenseWireShift.fromWire p.rows base p.old [p.alpha] p.outside p.data
      (raw u.value.query) ((bytes jobs u.value).getD [])

def aligned (jobs : Masks.Jobs) (early : Stage → Comparison) (b : Stage) (s : Session) :=
  let p := early b
  p.rows = DenseFirstRound.targetTable s jobs ∧
  p.old = {s.next with s := p.old.s} ∧
  p.alpha = gamma s.foldSeed ∧
  p.outside = s.opening.outside ∧ p.data = s.opening.data ∧
  (∃ o w n, b.query = .ready o w n s.opening.raw s.opening.x.seed) ∧
  bytes jobs b = some (DenseWireShift.cut base s.opening)

variable {v : View} {e ref tape calls reads actions : Words} {a : Policy} {m : Nat}
  {jobs : Masks.Jobs} {early : Stage → Comparison} {u : Fold} {s : Session}

theorem selection {q : DenseJournal.Entry Stage} (eq : aligned jobs early q.value s) :
    pick jobs early q = DenseWireBase.actual s jobs := by
  obtain ⟨table,old,alpha,outside,data,⟨o,w,n,ready⟩,wire⟩ := eq
  unfold pick
  dsimp only
  rw [wire,Option.getD_some,table,old,alpha,outside,data,ready,raw]
  unfold DenseWireBase.actual DenseWireShift.received DenseWireShift.fromWire
  rfl

theorem draw (h : Verified v e ref tape calls reads actions u s) (n : Nat) :
    dec6 (DenseAnswerCut.reply concrete n s.opening.raw s.opening.x.seed).delta = dec6 s.opening.d := by
  rw [DenseAnswerCut.draw,h.receipt.draw.lane]
  rfl

theorem actual (h : Verified v e ref tape calls reads actions u s)
    (eq : aligned jobs early (prior jobs a v e concrete).value s) :
    let q := prior jobs a v e concrete
    let r := DenseBaseCall.run (DenseAffineBase.leaves jobs) a (jobs 6)
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e concrete
    ∃ pkt, DenseAnswerCut.issued r.value = some pkt ∧
      r.log = q.log ++ [.full (DenseShift.key s.opening.x) (concrete (DenseShift.key s.opening.x))] ∧
      r.value.payload = some (DenseWireShift.cut base s.opening) ∧
      (pick jobs early q).eval (dec6 pkt.delta) =
        DenseAffineBase.gap (DenseFirstRound.targetTable s jobs) s.post := by
  have sel := selection (q := prior jobs a v e concrete) eq
  obtain ⟨_,_,_,_,_,⟨o,w,n,ready⟩,wire⟩ := eq
  unfold prior at ready
  obtain ⟨ret,log,_,_⟩ := DenseAnswerCut.sent ready
  have projected := (DenseBeforeFresh.cut (DenseAffineBase.leaves jobs) a (jobs 6)
    (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e concrete).2
  refine ⟨_,ret,log,(congrArg DenseBeforeFresh.Wire.payload projected).trans wire,?_⟩
  rw [sel,draw h]
  exact DenseWireShift.evaluate (DenseWireShift.base h.receipt) _

theorem total (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10)
    (early : Stage → Comparison) (d : Nat) :
    let q := prior jobs a v e
    let p := pick jobs early
    (DenseStrata.target m (DenseAffineBase.leaves jobs) a (jobs 6)
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e d p).card * (2^32)^6 ≤
      729 * d * (DenseAcrossTables.reached m q d 6 p).card +
        (DenseStrata.repeats m q d 6 p).card * (2^32)^6 := by
  apply DenseStrata.all_tables _ _ room
  · exact DenseGather.width _
  · unfold DenseBaseComplete.view
    change v.tops.length + e.length + 128 ≤ m+10
    omega

#print axioms selection
#print axioms draw
#print axioms actual
#print axioms total

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJobCut
