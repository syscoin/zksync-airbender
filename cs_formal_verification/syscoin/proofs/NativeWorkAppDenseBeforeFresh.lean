import NativeWorkAppDenseCheckpoint

/-!
Isolate the last fresh read of the base call, including the complete
initial forest and all worker probes on the earlier side of the cut.
The emitted opening bytes depend only on the earlier side, even for
ordinary tables giving different last answers or repeated requests.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBeforeFresh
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
open DenseJournal (Call Checked nextCall)
open DenseDispatch (Oracle)
open DensePaths (Leaves)
open DenseContest (Policy)
open DenseCheckpoint (query)
attribute [local irreducible] DenseDepot.build DenseQueryCall.run DenseCheckpoint.query
attribute [local irreducible] DenseCheckpoint.prepare DenseWhir.ordered DensePruning.emit
local notation "dec6" => Host.Tower.decode
structure Stage where
  image : DenseDepot.Image
  query : DenseCheckpoint.State

def pause (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) : Call Stage :=
  nextCall (DenseDepot.build f) fun img =>
  nextCall (DenseCheckpoint.query a j (DenseBaseCall.input v img) e) fun q =>
  DenseJournal.fixed ⟨img,q⟩

def finish (f : Leaves) (p : Stage) :=
  nextCall (DenseCheckpoint.close p.query) fun q =>
  DenseJournal.fixed (DenseBaseCall.append f p.image q)

def issue : DenseCheckpoint.State → Option Words
  | .halt _ => none
  | .ready _ _ _ _ last => some (List.ofFn last)

def suffix (H : Oracle) (p : Stage) : DensePrior.Log :=
  match issue p.query with
  | none => []
  | some k => [.full k (H k)]

structure Wire where
  words : Words
  payload : Option Words

def capture (r : DenseBaseCall.Output) : Wire := ⟨r.prior.words,r.payload⟩

def before (f : Leaves) (img : DenseDepot.Image) : DenseCheckpoint.State → Wire
  | .halt q => capture (DenseBaseCall.append f img q)
  | .ready p _ n raw _ =>
    let qs := DenseWhir.ordered DenseBoundary.base raw
    ⟨p.words ++ [DenseDispatch.low n,DenseDispatch.high n],
      DensePruning.emit qs (qs.map (DenseRetrieval.get f img)) []⟩

variable {v : View} {e : Words} {m : Nat} {f : Leaves}

theorem checked (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) :
    Checked m (pause f a j v e) := by
  apply DenseJournal.compose (DenseDepot.checked width (by omega))
  intro img
  refine DenseJournal.compose (DenseCheckpoint.checked a j ?_ space)
    (fun _ => DenseJournal.constant ..)
  simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
  omega

theorem factor (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) :
    DenseBaseCall.run f a j v e = nextCall (pause f a j v e) (finish f) := by
  funext H
  unfold DenseBaseCall.run
  simp only [← DenseCheckpoint.resume,pause,finish,nextCall,DenseJournal.fixed,
    List.append_assoc,List.append_nil]

theorem tail (f : Leaves) (H : Oracle) (p : Stage) :
    (finish f p H).log = suffix H p ∧
    capture (finish f p H).value = before f p.image p.query := by
  obtain ⟨img,q⟩ := p
  cases q <;> exact ⟨rfl,rfl⟩

theorem cut (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    let p := pause f a j v e H
    let r := DenseBaseCall.run f a j v e H
    r.log = p.log ++ suffix H p.value ∧
    capture r.value = before f p.value.image p.value.query := by
  dsimp only
  rw [factor]
  exact ⟨congrArg (_ ++ ·) (tail f H _).1,(tail f H _).2⟩

theorem agreement (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) (H G : Oracle)
    (fits : DenseDriver.Fits G (pause f a j v e H).log) :
    let p := pause f a j v e H
    let u := DenseBaseCall.run f a j v e H
    let z := DenseBaseCall.run f a j v e G
    pause f a j v e G = p ∧
    u.log = p.log ++ suffix H p.value ∧ z.log = p.log ++ suffix G p.value ∧
    capture u.value = capture z.value ∧
    DenseBaseCall.transmitted u.value = DenseBaseCall.transmitted z.value := by
  have equal := (checked width room space a j).replay H G fits
  obtain ⟨one,x⟩ := cut f a j v e H
  obtain ⟨two,y⟩ := cut f a j v e G
  rw [← equal] at two y
  have same := x.trans y.symm
  exact ⟨equal.symm,one,two,same,
    congrArg (fun z : Wire => z.words ++ z.payload.getD []) same⟩

#print axioms checked
#print axioms factor
#print axioms tail
#print axioms cut
#print axioms agreement

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBeforeFresh
