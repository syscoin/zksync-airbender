import NativeWorkAppDenseTicket

/-!
Separate the visible query seed from the choice of winner. The
contest may return any permitted stored winner. It contributes
no eight-word keys to the list against which the reply is tested.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePreRace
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
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseDomain (oracle)
open DenseEightLog (Bound)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseHarvest (answer)
open DenseBeforeFresh (pause)
open DenseChainPrice (extend)
open DenseAffineBase (leaves)
open DenseBaseComplete (view)
open DenseSerialFFT (columns)
attribute [local irreducible] DenseOutside.run DenseContest.search DenseDepot.build
attribute [local irreducible] DenseSerialFFT.columns DenseWhir.update Gkr.draw
open DenseExposure (seen)
open DenseCountReply (visit)
open DenseDriver (partialKey)
attribute [local irreducible] DenseJournal.tables
local notation "dec6" => Host.Tower.decode
def before (f : Leaves) (j : Masks.Job) (v : View) (e : Words) : DenseHop.Path :=
  nextCall (DenseDepot.build f) fun img =>
  nextCall (DenseOutside.run j (DenseBaseCall.input v img) e) fun o =>
    DenseJournal.fixed (DenseQueryCall.launch j o)

def run (jobs : Masks.Jobs) (v : View) (e : Words) :=
  before (leaves jobs) (jobs 6) (view (columns jobs) v) e

def race (a : Policy) : Option Seed → DenseHop.Path
  | none => DenseJournal.fixed none
  | some s => nextCall (DenseContest.search (DenseRace.spec s) a) fun r =>
      DenseJournal.fixed ((answer r).map Prod.snd)

variable {f : Leaves} {m : Nat} {v : View} {e : Words}

theorem checked (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (j : Masks.Job) :
    Checked m (before f j v e) := by
  apply DenseJournal.compose (DenseDepot.checked width (by omega))
  intro img
  refine DenseJournal.compose (DenseOutside.checked j ?_ space)
    (fun _ => DenseJournal.constant ..)
  simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
  omega

theorem bounded (width : ∀ i, (f i).length = 64) (length : e.length = 42)
    (v : View) (j : Masks.Job) :
    Bound 24 (before f j v e) := by
  refine DenseEightLog.bind (n := 24) (DenseEightTrees.depot width) ?_
  intro img
  have len : (DenseLookup.header (DenseBaseCall.input v img) e).length ≠ 8 := by
    simp only [DenseLookup.header,List.length_append,length]
    omega
  exact DenseEightLog.bind (DenseEightBudget.outside len j) fun _ => DenseEightLog.fixed 0 _

theorem split_call (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) :
    DenseBeforeChain.before f a j v e = nextCall (before f j v e) (race a) := by
  have eq (o : DenseOutside.Output) :
      DenseBeforeChain.launch a j o = race a (DenseQueryCall.launch j o) := by
    unfold DenseBeforeChain.launch
    cases DenseQueryCall.launch j o <;> rfl
  funext H
  simp only [DenseBeforeChain.before,before,nextCall,DenseJournal.fixed,eq,
    List.append_assoc,List.append_nil]

theorem unchanged (p : DenseHop.Path) (a : Policy) (H : Oracle) :
    keys (nextCall p (race a) H).log = keys (p H).log := by
  have empty : ∀ opt, DenseEightLog.keep (race a opt H).log = [] := by
    intro opt
    apply List.eq_nil_of_length_eq_zero
    have h : Bound 0 (race a opt) := by
      cases opt with
      | none => exact DenseEightLog.fixed 0 _
      | some s =>
        exact DenseEightLog.bind (DenseEightLog.contest _ _) (fun _ => DenseEightLog.fixed 0 _)
    exact Nat.eq_zero_of_le_zero (h H).2
  unfold keys nextCall
  dsimp only
  rw [show ∀ x y, DenseEightLog.keep (x ++ y) = DenseEightLog.keep x ++ DenseEightLog.keep y
    from fun _ _ => List.filter_append _ _,empty,List.append_nil]

theorem extract {p : DenseHop.Path} {a : Policy} {H : Oracle}
    (h : DenseHop.repeatAt (nextCall p (race a)) H) :
    ∃ s i d, (p H).value = some s ∧
      answer (DenseContest.search (DenseRace.spec s) a H).value = some (i,d) ∧
      List.ofFn (H (DenseDispatch.key (DenseRace.spec s) i)) ∈ keys (p H).log := by
  obtain ⟨d,win,found⟩ := h
  rw [unchanged] at found
  simp only [nextCall] at win
  cases start : (p H).value with
  | none => rw [start,race] at win; cases win
  | some s =>
    simp only [start,race,nextCall,DenseJournal.fixed] at win
    obtain ⟨⟨i,u⟩,ans,eq⟩ := Option.map_eq_some_iff.mp win
    change u = d at eq
    subst u
    have ret := (DenseContest.returned (show 21 ≤ 32 by decide) ans).1
    rw [ret,DenseCascade.lanes] at found
    exact ⟨s,i,d,rfl,ans,found⟩
#print axioms checked
#print axioms bounded
#print axioms split_call
#print axioms unchanged
#print axioms extract

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePreRace
