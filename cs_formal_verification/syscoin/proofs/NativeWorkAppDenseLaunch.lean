import NativeWorkAppDensePassage

/-!
Compose the honest physical job with the ordinary-table experiment.
A stopped prefix cannot launch the batch. The search uses the last
generated seed and the same table, including on repeated addresses.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLaunch
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle)
open DenseJournal (Call Checked nextCall)
open DensePassage (Return Reaches Physical)
open DenseStandard (Context)
open Blocks.Concrete
open scoped Classical
local notation "dec6" => Host.Tower.decode

def gkr (a : Masks.Job) (v : View) (e : Words) : Call Return :=
  nextCall (DenseWindow.registered a v e) fun r =>
    DenseJournal.fixed (DensePassage.complete ⟨a,v.tops,e⟩ r)

def after (r : Return) : Call (Return × Option DenseDriver.Result) :=
  match r.status with
  | .stopped .. => DenseJournal.fixed (r,none)
  | .ready s =>
    nextCall (DenseJournal.search ⟨s.seed,11⟩) fun w => DenseJournal.fixed (r,some w)

def launch (a : Masks.Job) (v : View) (e : Words) := nextCall (gkr a v e) after

variable (a : Masks.Job) (v : View) (e : Words) {n : Nat}

theorem checked (room : (DenseLookup.header v e).length ≤ n+10) :
    Checked n (launch a v e) := by
  unfold launch gkr
  apply DenseJournal.compose
  · apply DenseJournal.compose
    · exact DenseCausal.checked _ _ _ _ _ room
    · exact fun _ => DenseJournal.constant ..
  · intro r
    unfold after
    split
    · exact DenseJournal.constant ..
    · exact DenseJournal.compose (DenseJournal.worker ..) (fun _ => DenseJournal.constant ..)

theorem all_tables (room : (DenseLookup.header v e).length ≤ n+10) :
    let p := launch a v e
    (∑ path ∈ DenseJournal.paths n p, DenseJournal.weight n path) =
      Fintype.card (Blocks.Table n) :=
  DenseJournal.conservation (checked a v e room)

theorem stopped (H : Oracle) (k : Nat) (why : DenseCubic.Halt)
    (h : (gkr a v e H).value.status = .stopped k why) :
    launch a v e H = ⟨((gkr a v e H).value,none),(gkr a v e H).log⟩ := by
  simp only [launch,nextCall,after,h,DenseJournal.fixed,List.append_nil]

theorem issued (H : Oracle) (s : Layer)
    (h : (gkr a v e H).value.status = .ready s) :
    let p := gkr a v e H
    let w := DenseJournal.search ⟨s.seed,11⟩ H
    launch a v e H = ⟨(p.value,some w.value),p.log ++ w.log⟩ := by
  simp only [launch,nextCall,after,h,DenseJournal.fixed,List.append_nil]

noncomputable section

theorem through (d : Masks.Jobs) (H : Oracle) (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138) :
    Reaches (gkr (d 6) v e H).value 9294 (Physical ⟨d,v.tops,e⟩) := by
  apply DensePassage.all (c := ⟨d,v.tops,e⟩)
    (r := (DenseWindow.registered (d 6) v e H).value) top
  have h := DenseWindow.standard d e v H len
  dsimp only at h
  unfold Reaches
  cases he : (DenseWindow.registered (d 6) v e H).value.status with
  | ready s =>
    rw [he] at h
    exact ⟨h.2.2.2,h.2.1,h.1⟩
  | stopped =>
    rw [he] at h
    exact h.2.2

theorem physical {s : Layer} {c : Context} (h : Physical c s) :
    ((s.claims.take 32).map dec6) =
      (List.range 32).map fun j => NativeSampler.Layer.interp
        (DenseAddress.physical c.d j) (s.point.map dec6) := by
  apply List.ext_getElem
  · simp [h.1]
  intro j hj lt
  have h32 : j < 32 := by simpa using lt
  have h34 : j < s.claims.length := by rw [h.1]; omega
  have val := h.2 ⟨j,h32⟩
  simp only [List.getElem?_eq_getElem h34,Option.getD_some] at val
  rw [List.getElem_map,List.getElem_take,List.getElem_map,List.getElem_range]
  exact val

theorem batch {s : Layer} {c : Context} (h : Physical c s) (gamma : Elem) :
    dec6 (Ext.dot (s.claims.take 32) (Whir.powers gamma 32)) =
      Reduction.dot ((List.range 32).map fun j => NativeSampler.Layer.interp
        (DenseAddress.physical c.d j) (s.point.map dec6)) ((Whir.powers gamma 32).map dec6) := by
  rw [Reduction.inner,physical h]

#print axioms checked
#print axioms all_tables
#print axioms stopped
#print axioms issued
#print axioms through
#print axioms physical
#print axioms batch

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLaunch
