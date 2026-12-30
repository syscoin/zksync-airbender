import NativeWorkAppDenseDrawReceipt

/-!
Identify the frame indices of each continuation from the verifier
schedule. The prefix sum advances by calls, with no distinct-key
premise and no special case for the five separate corrections.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawSlices
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDispatch (Oracle)
open DenseLinks (Plan links children path)
open DenseDrawOrder (Advances)
variable {ws tape : Words} {ds : Advances} {f : DenseWhir.Fold}

def cursor (p : Plan) (i : Nat) := ((p.take i).map Prod.snd).sum

theorem position (H : Oracle) {p : Plan} {i : Nat} {a : Words × Nat}
    (atPos : p[i]? = some a) {j : Nat} (lt : j < a.2) :
    (children H p)[cursor p i+j]? = some (path H a.1 (j+1)) := by
  induction p generalizing i with
  | nil => simp at atPos
  | cons b p ih =>
    change (links H b.1 b.2 ++ children H p)[_]? = _
    cases i with
    | zero =>
      cases Option.some.inj atPos
      have short : j < (links H a.1 a.2).length := by rw [(DenseLinks.widths ..).1];exact lt
      simp only [cursor,List.take_zero,List.map_nil,List.sum_nil,Nat.zero_add]
      rw [List.getElem?_append_left short,links,List.getElem?_map,List.getElem?_range lt]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at atPos
      have eq : cursor (b::p) (i+1)+j = (links H b.1 b.2).length + (cursor p i+j) := by
        rw [cursor,List.take_succ_cons,List.map_cons,List.sum_cons,(DenseLinks.widths ..).1,
          Nat.add_assoc,cursor]
      rw [eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact ih atPos

theorem inRows {a : Words × Nat} {i j : Nat} {p : Plan} {lead : List Words}
    (ok : DenseDrawWire.read 77 ws = some ds)
    (keys : ds.map Prod.snd = lead ++ children concrete p) (len : lead.length = 24)
    (pos : p[i]? = some a) (lt : j < a.2) :
    let r := 24 + (cursor p i+j)
    (ws.drop (17*r+1)).take 8 = path concrete a.1 (j+1) ∧
    (ws.drop (17*r+9)).take 8 = List.ofFn (DenseLinks.block concrete a.1 (j+1)) := by
  intro r
  have rd : (ds.map Prod.snd)[r]? = some (path concrete a.1 (j+1)) := by
    rw [keys,List.getElem?_append_right (by dsimp [r];omega),
      show r-lead.length = cursor p i+j by dsimp [r];omega]
    exact position concrete pos lt
  rw [List.getElem?_map] at rd
  obtain ⟨row,hit,eq⟩ := Option.map_eq_some_iff.mp rd
  have e := (DenseDrawWire.atIndex ok hit).2
  rw [eq] at e
  exact e


def scheduleAt (i : Nat) : Nat :=
  ((DenseResume.schedule.take i).map DenseResume.added).sum

theorem index {xs : List DenseResume.Entry}
    (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule) (i : Nat) :
    cursor (xs.map DenseExtended.task) i = scheduleAt i := by
  rw [cursor,scheduleAt,← marks,← List.map_take,← List.map_take,List.map_map,List.map_map]
  rfl

theorem every {v : View} {e ref calls reads actions : Words}
    (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (ok : DenseDrawWire.demand f tape ws = some ds) :
    ∃ xs : List DenseResume.Entry, xs.map DenseResume.Entry.mark = DenseResume.schedule ∧
      ∀ i x, xs[i]? = some x → DenseGates.Valid x.site ∧ x.site.source.history.length = i+1 ∧ DenseExtended.observed x ∧
        ∀ j < DenseResume.added x.mark,
          let r := 24 + (scheduleAt i+j)
          let k := DenseResume.key x.site
          (ws.drop (17*r+1)).take 8 = path concrete k (j+1) ∧
          (ws.drop (17*r+9)).take 8 = List.ofFn (DenseLinks.block concrete k (j+1)) := by
  obtain ⟨l,h,_,_,_,xs,_,marks,_,ins,_,_,sites⟩ := DenseDrawPlan.replay rep
  obtain ⟨rd,inputs⟩ := DenseDrawWire.accepted ok
  rw [ins] at inputs
  refine ⟨xs,marks,?_⟩
  intro i x pos
  obtain ⟨valid,past,obs⟩ := sites i x pos
  refine ⟨valid,past,obs,?_⟩
  intro j lt
  have entry : (xs.map DenseExtended.task)[i]? = some (DenseExtended.task x) := by
    rw [List.getElem?_map,pos];rfl
  have frame := inRows rd inputs (DenseDrawPlan.start ..).1 entry (j := j) lt
  rw [index marks] at frame
  exact frame

#print axioms position
#print axioms inRows
#print axioms index
#print axioms every

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawSlices
