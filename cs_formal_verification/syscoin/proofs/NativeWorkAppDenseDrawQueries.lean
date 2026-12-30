import NativeWorkAppDenseDrawChain
import NativeWorkAppDenseDrawSlices

/-!
Recover the fifth work digest continuations from the actual verifier
entry, including the correction after the last query block. The row
indices count ordinary draws only.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawQueries
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDispatch (Oracle)
open DenseDrawSlices (scheduleAt)
open DenseDrawOrder (Advances)
open DenseLinks (path)
variable {ws tape e ref calls reads actions : Words} {v : View} {f : DenseWhir.Fold}
variable {ds : Advances} {xs : List DenseResume.Entry}

theorem firstMark (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule) :
    ∃ x, xs[3]? = some x ∧ x.site.slot.blocks = 31 ∧ x.after.isSome = true ∧
      DenseResume.added x.mark = 31 ∧ scheduleAt 3 = 0 := by
  have e := congrArg (fun l : List DenseResume.Mark => l[3]?) marks
  change (xs.map DenseResume.Entry.mark)[3]? = DenseResume.schedule[3]? at e
  rw [List.getElem?_map] at e
  have actual : DenseResume.schedule[3]? = some (⟨.queries,21,31⟩,true) := by decide +kernel
  rw [actual] at e
  obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp e
  refine ⟨x,hit,congrArg (fun a : DenseResume.Mark => a.1.blocks) eq,
    congrArg Prod.snd eq,?_,by decide +kernel⟩
  rw [eq]
  rfl

def input (ws : Words) (i : Nat) := (ws.drop (17*i+1)).take 8
def output (ws : Words) (i : Nat) := (ws.drop (17*i+9)).take 8

theorem identified (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (ok : DenseDrawWire.demand f tape ws = some ds) :
    ∃ (x : DenseResume.Entry) (a : DenseResume.Extra x.site),
      DenseGates.Valid x.site ∧ x.site.source.history.length = 4 ∧
      x.site.slot.blocks = 31 ∧ x.after = some a ∧
      (∀ j < 31, input ws (24+j) = path concrete (DenseResume.key x.site) (j+1) ∧
        output ws (24+j) = List.ofFn (DenseLinks.block concrete (DenseResume.key x.site) (j+1))) ∧
      output ws 54 = List.ofFn a.next.seed ∧
      a.delta = Ext.get ((output ws 54).map reduceRaw) 0 := by
  obtain ⟨xs,marks,all⟩ := DenseDrawSlices.every rep ok
  obtain ⟨x,hit,count,extra,added,start⟩ := firstMark marks
  obtain ⟨valid,past,obs,rows⟩ := all 3 x hit
  obtain ⟨a,after⟩ := Option.isSome_iff_exists.mp extra
  have frames := rows 30 (by omega)
  obtain ⟨digest,delta,_⟩ := obs.2 a after
  rw [count] at digest
  rw [start] at frames
  have last : output ws 54 = List.ofFn a.next.seed := by
    rw [digest];exact frames.2
  refine ⟨x,a,valid,past,count,after,?_,last,by rw [last];exact delta⟩
  · intro j lt
    rw [start] at rows
    simpa only [Nat.zero_add,input,output] using rows j (by omega)


def queryKeys (ws : Words) := (List.range 31).map fun i => input ws (24+i)

theorem queryBlock (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (ok : DenseDrawWire.demand f tape ws = some ds) :
    ∃ (x : DenseResume.Entry) (a : DenseResume.Extra x.site),
      DenseGates.Valid x.site ∧ x.site.source.history.length = 4 ∧
      x.after = some a ∧ x.site.slot.blocks = 31 ∧
      (∀ j < 31, ∀ t : Fin 8, x.site.raw[8*j+t.val]? = (input ws (24+j))[t.val]?) ∧
      queryKeys ws = DenseLinks.links concrete (DenseResume.key x.site) 31 ∧
      a.delta = Ext.get ((output ws 54).map reduceRaw) 0 := by
  obtain ⟨x,a,valid,len,count,after,rows,_,delta⟩ := identified rep ok
  refine ⟨x,a,valid,len,after,count,?_,?_,delta⟩
  · intro j lt t
    have raw := DenseLinks.recorded valid (show j < x.site.slot.blocks by omega) t
    rw [raw,(rows j lt).1,DenseLinks.path,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact t.isLt)]
    rw [List.getElem_ofFn]
    rfl
  · exact List.map_congr_left (fun j mem => (rows j (List.mem_range.mp mem)).1)

theorem publicRequests (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (ok : DenseDrawWire.demand f tape ws = some ds) :
    ∃ k : Words, k.length = 10 ∧ (∀ i, DenseDrawTree.offer
        (DenseDrawChain.build (List.ofFn (concrete k)) 31)
        (DenseDrawTree.answers concrete ((queryKeys ws).take i)) = (queryKeys ws)[i]?) ∧
      (∀ i < 31, output ws (24+i) = List.ofFn (concrete (input ws (24+i)))) := by
  obtain ⟨x,a,_,_,_,_,rows,_⟩ := identified rep ok
  let k := DenseResume.key x.site
  have keys : queryKeys ws = DenseLinks.links concrete k 31 :=
    List.map_congr_left (fun j mem => (rows j (List.mem_range.mp mem)).1)
  refine ⟨k,by simp [k,DenseResume.key,DenseLinks.rootInput],?_,?_⟩
  · rw [keys]
    exact DenseDrawChain.online concrete k 31
  · intro i lt
    rw [(rows i lt).1,(rows i lt).2]
    rfl

#print axioms firstMark
#print axioms identified
#print axioms queryBlock
#print axioms publicRequests

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawQueries
