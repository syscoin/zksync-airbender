import NativeWorkAppDenseResume

/-!
Count all 36 gated draws and the five following correction draws.
The lookup has one continuation. The remaining 53 consist of the
WHIR gate continuations and five calls on their last digests.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseExtended
open RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job State)
open DenseGates (Site Valid Slot)
open DenseDispatch (input concrete)
open DenseControl (controls expose)
open DenseLinks (Plan rootInput children)
open DenseJoint (matchesPlan)
open scoped Classical
noncomputable section
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card

variable {js : List Job} {u : State} {os : List Observation} {xs : List DenseResume.Entry}
variable {v : View} {e ref tape calls reads actions : Words} {l h : Word}
variable {st ev : List NC4.Sparse.Byte} {n : Nat} {f : DenseWhir.Fold}

def task (x : DenseResume.Entry) := (DenseResume.key x.site,DenseResume.added x.mark)

def plan (v : View) (e : Words) (l h : Word) (xs : List DenseResume.Entry) : Plan :=
  (rootInput (DenseGkr.incoming v e) l h,1) :: xs.map task

theorem project (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule) :
    (xs.map DenseResume.Entry.site).map Site.slot = DenseGates.schedule := by
  rw [← DenseResume.sizes.1,← marks,List.map_map,List.map_map]
  rfl

theorem roots (v : View) (e : Words) (l h : Word) (xs : List DenseResume.Entry) :
    (plan v e l h xs).map Prod.fst =
      (DenseGrouped.plan v e l h (xs.map DenseResume.Entry.site)).map Prod.fst := by
  simp only [plan,DenseGrouped.plan,List.map_cons,List.map_map]
  rfl

theorem length (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule)
    (v : View) (e : Words) (l h : Word) :
    (children concrete (plan v e l h xs)).length = 54 := by
  rw [(DenseLinks.lengths _ _).1,plan,List.map_cons,List.sum_cons]
  have eq : (xs.map task).map Prod.snd = DenseResume.schedule.map DenseResume.added := by
    rw [← marks,List.map_map,List.map_map]
    rfl
  rw [eq,DenseResume.sizes.2.1]

def observed (x : DenseResume.Entry) :=
  let s := x.site
  let k := DenseResume.key s
  (∀ j < s.slot.blocks, ∀ t : Fin 8,
    s.raw[8*j+t.val]? = some (DenseLinks.block concrete k j t)) ∧
  ∀ a, x.after = some a →
    a.next.seed.get = DenseLinks.block concrete k s.slot.blocks ∧
    a.delta = Ext.get ((List.ofFn a.next.seed).map reduceRaw) 0 ∧
    s.target.c.actions.take 19 = [2,BitVec.ofNat 32 s.target.c.prior,8] ++
      List.ofFn s.target.seed ++ List.ofFn a.next.seed ∧
    s.target.c.reads.take 11 = VerifierReads.raw 1 (List.ofFn a.next.seed) ∧
    a.next.c.prior = s.target.c.prior+1 ∧ a.next.history = s.target.history ∧
    task x = (k,s.slot.blocks)

theorem linked {i : Nat} {x : DenseResume.Entry}
    (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule)
    (chain : DenseGates.Chain [DenseGates.header v e l h] (xs.map DenseResume.Entry.site) f.s.history)
    (atPos : xs[i]? = some x) :
    Valid x.site ∧ x.site.source.history.length = i+1 ∧ observed x := by
  have m : (xs.map DenseResume.Entry.site)[i]? = some x.site := by rw [List.getElem?_map,atPos]; rfl
  obtain ⟨valid,idx,_⟩ := DenseGates.position chain m
  have good := DenseGates.sizes.2.2.1
  rw [← project marks,List.all_eq_true] at good
  have pos := of_decide_eq_true (good _ (List.mem_map_of_mem (f := Site.slot) (List.mem_of_getElem? m)))
  rw [List.length_singleton,Nat.add_comm] at idx
  refine ⟨valid,idx,fun _ lt t => DenseLinks.recorded valid lt t,?_⟩
  intro a read
  obtain ⟨digest,delta,actions,raw,_,_,prior,history⟩ := DenseResume.fresh valid pos a
  refine ⟨digest,?_,?_,?_,prior,history,?_⟩
  · rw [digest]; exact delta
  · rw [digest]; exact actions
  · rw [digest]; exact raw
  · simp only [task,DenseResume.Entry.mark,read,Option.isSome_some,DenseResume.added,Bool.toNat_true]
    rw [Nat.sub_add_cancel pos]

theorem stream {bs : List NC4.Sparse.Byte} {r : ObservationWire.Stream}
    (check : DenseWhir.replay v e ref tape calls reads actions = some f)
    (jobs : DenseWorkers.inputs f.s st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true) :
    ∃ os l h g y seed xs, ObservationWire.decode bs = some os ∧
      (expose js os concrete).records = os ∧
      DenseGates.Start v e ref tape calls reads actions l h g y seed ∧
      xs.map DenseResume.Entry.mark = DenseResume.schedule ∧
      DenseGates.Chain [DenseGates.header v e l h] (xs.map DenseResume.Entry.site) f.s.history ∧
      (∀ i x, xs[i]? = some x →
        Valid x.site ∧ x.site.source.history.length = i+1 ∧ observed x) ∧
      let p := plan v e l h xs
      DenseGrouped.Drawn p 0 2 (Gkr.draw Blake.hashes (DenseGates.lookup v e l h) 2).1 ∧
      (children concrete p).length = 54 ∧
      DenseGrouped.words js os p ≤ u.issued + 684 ∧
      ∀ extraWords : Nat, (matchesPlan extraWords concrete
        (controls (js.map input) os) os.length p).card * (2^32)^(DenseGrouped.words js os p) =
        Fintype.card (Blocks.Table extraWords) := by
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream ok eof finish
  obtain ⟨l,h,g,y,seed,init,xs,marks,chain⟩ := DenseResume.replay check
  have cover : DenseJoint.Covered concrete (controls (js.map input) os) os.length (plan v e l h xs) := by
    unfold DenseJoint.Covered
    rw [roots]
    exact DenseGrouped.covered jobs steps finish (project marks) chain
  have len := length marks v e l h
  have sub := List.toFinset_card_le (l := children concrete (plan v e l h xs))
  rw [len] at sub
  obtain ⟨_,_,_,card,bound,_⟩ := DenseCharges.totals jobs steps finish
  refine ⟨os,l,h,g,y,seed,xs,decode,(DenseControl.recovery jobs steps finish).1,
    init,marks,chain,fun _ _ m => linked (f := f) marks chain m,?_,len,?_⟩
  · refine ⟨rootInput (DenseGkr.incoming v e) l h,rfl,by decide,?_⟩
    intro j hj t
    rw [DenseLinks.physical]
    exact Statement.draw_at _ _ _ _ hj
  · dsimp only [DenseGrouped.words]
    rw [← card]
    exact ⟨by omega,fun r => DenseJoint.count r cover⟩

#print axioms project
#print axioms roots
#print axioms length
#print axioms linked
#print axioms stream

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseExtended
