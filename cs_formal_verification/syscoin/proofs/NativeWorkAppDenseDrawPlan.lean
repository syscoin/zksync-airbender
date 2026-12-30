import NativeWorkAppDenseDrawClock

/-!
Recover ordinary hash inputs in call order from the checked standalone
component. The first work digest supplies block zero. Its continuation
is followed by the 23 GKR advances. Seeded absorptions are internal.
Account for the WHIR correction separately after each nonterminal draw.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPlan
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete

open DenseLinks (links children)
open DenseDriver (partialKey Exposure)
open DenseDispatch (Oracle)
open DenseJournal (nextCall)
open DenseAbsorbs (Frame Op)
open DenseGates (header)
open DenseWhir (Work)
open DensePrior (Log)
attribute [local irreducible] DenseCascade.program DenseCascade.draw DenseAbsorbs.plan
attribute [local irreducible] DenseGkr.incoming DenseWhir.replay

def direct (H : Oracle) (xs : Log) : Prop :=
  ∀ x ∈ xs, (partialKey x).length = 8 ∧ x = .full (partialKey x) (H (partialKey x))

theorem drawn (s : Seed) (n : Nat) (H : Oracle) :
    direct H (DenseCascade.draw s n H).log := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [DenseCascade.draw]; exact fun _ h => by cases h
  | one => rw [DenseCascade.draw]; exact fun _ h => by cases h
  | more n _ ih =>
    rw [DenseCascade.draw]
    simp only [nextCall,DenseJournal.read,DenseJournal.fixed,List.append_nil,List.singleton_append]
    intro x h
    rcases List.mem_cons.mp h with eq | tail
    · subst x
      exact ⟨List.length_ofFn,rfl⟩
    · exact ih _ x tail

theorem program (s : Frame) (ks : List Op) (H : Oracle) :
    direct H (DenseCascade.program s ks H).log := by
  induction ks generalizing s with
  | nil => rw [DenseCascade.program]; exact fun _ h => by cases h
  | cons k ks ih =>
    rw [DenseCascade.program]
    simp only [DenseCascade.absorb,nextCall,DenseJournal.fixed,List.append_nil]
    intro x h
    rcases List.mem_append.mp h with a | b
    · exact drawn _ _ _ x a
    · exact ih _ x b

def root (w : Work) := w.pre ++ [w.lo,w.hi]

def afterLookup (w : Work) (tape : Words) (H : Oracle) : Frame :=
  let first := List.ofFn (H (root w))
  ⟨(DenseJournal.read first H).value,tape.drop 138,3⟩

def gkr (w : Work) (tape : Words) (H : Oracle) :=
  DenseCascade.program (afterLookup w tape H) DenseAbsorbs.plan H

def stage (w : Work) (tape : Words) (H : Oracle) :=
  List.ofFn (H (root w)) :: (gkr w tape H).log.map partialKey

def tail (ws : List Work) : DenseLinks.Plan :=
  (ws.map root).zip (DenseResume.schedule.map DenseResume.added)

def inputs (tape : Words) (H : Oracle) : List Work → List Words
  | [] => []
  | w :: ws => stage w tape H ++ children H (tail ws)

theorem start (w : Work) (tape : Words) (H : Oracle) :
    (stage w tape H).length = 24 ∧ ∀ k ∈ stage w tape H, k.length = 8 := by
  obtain ⟨_,len,_⟩ := DenseCascade.transcript (afterLookup w tape H) H
  refine ⟨by rw [stage,List.length_cons,List.length_map,gkr,len],?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with eq | hit
  · rw [eq,List.length_ofFn]
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp hit
    exact (program _ _ _ x m).1

theorem origin (v : View) (e tape : Words) (l h : Word) :
    afterLookup (header v e l h) tape concrete =
      ⟨DenseAbsorbs.incoming v e l h,tape.drop 138,3⟩ := by
  have first : concrete (root (header v e l h)) = (DenseGates.lookup v e l h).get :=
    DenseLinks.physical _ _ _ 0
  rw [afterLookup,first]
  have same : ∀ k, (DenseJournal.read k concrete).value = Blake.hashes.hash k := by
    intro k
    rw [← DenseCascade.honest]
    rfl
  rw [same]
  rfl

theorem absorbed (v : View) (e tape : Words) (l h : Word) :
    (gkr (header v e l h) tape concrete).value = DenseAbsorbs.prefixRun v e tape l h := by
  rw [gkr,origin,(DenseCascade.link ..).1,DenseCascade.honest]
  rfl

variable {v : View} {e ref tape calls reads actions : Words}
variable {l h : Word} {f : DenseWhir.Fold} {xs : List DenseResume.Entry}

theorem trailing (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule) :
    tail ((xs.map DenseResume.Entry.site).map DenseGates.Site.work) =
      xs.map DenseExtended.task := by
  rw [tail,← marks]
  clear marks
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,ih]
    rfl

theorem match_history (marks : xs.map DenseResume.Entry.mark = DenseResume.schedule)
    (chain : DenseGates.Chain [header v e l h] (xs.map DenseResume.Entry.site) f.s.history)
    (H : Oracle) :
    inputs tape H f.s.history.reverse =
      stage (header v e l h) tape H ++ children H (xs.map DenseExtended.task) := by
  rw [DenseGates.history chain,List.reverse_singleton,List.singleton_append,inputs,trailing marks]

theorem dimensions (ok : DenseWhir.replay v e ref tape calls reads actions = some f)
    (H : Oracle) :
    (inputs tape H f.s.history.reverse).length = 77 ∧
    ∀ k ∈ inputs tape H f.s.history.reverse, k.length = 8 := by
  obtain ⟨l,h,_,_,_,_,xs,marks,chain⟩ := DenseResume.replay ok
  have extra : ((xs.map DenseExtended.task).map Prod.snd).sum = 53 := by
    rw [← DenseResume.sizes.2.1,← marks,List.map_map,List.map_map]
    rfl
  rw [match_history marks chain,List.length_append,(start ..).1,(DenseLinks.lengths ..).1,extra]
  refine ⟨rfl,fun a ha => ?_⟩
  exact (List.mem_append.mp ha).elim ((start ..).2 a) ((DenseLinks.lengths ..).2 a)

theorem replay (ok : DenseWhir.replay v e ref tape calls reads actions = some f) :
    ∃ l h g p seed, ∃ xs : List DenseResume.Entry, DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      xs.map DenseResume.Entry.mark = DenseResume.schedule ∧
      DenseGates.Chain [header v e l h] (xs.map DenseResume.Entry.site) f.s.history ∧
      inputs tape concrete f.s.history.reverse =
        stage (header v e l h) tape concrete ++ children concrete (xs.map DenseExtended.task) ∧
      reads = DenseGates.lookupRead v e l h ++
        (gkr (header v e l h) tape concrete).value.reads ++ g.rest.reads ∧
      actions = (gkr (header v e l h) tape concrete).value.actions ++ g.rest.actions ∧
      ∀ i x, xs[i]? = some x → DenseGates.Valid x.site ∧
        x.site.source.history.length = i+1 ∧ DenseExtended.observed x := by
  obtain ⟨l,h,g,p,seed,init,xs,marks,chain⟩ := DenseResume.replay ok
  obtain ⟨_,rd,act⟩ := DenseAbsorbs.prefix_match init.front init.lo init.hi
  refine ⟨l,h,g,p,seed,xs,init,marks,chain,match_history marks chain concrete,?_,?_,
    fun _ _ pos => DenseExtended.linked marks chain pos⟩
  · rw [absorbed]; exact rd
  · rw [absorbed]; exact act

#print axioms drawn
#print axioms program
#print axioms start
#print axioms origin
#print axioms absorbed
#print axioms trailing
#print axioms match_history
#print axioms dimensions
#print axioms replay

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPlan
