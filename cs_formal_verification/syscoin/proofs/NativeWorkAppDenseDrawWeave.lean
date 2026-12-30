import NativeWorkAppDenseDrawWire

/-!
Build the mixed stream rather than assuming a successful merge.
Reporter positions are strictly increasing. Within one report, all
the advances share a position, in their original order.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawWeave
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDrawClock
open DenseDrawOrder (Advances restore)
variable {ts : List Nat} {os : List Observation} {n t : Nat} {ds : Advances}

theorem increasing (t : Nat) (os : List Observation) :
    ((DenseDrawClock.events t os).map Prod.snd).Pairwise (· < ·) := by
  induction os generalizing t with
  | nil => simp [DenseDrawClock.events]
  | cons o os ih =>
    have lo : ∀ u ∈ (DenseDrawClock.events (t+1) os).map Prod.snd, t+1 < u := by
      intro u hu
      obtain ⟨⟨k,v⟩,mem,rfl⟩ := List.mem_map.mp hu
      exact (DenseDrawClock.in_range _ _ _ _ mem).1
    cases o <;> simp only [DenseDrawClock.events,DenseDrawClock.emit,List.nil_append,List.cons_append,List.map_cons,
      List.pairwise_cons,ih,and_true]
    exact lo

theorem selected (sorted : ts.Pairwise (· < ·)) (len : ts.length = 72) :
    (stops ts).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [stops,List.length_map,List.length_range] at hi hj
  have a : 2*i+1 < ts.length := by omega
  have b : 2*j+1 < ts.length := by omega
  simp only [stops,List.getElem_map,List.getElem_range,List.getElem?_eq_getElem a,
    List.getElem?_eq_getElem b,Option.getD_some]
  exact List.pairwise_iff_getElem.mp sorted _ _ a b (by omega)

theorem repeatBlocks {m : Nat} (xs : List (Nat × Nat))
    (sorted : (xs.map Prod.fst).Pairwise (· < ·))
    (cap : ∀ a ∈ xs.map Prod.fst, a ≤ m) :
    let ys := xs.flatMap fun r => List.replicate r.2 r.1
    ys.Pairwise (· ≤ ·) ∧ ∀ a ∈ ys, a ≤ m := by
  have origin (ps : List (Nat × Nat)) (b : Nat)
      (h : b ∈ ps.flatMap fun r => List.replicate r.2 r.1) : b ∈ ps.map Prod.fst := by
    obtain ⟨r,mem,hr⟩ := List.mem_flatMap.mp h
    exact List.mem_map.mpr ⟨r,mem,(List.mem_replicate.mp hr).2.symm⟩
  induction xs with
  | nil => simp
  | cons r xs ih =>
    simp only [List.map_cons,List.pairwise_cons] at sorted
    refine ⟨?_,fun a h => cap _ (origin _ a h)⟩
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl _)),
      (ih sorted.2 fun _ h => cap _ (List.mem_cons_of_mem _ h)).1,?_⟩
    intro a ha b hb
    rw [(List.mem_replicate.mp ha).2]
    exact (sorted.1 _ (origin _ b hb)).le

theorem ordered (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts) :
    (expand ts).Pairwise (· ≤ ·) ∧ ∀ a ∈ expand ts, a ≤ os.length := by
  obtain ⟨_,len,atReport⟩ := DenseDrawClock.position ok
  apply repeatBlocks
  all_goals rw [List.map_fst_zip (by rw [stops,List.length_map,List.length_range,DenseDrawClock.layout.1])]
  · apply selected _ len
    simp only [DenseDrawClock.summary,Nat.zero_add,List.append_nil,checked,List.reverse_reverse,
      guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases r
    exact increasing 0 os
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j,eq,ev⟩ := atReport i (by simpa [stops] using hi)
  rw [List.getElem?_eq_getElem hi] at eq
  rw [Option.some.inj eq]
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp ev
  exact hj


open DenseDrawOrder (stamp)

theorem precede (t : Nat) (os : List Observation) (xs : List DenseMixTrace.Row) :
    let ys := os.map DenseMixTrace.Row.worker ++ xs
    ys.flatMap DenseMixTrace.events = os ++ xs.flatMap DenseMixTrace.events ∧
      stamp t ys = stamp (t+os.length) xs := by
  induction os generalizing t with
  | nil => simp
  | cons o os ih =>
    obtain ⟨left,right⟩ := ih (t+1)
    simp only [List.map_cons,List.cons_append,List.flatMap_cons,DenseMixTrace.events,
      List.nil_append,stamp,left,right,List.length_cons]
    rw [show t+1+os.length = t+(os.length+1) by omega]
    simp

theorem construct (os : List Observation) (ds : Advances) (t : Nat)
    (sorted : (ds.map Prod.fst).Pairwise (· ≤ ·))
    (cap : ∀ a ∈ ds.map Prod.fst, t ≤ a ∧ a ≤ t+os.length) :
    ∃ xs : List DenseMixTrace.Row, xs.flatMap DenseMixTrace.events = os ∧ stamp t xs = ds := by
  induction ds generalizing os t with
  | nil =>
    obtain ⟨l,r⟩ := precede t os []
    exact ⟨_,by simpa using l,r⟩
  | cons a ds ih =>
    obtain ⟨p,k⟩ := a
    simp only [List.map_cons,List.pairwise_cons] at sorted
    have hl := cap p List.mem_cons_self
    obtain ⟨xs,ev,stampEq⟩ := ih (os.drop (p-t)) p sorted.2 (by
      intro b mem
      have ub := (cap b (List.mem_cons_of_mem _ mem)).2
      exact ⟨sorted.1 _ mem,by rw [List.length_drop]; omega⟩)
    obtain ⟨l,r⟩ := precede t (os.take (p-t)) (.regular k :: xs)
    rw [List.flatMap_cons,DenseMixTrace.events,List.nil_append,ev,List.take_append_drop] at l
    rw [List.length_take,Nat.min_eq_left (by omega),show t+(p-t)=p by omega,stamp,stampEq] at r
    exact ⟨_,l,r⟩

theorem uniqueStream (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (eq : ds.map Prod.fst = expand ts) :
    ∃! xs : List DenseMixTrace.Row, xs.flatMap DenseMixTrace.events = os ∧ stamp 0 xs = ds := by
  obtain ⟨sort,cap⟩ := ordered ok
  rw [← eq] at sort cap
  obtain ⟨xs,l,r⟩ := construct os ds 0 sort (fun b h => ⟨Nat.zero_le _,by simpa using cap b h⟩)
  exact ⟨xs,⟨l,r⟩,fun _ h => DenseDrawOrder.unique (h.1.trans l.symm) (h.2.trans r.symm)⟩

#print axioms increasing
#print axioms selected
#print axioms repeatBlocks
#print axioms ordered
#print axioms precede
#print axioms construct
#print axioms uniqueStream

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawWeave
