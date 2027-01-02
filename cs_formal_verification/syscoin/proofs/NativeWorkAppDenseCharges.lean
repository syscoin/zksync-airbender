import NativeWorkAppDenseExposure

/-!
The successful worker stream charges one word per probe and one full
answer per search, in job order. Distinct cells are counted separately
so a repeated input is never assumed fresh.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCharges
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Job Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit rounds)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle concrete)
open DenseDriver (Fits Answers Controller drive)
open Finset
open scoped Classical
noncomputable section
open DenseExposure (Read Cell slots seen retained)
open DenseControl (bill expose)
open DenseDispatch (key input)
open DenseWorkers (State Holds tickets posted)
open DenseWinners (winner)
variable {js : List Job} {os : List Observation} {s u : State} {k : Nat} {j : Job}

def shortKey : Read → Option Words
  | .partialWord x _ => some x
  | .full _ _ => none

def longKey : Read → Option Words
  | .partialWord _ _ => none
  | .full x _ => some x

def chosen (j : Job) := key (input j) (winner j)

def queue (s : State) : List Words :=
  match s.status with
  | .waitReport => s.rest.tail.map chosen
  | _ => s.rest.map chosen

theorem step {o : Observation} (held : Holds js s) (ok : DenseWorkers.advance s o = some u) :
    ((bill js o).filterMap shortKey).length = (posted s.tick o).length ∧
      queue s = (bill js o).filterMap longKey ++ queue u := by
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  have pos : js[s.sid]? = some j := by
    have head : s.rest[0]? = some j := by rw [rest]; rfl
    rw [show s.rest = _ from held,List.getElem?_drop,Nat.add_zero] at head
    exact head
  split at ok <;> try contradiction
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rw [queue,st]
    exact ⟨rfl,rfl⟩
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,eq⟩ := ok
    rw [queue,st]
    cases op with
    | probe id p =>
      obtain ⟨rfl,_⟩ := DenseWorkers.issued_at h
      cases eq
      rw [bill,pos]
      exact ⟨rfl,rfl⟩
    | _ => cases eq; exact ⟨rfl,rfl⟩
  · rename_i pool k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rw [queue,st]
    exact ⟨rfl,rfl⟩
  · rename_i k ws st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,g,eq⟩ := ok
    split at g <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    cases eq
    rw [queue,st,queue,rest,h.1,bill,show 2*s.sid/2 = s.sid by omega,pos]
    exact ⟨rfl,rfl⟩
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rw [queue,st,rest]
    exact ⟨rfl,rfl⟩

theorem order {n : Nat} (held : Holds js s) (ok : os.foldlM DenseWorkers.advance s = some u)
    (finish : DenseWorkers.done u n = true) :
    ((os.flatMap (bill js)).filterMap shortKey).length = (tickets s.tick os).length ∧
      (os.flatMap (bill js)).filterMap longKey = queue s := by
  induction os generalizing s with
  | nil =>
    have eq : s = u := Option.some.inj (show some s = some u from ok)
    subst s
    obtain ⟨st,empty,_⟩ := DenseWorkers.closed finish
    rw [queue,st,empty]
    exact ⟨rfl,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,tail⟩ := ok
    obtain ⟨a,b⟩ := step held h
    obtain ⟨c,d⟩ := ih ((DenseWorkers.advances h).jobs js held) tail
    simp only [List.flatMap_cons,List.filterMap_append,List.length_append,a,c,d,b,tickets,
      (DenseWorkers.advances h).tick,and_self]

def partialKeys (es : List Read) := (es.filterMap shortKey).toFinset
def fullKeys (es : List Read) := (es.filterMap longKey).toFinset

theorem subset {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) :
    fullKeys (os.flatMap (bill js)) ⊆ partialKeys (os.flatMap (bill js)) := by
  have eq : (os.flatMap (bill js)).filterMap longKey = js.map chosen :=
    (order (js := js) (s := {rest := js}) rfl ok finish).2
  intro a ha
  rw [fullKeys,eq,List.mem_toFinset,List.mem_map] at ha
  obtain ⟨j,mem,rfl⟩ := ha
  obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨i,p,hit,lo,hi,_⟩ := DenseWinners.same_answer plan ok finish h
  have value : p.value = winner j := by rw [Packet.value,lo,hi]; rfl
  rw [partialKeys,List.mem_toFinset,List.mem_filterMap]
  refine ⟨.partialWord (chosen j) p.raw,List.mem_flatMap.mpr
    ⟨_,List.mem_of_getElem? hit,?_⟩,rfl⟩
  rw [bill,h,value]
  exact List.mem_cons_self

theorem split_cells (es : List Read) (sub : fullKeys es ⊆ partialKeys es) :
    seen es = (partialKeys es ×ˢ {0}) ∪ (fullKeys es ×ˢ (univ.erase 0)) := by
  ext ⟨k,i⟩
  simp only [seen,mem_biUnion,List.mem_toFinset,mem_union,mem_product,mem_singleton,
    mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨e,mem,h⟩
    cases e with
    | partialWord x w =>
      rw [slots,mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .inl ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,rfl⟩),rfl⟩
    | full x d =>
      obtain ⟨a,_,eq⟩ := mem_image.mp h
      cases eq
      have m : k ∈ fullKeys es :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      by_cases zero : i = 0
      · exact .inl ⟨sub m,zero⟩
      · exact .inr ⟨m,zero⟩
  · rintro (⟨m,eq⟩|⟨m,_⟩)
    · subst i
      rw [partialKeys,List.mem_toFinset,List.mem_filterMap] at m
      obtain ⟨e,h,v⟩ := m
      cases e with
      | full => contradiction
      | partialWord x w =>
        cases v
        exact ⟨_,h,mem_singleton.mpr rfl⟩
    · rw [fullKeys,List.mem_toFinset,List.mem_filterMap] at m
      obtain ⟨e,h,v⟩ := m
      cases e with
      | partialWord => contradiction
      | full x d =>
        cases v
        exact ⟨_,h,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem card_cells (es : List Read) (sub : fullKeys es ⊆ partialKeys es) :
    (seen es).card = (partialKeys es).card + (fullKeys es).card * 7 := by
  rw [split_cells es sub,card_union_of_disjoint]
  · rw [card_product,card_product,card_singleton,Nat.mul_one,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  · apply disjoint_left.mpr
    intro p h g
    exact (mem_erase.mp (mem_product.mp g).2).1 (mem_singleton.mp (mem_product.mp h).2)

theorem totals {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) :
    let es := (expose js os concrete).reads
    (es.filterMap shortKey).length = u.issued ∧
    es.filterMap longKey = js.map chosen ∧
    (es.filterMap longKey).length = 36 ∧
    (seen es).card = (partialKeys es).card + (js.map chosen).toFinset.card * 7 ∧
    (seen es).card ≤ u.issued + 252 ∧
    ∀ S : Finset Cell, (retained concrete S (DenseControl.controls (js.map input) os)
      os.length).card = (2^32)^((S \ seen es).card) := by
  have mass : ∀ S : Finset Cell, (retained concrete S (DenseControl.controls (js.map input) os)
      os.length).card = (2^32)^((S \ seen (expose js os concrete).reads).card) :=
    fun S => DenseExposure.mass _ S _ _
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,mass⟩
  all_goals
    rw [(DenseControl.recovery plan ok finish).2.1]
    obtain ⟨a,b⟩ := order (js := js) (s := {rest := js}) rfl ok finish
    change (os.flatMap (bill js)).filterMap longKey = js.map chosen at b
    have issued := (DenseWorkers.run ok).issued
    simp only [Nat.zero_add] at issued
    have size : js.length = 36 := (DenseWorkers.inputs_index plan).2.2.2.1
  · exact a.trans issued.symm
  · exact b
  · rw [b,List.length_map,size]
  · rw [card_cells _ (subset plan ok finish),fullKeys,b]
  · rw [card_cells _ (subset plan ok finish),fullKeys,b]
    have p := List.toFinset_card_le (l := (os.flatMap (bill js)).filterMap shortKey)
    have q := List.toFinset_card_le (l := js.map chosen)
    rw [List.length_map,size] at q
    rw [a,← issued] at p
    unfold partialKeys
    omega

#print axioms step
#print axioms order
#print axioms subset
#print axioms split_cells
#print axioms card_cells
#print axioms totals

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCharges
