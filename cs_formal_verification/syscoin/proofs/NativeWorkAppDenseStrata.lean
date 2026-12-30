import NativeWorkAppDenseAcrossTables

/-!
Retain the other outcomes of the caller. A checkpoint without a
pending read issues no packet. For a nonzero bounded-degree selector,
charge all tables with insufficient new words at full cost.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStrata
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
open DenseDispatch (Oracle)
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseDomain (oracle)
open DenseExposure (seen)
open DenseFreshMass (Selector)
open DenseAcrossTables (eligible reached vanishes)
open DenseJournal (nextCall)
open Finset Polynomial
open scoped Classical
attribute [local irreducible] DenseBaseCall.run DenseWhir.ordered DenseOutside.run
attribute [local irreducible] DenseQueryCall.launch DenseContest.search DenseHarvest.answer
attribute [local irreducible] DenseCascade.draw DenseDepot.build DensePruning.emit
local notation "dec6" => Host.Tower.decode
noncomputable section

def pending (s : DenseCheckpoint.State) :=
  ∃ p w n raw last, s = .ready p w n raw last

def lawful : DenseCheckpoint.State → Prop
  | .halt r => r.response.bind DenseSqueeze.Response.output = none
  | .ready _ _ _ _ _ => True

theorem valid (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    lawful (pause f a j v e H).value.query := by
  have aux (p : DenseOutside.Output) : lawful (DenseCheckpoint.prepare a j p H).value := by
    unfold DenseCheckpoint.prepare
    cases DenseQueryCall.launch j p with
    | none => rfl
    | some s =>
      simp only [nextCall,DenseCheckpoint.stop]
      cases DenseHarvest.answer (DenseContest.search (DenseRace.spec s) a H).value with
      | none => rfl
      | some pair => cases pair; exact True.intro
  exact aux (DenseOutside.run j (DenseBaseCall.input v (DenseDepot.build f H).value) e H).value

theorem reached_iff (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words)
    (H : Oracle) :
    pending (pause f a j v e H).value.query ↔
      ∃ pkt, DenseAnswerCut.issued (DenseBaseCall.run f a j v e H).value = some pkt := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    exact ⟨_,(DenseAnswerCut.sent h).1⟩
  · rintro ⟨pkt,found⟩
    have ok := valid f a j v e H
    rw [DenseBeforeFresh.factor] at found
    simp only [nextCall,DenseBeforeFresh.finish] at found
    cases h : (pause f a j v e H).value.query with
    | halt r =>
      rw [h] at ok found
      change r.response.bind DenseSqueeze.Response.output = some pkt at found
      change r.response.bind DenseSqueeze.Response.output = none at ok
      rw [ok] at found
      contradiction
    | ready p w n raw last => exact ⟨p,w,n,raw,last,rfl⟩

def stale (d b : Nat) (select : Selector) (u : DenseJournal.Entry Stage) :=
  select u ≠ 0 ∧ (select u).natDegree ≤ d ∧
    ∃ p w n raw last, u.value.query = .ready p w n raw last ∧
      DenseSixCells.extra (List.ofFn last) (seen u.log) < b

theorem partition (d b : Nat) (select : Selector) (u : DenseJournal.Entry Stage) :
    ¬ pending u.value.query ∨ select u = 0 ∨ d < (select u).natDegree ∨
      eligible d b select u ∨ stale d b select u := by
  by_cases step : pending u.value.query
  · obtain ⟨p,w,n,raw,last,eq⟩ := step
    by_cases nz : select u = 0
    · exact .inr (.inl nz)
    by_cases deg : (select u).natDegree ≤ d
    · rcases le_or_gt b (DenseSixCells.extra (List.ofFn last) (seen u.log)) with fresh | old
      · exact .inr (.inr (.inr (.inl ⟨nz,deg,p,w,n,raw,last,eq,fresh⟩)))
      · exact .inr (.inr (.inr (.inr ⟨nz,deg,p,w,n,raw,last,eq,old⟩)))
    · exact .inr (.inr (.inl (not_le.mp deg)))
  · exact .inl step

def repeats (m : Nat) (q : DenseJournal.Call Stage) (d b : Nat) (select : Selector) :=
  univ.filter fun t : Blocks.Table m => stale d b select (q (oracle t))

def target (m : Nat) (f : Leaves) (a : Policy) (j : Masks.Job) (v : View)
    (e : Words) (d : Nat) (select : Selector) :=
  univ.filter fun t : Blocks.Table m =>
    let u := pause f a j v e (oracle t)
    select u ≠ 0 ∧ (select u).natDegree ≤ d ∧ vanishes f a j v e select (oracle t)

theorem all_tables {v : View} {e : Words} {f : Leaves} {m : Nat}
    (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (a : Policy) (j : Masks.Job) (d b : Nat) (select : Selector) :
    let q := pause f a j v e
    (target m f a j v e d select).card * (2^32)^b ≤
      729 * d * (reached m q d b select).card + (repeats m q d b select).card * (2^32)^b := by
  let q := pause f a j v e
  let priced := (reached m q d b select).filter fun t => vanishes f a j v e select (oracle t)
  have incl : target m f a j v e d select ⊆ priced ∪ repeats m q d b select := by
    intro t ht
    obtain ⟨_,nz,small,hit⟩ := mem_filter.mp ht
    have step := (reached_iff f a j v e (oracle t)).mpr
      (by obtain ⟨pkt,sent,_⟩ := hit; exact ⟨pkt,sent⟩)
    rcases partition d b select (q (oracle t)) with stopped | zero | big | ok | old
    · exact (stopped step).elim
    · exact (nz zero).elim
    · exact (not_lt.mpr small big).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok⟩,hit⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,old⟩)
  have upper := (card_le_card incl).trans (card_union_le _ _)
  apply (Nat.mul_le_mul_right ((2^32)^b) upper).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (DenseAcrossTables.aggregate width room space a j d b select) _

#print axioms valid
#print axioms reached_iff
#print axioms partition
#print axioms all_tables

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStrata
