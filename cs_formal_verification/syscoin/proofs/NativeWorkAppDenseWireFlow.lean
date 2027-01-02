import NativeWorkAppDenseLastCheck

/-!
Propagate a disagreement on the same accepted execution through any
suffix of the six-round schedule containing the terminal check. Keep
the real opening data in the correction event. No comparison trees,
hash assumptions, or claims of predictable coefficients are used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireFlow
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Round Fold)
open DenseQuadratic (Wrong restrict Run Loss)
open DenseWireShift (Recorded received)
open DenseTerminal (Rows lastRound)
attribute [local irreducible] DenseWhir.update DenseWhir.finish DenseWhir.foldOne
attribute [local irreducible] DenseWhir.schedule DenseWhir.ordered DenseWhir.front
attribute [local irreducible] Host.Tower.decode NativeSampler.support
local notation "dec6" => Host.Tower.decode
noncomputable section

inductive Event : Rows → Fold → List Round → Fold → Prop where
  | hit {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Elem} :
    DenseWhir.round a r = some b →
    rs.foldlM DenseWhir.round b = some g →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseQuadratic.Loss t r.foldBits a [] (List.range r.folds) f as →
    Event t a (r::rs) g
  | shift {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Elem}
      {p : DenseBaseError.Receipt} :
    r.oodBits ≠ 0 →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseWhir.update r f as = some b → rs.foldlM DenseWhir.round b = some g →
    Wrong (restrict t as) f → DenseWireShift.Recorded r f b as p →
    DenseShift.Root (DenseWireShift.received (restrict t as) r f as p) r p.x →
    Event t a (r::rs) g
  | last {t : Rows} {a f b g : Fold} {rs : List Round} {as : List Elem} :
    DenseQuadratic.Run lastRound.foldBits a [] (List.range lastRound.folds) f as →
    DenseWhir.finish lastRound f as = some b → rs.foldlM DenseWhir.round b = some g →
    Wrong (restrict t as) f →
    DenseLastCheck.Checked (restrict t as) f as b →
    Event t a (lastRound::rs) g
  | next {t : Rows} {a f b g : Fold} {r : Round} {rs : List Round} {as : List Elem}
      {p : DenseBaseError.Receipt} :
    r.oodBits ≠ 0 →
    DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as →
    DenseWhir.update r f as = some b →
    Wrong (restrict t as) f → DenseWireShift.Recorded r f b as p →
    Wrong (restrict t as) b →
    Event (restrict t as) b rs g →
    Event t a (r::rs) g

theorem through {rs : List Round} {a g : Fold} {t : Rows}
    (ok : rs.foldlM DenseWhir.round a = some g) (bad : Wrong t a)
    (sched : ∀ r ∈ rs, r ∈ DenseWhir.schedule) (last : lastRound ∈ rs) :
    Event t a rs g := by
  induction rs generalizing a t with
  | nil => simp at last
  | cons r rs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,step,rest⟩ := ok
    have full := step
    simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at step
    obtain ⟨⟨f,as⟩,block,tail⟩ := step
    have run : DenseQuadratic.Run r.foldBits a [] (List.range r.folds) f as := block
    rcases DenseQuadratic.block (t := t) run bad with loss | carry
    · exact .hit full rest run loss
    split at tail
    · rename_i endOf
      have eq := DenseTerminal.last_only (sched r List.mem_cons_self) endOf
      subst r
      exact .last run tail rest carry (DenseLastCheck.actual tail carry)
    · rename_i more
      obtain ⟨p,h⟩ := DenseWireShift.recorded tail
      rcases DenseWireShift.carry h carry with hit | carried
      · exact .shift more run tail rest carry h hit
      · rcases List.mem_cons.mp last with rfl | after
        · exact (more rfl).elim
        · exact .next more run tail carry h carried
            (ih rest carried (fun y mem => sched _ (List.mem_cons_of_mem r mem)) after)

theorem later {a g : Fold} {t : Rows}
    (ok : DenseWhir.schedule.tail.foldlM DenseWhir.round a = some g)
    (bad : Wrong t a) : Event t a DenseWhir.schedule.tail g := by
  refine through ok bad (fun _ mem => List.mem_of_mem_tail mem) ?_
  unfold DenseWhir.schedule
  exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

#print axioms through
#print axioms later

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireFlow
