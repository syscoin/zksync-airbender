import NativeWorkAppDenseSequence

/-!
Assembly determines one correction and one list of entries for every
continuation. The four remaining streams may be chosen after computing
the algebraic result, including from subsequent prover messages.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseUniform
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Context Query Window Fold State)
open DenseBoundary (base)
open DenseGkr (Cursor)
open DenseLeaf (Branch Cache)
open DenseShipment (Ready assemble target)
open DenseContinuation (relay)
open DenseSqueeze (Packet)
attribute [local irreducible] DenseWhir.baseFold DenseWhir.power Whir.powers
attribute [local irreducible] DenseLeaf.produce DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
variable {ctx : Context} {qs : List Query} {bs : List Branch} {k : Cache}
    {xs : Words} {f : Fold} {p : Packet}

theorem common (round : ctx.r = base) (more : ctx.finalCoeffs = none)
    (ready : Ready ctx qs) (ok : assemble ctx.cap qs bs k = some xs) (w : Window) :
    ∃ y zs, ∀ c : Cursor, DenseWhir.opens ctx qs (DenseShipment.input w c xs k) =
      some ⟨DenseShipment.target c xs,y,zs⟩ := by
  induction qs generalizing bs k xs w with
  | nil =>
    cases bs with
    | cons => contradiction
    | nil =>
      rw [assemble] at ok
      split at ok <;> try contradiction
      rename_i clear
      simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at clear
      cases ok
      refine ⟨w.correction,w.entries,fun c => ?_⟩
      simp only [DenseWhir.opens,DenseShipment.input,DenseShipment.target,DenseLeaf.put,DenseAscent.wrap,
        clear.1,clear.2,DenseAscent.advance,List.length_nil,List.nil_append,Nat.add_zero]
      rfl
  | cons q qs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [assemble,Bind.bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨r,one,ys,rest,h⟩ := ok
      cases h
      obtain ⟨weight,eq⟩ := ready q List.mem_cons_self
      let v := DenseWhir.baseFold ctx.gamma (ctx.alphas.headD Ext.zero) q.index b.data
      let next := Window.mk w.stack (Ext.add w.correction (Ext.mul v weight))
        (⟨DenseWhir.power base q.index,weight⟩::w.entries)
      obtain ⟨y,zs,tail⟩ := ih (fun t mem => ready t (List.mem_cons_of_mem q mem)) rest next
      refine ⟨y,zs,fun c => ?_⟩
      have step := DenseShipment.cons (q := q) (qs := qs) one c ys
      have cut : DenseShipment.target c (r.words ++ ys) = DenseShipment.target (DenseAscent.advance c r.words.length) ys := by
        simp only [DenseShipment.target,DenseAscent.advance,List.length_append,Nat.add_assoc]
      rw [cut]
      simp only [DenseWhir.opens,DenseShipment.input,round,step,more,eq,Bind.bind,
        Option.bind_some,show base.folds = 1 by rfl,↓reduceIte,pure]
      exact tail (DenseAscent.advance c r.words.length)

def restore (s : State) (c : Cursor) := {s with c := {c with pos := s.c.pos,prior := s.c.prior}}

def result (s : State) (f : Fold) (cap data : Words) (y : Elem) (zs : List DenseWhir.Term) :=
  DenseBaseArrival.finish f s cap ⟨DenseShipment.target s.c data,y,zs⟩

theorem resumed (ok : assemble f.cap p.order bs {} = some xs)
    (as : List Elem) (cap outside value : Words) (s : State) :
    ∃ z, ∀ c : Cursor,
      DenseSelected.resume f as cap outside value p.raw p.delta
        (DenseBaseArrival.insert (restore s c) xs) = some (relay z c) := by
  let w := DenseSelected.start f outside value p.delta s
  obtain ⟨y,zs,reads⟩ := common rfl rfl (DenseShipment.ready (f := f) as p) ok w
  refine ⟨result s f cap xs y zs,fun c => ?_⟩
  change (DenseWhir.opens (DenseShift.context base f as p.delta) p.order
    (DenseShipment.input w (restore s c).c xs {})).bind _ = _
  rw [reads]
  rfl

#print axioms common
#print axioms resumed

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseUniform
