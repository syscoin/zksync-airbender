import NativeWorkAppDenseQueryCall
import NativeWorkAppDenseShift

/-!
At the generated query boundary the next operation is authentication
of the base leaves. Every sorted occurrence has its own coefficient,
taken from the original draw position. Keep the history and discrepancy
equation conditional on successful openings.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSelected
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
open DenseBoundary (base)
open DenseWhir (Fold Window State Query)
open DenseDispatch (concrete)
open DenseSqueeze (Packet packet)
open DenseRace (spec)
open DenseContest (Policy)
open DenseHarvest (answer)
attribute [local irreducible] DenseContest.search DenseWhir.ordered Gkr.draw Whir.powers
local notation "dec6" => Host.Tower.decode

def start (f : Fold) (outside xs : Words) (d : Elem) (s : State) : Window :=
  ⟨{c := s.c},Ext.mul (Ext.get xs 0) d,⟨DenseWhir.field outside,d⟩::f.entries⟩

def resume (f : Fold) (as : List Elem) (cap outside xs raw : Words) (d : Elem)
    (s : State) : Option Fold := do
  let weights := ((Whir.powers d (base.queries+2)).drop 2).toArray
  let ctx := DenseWhir.Context.mk base f.cap f.gamma as (DenseWhir.tensor as) weights none
  let w ← DenseWhir.opens ctx (DenseWhir.ordered base raw) (start f outside xs d s)
  return {f with
    s := {s with c := w.stack.c},claim := Ext.add f.claim w.correction,
    entries := w.entries,cap}

theorem boundary (f : Fold) (as : List Elem) (cap outside xs : Words) (s : State) :
    DenseBoundary.remaining f as cap outside xs s =
      (DenseUnpack.read s).bind (fun z => resume f as cap outside xs z.1 z.2.1 z.2.2) := by
  simp only [DenseBoundary.remaining,DenseUnpack.read,resume,pure,Bind.bind,
    Option.bind_assoc,Option.bind_some]
  rfl

variable {s : State} {n : Nat} {d : Seed} {a : Policy}

theorem selected (win : answer (DenseContest.search (spec s.seed) a concrete).value = some (n,d))
    (f : Fold) (as : List Elem) (cap outside xs : Words) :
    let p := packet concrete n d
    DenseBoundary.remaining f as cap outside xs (DenseUnpack.prepare s d p) =
      resume f as cap outside xs p.raw p.delta (DenseUnpack.next s p) := by
  dsimp only
  rw [boundary,(DenseUnpack.verified (s := s) win).1]
  rfl

noncomputable section

theorem coefficient {p : Packet} {q : Query} (mem : q ∈ p.order) :
    ∃ w, (DenseShift.weights p.delta base.queries)[q.input]? = some w ∧
      dec6 w = dec6 p.delta ^ (q.input+2) := by
  have hi : q.input < base.queries := (DenseShuffle.indexed mem).1
  have h : q.input < (DenseShift.weights p.delta base.queries).size := by
    simp only [DenseShift.weights,List.size_toArray,List.length_drop,Whir.power_count,
      Nat.add_sub_cancel_right]
    exact hi
  exact ⟨_,Array.getElem?_eq_getElem h,DenseShift.weight hi (Array.getElem?_eq_getElem h)⟩

theorem order_sum (p : Packet) (v : Nat → Elem) :
    (p.order.map fun q => dec6 (v q.index) * dec6 p.delta ^ (q.input+2)).sum =
      ((List.range 328).map fun j =>
        dec6 (v (DenseWhir.query base p.raw j)) * dec6 p.delta ^ (j+2)).sum := by
  have perm := (DenseShuffle.permutation p.raw).map
    (fun q => dec6 (v q.index) * dec6 p.delta ^ (q.input+2))
  rw [Packet.order,perm.sum_eq,List.map_map]
  simp only [Function.comp_def,DenseShuffle.original,DensePacking.agreement]

theorem accounted (p : Packet) (f : Fold) (as : List Elem) (cap outside xs : Words)
    (s : State) (t : DenseQuadratic.Table) {g : Fold}
    (ok : resume f as cap outside xs p.raw p.delta s = some g) :
    let u := start f outside xs p.delta s
    let ctx := DenseShift.context base f as p.delta
    ∃ w hs, DenseWhir.opens ctx p.order u = some w ∧
      g.s.c = w.stack.c ∧ g.entries = w.entries ∧
      DensePaths.History ctx p.order u.stack w.stack hs ∧
      DenseShift.offset t f.z.length w = DenseShift.offset t f.z.length u +
        ((hs.map fun h => DenseShift.piece t f.z.length base f.gamma as h.q h.data).sum).eval
          (dec6 p.delta) := by
  simp only [resume,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨w,h,eq⟩ := ok
  cases eq
  have op : DenseWhir.opens (DenseShift.context base f as p.delta) p.order
      (start f outside xs p.delta s) = some w := h
  obtain ⟨hs,history,off⟩ :=
    DenseShift.accounting t (fun _ mem => (DenseShuffle.indexed mem).1) op
  exact ⟨w,hs,op,rfl,rfl,history,off⟩

#print axioms boundary
#print axioms selected
#print axioms coefficient
#print axioms order_sum
#print axioms accounted

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSelected
