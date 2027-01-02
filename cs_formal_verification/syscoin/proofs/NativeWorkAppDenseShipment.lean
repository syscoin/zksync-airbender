import NativeWorkAppDenseLeaf

/-!
Sort before the first opening. Every branch must have a matching
query, even when the tree address is repeated. Acceptance of the
generated stream follows from successful assembly and the weight
schedule. No opening result or tape is required as an input.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseShipment
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseGkr (Cursor)
open DenseWhir (Stack Query Context Window)
open DenseBoundary (base)
open DenseAscent (wrap)
open DenseLeaf (Branch Cache put)
attribute [local irreducible] DenseLeaf.produce DenseWhir.digest DenseWhir.ordered
attribute [local irreducible] DenseWhir.baseFold DenseWhir.power Whir.powers
local notation "dec6" => Host.Tower.decode

def assemble (cap : Words) : List Query → List Branch → Cache → Option Words
  | [],[],k => if k.saved.isEmpty && k.dup.isNone then some [] else none
  | q::qs,b::bs,k => do
    let r ← DenseLeaf.produce cap q.tree (qs.head?.map Query.tree) b k
    let xs ← assemble cap qs bs r.state
    return r.words ++ xs
  | _,_,_ => none

def input (w : Window) (c : Cursor) (xs : Words) (k : Cache) : Window :=
  {w with stack := put (wrap c xs) k}

def target (c : Cursor) (xs : Words) : Stack :=
  ⟨DenseAscent.advance c xs.length,[],none⟩

def Ready (ctx : Context) (qs : List Query) :=
  ∀ q ∈ qs, ∃ coeff, ctx.weights[q.input]? = some coeff

variable {cap xs : Words} {ctx : Context} {qs : List Query} {bs : List Branch}
  {k : Cache}

theorem shape (ok : assemble cap qs bs k = some xs) : qs.length = bs.length := by
  induction qs generalizing bs k xs with
  | nil => cases bs <;> first | rfl | contradiction
  | cons q qs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [assemble,Bind.bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,next_ok,_⟩ := ok
      exact congrArg Nat.succ (ih next_ok)

theorem cons {q : Query} {b : Branch} {r : DenseLeaf.Result}
    (ok : DenseLeaf.produce cap q.tree (qs.head?.map Query.tree) b k = some r)
    (c : Cursor) (xs : Words) :
    DenseWhir.authenticate base cap q.tree (qs.head?.map Query.tree)
      (put (wrap c (r.words ++ xs)) k) =
      some (b.data,put (wrap (DenseAscent.advance c r.words.length) xs) r.state) := by
  simpa only [wrap,DenseAscent.advance,List.append_assoc] using
    DenseLeaf.roundtrip ok (wrap c xs)

theorem readback (round : ctx.r = base) (more : ctx.finalCoeffs = none)
    (ready : Ready ctx qs) (ok : assemble ctx.cap qs bs k = some xs) (w : Window) (c : Cursor) :
    ∃ u, DenseWhir.opens ctx qs (input w c xs k) = some u ∧
      u.stack = target c xs ∧ u.entries.length = w.entries.length + qs.length := by
  induction qs generalizing bs k xs w c with
  | nil =>
    cases bs with
    | cons => contradiction
    | nil =>
      rw [assemble] at ok
      split at ok <;> try contradiction
      rename_i clear
      simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at clear
      cases ok
      refine ⟨input w c [] k,?_,?_,rfl⟩
      · simp only [DenseWhir.opens,input,put,clear.1,clear.2]
        rfl
      · simp only [target,input,put,wrap,clear.1,clear.2,DenseAscent.advance,
          List.length_nil,List.nil_append,Nat.add_zero]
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
      obtain ⟨u,read,stack,len⟩ :=
        ih (fun t mem => ready t (List.mem_cons_of_mem q mem)) rest next
          (DenseAscent.advance c r.words.length)
      refine ⟨u,?_,?_,?_⟩
      · have step := cons (q := q) (qs := qs) one c ys
        simp only [DenseWhir.opens,input,round,step,more,eq,Bind.bind,Option.bind_some,
          show base.folds = 1 by rfl,↓reduceIte,pure]
        exact read
      · rw [stack]
        simp only [target,DenseAscent.advance,List.length_append,Nat.add_assoc]
      · rw [len]
        simp only [next,List.length_cons]
        omega


theorem ready {f : DenseWhir.Fold} (as : List Elem) (p : DenseSqueeze.Packet) :
    Ready (DenseShift.context base f as p.delta) p.order := by
  intro q h
  obtain ⟨v,eq,_⟩ := DenseSelected.coefficient (p := p) h
  exact ⟨v,eq⟩

theorem openings (f : DenseWhir.Fold) (as : List Elem) (p : DenseSqueeze.Packet)
    (ok : assemble f.cap p.order bs {} = some xs)
    (w : Window) (c : Cursor) :
    ∃ u, DenseWhir.opens (DenseShift.context base f as p.delta) p.order
        (input w c xs {}) = some u ∧
      u.stack = target c xs ∧ u.entries.length = w.entries.length + 328 := by
  obtain ⟨u,read,st,len⟩ := readback rfl rfl (ready (f := f) as p) ok w c
  rw [DenseSqueeze.Packet.order,DenseShuffle.slot_count] at len
  exact ⟨u,read,st,len⟩

#print axioms shape
#print axioms cons
#print axioms readback
#print axioms ready
#print axioms openings

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseShipment
