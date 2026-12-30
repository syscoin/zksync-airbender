import NativeWorkAppDenseShipment

/-!
Pruning for an arbitrary table. This emits data with no hash call
and no verifier input. Project the concrete guarded assembly onto
the list of pending heights to prove agreement with the wire.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePruning
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Query)
open DensePaths (Saved)
open DenseLeaf (Branch Cache)
attribute [local irreducible] DenseWhir.digest DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
def select (near : Option Nat) :
    List Words → Nat → Nat → List Nat → Words × List Nat
  | [],_,_,st => ([],st)
  | v::vs,l,i,st =>
    if DensePaths.defer true near l i then ([],l::st)
    else if i%2 == 1 && st.head? == some l then select near vs (l+1) (i/2) st.tail
    else
      let r := select near vs (l+1) (i/2) st
      (v ++ r.1,r.2)

def leaf (i : Nat) (near : Option Nat) (b : Branch) (st : List Nat) :=
  if near == some i then (b.data,st)
  else
    let r := select near b.path 0 i st
    (b.data ++ r.1,r.2)

def emit : List Query → List Branch → List Nat → Option Words
  | [],[],st => if st.isEmpty then some [] else none
  | q::qs,b::bs,st => do
    let r := leaf q.tree (qs.head?.map Query.tree) b st
    let xs ← emit qs bs r.2
    return r.1 ++ xs
  | _,_,_ => none

variable {cap d xs : Words} {l i : Nat} {near : Option Nat}
    {vs : List Words} {st : Saved} {r : DenseAscent.Result}
    {b : Branch} {k : Cache} {v : DenseLeaf.Result}

theorem selected (ok : DenseAscent.produce cap near vs l i d st = some r) :
    select near vs l i (st.map Prod.fst) = (r.words,r.saved.map Prod.fst) := by
  induction vs generalizing l i d st r with
  | nil =>
    rw [DenseAscent.produce] at ok
    split at ok <;> try contradiction
    cases ok
    rfl
  | cons a vs ih =>
    rw [DenseAscent.produce] at ok
    rw [select,List.head?_map]
    cases save : DensePaths.defer true near l i with
    | true =>
      simp only [save,↓reduceIte,pure] at ok ⊢
      cases ok
      rfl
    | false =>
      simp only [save,Bool.false_eq_true,↓reduceIte,guard,Bind.bind,Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨_,_,rest⟩ := ok
      cases pop : DenseAscent.pop l i st with
      | true =>
        cases st with
        | nil => simp [DenseAscent.pop] at pop
        | cons top st =>
          obtain ⟨j,val⟩ := top
          simp only [pop,↓reduceIte,Option.bind_eq_some_iff] at rest
          obtain ⟨_,_,next⟩ := rest
          unfold DenseAscent.pop at pop
          rw [ite_eq_left pop]
          exact ih next
      | false =>
        simp only [pop,Bool.false_eq_true,↓reduceIte,Option.bind_eq_some_iff,pure] at rest
        obtain ⟨a,h,eq⟩ := rest
        cases eq
        unfold DenseAscent.pop at pop
        simp only [pop,Bool.false_eq_true,↓reduceIte,ih h]

theorem opened (ok : DenseLeaf.produce cap i near b k = some v) :
    leaf i near b (k.saved.map Prod.fst) = (v.words,v.state.saved.map Prod.fst) := by
  simp only [DenseLeaf.produce,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,more⟩ := ok
  unfold leaf
  split at more
  · rename_i h
    cases more
    rw [ite_eq_left h]
  · rename_i h
    simp only [Option.bind_eq_some_iff] at more
    obtain ⟨a,eq,done⟩ := more
    cases done
    rw [ite_eq_right h,selected eq]

theorem match_wire {qs : List Query} {bs : List Branch}
    (ok : DenseShipment.assemble cap qs bs k = some xs) :
    emit qs bs (k.saved.map Prod.fst) = some xs := by
  induction qs generalizing bs k xs with
  | nil =>
    cases bs with
    | cons => contradiction
    | nil =>
      rw [DenseShipment.assemble] at ok
      split at ok <;> try contradiction
      rename_i clear
      cases ok
      rw [Bool.and_eq_true,List.isEmpty_iff] at clear
      rw [clear.1]
      rfl
  | cons q qs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [DenseShipment.assemble,Bind.bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨r,one,ys,rest,h⟩ := ok
      cases h
      simp only [emit,opened one,ih rest,Bind.bind,Option.bind_some,pure]

#print axioms selected
#print axioms opened
#print axioms match_wire

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePruning
