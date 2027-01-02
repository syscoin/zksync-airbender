import NativeWorkAppDenseSupply

/-!
Track each authenticated occurrence in wire order. This identifies
the bytes in the verifier's correction equation with the data supplied
by the branch producer, including consecutive duplicate addresses.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseManifest
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Query Stack Window Context Fold)
open DenseLeaf (Branch Cache put)
open DenseAscent (wrap advance)
open DensePaths (History Hit Leaves)
open DenseShipment (assemble target)
open DenseBoundary (base)
open DenseSqueeze (Packet)
open DenseGkr (Cursor)
attribute [local irreducible] DenseLeaf.produce DenseWhir.ordered
attribute [local irreducible] DenseWhir.digest DensePaths.node
local notation "dec6" => Host.Tower.decode
def rows (qs : List Query) (bs : List Branch) :=
  List.zipWith (fun q b => (q,b.data)) qs bs

variable {ctx : Context} {qs : List Query} {bs : List Branch} {k : Cache}
    {xs : Words} {u : Stack} {hs : List Hit}

theorem source (round : ctx.r = base) (ok : assemble ctx.cap qs bs k = some xs)
    (c : Cursor) :
    ∃ trace, History ctx qs (put (wrap c xs) k) (DenseShipment.target c xs) trace ∧
      trace.map (fun h => (h.q,h.data)) = rows qs bs := by
  induction qs generalizing bs k xs c with
  | nil =>
    cases bs with
    | cons => contradiction
    | nil =>
      rw [assemble] at ok
      split at ok <;> try contradiction
      rename_i clear
      simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at clear
      cases ok
      refine ⟨[],?_,rfl⟩
      simp only [DenseShipment.target,DenseAscent.advance,put,clear.1,clear.2,wrap,List.length_nil,List.nil_append,
        Nat.add_zero]
      exact .nil
  | cons q qs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [assemble,Bind.bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨r,one,ys,rest,h⟩ := ok
      cases h
      obtain ⟨trace,history,eq⟩ := ih rest (DenseAscent.advance c r.words.length)
      have first := DenseShipment.cons (q := q) (qs := qs) one c ys
      rw [← round] at first
      have cut : DenseShipment.target c (r.words ++ ys) = DenseShipment.target (DenseAscent.advance c r.words.length) ys := by
        simp only [DenseShipment.target,DenseAscent.advance,List.length_append,Nat.add_assoc]
      rw [cut]
      refine ⟨_,.cons first history,?_⟩
      rw [List.map_cons,eq]
      rfl

theorem aligned (round : ctx.r = base) (ok : assemble ctx.cap qs bs k = some xs)
    (c : Cursor) (run : History ctx qs (put (wrap c xs) k) u hs) :
    u = DenseShipment.target c xs ∧ hs.map (fun h => (h.q,h.data)) = rows qs bs := by
  obtain ⟨trace,hist,eq⟩ := source round ok c
  obtain ⟨out,rfl⟩ := DensePaths.unique run hist
  exact ⟨out,eq⟩

theorem committed (f : Leaves) (qs : List Query) :
    rows qs (qs.map (DenseSupply.branch f)) = qs.map (fun q => (q,f q.tree)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [rows,List.map_cons,List.zipWith_cons_cons,DenseSupply.branch] at ih ⊢
    exact congrArg (_ :: ·) ih

theorem reference {f : Leaves} (round : ctx.r = base)
    (ok : assemble ctx.cap qs (qs.map (DenseSupply.branch f)) k = some xs)
    (c : Cursor) (run : History ctx qs (put (wrap c xs) k) u hs) :
    ∀ h ∈ hs, h.data = f h.q.tree := by
  intro h mem
  have pair := List.mem_map_of_mem (f := fun z : Hit => (z.q,z.data)) mem
  rw [(aligned round ok c run).2,committed,List.mem_map] at pair
  obtain ⟨q,_,eq⟩ := pair
  obtain ⟨rfl,hd⟩ := Prod.mk.inj eq
  exact hd.symm

#print axioms source
#print axioms aligned
#print axioms committed
#print axioms reference

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseManifest
