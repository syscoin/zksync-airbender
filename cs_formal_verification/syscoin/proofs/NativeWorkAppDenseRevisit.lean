import NativeWorkAppDenseBaseReady

/-!
Keep the repeated calls in the diagnostic recompute path. Its two
cosets are rebuilt in natural order, once per touched coset. The
registered Standard job uses the materialized tree. The occurrence
counts differ even though the additional calls expose no new slots.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRevisit
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Leaves)
open DenseSqueeze (Packet)
open DenseBranches (forest)
open DenseDispatch (Oracle)
open DenseExposure (seen)
open DenseJournal (Call Checked nextCall)
open DenseContest (Policy)
open scoped Classical
attribute [local irreducible] DenseWhir.ordered DenseWhir.digest DensePaths.node
attribute [local irreducible] DenseBranches.node forest DenseQueryCall.run
local notation "dec6" => Host.Tower.decode
structure Touched where
  left : Bool
  right : Bool
  deriving DecidableEq

def touched (p : Packet) :=
  Touched.mk (p.order.any fun q => q.index % 2 == 0) (p.order.any fun q => q.index % 2 == 1)

def chosen (q : DenseQueryCall.Output) :=
  match q.response.bind DenseSqueeze.Response.output with
  | none => Touched.mk false false
  | some p => touched p

def left : List Nat := [0,1,2,3,4,5,6,7]
def right : List Nat := [8,9,10,11,12,13,14,15]

def roots (t : Touched) := (if t.left then left else []) ++ (if t.right then right else [])
def visits (t : Touched) := (if t.left then 16777208 else 0) + (if t.right then 16777208 else 0)

variable {f : Leaves} {H : Oracle} {m : Nat}

theorem both : left ++ right = List.range 16 := by decide +kernel

theorem counts (t : Touched) (f : Leaves) (H : Oracle) :
    (forest f 20 (roots t) H).log.length = visits t := by
  rw [(DenseBranches.count f 20 H (roots t)).2]
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem some_coset (p : Packet) : (touched p).left = true ∨ (touched p).right = true := by
  have len : p.order.length = 328 := DenseShuffle.slot_count p.raw
  obtain ⟨q,h⟩ := List.exists_mem_of_ne_nil p.order (show p.order ≠ [] by intro e; rw [e] at len; contradiction)
  simp only [touched,List.any_eq_true,beq_iff_eq]
  rcases (show q.index % 2 = 0 ∨ q.index % 2 = 1 by omega) with eq | eq
  · exact .inl ⟨q,h,eq⟩
  · exact .inr ⟨q,h,eq⟩

theorem valid_count (p : Packet) :
    visits (touched p) = 16777208 ∨ visits (touched p) = 33554416 := by
  have h := some_coset p
  unfold visits
  split <;> split <;> simp_all

theorem concat (f : Leaves) (H : Oracle) (n : Nat) (xs ys : List Nat) :
    (forest f n (xs ++ ys) H).log = (forest f n xs H).log ++ (forest f n ys H).log := by
  induction xs with
  | nil => rw [List.nil_append,forest]; rfl
  | cons i xs ih =>
    simp only [List.cons_append,forest,nextCall,ih,DenseJournal.fixed,List.append_nil,
      List.append_assoc]

theorem subset (f : Leaves) (H : Oracle) (t : Touched) :
    seen (forest f 20 (roots t) H).log ⊆ seen (DenseDepot.build f H).log := by
  change _ ⊆ seen (forest f 20 (List.range 16) H).log
  rw [← both,concat,DenseExposure.append,roots,concat,DenseExposure.append]
  apply Finset.union_subset
  · split
    · exact Finset.subset_union_left
    · rw [forest]
      exact (show seen [] ⊆ _ by rw [DenseExposure.empty]; exact Finset.empty_subset _)
  · split
    · exact Finset.subset_union_right
    · rw [forest]
      exact (show seen [] ⊆ _ by rw [DenseExposure.empty]; exact Finset.empty_subset _)

def rebuild (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) :=
  nextCall (DenseBaseCall.run f a j v e) fun r =>
  nextCall (forest f 20 (roots (chosen r.prior))) fun _ =>
    DenseJournal.fixed r

theorem checked (width : ∀ i, (f i).length = 64) {v : View} {e : Words}
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (a : Policy) (j : Masks.Job) :
    Checked m (rebuild f a j v e) := by
  apply DenseJournal.compose (DenseBaseCall.checked width room space a j)
  intro r
  exact DenseJournal.compose (DenseDepot.grove width (by omega) _ _) (fun _ => DenseJournal.constant ..)

theorem extra (f : Leaves) (H : Oracle) (a : Policy) (j : Masks.Job) (v : View) (e : Words) :
    let p := DenseBaseCall.run f a j v e H
    let q := rebuild f a j v e H
    let t := chosen p.value.prior
    q.value = p.value ∧ q.log = p.log ++ (forest f 20 (roots t) H).log ∧
      q.log.length = p.log.length + visits t := by
  simp only [rebuild,nextCall,DenseJournal.fixed,List.append_nil,List.length_append,counts,and_self]

noncomputable section

theorem covered (f : Leaves) (H : Oracle) (a : Policy) (j : Masks.Job) (v : View) (e : Words) :
    let p := DenseBaseCall.run f a j v e H
    let q := rebuild f a j v e H
    seen q.log = seen p.log := by
  let p := DenseBaseCall.run f a j v e H
  have sub : seen (DenseDepot.build f H).log ⊆ seen p.log := by
    unfold p
    rw [(DenseBaseCall.chronology f a j v e H).2.1,DenseExposure.append]
    exact Finset.subset_union_left
  dsimp only
  rw [(extra f H a j v e).2.1,DenseExposure.append]
  exact Finset.union_eq_left.mpr ((subset _ _ _).trans sub)

theorem weight (f : Leaves) (H : Oracle) (a : Policy) (j : Masks.Job) (v : View) (e : Words)
    (m : Nat) :
    DenseJournal.weight m (rebuild f a j v e H) =
      DenseJournal.weight m (DenseBaseCall.run f a j v e H) := by
  simp only [DenseJournal.weight,covered]

#print axioms both
#print axioms counts
#print axioms some_coset
#print axioms valid_count
#print axioms concat
#print axioms subset
#print axioms checked
#print axioms extra
#print axioms covered
#print axioms weight

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRevisit
