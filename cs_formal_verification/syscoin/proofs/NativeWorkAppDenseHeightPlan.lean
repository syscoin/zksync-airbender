import NativeWorkAppDenseTotal
import NativeWorkAppDensePruning

/-!
Compute the sibling count with no hash inputs. This plan depends
only on ordered addresses and pending heights. Every well-shaped
sequence of branches follows the same plan independently of its data.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHeightPlan
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseLeaf (Branch)
open DenseWhir (Query)
open DenseSqueeze (Packet)
attribute [local irreducible] DenseWhir.ordered DenseWhir.digest DensePaths.node
local notation "dec6" => Host.Tower.decode
def path (near : Option Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,_,st => (0,st)
  | n+1,l,i,st =>
    if DensePaths.defer true near l i then (0,l::st)
    else if i%2 == 1 && st.head? == some l then path near n (l+1) (i/2) st.tail
    else
      let tail := path near n (l+1) (i/2) st
      (1+tail.1,tail.2)

def one (i : Nat) (near : Option Nat) (st : List Nat) :=
  if near == some i then (0,st) else path near 20 0 i st

def plan : List Query → List Nat → Nat × List Nat
  | [],st => (0,st)
  | q::qs,st =>
    let step := one q.tree (qs.head?.map Query.tree) st
    let rest := plan qs step.2
    (step.1+rest.1,rest.2)

def Format (b : Branch) :=
  b.data.length = 64 ∧ b.path.length = 20 ∧ b.path.all (fun v => v.length == 8) = true

theorem path_bound (near : Option Nat) (n l i : Nat) (st : List Nat) :
    (path near n l i st).1 ≤ n := by
  induction n generalizing l i st with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [path]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.le_succ_of_le (ih _ _ _)
    · have h := ih (l+1) (i/2) st
      change 1 + _ ≤ _
      omega

theorem max_count (qs : List Query) (st : List Nat) :
    (plan qs st).1 ≤ 20*qs.length := by
  induction qs generalizing st with
  | nil => exact Nat.le_refl 0
  | cons q qs ih =>
    let a := one q.tree (qs.head?.map Query.tree) st
    have len : a.1 ≤ 20 := by
      unfold a one
      split
      · exact Nat.zero_le _
      · exact path_bound ..
    have sub := ih a.2
    rw [List.length_cons]
    change a.1 + (plan qs a.2).1 ≤ _
    omega

variable {near : Option Nat} {vs : List Words} {st : List Nat} {l i : Nat}

theorem select (size : vs.all (fun v => v.length == 8) = true) :
    let r := DensePruning.select near vs l i st
    let a := path near vs.length l i st
    r.1.length = 8*a.1 ∧ r.2 = a.2 := by
  induction vs generalizing l i st with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at size
    simp only [DensePruning.select,List.length_cons,path]
    split
    · exact ⟨rfl,rfl⟩
    split
    · exact ih size.2
    · obtain ⟨len,post⟩ := ih (st := st) (l := l+1) (i := i/2) size.2
      refine ⟨?_,post⟩
      rw [List.length_append,size.1,len,Nat.mul_add,Nat.mul_one]

theorem width {b : Branch} (valid : Format b) :
    let r := DensePruning.leaf i near b st
    let a := one i near st
    r.1.length = 64 + 8*a.1 ∧ r.2 = a.2 := by
  obtain ⟨len,levels,size⟩ := valid
  simp only [DensePruning.leaf,one]
  split
  · exact ⟨len,rfl⟩
  · have h := select (near := near) (st := st) (l := 0) (i := i) size
    rw [levels] at h
    exact ⟨by rw [List.length_append,len,h.1],h.2⟩

theorem generated (get : Query → Branch) (qs : List Query)
    (valid : ∀ q ∈ qs, Format (get q)) (st : List Nat) :
    ∃ data : Words, data.length = 64*qs.length+8*(plan qs st).1 ∧
      DensePruning.emit qs (qs.map get) st =
        if (plan qs st).2.isEmpty then some data else none := by
  induction qs generalizing st with
  | nil =>
    refine ⟨[],rfl,?_⟩
    cases st <;> rfl
  | cons q qs ih =>
    let near := qs.head?.map Query.tree
    let r := DensePruning.leaf q.tree near (get q) st
    let a := one q.tree near st
    have h : r.1.length = 64+8*a.1 ∧ r.2 = a.2 :=
      width (valid q List.mem_cons_self)
    obtain ⟨xs,len,issued⟩ := ih (fun b mem => valid b (List.mem_cons_of_mem _ mem)) a.2
    refine ⟨r.1 ++ xs,?_,?_⟩
    · rw [List.length_append,h.1,len,List.length_cons]
      change 64+8*a.1 + _ = _ + 8*(a.1 + (plan qs a.2).1)
      omega
    · rw [List.map_cons,DensePruning.emit]
      change (DensePruning.emit qs (qs.map get) r.2).bind _ =
        if (plan qs a.2).2.isEmpty then some (r.1 ++ xs) else none
      rw [h.2,issued]
      split <;> rfl

theorem count {get : Query → Branch} {qs : List Query} {xs : Words}
    (valid : ∀ q ∈ qs, Format (get q))
    (hit : DensePruning.emit qs (qs.map get) st = some xs) :
    (plan qs st).2 = [] ∧ xs.length = 64*qs.length+8*(plan qs st).1 := by
  obtain ⟨data,len,issue⟩ := generated get qs valid st
  rw [issue] at hit
  split at hit <;> try contradiction
  rename_i clear
  cases hit
  exact ⟨List.isEmpty_iff.mp clear,len⟩

#print axioms path_bound
#print axioms max_count
#print axioms select
#print axioms width
#print axioms generated
#print axioms count

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHeightPlan
