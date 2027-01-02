import NativeWorkAppDenseCanopy

/-!
Evaluate the first intermediate tree on the same ordinary table.
Record every leaf and parent visit even if keys repeat. The order is
logical left-to-right postorder, not a claim about thread scheduling.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBranches
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseVectors (Col)
open DensePaths (Leaves)
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseCanopy (list)
open Blocks.Concrete
open scoped Classical
attribute [local irreducible] DensePaths.node DenseWhir.digest
local notation "dec6" => Host.Tower.decode

def hash (xs : Words) : Call Words :=
  nextCall (DenseJournal.read xs) fun d => DenseJournal.fixed (List.ofFn d)

def node (f : Leaves) : Nat → Nat → Call Words
  | 0,i => hash (f i)
  | n+1,i =>
    nextCall (node f n (2*i)) fun a =>
    nextCall (node f n (2*i+1)) fun b => hash (a.take 8 ++ b.take 8)

def forest (f : Leaves) (n : Nat) : List Nat → Call Words
  | [] => DenseJournal.fixed []
  | i::is =>
    nextCall (node f n i) fun a =>
    nextCall (forest f n is) fun b => DenseJournal.fixed (a ++ b)

def make (t : Col) (r : Elem) := forest (DenseStripes.leaf t r) 16 (List.range 16)

variable {m : Nat} {f : Leaves}

theorem checked_hash (xs : Words) (h : xs.length ≤ m+10) : Checked m (hash xs) := by
  apply DenseJournal.compose (DenseJournal.ordinary h)
  exact fun _ => DenseJournal.constant ..

theorem checked_node (width : ∀ i, (f i).length = 192) (room : 192 ≤ m+10) (n i : Nat) :
    Checked m (node f n i) := by
  induction n generalizing i with
  | zero => exact checked_hash _ (by rw [width]; exact room)
  | succ n ih =>
    rw [node]
    apply DenseJournal.compose (ih _)
    intro a
    apply DenseJournal.compose (ih _)
    intro b
    apply checked_hash
    simp only [List.length_append,List.length_take]
    omega

theorem checked_forest (width : ∀ i, (f i).length = 192) (room : 192 ≤ m+10) (n : Nat)
    (xs : List Nat) : Checked m (forest f n xs) := by
  induction xs with
  | nil => exact DenseJournal.constant ..
  | cons x xs ih =>
    rw [forest]
    apply DenseJournal.compose (checked_node width room _ _)
    intro a
    apply DenseJournal.compose ih
    exact fun _ => DenseJournal.constant ..

theorem checked (t : Col) (r : Elem) (room : 192 ≤ m+10) : Checked m (make t r) :=
  checked_forest (DenseStripes.width t r) room _ _

theorem visits (f : Leaves) (H : Oracle) (n i : Nat) :
    (node f n i H).value.length = 8 ∧ (node f n i H).log.length+1 = 2^(n+1) := by
  induction n generalizing i with
  | zero => simp [node,hash,nextCall,DenseJournal.fixed,DenseJournal.read]
  | succ n ih =>
    have a := (ih (2*i)).2
    have b := (ih (2*i+1)).2
    simp only [node,hash,nextCall,DenseJournal.fixed,DenseJournal.read,List.length_ofFn,
      List.length_append,List.length_cons,List.length_nil,List.append_nil,pow_succ _ (n+1)]
    exact ⟨trivial,by omega⟩

theorem count (f : Leaves) (n : Nat) (H : Oracle) (xs : List Nat) :
    (forest f n xs H).value.length = 8*xs.length ∧
      (forest f n xs H).log.length = (2^(n+1)-1)*xs.length := by
  induction xs with
  | nil => simp [forest,DenseJournal.fixed]
  | cons i xs ih =>
    obtain ⟨width,calls⟩ := visits f H n i
    simp only [forest,nextCall,DenseJournal.fixed,List.length_append,List.append_nil,
      List.length_cons,width,ih.1,ih.2,Nat.mul_succ]
    constructor <;> omega

theorem total (t : Col) (r : Elem) (H : Oracle) :
    (make t r H).value.length = 128 ∧ (make t r H).log.length = 2097136 := by
  have h := count (DenseStripes.leaf t r) 16 H (List.range 16)
  rw [List.length_range] at h
  exact h


theorem digest (xs : Words) : (hash xs concrete).value = DenseWhir.digest xs := by
  change List.ofFn ((DenseCascade.hashes concrete).hash xs).get = _
  rw [DenseCascade.honest,DenseWhir.digest]

theorem concrete_node (f : Leaves) (n i : Nat) :
    (node f n i concrete).value = DensePaths.node f n i := by
  induction n generalizing i with
  | zero => rw [node,digest,DensePaths.node]
  | succ n ih =>
    simp only [node,nextCall,ih,digest,DensePaths.node,List.take_of_length_le
      (DensePaths.size _ _ _).le]

theorem concrete_list (f : Leaves) (n : Nat) (xs : List Nat) :
    (forest f n xs concrete).value = DenseCanopy.list f n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [forest,nextCall,DenseJournal.fixed,concrete_node,ih,DenseCanopy.list,
      List.flatMap_cons]

theorem commitment (t : Col) (r : Elem) :
    (make t r concrete).value = DenseCanopy.first t r ∧
      DensePaths.Bound (DenseStripes.leaf t r) 16 (make t r concrete).value := by
  have same : (make t r concrete).value = DenseCanopy.first t r := concrete_list _ _ _
  rw [same]
  exact ⟨rfl,(DenseCanopy.committed _ _).2⟩

#print axioms checked_hash
#print axioms checked_node
#print axioms checked_forest
#print axioms checked
#print axioms visits
#print axioms count
#print axioms total
#print axioms digest
#print axioms concrete_node
#print axioms concrete_list
#print axioms commitment

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBranches
