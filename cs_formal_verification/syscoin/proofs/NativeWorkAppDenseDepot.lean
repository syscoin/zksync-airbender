import NativeWorkAppDenseSupply

/-!
Commit the base tree once. The cache is an extensional projection
of that traversal. Every in-range lookup, including every later
sibling, is determined by the same journal, on any ordinary table.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDepot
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
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseDriver (Fits)
open DenseBranches (node forest)
attribute [local irreducible] DenseWhir.digest DensePaths.node node forest
open scoped Classical
local notation "dec6" => Host.Tower.decode
structure Image where
  cap : Words
  atNode : Nat → Nat → Words

def tree (f : Leaves) := forest f 20 (List.range 16)

def contains (l i : Nat) : Prop := l ≤ 20 ∧ i / 2^(20-l) < 16

instance (l i : Nat) : Decidable (contains l i) := by unfold contains; infer_instance

def build (f : Leaves) : Call Image := fun H =>
  let r := tree f H
  ⟨⟨r.value,fun l i => if contains l i then (node f l i H).value else []⟩,r.log⟩

variable {m : Nat} {f : Leaves} {H G : Oracle}

theorem certified (width : ∀ i, (f i).length = 64) (room : 64 ≤ m+10) (n i : Nat) :
    Checked m (node f n i) := by
  induction n generalizing i with
  | zero => rw [node]; exact DenseBranches.checked_hash _ (by rw [width]; exact room)
  | succ n ih =>
    rw [node]
    apply DenseJournal.compose (ih _)
    intro a
    apply DenseJournal.compose (ih _)
    intro b
    apply DenseBranches.checked_hash
    simp only [List.length_append,List.length_take]
    omega

theorem grove (width : ∀ i, (f i).length = 64) (room : 64 ≤ m+10) (n : Nat)
    (xs : List Nat) : Checked m (forest f n xs) := by
  induction xs with
  | nil => rw [forest]; exact DenseJournal.constant ..
  | cons x xs ih =>
    rw [forest]
    apply DenseJournal.compose (certified width room _ _)
    intro a
    apply DenseJournal.compose ih
    exact fun _ => DenseJournal.constant ..

theorem part {n j : Nat} {xs : List Nat} (mem : j ∈ xs)
    (fits : Fits G (forest f n xs H).log) : Fits G (node f n j H).log := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    simp only [forest,nextCall,DenseJournal.fixed,List.append_nil] at fits
    obtain ⟨a,b⟩ := (DenseDriver.appended ..).mp fits
    rcases List.mem_cons.mp mem with rfl | tail
    · exact a
    · exact ih tail b

theorem below (n l i : Nat) (fits : Fits G (node f (l+n) (i/2^n) H).log) :
    Fits G (node f l i H).log := by
  induction n with
  | zero => simpa using fits
  | succ n ih =>
    rw [← Nat.add_assoc,pow_succ,← Nat.div_div_eq_div_mul,node] at fits
    simp only [nextCall] at fits
    obtain ⟨left,rest⟩ := (DenseDriver.appended ..).mp fits
    have right := ((DenseDriver.appended ..).mp rest).1
    apply ih
    rcases (show i/2^n = 2*(i/2^n/2) ∨ i/2^n = 2*(i/2^n/2)+1 by omega) with eq | eq
    · rw [eq]; exact left
    · rw [eq]; exact right

theorem available {l i : Nat} (h : contains l i) (fits : Fits G (tree f H).log) :
    Fits G (node f l i H).log := by
  apply below (20-l)
  rw [Nat.add_sub_of_le h.1]
  exact part (List.mem_range.mpr h.2) fits

theorem checked (width : ∀ i, (f i).length = 64) (room : 64 ≤ m+10) :
    Checked m (build f) := by
  have g : Checked m (tree f) := grove width room _ _
  refine ⟨g.fits,?_,g.bound⟩
  intro H G fits
  have eq := g.replay H G fits
  simp only [build,eq]
  congr 2
  funext l i
  split
  · rename_i h
    rw [(certified width room l i).replay H G (available h fits)]
  · rfl

theorem count (f : Leaves) (H : Oracle) :
    (build f H).value.cap.length = 128 ∧ (build f H).log.length = 33554416 := by
  have h := DenseBranches.count f 20 H (List.range 16)
  rw [List.length_range] at h
  exact h

theorem bound (f : Leaves) : DensePaths.Bound f 20 (build f concrete).value.cap := by
  change DensePaths.Bound f 20 (forest f 20 (List.range 16) concrete).value
  rw [DenseBranches.concrete_list]
  exact DenseCanopy.bound _ _

#print axioms certified
#print axioms grove
#print axioms part
#print axioms below
#print axioms available
#print axioms checked
#print axioms count
#print axioms bound

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDepot
