import NativeWorkAppDenseJoint
import NativeWorkAppDenseSerialMass

/-!
Adaptive composition on the original ordinary-hash table. A later call
can depend on any returned value of the earlier one. Retain the ordered
raw reads even when a caller returns a negative outcome or stops early.
Agreement is measured once per distinct word over the entire run.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJournal
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits)
open DenseExposure (seen Same)
open DenseDomain (domain oracle)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Fintype.card
variable {α β : Type} {e : Nat}

structure Entry (α : Type) where
  value : α
  log : List Exposure

abbrev Call (α : Type) := Oracle → Entry α

def fixed (x : α) : Call α := fun _ => ⟨x,[]⟩

def nextCall (p : Call α) (q : α → Call β) : Call β := fun H =>
  let a := p H
  let b := q a.value H
  ⟨b.value,a.log ++ b.log⟩

def read (k : Words) : Call Seed := fun H =>
  ⟨⟨Array.ofFn (H k)⟩,[.full k (H k)]⟩

def search (c : DenseDriver.Spec) : Call DenseDriver.Result := fun H =>
  let r := DenseDriver.drive H (DenseSerial.pick c 0) DenseSerial.Run.fuelBound
  ⟨r,r.reads⟩

structure Checked (e : Nat) (p : Call α) : Prop where
  fits : ∀ H, Fits H (p H).log
  replay : ∀ H G, Fits G (p H).log → p H = p G
  bound : ∀ H, seen (p H).log ⊆ domain e

variable {p : Call α} {q : α → Call β}

theorem constant (e : Nat) (x : α) : Checked e (fixed x) := by
  refine ⟨?_,fun _ _ _ => rfl,?_⟩ <;> simp [fixed,Fits,DenseExposure.empty]

theorem compose (a : Checked e p) (b : ∀ x, Checked e (q x)) :
    Checked e (nextCall p q) := by
  constructor
  · intro H
    exact (DenseDriver.appended ..).mpr ⟨a.fits H,(b _).fits H⟩
  · intro H G h
    obtain ⟨f,g⟩ := (DenseDriver.appended ..).mp h
    simp only [nextCall]
    rw [(b _).replay H G g,a.replay H G f]
  · intro H
    simp only [nextCall,DenseExposure.append]
    exact Finset.union_subset (a.bound H) ((b _).bound H)

theorem ordinary {k : Words} (len : k.length ≤ e+10) : Checked e (read k) := by
  constructor
  · intro H
    simp [read,Fits,DenseDriver.Answers]
  · intro H G h
    have d : G k = H k := h _ List.mem_cons_self
    simp only [read,d]
  · intro H c m
    rw [read,DenseExposure.cons,DenseExposure.empty,Finset.union_empty] at m
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m
    exact DenseDomain.mem_iff.mpr len

theorem worker (e : Nat) (c : DenseDriver.Spec) : Checked e (search c) := by
  constructor
  · intro H
    exact DenseDriver.faithful H (DenseSerial.pick c 0) DenseSerial.Run.fuelBound DenseDriver.boot []
  · intro H G h
    have eq := (DenseDriver.cylinder H G (DenseSerial.pick c 0) DenseSerial.Run.fuelBound
      DenseDriver.boot []).mpr h
    simp only [search,DenseDriver.drive,eq]
  · intro H c' m
    have len := DenseDomain.bounded H (DenseSerial.pick c 0) DenseSerial.Run.fuelBound c' m
    exact DenseDomain.mem_iff.mpr (by omega)

noncomputable section

theorem agrees (ok : Checked e p) (H G : Oracle) :
    p G = p H ↔ Same H G (seen (p H).log) := by
  rw [← DenseExposure.fits_iff (ok.fits H)]
  exact ⟨fun h => h ▸ ok.fits G,fun h => (ok.replay H G h).symm⟩

def tables (e : Nat) (p : Call α) (H : Oracle) :=
  Finset.univ.filter fun g : Blocks.Table e => p (oracle g) = p H

theorem mass (ok : Checked e p) (H : Oracle) :
    (tables e p H).card * (2^32)^(seen (p H).log).card = Fintype.card (Blocks.Table e) := by
  have eq : tables e p H = DenseJoint.tables e H (seen (p H).log) := by
    ext t
    simp only [tables,DenseJoint.tables,Finset.mem_filter,agrees ok]
  rw [eq]
  exact DenseJoint.mass (ok.bound H) H


open Finset

def paths (e : Nat) (p : Call α) :=
  (univ : Finset (Blocks.Table e)).image fun t => p (oracle t)

def weight (e : Nat) (a : Entry α) := (2^32)^((domain e).card - (seen a.log).card)

theorem free (ok : Checked e p) (H : Oracle) :
    (tables e p H).card = weight e (p H) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2^32 : Nat)^(seen (p H).log).card by positivity)
  rw [mass ok,DenseDomain.total,weight,← pow_add,Nat.sub_add_cancel (card_le_card (ok.bound H))]

theorem group (ok : Checked e p) (keep : Entry α → Prop) :
    (univ.filter fun t : Blocks.Table e => keep (p (oracle t))).card =
      ∑ a ∈ (paths e p).filter keep, weight e a := by
  let selected := (paths e p).filter keep
  have matchSet : (univ.filter fun t : Blocks.Table e => keep (p (oracle t))) =
      (univ.filter fun t : Blocks.Table e => p (oracle t) ∈ selected) := by
    ext t
    have m : p (oracle t) ∈ paths e p := mem_image_of_mem _ (mem_univ t)
    simp only [selected,mem_filter,m,true_and]
  rw [matchSet,← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro a ha
  obtain ⟨t,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  exact free ok (oracle t)

theorem conservation (ok : Checked e p) :
    (∑ a ∈ paths e p, weight e a) = Fintype.card (Blocks.Table e) := by
  simpa only [filter_true,card_univ] using (group ok (fun _ => True)).symm

#print axioms constant
#print axioms compose
#print axioms ordinary
#print axioms worker
#print axioms agrees
#print axioms mass
#print axioms free
#print axioms group
#print axioms conservation

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJournal
