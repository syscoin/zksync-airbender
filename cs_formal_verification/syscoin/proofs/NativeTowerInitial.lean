import NativeTowerProduct
import NativeHostPlan

/-! SYSCOIN. Replace every cross-row register and PC product in both
directions by the word-width tower routine. The challenge, register,
and timestamp preconditions follow from the accepted header. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower
open NC4.Sidecar (Word Words)
open Ext (Elem)
open Statement (register initialPC finalPC multiplyRows initialProducts)
attribute [local irreducible] Ext.mul mul

def rows (f : Nat → Elem) :=
  (List.range 32).foldl (fun z i => mul z (f i)) Ext.one

def initial (h : Words) :=
  let ext := externalWords h
  let read := rows fun i => Host.last ext i (register h i)
  let write := rows (Host.first ext)
  (mul read (Host.pc ext (finalPC h)),mul write (Host.pc ext initialPC))

theorem unit_valid : good Ext.one := by
  intro i
  rw [Ext.one,Ext.packed_raw]
  split
  · exact Ext.limb_lt _
  · decide +kernel

theorem rows_eq {f : Nat → Elem} (ok : ∀ i < 32, good (f i)) :
    rows f = multiplyRows f ∧ good (rows f) := by
  have loop (xs : List Nat) (h : ∀ i ∈ xs, i < 32) (z : Elem) (init : good z) :
      xs.foldl (fun x i => mul x (f i)) z = xs.foldl (fun x i => Ext.mul x (f i)) z ∧
      good (xs.foldl (fun x i => mul x (f i)) z) := by
    induction xs generalizing z with
    | nil =>
      rw [List.foldl_nil,List.foldl_nil]
      exact ⟨rfl,init⟩
    | cons i xs ih =>
      rw [List.foldl_cons,List.foldl_cons,corresponds init (ok i (h i (List.mem_cons_self ..)))]
      exact ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem)) _ (Ext.mul_valid _ _)
  exact loop (List.range 32) (fun _ hx => List.mem_range.mp hx) _ unit_valid

theorem initial_eq {h : Words} (len : h.length = 271) (ok : validHead h) :
    initial h = initialProducts h := by
  have safe := safe_of_valid len ok
  have cf (i : Nat) (hi : i < 32) : good (Host.first (externalWords h) i) := by
    rw [Host.first_eq safe hi]
    exact Ext.add_valid _ _
  have cl (i : Nat) (hi : i < 32) : good (Host.last (externalWords h) i (register h i)) := by
    rw [Host.last_eq safe hi]
    exact Ext.add_valid _ _
  have cp (cell : Statement.Cell) : good (Host.pc (externalWords h) cell) := by
    rw [Host.pc_eq safe]
    exact Ext.add_valid _ _
  have rd := rows_eq cl
  have wr := rows_eq cf
  rw [← Host.factors len ok,initial,corresponds rd.2 (cp _),corresponds wr.2 (cp _),rd.1,wr.1]
  rfl

theorem validity {h : Words} (len : h.length = 271) (ok : validHead h) :
    good (initial h).1 ∧ good (initial h).2 := by
  rw [initial_eq len ok]
  exact Statement.product_valid h

#print axioms unit_valid
#print axioms rows_eq
#print axioms initial_eq
#print axioms validity
end RetainedEpilogue.Unified.Host.Tower
