import NativeTowerPlan

/-! SYSCOIN. Re-evaluate each 16-element permutation product using the
exact host multiplication. The range indices are in extension elements.
The conversion to six-word offsets is internal. -/
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 2048
namespace RetainedEpilogue.Unified.Host.Tower.Replay
open NC4.Sidecar (Word Words Event Walk stream)
open NC4.Sidecar.Setup (Cache)
open Counted
open Ext (Elem)
open Statement (Totals Main)
attribute [local irreducible] Ext.mul mul

abbrev Values := Elem × Elem

def pairOf (z : Totals) : Values := (z.read,z.write)

def span (evals : Words) (j : Nat) : Elem :=
  (Ext.group 16 (evals.drop (6*j))).foldl mul Ext.one

def extend (evals : Words) (it : Bool) (old : Elem) (j : Nat) :=
  let new := mul old (span evals j)
  if it then mul new (span evals (128+j)) else new

def advance (it : Bool) (old : Values) (evals : Words) : Values :=
  (extend evals it old.1 0,extend evals it old.2 16)

theorem fold_agrees (xs : List Elem) (ok : ∀ x ∈ xs, good x) (z : Elem)
    (init : good z) :
    xs.foldl mul z = xs.foldl Ext.mul z ∧ good (xs.foldl mul z) := by
  induction xs generalizing z with
  | nil =>
    rw [List.foldl_nil,List.foldl_nil]
    exact ⟨rfl,init⟩
  | cons x xs ih =>
    have h : good x := ok x List.mem_cons_self
    have rest : ∀ a ∈ xs, good a := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    have back := ih rest (Ext.mul z x) (Ext.mul_valid z x)
    change xs.foldl mul (mul z x) = xs.foldl Ext.mul (Ext.mul z x) ∧ good (xs.foldl mul (mul z x))
    rw [corresponds init h]
    exact back

theorem span_agrees {evals : Words} (ok : evals.all canonical = true) (j : Nat) :
    span evals j = Gkr.rangeProduct evals j ∧ good (span evals j) := by
  have safe : (evals.drop (6*j)).all canonical = true :=
    List.all_eq_true.mpr fun x hx => List.all_eq_true.mp ok x (List.mem_of_mem_drop hx)
  have checked : ∀ x ∈ Ext.group 16 (evals.drop (6*j)), good x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Gkr.valid_get (j:=i) safe
  unfold span Gkr.rangeProduct
  exact fold_agrees _ checked _ unit_valid

theorem extend_agrees {evals : Words} {old : Elem} (ok : evals.all canonical = true)
    (init : good old) (it : Bool) (j : Nat) (last : Elem)
    (ended : it = true → last = Gkr.rangeProduct evals (128+j)) :
    extend evals it old j = Statement.product it old (Gkr.rangeProduct evals j) last := by
  have one (k : Nat) (z : Elem) (hz : good z) :
      mul z (span evals k) = Ext.mul z (Gkr.rangeProduct evals k) :=
    (corresponds hz (span_agrees ok k).2).trans
      (congrArg (Ext.mul z) (span_agrees ok k).1)
  cases it with
  | false =>
    simp only [extend,Statement.product,Bool.false_eq_true,↓reduceIte]
    exact one j old init
  | true =>
    simp only [extend,Statement.product,↓reduceIte,ended rfl]
    exact (congrArg (fun y => mul y (span evals (128+j))) (one j old init)).trans
      (one (128+j) (Ext.mul old (Gkr.rangeProduct evals j)) (Ext.mul_valid _ _))

theorem same_update {evals : Words} {z : Totals} {it : Bool} {out : Gkr.Output}
    (ok : evals.all canonical = true) (init : admissible z) (tag : Words) (p : Initial)
    (first : out.permRead = Gkr.rangeProduct evals 0)
    (second : out.permWrite = Gkr.rangeProduct evals 16)
    (last : it = true → out.itRead = Gkr.rangeProduct evals 128 ∧
      out.itWrite = Gkr.rangeProduct evals 144) :
    advance it (pairOf z) evals = pairOf (Statement.contribute tag it z p out) := by
  refine Prod.ext ?_ ?_
  · exact (extend_agrees ok init.1 it 0 out.itRead (fun h => (last h).1)).trans
      (congrArg (fun a => Statement.product it z.read a out.itRead) first.symm)
  · exact (extend_agrees ok init.2 it 16 out.itWrite (fun h => (last h).2)).trans
      (congrArg (fun a => Statement.product it z.write a out.itWrite) second.symm)

#print axioms fold_agrees
#print axioms span_agrees
#print axioms extend_agrees
#print axioms same_update
end RetainedEpilogue.Unified.Host.Tower.Replay
