import NativeWorkAppDenseStandardSteps

/-!
Raw terminal packet encoding. The four- and eight-value packets contain
row-product interpolations. The last contains physical columns followed
by the two skipped-bit address expressions in verifier order.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePackets
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseVectors (Col Gate pair)
open NativeSampler.Layer (interp)
open DenseStandard (Context)
local notation "dec6" => Host.Tower.decode

def pack (xs : List Elem) : Words := xs.flatMap Ext.toList

def claims (gs : List Gate) (z : List Elem) : List Elem :=
  gs.map fun g => DenseVectors.evaluate (fun bs => Ext.mul (g.1 bs) (g.2 bs)) z

def physical (a : Masks.Job) (j : Nat) : Col := fun bs =>
  Poly.raw (MemoryCells.raw (a.read j (DenseChildren.address bs)).toNat).val

def linear (z : List Elem) (k : Nat) :=
  Ext.dot z ((List.range z.length).map (fun i => Whir.ofNat (2^(k+i))))

def terminal (a : Masks.Job) (z : List Elem) : List Elem :=
  ((List.range 32).map fun i => DenseVectors.evaluate (physical a i) z) ++
    [linear (z.take 14) 2,linear (z.drop 14) 0]

theorem length (xs : List Elem) : (pack xs).length = 6 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack,List.flatMap_cons,List.length_append,Ext.toList,List.length_ofFn,← pack,ih,
      List.length_cons]
    omega

theorem get (xs : List Elem) (j : Nat) (hj : j < xs.length) :
    (Ext.get (pack xs) j).raw = xs[j].raw := by
  rw [Ext.get,Ext.packed_raw]
  funext i
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [pack,List.flatMap_cons,← pack,RetainedEpilogue.atWord]
    cases j with
    | zero =>
      fin_cases i <;> rfl
    | succ j =>
      have h : j < xs.length := by simpa using hj
      have sz : (Ext.toList x).length = 6 := List.length_ofFn
      rw [List.getElem?_append_right (by omega),sz,show 6*(j+1)+i.val-6 = 6*j+i.val by omega,
        List.getElem_cons_succ]
      exact ih j h

theorem count (a : Masks.Job) (z : List Elem) : (terminal a z).length = 34 := by
  simp [terminal]

theorem virtual (a : Masks.Job) (z : List Elem) (len : z.length = 24) :
    DenseWhir.virtual z (pack (terminal a z)) = true := by
  have lo := get (terminal a z) 32 (by rw [count]; decide)
  have hi := get (terminal a z) 33 (by rw [count]; decide)
  simp only [DenseWhir.virtual,len,beq_self_eq_true,Ext.equal,lo,hi]
  simp [terminal,List.getElem_append_right,linear]

noncomputable section

theorem decoded (xs : List Elem) (j : Nat) (hj : j < xs.length) :
    dec6 (Ext.get (pack xs) j) = dec6 xs[j] :=
  congrArg (fun v => Native.point ((List.ofFn v).map BitVec.toNat)) (get xs j hj)

theorem group (xs : List Elem) (n : Nat) (len : xs.length = n) :
    (Ext.group n (pack xs)).map dec6 = xs.map dec6 := by
  apply List.ext_getElem
  · simp [Ext.group,len]
  intro j h₁ h₂
  simp only [Ext.group,List.getElem_map,List.getElem_range]
  exact decoded xs j (by simpa using h₂)

theorem offer (gs : List Gate) (z : List Elem) :
    DenseStandard.offered gs.length (pack (claims gs z)) =
      DenseStandard.claims (gs.map DenseVectors.pair) (z.map dec6) := by
  rw [DenseStandard.offered,group _ _ (by simp [claims])]
  simp only [claims,DenseStandard.claims,List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply,DenseVectors.evaluated]
  apply congrArg (fun f => interp f (z.map dec6))
  funext bs
  exact model_mul _ _

theorem opens (d : Masks.Jobs) (z : List Elem) (i : Fin 32) :
    DenseAddress.Opens d z (pack (terminal (d 6) z)) i.val := by
  rw [DenseAddress.Opens,decoded _ _ (by rw [count]; exact Nat.lt_trans i.isLt (by decide))]
  have lt : i.val < ((List.range 32).map fun c =>
      DenseVectors.evaluate (physical (d 6) c) z).length := by simp
  simp only [terminal,List.getElem_append_left lt,List.getElem_map,
    List.getElem_range,DenseVectors.evaluated]
  apply congrArg (fun f => interp f (z.map dec6))
  funext bs
  simp only [Function.comp_apply,physical,DenseAddress.physical,DenseWindow.raw_value,
    DenseChildren.address_eq]

#print axioms length
#print axioms get
#print axioms count
#print axioms virtual
#print axioms decoded
#print axioms group
#print axioms offer
#print axioms opens

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePackets
