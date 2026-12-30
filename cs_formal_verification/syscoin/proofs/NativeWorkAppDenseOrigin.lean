import NativeWorkAppDenseStages

/-!
Construct the initial 192 words directly from two reduction trees and
bind both initial claims at the transcript coordinates. The offset and
the order of the six Montgomery limbs are checked before decoding.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOrigin
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Reduction (collapse collapse_value element offset initial_claim)
open Weighted (series)
open DenseStages (Ready)
local notation "dec6" => Host.Tower.decode

def flattened (f : Nat → Elem) : Words :=
  List.ofFn fun i : Fin 192 => f (i.val / 6) ⟨i.val % 6,Nat.mod_lt _ (by decide)⟩

def source (x y : Nat → Elem) (n j : Nat) : Elem :=
  if j < 16 then collapse x n j else collapse y n (j-16)

def frame (x y : Nat → Elem) (n : Nat) := flattened (source x y n)

def first (ws : Words) (ch : Words × Seed) : Layer :=
  let raw := (ch.1.take 30).map reduceRaw
  let p := Ext.group 4 raw
  ⟨ch.2,p,[Reduction.claim ws false p,Reduction.claim ws true p],Ext.get raw 4⟩

variable (x y : Nat → Elem)

theorem width (n : Nat) : (frame x y n).length = 192 := List.length_ofFn

theorem recover (f : Nat → Elem) (j : Nat) (lt : j < 32) :
    (Ext.get (flattened f) j).raw = (f j).raw := by
  rw [Ext.get,Ext.packed_raw]
  funext i
  have hi : 6*j+i.val < 192 := by omega
  simp only [RetainedEpilogue.atWord,flattened,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some]
  have eq : (6*j+i.val)/6 = j := by omega
  rw [eq]
  exact congrArg (f j).raw (Fin.ext (by simp))

theorem initial_raw (n : Nat) (wr : Bool) (j : Fin 16) :
    (element (frame x y n) wr j).raw = (collapse (if wr then y else x) n j.val).raw := by
  rw [element,frame,recover _ _ (by cases wr <;> simp [offset] <;> omega)]
  cases wr <;> simp [offset,source,j.isLt]

noncomputable section

theorem component (k : Nat) (wr : Bool) (p : List Elem) (len : p.length = 4) :
    dec6 (Reduction.claim (frame x y (k+1)) wr p) =
      NativeSampler.Layer.weighted (p.map dec6)
        (Local.remainingFn (Weighted.terms (dec6 ∘ (if wr then y else x)) k) []) := by
  obtain ⟨h,v⟩ := initial_claim (frame x y (k+1)) wr p len
  rw [v,← Weighted.weighted_step,Weighted.finite]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn,h]
  intro j h₁ h₂
  rw [List.getElem_ofFn,List.getElem_ofFn,← collapse_value]
  exact congrArg (fun z => Native.point ((List.ofFn z).map BitVec.toNat))
    (initial_raw x y (k+1) wr ⟨j,by simpa only [List.length_ofFn] using h₁⟩)

theorem initial (k : Nat) (ch : Words × Seed) :
    let a := first (frame x y (k+1)) ch
    a.point.length = 4 ∧ Ready x y (k+1) a := by
  let a := first (frame x y (k+1)) ch
  have len : a.point.length = 4 := by simp [a,first,Ext.group]
  refine ⟨len,?_⟩
  change Local.correct (DenseGkr.terms (dec6 ∘ x) (dec6 ∘ y) k (dec6 a.base))
    [] a.point (Weighted.request (frame x y (k+1)) a.point a.base)
  have split :
      Local.remainingFn (DenseGkr.terms (dec6 ∘ x) (dec6 ∘ y) k (dec6 a.base)) [] =
      fun z => Local.remainingFn (Weighted.terms (dec6 ∘ x) k) [] z +
        Local.remainingFn (Weighted.terms (dec6 ∘ y) k) [] z * dec6 a.base := by
    funext z
    simp only [DenseGkr.terms,Local.remainingFn,List.nil_append,Weighted.terms,
      NativeSampler.Layer.relation]
    ring
  unfold Local.correct
  rw [split,Weighted.combine]
  simp only [Weighted.request,Ext.horner,List.foldr_cons,List.foldr_nil,model_add,
    model_mul,model_zero,model_one,zero_mul,add_zero,mul_one]
  rw [component x y k false a.point len,component x y k true a.point len]
  rfl

#print axioms width
#print axioms recover
#print axioms initial_raw
#print axioms component
#print axioms initial

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOrigin
