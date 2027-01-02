import NativeWorkAppDenseConnection

/-!
Multilinear coefficients and the little-endian monomial vector.
A true bit takes a difference, a false bit takes the constant part.
The first coordinate is the fastest varying index in both arrays.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMobius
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
open DenseChildren (model_sub address)
open DenseParabola (fold)
open DenseQuadratic (powers)
open NativeSampler.Layer (interp)
local notation "dec6" => Host.Tower.decode

def side (t : Col) (b : Bool) : Col := fun bs => t (b::bs)

def coeff (t : Col) : List Bool → Elem
  | [] => t []
  | false::bs => coeff (side t false) bs
  | true::bs => Ext.sub (coeff (side t true) bs) (coeff (side t false) bs)

def foldCoeff (t : Col) (r : Elem) : Col := fun bs =>
  Ext.add (coeff t (false::bs)) (Ext.mul (coeff t (true::bs)) r)

def order : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (order n).flatMap fun bs => [false::bs,true::bs]

def vector (t : Col) (n : Nat) := (order n).map (coeff t)

theorem paired (xs : List (List Bool)) :
    (xs.flatMap (fun bs => [false::bs,true::bs])).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil]; omega

theorem size (n : Nat) : (order n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [order,paired,ih,pow_succ,Nat.mul_comm]

theorem width (t : Col) (n : Nat) : (vector t n).length = 2^n := by
  rw [vector,List.length_map,size]

theorem numbers (xs : List (List Bool)) (i : Nat)
    (h : xs.map address = List.range' i xs.length) :
    (xs.flatMap fun bs => [false::bs,true::bs]).map address = List.range' (2*i) (2*xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at h
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.length_cons,ih (i+1) h.2,address,h.1]
    rw [show 2*(xs.length+1) = 2*xs.length+1+1 by omega,List.range'_succ,List.range'_succ]
    simp [Nat.mul_add,Nat.add_assoc]

theorem positions (n : Nat) : (order n).map address = List.range (2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := numbers (order n) 0 (by rw [ih,size,List.range_eq_range'])
    rw [order,k,size,pow_succ,Nat.mul_comm 2 (2^n),List.range_eq_range']

noncomputable section

attribute [local irreducible] Host.Tower.decode

theorem linear (x y : Col) (r : Elem) (bs : List Bool) :
    dec6 (coeff (fun q => DenseChildren.mix (x q) (y q) r) bs) =
      (1-dec6 r)*dec6 (coeff x bs) + dec6 r * dec6 (coeff y bs) := by
  induction bs generalizing x y with
  | nil => rw [coeff,coeff,coeff,DenseChildren.mix_value]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [coeff]
      exact ih (side x false) (side y false)
    | true =>
      simp only [coeff,model_sub]
      have e (b : Bool) :
          side (fun q => DenseChildren.mix (x q) (y q) r) b =
            fun q => DenseChildren.mix (side x b q) (side y b q) r := rfl
      rw [e,e,ih,ih]
      ring

theorem commute (t : Col) (r : Elem) (bs : List Bool) :
    dec6 (foldCoeff t r bs) = dec6 (coeff (DenseParabola.fold t r) bs) := by
  have h := linear (side t false) (side t true) r bs
  rw [foldCoeff,coeff,coeff,model_add,model_mul,model_sub]
  apply Eq.trans _ h.symm
  ring


theorem interleave (t : Col) (x : Elem) (xs : List (List Bool)) :
    let u := (xs.flatMap fun bs => [false::bs,true::bs]).map (coeff t)
    let p := Ext.mul x x
    dec6 (Ext.horner u x) =
      (1-dec6 x)*dec6 (Ext.horner (xs.map (coeff (side t false))) p) +
      dec6 x*dec6 (Ext.horner (xs.map (coeff (side t true))) p) := by
  induction xs with
  | nil => simp [Ext.horner,model_zero]
  | cons v xs ih =>
    simp only [Ext.horner] at ih
    simp only [Ext.horner,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.foldr_cons,coeff,model_add,model_mul,model_sub,ih]
    ring

theorem eval (t : Col) (x : Elem) (n : Nat) :
    dec6 (Ext.horner (vector t n) x) = interp (dec6 ∘ t) (powers x n) := by
  induction n generalizing x t with
  | zero => simp [vector,order,Ext.horner,coeff,powers,interp,model_add,model_mul,model_zero]
  | succ n ih =>
    unfold vector at *
    rw [order,interleave,ih,ih,powers,interp]
    rfl

def folded (t : Col) (n : Nat) (r : Elem) := (order n).map (foldCoeff t r)

theorem agrees (t : Col) (n : Nat) (r : Elem) :
    (folded t n r).map dec6 = (vector (DenseParabola.fold t r) n).map dec6 := by
  simp only [folded,vector,List.map_map,Function.comp_def,commute]

theorem eq_horner (x : Elem) (xs ys : List Elem) (e : xs.map dec6 = ys.map dec6) :
    dec6 (Ext.horner xs x) = dec6 (Ext.horner ys x) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨h,k⟩ := List.cons.inj e
      specialize ih _ k
      unfold Ext.horner at *
      rw [List.foldr_cons,List.foldr_cons,model_add,model_add,model_mul,model_mul,ih,h]

theorem outside (t : Col) (n : Nat) (r x : Elem) :
    dec6 (Ext.horner (folded t n r) x) =
      interp (DenseQuadratic.bindRow (dec6 ∘ t) (dec6 r)) (powers x n) := by
  rw [eq_horner _ _ _ (agrees t n r),eval,DenseParabola.folded]

#print axioms paired
#print axioms size
#print axioms width
#print axioms numbers
#print axioms positions
#print axioms linear
#print axioms commute
#print axioms interleave
#print axioms eval
#print axioms agrees
#print axioms eq_horner
#print axioms outside

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMobius
