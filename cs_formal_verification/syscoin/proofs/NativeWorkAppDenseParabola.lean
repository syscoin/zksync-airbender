import NativeWorkAppDenseMixing

/-!
Produce all three WHIR coefficients before seeing the folding challenge.
Keep the point term separate from the ordered list of additional terms.
Every occurrence contributes, including duplicate points and zero scales.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseParabola
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseVectors (Col evaluate evaluated)
open DenseChildren (model_sub)
open DenseWhir (Fold Term)
open DensePackets (pack decoded)
open DenseQuadratic (line honest lines proposed powers)
open Polynomial
local notation "dec6" => Host.Tower.decode

structure Coeff where
  a : Elem
  b : Elem
  c : Elem

def packet (u : Coeff) := pack [u.a,u.b,u.c]

def combine (u v : Coeff) : Coeff :=
  ⟨Ext.add u.a v.a,Ext.add u.b v.b,Ext.add u.c v.c⟩

def coeff (a b z w : Elem) : Coeff :=
  let u := Ext.sub Ext.one z
  let v := Ext.sub z u
  let d := Ext.sub b a
  ⟨Ext.mul (Ext.mul a u) w,Ext.mul (Ext.add (Ext.mul d u) (Ext.mul a v)) w,
    Ext.mul (Ext.mul d v) w⟩

def mainTerm (t : Col) (ps : List Elem) (z w : Elem) :=
  coeff (evaluate (fun bs => t (false::bs)) ps)
    (evaluate (fun bs => t (true::bs)) ps) z w

def squares (z : Elem) : Nat → List Elem
  | 0 => []
  | n+1 => z :: squares (Ext.mul z z) n

def extras (t : Col) (n : Nat) : List Term → Coeff
  | [] => ⟨Ext.zero,Ext.zero,Ext.zero⟩
  | h::hs =>
    combine (mainTerm t (squares (Ext.mul h.base h.base) n) h.base h.coeff) (extras t n hs)

def message (t : Col) (f : Fold) (z : Elem) (zs : List Elem) :=
  packet (combine (mainTerm t zs z f.scale) (extras t zs.length f.entries))

def fold (t : Col) (r : Elem) : Col := fun bs =>
  DenseChildren.mix (t (false::bs)) (t (true::bs)) r

noncomputable section

def poly (u : Coeff) : L[X] :=
  C (dec6 u.a) + (C (dec6 u.b) + C (dec6 u.c) * X) * X

theorem packet_value (u : Coeff) : proposed (packet u) = poly u := by
  rw [proposed,packet,decoded _ 0 (by simp),decoded _ 1 (by simp),decoded _ 2 (by simp)]
  rfl

theorem add (u v : Coeff) : poly (combine u v) = poly u + poly v := by
  simp only [poly,combine,model_add,map_add]
  ring

theorem single (t : Col) (ps : List Elem) (z w : Elem) :
    poly (mainTerm t ps z w) = line (dec6 ∘ t) (ps.map dec6) (dec6 z) (dec6 w) := by
  simp only [mainTerm,poly,coeff,line,NativeSampler.eqLine,model_mul,model_add,model_sub,
    model_one,evaluated,Function.comp_def,map_mul,map_add,map_sub,map_one]
  ring

theorem square_list (z : Elem) (n : Nat) :
    (squares z n).map dec6 = powers z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [squares,List.map_cons,ih,powers]

theorem contributions (t : Col) (n : Nat) (xs : List Term) :
    poly (extras t n xs) = lines (dec6 ∘ t) n xs := by
  induction xs with
  | nil => simp [lines,extras,poly,model_zero]
  | cons h hs ih => rw [extras,add,single,square_list,ih,lines]

theorem generated (t : Col) (f : Fold) (z : Elem) (zs : List Elem) :
    proposed (message t f z zs) = honest (dec6 ∘ t) f z zs := by
  rw [message,packet_value,add,single,contributions,honest]

theorem folded (t : Col) (r : Elem) :
    dec6 ∘ fold t r = DenseQuadratic.bindRow (dec6 ∘ t) (dec6 r) := by
  funext bs
  exact DenseChildren.mix_value _ _ _


theorem size (t : Col) (f : Fold) (z : Elem) (zs : List Elem) :
    (message t f z zs).length = 18 := by
  rw [message,packet,DensePackets.length]
  rfl

theorem limbs (x : Elem) (h : Host.good x) : (Ext.toList x).all canonical = true := by
  apply List.all_eq_true.mpr
  intro w hw
  exact decide_eq_true ((NC4.Raw.checked w).mp ((Host.Tower.canonical_list h).2 w hw))

theorem reduced (t : Col) (f : Fold) (z : Elem) (zs : List Elem) :
    (message t f z zs).all canonical = true := by
  simp only [message,packet,pack,List.flatMap_cons,List.flatMap_nil,combine,List.all_append,
    limbs _ (Ext.add_valid _ _),List.all_nil,Bool.and_true]

theorem guard_iff {q : Elem} (hq : Host.good q) (xs : Words) :
    Ext.equal q (DenseWhir.endpoints xs) = true ↔
      dec6 q = (proposed xs).eval 0 + (proposed xs).eval 1 := by
  rw [DenseWhir.endpoints,DenseCubic.eq_iff hq (Ext.add_valid _ _)]
  simp only [model_add,proposed,eval_add,eval_mul,eval_X,eval_C]
  ring

variable {t : Col} {f : Fold} {z : Elem} {zs : List Elem}

theorem accepts (shape : f.z = z::zs) (hc : Host.good f.claim)
    (h : dec6 f.claim = DenseQuadratic.truth (dec6 ∘ t) f) :
    Ext.equal f.claim (DenseWhir.endpoints (message t f z zs)) = true := by
  rw [guard_iff hc,generated,(DenseQuadratic.formula _ _ shape).2,h]

def nextClaim (xs : Words) (a : Elem) := Ext.horner (Ext.group 3 xs) a

theorem carried (shape : f.z = z::zs) (s : DenseWhir.State) (a : Elem) :
    let q := nextClaim (message t f z zs) a
    Host.good q ∧ dec6 q = DenseQuadratic.truth (dec6 ∘ fold t a)
      (DenseQuadratic.transition f zs s q a) := by
  refine ⟨Ext.horner_valid _ _,?_⟩
  dsimp only [nextClaim]
  rw [DenseQuadratic.scalar,generated,folded,DenseQuadratic.updated _ _ shape]

#print axioms packet_value
#print axioms add
#print axioms single
#print axioms square_list
#print axioms contributions
#print axioms generated
#print axioms folded
#print axioms size
#print axioms limbs
#print axioms reduced
#print axioms guard_iff
#print axioms accepts
#print axioms carried

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseParabola
