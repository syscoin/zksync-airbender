import NativeWorkAppDenseWindow

/-!
Boolean columns at a chronological prefix. Evaluate every gate's two
children separately at each endpoint. The Horner recursion preserves
gate order, multiplicity and the common suffix weights.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVectors
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseMoments (Three collect)
open NativeSampler.Layer (interp)
open DenseChildren (mix model_sub mix_value)
local notation "dec6" => Host.Tower.decode

abbrev Col := List Bool → Elem
abbrev Gate := Col × Col

def evaluate (f : Col) : List Elem → Elem
  | [] => f []
  | p::ps => mix (evaluate (fun bs => f (false::bs)) ps)
      (evaluate (fun bs => f (true::bs)) ps) p

def atSuffix (f : Col) (z : List Elem) (bs : List Bool) :=
  evaluate (fun pre => f (pre ++ bs)) z

def single (g : Gate) (z : List Elem) (bs : List Bool) : Three :=
  let a := atSuffix g.1 z (false::bs)
  let b := atSuffix g.2 z (false::bs)
  let c := atSuffix g.1 z (true::bs)
  let d := atSuffix g.2 z (true::bs)
  ⟨Ext.mul a b,Ext.mul c d,Ext.mul (Ext.sub c a) (Ext.sub d b)⟩

def combine3 (b : Elem) (x y : Three) : Three :=
  ⟨Ext.add x.left (Ext.mul y.left b),Ext.add x.right (Ext.mul y.right b),
    Ext.add x.top (Ext.mul y.top b)⟩

def batch (b : Elem) (z : List Elem) (gs : List Gate) (bs : List Bool) : Three :=
  gs.foldr (fun g u => combine3 b (single g z bs) u) ⟨Ext.zero,Ext.zero,Ext.zero⟩

noncomputable section

def pair (g : Gate) : DenseStandard.Pair := (dec6 ∘ g.1,dec6 ∘ g.2)

theorem evaluated (f : Col) (z : List Elem) :
    dec6 (evaluate f z) = interp (dec6 ∘ f) (z.map dec6) := by
  induction z generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [evaluate,mix_value,ih,ih,List.map_cons,interp]
    rfl

theorem suffix (f : Col) (z : List Elem) (bs : List Bool) :
    dec6 (atSuffix f z bs) =
      interp (dec6 ∘ f) (z.map dec6 ++ DenseChildren.point bs) := by
  induction z generalizing f with
  | nil =>
    simp only [atSuffix,evaluate,List.nil_append,List.map_nil,DenseChildren.point,Weighted.select]
    rfl
  | cons p ps ih =>
    rw [atSuffix,evaluate,mix_value,List.map_cons,List.cons_append,interp]
    exact congrArg₂ (· + ·)
      (congrArg ((1-dec6 p)*·) (ih (fun qs => f (false::qs))))
      (congrArg (dec6 p*·) (ih (fun qs => f (true::qs))))

theorem line (f : Col) (z : List Elem) (bs : List Bool) (x : L) :
    interp (dec6 ∘ f) ((z.map dec6 ++ [x]) ++ DenseChildren.point bs) =
      (1-x) * dec6 (atSuffix f z (false::bs)) + x * dec6 (atSuffix f z (true::bs)) := by
  rw [suffix,suffix,List.append_assoc,List.singleton_append]
  exact DenseChildren.interpolation _ _ _ _

theorem product (g : Gate) (z : List Elem) (bs : List Bool) (x : L) :
    let p := (z.map dec6 ++ [x]) ++ DenseChildren.point bs
    DenseMoments.quad x (single g z bs) = interp (pair g).1 p * interp (pair g).2 p := by
  simp only [pair,line,DenseMoments.quad,single,model_mul,model_sub]
  ring

theorem scaled (x : L) (u v : Three) (b : Elem) :
    DenseMoments.quad x (combine3 b u v) =
      DenseMoments.quad x u + DenseMoments.quad x v * dec6 b := by
  simp only [DenseMoments.quad,combine3,model_add,model_mul]
  ring

theorem ordered (gs : List Gate) (z : List Elem) (bs : List Bool) (x : L) (b : Elem) :
    DenseMoments.quad x (batch b z gs bs) =
      DenseAddress.combine (DenseStandard.expanded (gs.map pair)
        ((z.map dec6 ++ [x]) ++ DenseChildren.point bs)) (dec6 b) := by
  induction gs with
  | nil => simp [batch,DenseMoments.quad,DenseAddress.combine,DenseStandard.expanded,model_zero]
  | cons g gs ih =>
    have e : batch b z (g::gs) bs = combine3 b (single g z bs) (batch b z gs bs) := rfl
    rw [e,scaled,product,ih]
    rfl

def ts (gs : List Gate) (b : Elem) := DenseStandard.terms (dec6 b) 1 (gs.map pair)

theorem all_points (gs : List Gate) (b : Elem) (z ps : List Elem) (x : L) :
    DenseMoments.quad x (collect (batch b z gs) ps) =
      NativeSampler.Layer.weighted (ps.map dec6) (Local.remainingFn (ts gs b) (z.map dec6 ++ [x])) := by
  refine DenseMoments.suffix _ _ _ ?_ _
  intro bs
  rw [ordered,Local.remainingFn,ts,DenseStandard.value,one_mul]

#print axioms evaluated
#print axioms suffix
#print axioms line
#print axioms product
#print axioms scaled
#print axioms ordered
#print axioms all_points

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVectors
