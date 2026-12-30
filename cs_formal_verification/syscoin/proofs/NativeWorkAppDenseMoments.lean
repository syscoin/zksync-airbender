import NativeWorkAppDenseChildren

/-!
Reconstruct a quadratic from both endpoints and its leading coefficient.
At each low-bit step, aggregate all three over the untouched suffix.
The identity holds simultaneously for every possible next challenge.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMoments
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseChildren (Quad mix mix_value model_sub)
open NativeSampler.Layer (relation fixHead)
local notation "dec6" => Host.Tower.decode

structure Three where
  left : Elem
  right : Elem
  top : Elem

def prod2 (b : Elem) (v : Quad) : Elem :=
  Ext.add (Ext.mul v.a v.b) (Ext.mul b (Ext.mul v.c v.d))

def diff (r l : Quad) : Quad :=
  ⟨Ext.sub r.a l.a,Ext.sub r.b l.b,Ext.sub r.c l.c,Ext.sub r.d l.d⟩

def leaf (t : DenseChildren.Table) (b : Elem) (bs : List Bool) : Three :=
  let l := t (false::bs)
  let r := t (true::bs)
  ⟨prod2 b l,prod2 b r,prod2 b (diff r l)⟩

def blend (l r : Three) (p : Elem) : Three :=
  ⟨mix l.left r.left p,mix l.right r.right p,mix l.top r.top p⟩

def collect (u : List Bool → Three) : List Elem → Three
  | [] => u []
  | p::ps => blend (collect (fun bs => u (false::bs)) ps)
      (collect (fun bs => u (true::bs)) ps) p

noncomputable section

def quad (x : L) (m : Three) : L :=
  dec6 m.left + x*(dec6 m.right - dec6 m.left - dec6 m.top) + x^2*dec6 m.top

def batched (b : L) (v : DenseGkr.Four) : L := v.1.1*v.1.2 + b*(v.2.1*v.2.2)

theorem mixed (x : L) (l r : Three) (p : Elem) :
    quad x (blend l r p) = (1-dec6 p)*quad x l + dec6 p*quad x r := by
  simp only [quad,blend,mix_value]
  ring

theorem endpoints (x : L) (t : DenseChildren.Table) (b : Elem) (bs : List Bool) :
    quad x (leaf t b bs) = batched (dec6 b) (DenseChildren.merge x
      (DenseChildren.value (t (false::bs))) (DenseChildren.value (t (true::bs)))) := by
  simp only [quad,leaf,prod2,diff,model_add,model_mul,model_sub,batched,
    DenseChildren.merge,DenseChildren.value]
  ring

theorem suffix (x : L) (u : List Bool → Three) (r : List L → L)
    (matchesAt : ∀ bs, quad x (u bs) = r (DenseChildren.point bs)) (ps : List Elem) :
    quad x (collect u ps) = NativeSampler.Layer.weighted (ps.map dec6) r := by
  induction ps generalizing u r with
  | nil => exact matchesAt []
  | cons p ps ih =>
    rw [collect,mixed,List.map_cons,NativeSampler.Layer.weighted]
    apply congrArg₂ (· + ·)
    · apply congrArg ((1-dec6 p) * ·)
      exact ih _ _ fun bs => matchesAt (false::bs)
    · apply congrArg (dec6 p * ·)
      exact ih _ _ fun bs => matchesAt (true::bs)

theorem all_points {t : DenseChildren.Table} {f g : Nat → L} {k : Nat} {z : List L}
    (ok : DenseChildren.Holds t f g k z) (ps : List Elem) (b : Elem) (x : L) :
    quad x (collect (leaf t b) ps) =
      NativeSampler.Layer.weighted (ps.map dec6) (Local.remainingFn (DenseGkr.terms f g k (dec6 b)) (z ++ [x])) := by
  refine suffix _ _ _ ?_ _
  intro bs
  rw [endpoints,ok,ok,← DenseChildren.bind_point]
  simp only [Local.remainingFn,batched,DenseGkr.expected,DenseGkr.interpolate,
    DenseGkr.terms,relation,one_mul,add_zero]

#print axioms mixed
#print axioms endpoints
#print axioms suffix
#print axioms all_points

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMoments
