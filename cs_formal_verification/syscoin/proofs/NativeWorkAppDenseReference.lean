import NativeWorkAppDenseEncoded

/-!
Construct canonical coset words from the job. Evaluate multilinear
interpolation over the base field, then encode the result as one
Montgomery word. The implementation's FFT remains a separate
equivalence question.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReference
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseGather (Columns)
open DenseEncoded (entry)
open DenseQuadratic (powers)
open NativeSampler.Layer (interp)
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered Whir.powBase Whir.generator
open Blocks.Concrete
local notation "dec6" => Host.Tower.decode
noncomputable section

abbrev inject : F →+* L := (algebraMap K L).comp (algebraMap F K)

def address (d : Masks.Jobs) (j : Nat) (bs : List Bool) : F :=
  Native.fromRaw (MemoryCells.raw ((d 6).read j (Weighted.index bs)).toNat).val

def evaluate (t : List Bool → F) : List F → F
  | [] => t []
  | a::as => (1-a) * evaluate (fun bs => t (false::bs)) as +
               a * evaluate (fun bs => t (true::bs)) as

def coordinates (z : F) : Nat → List F
  | 0 => []
  | n+1 => z :: coordinates (z*z) n

def root (a x : Nat) : F := (Whir.generator : F) ^ (2*(2*x+a))

def value (d : Masks.Jobs) (a j x : Nat) : F :=
  evaluate (address d j) (coordinates (root a x) 24)

def columns (d : Masks.Jobs) : Columns :=
  fun a j x => Ext.limb (Native.raw (value d a j x))

theorem scalar (d : Masks.Jobs) (j : Nat) :
    inject ∘ address d j = DenseAddress.physical d j := rfl

theorem interp_value (t : List Bool → F) (as : List F) :
    inject (evaluate t as) = interp (inject ∘ t) (as.map inject) := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    rw [evaluate,List.map_cons,interp,map_add,map_mul,map_mul,map_sub,map_one,ih,ih]
    rfl

theorem powers_value (z : F) (x : Elem) (h : inject z = dec6 x) (n : Nat) :
    (coordinates z n).map inject = powers x n := by
  induction n generalizing z x with
  | zero => rfl
  | succ n ih =>
    rw [coordinates,List.map_cons,powers,h,ih _ _ (by rw [map_mul,model_mul,h])]

theorem source {a x : Nat} (coset : a < 2) (row : x < 2^24) :
    inject (root a x) = dec6 (DenseEncoded.entry a x) := by
  rw [root,map_pow,map_natCast,DenseEncoded.entry,DenseAbscissa.point,DenseAbscissa.pow _ _ (by omega)]

theorem encoded (v : F) : dec6 (Whir.embed (Ext.limb (Native.raw v))) = inject v := by
  change dec6 (Poly.raw (Native.raw v)) = _
  rw [DenseWindow.raw_value,Native.liftWord,Native.fromRaw_raw]
  rfl

theorem canonical (d : Masks.Jobs) : DenseGather.Canonical (columns d) := by
  intro a j x _ _ _
  simp only [columns,Unified.canonical,Ext.limb_val,decide_eq_true_eq]
  exact Nat.mod_lt _ (by decide)

theorem matches_job (d : Masks.Jobs) : DenseEncoded.Matches d (columns d) := by
  intro a j x coset _ row
  rw [columns,encoded,value,interp_value,scalar,powers_value _ _ (source coset row)]

#print axioms scalar
#print axioms interp_value
#print axioms powers_value
#print axioms source
#print axioms encoded
#print axioms canonical
#print axioms matches_job

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReference
