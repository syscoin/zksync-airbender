import NativeWorkAppDenseMoments

/-!
From the three aggregate values to the actual four-word-group message.
The production recovery of the unweighted endpoint requires both
divisors. Keep the two failure cases separate and commit nothing on
that round. The proposal identity holds before the transcript step.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCubic
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseChildren (Quad mix pack model_sub)
open DenseMoments (Three collect leaf)
open NativeSampler.Layer (factor fixHead)
local notation "dec6" => Host.Tower.decode

inductive Halt where
  | weight
  | coordinate
  deriving Repr, DecidableEq

def guardAt (q : Request) (p : Elem) : Option Halt :=
  if Ext.equal q.weight Ext.zero then some .weight
  else if Ext.equal p Ext.zero then some .coordinate else none

def coeff (p : Elem) (m : Three) : Quad :=
  let b := Ext.sub Ext.one p
  let a := Ext.sub p b
  let d := Ext.sub (Ext.sub m.right m.left) m.top
  ⟨Ext.mul b m.left,Ext.add (Ext.mul a m.left) (Ext.mul b d),
    Ext.add (Ext.mul a d) (Ext.mul b m.top),Ext.mul a m.top⟩

def msg (p : Elem) (m : Three) := pack (coeff p m)

noncomputable section

theorem eq_iff {x y : Elem} (hx : Host.good x) (hy : Host.good y) :
    Ext.equal x y = true ↔ dec6 x = dec6 y := by
  rw [Ext.equal,beq_iff_eq]
  change Ext.toList x = Ext.toList y ↔ _
  rw [← Host.Tower.raw_value,← Host.Tower.raw_value]
  exact ⟨congrArg _,fun e => (NC4.Raw.packet_decode _ (Host.Tower.canonical_list hx)).symm.trans
    ((congrArg NC4.Raw.packet e).trans (NC4.Raw.packet_decode _ (Host.Tower.canonical_list hy)))⟩

theorem zero_iff {x : Elem} (hx : Host.good x) :
    Ext.equal x Ext.zero = true ↔ dec6 x = 0 := by
  have hz : Host.good Ext.zero := by
    intro i
    rw [Ext.zero,Ext.packed_raw]
    decide +kernel
  rw [eq_iff hx hz,model_zero]

theorem divisors {q : Request} {p : Elem} (hw : Host.good q.weight) (hp : Host.good p) :
    guardAt q p = none ↔ dec6 q.weight ≠ 0 ∧ dec6 p ≠ 0 := by
  simp only [guardAt,zero_iff hw,zero_iff hp]
  split_ifs <;> simp_all

theorem polynomial (p : Elem) (m : Three) (x : L) :
    (Local.proposal (msg p m)).eval x = factor (dec6 p) x * DenseMoments.quad x m := by
  have same := DenseChildren.recover (coeff p m)
  let c := fun t : DenseGkr.Four => NativeSampler.cubic t.1.1 t.1.2 t.2.1 t.2.2
  change (c (DenseGkr.received (pack (coeff p m)))).eval x = _
  rw [same]
  simp only [c,NativeSampler.cubic_eval,DenseChildren.value,coeff,model_mul,model_add,
    model_sub,model_one,DenseMoments.quad,factor]
  ring

abbrev Ts (f g : Nat → L) (k : Nat) (b : Elem) := DenseGkr.terms f g k (dec6 b)

variable {f g : Nat → L} {k : Nat} {z : List L} {t : DenseChildren.Table}
  {q : Request} {b p : Elem} {ps : List Elem}

theorem normalized (ok : DenseChildren.Holds t f g k z) (correct : Local.correct (Ts f g k b) z (p::ps) q) :
    let m := collect (leaf t b) ps
    dec6 q.claim = ((1-dec6 p) * dec6 m.left + dec6 p * dec6 m.right) * dec6 q.weight := by
  have v := DenseMoments.all_points ok ps b
  unfold Local.correct at correct
  rw [List.map_cons,NativeSampler.Layer.weighted] at correct
  have h (x : L) :
      fixHead (Local.remainingFn (Ts f g k b) z) x =
        Local.remainingFn (Ts f g k b) (z ++ [x]) := by
    funext xs
    simp [fixHead,Local.remainingFn]
  rw [h,h,← v,← v] at correct
  dsimp only
  rw [correct,DenseMoments.quad,DenseMoments.quad]
  ring

theorem recover_one (ok : DenseChildren.Holds t f g k z)
    (correct : Local.correct (Ts f g k b) z (p::ps) q)
    (divs : dec6 q.weight ≠ 0 ∧ dec6 p ≠ 0) :
    let m := collect (leaf t b) ps
    (dec6 q.claim / dec6 q.weight - (1-dec6 p) * dec6 m.left) / dec6 p = dec6 m.right := by
  dsimp only
  rw [normalized ok correct,mul_div_cancel_right₀ _ divs.1,add_sub_cancel_left,
    mul_div_cancel_left₀ _ divs.2]


theorem guard_iff {qs : Request} {xs : Words} (hc : Host.good qs.claim) :
    roundOK qs xs = true ↔
      ((Local.proposal xs).eval 0 + (Local.proposal xs).eval 1) * dec6 qs.weight =
        dec6 qs.claim := by
  refine ⟨Local.endpoints,?_⟩
  intro h
  apply (eq_iff (Ext.mul_valid _ _) hc).mpr
  simp only [model_mul,model_add]
  rw [← h,Local.proposal,NativeSampler.cubic_eval,NativeSampler.cubic_eval]
  ring

theorem accept (ok : DenseChildren.Holds t f g k z)
    (correct : Local.correct (Ts f g k b) z (p::ps) q) (hc : Host.good q.claim) :
    roundOK q (msg p (collect (leaf t b) ps)) = true := by
  rw [guard_iff hc,polynomial,polynomial,normalized ok correct]
  simp only [factor,DenseMoments.quad]
  ring

theorem advance (h : Hashes) (s : Seed) (ok : DenseChildren.Holds t f g k z)
    (b p : Elem) (ps : List Elem) :
    let u := Gkr.step h s p (msg p (collect (leaf t b) ps))
    Local.correct (Ts f g k b) (z ++ [dec6 u.2.1]) ps u.2.2 := by
  have tr := Local.transition h s p (msg p (collect (leaf t b) ps))
  dsimp only [Local.correct]
  rw [tr.2.1,tr.2.2.1,tr.2.2.2,polynomial,DenseMoments.all_points ok]
  exact mul_comm _ _

#print axioms eq_iff
#print axioms zero_iff
#print axioms divisors
#print axioms polynomial
#print axioms normalized
#print axioms recover_one
#print axioms guard_iff
#print axioms accept
#print axioms advance

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCubic
