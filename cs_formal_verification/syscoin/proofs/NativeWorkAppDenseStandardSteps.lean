import NativeWorkAppDenseVectors

/-!
Generate a standard layer's coefficient packets with a chronological
prefix. A zero divisor returns the actual prefix before calling the seed
function. The terminal relation involves separate child interpolations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStandardSteps
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseVectors (Gate ts)
open DenseCubic (Halt guardAt msg)
open DenseMoments (collect)
open NativeSampler.Layer (factor fixHead)
local notation "dec6" => Host.Tower.decode

def packet (gs : List Gate) (b p : Elem) (z ps : List Elem) :=
  msg p (collect (DenseVectors.batch b z gs) ps)

structure Report where
  seed : Seed
  req : Request
  point : List Elem
  sent : Words
  stop : Option Halt

def Report.prepend (r : Report) (xs : Words) : Report := { r with sent := xs ++ r.sent }

def generate (h : Hashes) (gs : List Gate) (b : Elem) :
    List Elem → Seed → Request → List Elem → Report
  | [],s,q,z => ⟨s,q,z,[],none⟩
  | p::ps,s,q,z =>
    match guardAt q p with
    | some why => ⟨s,q,z,[],some why⟩
    | none =>
      let w := packet gs b p z ps
      let u := Gkr.step h s p w
      (generate h gs b ps u.1 u.2.2 (z ++ [u.2.1])).prepend w

variable {gs : List Gate} {b p : Elem} {ps z : List Elem} {s : Seed} {q : Request}

theorem size (gs : List Gate) (b p : Elem) (z ps : List Elem) :
    (packet gs b p z ps).length = 24 := DenseChildren.width _

noncomputable section

theorem normalized (correct : Local.correct (ts gs b) (z.map dec6) (p::ps) q) :
    let m := collect (DenseVectors.batch b z gs) ps
    dec6 q.claim = ((1-dec6 p) * dec6 m.left + dec6 p * dec6 m.right) * dec6 q.weight := by
  have v := DenseVectors.all_points gs b z ps
  unfold Local.correct at correct
  rw [List.map_cons,NativeSampler.Layer.weighted] at correct
  have h (x : L) :
      fixHead (Local.remainingFn (ts gs b) (z.map dec6)) x =
        Local.remainingFn (ts gs b) (z.map dec6 ++ [x]) := by
    funext xs
    simp [fixHead,Local.remainingFn]
  rw [h,h,← v,← v] at correct
  dsimp only
  rw [correct,DenseMoments.quad,DenseMoments.quad]
  ring

theorem accept (correct : Local.correct (ts gs b) (z.map dec6) (p::ps) q)
    (hc : Host.good q.claim) :
    roundOK q (packet gs b p z ps) = true := by
  rw [DenseCubic.guard_iff hc,packet,DenseCubic.polynomial,DenseCubic.polynomial,normalized correct]
  simp only [factor,DenseMoments.quad]
  ring

theorem advance (h : Hashes) (s : Seed) (gs : List Gate) (b p : Elem) (z ps : List Elem) :
    let u := Gkr.step h s p (packet gs b p z ps)
    Local.correct (ts gs b) ((z ++ [u.2.1]).map dec6) ps u.2.2 := by
  have tr := Local.transition h s p (packet gs b p z ps)
  dsimp only [Local.correct]
  rw [List.map_append,List.map_singleton,tr.2.1,tr.2.2.1,tr.2.2.2,packet,DenseCubic.polynomial,
    DenseVectors.all_points]
  exact mul_comm _ _

inductive Trace (h : Hashes) (gs : List Gate) (b : Elem) :
    List Elem → Seed → Request → List Elem → Report → Prop
  | done (s q z : _) (correct : Local.correct (ts gs b) (z.map dec6) [] q)
      (hc : Host.good q.claim) : Trace h gs b [] s q z ⟨s,q,z,[],none⟩
  | stopped (s q p ps z why : _) (halt : guardAt q p = some why) :
      Trace h gs b (p::ps) s q z ⟨s,q,z,[],some why⟩
  | step (s q p ps z r : _) (go : guardAt q p = none)
      (ok : roundOK q (packet gs b p z ps) = true)
      (more : let u := Gkr.step h s p (packet gs b p z ps)
              Trace h gs b ps u.1 u.2.2 (z ++ [u.2.1]) r) :
      Trace h gs b (p::ps) s q z (r.prepend (packet gs b p z ps))

variable {h : Hashes} {r : Report}

theorem generated (h : Hashes) (s : Seed)
    (ok : Local.correct (ts gs b) (z.map dec6) ps q) (hc : Host.good q.claim) :
    Trace h gs b ps s q z (generate h gs b ps s q z) := by
  induction ps generalizing z q s with
  | nil => rw [generate]; exact .done _ _ _ ok hc
  | cons p ps ih =>
    rw [generate]
    cases e : guardAt q p with
    | some why => exact .stopped _ _ _ _ _ _ e
    | none =>
      exact .step _ _ _ _ _ _ e (accept ok hc)
        (ih _ (advance h s gs b p z ps) (Ext.horner_valid _ _))

theorem extent (tr : Trace h gs b ps s q z r) :
    r.sent.length + 24*z.length = 24*r.point.length ∧
    match r.stop with
    | none => r.point.length = z.length + ps.length
    | some _ => r.point.length < z.length + ps.length := by
  induction tr with
  | done => simp
  | stopped => simp
  | step s q p ps z r _ _ _ ih =>
    simp only [Report.prepend,List.length_append,size,List.length_cons,List.length_nil] at *
    refine ⟨by omega,?_⟩
    rw [show z.length + (ps.length+1) = z.length+1+ps.length by omega]
    exact ih.2

theorem final_claim (tr : Trace h gs b ps s q z r) (done : r.stop = none) :
    Host.good r.req.claim ∧ dec6 r.req.claim =
      DenseAddress.combine (DenseStandard.expanded (gs.map DenseVectors.pair)
        (r.point.map dec6)) (dec6 b) * dec6 r.req.weight := by
  induction tr with
  | done s q z hv hc =>
    refine ⟨hc,?_⟩
    simpa only [Local.correct,List.map_nil,NativeSampler.Layer.weighted,
      Local.remainingFn,List.append_nil,ts,DenseStandard.value,one_mul] using hv
  | stopped => cases done
  | step _ _ _ _ _ _ _ _ _ ih => exact ih done

#print axioms size
#print axioms normalized
#print axioms accept
#print axioms advance
#print axioms generated
#print axioms extent
#print axioms final_claim

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStandardSteps
