import NativeWorkAppDenseLaunch
import NativeWorkAppDenseQuadratic

/-!
Start WHIR on the exact physical rows. Relate the decoded weighted
inner product to a single multilinear table before the first fold.
No independence, randomness or nonzero premise on gamma is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixing
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseStandard (Context)
open DenseVectors (Col)
open DensePassage (Physical)
open NativeSampler.Layer (interp)
open DenseDispatch (Oracle)
local notation "dec6" => Host.Tower.decode

def inputs (a : Masks.Job) (bs : List Bool) :=
  (List.range 32).map (fun j => DensePackets.physical a j bs)

def mix (a : Masks.Job) (g : Elem) : Col := fun bs =>
  Ext.dot (inputs a bs) (Whir.powers g 32)

noncomputable section

variable {c : Context} {s : Layer}

theorem value (d : Masks.Jobs) (g : Elem) :
    dec6 ∘ mix (d 6) g = DenseBatch.mix d (dec6 g) := by
  funext bs
  have n : (inputs (d 6) bs).length = 32 := by simp [inputs]
  have h := DenseBatch.ordered (inputs (d 6) bs) g 32 n.ge
  rw [List.take_of_length_le n.le] at h
  rw [Function.comp_apply,mix,h,DenseBatch.mix]
  apply Finset.sum_congr rfl
  intro j hj
  have lt := Finset.mem_range.mp hj
  simp only [DenseBatch.atClaim,inputs,List.getElem?_map,List.getElem?_range lt,
    Option.map_some,Option.getD_some,DensePackets.physical,DenseWindow.raw_value,
    DenseChildren.address_eq,DenseAddress.physical]

theorem exchange (h : Physical c s) (g : Elem) :
    dec6 (Ext.dot (s.claims.take 32) (Whir.powers g 32)) =
      interp (DenseBatch.mix c.d (dec6 g)) (s.point.map dec6) := by
  unfold DenseBatch.mix
  rw [DenseBatch.ordered _ _ _ (by rw [h.1]; decide),DenseBatch.distribute]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (· * dec6 g ^ i) (h.2 ⟨i,Finset.mem_range.mp hi⟩)

theorem generated (d : Masks.Jobs)
    (point : List Elem) (g : Elem) :
    dec6 (DenseVectors.evaluate (mix (d 6) g) point) =
      interp (DenseBatch.mix d (dec6 g)) (point.map dec6) := by
  rw [DenseVectors.evaluated,value]

variable {v : View} {e : Words} {lo hi : Word} {u : DenseGkr.State}
    {f : DenseWhir.Fold} {seed : Seed}

theorem truth (h : Physical c u.layer) (actual : DenseBatch.Batch v e lo hi u f seed) :
    dec6 f.claim = DenseQuadratic.truth (DenseBatch.mix c.d (dec6 (DenseBatch.gamma seed))) f := by
  obtain ⟨scale,entries,_⟩ := actual.init
  rw [DenseQuadratic.truth,entries,DenseQuadratic.terms,scale,model_one,mul_one,add_zero,
    actual.point,actual.claim,actual.weights,exchange h]

theorem issued (d : Masks.Jobs) (H : Oracle) (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138)
    (done : (DenseLaunch.gkr (d 6) v e H).value.status = .ready u.layer)
    (ok : DenseWhir.begin? v e lo hi u = some f) :
    ∃ t, DenseBatch.Batch v e lo hi u f t ∧
      dec6 f.claim = DenseQuadratic.truth (DenseBatch.mix d (dec6 (DenseBatch.gamma t))) f := by
  obtain ⟨t,ht⟩ := DenseBatch.actual ok
  have p := DenseLaunch.through v e d H top len
  rw [DensePassage.Reaches,done] at p
  exact ⟨t,ht,truth (c := ⟨d,v.tops,e⟩) p.2.2 ht⟩

#print axioms value
#print axioms exchange
#print axioms generated
#print axioms truth
#print axioms issued

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixing
