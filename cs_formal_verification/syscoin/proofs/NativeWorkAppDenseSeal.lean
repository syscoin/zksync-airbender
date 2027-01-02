import NativeWorkAppDenseHierarchy

/-!
Tie the generated standard packets to the raw terminal equality and
the next layer's weighted claim. The final split exposes 34 values but
only the first 32 enter physical-column batching.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSeal
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseHierarchy (Job input Wired)
open DenseStandard (Context Refers)
open DenseVectors (Gate)
open DensePackets (pack claims)
open DenseStandardSteps (Report)
local notation "dec6" => Host.Tower.decode

def rounds (gs : List Gate) (a : Layer) : Report :=
  DenseStandardSteps.generate Blake.hashes gs a.base a.point a.seed a.request []

def next (r : Report) (xs : List Elem) : Layer :=
  let w := pack xs
  let s := Blake.hashes.chain r.seed w
  ⟨s,r.point,Ext.group xs.length w,Ext.get ((List.ofFn s).map reduceRaw) 0⟩

def passes (j : Job) (n : Nat) (a : Layer) (r : Report) (xs : List Elem) :=
  let f := Ext.horner (DenseWhir.gates n j.tops j.e (pack xs)) a.base
  Ext.equal (Ext.mul f r.req.weight) r.req.claim &&
    (n != 8 || DenseWhir.virtual r.point (pack xs))

noncomputable section

variable {c : Context} {a : Layer} {gs : List Gate} {ts : List DenseStandard.Pair}

theorem recorded (eq : gs.map DenseVectors.pair = ts) (ok : Refers ts a) :
    DenseStandardSteps.Trace Blake.hashes gs a.base a.point a.seed a.request [] (rounds gs a) := by
  apply DenseStandardSteps.generated
  · rw [DenseVectors.ts,eq]
    exact ok
  · exact Ext.horner_valid _ _

theorem shape (eq : gs.map DenseVectors.pair = ts) (ok : Refers ts a)
    (len : a.point.length = 24) :
    let r := rounds gs a
    match r.stop with
    | none => r.point.length = 24 ∧ r.sent.length = 576
    | some _ => r.sent.length < 576 := by
  obtain ⟨size,n⟩ := DenseStandardSteps.extent (recorded eq ok)
  simp only [List.length_nil,len] at size n
  dsimp only
  cases he : (rounds gs a).stop <;> rw [he] at n
  · exact ⟨by omega,by omega⟩
  · omega

theorem terminal (n : Nat) (xs : List Elem) (eq : gs.map DenseVectors.pair = ts)
    (ok : Refers ts a) (done : (rounds gs a).stop = none)
    (w : Wired c n ts (rounds gs a).point (pack xs))
    (virt : n = 8 → DenseWhir.virtual (rounds gs a).point (pack xs) = true) :
    passes (input c) n a (rounds gs a) xs = true := by
  obtain ⟨hc,claim⟩ := DenseStandardSteps.final_claim (recorded eq ok) done
  rw [eq] at claim
  rw [passes,Bool.and_eq_true]
  refine ⟨(DenseCubic.eq_iff (Ext.mul_valid _ _) hc).mpr ?_,?_⟩
  · rw [model_mul,DenseAddress.model_horner,claim]
    exact congrArg (fun v => DenseAddress.combine v (dec6 a.base) *
      dec6 (rounds gs a).req.weight) w
  · by_cases h : n = 8
    · simp [virt h]
    · simp [h]

theorem next_claim (gs : List Gate) (r : Report) :
    Refers (gs.map DenseVectors.pair) (next r (claims gs r.point)) := by
  rw [DenseStandard.entry,DenseStandard.TrueClaim,Layer.request,Layer.total,DenseAddress.model_horner]
  have h := DensePackets.offer gs r.point
  unfold DenseStandard.offered at h
  have len : (claims gs r.point).length = gs.length := by simp [claims]
  simp only [next,len,h]

theorem step2 (ok : Refers (DenseStandard.two c) a)
    (done : (rounds (DenseHierarchy.first (input c)) a).stop = none) :
    let r := rounds (DenseHierarchy.first (input c)) a
    let xs := claims (DenseHierarchy.second (input c)) r.point
    passes (input c) 2 a r xs = true ∧ Refers (DenseStandard.four c) (next r xs) := by
  dsimp only
  refine ⟨terminal _ _ (DenseHierarchy.two c) ok done (DenseHierarchy.packet4 c _) (by intro h; cases h),?_⟩
  rw [← DenseHierarchy.four]
  exact next_claim _ _

theorem step4 (ok : Refers (DenseStandard.four c) a)
    (done : (rounds (DenseHierarchy.second (input c)) a).stop = none) :
    let r := rounds (DenseHierarchy.second (input c)) a
    let xs := claims (DenseHierarchy.third (input c)) r.point
    passes (input c) 4 a r xs = true ∧ Refers (DenseStandard.eight c) (next r xs) := by
  dsimp only
  refine ⟨terminal _ _ (DenseHierarchy.four c) ok done (DenseHierarchy.packet8 c _) (by intro h; cases h),?_⟩
  rw [← DenseHierarchy.eight]
  exact next_claim _ _

theorem step8 (top : Masks.TopOK c.tops = true) (ok : Refers (DenseStandard.eight c) a)
    (len : a.point.length = 24) (done : (rounds (DenseHierarchy.third (input c)) a).stop = none) :
    let r := rounds (DenseHierarchy.third (input c)) a
    let xs := DensePackets.terminal (c.d 6) r.point
    passes (input c) 8 a r xs = true ∧
      ∀ i : Fin 32, DenseAddress.Opens c.d r.point (pack xs) i.val := by
  have n := shape (DenseHierarchy.eight c) ok len
  dsimp only at n ⊢
  rw [done] at n
  exact ⟨terminal _ _ (DenseHierarchy.eight c) ok done (DenseHierarchy.packet34 c top _ n.1)
    (fun _ => DensePackets.virtual _ _ n.1),DensePackets.opens _ _⟩

#print axioms recorded
#print axioms shape
#print axioms terminal
#print axioms next_claim
#print axioms step2
#print axioms step4
#print axioms step8

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSeal
