import NativeWorkAppDenseTerminal
import NativeWorkAppDenseWireShift

/-!
At the terminal check the exceptional index set is determined by
the committed affine message and the comparison table alone. Prove
the exact criterion on every received occurrence, including repeats.
No assumption about the authenticity of a reference tree is needed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLastCheck
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Round Query Fold State Window)
open DenseQuadratic (Wrong)
open DensePaths (History Hit)
open DenseTerminal (Rows lastRound reported reference)
open Polynomial
open scoped Classical
attribute [local irreducible] DenseWhir.ordered DenseWhir.opens DenseWhir.commit DenseWhir.gate
attribute [local irreducible] Host.Tower.decode DenseWhir.power
local notation "dec6" => Host.Tower.decode
noncomputable section

def allowed (t : Rows) (xs : Words) :=
  (Finset.range (2^14)).filter fun i =>
    (reported xs - reference t).eval (dec6 (DenseWhir.power lastRound i)) = 0

theorem small {t : Rows} {xs : Words} (nz : reported xs - reference t ≠ 0) :
    (allowed t xs).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨l,a⟩ := Finset.mem_filter.mp hi
  obtain ⟨u,b⟩ := Finset.mem_filter.mp hj
  exact DenseTerminal.same_index (q := ⟨0,i,0⟩) (p := ⟨0,j,0⟩)
    (Finset.mem_range.mp l) (Finset.mem_range.mp u)
    (DenseTerminal.unique nz (DenseTerminal.affine xs t) a b)

def agrees (t : Rows) (f : Fold) (as : List Elem) (h : Hit) :=
  dec6 (DenseShift.opened lastRound f.gamma as h.q h.data) =
    (reference t).eval (DenseTerminal.point lastRound h.q)

theorem criterion (t : Rows) {f : Fold} {as : List Elem} {xs raw : Words} {h : Hit}
    (read : (reported xs).eval (DenseTerminal.point lastRound h.q) =
      dec6 (DenseShift.opened lastRound f.gamma as h.q h.data))
    (idx : h.q.index = DenseWhir.query lastRound raw h.q.input) :
    agrees t f as h ↔ DenseWhir.query lastRound raw h.q.input ∈ allowed t xs := by
  have size : h.q.index < 2^14 := by rw [idx]; exact Nat.mod_lt _ (by decide)
  rw [agrees,← read,← idx,allowed,Finset.mem_filter,Finset.mem_range,
    eval_sub,sub_eq_zero,and_iff_right size]
  rfl

def Checked (t : Rows) (f : Fold) (as : List Elem) (g : Fold) :=
  ∃ xs s raw u z b hs,
    DenseWhir.commit f.s 12 true = some (xs,s) ∧
    DenseWhir.gate s lastRound.queryBits lastRound.blocks = some (raw,u) ∧
    DenseWhir.opens (DenseTerminal.context lastRound f as xs)
      (DenseWhir.ordered lastRound raw) ⟨{c := u.c},Ext.zero,[]⟩ = some b ∧
    f.z = [z] ∧ f.entries.length = 576 ∧ g.s.c = b.stack.c ∧
    History (DenseTerminal.context lastRound f as xs) (DenseWhir.ordered lastRound raw)
      {c := u.c} b.stack hs ∧
    hs.length = 23 ∧ (hs.map fun h => h.q.input).Perm (List.range 23) ∧
    reported xs - reference t ≠ 0 ∧ (allowed t xs).card ≤ 1 ∧
    (∀ h ∈ hs, agrees t f as h ↔ DenseWhir.query lastRound raw h.q.input ∈ allowed t xs) ∧
    (∀ i < 23, ∃ h ∈ hs, h.q.input = i ∧
      (agrees t f as h ↔ DenseWhir.query lastRound raw i ∈ allowed t xs)) ∧
    ((∀ h ∈ hs, agrees t f as h) → ∀ i < 23,
      DenseWhir.query lastRound raw i = DenseWhir.query lastRound raw 0)

theorem actual {t : Rows} {f g : Fold} {as : List Elem}
    (ok : DenseWhir.finish lastRound f as = some g) (bad : Wrong t f) :
    Checked t f as g := by
  obtain ⟨xs,s,raw,u,z,b,commit,gate,opens,shape,len,verify,post⟩ := DenseWhir.fold_equation ok
  have run : DenseWhir.opens (DenseTerminal.context lastRound f as xs)
      (DenseWhir.ordered lastRound raw) ⟨{c := u.c},Ext.zero,[]⟩ = some b := opens
  obtain ⟨hs,hist,values⟩ := DenseTerminal.checked run
  obtain ⟨perm,size,_,info⟩ := DensePaths.occurrence
    (c := DenseTerminal.context lastRound f as xs) (raw := raw) hist
  have nz := DenseTerminal.unequal bad shape verify
  have per (h : Hit) (m : h ∈ hs) :=
    criterion t (raw := raw) (values h m) (info h m).2.1
  have each (i : Nat) (hi : i < 23) :
      ∃ h ∈ hs, h.q.input = i ∧
        (agrees t f as h ↔ DenseWhir.query lastRound raw i ∈ allowed t xs) := by
    obtain ⟨h,mem,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr hi))
    exact ⟨h,mem,rfl,per h mem⟩
  refine ⟨xs,s,raw,u,z,b,hs,commit,gate,run,shape,len,post,hist,size,perm,nz,small nz,per,each,?_⟩
  intro all i lt
  obtain ⟨a,m,_,left⟩ := each i lt
  obtain ⟨c,n,_,right⟩ := each 0 (by decide)
  exact Finset.card_le_one.mp (small nz) _ (left.mp (all a m)) _ (right.mp (all c n))

#print axioms small
#print axioms criterion
#print axioms actual

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLastCheck
