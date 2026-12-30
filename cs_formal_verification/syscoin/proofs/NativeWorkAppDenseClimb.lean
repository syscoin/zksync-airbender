import NativeWorkAppDenseFrontier

/-!
A complete reference path can always be pruned. A deferred digest
already has its correct value for the next leaf. A consumed digest
is equal to the reference sibling. Once the cap is reached there
is no pending digest.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseClimb
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Leaves Saved node sibling)
open DenseFrontier (Pending Later Next)
open DenseSupply (levels)
attribute [local irreducible] node DenseWhir.digest
local notation "dec6" => Host.Tower.decode
variable {l n i : Nat} {f : Leaves} {st : Saved} {cap : Words} {near : Option Nat}

theorem ascends (bound : DensePaths.Bound f 20 cap) (height : l+n = 20)
    (limit : i/2^n < 16) (ok : Pending f n l i st) (later : Later l i near) :
    ∃ r, DenseAscent.produce cap near (levels f n l i) l i (node f l i) st = some r ∧
      Next f n l near r.saved := by
  induction n generalizing l i st with
  | zero =>
    cases ok
    simp only [Nat.add_zero] at height
    subst l
    simp only [pow_zero,Nat.div_one] at limit
    have hit : DenseAscent.atCap cap i (node f 20 i) = true := by
      simp [DenseAscent.atCap,limit,bound i limit]
    refine ⟨⟨[],[]⟩,?_,?_⟩
    · rw [levels,DenseAscent.produce,ite_eq_left hit]
    · cases near
      · rfl
      · exact Pending.top
  | succ n ih =>
    rw [levels,DenseAscent.produce]
    cases defer : DensePaths.defer true near l i with
    | true =>
      refine ⟨⟨[],(l,node f l i)::st⟩,?_,DenseFrontier.store ok defer⟩
      rfl
    | false =>
      have high : l+1+n = 20 := by omega
      have capIndex : i/2/2^n < 16 := by
        rw [Nat.div_div_eq_div_mul,← pow_succ']
        exact limit
      have future := DenseFrontier.higher later defer
      have len : ((node f l (sibling i)).length == 8) = true := by simp [DensePaths.size]
      rw [ite_eq_right (by decide)]
      simp only [len,guard,↓reduceIte,Bind.bind,pure,Option.bind_some,DensePaths.ordered]
      rcases DenseFrontier.split ok with ⟨miss,remain⟩ | ⟨rest,rfl,pop,remain⟩
      · obtain ⟨r,rec',next⟩ := ih high capIndex remain future
        refine ⟨⟨node f l (sibling i) ++ r.words,r.saved⟩,?_,DenseFrontier.down next⟩
        simp only [miss,Bool.false_eq_true,↓reduceIte,rec',Option.bind_some]
      · obtain ⟨r,rec',next⟩ := ih high capIndex remain future
        refine ⟨r,?_,DenseFrontier.down next⟩
        simp only [pop,↓reduceIte,beq_self_eq_true,Option.bind_some,rec']

theorem full (bound : DensePaths.Bound f 20 cap) (limit : i < 2^24)
    (ok : Pending f 20 0 i st) (later : Later 0 i near) :
    ∃ r, DenseAscent.produce cap near (levels f 20 0 i) 0 i (DenseWhir.digest (f i)) st =
      some r ∧ Next f 20 0 near r.saved := by
  have h := ascends bound rfl (show i/2^20 < 16 by omega) ok later
  rw [node] at h
  exact h

#print axioms ascends
#print axioms full

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseClimb
