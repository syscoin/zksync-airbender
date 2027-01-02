import NativeWorkAppDenseSupply

/-!
Each pending digest is the completed left sibling of a right turn
on the path to the current leaf. A skipped level has no entry in
the stack. This condition permits arbitrary gaps between queries.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrontier
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Saved Leaves sibling node)
open DenseAscent (pop)
attribute [local irreducible] node DenseWhir.digest
local notation "dec6" => Host.Tower.decode
inductive Pending (f : Leaves) : Nat → Nat → Nat → Saved → Prop where
  | top {l i} : Pending f 0 l i []
  | skip {n l i st} : Pending f n (l+1) (i/2) st → Pending f (n+1) l i st
  | keep {n l i st} : i%2 = 1 → Pending f n (l+1) (i/2) st →
      Pending f (n+1) l i ((l,node f l (sibling i))::st)

def Next (f : Leaves) (n l : Nat) (near : Option Nat) (st : Saved) : Prop :=
  match near with
  | none => st = []
  | some j => Pending f n l (j/2^l) st

def Later (l i : Nat) (near : Option Nat) := ∀ j, near = some j → i < j/2^l

variable {f : Leaves} {l i n : Nat} {st : Saved} {near : Option Nat}

theorem clear (f : Leaves) (n l i : Nat) : Pending f n l i [] := by
  induction n generalizing l i with
  | zero => exact .top
  | succ n ih => exact .skip (ih _ _)

theorem above (ok : Pending f n l i st) :
    ∀ a ∈ st, l ≤ a.1 := by
  induction ok with
  | top => simp
  | skip _ ih => exact fun a m => Nat.le_of_succ_le (ih a m)
  | keep _ _ ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl | mem
    · exact le_rfl
    · exact Nat.le_of_succ_le (ih a mem)

theorem miss (ok : Pending f n (l+1) (i/2) st) : pop l i st = false := by
  cases st with
  | nil => simp [pop]
  | cons a st =>
    have ne : a.1 ≠ l := Nat.ne_of_gt (above ok a List.mem_cons_self)
    simp [pop,ne]

theorem split (ok : Pending f (n+1) l i st) :
    (pop l i st = false ∧ Pending f n (l+1) (i/2) st) ∨
    ∃ rest, st = (l,node f l (sibling i))::rest ∧ pop l i st = true ∧
      Pending f n (l+1) (i/2) rest := by
  cases ok with
  | skip rest => exact .inl ⟨miss rest,rest⟩
  | keep odd rest => exact .inr ⟨_,rfl,by simp [pop,odd],rest⟩

theorem higher (sorted : Later l i near) (pass : DensePaths.defer true near l i = false) :
    Later (l+1) (i/2) near := by
  intro j eq
  subst near
  have gt := sorted j rfl
  simp only [DensePaths.defer,Option.map_some,Bool.and_true] at pass
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  by_contra h
  have even : i%2 = 0 := by omega
  have hit : j/2^l = i+1 := by omega
  simp [even,hit] at pass

theorem down (ok : Next f n (l+1) near st) : Next f (n+1) l near st := by
  cases near with
  | none => exact ok
  | some j =>
    simp only [Next,pow_succ,← Nat.div_div_eq_div_mul] at ok
    exact Pending.skip ok

theorem store (ok : Pending f (n+1) l i st) (save : DensePaths.defer true near l i = true) :
    Next f (n+1) l near ((l,node f l i)::st) := by
  cases near with
  | none => simp [DensePaths.defer] at save
  | some j =>
    simp only [DensePaths.defer,Option.map_some,Bool.and_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,Option.some.injEq] at save
    obtain ⟨even,eq⟩ := save
    have odd : (i+1)%2 = 1 := by omega
    have sib : sibling (i+1) = i := by simp [sibling,odd]
    rw [Next,eq]
    cases ok with
    | skip rest =>
      have sub : Pending f n (l+1) ((i+1)/2) st := by
        rw [show (i+1)/2 = i/2 by omega]
        exact rest
      have push := Pending.keep odd sub
      rw [sib] at push
      exact push
    | keep h _ => omega

#print axioms clear
#print axioms above
#print axioms miss
#print axioms split
#print axioms higher
#print axioms down
#print axioms store

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrontier
