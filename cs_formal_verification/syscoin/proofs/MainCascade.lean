import SlotAdapter
import NativeProfile
/-!
SYSCOIN. Compose the non-reducing main layers with the full
dimension-reduction prefix. The bottom rows include any virtual
oracles. The suffix binding obligation is explicit. Each response sees
only the draws available at its step. The evaluation point is replaced
after every layer even when the dimension is unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open scoped Classical
open MainSlot

structure Standard (K : Type) where
  slots : List (Slot K)
  live : Nat
  fit : live ≤ slots.length
  msg : Responses K

variable {K : Type} [Field K]

def Standard.layer (s : Standard K) (ts : List (Table K)) := toMain ts s.slots s.live

def mainRows (bottom : List (Table K)) : List (Standard K) → List (Table K)
  | [] => bottom
  | s :: ss => (s.layer (mainRows bottom ss)).active

def Standard.shape (s : Standard K) : Nat × Nat := (s.live,s.slots.length)
def mainCharge (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | v :: vs => v.2 + 3*n + mainCharge n vs

variable (D : Finset (List Nat)) (e : Encoding K)
variable [DecidableEq K]
attribute [local irreducible] support

def standardRun (bottom : List (Table K)) (last : Next K) (n : Nat) :
    List (Standard K) → Next K
  | [] => last
  | s :: ss => (s.layer (mainRows bottom ss)).run D e s.msg (standardRun bottom last n ss) n

theorem main_cascade (hd : D ⊆ support limit)
    (bottom : List (Table K)) (last : Next K) (t cost : Nat)
    (binding : Budgeted D bottom t cost last)
    (n : Nat) (ss : List (Standard K)) :
    Budgeted D (mainRows bottom ss) (D.card ^ ((n+1)*ss.length) * t)
      (729 * mainCharge n (ss.map Standard.shape) + cost) (standardRun D e bottom last n ss) := by
  induction ss with
  | nil => simpa only [mainRows,standardRun,List.length_nil,Nat.mul_zero,pow_zero,one_mul,
      List.map_nil,mainCharge,zero_add] using binding
  | cons s ss ih =>
    have h := Main.compose D e hd _ (toMain_valid (mainRows bottom ss) s.slots s.live s.fit)
      s.msg _ n _ _ ih
    rw [Main.price] at h
    simp only [toMain, List.length_map] at h
    rw [mainRows,standardRun,List.length_cons,List.map_cons,mainCharge,Standard.shape,
      Nat.mul_succ,Nat.add_comm ((n+1)*ss.length),pow_add,Nat.mul_assoc,
      Nat.mul_add 729,Nat.add_assoc]
    exact h

def nativeRun (bottom : List (Table K)) (last : Next K)
    (ls : Levels K) (ss : List (Standard K)) :=
  runAll D e (mainRows bottom ss) (standardRun D e bottom last (ls.length + 4) ss) 4 ls

def familyWeight (k : Ledger.Kind) (dims : List (Nat × Nat)) :=
  bill 4 (routing k) + mainCharge ((routing k).length + 4) dims

def familyDraws (ls : Levels K) (ss : List (Standard K)) :=
  draws 4 ls + (ls.length + 4 + 1) * ss.length

theorem family (hd : D ⊆ support limit) (k : Ledger.Kind)
    (bottom : List (Table K)) (last : Next K) (t cost : Nat)
    (binding : Budgeted D bottom t cost last)
    (ls : Levels K) (ss : List (Standard K)) (rs : ls.map Prod.fst = routing k) :
    Budgeted D (target (mainRows bottom ss) ls) (D.card ^ familyDraws ls ss * t)
      (729 * familyWeight k (ss.map Standard.shape) + cost)
      (nativeRun D e bottom last ls ss) := by
  have h := cascade D e hd _ _ _ _ (main_cascade D e hd bottom last t cost binding
      (ls.length + 4) ss) 4 ls
  rw [charge_eq,rs] at h
  have len : (routing k).length = ls.length := by rw [← rs,List.length_map]
  rw [familyWeight,len,Nat.mul_add 729,Nat.add_assoc,familyDraws,pow_add,Nat.mul_assoc]
  exact h

#print axioms main_cascade
#print axioms family
end NativeSampler.Layer
end
