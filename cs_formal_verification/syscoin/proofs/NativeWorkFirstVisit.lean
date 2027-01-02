import NativeWorkGkrLocal
import NativeWorkConcrete

/-!
For the ideal vector table, select a GKR frame before the first answer
at its key. The key may depend on the whole preceding transcript. A
probe counts as a visit, so a later full read cannot use this rule.
Identification with the round in the verifier trace remains separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FirstVisit
open Finset FreshTrials
open NativeMemoryTrials (space Draw)
open QueryOracle QueryOracle.History
open RetainedEpilogue.Unified.Gkr.Local
open NativeSampler.Memory (Lane)
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit Fintype.card

variable {J K : Type}

abbrev Pick (J : Type) := Past J (Reply Draw) → J → Option Frame

def lane (a : Answer space) : Lane := a.val.2.2.2

def put (a : Answer space) (x : Lane) : Answer space :=
  ⟨(a.val.1,a.val.2.1,a.val.2.2.1,x),by
    have h := a.property
    simp only [draws,mem_product] at h ⊢
    exact ⟨h.1,h.2.1,by simp only [space,mem_univ]⟩⟩

theorem put_back (a : Answer space) (x : Lane) : put (put a x) (lane a) = a :=
  Subtype.ext rfl

variable (next : Strategy J (Reply Draw)) (choose : Pick J)

/-- Stop at the first eligible selection. The test has no access to
the new reply. All earlier replies, including duplicates, are retained. -/
def select (f : Tables J) : Nat → Past J (Reply Draw) → Option (J × Frame)
  | 0, _ => none
  | n+1,h =>
    match next h with
    | none => none
    | some i =>
      match (if i ∈ h.map Prod.fst then none else choose h i) with
      | some b => some (i,b)
      | none => select f n ((i,(f i).val) :: h)

theorem stable (f : Tables J) (k : J) (b : Frame) (a : Answer space)
    (n : Nat) (h : Past J (Reply Draw))
    (sel : select next choose f n h = some (k,b)) :
    k ∉ h.map Prod.fst ∧ select next choose (Function.update f k a) n h = some (k,b) := by
  induction n generalizing h with
  | zero => simp [select] at sel
  | succ n ih =>
    cases step : next h with
    | none => simp [select,step] at sel
    | some i =>
      simp only [select,step] at sel ⊢
      cases test : (if i ∈ h.map Prod.fst then none else choose h i) with
      | none =>
        simp only [test] at sel
        obtain ⟨fresh,same⟩ := ih _ sel
        rw [List.map_cons,List.mem_cons,not_or] at fresh
        have ne : i ≠ k := Ne.symm fresh.1
        rw [Function.update_of_ne ne]
        exact ⟨fresh.2,same⟩
      | some frame =>
        have no : i ∉ h.map Prod.fst := fun seen => by simp [seen] at test
        simp only [test,Option.some.injEq,Prod.mk.injEq] at sel
        obtain ⟨rfl,rfl⟩ := sel
        exact ⟨no,rfl⟩

variable (q : Nat)

def exchange (p : Tables J × Lane) : Tables J × Lane :=
  match select next choose p.1 q [] with
  | none => p
  | some (k,_) => (Function.update p.1 k (put (p.1 k) p.2),lane (p.1 k))

theorem involution : Function.Involutive (exchange next choose q) := by
  rintro ⟨f,x⟩
  cases sel : select next choose f q [] with
  | none => simp only [exchange,sel]
  | some pair =>
    obtain ⟨k,b⟩ := pair
    have same := (stable next choose f k b (put (f k) x) q [] sel).2
    simp only [exchange,sel,same,Function.update_self,Function.update_idem,put_back,
      Function.update_eq_self]
    rfl

def view (f : Tables J) : Option Sample :=
  (select next choose f q []).map fun p => (p.2,lane (f p.1))

theorem reveal (f : Tables J) (x : Lane) :
    view next choose q (exchange next choose q (f,x)).1 =
      (view next choose q f).map fun a => (a.1,x) := by
  cases sel : select next choose f q [] with
  | none => simp only [exchange,view,sel,Option.map_none]
  | some pair =>
    obtain ⟨k,b⟩ := pair
    have same := (stable next choose f k b (put (f k) x) q [] sel).2
    simp only [exchange,view,sel,same,Option.map_some,Function.update_self]
    rfl

def fresh : Fresh (view next choose q) :=
  ⟨⟨_,_,involution next choose q,involution next choose q⟩,reveal next choose q⟩

theorem round_bound [Fintype J] (s : Scenario J K) (p : Pick J) :
    ((tables J space).filter fun f => lost (view (ask s) p s.fuel f)).card * 2^209 ≤
      RetainedEpilogue.Unified.Gkr.Local.units * (tables J space).card :=
  table_round _ (fresh (ask s) p s.fuel)

#print axioms put_back
#print axioms stable
#print axioms involution
#print axioms reveal
#print axioms fresh
#print axioms round_bound
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FirstVisit
end
