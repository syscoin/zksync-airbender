import NativeWorkAppDensePathWidth

/-!
Recover exactly the leaves used by a successful opening, even for
a non-generated tape. The consumed prefix ends at the actual cursor.
Reading this prefix needs no sibling values, seed, challenge or digest.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTapeCut
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Query Context Round Stack)
open DensePaths (Hit History)
open DensePathWidth (heights width)
attribute [local irreducible] DenseWhir.ordered DenseWhir.digest DenseHeightPlan.path
local notation "dec6" => Host.Tower.decode
abbrev Items := List (Query × Words)

def plan (r : Round) : List Query → List Nat → Nat × List Nat
  | [],st => (0,st)
  | q::qs,st =>
    let a := width r q.tree (qs.head?.map Query.tree) st
    let b := plan r qs a.2
    (a.1+b.1,b.2)

def count (r : Round) (qs : List Query) (st : List Nat) :=
  DensePaths.length r * qs.length + 8*(plan r qs st).1

def items (r : Round) : List Query → List Nat → Words → Items
  | [],_,_ => []
  | q::qs,st,tape =>
    let a := width r q.tree (qs.head?.map Query.tree) st
    (q,tape.take (DensePaths.length r)) ::
      items r qs a.2 (tape.drop (DensePaths.length r + 8*a.1))

def observed (hs : List Hit) : Items := hs.map fun h => (h.q,h.data)

theorem base (qs : List Query) (st : List Nat) :
    plan DenseBoundary.base qs st = DenseHeightPlan.plan qs st := by
  induction qs generalizing st with
  | nil => rfl
  | cons q qs ih =>
    rw [plan,DenseHeightPlan.plan,ih]
    rfl

theorem plus (r : Round) (q : Query) (qs : List Query) (st : List Nat) :
    let a := width r q.tree (qs.head?.map Query.tree) st
    count r (q::qs) st = DensePaths.length r + 8*a.1 + count r qs a.2 := by
  simp only [count,plan,List.length_cons,Nat.mul_add,Nat.mul_one]
  omega

theorem take_wire (r : Round) (qs : List Query) (st : List Nat) (tape : Words) :
    items r qs st (tape.take (count r qs st)) = items r qs st tape := by
  induction qs generalizing st tape with
  | nil => rfl
  | cons q qs ih =>
    rw [items,items,plus,List.take_take,Nat.min_eq_left (by omega),
      List.drop_take,Nat.add_sub_cancel_left,ih]

variable {c : Context} {s t : Stack} {qs : List Query} {hs : List Hit}

theorem track (h : History c qs s t hs) :
    observed hs = items c.r qs (heights s) s.c.tape ∧
    t.c = s.c.skip (count c.r qs (heights s)) ∧
    heights t = (plan c.r qs (heights s)).2 ∧
    count c.r qs (heights s) ≤ s.c.tape.length := by
  induction h with
  | nil => simp [observed,items,count,plan,DenseGkr.Cursor.skip]
  | cons step _ ih =>
    obtain ⟨payload,move,depth,bound⟩ := DensePathWidth.authenticated step
    obtain ⟨raw,pos,stack,size⟩ := ih
    rw [move,depth] at raw pos size
    rw [depth] at stack
    rw [DensePathWidth.skip] at pos
    simp only [DenseGkr.Cursor.skip,List.length_drop] at size
    rw [plus]
    refine ⟨?_,pos,stack,by omega⟩
    simp only [observed,List.map_cons] at raw ⊢
    rw [items,payload,raw]
    rfl

theorem exact_cut (h : History c qs s t hs) :
    let n := count c.r qs (heights s)
    let wire := s.c.tape.take n
    wire.length = n ∧ s.c.tape = wire ++ t.c.tape ∧ t.c.pos = s.c.pos + n ∧
      observed hs = items c.r qs (heights s) wire := by
  obtain ⟨raw,pos,_,size⟩ := track h
  simp only [pos,DenseGkr.Cursor.skip,take_wire,raw,List.take_append_drop,List.length_take,
    Nat.min_eq_left size,and_self]

theorem determined {c' : Context} {s' t' : Stack} {hs' : List Hit}
    (one : History c qs s t hs) (two : History c' qs s' t' hs')
    (same : c.r = c'.r) (levels : heights s = heights s')
    (wire : s.c.tape.take (count c.r qs (heights s)) =
      s'.c.tape.take (count c.r qs (heights s))) :
    observed hs = observed hs' := by
  rw [(exact_cut one).2.2.2,(exact_cut two).2.2.2,wire,same,levels]

#print axioms base
#print axioms plus
#print axioms take_wire
#print axioms track
#print axioms exact_cut
#print axioms determined

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTapeCut
