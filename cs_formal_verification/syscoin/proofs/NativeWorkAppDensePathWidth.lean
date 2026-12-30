import NativeWorkAppDensePrefixError
import NativeWorkAppDenseHeightPlan

/-!
Count the sibling words of any accepted verifier path, including
uncompressed paths. Reuse the producer's height plan for multiproofs.
The count depends on indices and saved heights only.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePathWidth
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Round Stack)
open DenseGkr (Cursor)
open DensePaths (defer reuse read)
attribute [local irreducible] DenseWhir.digest DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
def heights (s : Stack) := s.saved.map Prod.fst

def path (multi : Bool) (near : Option Nat) (n l i : Nat) (st : List Nat) :=
  if multi then DenseHeightPlan.path near n l i st else (n,st)

def pop (multi : Bool) (l i : Nat) (st : List Nat) :=
  i%2 == 1 && multi && st.head? == some l

def width (r : Round) (i : Nat) (near : Option Nat) (st : List Nat) :=
  let multi := decide (r.queries ≥ 32)
  if multi && near == some i then (0,st) else path multi near (r.width-4) 0 i st

theorem skip (c : Cursor) (a b : Nat) : (c.skip a).skip b = c.skip (a+b) := by
  simp [Cursor.skip,List.drop_drop,Nat.add_assoc]

theorem unfoldPath (m : Bool) (near : Option Nat) (n l i : Nat) (st : List Nat) :
    path m near (n+1) l i st =
      if defer m near l i then (0,l::st)
      else if pop m l i st then path m near n (l+1) (i/2) st.tail
      else
        let z := path m near n (l+1) (i/2) st
        (1+z.1,z.2) := by
  cases m
  · simp [path,pop,defer,Nat.add_comm]
  · simp [path,pop,DenseHeightPlan.path]

variable {m : Bool} {l i n : Nat} {s t u : Stack} {w d cap : Words} {near : Option Nat}

theorem read_width (h : DensePaths.read m l i s = some (w,u)) :
    if pop m l i (heights s) then
      u.c = s.c ∧ heights u = (heights s).tail
    else
      u.c = s.c.skip 8 ∧ heights u = heights s ∧ 8 ≤ s.c.tape.length := by
  have test : pop m l i (heights s) = reuse m l i s := by
    simp [pop,reuse,heights]
  rw [test]
  unfold DensePaths.read at h
  split at h
  · rename_i yes
    rw [ite_eq_left yes]
    cases he : s.saved with
    | nil => simp [he] at h
    | cons v vs =>
      simp only [he,pure] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl,by simp [he,heights]⟩
  · rename_i no
    rw [ite_eq_right no]
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ok,eq⟩ := h
    split at ok <;> try contradiction
    rename_i len
    simp only [beq_iff_eq,List.length_take] at len
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨rfl,rfl,by omega⟩

theorem path_width (h : DenseWhir.path cap m near n l i d s = some t) :
    let a := path m near n l i (heights s)
    t.c = s.c.skip (8*a.1) ∧ heights t = a.2 ∧ 8*a.1 ≤ s.c.tape.length := by
  induction n generalizing s l i d with
  | zero =>
    rw [DenseWhir.path] at h
    split at h <;> try contradiction
    cases h
    cases m <;> simp [path,DenseHeightPlan.path,Cursor.skip]
  | succ n ih =>
    rw [DensePaths.recurse] at h
    rw [unfoldPath]
    split at h
    · rename_i save
      rw [ite_eq_left save]
      cases h
      simp [heights,Cursor.skip]
    · rename_i no
      rw [ite_eq_right no]
      obtain ⟨⟨v,z⟩,one,next⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨pos,rem,len⟩ := ih next
      have a := read_width one
      split at a
      · rename_i yes
        rw [ite_eq_left yes]
        rw [a.1,a.2] at pos len
        rw [a.2] at rem
        exact ⟨pos,rem,len⟩
      · rename_i no'
        rw [ite_eq_right no']
        rw [a.1,a.2.1] at pos len
        rw [a.2.1] at rem
        rw [skip] at pos
        simp only [Cursor.skip,List.length_drop] at len
        simp only [Nat.mul_add,Nat.mul_one]
        have size := a.2.2
        exact ⟨pos,rem,by omega⟩

theorem authenticated {r : Round} (ok : DenseWhir.authenticate r cap i near s = some (w,t)) :
    let a := width r i near (heights s)
    let len := DensePaths.length r
    w = s.c.tape.take len ∧ t.c = s.c.skip (len+8*a.1) ∧ heights t = a.2 ∧
      len+8*a.1 ≤ s.c.tape.length := by
  let entry : Stack := ⟨s.c.skip (DensePaths.length r),s.saved,none⟩
  simp only [DenseWhir.authenticate,guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,valid,rest⟩ := ok
  rw [← show DensePaths.length r = (if r.folds = 1 then 64 else 6*2^r.folds) from rfl] at valid rest
  split at valid <;> try contradiction
  rename_i check
  simp only [Bool.and_eq_true,DenseGkr.fields,beq_iff_eq,List.length_take] at check
  have size : DensePaths.length r ≤ s.c.tape.length := by omega
  cases h : s.duplicate <;> simp only [h,Option.bind_eq_some_iff] at rest
  case' some z => obtain ⟨_,_,rest⟩ := rest
  all_goals
    split at rest
    · rename_i rep
      cases rest
      simp only [width,rep,↓reduceIte,Nat.mul_zero,Nat.add_zero]
      exact ⟨trivial,trivial,rfl,size⟩
    · rename_i no
      obtain ⟨a,step,result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨label,endState⟩ := Prod.mk.inj (Option.some.inj result)
      subst a
      obtain ⟨pos,levels,len⟩ := path_width (s := entry) step
      have eq : heights entry = heights s := rfl
      rw [eq] at pos levels len
      simp only [entry,skip] at pos
      simp only [entry,Cursor.skip,List.length_drop] at len
      simp only [width,no,Bool.false_eq_true,↓reduceIte]
      exact ⟨label.symm,pos,levels,by omega⟩

#print axioms skip
#print axioms unfoldPath
#print axioms read_width
#print axioms path_width
#print axioms authenticated

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePathWidth
