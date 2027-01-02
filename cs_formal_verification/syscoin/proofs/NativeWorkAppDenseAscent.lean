import NativeWorkAppDenseMeasures

/-!
Construct the bytes consumed by the pruned base path. A cached
sibling must equal the corresponding entry of the unpruned branch.
A deferred node consumes no sibling. At the top compare the actual
digest against the addressed entry of the commitment.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAscent
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseGkr (Cursor)
open DenseWhir (Stack digest path)
open DensePaths (Saved defer reuse pair)
attribute [local irreducible] digest
local notation "dec6" => Host.Tower.decode

structure Result where
  words : Words
  saved : Saved
  deriving DecidableEq

def wrap (c : Cursor) (xs : Words) := {c with tape := xs ++ c.tape}

def advance (c : Cursor) (n : Nat) := {c with pos := c.pos+n}

def source (c : Cursor) (xs : Words) (vs : Saved) : Stack := ⟨wrap c xs,vs,none⟩

def dest (c : Cursor) (q : Result) : Stack := ⟨advance c q.words.length,q.saved,none⟩

def pop (l i : Nat) (vs : Saved) :=
  i%2 == 1 && vs.head?.map Prod.fst == some l

def atCap (cap : Words) (i : Nat) (d : Words) :=
  decide (i < 16) && (cap.drop (8*i)).take 8 == d

def produce (cap : Words) (neighbor : Option Nat) :
    List Words → Nat → Nat → Words → Saved → Option Result
  | [],_,i,d,vs => if atCap cap i d then some ⟨[],vs⟩ else none
  | v::vs,l,i,d,st => do
    if DensePaths.defer true neighbor l i then return ⟨[],(l,d)::st⟩
    guard (v.length == 8)
    let parent := digest (DensePaths.pair i d v)
    if pop l i st then
      let (_,cached)::rest := st | none
      guard (cached == v)
      produce cap neighbor vs (l+1) (i/2) parent rest
    else
      let r ← produce cap neighbor vs (l+1) (i/2) parent st
      return ⟨v ++ r.words,r.saved⟩

variable {v cap d : Words} {st : Saved} {neighbor : Option Nat}
    {l i : Nat} {q : Result} {vs : List Words}

theorem skip (c : Cursor) (xs ys : Words) :
    (wrap c (xs ++ ys)).skip xs.length = wrap (advance c xs.length) ys := by
  simp only [wrap,Cursor.skip,advance,List.append_assoc,List.drop_left]

theorem stacked (c : Cursor) (xs : Words) {j : Nat} (top : pop l i ((j,v)::st) = true) :
    DensePaths.read true l i (source c xs ((j,v)::st)) = some (v,source c xs st) := by
  have h : reuse true l i (source c xs ((j,v)::st)) = true := by
    simpa only [reuse,source,Bool.and_true,pop] using top
  rw [DensePaths.read,h]
  rfl

theorem shipped (c : Cursor) (xs : Words) (len : v.length = 8) (miss : pop l i st = false) :
    DensePaths.read true l i (source c (v ++ xs) st) =
      some (v,source (advance c 8) xs st) := by
  have h : reuse true l i (source c (v ++ xs) st) = false := by
    simpa only [reuse,source,Bool.and_true,pop] using miss
  have read : (wrap c (v ++ xs)).tape.take 8 = v := by
    rw [← len,wrap,List.append_assoc,List.take_left]
  have move := skip c v xs
  rw [len] at move
  rw [DensePaths.read,h]
  simp only [source,read,len,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,move]
  rfl

theorem extend (c : Cursor) (v : Words) (q : Result) :
    dest (advance c v.length) q = dest c ⟨v ++ q.words,q.saved⟩ := by
  simp only [dest,advance,List.length_append,Nat.add_assoc]


theorem roundtrip
    (ok : produce cap neighbor vs l i d st = some q) (c : Cursor) :
    path cap true neighbor vs.length l i d (source c q.words st) = some (dest c q) := by
  induction vs generalizing c l i d st q with
  | nil =>
    rw [produce] at ok
    split at ok <;> try contradiction
    rename_i h
    cases ok
    simp only [List.length_nil,path,atCap] at *
    rw [ite_eq_left h]
    simp [source,wrap,dest,advance]
  | cons v vs ih =>
    rw [List.length_cons,DensePaths.recurse]
    rw [produce] at ok
    cases save : DensePaths.defer true neighbor l i with
    | true =>
      simp only [save,↓reduceIte,pure] at ok ⊢
      cases ok
      simp [source,wrap,dest,advance]
    | false =>
      simp only [save,Bool.false_eq_true,↓reduceIte,guard,Bind.bind,
        Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨_,len,rest⟩ := ok
      split at len <;> try contradiction
      rename_i size
      have size' := beq_iff_eq.mp size
      cases useCache : pop l i st with
      | true =>
        cases st with
        | nil => simp [pop] at useCache
        | cons top st =>
          obtain ⟨j,val⟩ := top
          simp only [useCache,↓reduceIte,Option.bind_eq_some_iff] at rest
          obtain ⟨_,same,next⟩ := rest
          split at same <;> try contradiction
          rename_i equal
          have eq := beq_iff_eq.mp equal
          subst val
          exact ⟨(v,source c q.words st),stacked c q.words useCache,ih next c⟩
      | false =>
        simp only [useCache,Bool.false_eq_true,↓reduceIte,Option.bind_eq_some_iff,pure] at rest
        obtain ⟨r,h,eq⟩ := rest
        cases eq
        refine ⟨(v,source (advance c 8) r.words st),shipped c _ size' useCache,?_⟩
        have a := extend c v r
        rw [size'] at a
        rw [← a]
        exact ih h _

#print axioms skip
#print axioms stacked
#print axioms shipped
#print axioms extend
#print axioms roundtrip

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAscent
