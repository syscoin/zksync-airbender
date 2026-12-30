import NativeWorkAppDenseAscent

/-!
Emit a base leaf at each draw, including duplicates. A duplicate
must match the cached digest and repeats its payload. A deferred
path saves only the digest and the level at which it stopped.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLeaf
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseBoundary (base)
open DenseGkr (Cursor fields)
open DenseWhir (Stack digest)
open DensePaths (Saved)
open DenseAscent (wrap advance)
attribute [local irreducible] digest DenseAscent.produce
local notation "dec6" => Host.Tower.decode

structure Cache where
  saved : Saved := []
  dup : Option (Nat × Words) := none
  deriving DecidableEq

def put (c : Cursor) (k : Cache) : Stack := ⟨c,k.saved,k.dup⟩

structure Branch where
  data : Words
  path : List Words
  deriving DecidableEq

structure Result where
  words : Words
  state : Cache
  deriving DecidableEq

def matchesCache (k : Cache) (i : Nat) (d : Words) : Bool :=
  match k.dup with
  | none => true
  | some p => p == (i,d)

def produce (cap : Words) (i : Nat) (near : Option Nat) (b : Branch)
    (k : Cache) : Option Result := do
  guard (fields b.data 64 && i < 2^24)
  guard (b.path.length == 20)
  let d := digest b.data
  guard (matchesCache k i d)
  if near == some i then return ⟨b.data,⟨k.saved,some (i,d)⟩⟩
  let a ← DenseAscent.produce cap near b.path 0 i d k.saved
  return ⟨b.data ++ a.words,⟨a.saved,none⟩⟩

variable {cap xs : Words} {i : Nat} {near : Option Nat} {b : Branch} {k : Cache}
    {r : Result}

theorem front (cap : Words) (near : Option Nat) (k : Cache) (c : Cursor)
    (valid : (fields xs 64 && decide (i < 2^24)) = true)
    (ok : matchesCache k i (digest xs) = true) :
    DenseWhir.authenticate base cap i near (put (wrap c xs) k) =
      if near == some i then
        some (xs,put (DenseAscent.advance c xs.length) ⟨k.saved,some (i,digest xs)⟩)
      else
        (DenseWhir.path cap true near 20 0 i (digest xs)
          (DenseAscent.source (DenseAscent.advance c xs.length) [] k.saved)).bind (fun t => some (xs,t)) := by
  have h := valid
  simp only [fields,Bool.and_eq_true,beq_iff_eq] at h
  have len := h.1.1
  have data : (wrap c xs).tape.take 64 = xs := by rw [← len,wrap,List.take_left]
  have skip : (wrap c xs).skip 64 = DenseAscent.advance c xs.length := by
    rw [← len]
    simp only [wrap,Cursor.skip,DenseAscent.advance,List.drop_left]
  have hit : ((decide (32 ≤ base.queries)) && near == some i) = (near == some i) := by
    rw [show decide (32 ≤ base.queries) = true by decide,Bool.true_and]
  simp only [DenseWhir.authenticate,put,show base.folds = 1 by rfl,↓reduceIte,
    show base.width = 24 by rfl,data,valid,skip,hit,guard,pure,Bind.bind,
    Option.bind_some]
  cases dup : k.dup <;> simp only [matchesCache,dup] at ok ⊢
  all_goals try rw [ok]
  all_goals
    simp only [DenseAscent.source,wrap,List.nil_append,↓reduceIte,Option.bind_some]
    split <;> rfl


theorem roundtrip (ok : produce cap i near b k = some r) (c : Cursor) :
    DenseWhir.authenticate base cap i near (put (wrap c r.words) k) =
      some (b.data,put (DenseAscent.advance c r.words.length) r.state) := by
  simp only [produce,Bind.bind,pure,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,size,_,len,_,cached,more⟩ := ok
  split at size <;> try contradiction
  rename_i valid
  split at len <;> try contradiction
  rename_i depth
  split at cached <;> try contradiction
  rename_i matchDup
  split at more
  · rename_i h
    cases more
    rw [front _ _ _ _ valid matchDup,ite_eq_left h]
  · rename_i h
    simp only [Option.bind_eq_some_iff] at more
    obtain ⟨a,eq,done⟩ := more
    cases done
    have induct := DenseAscent.roundtrip eq (DenseAscent.advance c b.data.length)
    rw [beq_iff_eq.mp depth] at induct
    have f := front cap near k (wrap c a.words) valid matchDup
    rw [ite_eq_right h] at f
    have e : DenseAscent.source (DenseAscent.advance (wrap c a.words) b.data.length) [] k.saved =
        DenseAscent.source (DenseAscent.advance c b.data.length) a.words k.saved := by
      simp only [DenseAscent.source,DenseAscent.advance,wrap,List.nil_append]
    rw [e,induct,Option.bind_some] at f
    simp only [DenseAscent.dest,DenseAscent.advance,wrap,List.append_assoc,put,List.length_append,
      Nat.add_assoc] at f ⊢
    exact f

#print axioms front
#print axioms roundtrip

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLeaf
