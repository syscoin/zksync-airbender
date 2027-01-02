import NativeWorkAppDenseParabola

/-!
Construct a WHIR fold with an arbitrary suffix on each of the proof,
claim, read and seeded-action streams. Check the actual reader from
the front, using only the generated packet and passing work word.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseInsertion
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseVectors (Col)
open DenseWhir (State Fold)
open DenseGkr (Cursor)
open DenseParabola (nextClaim)
open DenseQuadratic (transition truth)
open DenseBatch (gamma)
local notation "dec6" => Host.Tower.decode

def reads (s : Seed) (lo hi : Word) (bits : Nat) :=
  let d := Statement.workSeed s lo hi
  [0] ++ List.ofFn s ++ [lo,hi,BitVec.ofNat 32 bits] ++ List.ofFn d ++
    VerifierReads.raw 1 (List.ofFn d)

def nonce (s : State) (lo hi : Word) (bits : Nat) : State :=
  {s with c := {s.c with
    tape := lo::hi::s.c.tape,
    reads := reads s.seed lo hi bits ++ s.c.reads}}

def paid (s : State) (lo hi : Word) (bits : Nat) : State :=
  ⟨Statement.workSeed s.seed lo hi,
   {s.c with pos := s.c.pos+2,prior := s.c.prior+1+1},
   ⟨List.ofFn s.seed,lo,hi,bits⟩ :: s.history⟩

def prepend (s : State) (xs : Words) : State :=
  {s with c := {s.c with
    tape := xs ++ s.c.tape,
    actions := GkrDigestSteps.commit s.c.prior (s.seed.get,xs) ++ s.c.actions}}

def absorbed (s : State) (xs : Words) : State :=
  {s with seed := Blake.hashes.chain s.seed xs, c := {s.c with pos := s.c.pos+18}}

def logClaim (s : State) (q : Elem) : State :=
  {s with c := {s.c with calls := DenseWhir.record s.c.pos q ++ s.c.calls}}

variable {s : State} {lo hi : Word} {bits : Nat} {xs : Words}

theorem gate (pass : HashRead.passes (Statement.workSeed s.seed lo hi 0) bits = true) :
    DenseWhir.gate (nonce s lo hi bits) bits 1 =
      some (List.ofFn (Statement.workSeed s.seed lo hi),paid s lo hi bits) := by
  simp only [DenseWhir.gate,nonce,pass,reads,Gkr.draw,↓reduceIte,List.append_nil,
    List.take_left,beq_self_eq_true,List.drop_left]
  rfl

theorem absorb (len : xs.length = 18) (ok : xs.all canonical = true) :
    DenseWhir.commit (prepend s xs) 18 true = some (xs,absorbed s xs) := by
  have take : (xs ++ s.c.tape).take 18 = xs := len ▸ List.take_left
  have drop : (xs ++ s.c.tape).drop 18 = s.c.tape := len ▸ List.drop_left
  simp only [DenseWhir.commit,prepend,take,len,ok,beq_self_eq_true,Bool.not_true,
    Bool.false_or,Bool.and_self,Cursor.absorb,List.take_left,List.length_nil,List.take_zero,List.drop_left,
    List.drop_zero,Nat.add_zero,↓reduceIte,guard,pure,Bind.bind,Option.bind_some,Cursor.skip,drop]
  rfl


def pre (s : State) (q : Elem) (xs : Words) (lo hi : Word) (bits : Nat) : State :=
  let u := nonce (absorbed (logClaim s q) xs) lo hi bits
  {u with seed := s.seed, c := {u.c with pos := s.c.pos}}

def enter (s : State) (q : Elem) (xs : Words) (lo hi : Word) (bits : Nat) :=
  prepend (pre s q xs lo hi bits) xs

def result (s : State) (xs : Words) (lo hi : Word) (bits : Nat) :=
  paid (absorbed s xs) lo hi bits

theorem record_size (n : Nat) (q : Elem) :
    (DenseWhir.record n q).length = 14 := by
  simp [DenseWhir.record,Ext.toList]

theorem recorded (s : State) (q : Elem) (xs : Words) (lo hi : Word) (bits : Nat) :
    (enter s q xs lo hi bits).c.calls.take 14 = DenseWhir.record s.c.pos q ∧
    (enter s q xs lo hi bits).c.calls.drop 14 = s.c.calls := by
  change (DenseWhir.record s.c.pos q ++ s.c.calls).take 14 = _ ∧
    (DenseWhir.record s.c.pos q ++ s.c.calls).drop 14 = _
  rw [← record_size s.c.pos q,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

theorem read_back {q : Elem} (bound : s.c.pos < 2^32)
    (len : xs.length = 18) (ok : xs.all canonical = true)
    (ep : Ext.equal q (DenseWhir.endpoints xs) = true)
    (pass : HashRead.passes (Statement.workSeed (absorbed s xs).seed lo hi 0) bits = true) :
    let d := result s xs lo hi bits
    DenseWhir.quadratic bits (enter s q xs lo hi bits) q =
      some (d,nextClaim xs (gamma d.seed),gamma d.seed) := by
  have pos : (enter s q xs lo hi bits).c.pos = s.c.pos := rfl
  have a : DenseWhir.commit (enter s q xs lo hi bits) 18 true =
      some (xs,nonce (absorbed (logClaim s q) xs) lo hi bits) :=
    absorb (s := pre s q xs lo hi bits) len ok
  have g := gate (s := absorbed (logClaim s q) xs) (lo := lo) (hi := hi) (bits := bits) pass
  obtain ⟨atHead,tail⟩ := recorded s q xs lo hi bits
  simp only [DenseWhir.quadratic,pos,bound,decide_true,atHead,beq_self_eq_true,
    Bool.and_self,guard,↓reduceIte,pure,Bind.bind,Option.bind_some,a,ep,g,tail]
  rfl


def prepare (f : Fold) (xs : Words) (lo hi : Word) (bits : Nat) : Fold :=
  {f with s := enter f.s f.claim xs lo hi bits}

def advance (f : Fold) (zs : List Elem) (xs : Words) (lo hi : Word) (bits : Nat) : Fold :=
  let d := result f.s xs lo hi bits
  let a := gamma d.seed
  transition f zs d (nextClaim xs a) a

variable {t : Col} {f : Fold} {z : Elem} {zs : List Elem}

set_option maxHeartbeats 300000 in
theorem read_fold {d : State} {q a : Elem} (shape : f.z = z::zs) (as : List Elem)
    (h : DenseWhir.quadratic bits (enter f.s f.claim xs lo hi bits) f.claim = some (d,q,a)) :
    DenseWhir.foldOne bits (prepare f xs lo hi bits,as) =
      some (transition f zs d q a,as ++ [a]) := by
  simp only [DenseWhir.foldOne,prepare,transition,shape,List.headD_cons,h,pure,
    Bind.bind,Option.bind_some]

set_option maxHeartbeats 300000 in
theorem round_trip (shape : f.z = z::zs) (as : List Elem) (bound : f.s.c.pos < 2^32)
    (len : xs.length = 18) (ok : xs.all canonical = true)
    (ep : Ext.equal f.claim (DenseWhir.endpoints xs) = true)
    (pass : HashRead.passes ((result f.s xs lo hi bits).seed.get 0) bits = true) :
    let g := advance f zs xs lo hi bits
    DenseWhir.foldOne bits (prepare f xs lo hi bits,as) = some (g,as ++ [gamma g.s.seed]) := by
  exact read_fold (f := f) (lo := lo) (hi := hi) (bits := bits) (xs := xs) shape as
    (read_back (lo := lo) (hi := hi) (bits := bits) (s := f.s) (xs := xs)
      (q := f.claim) bound len ok ep pass)

set_option maxHeartbeats 300000 in
theorem carry (shape : f.z = z::zs) (t : Col) (lo hi : Word) (bits : Nat) :
    let xs := DenseParabola.message t f z zs
    let g := advance f zs xs lo hi bits
    Host.good g.claim ∧ dec6 g.claim = truth (dec6 ∘ DenseParabola.fold t (gamma g.s.seed)) g := by
  exact DenseParabola.carried (t := t) shape (result f.s (DenseParabola.message t f z zs) lo hi bits)
    (gamma (result f.s (DenseParabola.message t f z zs) lo hi bits).seed)

#print axioms gate
#print axioms absorb
#print axioms record_size
#print axioms recorded
#print axioms read_back
#print axioms read_fold
#print axioms round_trip
#print axioms carry

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseInsertion
