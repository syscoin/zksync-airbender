import NativeWorkAppDenseHolds

/-!
Construct successive quadratic messages for the 19-bit work rounds.
Keep the transcript suffix separate from the state used to compute a
message. Only a concrete worker return selects a challenge.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseContinuation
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
open DenseDispatch (concrete low high)
open DenseWhir (Fold)
open DenseGkr (Cursor)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseProposal (packet)
open DenseVectors (Col)
open DenseInsertion (advance prepare)
open DenseBatch (gamma)
open DenseQuadratic (truth)
attribute [local irreducible] DenseContest.search DenseWhir.foldOne
attribute [local irreducible] DenseParabola.fold DenseParabola.message DenseWhir.endpoints
attribute [local irreducible] Host.Tower.decode
local notation "dec6" => Host.Tower.decode
def work (f : Fold) (xs : Words) : DenseDriver.Spec := ⟨Blake.hashes.chain f.s.seed xs,19⟩

def winner (f : Fold) (xs : Words) (a : Policy) :=
  answer (DenseContest.search (work f xs) a concrete).value

def relay (f : Fold) (c : Cursor) : Fold :=
  {f with s := {f.s with c := {c with pos := f.s.c.pos,prior := f.s.c.prior}}}

def arrive (f : Fold) (xs : Words) (n : Nat) :=
  DenseInsertion.advance f f.z.tail xs (low n) (high n) 19

def attach (f : Fold) (xs : Words) (n : Nat) (c : Cursor) :=
  prepare (relay f c) xs (low n) (high n) 19

def push (t : Col) (x : Elem) := DenseParabola.fold t x

noncomputable section

def Correct (t : Col) (f : Fold) :=
  Host.good f.claim ∧ dec6 f.claim = truth (dec6 ∘ t) f

variable {t : Col} {f : Fold} {a : Policy} {n : Nat} {b : Seed}

theorem head (lt : 0 < f.z.length) :
    f.z = f.z.headD Ext.zero :: f.z.tail := by
  cases e : f.z with
  | nil => simp [e] at lt
  | cons => rfl

theorem guards (ok : Correct t f) (lt : 0 < f.z.length) :
    let xs := packet t f
    xs.length = 18 ∧ xs.all Unified.canonical = true ∧ Ext.equal f.claim (DenseWhir.endpoints xs) = true := by
  exact ⟨DenseParabola.size _ _ _ _,DenseParabola.reduced _ _ _ _,
    DenseParabola.accepts (head (f := f) lt) ok.1 ok.2⟩

theorem determined {xs : Words} (win : winner f xs a = some (n,b)) :
    (arrive f xs n).s.seed = b ∧ HashRead.passes (b 0) 19 = true := by
  obtain ⟨eq,pass⟩ := DenseContest.actual (c := work f xs) (show 19 ≤ 32 by decide) win
  exact ⟨by rw [eq]; rfl,pass⟩

theorem preserves (lt : 0 < f.z.length) (win : winner f (packet t f) a = some (n,b)) :
    Correct (push t (gamma b)) (arrive f (packet t f) n) := by
  rw [← (determined win).1]
  exact DenseInsertion.carry (f := f) (head (f := f) lt) t (low n) (high n) 19

theorem step (ok : Correct t f) (lt : 0 < f.z.length) (pos : f.s.c.pos < 2^32)
    (win : winner f (packet t f) a = some (n,b)) (c : Cursor) (as : List Elem) :
    let xs := packet t f
    DenseWhir.foldOne 19 (attach f xs n c,as) =
      some (relay (arrive f xs n) c,as ++ [gamma b]) := by
  obtain ⟨size,valid,ends⟩ := guards ok lt
  obtain ⟨eq,pass⟩ := determined win
  rw [← eq] at pass ⊢
  exact DenseInsertion.round_trip (f := relay f c) (lo := low n) (hi := high n)
    (bits := 19) (xs := packet t f) (head (f := f) lt) as pos size valid ends pass

#print axioms head
#print axioms guards
#print axioms determined
#print axioms preserves
#print axioms step

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseContinuation
