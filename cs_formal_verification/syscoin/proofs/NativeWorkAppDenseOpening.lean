import NativeWorkAppDenseHarvest

/-!
Start the verifier at the GKR boundary with a generated batch nonce.
Each tape keeps its own independent suffix. The new seed comes from
the serial search, with no assumption of verifier acceptance.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOpening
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
open DenseGkr (Cursor)
open DenseWhir (State Fold)
open DenseBatch (gamma)
open DenseJournal (search)
open DenseHarvest (answer)
open DenseInsertion (nonce paid)
open DensePassage (Physical)
open DenseStandard (Context)
local notation "dec6" => Host.Tower.decode

def cut (v : View) (e : Words) (a : Layer) (c : Cursor) : State :=
  ⟨a.seed,{c with pos := 9294, prior := 50},[⟨List.ofFn (DenseGkr.incoming v e),0,0,0⟩]⟩

def insert (s : State) (n : Nat) := nonce s (low n) (high n) 11

def start (v : View) (e : Words) (a : Layer) (c : Cursor) (n : Nat) : DenseGkr.State :=
  ⟨a,(insert (cut v e a c) n).c⟩

def initial (v : View) (a : Layer) (s : State) : Fold :=
  let p := Whir.powers (gamma s.seed) 32
  ⟨s,Ext.dot (a.claims.take 32) p,a.point,Ext.one,[],v.init,p⟩

def resume (v : View) (e : Words) (a : Layer) (c : Cursor) (n : Nat) (d : Seed) :=
  let r := paid (cut v e a c) (low n) (high n) 11
  initial v a {r with seed := d}

variable {v : View} {e : Words} {a : Layer} {n : Nat} {d : Seed} {c : Cursor}

theorem from_signal (win : answer (search ⟨a.seed,11⟩ concrete).value = some (n,d))
    (v : View) (e : Words) (c : Cursor) :
    DenseWhir.gate (insert (cut v e a c) n) 11 1 =
      some (List.ofFn d,(resume v e a c n d).s) := by
  obtain ⟨eq,pass⟩ := DenseHarvest.concrete_return (show 11 ≤ 16 by decide) win
  subst d
  exact DenseInsertion.gate (s := cut v e a c) (lo := low n) (hi := high n) (bits := 11) pass

theorem verify (len : a.claims.length = 34) (arity : a.point.length = 24)
    (win : answer (search ⟨a.seed,11⟩ concrete).value = some (n,d)) (v : View) (e : Words) (c : Cursor) :
    DenseWhir.begin? v e 0 0 (start v e a c n) = some (resume v e a c n d) := by
  have h : DenseWhir.gate (DenseBatch.before v e 0 0 (start v e a c n)) 11 1 =
      some (List.ofFn d,(resume v e a c n d).s) := from_signal (a := a) win v e c
  have pos : (start v e a c n).rest.pos = 9294 := rfl
  have prior : (start v e a c n).rest.prior = 50 := rfl
  have same : (start v e a c n).layer = a := rfl
  unfold DenseBatch.before at h
  rw [same] at h
  simp only [DenseWhir.begin?,pos,prior,same,len,arity,beq_self_eq_true,Bool.and_self,h]
  rfl

theorem suffix (v : View) (e : Words) (a : Layer) (c : Cursor) (n : Nat) (d : Seed) :
    (resume v e a c n d).s.c = {c with pos := 9296,prior := 52} ∧
    (start v e a c n).rest.tape = low n :: high n :: c.tape := ⟨rfl,rfl⟩

theorem valid (v : View) (e : Words) (a : Layer) (c : Cursor) (n : Nat) (d : Seed) :
    Host.good (resume v e a c n d).claim := Whir.dot_valid _ _

noncomputable section

theorem consistent {ctx : Context} (p : Physical ctx a)
    (v : View) (e : Words) (c : Cursor) (n : Nat) (d : Seed) :
    let f := resume v e a c n d
    dec6 f.claim = DenseQuadratic.truth (dec6 ∘ DenseMixing.mix (ctx.d 6) (gamma d)) f := by
  rw [DenseMixing.value]
  simp only [resume,initial,DenseQuadratic.truth,DenseQuadratic.terms,model_one,mul_one,add_zero]
  exact DenseMixing.exchange p _

#print axioms from_signal
#print axioms verify
#print axioms suffix
#print axioms valid
#print axioms consistent

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOpening
