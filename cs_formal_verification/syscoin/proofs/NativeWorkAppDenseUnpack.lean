import NativeWorkAppDenseSqueeze

/-!
Build the query and fresh-draw records from generated data.
Round-trip the nonce and both reads through the verifier with
arbitrary tails. Leave the first opening entirely unread.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseUnpack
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
open DenseWhir (State)
open DenseGkr (Cursor)
open DenseDispatch (concrete low high)
open DenseSqueeze (Packet packet)
open DenseHarvest (answer)
open DenseRace (spec)
open DenseContest (Policy)
attribute [local irreducible] Gkr.draw DenseContest.search DenseWhir.ordered
local notation "dec6" => Host.Tower.decode

def read (s : State) : Option (Words × Elem × State) := do
  let (raw,t) ← DenseWhir.gate s 21 31
  let (delta,u) ← DenseWhir.fresh t
  return (raw,delta,u)

def charge (s : State) (n : Nat) (d : Seed) (ws : Words) : Words :=
  [0] ++ List.ofFn s.seed ++ [low n,high n,BitVec.ofNat 32 21] ++ List.ofFn d ++ VerifierReads.raw 31 ws

def reserve (s : State) (n : Nat) (d : Seed) (ws : Words) : State :=
  {s with c := {s.c with
    tape := low n :: high n :: s.c.tape,
    reads := charge s n d ws ++ s.c.reads}}

def drawn (s : State) (n : Nat) (last : Seed) : State :=
  ⟨last,{s.c with pos := s.c.pos+2,prior := s.c.prior+32},
    ⟨List.ofFn s.seed,low n,high n,21⟩::s.history⟩

def action (prior : Nat) (last fresh : Seed) : Words :=
  [2,BitVec.ofNat 32 prior,8] ++ List.ofFn last ++ List.ofFn fresh

def appendFresh (s : State) (p : Packet) : State :=
  {s with c := {s.c with
    actions := action (s.c.prior+32) p.last p.fresh ++ s.c.actions,
    reads := VerifierReads.raw 1 (List.ofFn p.fresh) ++ s.c.reads}}

def prepare (s : State) (d : Seed) (p : Packet) :=
  reserve (appendFresh s p) p.nonce d p.raw

def next (s : State) (p : Packet) : State :=
  {(drawn s p.nonce p.last) with
    seed := p.fresh,
    c := {s.c with pos := s.c.pos+2,prior := s.c.prior+33}}

variable {s : State} {d : Seed} {n : Nat} {a : Policy} {p : Packet}

theorem paid (eq : d = Statement.workSeed s.seed (low n) (high n))
    (ok : HashRead.passes (d 0) 21 = true) :
    let ch := Gkr.draw Blake.hashes d 31
    DenseWhir.gate (reserve s n d ch.1) 21 31 = some (ch.1,drawn s n ch.2) := by
  subst d
  simp only [DenseWhir.gate,reserve,ok,charge,List.take_left,beq_self_eq_true,List.drop_left]
  rfl

theorem fresh (eq : p.fresh = Blake.hashes.hash (List.ofFn p.last)) (s : State) :
    DenseWhir.fresh (drawn (appendFresh s p) p.nonce p.last) =
      some (p.delta,next s p) := by
  have len : (action (s.c.prior+32) p.last p.fresh).length = 19 := by
    simp [action]
  have size : (VerifierReads.raw 1 (List.ofFn p.fresh)).length = 11 := by
    simp [VerifierReads.raw,List.range_succ]
  have acts := @List.take_left Word (action (s.c.prior+32) p.last p.fresh) s.c.actions
  have tail := @List.drop_left Word (action (s.c.prior+32) p.last p.fresh) s.c.actions
  have rd := @List.take_left Word (VerifierReads.raw 1 (List.ofFn p.fresh)) s.c.reads
  have rest := @List.drop_left Word (VerifierReads.raw 1 (List.ofFn p.fresh)) s.c.reads
  rw [len] at acts tail
  rw [size] at rd rest
  simp only [DenseWhir.fresh,drawn,appendFresh,← eq,acts,tail,rd,rest,
    beq_self_eq_true]
  unfold action
  simp only [beq_self_eq_true,Bool.and_self]
  rfl

theorem generated (eq : d = Statement.workSeed s.seed (low n) (high n))
    (ok : HashRead.passes (d 0) 21 = true) :
    let q := packet concrete n d
    read (prepare s d q) = some (q.raw,q.delta,next s q) := by
  let q := packet concrete n d
  have g : DenseWhir.gate (prepare s d q) 21 31 =
      some (q.raw,drawn (appendFresh s q) q.nonce q.last) := by
    have h := paid (s := appendFresh s q) eq ok
    simp only [q,packet,DenseCascade.honest,prepare] at h ⊢
    exact h
  have fp : q.fresh = Blake.hashes.hash (List.ofFn q.last) := by
    simp only [q,packet,DenseCascade.honest]
  change read (prepare s d q) = _
  rw [read,g]
  simp only [Bind.bind,Option.bind_some,fresh fp,pure]
  rfl

theorem verified (win : answer (DenseContest.search (spec s.seed) a concrete).value = some (n,d)) :
    let q := packet concrete n d
    let u := prepare s d q
    let v := next s q
    read u = some (q.raw,q.delta,v) ∧ u.c.tape = q.words ++ s.c.tape ∧
    v.c = {s.c with pos := s.c.pos+2,prior := s.c.prior+33} ∧
    v.history = ⟨List.ofFn s.seed,low n,high n,21⟩ :: s.history := by
  obtain ⟨eq,ok⟩ := DenseContest.actual (show 21 ≤ 32 by decide) win
  exact ⟨generated eq ok,rfl,rfl,rfl⟩

#print axioms paid
#print axioms fresh
#print axioms generated
#print axioms verified

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseUnpack
