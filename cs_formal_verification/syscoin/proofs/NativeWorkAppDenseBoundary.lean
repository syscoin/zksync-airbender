import NativeWorkAppDenseOutside

/-!
Construct and read the cap, outside nonce and single evaluation.
Use distinct commitment and work logs with arbitrary suffixes. No
premise requires an accepting query or a completed later proof.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBoundary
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
open DenseInsertion (prepend nonce paid)
open DenseHarvest (answer)
open DenseWhir (State)
open DenseGkr (Cursor)
open DenseJournal (search)
open DenseOutside (work)
open DenseBatch (gamma)
open DenseVectors (Col)
attribute [local irreducible] DenseOutside.value DenseBranches.make
local notation "dec6" => Host.Tower.decode

def update (s : State) (xs : Words) : State :=
  {s with seed := Blake.hashes.chain s.seed xs, c := {s.c with pos := s.c.pos+xs.length}}

theorem commit (s : State) (xs : Words) (reduced : Bool)
    (valid : (!reduced || xs.all canonical) = true) :
    DenseWhir.commit (prepend s xs) xs.length reduced = some (xs,update s xs) := by
  simp only [DenseWhir.commit,prepend,List.take_left,beq_self_eq_true,valid,
    Bool.and_self,Cursor.absorb,List.length_nil,List.take_zero,List.drop_left,
    List.drop_zero,Nat.add_zero,↓reduceIte,guard,pure,Bind.bind,Option.bind_some,Cursor.skip]
  rfl

def read (s : State) : Option (Words × Words × Words × State) := do
  let (cap,u) ← DenseWhir.commit s 128 false
  let (outside,t) ← DenseWhir.gate u 11 1
  let (value,v) ← DenseWhir.commit t 6 true
  return (cap,outside,value,v)

def post (s : State) (cap : Words) (i : Nat) :=
  paid (update s cap) (low i) (high i) 11

def restore (s u : State) :=
  {s with c := {u.c with pos := s.c.pos,prior := s.c.prior}}

def prepare (s : State) (cap : Words) (i : Nat) (x : Elem) :=
  let tail := prepend (post s cap i) (Ext.toList x)
  let p := nonce (restore (update s cap) tail) (low i) (high i) 11
  prepend (restore s p) cap

variable {s : State} {cap : Words} {i : Nat} {d : Seed}

theorem generated (len : cap.length = 128) (x : Elem) (good : Host.good x)
    (pass : HashRead.passes ((post s cap i).seed 0) 11 = true) :
    read (prepare s cap i x) =
      some (cap,List.ofFn (post s cap i).seed,Ext.toList x,update (post s cap i) (Ext.toList x)) := by
  let a := update s cap
  let tail := prepend (post s cap i) (Ext.toList x)
  let p := nonce (restore a tail) (low i) (high i) 11
  have c : DenseWhir.commit (prepare s cap i x) 128 false = some (cap,p) := by
    have h := commit (restore s p) cap false rfl
    rw [len] at h
    exact h
  have g : DenseWhir.gate p 11 1 = some (List.ofFn (post s cap i).seed,tail) :=
    DenseInsertion.gate (s := restore a tail) (lo := low i) (hi := high i) (bits := 11) pass
  have last := commit (post s cap i) (Ext.toList x) true (DenseParabola.limbs x good)
  rw [show (Ext.toList x).length = 6 from List.length_ofFn] at last
  simp only [read,c,g,tail,last,pure,Bind.bind,Option.bind_some]

theorem winner (win : answer (search (work s.seed cap) concrete).value = some (i,d)) :
    (post s cap i).seed = d ∧ HashRead.passes ((post s cap i).seed 0) 11 = true := by
  obtain ⟨eq,h⟩ := DenseHarvest.concrete_return (show 11 ≤ 16 by decide) win
  subst d
  exact ⟨rfl,h⟩

theorem valid (t : Col) (r : Elem) (d : Seed) :
    Host.good (DenseOutside.value t r d) := by
  rw [DenseOutside.value]
  exact Ext.horner_valid _ _


theorem complete (len : cap.length = 128) (t : Col) (r : Elem)
    (win : answer (search (work s.seed cap) concrete).value = some (i,d)) :
    let x := DenseOutside.value t r d
    let u := prepare s cap i x
    let v := update (post s cap i) (Ext.toList x)
    read u = some (cap,List.ofFn d,Ext.toList x,v) ∧
    u.c.tape = DenseOutside.suffix t r cap (search (work s.seed cap) concrete).value ++ s.c.tape ∧
    v.c = {s.c with pos := s.c.pos+136,prior := s.c.prior+2} := by
  obtain ⟨eq,pass⟩ := winner (s := s) (cap := cap) win
  refine ⟨?_,?_,?_⟩
  · have h := generated len _ (valid t r d) pass
    rw [eq] at h
    exact h
  · simp only [DenseOutside.suffix,win,List.append_assoc,List.cons_append]
    rfl
  · simp only [post,update,DenseInsertion.paid,len,Ext.toList,List.length_ofFn,Nat.add_assoc]

open DenseWhir (Fold Window Context Round)
def base : Round := ⟨1,7,11,21,328,24,1,31,25⟩

theorem head : DenseWhir.schedule.head? = some base := by rfl

/-- All remaining work of the first update starts with the 21-bit query. -/
def remaining (f : Fold) (alphas : List Elem) (cap outside xs : Words) (v : State) :
    Option Fold := do
  let (raw,x) ← DenseWhir.gate v base.queryBits base.blocks
  let (delta,s) ← DenseWhir.fresh x
  let weights := ((Whir.powers delta (base.queries+2)).drop 2).toArray
  let ctx := DenseWhir.Context.mk base f.cap f.gamma alphas (DenseWhir.tensor alphas) weights none
  let start : DenseWhir.Window := ⟨{c := s.c},Ext.mul (Ext.get xs 0) delta,
    ⟨DenseWhir.field outside,delta⟩::f.entries⟩
  let w ← DenseWhir.opens ctx (DenseWhir.ordered base raw) start
  return {f with s := {s with c := w.stack.c},claim := Ext.add f.claim w.correction,
                 entries := w.entries,cap}

theorem factor (f : Fold) (alphas : List Elem) :
    DenseWhir.update base f alphas =
      (read f.s).bind (fun y => remaining f alphas y.1 y.2.1 y.2.2.1 y.2.2.2) := by
  simp only [DenseWhir.update,read,remaining,pure,Bind.bind,Option.bind_assoc,Option.bind_some]
  rfl

theorem query_boundary (f : Fold) (alphas : List Elem) {cs ds xs : Words} {v : State}
    (h : read f.s = some (cs,ds,xs,v)) :
    DenseWhir.update base f alphas = remaining f alphas cs ds xs v := by
  rw [factor,h]
  rfl

#print axioms commit
#print axioms generated
#print axioms winner
#print axioms valid
#print axioms complete
#print axioms head
#print axioms factor
#print axioms query_boundary

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBoundary
