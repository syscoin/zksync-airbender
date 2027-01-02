import NativeWorkAppDenseSixthBinding
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseColumnRun
import NativeWorkAppDenseSequence
import NativeWorkAppDenseWhir
import NativeWorkAppDenseQuadratic
import NativeWorkAppDenseMobius
import NativeWorkAppDenseStripes
import NativeWorkAppDenseBitPlane
import NativeWorkAppDenseBranches
import NativeWorkAppDensePriorShift
import NativeWorkAppDenseWireReport
import NativeWorkAppDenseResume
import NativeWorkAppDenseOccurrence
import NativeWorkAppDenseGates
import NativeWorkAppDenseLinks
import NativeWorkAppDenseWinners
import NativeWorkAppDenseKeptReceived
import NativeWorkAppDenseKeptFold
import NativeWorkAppDenseKeptUpdate
import NativeWorkAppDenseKeptWire
import NativeWorkAppDenseKeptPort
import NativeWorkAppDenseKeptStreams
import NativeWorkAppDenseIssuedStep
import NativeWorkAppDenseAbsorbs
import NativeWorkAppDenseGenReturn
import NativeWorkAppDensePrefixProject
import NativeWorkAppDenseContinuation
import NativeWorkAppDenseSupply
import NativeWorkAppDensePruning
import NativeWorkAppDensePaths
import NativeWorkAppDensePathWidth
import NativeWorkAppDenseHeightPlan
import NativeWorkAppDenseTapeCut
import NativeWorkAppDenseWireShift
import NativeWorkAppDenseFrameIndex
import NativeWorkAppDenseTerminal
import NativeWorkAppDenseLastCheck
import NativeWorkAppDenseWireFlow
import NativeWorkAppDenseQueryError

/-!
The column at entry to each block still has the low variables of that
block. Its tree is fixed before the block challenges. The outside value
uses the pushed column. Each query retains its original exponent.

The sender uses the modeled 19-bit generator and constructs each
boundary stream from worker returns. Success requires the reader's
authentication and drainage checks. A separate argument
on arbitrary registered submissions has no generated-message premise.
All statements are deterministic and specific to this model.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldSeries
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseDispatch (concrete low high)
open DenseBatch (gamma)
open DenseWhir (Round Fold State Query Window Stack Context)
open DenseGkr (Cursor)
open DenseVectors (Col)
open DenseContinuation (Correct push arrive relay attach winner)
open DenseProposal (packet)
open DenseContest (Policy)
open DenseQuadratic (Wrong truth restrict)
open DenseBaseError (Receipt)
open DenseAffineBase (gap)
open DenseTerminal (lastRound reported reference)
open DenseReceived (Verified Session)
open DensePaths (Hit History Leaves)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
open NativeSampler.Layer (interp)
open Polynomial
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseWhir.ordered DenseWhir.power DenseWhir.digest
attribute [local irreducible] DenseWhir.baseFold DenseWhir.front DenseWhir.replay
attribute [local irreducible] DenseContest.search DenseBranches.make DensePaths.node
attribute [local irreducible] Host.Tower.decode NativeSampler.support
attribute [local irreducible] DenseBranches.forest DenseBranches.node
local notation "dec6" => Host.Tower.decode

/-! ## Coefficient leaves in tree order -/

def sample (t : Col) (x : Elem) (n : Nat) (lo : List Bool) :=
  Ext.horner ((DenseMobius.order n).map fun hi : List Bool => DenseMobius.coeff t (lo ++ hi)) x

def values (t : Col) (k n : Nat) (x : Elem) := (DenseMobius.order k).map (sample t x n)

def address (r : Round) (j : Nat) :=
  let b := 2^(r.width-r.cosetBits)
  j % b * 2^r.cosetBits + DenseBitPlane.rev r.cosetBits (j / b)

def leaves (r : Round) (t : Col) (n : Nat) : Leaves := fun j =>
  DensePackets.pack (values t r.folds n (DenseWhir.power r (address r j)))

def cap (r : Round) (t : Col) (n : Nat) :=
  (DenseBranches.forest (leaves r t n) (r.width-4) (List.range 16) concrete).value

theorem cap_bound (r : Round) (t : Col) (n : Nat) :
    (cap r t n).length = 128 ∧
    DensePaths.Bound (leaves r t n) (r.width-4) (cap r t n) := by
  rw [cap,DenseBranches.concrete_list]
  exact ⟨DenseCanopy.length _ _,DenseCanopy.bound _ _⟩

theorem leaf_guard (r : Round) (t : Col) (n j : Nat) :
    DenseGkr.fields (leaves r t n j) (6 * 2^r.folds) = true := by
  have len : (leaves r t n j).length = 6 * 2^r.folds := by
    rw [leaves,DensePackets.length,values,List.length_map,DenseMobius.size]
  rw [DenseGkr.fields,len,beq_self_eq_true,Bool.true_and]
  unfold leaves DensePackets.pack values
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hw
  obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hx
  exact List.all_eq_true.mp (DenseParabola.limbs _ (Ext.horner_valid _ _)) w mem

theorem reverse_low (k i : Nat) :
    DenseWhir.revBits k i = DenseBitPlane.rev k (i % 2^k) := by
  have aux (n x y : Nat) :
      DenseWhir.revBits n (x + 2^n*y) = DenseBitPlane.rev n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [DenseWhir.revBits,DenseBitPlane.rev,pow_succ',Nat.mul_assoc,
        show (x + 2 * (2^n*y)) % 2 = x % 2 by omega,
        show (x + 2 * (2^n*y)) / 2 = x / 2 + 2^n*y by omega,ih]
  have h := aux k (i % 2^k) (i / 2^k)
  rwa [Nat.mod_add_div] at h

theorem unshuffle {r : Round} (fit : r.cosetBits ≤ r.width) {i : Nat}
    (hi : i < 2^r.width) : address r (DenseWhir.tree r i) = i := by
  let b := 2^(r.width-r.cosetBits)
  let a := 2^r.cosetBits
  let v := DenseWhir.revBits r.cosetBits i
  have pos : 0 < a := by unfold a; positivity
  have small : i/a < b := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold a b
    rw [← pow_add,Nat.sub_add_cancel fit]
    exact hi
  have bp : 0 < b := by unfold b; positivity
  have quot : (v*b+i/a)/b = v := by
    rw [Nat.mul_comm v,Nat.add_comm,Nat.add_mul_div_left _ _ bp,
      Nat.div_eq_of_lt small,Nat.zero_add]
  have rem : (v*b+i/a)%b = i/a := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  change (v*b+i/a)%b*a + DenseBitPlane.rev r.cosetBits ((v*b+i/a)/b) = i
  rw [quot,rem]
  unfold v
  rw [reverse_low,DenseBitPlane.undo (Nat.mod_lt _ pos),Nat.mul_comm]
  exact Nat.div_add_mod i a

noncomputable section

theorem tensor_last (as : List Elem) (b : Elem) :
    (DenseWhir.tensor (as ++ [b])).map dec6 = (DenseWhir.tensor as).map dec6 ++
      ((DenseWhir.tensor as).map dec6).map (fun w => w * dec6 b) := by
  simp only [DenseWhir.tensor,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.map_append,List.map_map,Function.comp_def,model_mul]

theorem tensor_order (a : Elem) (as : List Elem) :
    (DenseWhir.tensor (a::as)).map dec6 =
      ((DenseWhir.tensor as).map dec6).flatMap fun w => [w,w*dec6 a] := by
  induction as using List.reverseRecOn with
  | nil => simp [DenseWhir.tensor,model_one,model_mul]
  | append_singleton as b ih =>
    rw [← List.cons_append,tensor_last,ih,tensor_last as,List.flatMap_append]
    generalize (DenseWhir.tensor as).map dec6 = ws
    rw [List.flatMap_map,List.map_flatMap]
    apply congrArg (fun f => ws.flatMap (fun w => [w,w*dec6 a]) ++ ws.flatMap f)
    funext w
    exact congrArg (fun z => [w * dec6 b,z])
      (show w * dec6 a * dec6 b = w * dec6 b * dec6 a by ring)

theorem sample_push (t : Col) (x a : Elem) (n : Nat) (b : List Bool) :
    dec6 (sample (push t a) x n b) =
      dec6 (sample t x n (false::b)) + dec6 (sample t x n (true::b)) * dec6 a := by
  unfold sample
  generalize DenseMobius.order n = vs
  induction vs with
  | nil =>
    change dec6 Ext.zero = dec6 Ext.zero + dec6 Ext.zero * dec6 a
    rw [model_zero,zero_mul,add_zero]
  | cons v vs ih =>
    have step : dec6 (DenseMobius.coeff (push t a) (b ++ v)) =
        dec6 (DenseMobius.coeff t (false :: (b ++ v))) + dec6 (DenseMobius.coeff t (true :: (b ++ v))) * dec6 a := by
      rw [push,← DenseMobius.commute,DenseMobius.foldCoeff,model_add,model_mul]
    unfold Ext.horner at ih ⊢
    simp only [List.map_cons,List.foldr_cons,model_add,model_mul,step,ih,List.cons_append]
    ring

theorem dot_pair (t : Col) (x a : Elem) (n : Nat) (bs : List (List Bool)) (ws : List L) :
    Reduction.dot (((bs.flatMap fun u => [false::u,true::u]).map
      (sample t x n)).map dec6) (ws.flatMap fun w => [w,w*dec6 a]) =
    Reduction.dot ((bs.map (sample (push t a) x n)).map dec6) ws := by
  induction bs generalizing ws with
  | nil => simp [Reduction.dot]
  | cons b bs ih =>
    cases ws with
    | nil => simp [Reduction.dot]
    | cons w ws =>
      specialize ih ws
      unfold Reduction.dot at ih ⊢
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
        List.zip_cons_cons,List.sum_cons,ih,sample_push]
      ring

theorem tensor_apply (t : Col) (as : List Elem) (x : Elem) (n : Nat) :
    Reduction.dot ((values t as.length n x).map dec6) ((DenseWhir.tensor as).map dec6) =
      interp (dec6 ∘ as.foldl push t) (DenseQuadratic.powers x n) := by
  induction as generalizing t with
  | nil =>
    change Reduction.dot [dec6 (Ext.horner (DenseMobius.vector t n) x)] [dec6 Ext.one] =
      interp (dec6 ∘ t) (DenseQuadratic.powers x n)
    rw [DenseMobius.eval,model_one]
    simp [Reduction.dot]
  | cons a as ih =>
    rw [List.length_cons,tensor_order,List.foldl_cons]
    exact (dot_pair t x a n (DenseMobius.order as.length) ((DenseWhir.tensor as).map dec6)).trans
      (ih (push t a))

theorem pushed (t : Col) (as : List Elem) :
    dec6 ∘ as.foldl push t = restrict (dec6 ∘ t) as := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons,ih,push,DenseParabola.folded]
    rfl

theorem first_leaf (t : Col) (a : Elem) (j : Nat) :
    DenseStripes.leaf t a j = leaves DenseStripes.internal (push t a) 18 j := by
  have addr : address DenseStripes.internal j = DenseStripes.inverse j := by
    change j % 262144 * 4 + DenseBitPlane.rev 2 (j / 262144) = _
    simp only [DenseStripes.inverse,DenseBitPlane.rev,DenseWhir.revBits]
  unfold DenseStripes.leaf leaves
  rw [addr]
  let x := DenseWhir.power DenseStripes.internal (DenseStripes.inverse j)
  change DensePackets.pack
      ((DenseMobius.order 5).map (DenseStripes.sample t a (DenseStripes.inverse j))) =
    DensePackets.pack ((DenseMobius.order 5).map (sample (push t a) x 18))
  simp only [DensePackets.pack,List.flatMap_map]
  apply congrArg (fun f : List Bool → Words => (DenseMobius.order 5).flatMap f)
  funext lo
  have left : Host.good (DenseStripes.sample t a (DenseStripes.inverse j) lo) := Ext.horner_valid _ _
  have right : Host.good (sample (push t a) x 18 lo) := Ext.horner_valid _ _
  change Ext.toList (DenseStripes.sample t a (DenseStripes.inverse j) lo) =
    Ext.toList (sample (push t a) x 18 lo)
  apply beq_iff_eq.mp
  apply (DenseCubic.eq_iff left right).mpr
  unfold DenseStripes.sample sample
  apply DenseMobius.eq_horner
  simp only [DenseStripes.stripe,List.map_map,Function.comp_def,DenseMobius.commute,push]

theorem first_cap (t : Col) (d : Seed) :
    DenseHandoff.cap t d = cap DenseStripes.internal (push t (gamma d)) 18 := by
  have eq : DenseStripes.leaf t (gamma d) =
      leaves DenseStripes.internal (push t (gamma d)) 18 := funext (first_leaf t (gamma d))
  rw [DenseHandoff.cap,DenseBranches.make,eq]
  rfl

def Layout (r : Round) := r.foldBits = 19 ∧ r.folds ≠ 1 ∧ r.cosetBits ≤ r.width ∧
  r.oodBits ≤ 16 ∧ r.queryBits ≤ 32

theorem opening {r : Round} (lay : Layout r) (t : Col) (gs as : List Elem)
    (len : as.length = r.folds) (n : Nat) {q : Query} (tree : q.tree = DenseWhir.tree r q.index)
    (small : q.index < 2^r.width) :
    DenseShift.err (dec6 ∘ as.foldl push t) n (DenseWhir.power r q.index)
      (DenseShift.opened r gs as q (leaves r t n q.tree)) = 0 := by
  have width : (values t r.folds n (DenseWhir.power r q.index)).length = 2^r.folds := by
    rw [values,List.length_map,DenseMobius.size]
  rw [DenseShift.err,DenseShift.opened,ite_eq_right lay.2.1,leaves,tree,unshuffle lay.2.2.1 small,
    Reduction.inner,DensePackets.group _ _ width,← len,tensor_apply,sub_self]

end

def outside (t : Col) (n : Nat) (raw : Words) :=
  Ext.toList (Ext.horner (DenseMobius.vector t n) (DenseWhir.field raw))

def affine (t : Col) :=
  DensePackets.pack [Ext.add (t [false]) Ext.zero, Ext.sub (t [true]) (t [false])]

theorem affine_guard (t : Col) : DenseGkr.fields (affine t) 12 = true := by
  have len : (affine t).length = 12 := by rw [affine,DensePackets.length]; rfl
  rw [DenseGkr.fields,len,beq_self_eq_true,Bool.true_and]
  simp only [affine,DensePackets.pack,List.flatMap_cons,List.flatMap_nil,List.all_append,
    List.all_nil,DenseParabola.limbs _ (Ext.add_valid _ _),
    DenseParabola.limbs _ (Ext.sub_valid _ _),Bool.and_self]

noncomputable section

theorem affine_eval (t : Col) : reported (affine t) = reference (dec6 ∘ t) := by
  rw [reported,affine,DensePackets.decoded _ 0 (by simp),DensePackets.decoded _ 1 (by simp)]
  simp only [List.getElem_cons_zero,List.getElem_cons_succ,model_add,model_zero,add_zero,
    DenseChildren.model_sub,reference,Function.comp_apply]

theorem final_guard {t : Col} {f : Fold} (ok : Correct t f) {z : Elem} (single : f.z = [z]) :
    Ext.equal (DenseWhir.expected z f.scale f.entries (Ext.group 2 (affine t))) f.claim = true := by
  have valid (xs : List DenseWhir.Term) (x : Elem) (good : Host.good x) :
      Host.good (xs.foldl (fun a h => Ext.add a
        (Ext.mul (Ext.horner (Ext.group 2 (affine t)) h.base) h.coeff)) x) := by
    induction xs generalizing x with
    | nil => exact good
    | cons h hs ih => exact ih _ (Ext.add_valid _ _)
  unfold DenseWhir.expected
  rw [DenseCubic.eq_iff (valid f.entries _ (Ext.mul_valid _ _)) ok.1,ok.2,
    DenseTerminal.all_terms (affine_eval t),model_mul,← DenseTerminal.evaluation,
    affine_eval,DenseTerminal.base,truth,single]
  rfl

/-! ## A generated block, with arbitrary future streams -/

variable {t : Col} {f g z : Fold} {ps : List Policy} {o : DenseSequence.Output}
  {r : Round} {as : List Elem} {p : Receipt}

/-- All four streams, the clock, and the exact work occurrence. -/
structure Paid (t : Col) (a : Policy) (f g : Fold) (n : Nat) (d : Seed) : Prop where
  offered : winner f (packet t f) a = some (n,d)
  correct : Correct t f
  live : 0 < f.z.length
  pos : f.s.c.pos < 2^32
  guards : (packet t f).length = 18 ∧ (packet t f).all canonical = true ∧
    Ext.equal f.claim (DenseWhir.endpoints (packet t f)) = true
  generated : DenseQuadratic.delta (dec6 ∘ t) f (f.z.headD Ext.zero) f.z.tail (packet t f) = 0
  digest : d = Statement.workSeed (Blake.hashes.chain f.s.seed (packet t f)) (low n) (high n)
  passes : HashRead.passes (d 0) 19 = true
  tape : f.s.c.tape = packet t f ++ low n :: high n :: g.s.c.tape
  calls : f.s.c.calls = DenseWhir.record f.s.c.pos f.claim ++ g.s.c.calls
  actions : f.s.c.actions =
    GkrDigestSteps.commit f.s.c.prior (f.s.seed.get,packet t f) ++ g.s.c.actions
  reads : f.s.c.reads =
    DenseInsertion.reads (Blake.hashes.chain f.s.seed (packet t f)) (low n) (high n) 19 ++
      g.s.c.reads
  work : g.s.history =
    ⟨List.ofFn (Blake.hashes.chain f.s.seed (packet t f)),low n,high n,19⟩ :: f.s.history
  clock : g.s.c.pos = f.s.c.pos + 20 ∧ g.s.c.prior = f.s.c.prior + 2
  challenge : g.s.seed = d
  consumed : ∀ us, DenseWhir.foldOne 19 (f,us) = some (g,us ++ [gamma d])
  preserved : Correct (push t (gamma d)) g

theorem paid {a : Policy} {n : Nat} {d : Seed} (ok : Correct t f)
    (lt : 0 < f.z.length) (pos : f.s.c.pos < 2^32)
    (win : winner f (packet t f) a = some (n,d)) (c : Cursor) :
    Paid t a (attach f (packet t f) n c) (relay (arrive f (packet t f) n) c) n d := by
  obtain ⟨key,pass⟩ := DenseContinuation.determined win
  have zero : DenseQuadratic.delta (dec6 ∘ t) f (f.z.headD Ext.zero) f.z.tail (packet t f) = 0 := by
    rw [DenseQuadratic.delta,packet,DenseParabola.generated,sub_self]
  exact ⟨win,ok,lt,pos,DenseContinuation.guards ok lt,zero,key.symm,pass,
    rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,key,DenseContinuation.step ok lt pos win c,
    DenseContinuation.preserves (f := f) (t := t) lt win⟩

inductive Block : Col → Fold → List Policy → Fold → List Elem → Prop where
  | nil (t : Col) (f : Fold) : Block t f [] f []
  | cons {t : Col} {f g z : Fold} {a : Policy} {n : Nat} {d : Seed}
      {ps : List Policy} {as : List Elem} :
      Paid t a f g n d → Block (push t (gamma d)) g ps z as →
      Block t f (a::ps) z (gamma d::as)

theorem block (ok : Correct t f) (room : ps.length ≤ f.z.length)
    (bound : f.s.c.pos+20*ps.length ≤ 2^32) (exec : DenseSequence.generate f t ps = some o) :
    Block t (relay f o.front) ps o.last o.alphas := by
  induction ps generalizing t f o with
  | nil =>
    simp only [DenseSequence.generate,Option.some.injEq] at exec
    subst o
    exact .nil _ _
  | cons a ps ih =>
    simp only [DenseSequence.generate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at exec
    obtain ⟨⟨n,d⟩,win,y,tail,rfl⟩ := exec
    simp only [List.length_cons] at room bound
    have lt : 0 < f.z.length := by omega
    have pos : f.s.c.pos < 2^32 := by omega
    have more : ps.length ≤ (arrive f (packet t f) n).z.length := by
      change ps.length ≤ f.z.tail.length
      rw [List.length_tail]
      omega
    have next : (arrive f (packet t f) n).s.c.pos + 20*ps.length ≤ 2^32 := by
      change f.s.c.pos + 18 + 2 + 20*ps.length ≤ 2^32
      omega
    exact .cons (paid ok lt pos win y.front)
      (ih (DenseContinuation.preserves (f := f) (t := t) lt win) more next tail)

/-- No new work return is chosen when the future streams are installed. -/
theorem resuffix (exec : DenseSequence.generate f t ps = some o) (c : Cursor) :
    ∃ front, DenseSequence.generate (relay f c) t ps =
      some ⟨front,relay o.last c,o.column,o.alphas⟩ := by
  induction ps generalizing f t o with
  | nil =>
    simp only [DenseSequence.generate,Option.some.injEq] at exec
    subst o
    exact ⟨(relay f c).s.c,rfl⟩
  | cons a ps ih =>
    simp only [DenseSequence.generate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at exec
    obtain ⟨⟨n,d⟩,win,y,tail,rfl⟩ := exec
    obtain ⟨front,later⟩ := ih tail
    refine ⟨(attach f (packet t f) n front).s.c,?_⟩
    simp only [DenseSequence.generate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    exact ⟨(n,d),win,⟨front,relay y.last c,y.column,y.alphas⟩,later,rfl⟩

/-- Keep the complete result of each attempted worker call, even when
the projection to the next fold returns none. -/
def attempts (f : Fold) (t : Col) : List Policy → List DenseDriver.Result
  | [] => []
  | a::rest =>
    let xs := packet t f
    let u := (DenseContest.search (DenseContinuation.work f xs) a concrete).value
    u :: match DenseHarvest.answer u with
      | none => []
      | some (n,d) => attempts (arrive f xs n) (push t (gamma d)) rest

theorem stopped {a : Policy} (stop : winner f (packet t f) a = none) (rest : List Policy) :
    DenseSequence.generate f t (a::rest) = none ∧
    attempts f t (a::rest) =
      [(DenseContest.search (DenseContinuation.work f (packet t f)) a concrete).value] := by
  unfold winner at stop
  constructor <;> simp only [DenseSequence.generate,winner,attempts,stop,Bind.bind,Option.bind_none]

theorem attempts_complete (exec : DenseSequence.generate f t ps = some o) :
    (attempts f t ps).length = ps.length ∧
    (attempts f t ps).filterMap (fun u => (DenseHarvest.answer u).map (fun w => gamma w.2)) =
      o.alphas := by
  induction ps generalizing f t o with
  | nil =>
    simp only [DenseSequence.generate,Option.some.injEq] at exec
    subst o
    exact ⟨rfl,rfl⟩
  | cons a ps ih =>
    simp only [DenseSequence.generate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at exec
    obtain ⟨⟨n,d⟩,win,y,tail,rfl⟩ := exec
    unfold winner at win
    obtain ⟨len,eq⟩ := ih tail
    simp only [attempts,win,List.length_cons,len,List.filterMap_cons,Option.map_some,eq,and_self]

/-! ## Update receipts, word counts and propagation -/

attribute [local irreducible] DenseWhir.commit DenseWhir.gate DenseWhir.fresh
attribute [local irreducible] DenseWhir.opens DenseWhir.foldOne DenseWhir.authenticate
attribute [local irreducible] DenseParabola.message DenseParabola.fold DenseSequence.generate

def span (r : Round) := DensePaths.length r * r.queries + 8*((r.width-4)*r.queries)

theorem path_limit (r : Round) (qs : List Query) (st : List Nat) :
    (DenseTapeCut.plan r qs st).1 ≤ (r.width-4)*qs.length := by
  induction qs generalizing st with
  | nil => simp [DenseTapeCut.plan]
  | cons q qs ih =>
    let a := DensePathWidth.width r q.tree (qs.head?.map Query.tree) st
    have bound : a.1 ≤ r.width-4 := by
      dsimp only [a,DensePathWidth.width]
      split
      · exact Nat.zero_le _
      unfold DensePathWidth.path
      split
      · exact DenseHeightPlan.path_bound ..
      · exact Nat.le_refl _
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ (r.width-4)]
    exact Nat.add_le_add bound (ih a.2)

theorem payload_limit (r : Round) (raw : Words) :
    DenseTapeCut.count r (DenseWhir.ordered r raw) [] ≤ span r := by
  have len := (DenseWhir.order_preserved r raw).length_eq
  rw [List.length_map,List.length_range] at len
  have h := path_limit r (DenseWhir.ordered r raw) []
  rw [len] at h
  rw [DenseTapeCut.count,len,span]
  omega

theorem added (h : DenseWireShift.Recorded r f g as p) :
    g.entries.length = f.entries.length + (r.queries+1) := by
  obtain ⟨hs,hist,acc⟩ := DenseNextCommit.accumulate
    (c := DenseShift.context r f as p.d) rfl h.read
  have len : hs.length = r.queries :=
    (DensePaths.occurrence (c := DenseShift.context r f as p.d) (raw := p.raw) hist).2.1
  let c := DenseShift.context r f as p.d
  let step := DenseNextCommit.addHit c.r c.gamma c.alphas c.monomials c.weights
  have count (xs : DenseTapeCut.Items) (a : DenseNextCommit.Acc) :
      (xs.foldl step a).2.length = a.2.length + xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      change a.2.length + 1 + xs.length = _
      omega
  have k := count (DenseTapeCut.observed hs)
    ((DenseShift.start f p.outside p.data p.d p.y).correction,
      (DenseShift.start f p.outside p.data p.d p.y).entries)
  unfold step c at k
  rw [acc,DenseTapeCut.observed,List.length_map,len] at k
  rw [h.result]
  change p.last.entries.length = _
  change p.last.entries.length = f.entries.length + 1 + r.queries at k
  omega

theorem update_clock (h : DenseWireShift.Recorded r f g as p) :
    g.s.c.pos ≤ f.s.c.pos + 138 + span r ∧ g.s.c.prior = f.s.c.prior + 4 + r.blocks ∧
    g.z = f.z ∧ g.entries.length = f.entries.length + (r.queries+1) := by
  have idx : DenseFrameIndex.Index f.s f.s.history.length f.s.c.pos f.s.c.prior := ⟨rfl,rfl,rfl⟩
  have endIdx := DenseFrameIndex.gate (DenseFrameIndex.commit
    (DenseFrameIndex.gate (DenseFrameIndex.commit idx h.header) h.outside) h.value) h.query
  obtain ⟨len,_,pos,_⟩ := DenseWireShift.bytes h
  have bound := payload_limit r p.raw
  rw [endIdx.2.1,len] at pos
  refine ⟨by omega,?_,by rw [h.result]; rfl,added h⟩
  rw [h.result]
  change p.last.stack.c.prior = _
  rw [(DenseTapeCut.track h.history).2.1]
  change p.y.c.prior = _
  rw [h.draw.next.2.2.1,endIdx.2.2]
  omega

def ExactData (r : Round) (t : Col) (f : Fold) (as : List Elem) (p : Receipt) :=
  p.data = outside (as.foldl push t) f.z.length p.outside ∧
    ∀ j ∈ p.hits, j.data = leaves r t f.z.length j.q.tree

theorem update_zero (lay : Layout r) (len : as.length = r.folds)
    (ok : Correct (as.foldl push t) f) (h : DenseWireShift.Recorded r f g as p)
    (data : ExactData r t f as p) :
    DenseWireShift.received (dec6 ∘ as.foldl push t) r f as p = 0 ∧
      Correct (as.foldl push t) g := by
  let u := dec6 ∘ as.foldl push t
  have slope : DenseWireShift.slope u f p.outside p.data = 0 := by
    rw [DenseWireShift.slope,DenseShift.err,data.1,outside,DenseBalance.back,DenseMobius.eval]
    exact sub_self _
  have base : gap u f = 0 := sub_eq_zero.mpr ok.2
  have terms : DenseQueryError.terms (DenseWireShift.errorAt u r f as)
      (DenseTapeCut.observed p.hits) = 0 := by
    unfold DenseQueryError.terms DenseTapeCut.observed
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨item,mem,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have info := (DensePaths.occurrence (c := DenseShift.context r f as p.d)
      (raw := p.raw) h.history).2.2.2 j hj
    have small : j.q.index < 2^r.width := by
      rw [info.2.1]
      exact Nat.mod_lt _ (by positivity)
    have err : DenseWireShift.errorAt u r f as (j.q,j.data) = 0 := by
      rw [data.2 j hj]
      exact opening lay t f.gamma as len f.z.length info.2.2 small
    rw [err,map_zero,zero_mul]
  have zero : DenseWireShift.received u r f as p = 0 := by
    rw [DenseWireShift.round_trip h,DenseQueryError.poly,base,slope,terms]
    simp only [map_zero,zero_mul,add_zero]
  have next := DenseWireShift.evaluate h u
  rw [zero,eval_zero] at next
  exact ⟨zero,by rw [h.result]; exact Ext.add_valid _ _,sub_eq_zero.mp next.symm⟩

/-! ## Appending the independently generated continuation to an update

The end cursor is not supplied to a work policy. Extension must preserve
saved siblings, duplicates and *all* guard checks on the older prefix.
-/

def join (c d : Cursor) : Cursor :=
  ⟨c.pos,c.tape ++ d.tape,c.calls ++ d.calls,c.prior,
    c.reads ++ d.reads,c.actions ++ d.actions⟩

def extra (s : State) (d : Cursor) := {s with c := join s.c d}
def stack (s : Stack) (d : Cursor) := {s with c := join s.c d}
def window (w : Window) (d : Cursor) := {w with stack := stack w.stack d}

theorem drop_join {xs : Words} {k : Nat} (fit : k ≤ xs.length) (ys : Words) :
    (xs ++ ys).drop k = xs.drop k ++ ys := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at fit
    | cons x xs =>
      exact ih (xs := xs) (Nat.le_of_succ_le_succ fit)

theorem skip_join (c d : Cursor) {k : Nat} (fit : k ≤ c.tape.length) :
    (join c d).skip k = join (c.skip k) d := by
  simp only [Cursor.skip,join,drop_join fit]

theorem prefix_size {xs ys : Words} {k : Nat} (h : xs.take k = ys) (e : ys.length = k) :
    k ≤ xs.length := by
  rw [← h,List.length_take] at e
  omega

theorem commit_join {s u : State} {xs : Words} {k : Nat} {b : Bool}
    (h : DenseWhir.commit s k b = some (xs,u)) (d : Cursor) :
    DenseWhir.commit (extra s d) k b = some (xs,extra u d) := by
  obtain ⟨slice,len,_⟩ := DenseWhir.commit_words h
  have room := prefix_size slice.symm len
  simp only [DenseWhir.commit,guard,Bind.bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨w,good,c,read,last⟩ := h
  have extend {x y : Cursor} {seed : Seed} {ws rd : Words} {n : Nat}
      (hxy : x.absorb seed ws rd n = some y) :
      (join x d).absorb seed ws rd n = some (join y d) := by
    simp only [Cursor.absorb] at hxy
    split at hxy <;> try contradiction
    rename_i ok
    have act := prefix_size (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1) rfl
    have raw := prefix_size (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2) rfl
    cases hxy
    simp only [Cursor.absorb,join,List.take_append_of_le_length act,
      List.take_append_of_le_length raw,drop_join act,drop_join raw]
    rw [ite_eq_left ok]
  have absorb := extend read
  have size : k ≤ c.tape.length := by
    rw [(DenseGkr.absorb_width read).2.1]
    exact room
  cases last
  have take : (extra s d).c.tape.take k = s.c.tape.take k :=
    List.take_append_of_le_length room
  simp only [DenseWhir.commit,take,guard,Bind.bind,pure,Option.bind_eq_some_iff]
  exact ⟨w,good,join c d,absorb,by rw [skip_join c d size]; rfl⟩

theorem gate_join {s u : State} {xs : Words} {bits n : Nat}
    (h : DenseWhir.gate s bits n = some (xs,u)) (d : Cursor) :
    DenseWhir.gate (extra s d) bits n = some (xs,extra u d) := by
  unfold DenseWhir.gate at h ⊢
  split at h <;> try contradiction
  rename_i lo hi tail tape
  simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨w,pass,v,read,last⟩ := h
  have check := read
  split at read <;> try contradiction
  rename_i ok
  have room := prefix_size (beq_iff_eq.mp ok) rfl
  have extended : (extra s d).c.tape = lo :: hi :: (tail ++ d.tape) := by
    simp only [extra,join,tape,List.cons_append]
  cases last
  rw [extended]
  simp only [extra,join,guard,pure,Bind.bind,Option.bind_eq_some_iff,
    List.take_append_of_le_length room,drop_join room]
  refine ⟨w,pass,v,check,?_⟩
  simp [Cursor.skip,tape]

theorem fresh_join {x y : State} {a : Elem}
    (h : DenseWhir.fresh x = some (a,y)) (d : Cursor) :
    DenseWhir.fresh (extra x d) = some (a,extra y d) := by
  have draw := DenseShift.fresh_at h
  have act := prefix_size draw.actions (by simp [DenseShift.key])
  have rd := prefix_size draw.reads (by simp [VerifierReads.raw,List.range_succ])
  simp only [DenseWhir.fresh,guard,Bind.bind,pure,Option.bind_eq_some_iff] at h ⊢
  obtain ⟨w,test,last⟩ := h
  refine ⟨w,?_,?_⟩
  · simp only [extra,join,List.take_append_of_le_length act,List.take_append_of_le_length rd]
    exact test
  · cases last
    simp only [extra,join,drop_join act,drop_join rd]

theorem read_join {s u : Stack} {v : Words} {m : Bool} {l i : Nat}
    (h : DensePaths.read m l i s = some (v,u)) (d : Cursor) :
    DensePaths.read m l i (stack s d) = some (v,stack u d) := by
  have same : DensePaths.reuse m l i (stack s d) = DensePaths.reuse m l i s := rfl
  unfold DensePaths.read at h ⊢
  rw [same]
  split at h
  · rename_i yes
    rw [ite_eq_left yes]
    cases e : s.saved with
    | nil => simp [e] at h
    | cons a as =>
      simp only [e,pure] at h
      cases h
      simp only [stack,e]
      rfl
  · rename_i no
    rw [ite_eq_right no]
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨w,check,last⟩ := h
    split at check <;> try contradiction
    rename_i valid
    have len := beq_iff_eq.mp valid
    rw [List.length_take] at len
    have room : 8 ≤ s.c.tape.length := by omega
    cases last
    simp only [stack,join,List.take_append_of_le_length room,valid,
      Cursor.skip,drop_join room]
    rfl

theorem path_join {s u : Stack} {xs v : Words} {m : Bool} {near : Option Nat} {n l i : Nat}
    (h : DenseWhir.path xs m near n l i v s = some u) (d : Cursor) :
    DenseWhir.path xs m near n l i v (stack s d) = some (stack u d) := by
  induction n generalizing s l i v with
  | zero =>
    rw [DenseWhir.path] at h ⊢
    split at h <;> try contradiction
    rename_i yes
    cases h
    rw [ite_eq_left yes]
  | succ n ih =>
    rw [DensePaths.recurse] at h ⊢
    split at h
    · rename_i yes
      cases h
      rw [ite_eq_left yes]
      rfl
    · rename_i no
      rw [ite_eq_right no]
      obtain ⟨⟨w,y⟩,one,tail⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨(w,stack y d),read_join one d,ih tail⟩

theorem auth_join {s u : Stack} {xs v : Words} {near : Option Nat} {i : Nat}
    (h : DenseWhir.authenticate r xs i near s = some (v,u)) (d : Cursor) :
    DenseWhir.authenticate r xs i near (stack s d) = some (v,stack u d) := by
  let n := DensePaths.length r
  have room : n ≤ s.c.tape.length :=
    (Nat.le_add_right _ _).trans (DensePathWidth.authenticated h).2.2.2
  have take : (stack s d).c.tape.take n = s.c.tape.take n :=
    List.take_append_of_le_length room
  have skip : (stack s d).c.skip n = join (s.c.skip n) d := skip_join s.c d room
  have saved : (stack s d).saved = s.saved := rfl
  have dup : (stack s d).duplicate = s.duplicate := rfl
  unfold n DensePaths.length at take skip
  simp only [DenseWhir.authenticate,guard,Bind.bind,pure,Option.bind_eq_some_iff,
    take,skip,saved,dup] at h ⊢
  obtain ⟨w,check,rest⟩ := h
  refine ⟨w,check,?_⟩
  rw [← show DensePaths.length r = (if r.folds = 1 then 64 else 6*2^r.folds) from rfl] at rest ⊢
  cases e : s.duplicate <;> simp only [e,Option.bind_eq_some_iff] at rest ⊢
  case' some z =>
    obtain ⟨k,test,rest⟩ := rest
    refine ⟨k,test,?_⟩
  all_goals
    split at rest
    · rename_i yes
      cases rest
      rw [ite_eq_left yes]
      rfl
    · rename_i no
      rw [ite_eq_right no]
      obtain ⟨b,step,last⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨label,ending⟩ := Prod.mk.inj (Option.some.inj last)
      subst v
      subst u
      exact Option.bind_eq_some_iff.mpr ⟨stack b d,path_join step d,rfl⟩

theorem opens_join {ctx : Context} {qs : List Query} {a b : Window}
    (mode : ctx.finalCoeffs = none) (h : DenseWhir.opens ctx qs a = some b) (d : Cursor) :
    DenseWhir.opens ctx qs (window a d) = some (window b d) := by
  induction qs generalizing a with
  | nil =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨w,check,last⟩ := h
    cases last
    exact ⟨w,check,rfl⟩
  | cons q qs ih =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff,mode] at h ⊢
    obtain ⟨⟨data,u⟩,read,w,found,_,eq,rest⟩ := h
    cases eq
    exact ⟨(data,stack u d),auth_join read d,w,found,_,rfl,ih rest⟩

theorem update_join (h : DenseWireShift.Recorded r f g as p) (d : Cursor) :
    DenseWhir.update r (relay f (join f.s.c d)) as = some (relay g (join g.s.c d)) := by
  have opens := opens_join (ctx := DenseShift.context r f as p.d) rfl h.read d
  rw [h.result]
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff]
  exact ⟨(p.cap,extra p.u d),commit_join h.header d,
    (p.outside,extra p.v d),gate_join h.outside d,
    (p.data,extra p.s d),commit_join h.value d,
    (p.raw,extra p.x d),gate_join h.query d,
    (p.d,extra p.y d),fresh_join h.fresh d,window p.last d,opens,rfl⟩

end

/-! ## Forward construction

Only the worker policies are supplied. The current ordinal selects a
policy, never a digest. The four auxiliary streams at a boundary are
built from the actual returns. They contain no later fold data.
-/

abbrev Policies := Nat → Policy
def policies (P : Policies) (f : Fold) (r : Round) :=
  (List.range r.folds).map (fun i => P (f.s.history.length + i))

theorem policy_count (P : Policies) (f : Fold) (r : Round) :
    (policies P f r).length = r.folds := by simp [policies]

def part (r : Round) (ls : Leaves) (i : Nat) (near : Option Nat) (st : List Nat) :=
  let path := DenseSupply.levels ls (r.width-4) 0 i
  let b : DenseLeaf.Branch := ⟨ls i,path⟩
  if r.queries ≥ 32 then DensePruning.leaf i near b st else (b.data ++ path.flatten,st)

def payload (r : Round) (ls : Leaves) : List Query → List Nat → Words
  | [],_ => []
  | q::qs,st =>
    let j := part r ls q.tree (qs.head?.map Query.tree) st
    j.1 ++ payload r ls qs j.2

theorem full_width (ls : Leaves) (n l i : Nat) :
    (DenseSupply.levels ls n l i).flatten.length = 8*n := by
  induction n generalizing l i with
  | zero => rfl
  | succ n ih =>
    rw [DenseSupply.levels,List.flatten_cons,List.length_append,DensePaths.size,ih]
    omega

theorem part_width (r : Round) (ls : Leaves) (i : Nat) (near : Option Nat) (st : List Nat) :
    let a := DensePathWidth.width r i near st
    let b := part r ls i near st
    ∃ path, b.1 = ls i ++ path ∧ path.length = 8*a.1 ∧ b.2 = a.2 := by
  by_cases multi : r.queries ≥ 32
  · simp only [part,DensePathWidth.width,DensePathWidth.path,multi,decide_true,Bool.true_and,
      ↓reduceIte,DensePruning.leaf]
    split
    · exact ⟨[],(List.append_nil _).symm,rfl,rfl⟩
    · obtain ⟨num,good⟩ := DenseSupply.dimensions ls (r.width-4) 0 i
      have h := DenseHeightPlan.select (near := near) (l := 0) (i := i) (st := st) good
      exact ⟨_,rfl,by simpa only [num] using h⟩
  · simp only [part,DensePathWidth.width,DensePathWidth.path,multi,decide_false,Bool.false_and,
      Bool.false_eq_true,↓reduceIte]
    exact ⟨_,rfl,full_width ..,True.intro⟩

/-- The exact data projection of the transmitted path stream. No
distinctness premise on the query indices or leaf contents is needed. -/
theorem payload_items {r : Round} (lay : Layout r) (t : Col) (n : Nat)
    (qs : List Query) (st : List Nat) :
    DenseTapeCut.items r qs st (payload r (leaves r t n) qs st) =
      qs.map (fun q => (q,leaves r t n q.tree)) := by
  induction qs generalizing st with
  | nil => rfl
  | cons q qs ih =>
    let ls := leaves r t n
    let a := DensePathWidth.width r q.tree (qs.head?.map Query.tree) st
    obtain ⟨path,head,size,rest⟩ := part_width r ls q.tree (qs.head?.map Query.tree) st
    have width : (ls q.tree).length = DensePaths.length r := by
      rw [DensePaths.length,ite_eq_right lay.2.1]
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (leaf_guard r t n q.tree)).1
    have take (suffix : Words) : (ls q.tree ++ path ++ suffix).take (DensePaths.length r) =
        ls q.tree := by rw [List.append_assoc,← width,List.take_left]
    have drop (suffix : Words) : (ls q.tree ++ path ++ suffix).drop (DensePaths.length r + 8*a.1) =
        suffix := by
      have len : (ls q.tree ++ path).length = DensePaths.length r + 8*a.1 := by
        rw [List.length_append,width,size]
      rw [← len,List.drop_left]
    change DenseTapeCut.items r (q::qs) st (payload r ls (q::qs) st) = _
    simp only [payload,head,rest,DenseTapeCut.items,List.map_cons]
    rw [take,drop]
    exact congrArg (List.cons (q,ls q.tree)) (ih a.2)

def treeFor (t : Col) (n : Nat) : List Round → Words
  | [] => []
  | r::_ => cap r t (n-r.folds)

def queryReads (r : Round) (key d : Seed) (i : Nat) (raw : Words) :=
  [0] ++ List.ofFn key ++ [low i,high i,BitVec.ofNat 32 r.queryBits] ++ List.ofFn d ++
    VerifierReads.raw r.blocks raw

structure Dispatch where
  attempts : List DenseDriver.Result
  cursor : Option Cursor

def queries (P : Policies) (r : Round) (ls : Leaves) (key : Seed) (ord prior : Nat)
    (pre log act : Words) : Dispatch :=
  let search := (DenseContest.search ⟨key,r.queryBits⟩ (P ord) concrete).value
  match DenseHarvest.answer search with
  | none => ⟨[search],none⟩
  | some (i,d) =>
    let draw := Gkr.draw Blake.hashes d r.blocks
    let raw := draw.1
    let visits := DenseWhir.ordered r raw
    let next := Blake.hashes.hash (List.ofFn draw.2)
    let tail := if r.oodBits = 0 then [] else VerifierReads.raw 1 (List.ofFn next)
    let extraAct := if r.oodBits = 0 then [] else
      DenseUnpack.action (prior+1+r.blocks) draw.2 next
    let tape := pre ++ (low i :: high i :: payload r ls visits [])
    let reads := log ++ queryReads r key d i raw ++ tail
    ⟨[search],some ⟨0,tape,[],0,reads,act ++ extraAct⟩⟩

def dispatch (P : Policies) (t : Col) (r : Round) (rs : List Round)
    (o : DenseSequence.Output) : Dispatch :=
  let f := o.last
  let n := f.z.length
  let ls := leaves r t n
  let a := f.s.c.prior
  let i := f.s.history.length
  if r.oodBits = 0 then
    let xs := affine o.column
    queries P r ls (Blake.hashes.chain f.s.seed xs) i a xs []
      (GkrDigestSteps.commit a (f.s.seed.get,xs))
  else
    let cs := treeFor o.column n rs
    let key := Blake.hashes.chain f.s.seed cs
    let task := (DenseJournal.search ⟨key,r.oodBits⟩ concrete).value
    match DenseHarvest.answer task with
    | none => ⟨[task],none⟩
    | some (k,d) =>
      let xs := outside o.column n (List.ofFn d)
      let start := cs ++ [low k,high k] ++ xs
      let reads := DenseInsertion.reads key (low k) (high k) r.oodBits
      let acts := GkrDigestSteps.commit a (f.s.seed.get,cs) ++
        GkrDigestSteps.commit (a+2) (d.get,xs)
      let q := queries P r ls (Blake.hashes.chain d xs) (i+1) (a+2) start reads acts
      ⟨task::q.attempts,q.cursor⟩

def drained (c : Cursor) :=
  c.tape.isEmpty && c.calls.isEmpty && c.reads.isEmpty && c.actions.isEmpty

/-- The stand-alone boundary consumes the physical stream and checks
for trailing material. There is no comparison with the reference data. -/
def shift (r : Round) (f : Fold) (as : List Elem) : Option Fold := do
  let (cs,a) ← DenseWhir.commit f.s 128 false
  let (out,b) ← DenseWhir.gate a r.oodBits 1
  let (xs,s) ← DenseWhir.commit b 6 true
  let (raw,x) ← DenseWhir.gate s r.queryBits r.blocks
  let (d,y) ← DenseWhir.fresh x
  let w ← DenseWhir.opens (DenseShift.context r f as d) (DenseWhir.ordered r raw)
    (DenseShift.start f out xs d y)
  guard (drained w.stack.c)
  return DenseShift.finish f cs y w

/-- Leave the singleton, entry-count and weighted final equation to the
proof. The last query has no outside draw and no fresh correction. -/
def conclude (r : Round) (f : Fold) (as : List Elem) : Option Fold := do
  let (xs,s) ← DenseWhir.commit f.s 12 true
  let (raw,y) ← DenseWhir.gate s r.queryBits r.blocks
  let w ← DenseWhir.opens (DenseTerminal.context r f as xs)
    (DenseWhir.ordered r raw) ⟨{c := y.c},Ext.zero,[]⟩
  guard (drained w.stack.c)
  return {f with s := {y with c := w.stack.c}}

def advance (r : Round) (o : DenseSequence.Output)
    (c : Cursor) : Option Fold :=
  if r.oodBits = 0 then conclude r (relay o.last c) o.alphas
  else shift r (relay o.last c) o.alphas

/-- Retain stopped attempts and all earlier results. There is no retry or
selection of a new population when any stage fails. -/
structure Result where
  workers : List DenseDriver.Result
  done : Option (Fold × Col)

def run (P : Policies) : List Round → Fold → Col → Result
  | [],f,t => ⟨[],some (f,t)⟩
  | r::rs,f,t =>
    let ps := policies P f r
    let tried := attempts f t ps
    match DenseSequence.generate f t ps with
    | none => ⟨tried,none⟩
    | some o =>
      let q := dispatch P t r rs o
      let log := tried ++ q.attempts
      match q.cursor.bind (advance r o) with
      | none => ⟨log,none⟩
      | some g =>
        let rest := run P rs g o.column
        ⟨log ++ rest.workers,rest.done⟩

theorem exits (P : Policies) (r : Round) (rs : List Round) (f : Fold) (t : Col) :
    let ps := policies P f r
    let out := run P (r::rs) f t
    (DenseSequence.generate f t ps = none → out = ⟨attempts f t ps,none⟩) ∧
    ∀ o, DenseSequence.generate f t ps = some o →
      let q := dispatch P t r rs o
      let log := attempts f t ps ++ q.attempts
      (q.cursor.bind (advance r o) = none → out = ⟨log,none⟩) ∧
      ∀ g, q.cursor.bind (advance r o) = some g →
        out = ⟨log ++ (run P rs g o.column).workers,(run P rs g o.column).done⟩ := by
  intro ps out
  constructor
  · intro stop
    change DenseSequence.generate f t (policies P f r) = none at stop
    simp only [out,run,stop,ps]
  intro o ok q log
  change DenseSequence.generate f t (policies P f r) = some o at ok
  constructor
  · intro stop
    change (dispatch P t r rs o).cursor.bind (advance r o) = none at stop
    simp only [out,run,ok,stop,log,ps,q]
  · intro g pass
    change (dispatch P t r rs o).cursor.bind (advance r o) = some g at pass
    simp only [out,run,ok,pass,log,ps,q]

noncomputable section

variable {t : Col} {f g z : Fold} {ps : List Policy} {o : DenseSequence.Output}
  {r : Round} {as : List Elem} {p : Receipt}

theorem ran {P : Policies} {rs : List Round} {y : Fold} {v : Col}
    (ok : (run P (r::rs) f t).done = some (y,v)) :
    ∃ o c g, DenseSequence.generate f t (policies P f r) = some o ∧
      (dispatch P t r rs o).cursor = some c ∧ advance r o c = some g ∧
      (run P rs g o.column).done = some (y,v) := by
  rw [run] at ok
  split at ok <;> try contradiction
  rename_i o gen
  cases next : (dispatch P t r rs o).cursor.bind (advance r o) with
  | none =>
    simp only [next] at ok
    contradiction
  | some g =>
    simp only [next] at ok
    obtain ⟨c,found,step⟩ := Option.bind_eq_some_iff.mp next
    exact ⟨o,c,g,gen,found,step,ok⟩

/-- Count returned worker calls, without collapsing identical digests.
Individual probe issues inside each result are a different count. -/
def launches (r : Round) := r.folds + (if r.oodBits = 0 then 1 else 2)

theorem query_count (P : Policies) (r : Round) (ls : Leaves) (key : Seed) (ord prior : Nat)
    (pre log act : Words) :
    (queries P r ls key ord prior pre log act).attempts.length = 1 := by
  dsimp only [queries]
  cases DenseHarvest.answer (DenseContest.search ⟨key,r.queryBits⟩ (P ord) concrete).value with
  | none => rfl
  | some pair => cases pair; rfl

theorem dispatch_count {P : Policies} {rs : List Round} {c : Cursor}
    (sent : (dispatch P t r rs o).cursor = some c) :
    (dispatch P t r rs o).attempts.length = if r.oodBits = 0 then 1 else 2 := by
  by_cases last : r.oodBits = 0
  · simp only [dispatch,last,↓reduceIte,query_count]
  · simp only [dispatch,last,↓reduceIte] at sent ⊢
    cases h : DenseHarvest.answer
        (DenseJournal.search ⟨Blake.hashes.chain o.last.s.seed
          (treeFor o.column o.last.z.length rs),r.oodBits⟩ concrete).value with
    | none => simp only [h] at sent; contradiction
    | some pair =>
      obtain ⟨k,d⟩ := pair
      simp only [List.length_cons,query_count]

theorem worker_count {P : Policies} {rs : List Round} {y : Fold} {v : Col}
    (ok : (run P rs f t).done = some (y,v)) :
    (run P rs f t).workers.length = (rs.map launches).sum := by
  induction rs generalizing f t with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨o,c,g,gen,sent,stage,tail⟩ := ran ok
    have next : (dispatch P t r rs o).cursor.bind (advance r o) = some g := by
      rw [sent,Option.bind_some,stage]
    have result := ((exits P r rs f t).2 o gen).2 g next
    rw [result]
    simp only [List.length_append,(attempts_complete gen).1,policy_count,dispatch_count sent,
      ih tail,List.map_cons,List.sum_cons,launches]

theorem scheduled_count {P : Policies} {y : Fold} {v : Col}
    (ok : (run P DenseWhir.schedule.tail f t).done = some (y,v)) :
    (run P DenseWhir.schedule.tail f t).workers.length = 31 := by
  rw [worker_count ok]
  decide +kernel

theorem joined {c : Cursor} (h : drained c = true) (d : Cursor) :
    join c d = {d with pos := c.pos,prior := c.prior} := by
  simp only [drained,Bool.and_eq_true,List.isEmpty_iff] at h
  simp only [join,h.1.1.1,h.1.1.2,h.1.2,h.2,List.nil_append]

attribute [local irreducible] DenseWhir.commit DenseWhir.gate DenseWhir.fresh DenseWhir.opens
attribute [local irreducible] DenseWhir.authenticate DenseSequence.generate DenseJournal.search
attribute [local irreducible] DenseParabola.message DenseParabola.fold DenseQueryError.terms

def rawAt (key : Seed) (i blocks : Nat) :=
  (Gkr.draw Blake.hashes (Statement.workSeed key (low i) (high i)) blocks).1

theorem query_tape {P : Policies} {ls : Leaves} {key : Seed} {ord prior : Nat}
    {pre log act : Words} {c : Cursor} (lay : Layout r)
    (sent : (queries P r ls key ord prior pre log act).cursor = some c) :
    ∃ i, c.tape = pre ++ (low i :: high i ::
      payload r ls (DenseWhir.ordered r (rawAt key i r.blocks)) []) := by
  cases h : DenseHarvest.answer
      (DenseContest.search ⟨key,r.queryBits⟩ (P ord) concrete).value with
  | none => simp only [queries,h] at sent; contradiction
  | some pair =>
    obtain ⟨i,d⟩ := pair
    obtain ⟨eq,_⟩ := DenseContest.actual (c := ⟨key,r.queryBits⟩) lay.2.2.2.2 h
    simp only [queries,h] at sent
    cases sent
    subst d
    exact ⟨i,rfl⟩

theorem gate_tape {s u : State} {raw rest : Words} {bits blocks i : Nat} {key : Seed}
    (read : DenseWhir.gate s bits blocks = some (raw,u))
    (start : s.seed = key) (tape : s.c.tape = low i :: high i :: rest) :
    raw = rawAt key i blocks ∧ u.c.tape = rest ∧
      u.seed = (Gkr.draw Blake.hashes (Statement.workSeed key (low i) (high i)) blocks).2 := by
  obtain ⟨l,k,tail,atTape,next,_,_,_,_,draw⟩ := DenseWhir.work_step read
  rw [tape] at atTape
  obtain ⟨rfl,rfl,rfl⟩ := (show low i = l ∧ high i = k ∧ rest = tail by
    simpa only [List.cons.injEq] using atTape)
  rw [start] at draw
  exact ⟨congrArg Prod.fst draw,next,congrArg Prod.snd draw⟩

theorem commit_tape {s u : State} {xs pre rest : Words} {n : Nat} {red : Bool}
    (read : DenseWhir.commit s n red = some (xs,u))
    (tape : s.c.tape = pre ++ rest) (size : pre.length = n) :
    xs = pre ∧ u.seed = Blake.hashes.chain s.seed pre ∧ u.c.tape = rest := by
  obtain ⟨word,_,_,seed,tail,_⟩ := DenseWhir.commit_words read
  rw [tape,← size,List.take_left] at word
  rw [tape,← size,List.drop_left] at tail
  exact ⟨word,by rw [seed,word],tail⟩

theorem affine_tape {P : Policies} {rs : List Round} {c : Cursor}
    (lay : Layout r) (fin : r.oodBits = 0)
    (sent : (dispatch P t r rs o).cursor = some c) :
    ∃ tail, c.tape = affine o.column ++ tail := by
  simp only [dispatch,fin,↓reduceIte] at sent
  obtain ⟨i,eq⟩ := query_tape lay sent
  exact ⟨_,eq⟩

theorem emitted {P : Policies} {rs : List Round} {c : Cursor}
    (lay : Layout r) (more : r.oodBits ≠ 0)
    (sent : (dispatch P t r rs o).cursor = some c) :
    let cs := treeFor o.column o.last.z.length rs
    let key := Blake.hashes.chain o.last.s.seed cs
    ∃ k i,
      let d := Statement.workSeed key (low k) (high k)
      let xs := outside o.column o.last.z.length (List.ofFn d)
      let raw := rawAt (Blake.hashes.chain d xs) i r.blocks
      c.tape = cs ++ (low k :: high k :: (xs ++ (low i :: high i ::
        payload r (leaves r t o.last.z.length) (DenseWhir.ordered r raw) []))) := by
  intro cs key
  simp only [dispatch,more,↓reduceIte] at sent
  cases h : DenseHarvest.answer (DenseJournal.search ⟨key,r.oodBits⟩ concrete).value with
  | none =>
    unfold key cs at h
    simp only [h] at sent
    contradiction
  | some pair =>
    obtain ⟨k,d⟩ := pair
    have win := h
    unfold key cs at h
    simp only [h] at sent
    obtain ⟨i,eq⟩ := query_tape lay sent
    have seed : d = Statement.workSeed key (low k) (high k) :=
      (DenseHarvest.concrete_return (c := ⟨key,r.oodBits⟩) lay.2.2.2.1 win).1
    subst d
    refine ⟨k,i,?_⟩
    simp only [List.append_assoc,List.cons_append,List.nil_append] at eq
    exact eq

theorem shifted (h : shift r f as = some g) :
    ∃ p, DenseWireShift.Recorded r f g as p ∧ drained g.s.c = true := by
  simp only [shift,guard,Bind.bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨⟨cs,a⟩,head,⟨out,b⟩,draw,⟨xs,s⟩,val,⟨raw,x⟩,query,⟨d,y⟩,fresh,w,read,_,test,last⟩ := h
  split at test <;> try contradiction
  rename_i good
  cases last
  obtain ⟨hs,hist⟩ := DensePaths.project read
  exact ⟨⟨cs,a,out,b,xs,s,raw,x,d,y,w,hs⟩,
    ⟨head,draw,val,query,fresh,DenseShift.fresh_at fresh,read,hist,rfl⟩,good⟩

/-- Identify the received cap, outside value and every query datum
from the sender. Only the reader's own authentication checks are used. -/
theorem from_sender {P : Policies} {rs : List Round} {c : Cursor}
    (lay : Layout r) (more : r.oodBits ≠ 0) (nonempty : rs ≠ [])
    (sent : (dispatch P t r rs o).cursor = some c)
    (gen : o.column = o.alphas.foldl push t)
    (h : DenseWireShift.Recorded r (relay o.last c) g o.alphas p) :
    ExactData r t (relay o.last c) o.alphas p ∧
      g.cap = treeFor (o.alphas.foldl push t) o.last.z.length rs := by
  let cs := treeFor o.column o.last.z.length rs
  let key := Blake.hashes.chain o.last.s.seed cs
  have width : cs.length = 128 := by
    unfold cs
    cases rs with
    | nil => contradiction
    | cons r rs => exact (cap_bound r o.column (o.last.z.length-r.folds)).1
  obtain ⟨k,i,tape⟩ := emitted lay more sent
  let d := Statement.workSeed key (low k) (high k)
  let xs := outside o.column o.last.z.length (List.ofFn d)
  have len : xs.length = 6 := by simp [xs,outside,Ext.toList]
  obtain ⟨capEq,seed,tail⟩ := commit_tape h.header tape width
  obtain ⟨out,moreTape,next⟩ := gate_tape h.outside seed tail
  change p.outside = rawAt key k 1 at out
  change p.v.seed = (Gkr.draw Blake.hashes d 1).2 at next
  simp only [rawAt,Gkr.draw,↓reduceIte,List.append_nil] at out next
  obtain ⟨data,queryKey,rest⟩ := commit_tape h.value moreTape len
  rw [next] at queryKey
  obtain ⟨raw,payloadEq,_⟩ := gate_tape h.query queryKey rest
  let ls := leaves r t o.last.z.length
  have remaining : p.y.c.tape = payload r ls (DenseWhir.ordered r p.raw) [] := by
    rw [(DenseWireShift.cursor h.fresh).1,raw]
    exact payloadEq
  have obs : DenseTapeCut.observed p.hits =
      DenseTapeCut.items r (DenseWhir.ordered r p.raw) [] p.y.c.tape :=
    (DenseTapeCut.track h.history).1
  rw [remaining,payload_items lay] at obs
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← gen,out]
    exact data
  · intro j mem
    have pair : (j.q,j.data) ∈ DenseTapeCut.observed p.hits :=
      List.mem_map_of_mem (f := fun a : Hit => (a.q,a.data)) mem
    rw [obs] at pair
    obtain ⟨q,_,eq⟩ := List.mem_map.mp pair
    obtain ⟨rfl,hj⟩ := Prod.mk.inj eq
    exact hj.symm
  · rw [← gen,h.result]
    exact capEq

theorem concluded {u : Col} (ok : Correct u f) (one : f.z.length = 1)
    (total : f.entries.length = 576) (tape : ∃ tail, f.s.c.tape = affine u ++ tail)
    (h : conclude r f as = some g) :
    DenseWhir.finish r f as = some g ∧ Correct u g ∧ drained g.s.c = true ∧
    g.z = f.z ∧ g.entries = f.entries ∧ g.s.c.prior = f.s.c.prior+1+r.blocks ∧
    ∃ s raw y w hs, DenseWhir.commit f.s 12 true = some (affine u,s) ∧
      DenseWhir.gate s r.queryBits r.blocks = some (raw,y) ∧
      DenseWhir.opens (DenseTerminal.context r f as (affine u))
        (DenseWhir.ordered r raw) ⟨{c := y.c},Ext.zero,[]⟩ = some w ∧
      History (DenseTerminal.context r f as (affine u)) (DenseWhir.ordered r raw)
        {c := y.c} w.stack hs ∧
      (hs.map fun j => j.q.input).Perm (List.range r.queries) ∧
      reported (affine u) - reference (dec6 ∘ u) = 0 ∧
      ∀ j ∈ hs, dec6 (DenseShift.opened r f.gamma as j.q j.data) =
        (reference (dec6 ∘ u)).eval (DenseTerminal.point r j.q) := by
  simp only [conclude,guard,Bind.bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨⟨xs,s⟩,head,⟨raw,y⟩,gate,w,read,_,test,last⟩ := h
  split at test <;> try contradiction
  rename_i empty
  obtain ⟨tail,shape⟩ := tape
  have size : (affine u).length = 12 := by rw [affine,DensePackets.length]; rfl
  have eq := (commit_tape head shape size).1
  subst xs
  cases last
  obtain ⟨hs,hist,checks⟩ := DenseTerminal.checked read
  have ord := (DensePaths.occurrence (c := DenseTerminal.context r f as (affine u))
    (raw := raw) hist).1
  have idx : DenseFrameIndex.Index f.s f.s.history.length f.s.c.pos f.s.c.prior := ⟨rfl,rfl,rfl⟩
  have clock : w.stack.c.prior = f.s.c.prior+1+r.blocks := by
    rw [(DenseTapeCut.track hist).2.1]
    exact (DenseFrameIndex.gate (DenseFrameIndex.commit idx head) gate).2.2
  refine ⟨?_,ok,empty,rfl,rfl,clock,s,raw,y,w,hs,head,gate,read,hist,ord,
    sub_eq_zero.mpr (affine_eval u),?_⟩
  · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp one
    have verified := final_guard ok ha
    simp only [DenseWhir.finish,Bind.bind,pure,Option.bind_eq_some_iff]
    refine ⟨(affine u,s),head,(raw,y),gate,w,read,?_⟩
    simp only [ha,total,beq_self_eq_true,verified,Bool.and_self]
    rfl
  · intro j mem
    rw [← affine_eval u]
    exact (checks j mem).symm

/-! ## Induction over the real rounds -/

def Live : List Round → Prop
  | [] => False
  | r::rs => Layout r ∧ (if r.oodBits = 0 then rs.length = 0 else Live rs)

def charge (r : Round) := 20*r.folds + (if r.oodBits = 0 then 14 else 138) + span r
def increments (r : Round) := if r.oodBits = 0 then 0 else r.queries+1
def readsUsed (r : Round) := 2*r.folds + (if r.oodBits = 0 then 1 else 4) + r.blocks

structure Ready (rs : List Round) (t : Col) (f : Fold) : Prop where
  live : Live rs
  correct : Correct t f
  dimension : f.z.length = (rs.map Round.folds).sum + 1
  terms : f.entries.length + (rs.map increments).sum = 576
  space : f.s.c.pos + (rs.map charge).sum ≤ 2^32

/-- The only finite calculation is the pinned layout and its integer
arithmetic. The cursor allowance uses the maximum number of siblings
per actual path. -/
theorem layout :
    Live DenseWhir.schedule.tail ∧
    (DenseWhir.schedule.tail.map Round.folds).sum = 22 ∧
    (DenseWhir.schedule.tail.map Round.queries).sum = 266 ∧
    (DenseWhir.schedule.tail.map increments).sum = 247 ∧
    (DenseWhir.schedule.tail.map readsUsed).sum = 84 ∧
    82926 + (DenseWhir.schedule.tail.map charge).sum ≤ 2^32 := by
  constructor
  · simp only [DenseWhir.schedule,List.tail_cons,Live,Layout]
    decide +kernel
  · decide +kernel

theorem ready (ok : Correct t f) (dim : f.z.length = 23) (entries : f.entries.length = 329)
    (bound : f.s.c.pos ≤ 82926) : Ready DenseWhir.schedule.tail t f := by
  obtain ⟨live,steps,_,terms,_,space⟩ := layout
  exact ⟨live,ok,by rw [dim,steps],by rw [entries,terms],by omega⟩

structure Segment (P : Policies) (r : Round) (t : Col) (f b : Fold) (as : List Elem) : Prop where
  size : as.length = r.folds
  steps : Block t f (policies P f r) b as
  read : DenseQuadratic.Run r.foldBits f [] (List.range r.folds) b as
  correct : Correct (as.foldl push t) b

/-- The same successful block can be read in front of any supplied
boundary, without assuming a successful foldOne or a successful scan. -/
theorem segment {rs : List Round} {P : Policies} (h : Ready (r::rs) t f)
    (gen : DenseSequence.generate f t (policies P f r) = some o) (c : Cursor) :
    ∃ front, Segment P r t (relay f front) (relay o.last c) o.alphas := by
  obtain ⟨front,run'⟩ := resuffix gen c
  have live := h.live
  rw [Live] at live
  have dim := h.dimension
  have space := h.space
  simp only [List.map_cons,List.sum_cons,charge] at dim space
  have len := policy_count P f r
  have room : (policies P f r).length ≤ (relay f c).z.length := by
    change (policies P f r).length ≤ f.z.length
    omega
  have bound : (relay f c).s.c.pos + 20*(policies P f r).length ≤ 2^32 := by
    change f.s.c.pos + 20*(policies P f r).length ≤ 2^32
    omega
  have ok : Correct t (relay f c) := h.correct
  obtain ⟨read,valid⟩ := DenseSequence.accepted ok room bound run' []
  obtain ⟨_,_,_,_,_,_,_,_,_,_,size,col⟩ := DenseSequence.shape gen
  have correct : Correct o.column (relay o.last c) := valid
  rw [col] at correct
  refine ⟨front,size.trans len,block ok room bound run',?_,correct⟩
  rw [len,List.nil_append] at read
  rw [DenseQuadratic.Run,live.1.1]
  exact read

/-- Each constructor links the exact generated block with the same
reader continuation. The standalone receipt is kept with its splice,
so the arithmetic never needs to identify two unrelated executions. -/
inductive Series (P : Policies) : List Round → Col → Fold → Fold → Col → Prop where
  | last {r : Round} {t : Col} {f b y : Fold} {as : List Elem} :
    r.oodBits = 0 → Segment P r t f b as →
    DenseWhir.finish r b as = some y →
    (DenseWhir.commit b.s 12 true).map Prod.fst = some (affine (as.foldl push t)) →
    reported (affine (as.foldl push t)) - reference (dec6 ∘ as.foldl push t) = 0 →
    Series P [r] t f y (as.foldl push t)
  | more {r : Round} {rs : List Round} {t u : Col} {f b z y : Fold}
      {as : List Elem} {p : Receipt} {c : Cursor} :
    r.oodBits ≠ 0 → Segment P r t f (relay b (join b.s.c c)) as →
    DenseWireShift.Recorded r b z as p → ExactData r t b as p →
    z.cap = treeFor (as.foldl push t) b.z.length rs →
    DenseWireShift.received (dec6 ∘ as.foldl push t) r b as p = 0 →
    DenseWhir.update r (relay b (join b.s.c c)) as = some (relay z c) →
    Series P rs (as.foldl push t) (relay z c) y u →
    Series P (r::rs) t f y u

theorem segment_read {P : Policies} (h : Segment P r t f g as) :
    DenseWhir.round f r =
      (if r.oodBits = 0 then DenseWhir.finish r g as else DenseWhir.update r g as) := by
  have scan := h.read
  unfold DenseQuadratic.Run at scan
  simp only [DenseWhir.round,scan,Bind.bind,Option.bind_some]

theorem consumption {P : Policies} {rs : List Round} {y : Fold} {v : Col}
    (h : Series P rs t f y v) :
    rs.foldlM DenseWhir.round f = some y := by
  induction h with
  | last fin seg close _ _ =>
    rw [List.foldlM_cons,segment_read seg,ite_eq_left fin,close]
    all_goals rfl
  | more more seg _ _ _ _ update _ ih =>
    rw [List.foldlM_cons,segment_read seg,ite_eq_right more,update]
    exact ih

theorem generated {P : Policies} {rs : List Round} {y : Fold} {v : Col}
    (start : Ready rs t f) (success : (run P rs f t).done = some (y,v)) :
    Correct v y ∧ drained y.s.c = true ∧ y.z.length = 1 ∧ y.entries.length = 576 ∧
    y.s.c.prior = f.s.c.prior + (rs.map readsUsed).sum ∧
    ∃ front, Series P rs t (relay f front) y v := by
  induction rs generalizing t f with
  | nil => exact (show False from start.live).elim
  | cons r rs ih =>
    obtain ⟨o,c,g,gen,sent,stage,tail⟩ := ran success
    have live := start.live
    rw [Live] at live
    have dim := start.dimension
    have terms := start.terms
    have space := start.space
    simp only [List.map_cons,List.sum_cons] at dim terms space ⊢
    obtain ⟨_,_,_,_,_,pos,prior,arity,count,_,len,col⟩ := DenseSequence.shape gen
    rw [policy_count] at pos prior arity len
    let b := relay o.last c
    have right : Correct (o.alphas.foldl push t) b := by
      obtain ⟨_,seg⟩ := segment start gen c
      exact seg.correct
    have depth : b.z.length = (rs.map Round.folds).sum + 1 := by
      change o.last.z.length = _
      omega
    have clock : b.s.c.prior = f.s.c.prior + 2*r.folds := prior
    have number : b.entries.length = f.entries.length := count
    unfold advance at stage
    split at stage
    · rename_i fin
      have empty := live.2
      rw [ite_eq_left fin] at empty
      have nil : rs = [] := List.length_eq_zero_iff.mp empty
      subst rs
      have ret : (g,o.column) = (y,v) := Option.some.inj (show some (g,o.column) = some (y,v) from tail)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ret
      simp only [List.map_nil,List.sum_nil,Nat.zero_add,Nat.add_zero,increments,fin,
        ↓reduceIte] at terms depth
      have size : b.entries.length = 576 := number.trans terms
      have tape := affine_tape live.1 fin sent
      rw [col] at tape ⊢
      obtain ⟨close,ok,drain,point,kept,endClock,s,_,_,_,_,com,_,_,_,_,zero,_⟩ :=
        concluded (f := b) right depth size tape stage
      obtain ⟨front,seg⟩ := segment start gen c
      refine ⟨ok,drain,by rw [point,depth],by rw [kept,size],?_,front,
        .last fin seg close ?_ zero⟩
      · simp only [readsUsed,fin,↓reduceIte,List.map_nil,List.sum_nil,endClock,clock]
        omega
      · rw [com]; rfl
    · rename_i more
      have next := live.2
      rw [ite_eq_right more] at next
      rw [col] at tail
      obtain ⟨p,h,drain⟩ := shifted (f := b) stage
      have nonempty : rs ≠ [] := by
        intro nil
        subst rs
        exact next
      obtain ⟨data,key⟩ := from_sender live.1 more nonempty sent col h
      obtain ⟨zero,correct⟩ := update_zero live.1 len right h data
      obtain ⟨bound,idx,point,entries⟩ := update_clock h
      have cur : b.s.c.pos = f.s.c.pos + 20*r.folds := pos
      simp only [increments,charge,more,↓reduceIte] at terms space
      have readyNext : Ready rs (o.alphas.foldl push t) g :=
        ⟨next,correct,by rw [point,depth],by omega,by omega⟩
      obtain ⟨ok,dr,one,all,finish,d,series⟩ := ih readyNext tail
      obtain ⟨front,seg⟩ := segment start gen (join b.s.c d)
      have upd := update_join h d
      rw [joined drain d] at upd
      refine ⟨ok,dr,one,all,?_,front,
        .more (b := b) (z := g) (c := d) more seg h data key zero upd series⟩
      simp only [readsUsed,more,↓reduceIte]
      omega

theorem later {P : Policies} {y : Fold} {u : Col} (start : Ready DenseWhir.schedule.tail t f)
    (prior : f.s.c.prior = 89) (ok : (run P DenseWhir.schedule.tail f t).done = some (y,u)) :
    Correct u y ∧ y.z.length = 1 ∧ y.entries.length = 576 ∧
    drained y.s.c = true ∧ y.s.c.prior = 173 ∧
    ∃ front, Series P DenseWhir.schedule.tail t (relay f front) y u ∧
      DenseWhir.schedule.tail.foldlM DenseWhir.round (relay f front) = some y ∧
      DenseResume.Series f.s.history (DenseWhir.schedule.tail.flatMap DenseResume.layout)
        y.s.history := by
  obtain ⟨correct,empty,one,total,clock,c,series⟩ := generated start ok
  rw [prior,layout.2.2.2.2.1] at clock
  have read := consumption series
  have history := DenseResume.rounds (p := relay f c) (q := y) read
  exact ⟨correct,one,total,empty,clock,c,series,read,history⟩

/-- Instantiate the induction at the physical job, using the delivered
base computation. The first announcement is the already bound message. -/
theorem physical {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words}
    {pkt : DenseSqueeze.Packet} (m : Nat) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs a v e concrete).value = some pkt) :
    ∃ res w d data z,
      DenseNextCommit.Delivery jobs a v e res w d data z ∧
      let t := DenseHolds.column jobs (gamma res.d) (gamma res.s)
      Ready DenseWhir.schedule.tail t z ∧ z.s.c.prior = 89 ∧
      z.s.seed = pkt.fresh ∧
      (DenseNextCommit.run m jobs a v e concrete).value = some (DenseNextCommit.announce t z) ∧
      ∀ P y u, (run P DenseWhir.schedule.tail z t).done = some (y,u) →
        Correct u y ∧ drained y.s.c = true ∧ y.s.c.prior = 173 ∧
        ∃ front, Series P DenseWhir.schedule.tail t (relay z front) y u ∧
          DenseWhir.schedule.tail.foldlM DenseWhir.round (relay z front) = some y := by
  obtain ⟨res,w,d,data,z,rfl,h⟩ := DenseNextCommit.delivery top eight issued
  obtain ⟨cur,depth,num,bound,good⟩ := h.arrived
  have start := ready good depth num (by rw [cur]; exact bound)
  have prior : z.s.c.prior = 89 := by rw [cur]
  obtain ⟨_,seed,ann,_⟩ := DenseNextCommit.delivered top eight h m
  refine ⟨res,w,d,data,z,h,start,prior,seed,ann,?_⟩
  intro P y u ok
  obtain ⟨valid,_,_,empty,clock,c,series,read,_⟩ := later start prior ok
  exact ⟨valid,empty,clock,c,series,read⟩

/-! ## Independent submissions

Use the canonical-word guard when going from the polynomial back to
the submitted bytes. A discrepancy may start at a correct state. -/

theorem unique18 {xs ys : Words} (hx : xs.length = 18) (hy : ys.length = 18)
    (cx : xs.all canonical = true) (cy : ys.all canonical = true)
    (eq : DenseQuadratic.proposed xs = DenseQuadratic.proposed ys) : xs = ys := by
  have peel {a b : L} {p q : L[X]} (h : C a + p * X = C b + q * X) :
      a = b ∧ p = q := by
    have e := congrArg (Polynomial.eval (0 : L)) h
    simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero] at e
    rw [e] at h
    exact ⟨e,mul_right_cancel₀ X_ne_zero (add_left_cancel h)⟩
  unfold DenseQuadratic.proposed at eq
  obtain ⟨a,rest⟩ := peel eq
  obtain ⟨b,last⟩ := peel rest
  have c := congrArg (Polynomial.eval (0 : L)) last
  simp only [eval_C] at c
  have groupEq (j : Nat) (hj : j < 3) : (Ext.get xs j).raw = (Ext.get ys j).raw := by
    have val : dec6 (Ext.get xs j) = dec6 (Ext.get ys j) := by interval_cases j <;> assumption
    have h := (DenseCubic.eq_iff (x := Ext.get xs j) (y := Ext.get ys j)
      (Gkr.valid_get (j := j) cx) (Gkr.valid_get (j := j) cy)).mpr val
    simpa only [Ext.equal,beq_iff_eq,List.ofFn_inj] using h
  apply List.ext_getElem
  · exact hx.trans hy.symm
  intro i hi hj
  have h := congrFun (groupEq (i/6) (by omega)) ⟨i%6,by omega⟩
  simp only [Ext.get,Ext.packed_raw,RetainedEpilogue.atWord,show 6*(i/6)+i%6=i by omega,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at h
  exact h

def Difference (t : Col) (f : Fold) (xs : Words) :=
  DenseQuadratic.proposed xs - DenseQuadratic.proposed (packet t f)

def Alternative (t : Col) (f g : Fold) (xs : Words) (d : Seed) :=
  let D := Difference t f xs
  let u := dec6 ∘ push t (gamma d)
  D.eval 0 + D.eval 1 = gap (dec6 ∘ t) f ∧
  D.eval (dec6 (gamma d)) = gap u g ∧
  ((xs = packet t f ∧ D = 0 ∧ gap (dec6 ∘ t) f = 0 ∧ gap u g = 0) ∨
    (xs ≠ packet t f ∧ D ≠ 0 ∧ D.natDegree ≤ 2 ∧
      (DenseBatch.RootHit D 2 d ∨ Wrong u g)))

theorem alternative {x : Elem} {zs : List Elem} {xs : Words} {d : Seed}
    (h : DenseQuadratic.Draw 19 f g x zs xs d) (t : Col) : Alternative t f g xs d := by
  have eq : Difference t f xs = DenseQuadratic.delta (dec6 ∘ t) f x zs xs := by
    rw [Difference,packet,DenseParabola.generated,h.shape,List.headD_cons,List.tail_cons]
    rfl
  have before : (Difference t f xs).eval 0 + (Difference t f xs).eval 1 =
      gap (dec6 ∘ t) f := by
    rw [eq,DenseQuadratic.delta,eval_sub,eval_sub,sub_add_sub_comm,h.endpoints,
      (DenseQuadratic.formula _ _ h.shape).2]
    rfl
  have after : (Difference t f xs).eval (dec6 (gamma d)) =
      gap (dec6 ∘ push t (gamma d)) g := by
    rw [eq,DenseQuadratic.delta,eval_sub,h.at_point,push,DenseParabola.folded,
      DenseQuadratic.updated _ _ h.shape g.s g.claim (gamma d),← h.next]
    rfl
  refine ⟨before,after,?_⟩
  by_cases zero : Difference t f xs = 0
  · have same := unique18 h.words.2.1 (DenseProposal.width t f) h.words.2.2
      (DenseParabola.reduced _ _ _ _) (sub_eq_zero.mp zero)
    rw [zero,eval_zero,eval_zero,add_zero] at before
    rw [zero,eval_zero] at after
    exact .inl ⟨same,zero,before.symm,after.symm⟩
  · have small : (Difference t f xs).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (DenseQuadratic.bound xs) (DenseQuadratic.bound _))
    refine .inr ⟨fun same => zero (by rw [Difference,same,sub_self]),zero,small,?_⟩
    by_cases bad : Wrong (dec6 ∘ push t (gamma d)) g
    · exact .inr bad
    · exact .inl (DenseBatch.counted zero small (after.trans (sub_eq_zero.mpr (not_not.mp bad))))

theorem reset {us : List Elem} {a : Elem}
    (step : DenseWhir.foldOne 19 (f,us) = some (g,us ++ [a])) :
    DenseWhir.foldOne 19 (f,[]) = some (g,[a]) := by
  unfold DenseWhir.foldOne at step ⊢
  cases h : f.z with
  | nil => simp only [h] at step; contradiction
  | cons z zs =>
    simp only [h,Bind.bind,pure,Option.bind_eq_some_iff] at step ⊢
    obtain ⟨⟨s,q,b⟩,quad,out⟩ := step
    obtain ⟨rfl,last⟩ := Prod.mk.inj (Option.some.inj out)
    have eq : [b] = [a] := List.append_cancel_left last
    have same : b = a := (List.cons.inj eq).1
    subst b
    exact ⟨(s,q,a),quad,rfl⟩

inductive Inspect : Col → Fold → List Elem → List Nat → Fold → List Elem → Prop where
  | nil (t : Col) (f : Fold) (us : List Elem) : Inspect t f us [] f us
  | cons {t : Col} {f g y : Fold} {us as : List Elem} {i : Nat} {is : List Nat}
      {x : Elem} {zs : List Elem} {xs : Words} {d : Seed} :
    DenseWhir.foldOne 19 (f,us) = some (g,us ++ [gamma d]) →
    DenseQuadratic.Draw 19 f g x zs xs d →
    f.s.c.calls.take 14 = DenseWhir.record f.s.c.pos f.claim →
    f.s.c.actions.take 29 = DenseQuerySender.earlierFrame f.s.c.prior 18 (List.ofFn f.s.seed) xs →
    (∃ lo hi rest, f.s.c.tape.drop 18 = lo :: hi :: rest ∧
      d = Statement.workSeed (Blake.hashes.chain f.s.seed xs) lo hi ∧
      g.s.history = ⟨List.ofFn (Blake.hashes.chain f.s.seed xs),lo,hi,19⟩ :: f.s.history) →
    Alternative t f g xs d →
    Inspect (push t (gamma d)) g (us ++ [gamma d]) is y as →
    Inspect t f us (i::is) y as

theorem inspectBlock {ks : List Nat} {us : List Elem}
    (h : DenseQuadratic.Run 19 f us ks g as) (t : Col) : Inspect t f us ks g as := by
  induction ks generalizing f us t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (f,us) = some (g,as) from h))
    exact .nil _ _ _
  | cons i ks ih =>
    simp only [DenseQuadratic.Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨m,ms⟩,one,rest⟩ := h
    obtain ⟨x,zs,xs,d,draw,rfl⟩ := DenseQuadratic.step one
    obtain ⟨call,key⟩ := DenseNextCommit.fold_trace (reset one) draw
    obtain ⟨_,_,com,_⟩ := draw.replay
    exact .cons one draw call (DenseQuerySender.action_words com) key
      (alternative draw t) (ih (t := push t (gamma d)) rest)

/-- Fits is consistency of a comparison log. It does not date that log. -/
def Comparison (log : DensePrior.Log) (r : Round) (t : Col) (f g : Fold) (as : List Elem)
    (p : Receipt) :=
  let u := dec6 ∘ as.foldl push t
  let D := DenseWireShift.received u r f as p
  let Q := DensePriorShift.predict log u r f as p.outside p.data p.raw
  let ls := leaves r t f.z.length
  (p.hits.map fun h => h.q.input).Perm (List.range r.queries) ∧
  (f.cap ≠ cap r t f.z.length ∨
    (∃ h ∈ p.hits, Hit.bad (DenseShift.context r f as p.d) ls h) ∨
    ∀ h ∈ p.hits, h.data = ls h.q.tree ∧ DenseWireShift.errorAt u r f as (h.q,h.data) = 0) ∧
  (DensePriorShift.exception log r f as p ∨ D = Q) ∧
  D.eval 0 = gap u f ∧ D.coeff 1 = DenseWireShift.slope u f p.outside p.data ∧
  (∀ h ∈ p.hits, D.coeff (h.q.input+2) = DenseWireShift.errorAt u r f as (h.q,h.data)) ∧
  D.eval (dec6 p.d) = gap u g ∧
  ((D = 0 ∧ gap u f = 0 ∧ gap u g = 0) ∨
    (D ≠ 0 ∧ D.natDegree ≤ r.queries+1 ∧
      (Wrong u g ∨ (DenseShift.Root D r p.x ∧
        (DensePriorShift.exception log r f as p ∨ DenseShift.Root Q r p.x)))))

variable {log : DensePrior.Log}

theorem comparison (h : DenseWireShift.Recorded r f g as p) (lay : Layout r)
    (len : as.length = r.folds) (fits : DenseDriver.Fits concrete log) (t : Col) :
    Comparison log r t f g as p := by
  let u := dec6 ∘ as.foldl push t
  let D := DenseWireShift.received u r f as p
  have endpoints : D.eval 0 = gap u f ∧ D.coeff 1 = DenseWireShift.slope u f p.outside p.data := by
    unfold D
    rw [DenseWireShift.round_trip h]
    exact DenseQueryError.endpoints _ _ _ _
  have endValue := DenseWireShift.evaluate h u
  have info := DensePaths.occurrence (c := DenseShift.context r f as p.d)
    (raw := p.raw) h.history
  refine ⟨info.1,?_,?_,endpoints.1,endpoints.2,
    DenseWireShift.coefficient h u,endValue,?_⟩
  · by_cases same : f.cap = cap r t f.z.length
    · have bound : DensePaths.Bound (leaves r t f.z.length) (r.width-4) f.cap := by
        rw [same]
        exact (cap_bound _ _ _).2
      rcases DensePaths.agreement (c := DenseShift.context r f as p.d) bound h.history with good | fault
      · refine .inr (.inr (fun j mem => ⟨good j mem,?_⟩))
        have loc := info.2.2.2 j mem
        have small : j.q.index < 2^r.width := by
          rw [loc.2.1]
          exact Nat.mod_lt _ (by positivity)
        rw [good j mem]
        exact opening lay t f.gamma as len f.z.length loc.2.2 small
      · exact .inr (.inl fault)
    · exact .inl same
  · rcases DensePriorShift.compare h fits with eq | fault
    · exact .inr (eq u)
    · exact .inl fault
  · by_cases zero : D = 0
    · have first := endpoints.1
      change D.eval (dec6 p.d) = gap u g at endValue
      rw [zero,eval_zero] at first endValue
      exact .inl ⟨zero,first.symm,endValue.symm⟩
    have deg : D.natDegree ≤ r.queries + 1 := by
      unfold D
      rw [DenseWireShift.round_trip h,DenseQueryError.poly]
      refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp)
        ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))))
        (DenseQueryError.short _ ?_)
      intro b mem
      exact List.mem_range.mp ((DenseWireShift.slots h).mem_iff.mp (List.mem_map_of_mem mem))
    refine .inr ⟨zero,deg,?_⟩
    by_cases bad : Wrong u g
    · exact .inl bad
    · have root := DenseShift.price (r := r) h.draw zero deg
        (endValue.trans (sub_eq_zero.mpr (not_not.mp bad)))
      exact .inr ⟨root,DensePriorShift.root (t := u) h fits root⟩

def Terminal (log : DensePrior.Log) (t : Col) (f g : Fold) (as : List Elem) :=
  let u := dec6 ∘ as.foldl push t
  ∃ xs s raw y w hs a,
    DenseWhir.commit f.s 12 true = some (xs,s) ∧
    DenseWhir.gate s lastRound.queryBits lastRound.blocks = some (raw,y) ∧
    DenseWhir.opens (DenseTerminal.context lastRound f as xs)
      (DenseWhir.ordered lastRound raw) ⟨{c := y.c},Ext.zero,[]⟩ = some w ∧
    f.z = [a] ∧ f.entries.length = 576 ∧
    Ext.equal (DenseWhir.expected a f.scale f.entries (Ext.group 2 xs)) f.claim = true ∧
    g.s.c = w.stack.c ∧
    History (DenseTerminal.context lastRound f as xs) (DenseWhir.ordered lastRound raw)
      {c := y.c} w.stack hs ∧
    hs.length = 23 ∧ (hs.map fun h => h.q.input).Perm (List.range 23) ∧
    (DensePriorPaths.exception log (DenseTerminal.context lastRound f as xs) hs ∨
      ∀ h ∈ hs, h.data = DensePriorShift.projected log lastRound f.cap h.q.tree) ∧
    (∀ h ∈ hs, DenseLastCheck.agrees u f as h ↔
      DenseWhir.query lastRound raw h.q.input ∈ DenseLastCheck.allowed u xs) ∧
    ((reported xs = reference u ∧ gap u f = 0 ∧ ∀ h ∈ hs, DenseLastCheck.agrees u f as h) ∨
     (reported xs - reference u ≠ 0 ∧ (DenseLastCheck.allowed u xs).card ≤ 1 ∧
       ((∃ h ∈ hs, ¬ DenseLastCheck.agrees u f as h) ∨
        ∀ i < 23, DenseWhir.query lastRound raw i = DenseWhir.query lastRound raw 0)))

theorem terminal (ok : DenseWhir.finish lastRound f as = some g)
    (fits : DenseDriver.Fits concrete log) (t : Col) : Terminal log t f g as := by
  let u := dec6 ∘ as.foldl push t
  obtain ⟨xs,s,raw,y,a,w,head,gate,opens,point,len,verify,post⟩ := DenseWhir.fold_equation ok
  have read : DenseWhir.opens (DenseTerminal.context lastRound f as xs)
      (DenseWhir.ordered lastRound raw) ⟨{c := y.c},Ext.zero,[]⟩ = some w := opens
  obtain ⟨hs,hist,vals⟩ := DenseTerminal.checked read
  obtain ⟨perm,size,_,loc⟩ := DensePaths.occurrence
    (c := DenseTerminal.context lastRound f as xs) (raw := raw) hist
  refine ⟨xs,s,raw,y,w,hs,a,head,gate,read,point,len,verify,post,hist,size,perm,?_,
    fun h mem => DenseLastCheck.criterion u (raw := raw) (vals h mem) (loc h mem).2.1,?_⟩
  · rcases DensePriorPaths.agreement hist rfl fits with same | fault
    · exact .inr same
    · exact .inl fault
  · by_cases eq : reported xs = reference u
    · have good : ¬ Wrong u f :=
        fun bad => DenseTerminal.unequal bad point verify (sub_eq_zero.mpr eq)
      refine .inl ⟨eq,sub_eq_zero.mpr (not_not.mp good),?_⟩
      intro h mem
      exact (vals h mem).symm.trans (congrArg (Polynomial.eval _) eq)
    · have nz := sub_ne_zero.mpr eq
      refine .inr ⟨nz,DenseLastCheck.small nz,?_⟩
      by_cases miss : ∃ h ∈ hs, ¬ DenseLastCheck.agrees u f as h
      · exact .inl miss
      · have root (h : Hit) (m : h ∈ hs) :
            (reported xs - reference u).eval (DenseTerminal.point lastRound h.q) = 0 := by
          rw [eval_sub,vals h m,sub_eq_zero]
          exact not_not.mp (fun no => miss ⟨h,m,no⟩)
        exact .inr (DenseTerminal.clustered hist rfl (fun h m j k =>
          DenseTerminal.unique nz (DenseTerminal.affine xs u) (root h m) (root j k)))

/-- No early stop at the first discrepancy. Inspect every later occurrence
against the physical column restricted at the *received* challenges. -/
inductive Survey (log : DensePrior.Log) : List Round → Col → Fold → Fold → Prop where
  | last {t : Col} {f b y : Fold} {as : List Elem} :
    DenseQuadratic.Run 19 f [] (List.range lastRound.folds) b as →
    Inspect t f [] (List.range lastRound.folds) b as →
    DenseWhir.finish lastRound b as = some y → Terminal log t b y as →
    Survey log [lastRound] t f y
  | more {r : Round} {rs : List Round} {t : Col} {f b z y : Fold} {as : List Elem} {p : Receipt} :
    r.oodBits ≠ 0 → Layout r →
    DenseQuadratic.Run 19 f [] (List.range r.folds) b as →
    Inspect t f [] (List.range r.folds) b as →
    DenseWhir.update r b as = some z → DenseWireShift.Recorded r b z as p →
    Comparison log r t b z as p →
    Survey log rs (as.foldl push t) z y → Survey log (r::rs) t f y

theorem survey {rs : List Round} {y : Fold} (live : Live rs)
    (sched : ∀ r ∈ rs, r ∈ DenseWhir.schedule)
    (read : rs.foldlM DenseWhir.round f = some y)
    (fits : DenseDriver.Fits concrete log) (t : Col) :
    Survey log rs t f y := by
  induction rs generalizing f t with
  | nil => exact (show False from live).elim
  | cons r rs ih =>
    rw [Live] at live
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at read
    obtain ⟨z,step,rest⟩ := read
    simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at step
    obtain ⟨⟨b,as⟩,folds,tail⟩ := step
    have blockRead : DenseQuadratic.Run 19 f [] (List.range r.folds) b as := by
      rw [← live.1.1]
      exact folds
    have size := (DensePaths.retained folds).2.2
    rw [List.length_range,List.length_nil,Nat.zero_add] at size
    have next := live.2
    split at tail
    · rename_i fin
      rw [ite_eq_left fin] at next
      have nil := List.length_eq_zero_iff.mp next
      subst rs
      have last := DenseTerminal.last_only (sched r List.mem_cons_self) fin
      subst r
      have eq : z = y := Option.some.inj (show some z = some y from rest)
      subst z
      exact .last blockRead (inspectBlock blockRead t) tail (terminal tail fits t)
    · rename_i more
      rw [ite_eq_right more] at next
      obtain ⟨p,h⟩ := DenseWireShift.recorded tail
      exact .more more live.1 blockRead (inspectBlock blockRead t) tail h
        (comparison h live.1 size fits t)
        (ih (t := as.foldl push t) next (fun u mem => sched _ (List.mem_cons_of_mem r mem)) rest)

/-! ## Registered sessions and counted work -/

attribute [local irreducible] DenseWhir.schedule DenseWhir.begin? DenseWhir.round
attribute [local irreducible] DenseWhir.foldOne DenseWhir.update
attribute [local irreducible] DenseWhir.registered DenseWorkers.inputs DenseWorkers.advance
attribute [local irreducible] DenseProduct.products DenseProduct.standards DenseWhir.checkedLayer
attribute [local irreducible] DenseSerialFFT.columns DenseIssuedRun.run DenseKeptUpdate.input

variable {v : View} {e ref tape calls reads actions : Words} {y : Fold} {s : Session}

theorem occurrences (h : Verified v e ref tape calls reads actions y s)
    {st ev : List NC4.Sparse.Byte} {js : List DenseWorkers.Job}
    {os : List Observed.Observation} {u : DenseWorkers.State} {n : Nat}
    (plan : DenseWorkers.inputs y.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (finish : DenseWorkers.done u n = true) :
    ∃ xs : List DenseGates.Site,
      xs.map DenseGates.Site.slot = DenseWhir.schedule.tail.flatMap DenseGates.layout ∧
      DenseGates.Chain s.post.s.history xs y.s.history ∧
      (∀ i x, xs[i]? = some x →
        DenseGates.Valid x ∧ x.source.history.length = 5+i ∧
        DenseOccurrence.Bound js os (5+i) x.source.seed x.lo x.hi x.slot.bits ∧
        (x.slot.blocks = 1 → x.raw = List.ofFn x.digest ∧ x.target.seed = x.digest ∧
          DenseWhir.field x.raw = gamma x.digest) ∧
        ∀ k < x.slot.blocks, ∀ j : Fin 8,
          x.raw[8*k+j.val]? = some (DenseLinks.block concrete
            (DenseLinks.rootInput x.source.seed x.lo x.hi) k j)) ∧
      let issues := ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset
      36 ≤ u.issued ∧ u.sid = 36 ∧ issues.card = u.issued ∧
        ∃ skipped : Finset Nat, skipped.card = u.issued-u.sid ∧
          ∀ i, i ∈ skipped ↔ i ∈ issues ∧ ¬ DenseWinners.IsWinner js os i := by
  obtain ⟨xs,table,chain⟩ := DenseGates.rounds (p := s.post) (q := y) h.tail
  refine ⟨xs,table,chain,?_,DenseWinners.discarded plan steps finish⟩
  intro i x hx
  obtain ⟨valid,index,work⟩ := DenseGates.position chain hx
  rw [(DenseNextCommit.clock h).1.1] at index work
  exact ⟨valid,index,DenseOccurrence.bind_at (f := y) (k := 5+i) (seed := x.source.seed)
    (l := x.lo) (h := x.hi) (bits := x.slot.bits) plan steps finish work,
    DenseOccurrence.decoder valid,fun _ lt j => DenseLinks.recorded valid lt j⟩

def Independent (v : View) (e ref tape calls reads actions : Words) (y : Fold)
    (s : Session) (jobs : Masks.Jobs) :=
  DenseFirstRound.compared s v jobs ∧
  dec6 ∘ DenseNextCommit.column s jobs = DenseFirstRound.targetTable s jobs ∧
  Survey [] DenseWhir.schedule.tail (DenseNextCommit.column s jobs) s.post y ∧
  (Wrong (DenseFirstRound.targetTable s jobs) s.post →
    DenseWireFlow.Event (DenseFirstRound.targetTable s jobs) s.post DenseWhir.schedule.tail y) ∧
  (∀ log : DensePrior.Log, DenseDriver.Fits concrete log →
    Survey log DenseWhir.schedule.tail (DenseNextCommit.column s jobs) s.post y ∧
    (DensePriorShift.exception log DenseBoundary.base s.next [gamma s.foldSeed] s.opening ∨
      DenseWireBase.actual s jobs = DensePriorShift.predict log (DenseFirstRound.targetTable s jobs)
        DenseBoundary.base s.next [gamma s.foldSeed] s.opening.outside s.opening.data s.opening.raw)) ∧
  (¬ Weighted.Matches jobs v.tops e 6 ref →
    ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
      DenseWireReport.events v e ref s a b jobs y)

theorem independent (h : Verified v e ref tape calls reads actions y s)
    (top : Masks.TopOK v.tops = true) (jobs : Masks.Jobs) :
    Independent v e ref tape calls reads actions y s jobs := by
  have all (log : DensePrior.Log) (fits : DenseDriver.Fits concrete log) :
      Survey log DenseWhir.schedule.tail (DenseNextCommit.column s jobs) s.post y :=
    survey layout.1 (fun _ m => List.mem_of_mem_tail m) h.tail fits _
  refine ⟨DenseFirstRound.compare h jobs,DenseHolds.value jobs _ _,
    all [] (by simp [DenseDriver.Fits]),DenseWireFlow.later h.tail,?_,
    DenseWireReport.discrepancy h top jobs⟩
  intro log fits
  refine ⟨all log fits,?_⟩
  rcases DenseNextCommit.prior h fits jobs with bad | ⟨_,eq⟩
  · exact .inl bad
  · exact .inr eq

theorem registered {owner : Words} {startMem eventMem st ev : List NC4.Sparse.Byte}
    (ok : DenseWhir.registered owner e ref tape calls reads actions startMem eventMem st ev = true) :
    ∃ v mem u s rs es, owner = image v ∧ Masks.TopOK v.tops = true ∧
      readRun startMem eventMem = some mem ∧ checkedDraw (seed v) mem startMem eventMem e = true ∧
      DenseWhir.accepted v e ref tape calls reads actions st ev = true ∧
      Verified v e ref tape calls reads actions u s ∧
      DenseWhir.finished u.s = true ∧ DenseWhir.matchEvents u.s st ev = true ∧
      u.s.c.tape = [] ∧ u.s.c.calls = [] ∧ u.s.c.reads = [] ∧ u.s.c.actions = [] ∧
      u.s.c.prior = 173 ∧
      u.s.history.reverse.map DenseWhir.Work.bits = 0 :: CPU.Widths.ff09 .inits_and_teardowns ∧
      EventWire.checkPair st ev = some (rs,es) ∧ rs.length = 36 ∧ es.length = 72 ∧
      (∀ k w, u.s.history.reverse[k]? = some w →
        ∃ r a b, rs[k]? = some r ∧ es[2*k]? = some a ∧ es[2*k+1]? = some b ∧
          DenseWhir.recordOK (w,r,a,b) k = true) ∧
      (∃ g b bs xs d, DenseNextCommit.Observed s u g b bs xs d) ∧
      ∀ jobs, Independent v e ref tape calls reads actions u s jobs := by
  obtain ⟨v,mem,img,top,read,draw,_,accepted⟩ := DenseWhir.from_owner ok
  obtain ⟨_,u,rs,es,_,_,_,_,replayed,pt,pc,pr,pa,n,widths,data,nr,ne,check⟩ :=
    DenseWhir.coverage accepted
  obtain ⟨s,h⟩ := DenseReceived.extract replayed
  have guards := accepted
  simp only [DenseWhir.accepted,replayed,Bool.and_eq_true] at guards
  exact ⟨v,mem,u,s,rs,es,img,top,read,draw,accepted,h,guards.1,guards.2,pt,pc,pr,pa,n,
    widths,data,nr,ne,check,DenseNextCommit.scheduled h,independent h top⟩

/-! ## Forward composition with the generated base tape -/

open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseKeptWire (body)
open DenseKeptUpdate (input)

variable {jobs : Masks.Jobs} {a : Policy} {res : DenseSignal.Result} {w : Nat}
  {d : Seed} {data : Words} {c : Cursor} {b : DenseGkr.State}

theorem initial_cap (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : DenseNextCommit.Delivery jobs a v e res w d data z) :
    z.cap = cap DenseStripes.internal (DenseHolds.column jobs (gamma res.d) (gamma res.s)) 18 := by
  obtain ⟨data',z',sent,step,_,_,_,tree,_⟩ := DenseIssuedStep.verified top eight h.success
  have payloadEq : data' = data := Option.some.inj (sent.symm.trans h.payload)
  subst data'
  have postEq : z' = z := Option.some.inj (step.symm.trans h.parsed)
  subst z'
  exact tree.trans (first_cap _ _)

theorem front_clock {l k : Word}
    (read : DenseWhir.front v e ref tape calls reads actions = some b)
    (lo : tape[136]? = some l) (hi : tape[137]? = some k) : b.rest.prior = 50 := by
  have pre := DenseWhir.from_prefix read
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at pre
  obtain ⟨x,begun,layers⟩ := pre
  have init := DenseAbsorbs.start begun lo hi
  dsimp only at init
  have eq := DenseAbsorbs.glue init (DenseAbsorbs.run_layers layers)
  change DenseAbsorbs.Matches (DenseAbsorbs.prefixRun v e tape l k)
    (DenseAbsorbs.beginAt v e tape calls reads actions l k) b.layer.seed b.rest at eq
  have endFrame := (DenseAbsorbs.prefix_match read lo hi).1
  exact congrArg DenseAbsorbs.Frame.prior (eq.result.symm.trans endFrame)

theorem cursor_eq {x y : Cursor} (pos : x.pos = y.pos) (proof : x.tape = y.tape)
    (calls : x.calls = y.calls) (prior : x.prior = y.prior)
    (reads : x.reads = y.reads) (actions : x.actions = y.actions) : x = y := by
  cases x
  cases y
  simp_all only

attribute [local irreducible] DensePrefixOnly.recover DenseAbsorbs.prefixRun
attribute [local irreducible] DenseKeptWire.body DenseKeptWire.wire

/-- Only the GKR front is assumed read. Recover its boundary on the
generated streams before applying the actual batch and first fold. -/
theorem recover_front (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : DenseNextCommit.Delivery jobs a v e res w d data z)
    (same : DenseKeptStreams.streams jobs a v e res w d data c tape calls reads actions)
    (pre : DenseWhir.front (view (columns jobs) v) e ref tape calls reads actions = some b) :
    tape[136]? = some 0 ∧ tape[137]? = some 0 ∧ b = DenseKeptWire.frame jobs v e res w d data c := by
  obtain ⟨t,cs,rs,acts⟩ := same
  obtain ⟨cut,post⟩ := DenseKeptStreams.cuts (DenseKeptWire.size top eight h.success)
    (t.trans (DenseKeptWire.whole top eight h.success h.payload c))
  obtain ⟨l,k,eq⟩ := DenseGenReturn.complete (jobs := jobs) (v := view (columns jobs) v)
    top (DenseBaseComplete.length _ eight) h.success.ready
  have lo : (body jobs v e)[136]? = some 0 := by unfold DenseKeptWire.body; exact l
  have hi : (body jobs v e)[137]? = some 0 := by unfold DenseKeptWire.body; exact k
  rw [← cut,List.getElem?_take,ite_eq_left (by decide)] at lo hi
  have trunc : tape.take 9294 = (body jobs v e).take 9294 := by
    rw [← cut,List.take_take,Nat.min_self]
  have layer := (DensePrefixProject.reconstruct pre).symm.trans
    (DensePrefixProject.local_to_prefix _ _ trunc)
  unfold DenseKeptWire.body at layer
  have fields : b.layer = res.l := layer.trans eq
  obtain ⟨_,pos,proof,callEq⟩ := DenseGkr.checked_prefix (DenseWhir.from_prefix pre)
  obtain ⟨_,obs,steps⟩ := DenseAbsorbs.launch pre lo hi
  rw [cut] at obs steps
  have prior := front_clock pre lo hi
  have cur : b.rest = (DenseKeptWire.frame jobs v e res w d data c).rest := by
    exact cursor_eq pos (proof.trans post) (callEq.trans cs) prior
      (List.append_cancel_left (obs.symm.trans rs)) (List.append_cancel_left (steps.symm.trans acts))
  exact ⟨lo,hi,congrArg₂ DenseGkr.State.mk fields cur⟩

theorem replayed (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : DenseNextCommit.Delivery jobs a v e res w d data z)
    (same : DenseKeptStreams.streams jobs a v e res w d data c tape calls reads actions)
    (pre : DenseWhir.front (view (columns jobs) v) e ref tape calls reads actions = some b)
    {P : Policies} {u : Col}
    (series : Series P DenseWhir.schedule.tail
      (DenseHolds.column jobs (gamma res.d) (gamma res.s)) (relay z c) y u) :
    DenseWhir.replay (view (columns jobs) v) e ref tape calls reads actions = some y := by
  obtain ⟨lo,hi,eq⟩ := recover_front top eight h same pre
  rw [eq] at pre
  obtain ⟨entry,fold⟩ := DenseKeptFold.issue top eight h.success (input jobs v e res w d data c).s.c
  have first : DenseWhir.foldOne 7
      (DenseKeptFold.after jobs v e res (input jobs v e res w d data c).s.c,[]) =
      some (input jobs v e res w d data c,[gamma res.s]) := by
    rw [fold]
    unfold DenseKeptUpdate.input
    rw [DenseKeptReceived.retained]
  have update := DenseKeptUpdate.splice top eight h.success h.payload h.parsed c
  have list : DenseWhir.schedule = DenseBoundary.base :: DenseWhir.schedule.tail := by
    unfold DenseWhir.schedule
    rfl
  unfold DenseKeptWire.frame at pre
  simp only [DenseWhir.replay,pre,lo,hi,entry,Bind.bind,Option.bind_some]
  rw [list,List.foldlM_cons,DenseReceived.cut]
  simp only [first,update,Bind.bind,Option.bind_some]
  exact consumption series

theorem checked_end (read : DenseWhir.replay v e ref tape calls reads actions = some y)
    (empty : drained y.s.c = true) (prior : y.s.c.prior = 173) :
    DenseWhir.finished y.s = true := by
  obtain ⟨l,k,_,_,_,_,xs,table,chain⟩ := DenseGates.replay read
  have widths : y.s.history.reverse.map DenseWhir.Work.bits = DenseWhir.widths := by
    rw [DenseGates.history chain,← DenseGates.sizes.2.1,← table]
    change (DenseGates.header v e l k :: xs.map DenseGates.Site.work).map DenseWhir.Work.bits = _
    simp only [List.map_cons,List.map_map]
    rfl
  change (drained y.s.c && y.s.c.prior == 173 &&
    y.s.history.reverse.map DenseWhir.Work.bits == DenseWhir.widths) = true
  simp only [empty,prior,widths,beq_self_eq_true,Bool.and_self]

/-- The only remaining reader conditions here concern the public
prefix, its streams and the external event and registration records. -/
theorem forward (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : DenseNextCommit.Delivery jobs a v e res w d data z)
    {P : Policies} {u : Col}
    (ok : (run P DenseWhir.schedule.tail z
      (DenseHolds.column jobs (gamma res.d) (gamma res.s))).done = some (y,u)) :
    Correct u y ∧ y.z.length = 1 ∧ y.entries.length = 576 ∧
    ∃ c, Series P DenseWhir.schedule.tail
      (DenseHolds.column jobs (gamma res.d) (gamma res.s)) (relay z c) y u ∧
    ∀ ref tape calls reads actions b,
      DenseKeptStreams.streams jobs a v e res w d data c tape calls reads actions →
      DenseWhir.front (view (columns jobs) v) e ref tape calls reads actions = some b →
      DenseWhir.replay (view (columns jobs) v) e ref tape calls reads actions = some y ∧
      DenseWhir.finished y.s = true ∧
      ∀ st ev, DenseWhir.matchEvents y.s st ev = true →
        DenseWhir.accepted (view (columns jobs) v) e ref tape calls reads actions st ev = true ∧
        ∀ owner startMem eventMem mem,
          App.decode owner = some (view (columns jobs) v) →
          readRun startMem eventMem = some mem →
          checkedDraw (seed (view (columns jobs) v)) mem startMem eventMem e = true →
          DenseWhir.registered owner e ref tape calls reads actions startMem eventMem st ev = true := by
  obtain ⟨cur,depth,num,bound,good⟩ := h.arrived
  have start := ready good depth num (by rw [cur]; exact bound)
  have prior : z.s.c.prior = 89 := by rw [cur]
  obtain ⟨valid,one,total,empty,clock,front,series,_⟩ := later start prior ok
  refine ⟨valid,one,total,front,series,?_⟩
  intro ref tape calls reads actions b same pre
  have read := replayed top eight h same pre series
  have last := checked_end read empty clock
  refine ⟨read,last,?_⟩
  intro st ev matchEv
  have accepted : DenseWhir.accepted (view (columns jobs) v) e ref tape calls reads actions
      st ev = true := by
    simp only [DenseWhir.accepted,read,last,matchEv,Bool.and_self]
  refine ⟨accepted,?_⟩
  intro owner startMem eventMem mem decoded opened draw
  have tops : Masks.TopOK (view (columns jobs) v).tops = true := top
  simp only [DenseWhir.registered,decoded,opened,tops,draw,accepted,Bool.and_self]

/-! ## Kernel dependency checks -/

#print axioms cap_bound
#print axioms leaf_guard
#print axioms reverse_low
#print axioms unshuffle
#print axioms tensor_last
#print axioms tensor_order
#print axioms sample_push
#print axioms dot_pair
#print axioms tensor_apply
#print axioms pushed
#print axioms first_leaf
#print axioms first_cap
#print axioms opening
#print axioms affine_guard
#print axioms affine_eval
#print axioms final_guard
#print axioms paid
#print axioms block
#print axioms resuffix
#print axioms stopped
#print axioms attempts_complete
#print axioms path_limit
#print axioms payload_limit
#print axioms added
#print axioms update_clock
#print axioms update_zero
#print axioms drop_join
#print axioms skip_join
#print axioms prefix_size
#print axioms commit_join
#print axioms gate_join
#print axioms fresh_join
#print axioms read_join
#print axioms path_join
#print axioms auth_join
#print axioms opens_join
#print axioms update_join
#print axioms policy_count
#print axioms full_width
#print axioms part_width
#print axioms payload_items
#print axioms exits
#print axioms ran
#print axioms query_count
#print axioms dispatch_count
#print axioms worker_count
#print axioms scheduled_count
#print axioms joined
#print axioms query_tape
#print axioms gate_tape
#print axioms commit_tape
#print axioms affine_tape
#print axioms emitted
#print axioms shifted
#print axioms from_sender
#print axioms concluded
#print axioms layout
#print axioms ready
#print axioms segment
#print axioms segment_read
#print axioms consumption
#print axioms generated
#print axioms later
#print axioms physical
#print axioms unique18
#print axioms alternative
#print axioms reset
#print axioms inspectBlock
#print axioms comparison
#print axioms terminal
#print axioms survey
#print axioms occurrences
#print axioms independent
#print axioms registered
#print axioms initial_cap
#print axioms front_clock
#print axioms cursor_eq
#print axioms recover_front
#print axioms replayed
#print axioms checked_end
#print axioms forward

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldSeries
