import NativeWorkCompressionOrder
import NativeWorkMerkleReadback
import NativeWorkActionReadback
import NativeWorkConcreteActions
import NativeWorkConcreteBlocks
import NativeWorkAppDenseWhir
import NativeWorkAppDensePaths
import NativeWorkAppDenseAbsorbs
import NativeWorkAppDenseBatch
import NativeWorkAppDenseSavedWidth

/-!
FF09. Expanded standalone native140 component, pin
05d3cdc68696a43191f58cc0cba8719eb37fa990. Import the checked
CompressionOrder as NativeWorkCompressionOrder.

The following sites determine the order. Rust refinement remains external.
* verifier/src/generated/common_native140/mod.rs 573-618. The callback
  precedes the 18 coefficients. The endpoint check precedes commitment.
* verifier/src/generated/inits_and_teardowns/native140/whir.rs
  141-154, 363-376, 557-570 reset the local fold number.
  Lines 588-603 commit and draw, 626-695 authenticate in sorted order,
  696-712 test agreements in sorted order, 785-787 test the constraint.
  Authentication reports perm[j]. Agreement reports j.
* The constants in the same directory, lines 70-95, and
  prover/src/definitions/mod.rs 189-190 give a final single branch
  (23 < 2*16), with ten parents. verifier_common/src/whir/mod.rs
  201-242 consumes each sibling before compressing and checks the cap last.
  verifier_common/src/whir/multiproof.rs 251-322 governs cache checks,
  the deferred left child, sibling reads and stack pops in earlier windows.
  Pure folded-value arithmetic can be recomputed during review. Row order,
  read order and rejection priority are the observables here.
* cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs
  156-183 records a request, returns None and reads one word at a time.
  Lines 191-277 unwrap verification before returning captures. The plain
  pass can stop before the instrumented pass ever runs.

The scope covers one logical verifier evaluation in the pinned canonical-field,
ordinary expanded Reader model. No inferred coefficient provider.
A failure to match auxiliary evidence, a noncanonical field block or an
unsupported guard leaves an explicit unresolved boundary. A prefix at
that boundary is not the total cost of the invocation. Retain the source
record even if unpacking or registration fails. The source of a missing
record, the physical number of passes and their actual invocation logs
cannot be obtained from a successful capture.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionStops
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open DenseWhir (State Round Fold Stack Query Context Window)
open DensePaths (Hit)
open ConcreteActions (Event)
open ConcreteBlocks (Entry ordinaryLog)
open CompressionOrder (Move)
open MerkleReadback (Attempt)
open ActionReadback (Data)
attribute [local irreducible] Blake.hashes Statement.hash DenseWhir.digest
  DenseWhir.ordered DenseGkr.incoming DenseAbsorbs.plan ConcreteActions.generate
  DenseGkr.plan

/-- All indices are zero based. The extra query disambiguates occurrences
even when the tree index and the entire input repeat. -/
inductive Site where
  | endpoint (stage fold : Nat)
  | merkle (stage sorted : Nat) (q : Query)
  | agreement (stage sorted : Nat) (q : Query)
  | constraint (stage : Nat)
  | eof (stage : Nat) (atWordIndex : Nat)
  | unknown (stage : Nat) (reason : String)
  deriving DecidableEq

/-- The remainder in state is after the reported prefix. The terminal
fragment is disjoint from the completed moves. For a failed opening
keep the whole attempt including its completed parents. -/
structure Halt where
  site : Site
  state : State
  fragment : Words := []
  partialAuth : Option (Nat × Query × Attempt) := none

def Halt.rows (d : Halt) : List ConcreteBlocks.Entry :=
  match d.partialAuth with
  | none => []
  | some (_,_,a) => a.rows

structure Run (α : Type) where
  moves : List Move
  out : Except Halt α

variable {α β γ : Type}

def ret (a : α) : Run α := ⟨[],.ok a⟩
def stop (h : Halt) : Run α := ⟨[],.error h⟩
def unknown (i : Nat) (s : State) (why : String) : Run α :=
  stop { site := .unknown i why, state := s }

def Run.value (p : Run α) : Option α :=
  match p.out with
  | .ok a => some a
  | .error _ => none

def Run.prepend (ms : List Move) (p : Run α) : Run α :=
  ⟨ms ++ p.moves,p.out⟩

def Run.next (p : Run α) (k : α → Run β) : Run β :=
  match p.out with
  | .error d => ⟨p.moves,.error d⟩
  | .ok a => (k a).prepend p.moves

theorem next_value (p : Run α) (k : α → Run β) :
    (p.next k).value = p.value.bind (fun a => (k a).value) := by
  cases p with
  | mk ms res => cases res <;> rfl

theorem stopped (p : Run α) (k : α → Run β) {d : Halt} (h : p.out = .error d) :
    p.next k = ⟨p.moves,.error d⟩ := by
  simp only [Run.next,h]

theorem continued (p : Run α) (k : α → Run β) {a : α} (h : p.value = some a) :
    p.next k = (k a).prepend p.moves := by
  cases p with
  | mk ms res =>
    cases res with
    | error =>
      change none = some a at h
      contradiction
    | ok x =>
      have eq : x = a := Option.some.inj h
      subst x
      rfl

theorem next_moves (p : Run α) (k : α → Run β) :
    ∃ tail, (p.next k).moves = p.moves ++ tail := by
  unfold Run.next
  split
  · exact ⟨[],(List.append_nil _).symm⟩
  · exact ⟨_,rfl⟩

theorem ret_value (a : α) : (ret a).value = some a := rfl
theorem stop_value (h : Halt) : (stop h : Run α).value = none := rfl
theorem unknown_value (i : Nat) (s : State) (why : String) :
    (unknown i s why : Run α).value = none := rfl

/-- Only successfully matched transcript operations become whole moves.
An unavailable or inconsistent observation at the next site is unresolved. -/
def action (i : Nat) (s : State) (name : String) (op : Option α)
    (emit : α → Event) : Run α :=
  match op with
  | none => unknown i s name
  | some x => ⟨[.tx (emit x)],.ok x⟩

theorem action_value (i : Nat) (s : State) (name : String) (op : Option α)
    (emit : α → Event) : (action i s name op emit).value = op := by
  cases op <;> rfl

def commit (i : Nat) (s : State) (n : Nat) (red : Bool) :=
  action i s "commit" (DenseWhir.commit s n red) (fun p => .commit s.seed p.1 false 0)

def gate (i : Nat) (s : State) (bits blocks : Nat) :=
  action i s "work or draw" (DenseWhir.gate s bits blocks)
    (fun _ => .work s.seed (atWord s.c.tape 0) (atWord s.c.tape 1) bits blocks)

def fresh (i : Nat) (s : State) :=
  action i s "fresh" (DenseWhir.fresh s) (fun _ => .fresh s.seed)

theorem commit_value (i : Nat) (s : State) (n : Nat) (red : Bool) :
    (commit i s n red).value = DenseWhir.commit s n red := by
  unfold commit
  apply action_value

theorem gate_value (i : Nat) (s : State) (b n : Nat) :
    (gate i s b n).value = DenseWhir.gate s b n := by
  unfold gate
  apply action_value

theorem fresh_value (i : Nat) (s : State) :
    (fresh i s).value = DenseWhir.fresh s := by
  unfold fresh
  apply action_value

/-! First reordered site. The request is consumed even if no action
and no nonce are available. Dropping calls commutes with commit/gate
on the passing branch. Keep the original passing state calculation. -/

def request (s : State) (q : Ext.Elem) : Bool :=
  s.c.pos < 2^32 && s.c.calls.take 14 == DenseWhir.record s.c.pos q

def received (s : State) (n : Nat) : State :=
  {s with c := {s.c.skip n with calls := s.c.calls.drop 14}}

def endpointHalt (i j : Nat) (s : State) : Halt :=
  {site := .endpoint i j, state := received s 18, fragment := s.c.tape.take 18}

/-- The failure of this auxiliary observation is not a verifier rejection. -/
def markRequest (s : State) (t : State) : State :=
  {t with c := {t.c with calls := s.c.calls.drop 14}}

def adjust (s : State) (p : Run α) : Run α :=
  match p.out with
  | .error d => ⟨p.moves,.error {d with state := markRequest s d.state}⟩
  | .ok _ => p

theorem adjust_value (s : State) (p : Run α) : (adjust s p).value = p.value := by
  cases p with
  | mk ms res => cases res <;> rfl

def afterEndpoint (i bits : Nat) (s : State) : Run (State × Ext.Elem × Ext.Elem) :=
  adjust s <| (commit i s 18 true).next fun c =>
    (gate i c.2 bits 1).next fun a =>
      let alpha := DenseWhir.field a.1
      ret (markRequest s a.2, Ext.horner (Ext.group 3 c.1) alpha, alpha)

def quadratic (i j bits : Nat) (s : State) (q : Ext.Elem) :
    Run (State × Ext.Elem × Ext.Elem) :=
  if request s q then
    let xs := s.c.tape.take 18
    if DenseGkr.fields xs 18 then
      if Ext.equal q (DenseWhir.endpoints xs) then afterEndpoint i bits s
      else stop (endpointHalt i j s)
    else if s.c.tape.length < 18 then
      stop {site := .eof i (s.c.pos + s.c.tape.length), state := received s s.c.tape.length,
            fragment := s.c.tape}
    else unknown i (received s 0) "noncanonical coefficients"
  else unknown i s "request"

theorem endpoint_first (i j bits : Nat) (s : State) (q : Ext.Elem)
    (req : request s q = true) (full : DenseGkr.fields (s.c.tape.take 18) 18 = true)
    (bad : Ext.equal q (DenseWhir.endpoints (s.c.tape.take 18)) = false) :
    quadratic i j bits s q = stop (endpointHalt i j s) := by
  simp only [quadratic,req,full,bad,Bool.false_eq_true,↓reduceIte]

theorem endpoint_consumption (i j : Nat) (s : State) (q : Ext.Elem)
    (req : request s q = true) (full : DenseGkr.fields (s.c.tape.take 18) 18 = true) :
    let d := endpointHalt i j s
    let t := d.state
    s.c.tape = d.fragment ++ t.c.tape ∧ d.fragment.length = 18 ∧
    s.c.calls = DenseWhir.record s.c.pos q ++ t.c.calls ∧
    t.c.pos = s.c.pos + 18 ∧ t.c.actions = s.c.actions ∧ t.c.reads = s.c.reads ∧
    t.c.prior = s.c.prior ∧ t.history = s.history ∧ t.seed = s.seed ∧ d.rows = [] := by
  simp only [request,DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at req full
  have calls := req.2
  have len := full.1
  refine ⟨(List.take_append_drop 18 s.c.tape).symm,len,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change s.c.calls = _ ++ s.c.calls.drop 14
  rw [← calls,List.take_append_drop]

theorem quadratic_value (i j bits : Nat) (s : State) (q : Ext.Elem) :
    (quadratic i j bits s q).value = DenseWhir.quadratic bits s q := by
  by_cases hr : request s q = true
  · rw [quadratic,ite_eq_left hr]
    unfold request at hr
    simp only [DenseWhir.quadratic,guard,hr,↓reduceIte,pure,Bind.bind,Option.bind_some]
    cases hc : DenseWhir.commit s 18 true with
    | none =>
      simp only [Option.bind_none]
      split
      · split
        · simp only [afterEndpoint,adjust_value,next_value,commit_value,hc,Option.bind_none]
        · rfl
      · split <;> rfl
    | some pair =>
      obtain ⟨xs,u⟩ := pair
      obtain ⟨eq,len,red,_⟩ := DenseWhir.commit_words hc
      have full : DenseGkr.fields (s.c.tape.take 18) 18 = true := by
        simp only [← eq,DenseGkr.fields,len,red rfl,beq_self_eq_true,Bool.true_and]
      simp only [full,↓reduceIte,Option.bind_some]
      rw [← eq]
      cases he : Ext.equal q (DenseWhir.endpoints xs) with
      | false => rfl
      | true =>
        simp only [↓reduceIte,afterEndpoint,adjust_value,next_value,commit_value,hc,
          Option.bind_some,gate_value,ret_value]
        all_goals
          cases DenseWhir.gate u bits 1 with
          | none => rfl
          | some p => obtain ⟨raw,t⟩ := p; rfl
  · rw [quadratic,ite_eq_right hr]
    unfold request at hr
    simp only [DenseWhir.quadratic,guard,hr,Bool.false_eq_true,↓reduceIte,Bind.bind,unknown_value]
    rfl

/-! Ordered authentication. The last incomplete leaf/sibling has no
compression. In a failed cache or cap check the computed rows survive.
For a noncanonical complete field block leave the next site unresolved.
The ordinary host reduces it, while DenseWhir requires canonical input. -/

def spent : Attempt → Words
  | .guardFailed => []
  | .cacheFailed xs => xs
  | .followed xs w => xs ++ MerkleReadback.siblings w.nodes

def authEnd (i j : Nat) (ctx : Context) (base : State) (q : Query)
    (s : Stack) (a : Attempt) : Halt :=
  let part := some (j,q,a)
  let truncated : Halt :=
    {site := .eof i (s.c.pos + s.c.tape.length),
     state := {base with c := s.c.skip s.c.tape.length},
     fragment := s.c.tape, partialAuth := part}
  let failed : Halt :=
    {site := .merkle i j q, state := {base with c := s.c.skip (spent a).length},
     fragment := spent a, partialAuth := part}
  let unresolved : Halt :=
    {site := .unknown i "field, index or path", state := {base with c := s.c},
     partialAuth := part}
  match a with
  | .guardFailed =>
    if s.c.tape.length < DensePaths.length ctx.r then truncated else unresolved
  | .cacheFailed _ => failed
  | .followed _ w =>
    match w.stop with
    | .missing => truncated
    | .cap => failed
    | _ => unresolved

theorem failed_rows (i j : Nat) (ctx : Context) (base : State) (q : Query)
    (s : Stack) (a : Attempt) : (authEnd i j ctx base q s a).rows = a.rows := by
  cases a with
  | guardFailed => simp only [authEnd]; split <;> rfl
  | cacheFailed => rfl
  | followed xs w => simp only [authEnd]; cases w.stop <;> rfl

theorem walk_spent (cap : Words) (m : Bool) (near : Option Nat)
    (n l k : Nat) (d : Words) (s : Stack) :
    ∃ c, MerkleReadback.Slice s.c c
      (MerkleReadback.siblings (MerkleReadback.walk cap m near n l k d s).nodes) := by
  induction n generalizing l k d s with
  | zero => exact ⟨_,MerkleReadback.empty _⟩
  | succ n ih =>
    rw [MerkleReadback.walk]
    split
    · exact ⟨_,MerkleReadback.empty _⟩
    · cases hr : DensePaths.read m l k s with
      | none => exact ⟨_,MerkleReadback.empty _⟩
      | some p =>
        obtain ⟨v,t⟩ := p
        obtain ⟨c,tail⟩ := ih (l+1) (k/2) (DenseWhir.digest (DensePaths.pair k d v)) t
        exact ⟨c,MerkleReadback.join (MerkleReadback.sibling (d := d) hr).1 tail⟩

theorem attempt_spent (r : Round) (cap : Words) (k : Nat) (near : Option Nat)
    (s : Stack) :
    let a := MerkleReadback.attempt r cap k near s
    MerkleReadback.Slice s.c (s.c.skip (spent a).length) (spent a) := by
  suffices ∃ c, MerkleReadback.Slice s.c c
      (spent (MerkleReadback.attempt r cap k near s)) by
    obtain ⟨c,tape,rfl⟩ := this
    exact ⟨tape,rfl⟩
  simp only [MerkleReadback.attempt]
  split
  · rename_i full
    simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at full
    have len := full.1.1
    rw [List.length_take] at len
    have leaf := MerkleReadback.taken s.c (DensePaths.length r) (by omega)
    have path : ∃ c, MerkleReadback.Slice s.c c
        (spent (.followed (s.c.tape.take (DensePaths.length r))
          (MerkleReadback.ascent r cap k near s (s.c.tape.take (DensePaths.length r))))) := by
      unfold MerkleReadback.ascent
      split
      · simp only [spent,MerkleReadback.siblings,List.flatMap_nil,List.append_nil]
        exact ⟨_,leaf⟩
      · obtain ⟨c,tail⟩ := walk_spent cap (MerkleReadback.multi r) near (r.width-4) 0 k
          (DenseWhir.digest (s.c.tape.take (DensePaths.length r))) (MerkleReadback.entry r s)
        exact ⟨c,MerkleReadback.join leaf tail⟩
    cases s.duplicate with
    | none => exact path
    | some old =>
      try simp only
      split
      · exact path
      · exact ⟨_,leaf⟩
  · exact ⟨_,MerkleReadback.empty _⟩

def hitMove (ctx : Context) (h : Hit) : Move :=
  .auth (MerkleReadback.visit ctx.r ctx.cap h)

def one (i j : Nat) (ctx : Context) (base : State) (q : Query) (qs : List Query)
    (s : Stack) : Run (Words × Stack) :=
  let near := qs.head?.map Query.tree
  let a := MerkleReadback.attempt ctx.r ctx.cap q.tree near s
  match a.result with
  | none => stop (authEnd i j ctx base q s a)
  | some (data,t) => ⟨[hitMove ctx ⟨q,s,near,data,t⟩],.ok (data,t)⟩

theorem one_value (i j : Nat) (ctx : Context) (base : State) (q : Query) (qs : List Query)
    (s : Stack) : (one i j ctx base q qs s).value =
      DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) s := by
  simp only [one,MerkleReadback.attempt_result]
  cases DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) s with
  | none => rfl
  | some p => obtain ⟨_,_⟩ := p; rfl

/-- Collect all data and original occurrence coordinates first.
No agreement value can influence the first pass. -/
def collect (i : Nat) (ctx : Context) (base : State) :
    Nat → List Query → Stack → Run (List Hit × Stack)
  | _,[],s => ret ([],s)
  | j,q::qs,s =>
    (one i j ctx base q qs s).next fun p =>
      (collect i ctx base (j+1) qs p.2).next fun rest =>
        ret (⟨q,s,qs.head?.map Query.tree,p.1,p.2⟩ :: rest.1,rest.2)

def clear (i : Nat) (ctx : Context) (base : State) (w : Window) : Run Window :=
  match DenseWhir.opens ctx [] w with
  | none => unknown i {base with c := w.stack.c} "uncleared stack"
  | some u => ret u

theorem clear_value (i : Nat) (ctx : Context) (base : State) (w : Window) :
    (clear i ctx base w).value = DenseWhir.opens ctx [] w := by
  unfold clear
  cases DenseWhir.opens ctx [] w <;> rfl

/-- The terminal cursor stays at the end of the entire authentication
pass even if the first comparison fails. -/
def review (i : Nat) (ctx : Context) (endState : State) :
    Nat → List Hit → Window → Run Window
  | _,[],w => clear i ctx endState w
  | j,h::hs,w =>
    match MerkleReadback.advanceWindow ctx h.q w h.data h.after with
    | none =>
      match ctx.finalCoeffs with
      | none => unknown i endState "weight"
      | some _ => stop {site := .agreement i j h.q, state := endState}
    | some u => review i ctx endState (j+1) hs u

def batch (i : Nat) (ctx : Context) (base : State) (j : Nat) (qs : List Query)
    (w : Window) : Run Window :=
  (collect i ctx base j qs w.stack).next fun p =>
    review i ctx {base with c := p.2.c} j p.1 w

theorem review_cons (i j : Nat) (ctx : Context) (t : State) (h : Hit) (hs : List Hit)
    (w : Window) :
    (review i ctx t j (h::hs) w).value =
      (MerkleReadback.advanceWindow ctx h.q w h.data h.after).bind
        (fun u => (review i ctx t (j+1) hs u).value) := by
  rw [review]
  cases MerkleReadback.advanceWindow ctx h.q w h.data h.after with
  | none => cases ctx.finalCoeffs <;> rfl
  | some => rfl

theorem advanced {ctx : Context} {q : Query} {w u : Window} {data : Words} {t : Stack}
    (h : MerkleReadback.advanceWindow ctx q w data t = some u) : u.stack = t := by
  cases eq : ctx.finalCoeffs <;>
    simp only [MerkleReadback.advanceWindow,eq,Bind.bind,pure,Option.bind_eq_some_iff] at h
  all_goals
    obtain ⟨_,_,out⟩ := h
    cases out
    rfl

/-- Erasure is valid also when early disagreement and later bad
authentication coexist. Both erase to none, but the reports differ. -/
theorem batch_value (i : Nat) (ctx : Context) (base : State) (j : Nat)
    (qs : List Query) (w : Window) :
    (batch i ctx base j qs w).value = DenseWhir.opens ctx qs w := by
  induction qs generalizing j w with
  | nil =>
    simp only [batch,collect,next_value,ret_value,Option.bind_some,review,clear_value]
  | cons q qs ih =>
    rw [MerkleReadback.opens_cons]
    simp only [batch,collect,next_value,one_value,ret_value]
    cases DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack with
    | none => rfl
    | some pair =>
      obtain ⟨data,t⟩ := pair
      simp only [Option.bind_some]
      cases ha : MerkleReadback.advanceWindow ctx q w data t with
      | none =>
        cases (collect i ctx base (j+1) qs t).value with
        | none => rfl
        | some rest => simp only [Option.bind_some,review_cons,ha,Option.bind_none]
      | some u =>
        rw [Option.bind_some,← ih (j+1) u]
        simp only [batch,next_value,advanced ha]
        cases (collect i ctx base (j+1) qs t).value with
        | none => rfl
        | some rest => simp only [Option.bind_some,review_cons,ha]

theorem collected {ctx : Context} {qs : List Query} {s t : Stack} {hs : List Hit}
    (i j : Nat) (base : State) (hist : DensePaths.History ctx qs s t hs) :
    collect i ctx base j qs s = ⟨hs.map (hitMove ctx),.ok (hs,t)⟩ := by
  induction hist generalizing j with
  | nil => rfl
  | cons step _ ih =>
    simp only [collect,one,MerkleReadback.attempt_result,step,Run.next,ih,
      ret,Run.prepend,List.map_cons,List.append_nil,List.cons_append,List.nil_append]

theorem collected_history {ctx : Context} {qs : List Query} {s t : Stack}
    {i j : Nat} {base : State} {hs : List Hit}
    (ok : (collect i ctx base j qs s).value = some (hs,t)) :
    DensePaths.History ctx qs s t hs := by
  induction qs generalizing s hs j with
  | nil =>
    change some ([],s) = some (hs,t) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact .nil
  | cons q qs ih =>
    simp only [collect,next_value,one_value,ret_value,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨data,u⟩,step,⟨tail,last⟩,rest,eq⟩ := ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact .cons step (ih rest)

theorem review_empty (i : Nat) (ctx : Context) (base : State) (j : Nat)
    (hs : List Hit) (w : Window) : (review i ctx base j hs w).moves = [] := by
  induction hs generalizing j w with
  | nil =>
    rw [review,clear]
    cases DenseWhir.opens ctx [] w <;> rfl
  | cons h hs ih =>
    rw [review]
    cases MerkleReadback.advanceWindow ctx h.q w h.data h.after with
    | none => cases ctx.finalCoeffs <;> rfl
    | some => exact ih _ _

/-- No continuation executes after an authentication failure. -/
theorem authentication_priority {i j : Nat} {ctx : Context} {base : State}
    {qs : List Query} {w : Window} {d : Halt}
    (failed : (collect i ctx base j qs w.stack).out = .error d) :
    batch i ctx base j qs w = ⟨(collect i ctx base j qs w.stack).moves,.error d⟩ := by
  unfold batch
  exact stopped _ _ failed

theorem batch_history {ctx : Context} {qs : List Query} {w : Window}
    {t : Stack} {hs : List Hit} (i j : Nat) (base : State)
    (hist : DensePaths.History ctx qs w.stack t hs) :
    batch i ctx base j qs w =
      ⟨hs.map (hitMove ctx),(review i ctx {base with c := t.c} j hs w).out⟩ := by
  simp only [batch,collected i j base hist,Run.next,Run.prepend,review_empty,List.append_nil]

/-- Exact first error test, with the comparison order witnessed by the
prefix of hits that passed. No search by equality of digests. -/
inductive First (ctx : Context) :
    List Hit → Window → Nat → Query → Prop where
  | here {h : Hit} {hs : List Hit} {w : Window} :
    MerkleReadback.advanceWindow ctx h.q w h.data h.after = none →
    First ctx (h::hs) w 0 h.q
  | later {h : Hit} {hs : List Hit} {w u : Window} {n : Nat} {q : Query} :
    MerkleReadback.advanceWindow ctx h.q w h.data h.after = some u →
    First ctx hs u n q → First ctx (h::hs) w (n+1) q

theorem first_index {ctx : Context} {hs : List Hit} {w : Window} {n : Nat} {q : Query}
    (hit : First ctx hs w n q) : (hs.map Hit.q)[n]? = some q := by
  induction hit with
  | here => rfl
  | later _ _ ih => simpa only [List.map_cons,List.getElem?_cons_succ] using ih

theorem first_stop {ctx : Context} {hs : List Hit} {w : Window} {n : Nat} {q : Query}
    {cs : List Ext.Elem} (final : ctx.finalCoeffs = some cs)
    (hit : First ctx hs w n q) (i j : Nat) (t : State) :
    review i ctx t j hs w = stop {site := .agreement i (j+n) q, state := t} := by
  induction hit generalizing j with
  | here bad => simp only [review,bad,final,Nat.add_zero]
  | @later h hs w u n q ok _ ih =>
    rw [review,ok]
    simpa only [show j+1+n = j+(n+1) by omega] using ih (j+1)

theorem agreement_stop {ctx : Context} {qs : List Query} {hs : List Hit}
    {w : Window} {t : Stack} {n : Nat} {q : Query} {cs : List Ext.Elem}
    (final : ctx.finalCoeffs = some cs) (hist : DensePaths.History ctx qs w.stack t hs)
    (hit : First ctx hs w n q) (i : Nat) (base : State) :
    batch i ctx base 0 qs w =
      ⟨hs.map (hitMove ctx),.error {site := .agreement i n q, state := {base with c := t.c}}⟩ ∧
    qs[n]? = some q := by
  constructor
  · rw [batch_history i 0 base hist,first_stop final hit,Nat.zero_add]
    all_goals rfl
  · rw [← (DensePaths.queries hist).1]
    exact first_index hit

/-- The diagnostic itself forces completion of all authentications.
There is no premise that a preassembled successful batch exists. -/
theorem nonagreement (i j : Nat) (ctx : Context) (base : State) (q : Query)
    (s : Stack) (a : Attempt) (k n : Nat) (x : Query) :
    (authEnd i j ctx base q s a).site ≠ .agreement k n x := by
  cases a with
  | guardFailed => simp only [authEnd]; split <;> intro h <;> contradiction
  | cacheFailed => intro h; contradiction
  | followed xs w =>
    simp only [authEnd]
    cases w.stop <;> intro h <;> contradiction

theorem collect_error {ctx : Context} {qs : List Query} {s : Stack}
    {i j : Nat} {base : State} {d : Halt}
    (err : (collect i ctx base j qs s).out = .error d) :
    ∃ k q u a, d = authEnd i k ctx base q u a := by
  induction qs generalizing j s with
  | nil =>
    change Except.ok ([],s) = (Except.error d : Except Halt (List Hit × Stack)) at err
    contradiction
  | cons q qs ih =>
    simp only [collect,one,MerkleReadback.attempt_result] at err
    cases ha : DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) s with
    | none =>
      rw [ha] at err
      exact ⟨j,q,s,_,(Except.error.inj err).symm⟩
    | some pair =>
      obtain ⟨data,u⟩ := pair
      rw [ha] at err
      simp only [Run.next,Run.prepend] at err
      cases hc : (collect i ctx base (j+1) qs u).out with
      | error other =>
        rw [hc] at err
        have eq : other = d := Except.error.inj err
        subst other
        exact ih hc
      | ok rest =>
        rw [hc] at err
        contradiction

theorem review_error {i j : Nat} {ctx : Context} {t : State}
    {hs : List Hit} {w : Window} {d : Halt} {n : Nat} {q : Query}
    (err : (review i ctx t j hs w).out = .error d) (whereAt : d.site = .agreement i n q) :
    ∃ k, n = j+k ∧ First ctx hs w k q ∧ d.state = t ∧ d.fragment = [] ∧ d.rows = [] := by
  induction hs generalizing j w with
  | nil =>
    rw [review,clear] at err
    cases hc : DenseWhir.opens ctx [] w with
    | none =>
      rw [hc] at err
      have eq : ({site := .unknown i "uncleared stack", state := {t with c := w.stack.c}} : Halt) = d := Except.error.inj err
      subst d
      contradiction
    | some u => rw [hc] at err; contradiction
  | cons h hs ih =>
    rw [review] at err
    cases ha : MerkleReadback.advanceWindow ctx h.q w h.data h.after with
    | none =>
      rw [ha] at err
      cases hf : ctx.finalCoeffs with
      | none =>
        rw [hf] at err
        have eq : ({site := .unknown i "weight", state := t} : Halt) = d := Except.error.inj err
        subst d
        contradiction
      | some cs =>
        rw [hf] at err
        have eq : ({site := .agreement i j h.q, state := t} : Halt) = d := Except.error.inj err
        subst d
        change Site.agreement i j h.q = Site.agreement i n q at whereAt
        cases whereAt
        exact ⟨0,rfl,.here ha,rfl,rfl,rfl⟩
    | some u =>
      rw [ha] at err
      obtain ⟨k,eq,bad,rest⟩ := ih (j := j+1) (w := u) err
      exact ⟨k+1,by omega,.later ha bad,rest⟩

theorem agreement_history {i : Nat} {ctx : Context} {base : State}
    {qs : List Query} {w : Window} {d : Halt} {n : Nat} {q : Query}
    (err : (batch i ctx base 0 qs w).out = .error d) (atQ : d.site = .agreement i n q) :
    ∃ hs t, DensePaths.History ctx qs w.stack t hs ∧ First ctx hs w n q ∧
      (batch i ctx base 0 qs w).moves = hs.map (hitMove ctx) ∧
      d.state = {base with c := t.c} ∧ d.fragment = [] ∧ d.rows = [] := by
  cases hc : (collect i ctx base 0 qs w.stack).out with
  | error other =>
    rw [authentication_priority (w := w) hc] at err
    have eq : other = d := Except.error.inj err
    subst other
    obtain ⟨k,x,u,a,rfl⟩ := collect_error hc
    exact False.elim (nonagreement i k ctx base x u a i n q atQ)
  | ok p =>
    obtain ⟨hs,t⟩ := p
    have ok : (collect i ctx base 0 qs w.stack).value = some (hs,t) := by
      rw [Run.value,hc]
    have hist := collected_history ok
    rw [batch_history i 0 base hist] at err
    obtain ⟨k,eq,bad,rest⟩ := review_error (t := {base with c := t.c}) (ctx := ctx)
      (j := 0) (w := w) (hs := hs) err atQ
    rw [Nat.zero_add] at eq
    subst k
    refine ⟨hs,t,hist,bad,?_,rest⟩
    rw [batch_history i 0 base hist]


def lastRound : Round := ⟨3,19,0,17,23,14,13,2,17⟩

theorem pinned :
    DenseWhir.schedule[5]? = some lastRound ∧ DenseWhir.schedule.length = 6 ∧
    DensePaths.length lastRound = 48 ∧ ActionReadback.leafWidth lastRound = 3 ∧
    lastRound.width-4 = 10 ∧ MerkleReadback.multi lastRound = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem single_counts {ctx : Context} {qs : List Query} {hs : List Hit} {s t : Stack}
    (hist : DensePaths.History ctx qs s t hs) (small : ctx.r.queries < 32) :
    let vs := hs.map (MerkleReadback.visit ctx.r ctx.cap)
    MerkleReadback.parents vs = hs.length * (ctx.r.width-4) ∧
    MerkleReadback.reused vs = 0 := by
  induction hist with
  | nil => exact ⟨(Nat.zero_mul _).symm,rfl⟩
  | @cons s u t q qs data hs step _ ih =>
    let h : Hit := ⟨q,s,qs.head?.map Query.tree,data,u⟩
    have valid : h.checked ctx := step
    obtain ⟨len,pop,_⟩ := MerkleReadback.visit_single valid small
    obtain ⟨left,right⟩ := ih
    change MerkleReadback.parents (MerkleReadback.visit ctx.r ctx.cap h ::
        hs.map (MerkleReadback.visit ctx.r ctx.cap)) = (hs.length+1)*(ctx.r.width-4) ∧
      MerkleReadback.reused (MerkleReadback.visit ctx.r ctx.cap h ::
        hs.map (MerkleReadback.visit ctx.r ctx.cap)) = 0
    simp only [MerkleReadback.parents,MerkleReadback.reused,List.map_cons,List.sum_cons,
      len,pop,Nat.zero_add,Nat.succ_mul] at left right ⊢
    exact ⟨by rw [left,Nat.add_comm],right⟩

theorem moves_auth (ctx : Context) (hs : List Hit) (rs : Words) (offset : Nat) :
    let ms := hs.map (hitMove ctx)
    let vs := hs.map (MerkleReadback.visit ctx.r ctx.cap)
    CompressionOrder.blocks rs offset ms = MerkleReadback.rows vs ∧
    CompressionOrder.payload ms = MerkleReadback.wire vs ∧
    CompressionOrder.events ms = [] := by
  induction hs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h hs ih =>
    obtain ⟨rows,words,ev⟩ := ih
    simp only [List.map_cons,hitMove,CompressionOrder.blocks,CompressionOrder.Move.rows,
      CompressionOrder.Move.width,Nat.add_zero,CompressionOrder.payload,CompressionOrder.events,
      List.flatMap_cons,CompressionOrder.Move.words,CompressionOrder.Move.events,List.nil_append,
      MerkleReadback.rows,MerkleReadback.wire] at rows words ev ⊢
    exact ⟨by rw [rows],by rw [words],ev⟩

/-- The constants apply on any complete final authentication pass,
including those followed by rejected agreement or constraint. -/
theorem last_counts {ctx : Context} {raw : Words} {hs : List Hit} {s t : Stack}
    (hist : DensePaths.History ctx (DenseWhir.ordered ctx.r raw) s t hs)
    (last : ctx.r = lastRound) (well : DenseSavedWidth.Well s) :
    let vs := hs.map (MerkleReadback.visit ctx.r ctx.cap)
    hs.length = 23 ∧ (hs.map fun h => h.q.input).Perm (List.range 23) ∧
    MerkleReadback.parents vs = 230 ∧ MerkleReadback.reused vs = 0 ∧
    (MerkleReadback.rows vs).length = 299 ∧ (MerkleReadback.wire vs).length = 2944 ∧
    MerkleReadback.Slice s.c t.c (MerkleReadback.wire vs) := by
  obtain ⟨perm,size,_⟩ := DensePaths.occurrence hist
  obtain ⟨par,pop⟩ := single_counts hist (by rw [last]; decide)
  obtain ⟨cut,tot⟩ := MerkleReadback.history hist well
  have nr := tot.size
  have nw := tot.consumption
  rw [last] at size perm
  have count : hs.length = 23 := size
  have depth : ctx.r.width-4 = 10 := by rw [last]; rfl
  have leaves : DensePaths.length ctx.r = 48 := by rw [last]; rfl
  have blocks : ActionReadback.leafWidth ctx.r = 3 := by rw [last]; rfl
  rw [count,depth] at par
  rw [count,blocks,par] at nr
  rw [count,leaves,pop,par] at nw
  exact ⟨count,perm,par,pop,nr,nw,cut⟩

theorem agreement_consumption {i : Nat} {ctx : Context} {base : State}
    {raw : Words} {w : Window} {d : Halt} {n : Nat} {q : Query}
    (err : (batch i ctx base 0 (DenseWhir.ordered ctx.r raw) w).out = .error d)
    (atQ : d.site = .agreement i n q) (last : ctx.r = lastRound)
    (well : DenseSavedWidth.Well w.stack) (rs : Words) (offset : Nat) :
    let ms := (batch i ctx base 0 (DenseWhir.ordered ctx.r raw) w).moves
    ms.length = 23 ∧ (DenseWhir.ordered ctx.r raw)[n]? = some q ∧
    (CompressionOrder.blocks rs offset ms).length = 299 ∧
    (CompressionOrder.payload ms).length = 2944 ∧
    MerkleReadback.Slice w.stack.c d.state.c (CompressionOrder.payload ms) ∧
    CompressionOrder.events ms = [] ∧ d.fragment = [] ∧ d.rows = [] := by
  obtain ⟨hs,t,hist,bad,moves,state,fragment,rows⟩ := agreement_history err atQ
  obtain ⟨count,_,_,_,nr,nw,cut⟩ := last_counts hist last well
  obtain ⟨rb,pb,eb⟩ := moves_auth ctx hs rs offset
  have idx := first_index bad
  rw [(DensePaths.queries hist).1] at idx
  dsimp only
  rw [moves,List.length_map,state,rb,pb]
  exact ⟨count,idx,nr,nw,cut,eb,fragment,rows⟩

/-! The first five windows can update the accumulator at each hit.
They do not run a final agreement test. -/
def window (i : Nat) (ctx : Context) (base : State) :
    Nat → List Query → Window → Run Window
  | _,[],w => clear i ctx base w
  | j,q::qs,w =>
    (one i j ctx base q qs w.stack).next fun p =>
      match MerkleReadback.advanceWindow ctx q w p.1 p.2 with
      | none => unknown i {base with c := p.2.c} "intermediate correction"
      | some u => window i ctx base (j+1) qs u

theorem window_value (i : Nat) (ctx : Context) (base : State) (j : Nat)
    (qs : List Query) (w : Window) :
    (window i ctx base j qs w).value = DenseWhir.opens ctx qs w := by
  induction qs generalizing j w with
  | nil => exact clear_value _ _ _ _
  | cons q qs ih =>
    rw [window,next_value,one_value,MerkleReadback.opens_cons]
    cases DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack with
    | none => rfl
    | some p =>
      obtain ⟨data,t⟩ := p
      simp only [Option.bind_some]
      cases MerkleReadback.advanceWindow ctx q w data t with
      | none => rfl
      | some u => exact ih (j+1) u

abbrev Acc := Fold × List Ext.Elem

def foldStep (i j bits : Nat) (a : Acc) : Run Acc :=
  let f := a.1
  match f.z with
  | [] => unknown i f.s "fold point"
  | z::zs =>
    (quadratic i j bits f.s f.claim).next fun p =>
      let alpha := p.2.2
      let g := {f with s := p.1, claim := p.2.1, z := zs,
                       scale := Ext.mul f.scale (Gkr.equalityFactor z alpha),
                       entries := f.entries.map (DenseWhir.advance alpha)}
      ret (g,a.2 ++ [alpha])

def folds (i bits : Nat) : List Nat → Acc → Run Acc
  | [],a => ret a
  | j::js,a => (foldStep i j bits a).next (folds i bits js)

theorem bind_pair {p : Option (α × β)} {f g : α × β → Option γ}
    (h : ∀ a b, f (a,b) = g (a,b)) : p.bind f = p.bind g := by
  cases p with
  | none => rfl
  | some pair => obtain ⟨a,b⟩ := pair; exact h a b

theorem foldStep_value (i j bits : Nat) (a : Acc) :
    (foldStep i j bits a).value = DenseWhir.foldOne bits a := by
  obtain ⟨f,xs⟩ := a
  cases hz : f.z with
  | nil =>
    simp only [foldStep,hz,unknown_value,DenseWhir.foldOne]

  | cons z zs =>
    simp only [foldStep,hz,next_value,quadratic_value,ret_value,DenseWhir.foldOne,Bind.bind,pure]

theorem folds_value (i bits : Nat) (js : List Nat) (a : Acc) :
    (folds i bits js a).value =
      js.foldlM (fun p _ => DenseWhir.foldOne bits p) a := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    simp only [folds,next_value,foldStep_value,ih,List.foldlM_cons,Bind.bind]

theorem endpoint_fold {f : Fold} {z : Ext.Elem} {zs as' : List Ext.Elem}
    {i j bits : Nat} {js : List Nat} (point : f.z = z::zs)
    (req : request f.s f.claim = true)
    (full : DenseGkr.fields (f.s.c.tape.take 18) 18 = true)
    (bad : Ext.equal f.claim (DenseWhir.endpoints (f.s.c.tape.take 18)) = false) :
    folds i bits (j::js) (f,as') = stop (endpointHalt i j f.s) := by
  simp only [folds,foldStep,point,endpoint_first i j bits f.s f.claim req full bad]
  all_goals rfl

def update (i : Nat) (r : Round) (f : Fold) (alphas : List Ext.Elem) : Run Fold :=
  (commit i f.s 128 false).next fun cap =>
    (gate i cap.2 r.oodBits 1).next fun outside =>
      (commit i outside.2 6 true).next fun value =>
        (gate i value.2 r.queryBits r.blocks).next fun raw =>
          (fresh i raw.2).next fun freshPair =>
            let delta := freshPair.1
            let s := freshPair.2
            let weights := ((Whir.powers delta (r.queries+2)).drop 2).toArray
            let ctx := Context.mk r f.cap f.gamma alphas (DenseWhir.tensor alphas) weights none
            let start : Window := ⟨{c := s.c},Ext.mul (Ext.get value.1 0) delta,
              ⟨DenseWhir.field outside.1,delta⟩::f.entries⟩
            (window i ctx s 0 (DenseWhir.ordered r raw.1) start).next fun w =>
              ret {f with s := {s with c := w.stack.c}, claim := Ext.add f.claim w.correction,
                          entries := w.entries, cap := cap.1}

theorem update_value (i : Nat) (r : Round) (f : Fold) (alphas : List Ext.Elem) :
    (update i r f alphas).value = DenseWhir.update r f alphas := by
  simp only [update,next_value,commit_value,gate_value,fresh_value,window_value,
    ret_value,DenseWhir.update,Bind.bind,pure]

def finalTest (i : Nat) (f : Fold) (s : State) (coeff : List Ext.Elem) : Run Fold :=
  match f.z with
  | [z] =>
    if f.entries.length == 576 then
      if Ext.equal (DenseWhir.expected z f.scale f.entries coeff) f.claim then
        ret {f with s}
      else stop {site := .constraint i, state := s}
    else unknown i s "final entries"
  | _ => unknown i s "final point"

def testOption (f : Fold) (s : State) (coeff : List Ext.Elem) : Option Fold := do
  let [z] := f.z | none
  guard (f.entries.length == 576 &&
    Ext.equal (DenseWhir.expected z f.scale f.entries coeff) f.claim)
  return {f with s}

theorem finalTest_value (i : Nat) (f : Fold) (s : State) (coeff : List Ext.Elem) :
    (finalTest i f s coeff).value = testOption f s coeff := by
  unfold finalTest testOption
  cases f.z with
  | nil => rfl
  | cons z zs =>
    cases zs with
    | cons => rfl
    | nil =>
      cases he : (f.entries.length == 576) <;>
        cases hv : Ext.equal (DenseWhir.expected z f.scale f.entries coeff) f.claim <;>
        simp only [hv,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,
          ret_value,stop_value,unknown_value,guard,Bind.bind,pure,Option.bind_some]
      all_goals rfl

def finish (i : Nat) (r : Round) (f : Fold) (alphas : List Ext.Elem) : Run Fold :=
  (commit i f.s 12 true).next fun mon =>
    (gate i mon.2 r.queryBits r.blocks).next fun draw =>
      let s := draw.2
      let coeff := Ext.group 2 mon.1
      let ctx := Context.mk r f.cap f.gamma alphas (DenseWhir.tensor alphas) #[] (some coeff)
      (batch i ctx s 0 (DenseWhir.ordered r draw.1) ⟨{c := s.c},Ext.zero,[]⟩).next fun w =>
        finalTest i f {s with c := w.stack.c} coeff

theorem finish_value (i : Nat) (r : Round) (f : Fold) (alphas : List Ext.Elem) :
    (finish i r f alphas).value = DenseWhir.finish r f alphas := by
  simp only [finish,next_value,commit_value,gate_value,batch_value,finalTest_value,
    DenseWhir.finish,Bind.bind,pure]
  all_goals
    apply bind_pair
    intro xs u
    apply bind_pair
    intro raw s
    rfl

def round (i : Nat) (a : Fold) (r : Round) : Run Fold :=
  (folds i r.foldBits (List.range r.folds) (a,[])).next fun p =>
    if r.oodBits = 0 then finish i r p.1 p.2 else update i r p.1 p.2

theorem round_value (i : Nat) (a : Fold) (r : Round) :
    (round i a r).value = DenseWhir.round a r := by
  simp only [round,next_value,folds_value,DenseWhir.round,Bind.bind]
  apply bind_pair
  intro f alphas
  by_cases h : r.oodBits = 0
  · simp only [h,↓reduceIte,finish_value]
  · simp only [h,↓reduceIte,update_value]

def series : Nat → List Round → Fold → Run Fold
  | _,[],a => ret a
  | i,r::rs,a => (round i a r).next (series (i+1) rs)

theorem series_value (i : Nat) (rs : List Round) (a : Fold) :
    (series i rs a).value = rs.foldlM DenseWhir.round a := by
  induction rs generalizing i a with
  | nil => rfl
  | cons r rs ih =>
    simp only [series,next_value,round_value,ih,List.foldlM_cons,Bind.bind]

/-! Re-enter through exactly the same owner, memory draw, GKR and
batching path. A stopped input need not have the successful file lengths.
A failure before this boundary has no certified WHIR prefix here. -/

def owner (x : Data) : Option View := do
  let v ← App.decode x.owner
  let r ← readRun (bytesOf x.memStarts) (bytesOf x.memEvents)
  guard (Masks.TopOK v.tops &&
    checkedDraw (App.seed v) r (bytesOf x.memStarts) (bytesOf x.memEvents) x.challenges)
  return v

def headMoves (v : View) (e tape : Words) (lo hi : Word) (g : DenseGkr.State) : List Move :=
  let f : DenseAbsorbs.Frame := ⟨DenseAbsorbs.incoming v e lo hi,tape.drop 138,3⟩
  let lookup := Event.work (DenseGkr.incoming v e) lo hi 0 2
  let mix := Event.work g.layer.seed (atWord g.rest.tape 0) (atWord g.rest.tape 1) 11 1
  (lookup :: (ConcreteActions.generate f DenseAbsorbs.plan ++ [mix])).map Move.tx

def execute (x : Data) (v : View) : Option (Run Fold) := do
  let g ← DenseWhir.front v x.challenges (ActionReadback.reference x)
    x.proof x.requests x.reads x.actions
  let lo ← x.proof[136]?
  let hi ← x.proof[137]?
  let f ← DenseWhir.begin? v x.challenges lo hi g
  return (series 0 DenseWhir.schedule f).prepend (headMoves v x.challenges x.proof lo hi g)

theorem prepend_value (ms : List Move) (r : Run α) : (r.prepend ms).value = r.value := rfl

attribute [local irreducible] DenseWhir.front DenseWhir.begin? DenseWhir.schedule headMoves

theorem execute_value (x : Data) (v : View) :
    (execute x v).bind Run.value =
      DenseWhir.replay v x.challenges (ActionReadback.reference x)
        x.proof x.requests x.reads x.actions := by
  simp only [execute,DenseWhir.replay,Bind.bind,pure,Option.bind_assoc,Option.bind_some,
    prepend_value,series_value]

attribute [local irreducible] DenseWhir.replay

theorem entered {x : Data} {v : View} {f : Fold} (h : ActionReadback.Entered x v f) :
    owner x = some v ∧ ∃ p, execute x v = some p ∧ p.out = .ok f := by
  obtain ⟨r,mem,test⟩ := h.memory
  constructor
  · simp only [owner,h.owner,mem,test,guard,↓reduceIte,Bind.bind,pure,Option.bind_some]
  · obtain ⟨p,go,ok⟩ := Option.bind_eq_some_iff.mp ((execute_value x v).trans h.replay)
    refine ⟨p,go,?_⟩
    unfold Run.value at ok
    split at ok <;> try contradiction
    rename_i a ha
    cases ok
    exact ha

theorem stopped_replay {x : Data} {v : View} {p : Run Fold} {d : Halt}
    (go : execute x v = some p) (err : p.out = .error d) :
    DenseWhir.replay v x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions = none := by
  rw [← execute_value,go,Option.bind_some,Run.value,err]

/-! Independent cursor audit. Only the completed moves are matched to
frames, read records and job keys. The terminal proof-only fragment is
then charged once. Do not match an attempted cap as a successful visit.
Neither the audit nor the driver takes a successful inventory as input. -/

def chain : Seed → List Event → Seed → Bool
  | a,[],b => b.words == a.words
  | a,e::es,b => e.input.words == a.words && chain (e.next Blake.hashes) es b

theorem seed_eq (a b : Seed) : (a.words == b.words) = true ↔ a = b := by
  cases a
  cases b
  simp only [beq_iff_eq,Seed.mk.injEq]

theorem chain_iff (a : Seed) (es : List Event) (b : Seed) :
    chain a es b = true ↔ ConcreteActions.Follows Blake.hashes a es b := by
  induction es generalizing a with
  | nil => exact seed_eq _ _
  | cons e es ih =>
    rw [chain,Bool.and_eq_true,seed_eq,ih,ConcreteActions.Follows]

def positions : Nat → Nat → List Move → Bool
  | _,_,[] => true
  | i,j,.tx e::ms =>
    positions (i+(CompressionOrder.body e).length) (j+e.slot.ticks) ms
  | i,j,.auth v::ms =>
    v.pos == i && v.prior == j && positions (i+v.payload.length) j ms

theorem positions_iff (i j : Nat) (ms : List Move) :
    positions i j ms = true ↔ CompressionOrder.Tagged i j ms := by
  induction ms generalizing i j with
  | nil => simp [positions,CompressionOrder.Tagged]
  | cons m ms ih =>
    cases m <;> simp only [positions,CompressionOrder.Tagged,Bool.and_eq_true,
      beq_iff_eq,ih,and_assoc]

def transfer (v : View) (x : Data) (ms : List Move) (s : State) : Bool :=
  let es := CompressionOrder.events ms
  chain (DenseGkr.incoming v x.challenges) es s.seed &&
    s.c.prior == ConcreteActions.ticks es &&
    x.actions == ConcreteActions.wire (ConcreteActions.stamp Blake.hashes 0 es) ++ s.c.actions &&
    x.reads == es.flatMap (Event.read Blake.hashes) ++ s.c.reads &&
    s.history.reverse == es.flatMap Event.jobs

theorem transfer_span {v : View} {x : Data} {ms : List Move} {s : State}
    (ok : transfer v x ms s = true) :
    ConcreteActions.Span
      (CompressionOrder.origin v x.challenges x.proof x.requests x.reads x.actions)
      (CompressionOrder.events ms) s := by
  simp only [transfer,Bool.and_eq_true,chain_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨path,prior⟩,ha⟩,hr⟩,jobs⟩ := ok
  refine ⟨path,?_,ha,hr,jobs⟩
  change s.c.prior = 0 + _
  rw [Nat.zero_add,prior]

def callCount (x : Data) (s : State) := x.requests.length - s.c.calls.length

def audit (v : View) (x : Data) (ms : List Move) (d : Halt) : Bool :=
  let c := d.state.c
  let n := callCount x d.state
  transfer v x ms d.state &&
    positions 136 0 ms &&
    ms.map Move.op == CompressionOrder.program.take ms.length &&
    x.proof.take 136 == v.tops ++ v.init &&
    x.proof.drop 136 == CompressionOrder.payload ms ++ (d.fragment ++ c.tape) &&
    c.pos == CompressionOrder.proofBase ms + d.fragment.length &&
    x.requests == x.requests.take n ++ c.calls && n % 14 == 0

structure Cut (v : View) (x : Data) (ms : List Move) (d : Halt) : Prop where
  span : ConcreteActions.Span
    (CompressionOrder.origin v x.challenges x.proof x.requests x.reads x.actions)
    (CompressionOrder.events ms) d.state
  anchors : CompressionOrder.Tagged 136 0 ms
  schedule : ms.map Move.op = CompressionOrder.program.take ms.length
  headWords : x.proof.take 136 = v.tops ++ v.init
  tape : x.proof.drop 136 = CompressionOrder.payload ms ++ (d.fragment ++ d.state.c.tape)
  position : d.state.c.pos = CompressionOrder.proofBase ms + d.fragment.length
  requests : x.requests = x.requests.take (callCount x d.state) ++ d.state.c.calls
  aligned : callCount x d.state % 14 = 0

theorem audited {v : View} {x : Data} {ms : List Move} {d : Halt}
    (ok : audit v x ms d = true) : Cut v x ms d := by
  simp only [audit,Bool.and_eq_true,positions_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,h⟩,j⟩ := ok
  exact ⟨transfer_span a,b,c,e,f,g,h,j⟩

theorem remaining {v : View} {x : Data} {ms : List Move} {d : Halt}
    (ok : Cut v x ms d) :
    x.proof.drop d.state.c.pos = d.state.c.tape ∧
    x.actions.drop (CompressionOrder.actionBase ms) = d.state.c.actions ∧
    x.reads.drop (CompressionOrder.readBase ms) = d.state.c.reads ∧
    x.requests.drop (callCount x d.state) = d.state.c.calls := by
  have act : x.actions = ConcreteActions.wire (ConcreteActions.stamp Blake.hashes 0
      (CompressionOrder.events ms)) ++ d.state.c.actions := ok.span.actions
  have rd : x.reads = (CompressionOrder.events ms).flatMap (Event.read Blake.hashes) ++
      d.state.c.reads := ok.span.reads
  refine ⟨?_,?_,?_,?_⟩
  · rw [ok.position,CompressionOrder.proofBase,← List.drop_drop,← List.drop_drop,
      ok.tape,List.drop_left,List.drop_left]
  · rw [CompressionOrder.actionBase,ConcreteBlocks.transcript_eq,act,List.drop_left]
  · rw [CompressionOrder.readBase,ConcreteBlocks.transcript_eq,rd,List.drop_left]
  · let n := callCount x d.state
    have len : (x.requests.take n).length = n := by
      exact List.length_take.trans (Nat.min_eq_left (show n ≤ x.requests.length from Nat.sub_le _ _))
    refine (congrArg (List.drop n) ok.requests).trans ?_
    change (x.requests.take n ++ d.state.c.calls).drop n = d.state.c.calls
    calc
      _ = (x.requests.take n ++ d.state.c.calls).drop (x.requests.take n).length := by rw [len]
      _ = _ := List.drop_left

/-- The source for the same phase order as CompressionOrder. The final
fragment can have zero rows (endpoint), a leaf only, or a leaf and a
prefix of parents. No synthetic job or clock record is appended. -/
def incoming (x : Data) (v : View) := v.tops ++ x.challenges ++ v.init

def rows (x : Data) (v : View) (ms : List Move) (d : Halt) :=
  ordinaryLog (incoming x v) ++ CompressionOrder.blocks x.reads 0 ms ++ d.rows

def phases (x : Data) (v : View) (ms : List Move) (d : Halt) : List CompressionOrder.Phase :=
  [.compress (ordinaryLog (incoming x v))] ++
    CompressionOrder.linear x.reads 0 0 ms ++ [.compress d.rows]

theorem phase_rows (x : Data) (v : View) (ms : List Move) (d : Halt) :
    (phases x v ms d).flatMap CompressionOrder.Phase.blocks = rows x v ms d := by
  simp only [phases,rows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    CompressionOrder.Phase.blocks,List.append_nil,(CompressionOrder.linear_exact x.reads 0 0 ms).1]

theorem row_count (x : Data) (v : View) (ms : List Move) (d : Halt) :
    (rows x v ms d).length = (ordinaryLog (incoming x v)).length +
      (((CompressionOrder.events ms).flatMap Event.rows).length +
      (((CompressionOrder.events ms).map Event.slot).map CompressionOrder.extra).sum +
      (MerkleReadback.rows (CompressionOrder.visits ms)).length) + d.rows.length := by
  rw [rows,List.length_append,List.length_append,CompressionOrder.blocks_count]

theorem terminal_at (x : Data) (v : View) (ms : List Move) (d : Halt) :
    (rows x v ms d).drop ((ordinaryLog (incoming x v)).length +
      (CompressionOrder.blocks x.reads 0 ms).length) = d.rows := by
  rw [rows,← List.length_append,List.drop_left]

theorem move_at (x : Data) (v : View) (pre post : List Move) (m : Move) (d : Halt) :
    let off := (ordinaryLog (incoming x v)).length +
      (CompressionOrder.blocks x.reads 0 pre).length
    let here := Move.rows x.reads (CompressionOrder.readBase pre) m
    ((rows x v (pre ++ m::post) d).drop off).take here.length = here := by
  dsimp only
  rw [rows,CompressionOrder.blocks_append,Nat.zero_add,CompressionOrder.blocks,
    List.append_assoc,List.append_assoc,List.append_assoc,← List.drop_drop,
    List.drop_left,List.drop_left,List.take_left]

theorem attempted_replay (a : Attempt) {e : ConcreteBlocks.Entry} (mem : e ∈ a.rows) :
    ConcreteBlocks.execute e.address = e.states := by
  cases a with
  | guardFailed => cases mem
  | cacheFailed => exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size mem
  | followed data w =>
    rw [Attempt.rows] at mem
    rcases List.mem_append.mp mem with leaf | path
    · exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size leaf
    · unfold MerkleReadback.internal at path
      obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp path
      exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size hit

theorem replay_rows (x : Data) (v : View) (ms : List Move) (d : Halt)
    {e : ConcreteBlocks.Entry} (mem : e ∈ rows x v ms d) :
    ConcreteBlocks.execute e.address = e.states := by
  unfold rows at mem
  rcases List.mem_append.mp mem with done | term
  · rcases List.mem_append.mp done with init | body
    · exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size init
    · exact CompressionOrder.blocks_replayed _ _ _ body
  · unfold Halt.rows at term
    split at term
    · cases term
    · exact attempted_replay _ term

/-- A missing observation never turns into a zero-operation rejection.
The unconfirmed outcome retains every computed move and the entire
terminal record, including any diagnostic whose audit failed. -/
inductive Verdict where
  | unavailable (reason : String)
  | unresolved (v : View) (p : Run Fold) (reason : String)
  | rejected (v : View) (ms : List Move) (d : Halt)
  | complete (book : CompressionOrder.Book)

def Site.known : Site → Bool
  | .unknown _ _ => false
  | _ => true

def resolve (x : Data) (v : View) (p : Run Fold) : Verdict :=
  match p.out with
  | .error d =>
    if d.site.known && audit v x p.moves d then .rejected v p.moves d
    else .unresolved v p "unsupported stop or cursor audit"
  | .ok _ =>
    match ActionReadback.prepare x with
    | none => .unresolved v p "full files or EOF"
    | some plan =>
      match CompressionOrder.check x plan with
      | none => .unresolved v p "full reconstruction"
      | some b => .complete b

def read (x : Data) : Verdict :=
  match owner x with
  | none => .unavailable "owner or memory draw"
  | some v =>
    match execute x v with
    | none => .unavailable "GKR or initial batching"
    | some p => resolve x v p

theorem rejection {x : Data} {v : View} {ms : List Move} {d : Halt}
    (selected : read x = .rejected v ms d) :
    owner x = some v ∧ execute x v = some ⟨ms,.error d⟩ ∧
    d.site.known = true ∧ Cut v x ms d ∧
    DenseWhir.replay v x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions = none := by
  unfold read at selected
  split at selected <;> try contradiction
  rename_i view hv
  split at selected <;> try contradiction
  rename_i p hp
  unfold resolve at selected
  split at selected
  · rename_i err he
    split at selected <;> try contradiction
    rename_i checks
    cases selected
    obtain ⟨known,valid⟩ := Bool.and_eq_true_iff.mp checks
    refine ⟨hv,?_,known,audited valid,stopped_replay hp he⟩
    rw [hp,← he]
  · split at selected
    · contradiction
    · split at selected <;> contradiction

/-- A full worker stream with the existing evidence forces the original
book, including all absolute draw offsets. No comparison of projections
or precomputed book is supplied by the caller. -/
theorem prepare_bound {x : Data} {p : ActionReadback.Prepared} {es : List Event}
    (h : ActionReadback.Bound x p es) : ActionReadback.prepare x = some p := by
  obtain ⟨r,mem,test⟩ := h.entry.memory
  have start : ActionReadback.enter x = some (p.view,p.fold) := by
    simp only [ActionReadback.enter,h.entry.lengths,h.entry.owner,mem,test,h.entry.replay,
      guard,↓reduceIte,Bind.bind,pure,Option.bind_some]
  obtain ⟨_,fs,inv,scan⟩ := ActionReadback.scan_complete h.entry.replay h.done
  have eq : fs = p.frames := congrArg Prod.fst
    (Option.some.inj (inv.allFrames.symm.trans h.inventory.allFrames))
  rw [eq] at scan
  simp only [ActionReadback.prepare,start,Bind.bind,Option.bind_some,h.clock,scan,h.links,
    guard,↓reduceIte,pure]

theorem full {x : Data} {bs : ActionReadback.Bytes} {y : ActionReadback.Result}
    {es : List Event} {os : List Observed.Observation}
    (h : ActionReadback.Evidence x bs y es os) :
    ∃ b, read x = .complete b ∧ CompressionOrder.Verified x bs y es os b := by
  obtain ⟨b,ok⟩ := CompressionOrder.complete h
  obtain ⟨hv,p,hp,out⟩ := entered h.bound.entry
  refine ⟨b,?_,ok⟩
  simp only [read,hv,hp,resolve,out,prepare_bound h.bound,ok.checked]

theorem complete_sound {x : Data} {b : CompressionOrder.Book} (ok : read x = .complete b) :
    ∃ p es, ActionReadback.Bound x p es ∧ CompressionOrder.check x p = some b := by
  unfold read at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  unfold resolve at ok
  split at ok
  · split at ok <;> contradiction
  · split at ok <;> try contradiction
    rename_i p pass
    split at ok <;> try contradiction
    rename_i book run
    cases ok
    obtain ⟨es,bound⟩ := ActionReadback.prepared pass
    exact ⟨p,es,bound,run⟩

/-! Prefix composition at arbitrary local folds and schedule boundaries. -/
theorem next_assoc (p : Run α) (f : α → Run β) (k : β → Run γ) :
    (p.next f).next k = p.next (fun a => (f a).next k) := by
  cases p with
  | mk ms res =>
    cases res with
    | error => rfl
    | ok a =>
      simp only [Run.next,Run.prepend]
      cases (f a).out <;> simp only [List.append_assoc]

theorem folds_append (i bits : Nat) (js ks : List Nat) (a : Acc) :
    folds i bits (js ++ ks) a = (folds i bits js a).next (folds i bits ks) := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    rw [List.cons_append,folds,folds,next_assoc]
    exact congrArg (Run.next (foldStep i j bits a)) (funext ih)

theorem series_append (i : Nat) (rs ts : List Round) (a : Fold) :
    series i (rs ++ ts) a = (series i rs a).next (series (i+rs.length) ts) := by
  induction rs generalizing i a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,series,series,next_assoc,List.length_cons,
      show i+(rs.length+1) = i+1+rs.length by omega]
    exact congrArg (Run.next (round i a r)) (funext (ih (i+1)))

theorem before_endpoint {r : Round} {a f : Fold} {z : Ext.Elem} {zs alphas : List Ext.Elem}
    {i j : Nat} {js ks : List Nat}
    (indices : List.range r.folds = js ++ j::ks)
    (run : js.foldlM (fun p _ => DenseWhir.foldOne r.foldBits p) (a,[]) = some (f,alphas))
    (point : f.z = z::zs) (req : request f.s f.claim = true)
    (full : DenseGkr.fields (f.s.c.tape.take 18) 18 = true)
    (bad : Ext.equal f.claim (DenseWhir.endpoints (f.s.c.tape.take 18)) = false) :
    round i a r = ⟨(folds i r.foldBits js (a,[])).moves,.error (endpointHalt i j f.s)⟩ := by
  have ok := (folds_value i r.foldBits js (a,[])).trans run
  rw [round,indices,folds_append,continued _ _ ok,endpoint_fold point req full bad]
  simp only [Run.prepend,Run.next,stop,List.append_nil]

theorem before_stop {i : Nat} {rs ts : List Round} {a f : Fold} {r : Round}
    {ms : List Move} {d : Halt} (run : rs.foldlM DenseWhir.round a = some f)
    (fail : round (i+rs.length) f r = ⟨ms,.error d⟩) :
    series i (rs ++ r::ts) a = ⟨(series i rs a).moves ++ ms,.error d⟩ := by
  rw [series_append,continued _ _ ((series_value i rs a).trans run),series,fail]
  all_goals rfl

theorem start_at {v : View} {x : Data} {g : DenseGkr.State} {lo hi : Word} {a : Fold}
    (go : DenseWhir.front v x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions = some g)
    (low : x.proof[136]? = some lo) (high : x.proof[137]? = some hi)
    (start : DenseWhir.begin? v x.challenges lo hi g = some a) :
    execute x v = some ((series 0 DenseWhir.schedule a).prepend
      (headMoves v x.challenges x.proof lo hi g)) ∧ a.s.c.pos = 9296 ∧ a.s.c.prior = 52 := by
  obtain ⟨_,h⟩ := DenseBatch.actual start
  refine ⟨?_,h.state⟩
  simp only [execute,go,low,high,start,Bind.bind,Option.bind_some,pure]

/-! Keep arbitrary caller-supplied identities and original inputs.
None means no recording. This is pointwise, including on a pre-existing
family of tables. It is not a sampling procedure. -/
abbrev Source := Option ActionReadback.Raw

def inspect : Source → Verdict
  | none => .unavailable "no recording"
  | some raw =>
    match ActionReadback.unpack raw with
    | none => .unavailable "malformed words"
    | some x => read x

def knownRows : Source → Option (List ConcreteBlocks.Entry)
  | none => none
  | some raw => do
    let x ← ActionReadback.unpack raw
    match read x with
    | .complete book => some book.rows
    | .rejected v ms d => some (rows x v ms d)
    | _ => none

theorem word_input (x : Data) :
    inspect (some (x.map bytesOf)) = read x ∧
    knownRows (some (x.map bytesOf)) =
      match read x with
      | .complete book => some book.rows
      | .rejected v ms d => some (rows x v ms d)
      | _ => none := by
  have packed : ActionReadback.unpack (x.map bytesOf) = some x :=
    ActionReadback.unpack_iff.mpr rfl
  constructor
  · simp only [inspect,packed]
  · simp only [knownRows,packed,Bind.bind,Option.bind_some]

def population (xs : List (α × Source)) :=
  xs.map fun p => (p,inspect p.2)

theorem retained (xs : List (α × Source)) :
    (population xs).map Prod.fst = xs ∧ (population xs).length = xs.length := by
  simp [population,Function.comp_def]

theorem at_ordinal (xs : List (α × Source)) (i : Nat) :
    (population xs)[i]? = xs[i]?.map (fun p => (p,inspect p.2)) := by
  rw [population,List.getElem?_map]

/-- There is no numeric default for an unobserved case. A sum of
occurrences of any selected row predicate is available only on a fully
covered list. Equal inputs, repeated attempts and rejected attempts
each occupy their own position. -/
def tally (test : ConcreteBlocks.Entry → Bool) : List (α × Source) → Option Nat
  | [] => some 0
  | p::ps => do
    let log ← knownRows p.2
    let n ← tally test ps
    return log.countP test + n

theorem tally_append (test : ConcreteBlocks.Entry → Bool) (xs ys : List (α × Source)) :
    tally test (xs ++ ys) = (tally test xs).bind (fun n =>
      (tally test ys).bind fun m => some (n+m)) := by
  induction xs with
  | nil =>
    cases h : tally test ys <;>
      simp only [List.nil_append,tally,h,Option.bind_some,Option.bind_none,Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append,tally,Bind.bind,pure,ih,Option.bind_assoc,Option.bind_some,
      Nat.add_assoc]

theorem uncovered (test : ConcreteBlocks.Entry → Bool) (pre post : List (α × Source))
    (p : α × Source) (missing : knownRows p.2 = none) :
    tally test (pre ++ p::post) = none := by
  rw [tally_append]
  cases tally test pre <;> simp only [tally,Bind.bind,Option.bind_some,missing,Option.bind_none]

theorem repeated (test : ConcreteBlocks.Entry → Bool) (p : α × Source) {log : List ConcreteBlocks.Entry}
    (h : knownRows p.2 = some log) :
    tally test [p,p] = some (log.countP test + log.countP test) := by
  simp only [tally,Bind.bind,pure,h,Option.bind_some,Nat.add_zero]

/-- A conservative occurrence test includes every unavailable case,
including absent attempts and malformed byte streams. -/
def possible (test : ConcreteBlocks.Entry → Bool) (s : Source) : Bool :=
  match knownRows s with
  | none => true
  | some log => log.any test

theorem coverage (test : ConcreteBlocks.Entry → Bool) (s : Source) :
    possible test s = true ↔ knownRows s = none ∨
      ∃ log, knownRows s = some log ∧ ∃ e ∈ log, test e = true := by
  cases h : knownRows s <;> simp [possible,h,List.any_eq_true]

theorem possible_at {s : Source} {log : List ConcreteBlocks.Entry} {j : Nat} {e : ConcreteBlocks.Entry}
    (test : ConcreteBlocks.Entry → Bool) (seen : knownRows s = some log)
    (atRow : log[j]? = some e) (hit : test e = true) : possible test s = true := by
  have mem : e ∈ log := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atRow
    rw [← eq]
    exact List.getElem_mem lt
  exact (coverage test s).mpr (.inr ⟨log,seen,e,mem,hit⟩)

/-- Prefix up to the first failed authentication. The last successful
hit still uses the *real* next query even when that query will fail.
Sorting a shorter request list again could change the stack decision. -/
theorem failed_path {ctx : Context} {qs : List Query} {s : Stack}
    {i j : Nat} {base : State} {d : Halt}
    (err : (collect i ctx base j qs s).out = .error d) (well : DenseSavedWidth.Well s) :
    ∃ (hs : List Hit) (q : Query) (rest : List Query) (u : Stack),
      qs = hs.map Hit.q ++ q::rest ∧
      (collect i ctx base j qs s).moves = hs.map (hitMove ctx) ∧
      MerkleReadback.Slice s.c u.c (MerkleReadback.wire
        (hs.map (MerkleReadback.visit ctx.r ctx.cap))) ∧
      DenseWhir.authenticate ctx.r ctx.cap q.tree (rest.head?.map Query.tree) u = none ∧
      d = authEnd i (j+hs.length) ctx base q u
        (MerkleReadback.attempt ctx.r ctx.cap q.tree (rest.head?.map Query.tree) u) := by
  induction qs generalizing j s with
  | nil =>
    change Except.ok ([],s) = (Except.error d : Except Halt (List Hit × Stack)) at err
    contradiction
  | cons q qs ih =>
    cases ha : DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) s with
    | none =>
      simp only [collect,one,MerkleReadback.attempt_result,ha,stop,Run.next] at err
      refine ⟨[],q,qs,s,rfl,?_,MerkleReadback.empty _,ha,(Except.error.inj err).symm⟩
      simp only [collect,one,MerkleReadback.attempt_result,ha,stop,Run.next,List.map_nil]
    | some pair =>
      obtain ⟨data,t⟩ := pair
      let h : Hit := ⟨q,s,qs.head?.map Query.tree,data,t⟩
      have valid : h.checked ctx := ha
      cases hc : (collect i ctx base (j+1) qs t).out with
      | ok a =>
        simp only [collect,one,MerkleReadback.attempt_result,ha,Run.next,hc,
          Run.prepend,ret] at err
        contradiction
      | error other =>
        simp only [collect,one,MerkleReadback.attempt_result,ha,Run.next,hc,Run.prepend] at err
        have eq : other = d := Except.error.inj err
        subst other
        obtain ⟨hs,x,rest,u,order,moves,cut,bad,last⟩ :=
          ih hc (DenseSavedWidth.authenticated ha well)
        refine ⟨h::hs,x,rest,u,?_,?_,?_,bad,?_⟩
        · exact congrArg (List.cons q) order
        · simp only [collect,one,MerkleReadback.attempt_result,ha,Run.next,hc,
            Run.prepend,moves,List.cons_append,List.nil_append,List.map_cons]
          all_goals rfl
        · exact MerkleReadback.join (MerkleReadback.one_cut valid well) cut
        · rw [List.length_cons,show j+(hs.length+1) = j+1+hs.length by omega]
          exact last

def Site.describe : Site → String
  | .endpoint i j => s!"stage {i} endpoint at local fold {j}"
  | .merkle i j q => s!"stage {i} authentication at sorted slot {j}, input {q.input}, tree {q.tree}"
  | .agreement i j q => s!"stage {i} agreement at sorted slot {j}, input {q.input}, tree {q.tree}"
  | .constraint i => s!"stage {i} final constraint"
  | .eof i pos => s!"stage {i} proof EOF at word {pos}"
  | .unknown i msg => s!"stage {i} unresolved {msg}"

def diagnostic (x : Data) (ms : List Move) (d : Halt) : String :=
  let c := d.state.c
  s!"{d.site.describe}, proof {c.pos}, request words {callCount x d.state}, " ++
  s!"actions {CompressionOrder.actionBase ms}, reads {CompressionOrder.readBase ms}, " ++
  s!"prior {c.prior}, jobs {d.state.history.length}, completed turns {ms.length}, " ++
  s!"terminal words {d.fragment.length}, terminal rows {d.rows.length}"

def summary (x : Data) : String :=
  match read x with
  | .unavailable reason => s!"UNKNOWN {reason}"
  | .unresolved _ p reason =>
    match p.out with
    | .error d => s!"UNKNOWN {reason}, candidate prefix {diagnostic x p.moves d}"
    | .ok f => s!"UNKNOWN {reason}, replay reached proof word {f.s.c.pos}"
  | .rejected v ms d =>
    s!"STOP {diagnostic x ms d}, verifier rows {(rows x v ms d).length}"
  | .complete b => "COMPLETE " ++ CompressionOrder.summary b

/-!
Driver use (Lean 4.35.0). Import NativeWorkCompressionStops and open
Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum. Keep APP_DIR
PRODUCTS_FILE COMPONENT_DIR. After unpacking x, before prepare or any
success-only length/EOF assertion, run

  IO.println (CompressionStops.summary x)

Inspect CompressionStops.read x directly for the detailed result.
For .rejected v ms d use phases x v ms d and rows x v ms d. The
failed attempt is d.partialAuth, the unconsumed cursors are d.state.c.
Use inspect with the existing ActionReadback.Raw little-endian files or
none when there is no recording. A submitted tape must be the actual
complete input for an EOF diagnostic. A truncated observation of an
unknown tape is missing evidence. Never synthesize a proof suffix or
replace a missing attempt with the next recorded one.

These are logical verifier operations. Keep the existing separate
streaming worker check and any independent call-stream comparison.
No term counts speculative worker probes as verifier compressions,
assigns production authenticity or supplies a numerical security rate.
-/

/-! Two driver-level cuts useful for negative tests. -/

theorem gate_calls {s u : State} {bits n : Nat} {raw : Words}
    (ok : DenseWhir.gate s bits n = some (raw,u)) : u.c.calls = s.c.calls := by
  simp only [DenseWhir.gate] at ok
  split at ok
  · simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    rfl
  · contradiction

def initialRound : Round := ⟨1,7,11,21,328,24,1,31,25⟩

theorem first_rejection {v : View} {x : Data} {g : DenseGkr.State} {lo hi : Word} {a : Fold}
    (go : DenseWhir.front v x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions = some g)
    (low : x.proof[136]? = some lo) (high : x.proof[137]? = some hi)
    (start : DenseWhir.begin? v x.challenges lo hi g = some a)
    (req : request a.s a.claim = true)
    (full : DenseGkr.fields (a.s.c.tape.take 18) 18 = true)
    (bad : Ext.equal a.claim (DenseWhir.endpoints (a.s.c.tape.take 18)) = false) :
    let d := endpointHalt 0 0 a.s
    execute x v = some ⟨headMoves v x.challenges x.proof lo hi g,.error d⟩ ∧
    d.state.c.pos = 9314 ∧ d.state.c.prior = 52 ∧
    d.state.c.tape = x.proof.drop 9314 ∧ d.state.c.calls = x.requests.drop 4802 ∧
    d.state.c.actions = a.s.c.actions ∧ d.state.c.reads = a.s.c.reads ∧ d.rows = [] := by
  obtain ⟨launch,pos,prior⟩ := start_at go low high start
  obtain ⟨_,init⟩ := DenseBatch.actual start
  have len : a.z.length = 24 := by rw [init.point,init.dimension]
  obtain ⟨z,zs,point⟩ : ∃ z zs, a.z = z::zs := by
    cases hz : a.z with
    | nil => rw [hz] at len; contradiction
    | cons z zs => exact ⟨z,zs,rfl⟩
  have step : round 0 a initialRound = ⟨[],.error (endpointHalt 0 0 a.s)⟩ :=
    before_endpoint (r := initialRound) (js := []) (ks := []) (j := 0)
      (a := a) (alphas := []) rfl rfl point req full bad
  obtain ⟨rs,sch⟩ : ∃ rs, DenseWhir.schedule = initialRound :: rs := by
    rw [DenseWhir.schedule]
    exact ⟨_,rfl⟩
  have calls : a.s.c.calls = g.rest.calls := gate_calls init.read
  have tape : a.s.c.tape = g.rest.tape.drop 2 := (MerkleReadback.gate_span init.read).tail
  obtain ⟨_,_,frontTape,frontCalls⟩ := DenseGkr.checked_prefix (DenseWhir.from_prefix go)
  refine ⟨?_,?_,prior,?_,?_,rfl,rfl,rfl⟩
  · rw [launch,sch,series,step]
    simp only [Run.next,Run.prepend,List.append_nil]
  · change a.s.c.pos + 18 = 9314
    rw [pos]
  · change a.s.c.tape.drop 18 = _
    rw [tape,frontTape,List.drop_drop,List.drop_drop]
  · change a.s.c.calls.drop 14 = _
    rw [calls,frontCalls,List.drop_drop]

/-- The original proof cursor and both live transcript operations fix
the start of the final batch. If it stops, the constraint and any
remaining continuation contribute no further moves. -/
def finalPass (i : Nat) (r : Round) (f : Fold) (alphas : List Ext.Elem)
    (xs raw : Words) (s : State) :=
  let ctx := Context.mk r f.cap f.gamma alphas (DenseWhir.tensor alphas) #[] (some (Ext.group 2 xs))
  batch i ctx s 0 (DenseWhir.ordered r raw) ⟨{c := s.c},Ext.zero,[]⟩

theorem final_stop {i : Nat} {r : Round} {f : Fold} {alphas : List Ext.Elem}
    {xs raw : Words} {u s : State} {d : Halt}
    (com : DenseWhir.commit f.s 12 true = some (xs,u))
    (draw : DenseWhir.gate u r.queryBits r.blocks = some (raw,s))
    (err : (finalPass i r f alphas xs raw s).out = .error d) :
    finish i r f alphas = ⟨.tx (.commit f.s.seed xs false 0) ::
      .tx (.work u.seed (atWord u.c.tape 0) (atWord u.c.tape 1) r.queryBits r.blocks) ::
      (finalPass i r f alphas xs raw s).moves,.error d⟩ ∧ s.c.pos = f.s.c.pos + 14 := by
  constructor
  · unfold finalPass at err ⊢
    simp only [finish,commit,gate,action,com,draw,Run.next,Run.prepend,err,
      List.cons_append,List.nil_append]
  · exact (MerkleReadback.together (MerkleReadback.commit_span com)
      (MerkleReadback.gate_span draw)).pos

/-- In the last window a failed review step is precisely the pinned
Horner comparison. It cannot be a missing weight or an auth failure. -/
theorem last_comparison {ctx : Context} {cs : List Ext.Elem}
    (last : ctx.r = lastRound) (final : ctx.finalCoeffs = some cs)
    (h : Hit) (w : Window) :
    MerkleReadback.advanceWindow ctx h.q w h.data h.after = none ↔
      Ext.equal (Ext.horner cs (DenseWhir.power ctx.r h.q.index))
        (Ext.dot (Ext.group (2^ctx.r.folds) h.data) ctx.monomials) = false := by
  have notBase : ctx.r.folds ≠ 1 := by rw [last]; decide
  simp only [MerkleReadback.advanceWindow,notBase,↓reduceIte,final]
  cases he : Ext.equal (Ext.horner cs (DenseWhir.power ctx.r h.q.index))
      (Ext.dot (Ext.group (2^ctx.r.folds) h.data) ctx.monomials) <;>
    simp [guard]

theorem final_agreement {i : Nat} {f : Fold} {alphas : List Ext.Elem}
    {xs raw : Words} {s : State} {d : Halt} {n : Nat} {q : Query}
    (err : (finalPass i lastRound f alphas xs raw s).out = .error d)
    (atQ : d.site = .agreement i n q) (rs : Words) (offset : Nat) :
    let ms := (finalPass i lastRound f alphas xs raw s).moves
    ms.length = 23 ∧ (DenseWhir.ordered lastRound raw)[n]? = some q ∧
    (CompressionOrder.blocks rs offset ms).length = 299 ∧
    d.state.c.pos = s.c.pos + 2944 ∧ d.state.c.tape = s.c.tape.drop 2944 ∧
    d.state.c.calls = s.c.calls ∧ d.state.c.reads = s.c.reads ∧
    d.state.c.actions = s.c.actions ∧ d.state.c.prior = s.c.prior := by
  let ctx := Context.mk lastRound f.cap f.gamma alphas (DenseWhir.tensor alphas) #[]
    (some (Ext.group 2 xs))
  let w : Window := ⟨{c := s.c},Ext.zero,[]⟩
  have well : DenseSavedWidth.Well w.stack := by
    intro a mem
    change a ∈ ([] : List (Nat × Words)) at mem
    cases mem
  obtain ⟨count,idx,blocks,len,cut,_⟩ := agreement_consumption (i := i) (ctx := ctx)
    (base := s) (raw := raw) (w := w) err atQ rfl well rs offset
  have span := cut.span
  rw [len] at span
  exact ⟨count,idx,blocks,span.pos,span.tail,cut.separate⟩

#print axioms next_value
#print axioms stopped
#print axioms continued
#print axioms next_moves
#print axioms ret_value
#print axioms stop_value
#print axioms unknown_value
#print axioms action_value
#print axioms commit_value
#print axioms gate_value
#print axioms fresh_value
#print axioms adjust_value
#print axioms endpoint_first
#print axioms endpoint_consumption
#print axioms quadratic_value
#print axioms failed_rows
#print axioms walk_spent
#print axioms attempt_spent
#print axioms one_value
#print axioms clear_value
#print axioms review_cons
#print axioms advanced
#print axioms batch_value
#print axioms collected
#print axioms collected_history
#print axioms review_empty
#print axioms authentication_priority
#print axioms batch_history
#print axioms first_index
#print axioms first_stop
#print axioms agreement_stop
#print axioms nonagreement
#print axioms collect_error
#print axioms review_error
#print axioms agreement_history
#print axioms pinned
#print axioms single_counts
#print axioms moves_auth
#print axioms last_counts
#print axioms agreement_consumption
#print axioms window_value
#print axioms bind_pair
#print axioms foldStep_value
#print axioms folds_value
#print axioms endpoint_fold
#print axioms update_value
#print axioms finalTest_value
#print axioms finish_value
#print axioms round_value
#print axioms series_value
#print axioms prepend_value
#print axioms execute_value
#print axioms entered
#print axioms stopped_replay
#print axioms seed_eq
#print axioms chain_iff
#print axioms positions_iff
#print axioms transfer_span
#print axioms audited
#print axioms remaining
#print axioms phase_rows
#print axioms row_count
#print axioms terminal_at
#print axioms move_at
#print axioms attempted_replay
#print axioms replay_rows
#print axioms rejection
#print axioms prepare_bound
#print axioms full
#print axioms complete_sound
#print axioms next_assoc
#print axioms folds_append
#print axioms series_append
#print axioms before_endpoint
#print axioms before_stop
#print axioms start_at
#print axioms word_input
#print axioms retained
#print axioms at_ordinal
#print axioms tally_append
#print axioms uncovered
#print axioms repeated
#print axioms coverage
#print axioms possible_at
#print axioms failed_path
#print axioms gate_calls
#print axioms first_rejection
#print axioms final_stop
#print axioms last_comparison
#print axioms final_agreement

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionStops
