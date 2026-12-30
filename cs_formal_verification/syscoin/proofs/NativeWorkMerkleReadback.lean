import NativeWorkActionReadback
import NativeWorkConcreteBlocks
import NativeWorkConcreteActions
import NativeWorkAppDenseWhir
import NativeWorkAppDenseGkr
import NativeWorkAppDenseBatch
import NativeWorkAppDensePaths
import NativeWorkAppDenseSavedWidth
import NativeWorkAppDensePathWidth
import NativeWorkAppDenseWireShift

/-!
Recover Merkle operations from the registered standalone component.
The pure checker is linked to ActionReadback by combined_sound and stream.
The separate inspect_merkle_readback driver checks the path reconstruction
without re-running the worker stream. Work performed by the reconstruction
itself is outside the count. No independent log of physical compression
boundaries is presumed to exist.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.MerkleReadback
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Observed (Observation)
open DenseWhir (Round Fold Stack Query digest)
open DensePaths (Hit)
open DenseSavedWidth (Well)

attribute [local irreducible] Blake.hashes Statement.hash DenseWhir.digest DenseWhir.ordered

/-! Edge.pos is the absolute proof cursor before obtaining the sibling.
A pop uses that position as a timestamp only. The implicit global ordinal
is always list position, even when two inputs or two cursors coincide. -/

structure Edge where
  pos : Nat
  popped : Bool
  node : DensePaths.Compression

def Edge.input (e : Edge) :=
  DensePaths.pair e.node.index e.node.current e.node.other

def Edge.spent (e : Edge) : Words := if e.popped then [] else e.node.other

def Edge.rows (e : Edge) := ConcreteBlocks.ordinaryLog e.input

def siblings (ps : List Edge) := ps.flatMap Edge.spent
def internal (ps : List Edge) := ps.flatMap Edge.rows
def pops (ps : List Edge) := (ps.map fun e => e.popped.toNat).sum

theorem pops_cons (e : Edge) (ps : List Edge) :
    pops (e::ps) = e.popped.toNat + pops ps := by
  simp only [pops,List.map_cons,List.sum_cons]

inductive Exit where
  | cap | deferred | duplicate | missing
  deriving DecidableEq

def lent : Exit → Nat
  | .deferred => 1
  | _ => 0

structure Walk where
  nodes : List Edge
  stop : Exit
  result : Option Stack

def Walk.push (e : Edge) (w : Walk) : Walk := {w with nodes := e :: w.nodes}

def edge (m : Bool) (l i : Nat) (d v : Words) (s : Stack) : Edge :=
  ⟨s.c.pos,DensePaths.reuse m l i s,⟨l,i,d,v⟩⟩

/-- A failing cap test retains all earlier parents. A missing sibling
does not create a parent. Defer stops immediately, before any read. -/
def walk (cap : Words) (m : Bool) (near : Option Nat) :
    Nat → Nat → Nat → Words → Stack → Walk
  | 0,l,i,d,s => ⟨[],.cap,DenseWhir.path cap m near 0 l i d s⟩
  | n+1,l,i,d,s =>
    if DensePaths.defer m near l i then
      ⟨[],.deferred,some {s with saved := (l,d)::s.saved}⟩
    else
      match DensePaths.read m l i s with
      | none => ⟨[],.missing,none⟩
      | some (v,u) =>
        Walk.push (edge m l i d v s)
          (walk cap m near n (l+1) (i/2) (digest (DensePaths.pair i d v)) u)

theorem walk_result (cap : Words) (m : Bool) (near : Option Nat)
    (n l i : Nat) (d : Words) (s : Stack) :
    (walk cap m near n l i d s).result = DenseWhir.path cap m near n l i d s := by
  induction n generalizing l i d s with
  | zero => rfl
  | succ n ih =>
    rw [walk,DensePaths.recurse]
    split
    · rfl
    · cases DensePaths.read m l i s with
      | none => rfl
      | some a =>
        obtain ⟨v,u⟩ := a
        exact ih (l+1) (i/2) (digest (DensePaths.pair i d v)) u

/-- Check the existing verifier's parent-use predicate even on a rejected
path. The executable list above also gives the order and multiplicity. -/
theorem uses (cap : Words) (m : Bool) (near : Option Nat) (n l i : Nat)
    (d : Words) (s : Stack) (z : DensePaths.Compression) :
    z ∈ (walk cap m near n l i d s).nodes.map Edge.node ↔
      DensePaths.Uses m near n l i d s z := by
  induction n generalizing l i d s with
  | zero => simp [walk,DensePaths.Uses]
  | succ n ih =>
    cases hd : DensePaths.defer m near l i with
    | true => simp [walk,hd,DensePaths.Uses]
    | false =>
      cases hr : DensePaths.read m l i s with
      | none => simp [walk,hd,hr,DensePaths.Uses]
      | some a =>
        obtain ⟨v,u⟩ := a
        simp only [walk,hd,hr,Bool.false_eq_true,↓reduceIte,Walk.push,List.map_cons,
          List.mem_cons,edge,DensePaths.Uses,eq_self,true_and]
        rw [ih]
        constructor
        · intro mem
          exact ⟨v,u,rfl,mem⟩
        · rintro ⟨w,t,eq,mem⟩
          cases eq
          exact mem

theorem single {cap d : Words} {near : Option Nat} {n l i : Nat} {s t : Stack}
    (ok : DenseWhir.path cap false near n l i d s = some t) :
    let w := walk cap false near n l i d s
    w.nodes.length = n ∧ pops w.nodes = 0 ∧ w.stop = .cap := by
  induction n generalizing l i d s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have no : ¬ DensePaths.defer false near l i = true := by simp [DensePaths.defer]
    rw [DensePaths.recurse,ite_eq_right no] at ok
    obtain ⟨⟨v,u⟩,one,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,zero,stop⟩ := ih tail
    have pop : (edge false l i d v s).popped = false := by simp [edge,DensePaths.reuse]
    dsimp only
    rw [walk,ite_eq_right no,one]
    simp [Walk.push,len,stop,pops_cons,pop,zero]

/-! A slice is exact on both sides of the cursor. In particular it
preserves requests, reads and actions without advancing any of them. -/

def Slice (a b : DenseGkr.Cursor) (ws : Words) : Prop :=
  a.tape = ws ++ b.tape ∧ b = a.skip ws.length

theorem Slice.separate {a b : DenseGkr.Cursor} {ws : Words} (cut : Slice a b ws) :
    b.calls = a.calls ∧ b.reads = a.reads ∧ b.actions = a.actions ∧ b.prior = a.prior := by
  rw [cut.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem empty (a : DenseGkr.Cursor) : Slice a a [] := by
  simp [Slice,DenseGkr.Cursor.skip]

theorem taken (a : DenseGkr.Cursor) (n : Nat) (le : n ≤ a.tape.length) :
    Slice a (a.skip n) (a.tape.take n) := by
  refine ⟨(List.take_append_drop n a.tape).symm,?_⟩
  rw [List.length_take,Nat.min_eq_left le]

theorem join {a b c : DenseGkr.Cursor} {xs ys : Words}
    (h : Slice a b xs) (k : Slice b c ys) : Slice a c (xs ++ ys) := by
  refine ⟨?_,?_⟩
  · rw [h.1,k.1,List.append_assoc]
  · rw [k.2,h.2,DensePathWidth.skip,List.length_append]

variable {m : Bool} {near : Option Nat} {n l i : Nat} {s t : Stack} {cap d v : Words}

theorem sibling (ok : DensePaths.read m l i s = some (v,t)) :
    let e := edge m l i d v s
    Slice s.c t.c e.spent ∧
    t.saved.length + e.popped.toNat = s.saved.length := by
  dsimp only [Edge.spent,edge]
  unfold DensePaths.read at ok
  split at ok
  · rename_i yes
    rw [ite_eq_left yes]
    cases he : s.saved with
    | nil => simp [he] at ok
    | cons x xs =>
      simp only [he,pure] at ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      rw [yes]
      exact ⟨empty _,rfl⟩
  · rename_i no
    rw [ite_eq_right no]
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,valid,out⟩ := ok
    split at valid <;> try contradiction
    rename_i len
    simp only [beq_iff_eq,List.length_take] at len
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj out)
    have hn : DensePaths.reuse m l i s = false := by
      cases h : DensePaths.reuse m l i s with
      | false => rfl
      | true => exact (no h).elim
    rw [hn]
    exact ⟨taken _ 8 (by omega),rfl⟩

theorem edge_sizes (ok : DensePaths.read m l i s = some (v,t)) (well : Well s)
    (sz : d.length = 8) :
    let e := edge m l i d v s
    e.input.length = 16 ∧ e.rows.length = 1 ∧
      e.spent.length + 8*e.popped.toNat = 8 := by
  have other := (DenseSavedWidth.word ok well).1
  have len : (edge m l i d v s).input.length = 16 := by
    simp only [Edge.input,edge,DensePaths.pair]
    by_cases b : (i % 2 == 0) = true <;> simp [b, sz, other]
  refine ⟨len,?_,?_⟩
  · rw [Edge.rows,ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,
      ConcreteBlocks.count,len]
    all_goals decide
  · simp only [Edge.spent,edge]
    have size (b : Bool) : (if b then ([] : Words) else v).length + 8*b.toNat = 8 := by
      cases b <;> simp [other]
    exact size _

structure Accounting (s t : Stack) (m : Bool) (w : Walk) : Prop where
  tape : Slice s.c t.c (siblings w.nodes)
  inputs : ∀ e ∈ w.nodes, e.input.length = 16
  blocks : (internal w.nodes).length = w.nodes.length
  words : (siblings w.nodes).length + 8*pops w.nodes = 8*w.nodes.length
  balance : t.saved.length + pops w.nodes = s.saved.length + lent w.stop
  limit : lent w.stop ≤ m.toNat

theorem account (ok : DenseWhir.path cap m near n l i d s = some t)
    (well : Well s) (sz : d.length = 8) :
    Accounting s t m (walk cap m near n l i d s) := by
  induction n generalizing s l i d with
  | zero =>
    rw [DenseWhir.path] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨empty _,by simp [walk],rfl,rfl,rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [DensePaths.recurse] at ok
    rw [walk]
    split at ok
    · rename_i save
      rw [ite_eq_left save]
      cases ok
      have hm : m = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp save).1).2
      subst m
      exact ⟨empty _,by simp,rfl,rfl,rfl,le_refl _⟩
    · rename_i no
      obtain ⟨⟨v,u⟩,one,tail⟩ := Option.bind_eq_some_iff.mp ok
      rw [ite_eq_right no,one]
      let e := edge m l i d v s
      let w := walk cap m near n (l+1) (i/2) (digest (DensePaths.pair i d v)) u
      have a : Accounting u t m w :=
        ih tail (DenseSavedWidth.word one well).2 DenseSavedWidth.good
      obtain ⟨input,rows,words⟩ := edge_sizes one well sz
      have h : Slice s.c u.c e.spent ∧ u.saved.length + e.popped.toNat = s.saved.length :=
        sibling (d := d) one
      change Accounting s t m (Walk.push e w)
      change e.spent.length + 8*e.popped.toNat = 8 at words
      change e.rows.length = 1 at rows
      refine ⟨?_,?_,?_,?_,?_,a.limit⟩
      · change Slice s.c t.c (siblings (e::w.nodes))
        rw [siblings,List.flatMap_cons]
        exact join h.1 a.tape
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact input
        · exact a.inputs b rest
      · change (internal (e::w.nodes)).length = (e::w.nodes).length
        have eq : internal (e::w.nodes) = e.rows ++ internal w.nodes := by simp only [internal,List.flatMap_cons]
        rw [eq,List.length_append,rows,a.blocks,List.length_cons,Nat.add_comm]
      · change (siblings (e::w.nodes)).length + 8*pops (e::w.nodes) = 8*(e::w.nodes).length
        have eq : siblings (e::w.nodes) = e.spent ++ siblings w.nodes := by simp only [siblings,List.flatMap_cons]
        rw [eq,List.length_append,pops_cons,List.length_cons]
        have hw := a.words
        omega
      · change t.saved.length + pops (e::w.nodes) = s.saved.length + lent w.stop
        rw [pops_cons]
        have bal := a.balance
        have step := h.2
        omega

/-! The verifier hashes the current leaf before consulting the duplicate
cache. A cached digest is compared, never re-hashed in place of the leaf. -/

def multi (r : Round) := decide (r.queries ≥ 32)

def entry (r : Round) (s : Stack) : Stack :=
  ⟨s.c.skip (DensePaths.length r),s.saved,none⟩

def ascent (r : Round) (cap : Words) (i : Nat) (near : Option Nat) (s : Stack)
    (data : Words) : Walk :=
  let a := entry r s
  if multi r && near == some i then
    ⟨[],.duplicate,some {a with duplicate := some (i,digest data)}⟩
  else walk cap (multi r) near (r.width-4) 0 i (digest data) a

/-- Partial authentication diagnostics. No leaf on a failed field/index
guard, exactly the current leaf on a cache mismatch, and the attempted
parents up to and including a rejected cap comparison otherwise. -/
inductive Attempt where
  | guardFailed
  | cacheFailed (data : Words)
  | followed (data : Words) (path : Walk)

def Attempt.result : Attempt → Option (Words × Stack)
  | .guardFailed | .cacheFailed _ => none
  | .followed data path => path.result.bind fun t => some (data,t)

def Attempt.rows : Attempt → List ConcreteBlocks.Entry
  | .guardFailed => []
  | .cacheFailed data => ConcreteBlocks.ordinaryLog data
  | .followed data path => ConcreteBlocks.ordinaryLog data ++ internal path.nodes

def attempt (r : Round) (cap : Words) (i : Nat) (near : Option Nat) (s : Stack) :=
  let k := DensePaths.length r
  let data := s.c.tape.take k
  if DenseGkr.fields data k && i < 2^r.width then
    match s.duplicate with
    | none => Attempt.followed data (ascent r cap i near s data)
    | some old =>
      if old == (i,digest data) then Attempt.followed data (ascent r cap i near s data)
      else Attempt.cacheFailed data
  else Attempt.guardFailed

theorem follow_result (r : Round) (cap : Words) (i : Nat) (near : Option Nat)
    (s : Stack) (data : Words) :
    (Attempt.followed data (ascent r cap i near s data)).result =
    if multi r && near == some i then
      some (data,{entry r s with duplicate := some (i,digest data)})
    else (DenseWhir.path cap (multi r) near (r.width-4) 0 i (digest data)
      (entry r s)).bind fun t => some (data,t) := by
  simp only [ascent]
  split
  · rfl
  · rw [Attempt.result,walk_result]

theorem attempt_result (r : Round) (cap : Words) (i : Nat) (near : Option Nat) (s : Stack) :
    (attempt r cap i near s).result = DenseWhir.authenticate r cap i near s := by
  simp only [attempt,DenseWhir.authenticate,guard,Bind.bind,pure]
  rw [← show DensePaths.length r = (if r.folds = 1 then 64 else 6*2^r.folds) from rfl]
  split
  · cases s.duplicate with
    | none =>
      simp only [Option.bind_some,follow_result]
      all_goals rfl
    | some old =>
      simp only [Option.bind_some]
      split
      · rw [follow_result]
        all_goals rfl
      · rfl
  · rfl

variable {r : Round} {data : Words}

theorem success (ok : DenseWhir.authenticate r cap i near s = some (data,t)) :
    attempt r cap i near s = .followed data (ascent r cap i near s data) ∧
      (ascent r cap i near s data).result = some t := by
  have h := (attempt_result r cap i near s).trans ok
  have shape : ∃ xs, attempt r cap i near s = .followed xs (ascent r cap i near s xs) := by
    simp only [attempt] at h ⊢
    split at h
    · rename_i good
      rw [ite_eq_left good]
      cases hd : s.duplicate with
      | none => exact ⟨_,rfl⟩
      | some old =>
        simp only [hd] at h
        split at h
        · rename_i same
          simp only [same,↓reduceIte]
          exact ⟨_,rfl⟩
        · change none = some (data,t) at h
          contradiction
    · change none = some (data,t) at h
      contradiction
  obtain ⟨xs,eq⟩ := shape
  rw [eq,Attempt.result,Option.bind_eq_some_iff] at h
  obtain ⟨u,hit,out⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj out)
  exact ⟨eq,hit⟩

theorem accounted (ok : DenseWhir.authenticate r cap i near s = some (data,t))
    (well : Well s) :
    Accounting (entry r s) t (multi r) (ascent r cap i near s data) := by
  have result := (success ok).2
  simp only [ascent] at result ⊢
  split at result
  · rename_i copy
    rw [ite_eq_left copy]
    cases result
    exact ⟨empty _,by simp,rfl,rfl,rfl,Nat.zero_le _⟩
  · rename_i ascend
    rw [ite_eq_right ascend]
    rw [walk_result] at result
    exact account result well DenseSavedWidth.good

/-- A complete opening occurrence. Traversal order in the log and the
original draw index q.input are different coordinates. -/
structure Visit where
  round : Round
  q : Query
  near : Option Nat
  pos : Nat
  prior : Nat
  cached : Option (Nat × Words)
  data : Words
  nodes : List Edge
  stop : Exit

def visit (r : Round) (cap : Words) (h : Hit) : Visit :=
  let w := ascent r cap h.q.tree h.next h.before h.data
  ⟨r,h.q,h.next,h.before.c.pos,h.before.c.prior,h.before.duplicate,h.data,w.nodes,w.stop⟩

def Visit.payload (b : Visit) := b.data ++ siblings b.nodes
def Visit.rows (b : Visit) := ConcreteBlocks.ordinaryLog b.data ++ internal b.nodes
def batchVisits (b : DensePaths.Batch) := b.hits.map (visit b.ctx.r b.ctx.cap)
def logOf (bs : List DensePaths.Batch) := bs.flatMap batchVisits
def wire (vs : List Visit) := vs.flatMap Visit.payload
def rows (vs : List Visit) := vs.flatMap Visit.rows

theorem one_cut {ctx : DenseWhir.Context} {h : Hit} (ok : h.checked ctx)
    (well : Well h.before) :
    Slice h.before.c h.after.c (visit ctx.r ctx.cap h).payload := by
  unfold DensePaths.Hit.checked at ok
  obtain ⟨eq,_,_,bound⟩ := DensePathWidth.authenticated ok
  have leaf : Slice h.before.c (entry ctx.r h.before).c h.data := by
    rw [eq]
    exact taken _ _ (Nat.le_trans (Nat.le_add_right _ _) bound)
  exact join leaf (accounted ok well).tape

theorem visit_single {ctx : DenseWhir.Context} {h : Hit} (ok : h.checked ctx)
    (small : ctx.r.queries < 32) :
    let v := visit ctx.r ctx.cap h
    v.nodes.length = ctx.r.width-4 ∧ pops v.nodes = 0 ∧ v.stop = .cap := by
  unfold DensePaths.Hit.checked at ok
  have hit := (success ok).2
  have off : multi ctx.r = false := by simp [multi,show ¬ctx.r.queries ≥ 32 by omega]
  simp only [visit,ascent,off,Bool.false_and,Bool.false_eq_true,↓reduceIte] at hit ⊢
  rw [walk_result] at hit
  exact single hit

theorem no_ascent {ctx : DenseWhir.Context} {h : Hit} (ok : h.checked ctx)
    (on : 32 ≤ ctx.r.queries) (rep : h.next = some h.q.tree) :
    let v := visit ctx.r ctx.cap h
    v.stop = .duplicate ∧ v.nodes = [] ∧ v.rows = ConcreteBlocks.ordinaryLog h.data ∧
      h.after.duplicate = some (h.q.tree,digest h.data) := by
  unfold DensePaths.Hit.checked at ok
  have hit := (success ok).2
  have active : multi ctx.r = true := decide_eq_true on
  simp [ascent,active,rep] at hit
  have last : h.after.duplicate = some (h.q.tree,digest h.data) := by
    rw [← hit]
  simp [visit,ascent,active,rep,Visit.rows,internal,last]

def parents (vs : List Visit) := (vs.map fun b => b.nodes.length).sum
def reused (vs : List Visit) := (vs.map fun b => pops b.nodes).sum
def deferred (vs : List Visit) := (vs.map fun b => lent b.stop).sum

/-- The two independent length equations count blocks and tape words.
An eight-word pop contributes to the former only. -/
structure Totals (vs : List Visit) (before after leaves blocks allowance : Nat) : Prop where
  size : (rows vs).length = blocks + parents vs
  consumption : (wire vs).length + 8*reused vs = leaves + 8*parents vs
  stack : after + reused vs = before + deferred vs
  bound : deferred vs ≤ allowance
  full : ∀ b ∈ vs, ∀ e ∈ b.nodes, e.input.length = 16

theorem zero_totals (a : Nat) : Totals [] a a 0 0 0 :=
  ⟨rfl,rfl,rfl,le_refl _,by simp⟩

theorem add_totals {xs ys : List Visit} {a b c f g h j k u : Nat}
    (left : Totals xs a b f g h) (right : Totals ys b c j k u) :
    Totals (xs ++ ys) a c (f+j) (g+k) (h+u) := by
  obtain ⟨la,lb,lc,ld,le⟩ := left
  obtain ⟨ra,rb,rc,rd,re⟩ := right
  have eq : parents (xs ++ ys) = parents xs + parents ys := by
    simp only [parents,List.map_append,List.sum_append]
  have eq' : deferred (xs ++ ys) = deferred xs + deferred ys := by
    simp only [deferred,List.map_append,List.sum_append]
  have eq'' : reused (xs ++ ys) = reused xs + reused ys := by
    simp only [reused,List.map_append,List.sum_append]
  constructor
  · rw [show rows (xs ++ ys) = rows xs ++ rows ys by
        simp only [rows,List.flatMap_append],
      List.length_append,eq]
    omega
  · rw [show wire (xs ++ ys) = wire xs ++ wire ys by
        simp only [wire,List.flatMap_append],
      List.length_append,eq,eq'']
    omega
  · rw [eq',eq'']
    omega
  · rw [eq']
    omega
  · intro x hx
    exact (List.mem_append.mp hx).elim (le x) (re x)

theorem unit_totals {ctx : DenseWhir.Context} {h : Hit} (ok : h.checked ctx)
    (well : Well h.before) :
    Totals [visit ctx.r ctx.cap h] h.before.saved.length h.after.saved.length
      (DensePaths.length ctx.r) (ActionReadback.leafWidth ctx.r) (multi ctx.r).toNat := by
  have size := (ActionReadback.leaf_size ok).1
  unfold DensePaths.Hit.checked at ok
  have a := accounted ok well
  obtain ⟨dataEq,_,_,bound⟩ := DensePathWidth.authenticated ok
  have len : h.data.length = DensePaths.length ctx.r := by
    rw [dataEq,List.length_take,Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) bound)]
  let w := ascent ctx.r ctx.cap h.q.tree h.next h.before h.data
  constructor
  · simp only [rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,Visit.rows,
      List.length_append,parents,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero]
    change (ActionReadback.leafRows h).length + (internal w.nodes).length =
      ActionReadback.leafWidth ctx.r + w.nodes.length
    rw [size,a.blocks]
  · simp only [wire,List.flatMap_cons,List.flatMap_nil,List.append_nil,Visit.payload,
      List.length_append,parents,reused,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero]
    change h.data.length + (siblings w.nodes).length + 8*pops w.nodes =
      DensePaths.length ctx.r + 8*w.nodes.length
    rw [len,Nat.add_assoc,a.words]
  · simpa only [reused,deferred,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,visit,entry] using a.balance
  · simpa only [deferred,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,visit] using a.limit
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact a.inputs

theorem history {ctx : DenseWhir.Context} {qs : List Query} {hs : List Hit}
    (run : DensePaths.History ctx qs s t hs) (well : Well s) :
    let vs := hs.map (visit ctx.r ctx.cap)
    Slice s.c t.c (wire vs) ∧
    Totals vs s.saved.length t.saved.length (hs.length * DensePaths.length ctx.r)
      (hs.length * ActionReadback.leafWidth ctx.r) (hs.length * (multi ctx.r).toNat) := by
  induction run with
  | nil =>
    simp only [List.map_nil,List.length_nil,Nat.zero_mul]
    exact ⟨empty _,zero_totals _⟩
  | @cons s u t q qs data hs step _ ih =>
    let h : Hit := ⟨q,s,qs.head?.map Query.tree,data,u⟩
    have valid : h.checked ctx := step
    obtain ⟨cut,tot⟩ := ih (DenseSavedWidth.authenticated step well)
    have next := add_totals (unit_totals valid well) tot
    dsimp only
    rw [List.map_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    constructor
    · rw [wire,List.flatMap_cons]
      exact join (one_cut valid well) cut
    · rw [Nat.add_comm (hs.length * DensePaths.length ctx.r),
        Nat.add_comm (hs.length * ActionReadback.leafWidth ctx.r),
        Nat.add_comm (hs.length * (multi ctx.r).toNat)]
      exact next

theorem clean {ctx : DenseWhir.Context} {qs : List Query} {a b : DenseWhir.Window}
    (ok : DenseWhir.opens ctx qs a = some b) :
    b.stack.saved = [] ∧ b.stack.duplicate = none := by
  induction qs generalizing a with
  | nil =>
    simp only [DenseWhir.opens,guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,test,out⟩ := ok
    split at test <;> try contradiction
    rename_i clear
    cases out
    simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at clear
    exact clear
  | cons q qs ih =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨data,u⟩,_,step⟩ := ok
    cases h : ctx.finalCoeffs <;> simp only [h,Option.bind_eq_some_iff] at step
    all_goals
      obtain ⟨_,_,_,eq,rest⟩ := step
      cases eq
      exact ih rest

def leafWords (r : Round) := r.queries * DensePaths.length r
def credit (r : Round) := r.queries * (multi r).toNat

theorem batch {a z : Fold} {b : DensePaths.Batch} (ok : DensePaths.AtRound r a z b) :
    Slice b.start.stack.c z.s.c (wire (batchVisits b)) ∧
    Totals (batchVisits b) 0 0 (leafWords r) (ActionReadback.leafCost r) (credit r) ∧
    (batchVisits b).length = r.queries := by
  obtain ⟨_,round,_,_,initial,_,cursor,rec',_⟩ := ok
  have well : Well b.start.stack := by
    intro v mem
    rw [initial] at mem
    contradiction
  obtain ⟨cut,cost⟩ := history rec'.2 well
  have n := (DensePaths.occurrence rec'.2).2.1
  have done := (clean rec'.1).1
  rw [cursor]
  refine ⟨cut,?_,by rw [batchVisits,List.length_map,n,round]⟩
  rw [initial,done,n] at cost
  rw [← round]
  exact cost

/-! Obtain the batches from the registered fold, without a batch or
authentication certificate supplied by the caller. -/

def scan (r : Round) (cap : Words) : List Query → Stack → Option (List Visit)
  | [],_ => some []
  | q::qs,s => do
    let (xs,u) ← DenseWhir.authenticate r cap q.tree (qs.head?.map Query.tree) s
    let vs ← scan r cap qs u
    return visit r cap ⟨q,s,qs.head?.map Query.tree,xs,u⟩ :: vs

theorem scan_history {ctx : DenseWhir.Context} {qs : List Query} {hs : List Hit}
    (ok : DensePaths.History ctx qs s t hs) :
    scan ctx.r ctx.cap qs s = some (hs.map (visit ctx.r ctx.cap)) := by
  induction ok with
  | nil => rfl
  | cons one _ ih =>
    simp only [scan,one,Bind.bind,Option.bind_some,ih,pure,List.map_cons]

def openRound (r : Round) (a : Fold) : Option (List Visit) := do
  let p ← (List.range r.folds).foldlM (fun u _ => DenseWhir.foldOne r.foldBits u) (a,[])
  if r.oodBits = 0 then
    let u ← DenseWhir.commit p.1.s 12 true
    let v ← DenseWhir.gate u.2 r.queryBits r.blocks
    scan r a.cap (DenseWhir.ordered r v.1) {c := v.2.c}
  else
    let u ← DenseWhir.commit p.1.s 128 false
    let z ← DenseWhir.gate u.2 r.oodBits 1
    let v ← DenseWhir.commit z.2 6 true
    let q ← DenseWhir.gate v.2 r.queryBits r.blocks
    let y ← DenseWhir.fresh q.2
    scan r a.cap (DenseWhir.ordered r q.1) {c := y.2.c}

theorem open_round {a z : Fold} {b : DensePaths.Batch} (ok : DensePaths.AtRound r a z b) :
    openRound r a = some (batchVisits b) := by
  obtain ⟨_,round,capEq,_,saved,dup,_,rec',p,fold,s,t,gate,draw⟩ := ok
  have scanOK := scan_history rec'.2
  have start : b.start.stack = {c := b.start.stack.c} := by
    calc
      _ = DenseWhir.Stack.mk b.start.stack.c b.start.stack.saved b.start.stack.duplicate := rfl
      _ = _ := by rw [saved,dup]
  unfold batchVisits
  rw [round,capEq]
  rw [round,capEq,start] at scanOK
  split at draw
  · rename_i last
    obtain ⟨⟨_,com,_⟩,pos⟩ := draw
    rw [pos] at scanOK
    simp only [openRound,Bind.bind,fold,Option.bind_some,last,↓reduceIte,com,gate]
    exact scanOK
  · rename_i more
    obtain ⟨_,_,_,_,_,_,_,com,ood,value,fresh,pos,_⟩ := draw
    rw [pos] at scanOK
    simp only [openRound,Bind.bind,fold,Option.bind_some,more,↓reduceIte,com,ood,value,gate,fresh]
    exact scanOK

def series : List Round → Fold → Option (List Visit)
  | [],_ => some []
  | r::rs,a => do
    let b ← DenseWhir.round a r
    let vs ← openRound r a
    let tail ← series rs b
    return vs ++ tail

theorem series_ok {a z : Fold} {rs : List Round} {bs : List DensePaths.Batch}
    (run : DensePaths.Sequence a rs z bs) :
    series rs a = some (logOf bs) := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    simp only [series,Bind.bind,step.1,Option.bind_some,open_round step,ih,pure]
    all_goals rfl

def recover (x : ActionReadback.Data) (p : ActionReadback.Prepared) : Option (List Visit) := do
  let g ← DenseWhir.front p.view x.challenges (ActionReadback.reference x)
    x.proof x.requests x.reads x.actions
  let lo ← x.proof[136]?
  let hi ← x.proof[137]?
  let a ← DenseWhir.begin? p.view x.challenges lo hi g
  series DenseWhir.schedule a

/-! Proof cursor arithmetic. The action and read changes in header
operations are checked by the original replay. No such changes are
permitted inside a Slice. -/

structure Span (a b : DenseGkr.Cursor) (n : Nat) : Prop where
  pos : b.pos = a.pos+n
  tail : b.tape = a.tape.drop n
  size : a.tape.length = n+b.tape.length

theorem span_zero (a : DenseGkr.Cursor) : Span a a 0 :=
  ⟨rfl,by simp,(Nat.zero_add _).symm⟩

theorem together {a b c : DenseGkr.Cursor} {n k : Nat}
    (h : Span a b n) (g : Span b c k) : Span a c (n+k) := by
  constructor
  · rw [g.pos,h.pos,Nat.add_assoc]
  · rw [g.tail,h.tail,List.drop_drop]
  · rw [h.size,g.size,Nat.add_assoc]

theorem Slice.span {a b : DenseGkr.Cursor} {xs : Words} (h : Slice a b xs) :
    Span a b xs.length := by
  have len := congrArg List.length h.1
  rw [List.length_append] at len
  rw [h.2] at len ⊢
  exact ⟨rfl,rfl,len⟩

theorem commit_span {a b : DenseWhir.State} {k : Nat} {red : Bool} {xs : Words}
    (h : DenseWhir.commit a k red = some (xs,b)) : Span a.c b.c k := by
  obtain ⟨take,len,_,_,tail,pos,_⟩ := DenseWhir.commit_words h
  rw [take,List.length_take] at len
  refine ⟨pos,tail,?_⟩
  rw [tail,List.length_drop]
  omega

theorem gate_span {a b : DenseWhir.State} {bits k : Nat} {xs : Words}
    (h : DenseWhir.gate a bits k = some (xs,b)) : Span a.c b.c 2 := by
  obtain ⟨_,_,_,tape,tail,pos,_⟩ := DenseWhir.work_step h
  refine ⟨pos,?_,?_⟩
  · rw [tail,tape]
    all_goals rfl
  · rw [tail,tape,List.length_cons,List.length_cons]
    omega

theorem quadratic_span {a b : DenseWhir.State} {bits : Nat} {q alpha v : Ext.Elem}
    (ok : DenseWhir.quadratic bits a q = some (b,v,alpha)) :
    Span a.c b.c 20 := by
  simp only [DenseWhir.quadratic,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨_,u⟩,com,_,_,⟨_,z⟩,gate,out⟩ := ok
  simp only [Option.some.injEq,Prod.mk.injEq] at out
  obtain ⟨rfl,rfl,rfl⟩ := out
  have span := together (commit_span com) (gate_span gate)
  exact ⟨span.pos,span.tail,span.size⟩

theorem folds_span {a b : Fold} {as bs : List Ext.Elem} {ns : List Nat} {bits : Nat}
    (ok : ns.foldlM (fun u _ => DenseWhir.foldOne bits u) (a,as) = some (b,bs)) :
    Span a.s.c b.s.c (20*ns.length) := by
  induction ns generalizing a as with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a,as) = some (b,bs) from ok))
    exact span_zero _
  | cons i ns ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,vs⟩,step,tail⟩ := ok
    simp only [DenseWhir.foldOne,Bind.bind,pure] at step
    split at step <;> try contradiction
    obtain ⟨⟨_,_,_⟩,query,result⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact together (quadratic_span query) (ih tail)

def header (r : Round) := 20*r.folds + if r.oodBits = 0 then 14 else 138

theorem header_span {a z : Fold} {b : DensePaths.Batch} (ok : DensePaths.AtRound r a z b) :
    Span a.s.c b.start.stack.c (header r) := by
  obtain ⟨_,_,_,_,_,_,_,_,p,fold,s,t,gate,draw⟩ := ok
  have first := folds_span fold
  rw [List.length_range] at first
  unfold header
  split at draw
  · rename_i last
    obtain ⟨⟨_,com,_⟩,pos⟩ := draw
    rw [ite_eq_left last,pos]
    exact together first (together (commit_span com) (gate_span gate))
  · rename_i more
    obtain ⟨_,_,_,_,_,_,_,com,ood,value,fresh,pos,_⟩ := draw
    rw [ite_eq_right more,pos]
    obtain ⟨wireEq,posEq⟩ := DenseWireShift.cursor fresh
    have tail := together (together (commit_span com) (gate_span ood))
      (together (commit_span value) (gate_span gate))
    refine together first ?_
    constructor
    · rw [posEq]; exact tail.pos
    · rw [wireEq]; exact tail.tail
    · rw [wireEq]; exact tail.size

theorem totals {a z : Fold} {rs : List Round} {bs : List DensePaths.Batch}
    (ok : DensePaths.Sequence a rs z bs) :
    let vs := logOf bs
    Span a.s.c z.s.c ((rs.map header).sum + (wire vs).length) ∧
    Totals vs 0 0 (rs.map leafWords).sum (rs.map ActionReadback.leafCost).sum
      (rs.map credit).sum ∧
    vs.length = (rs.map Round.queries).sum := by
  induction ok with
  | nil => exact ⟨span_zero _,zero_totals _,rfl⟩
  | @cons a u z r rs b bs step _ ih =>
    obtain ⟨head,one,len⟩ := batch step
    obtain ⟨tail,rest,n⟩ := ih
    have mid := together (header_span step) head.span
    have both := together mid tail
    have cons : logOf (b::bs) = batchVisits b ++ logOf bs := by
      simp only [logOf,List.flatMap_cons]
    dsimp only
    rw [cons]
    simp only [List.map_cons,List.sum_cons]
    refine ⟨?_,add_totals one rest,by rw [List.length_append,len,n]⟩
    have wireEq : wire (batchVisits b ++ logOf bs) = wire (batchVisits b) ++ wire (logOf bs) := by
      simp only [wire,List.flatMap_append]
    rw [wireEq,List.length_append]
    rw [show header r + (rs.map header).sum + ((wire (batchVisits b)).length +
        (wire (logOf bs)).length) =
        header r + (wire (batchVisits b)).length + ((rs.map header).sum +
          (wire (logOf bs)).length) by omega]
    exact both

theorem schedule :
    (DenseWhir.schedule.map header).sum = 1164 ∧
    (DenseWhir.schedule.map leafWords).sum = 66352 ∧
    (DenseWhir.schedule.map ActionReadback.leafCost).sum = 4147 ∧
    (DenseWhir.schedule.map credit).sum = 516 ∧
    (DenseWhir.schedule.map Round.queries).sum = 594 := by decide +kernel

/-- The absolute offset is tied to the original proof, including preceding
non-Merkle operations. No claim that the six payload slices are adjacent. -/
def Located (xs : Words) (a : DenseGkr.Cursor) := a.tape = xs.drop a.pos

theorem move {a b : DenseGkr.Cursor} {k : Nat} {xs : Words}
    (loc : Located xs a) (h : Span a b k) : Located xs b := by
  unfold Located at loc ⊢
  rw [h.tail,loc,List.drop_drop,h.pos]

theorem Slice.absolute {xs data : Words} {a b : DenseGkr.Cursor}
    (cut : Slice a b data) (loc : Located xs a) :
    (xs.drop a.pos).take data.length = data ∧ Located xs b := by
  refine ⟨?_,move loc cut.span⟩
  unfold Located at loc
  rw [← loc,cut.1,List.take_left]

theorem located_hits {ctx : DenseWhir.Context} {qs : List Query} {hs : List Hit} {xs : Words}
    (run : DensePaths.History ctx qs s t hs) (well : Well s) (loc : Located xs s.c) :
    ∀ b ∈ hs.map (visit ctx.r ctx.cap), (xs.drop b.pos).take b.payload.length = b.payload := by
  induction run with
  | nil => simp
  | @cons s u t q qs data hs step _ ih =>
    let h : Hit := ⟨q,s,qs.head?.map Query.tree,data,u⟩
    have valid : h.checked ctx := step
    obtain ⟨head,next⟩ := (one_cut valid well).absolute loc
    intro b mem
    rw [List.map_cons] at mem
    rcases List.mem_cons.mp mem with eq | rest
    · rw [eq]
      exact head
    · exact ih (DenseSavedWidth.authenticated step well) next b rest

theorem located_series {a z : Fold} {rs : List Round} {bs : List DensePaths.Batch} {xs : Words}
    (run : DensePaths.Sequence a rs z bs) (loc : Located xs a.s.c) :
    ∀ b ∈ logOf bs, (xs.drop b.pos).take b.payload.length = b.payload := by
  induction run with
  | nil => simp [logOf]
  | @cons a u z r rs b bs step _ ih =>
    have atStart := move loc (header_span step)
    have atEnd := move atStart (batch step).1.span
    obtain ⟨_,_,_,_,saved,_,_,recorded,_⟩ := step
    have well : Well b.start.stack := by
      intro v mem
      rw [saved] at mem
      contradiction
    intro v mem
    rw [logOf,List.flatMap_cons] at mem
    rcases List.mem_append.mp mem with first | tail
    · exact located_hits recorded.2 well atStart v first
    · exact ih atEnd v tail

/-! Concrete chronological expansion. A leaf precedes all actual parent
calls for that visit. The next visit starts after the whole previous one.
The number in the optional boundary comparison is a Merkle call ordinal,
independent of the action frame number. -/

def Visit.inputs (v : Visit) : List Words := v.data :: v.nodes.map Edge.input
def inputs (vs : List Visit) := vs.flatMap Visit.inputs

theorem parent_control {e : Edge} (len : e.input.length = 16) :
    ∃ a, e.rows[0]? = some a ∧ e.rows.length = 1 ∧ a.ordinal = 0 ∧
      a.used = 16 ∧ a.bytes = 64 ∧ a.address.2.2.1.val = 64 ∧ a.isLast = true ∧
      (∀ k : Fin 16, a.address.2.1 k = Statement.encode (e.input[k.val]?.getD 0)) ∧
      digest e.input = List.ofFn (ConcreteBlocks.asSeed a.states.output) := by
  have one : ConcreteBlocks.count e.input = 1 := by
    rw [ConcreteBlocks.count,len]
    all_goals decide
  have lt : 0 < ConcreteBlocks.count e.input := ConcreteBlocks.count_pos _
  obtain ⟨ord,_,last,used,bytes,ctr,_⟩ :=
    ConcreteBlocks.row_control WorkQuantum.initial e.input 0 lt
  have done : 0+1 = ConcreteBlocks.count e.input := one.symm
  refine ⟨_,ConcreteBlocks.timeline_at WorkQuantum.initial e.input 0 lt,?_,ord,
    ?_,?_,?_,last.mpr done,?_,?_⟩
  · rw [Edge.rows,ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,one]
  · rw [used,ConcreteBlocks.width,ConcreteBlocks.stop,len]
    all_goals decide
  · rw [bytes,ConcreteBlocks.stop,len]
    all_goals decide
  · rw [ctr,ConcreteBlocks.stop,len]
    all_goals decide
  · intro k
    rw [ConcreteBlocks.row_lane,Nat.mul_zero,Nat.zero_add]
  · rw [ConcreteBlocks.terminal WorkQuantum.initial e.input 0 done]
    change digest e.input = List.ofFn (ConcreteBlocks.ordinary e.input)
    rw [DenseWhir.digest,ConcreteBlocks.ordinary_eq]

theorem ordered (vs : List Visit) :
    rows vs = (inputs vs).flatMap ConcreteBlocks.ordinaryLog := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : rows (v::vs) = v.rows ++ rows vs := by simp only [rows,List.flatMap_cons]
    rw [eq,ih]
    simp only [inputs,List.flatMap_cons,List.flatMap_append,Visit.inputs,List.flatMap_map]
    all_goals rfl

theorem executed {vs : List Visit} {e : ConcreteBlocks.Entry} (mem : e ∈ rows vs) :
    ConcreteBlocks.execute e.address = e.states := by
  rw [ordered] at mem
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
  exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size hit

theorem chronological (pre post : List Visit) (b : Visit) :
    ((rows (pre ++ b::post)).drop (rows pre).length).take b.rows.length = b.rows := by
  simp only [rows,List.flatMap_append,List.flatMap_cons]
  rw [List.drop_left,List.take_left]

theorem internal_at (b : Visit) (pre post : List Edge) (e : Edge)
    (atE : b.nodes = pre ++ e::post) :
    (b.rows.drop ((ConcreteBlocks.ordinaryLog b.data).length +
      (internal pre).length)).take e.rows.length = e.rows := by
  simp only [Visit.rows,atE,internal,List.flatMap_append,List.flatMap_cons]
  rw [← List.drop_drop,List.drop_left,List.drop_left,List.take_left]

def recheck (e : ConcreteBlocks.Entry) : Bool :=
  decide (ActionReadback.pack 0 e e.states =
    ActionReadback.pack 0 e (ConcreteBlocks.execute e.address))

theorem recheck_all (vs : List Visit) : (rows vs).all recheck = true := by
  apply List.all_eq_true.mpr
  intro e mem
  unfold recheck
  apply decide_eq_true
  rw [executed mem]

def consistent (vs : List Visit) : Bool :=
  vs.length == 594 && (wire vs).length == 131232 &&
  parents vs == 8110 + reused vs && reused vs == deferred vs &&
  decide (reused vs ≤ 516) &&
  (rows vs).length == 4147 + parents vs && (rows vs).all recheck

def check (x : ActionReadback.Data) (p : ActionReadback.Prepared) : Option (List Visit) := do
  let vs ← recover x p
  if consistent vs then some vs else none

def summary (vs : List Visit) : String :=
  s!"Merkle openings {vs.length}, tape words {(wire vs).length}, parent rows {parents vs}, " ++
  s!"stack pops {reused vs}, saved children {deferred vs}, total rows {(rows vs).length}"

structure Counts (vs : List Visit) : Prop where
  queries : vs.length = 594
  consumed : (wire vs).length = 131232
  fromTape : parents vs - reused vs = 8110
  parentRows : parents vs = 8110 + reused vs
  pushes : reused vs = deferred vs
  popBound : reused vs ≤ 516
  split : (rows vs).length = 4147 + parents vs
  exactRows : (rows vs).length = 12257 + reused vs
  upper : (rows vs).length ≤ 12773
  inputSizes : ∀ b ∈ vs, ∀ e ∈ b.nodes, e.input.length = 16

theorem Counts.checked {vs : List Visit} (n : Counts vs) : consistent vs = true := by
  simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨n.queries,n.consumed⟩,n.parentRows⟩,n.pushes⟩,n.popBound⟩,n.split⟩,
    recheck_all vs⟩

variable {x : ActionReadback.Data} {p : ActionReadback.Prepared} {es : List ConcreteActions.Event}

structure Verified (x : ActionReadback.Data) (p : ActionReadback.Prepared)
    (vs : List Visit) : Prop where
  reconstructed : recover x p = some vs
  counts : Counts vs
  finish : p.fold.s.c.pos = 141692 ∧ p.fold.s.c.tape = []
  slices : ∀ b ∈ vs, (x.proof.drop b.pos).take b.payload.length = b.payload
  source : ∃ g lo hi first bs,
    DenseWhir.front p.view x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions = some g ∧
    x.proof[136]? = some lo ∧ x.proof[137]? = some hi ∧
    DenseWhir.begin? p.view x.challenges lo hi g = some first ∧
    first.s.c.pos = 9296 ∧ Located x.proof first.s.c ∧
    DensePaths.Sequence first DenseWhir.schedule p.fold bs ∧ vs = logOf bs
  separate : (ConcreteActions.rows p.frames).length = 851

theorem window_of_sequence {a z : Fold} {rs : List Round} {batches : List DensePaths.Batch}
    (seq : DensePaths.Sequence a rs z batches) :
    ∀ b ∈ batches, ∃ r u v, DensePaths.AtRound r u v b := by
  induction seq with
  | nil => simp
  | cons step _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,_,_,step⟩
    · exact ih b rest

/-- A round's original draw positions survive the sort, even when the
tree indices coincide. The cursor separation is for the entire opening
window. Header operations on either side are excluded. -/
theorem Verified.occurrences {vs : List Visit} (h : Verified x p vs) :
    ∃ first bs, DensePaths.Sequence first DenseWhir.schedule p.fold bs ∧
      vs = logOf bs ∧ ∀ b ∈ bs,
        (batchVisits b).map Visit.q = DenseWhir.ordered b.ctx.r b.raw ∧
        ((batchVisits b).map fun v => v.q.input).Perm (List.range b.ctx.r.queries) ∧
        b.finish.stack.c.calls = b.start.stack.c.calls ∧
        b.finish.stack.c.reads = b.start.stack.c.reads ∧
        b.finish.stack.c.actions = b.start.stack.c.actions ∧
        b.finish.stack.c.prior = b.start.stack.c.prior := by
  obtain ⟨_,_,_,first,bs,_,_,_,_,_,_,seq,eq⟩ := h.source
  refine ⟨first,bs,seq,eq,?_⟩
  intro b mem
  obtain ⟨_,_,_,one⟩ := window_of_sequence seq b mem
  have cut := (batch one).1
  obtain ⟨_,_,_,_,_,_,cursor,rec',_⟩ := one
  rw [cursor] at cut
  refine ⟨?_,?_,cut.separate⟩
  · rw [batchVisits,List.map_map]
    exact (DensePaths.queries rec'.2).1
  · rw [batchVisits,List.map_map]
    exact (DensePaths.occurrence rec'.2).1

theorem length_of_data (h : ActionReadback.Bound x p es) : x.proof.length = 141692 := by
  have a := h.entry.lengths
  simp only [ActionReadback.sizes,Bool.and_eq_true,beq_iff_eq] at a
  exact a.1.1.1.1.1.1.2

theorem count_of_series {first : Fold} {bs : List DensePaths.Batch}
    (run : DensePaths.Sequence first DenseWhir.schedule p.fold bs)
    (initial : first.s.c.pos = 9296)
    (loc : Located x.proof first.s.c) (h : ActionReadback.Bound x p es) :
    Counts (logOf bs) ∧ p.fold.s.c.pos = 141692 := by
  obtain ⟨hd,lw,cost,lim,num⟩ := schedule
  obtain ⟨span,total,n⟩ := totals run
  rw [hd] at span
  rw [lw,cost,lim] at total
  rw [num] at n
  have start : first.s.c.tape.length = 132396 := by
    unfold Located at loc
    rw [loc,initial,List.length_drop,length_of_data h]
  have len := span.size
  rw [start,h.exhausted.1,List.length_nil] at len
  have pos := span.pos
  rw [initial] at pos
  obtain ⟨size,consumption,stack,limit,full⟩ := total
  refine ⟨⟨n,?_,?_,?_,?_,?_,size,?_,?_,full⟩,?_⟩ <;> omega

/-- Replay alone, with the checked component EOF and sizes already in
Bound, forces the reconstruction and all the tests in consistent. -/
theorem forced (h : ActionReadback.Bound x p es) :
    ∃ vs, check x p = some vs ∧ Verified x p vs := by
  obtain ⟨g,l,r,first,bs,front,lo,hi,init,_,seq,_⟩ :=
    DensePaths.all_six h.entry.replay
  obtain ⟨_,pos,tape,_⟩ := DenseGkr.checked_prefix (DenseWhir.from_prefix front)
  obtain ⟨_,beginning⟩ := DenseBatch.actual init
  have start := beginning.state.1
  have moved : Span g.rest first.s.c 2 := gate_span beginning.read
  have base : Located x.proof g.rest := by
    unfold Located
    rw [pos,tape]
  have loc := move base moved
  obtain ⟨counts,last⟩ := count_of_series seq start loc h
  have recov : recover x p = some (logOf bs) := by
    simp only [recover,Bind.bind,front,lo,hi,init,Option.bind_some,series_ok seq]
  refine ⟨logOf bs,?_,recov,counts,⟨last,h.exhausted.1⟩,located_series seq loc,
    ⟨g,l,r,first,bs,front,lo,hi,init,start,loc,seq,rfl⟩,h.inventory.blocks⟩
  simp only [check,Bind.bind,recov,Option.bind_some,counts.checked,↓reduceIte]

variable {obs : List Observation} {bs : ActionReadback.Bytes} {y : ActionReadback.Result}

theorem evidence (h : ActionReadback.Evidence x bs y es obs) :
    ∃ vs, check x y.plan = some vs ∧ Verified x y.plan vs :=
  forced h.bound

/-- Exactly the successful checks at the streaming driver boundary.
The loop need only retain its cursor. There is no requirement to
materialize parts.flatten or the list of decoded observations at runtime. -/
theorem stream {parts : List ActionReadback.Bytes} {c : ActionReadback.Cursor}
    (prepared : ActionReadback.prepare x = some p)
    (pushed : parts.foldlM ActionReadback.push (ActionReadback.boot p.jobs) = some c)
    (eof : ActionReadback.closed c = true) :
    ∃ es obs vs, ActionReadback.Evidence x parts.flatten ⟨p,c⟩ es obs ∧
      check x p = some vs ∧ Verified x p vs := by
  obtain ⟨events,bound⟩ := ActionReadback.prepared prepared
  have initial : DenseWorkers.Segments p.jobs [] (ActionReadback.boot p.jobs).wire
      (ActionReadback.boot p.jobs).worker := DenseWorkers.Segments.start
  have seg := ActionReadback.streamed initial pushed
  rw [List.nil_append] at seg
  obtain ⟨os,h⟩ := ActionReadback.measured bound seg eof
  obtain ⟨vs,good,valid⟩ := forced bound
  exact ⟨events,os,vs,h,good,valid⟩

/-- Keeps the original action/worker result and the Merkle visits as
different objects. The streamed driver can use check after its EOF test. -/
def combined (b : ActionReadback.Raw) (parts : List ActionReadback.Bytes) :
    Option (ActionReadback.Result × List Visit) := do
  let y ← ActionReadback.check b parts
  let x ← ActionReadback.unpack b
  let vs ← check x y.plan
  return (y,vs)

theorem combined_sound {b : ActionReadback.Raw} {parts : List ActionReadback.Bytes}
    {vs : List Visit} (ok : combined b parts = some (y,vs)) :
    ∃ (x : ActionReadback.Data), ∃ es obs, b = x.map NC4.Sparse.bytesOf ∧
      ActionReadback.Evidence x parts.flatten y es obs ∧ Verified x y.plan vs := by
  simp only [combined,Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨_,pass,_,read,_,test,out⟩ := ok
  cases out
  obtain ⟨x,es,obs,raw,h⟩ := ActionReadback.sound pass
  cases Option.some.inj (read.symm.trans (ActionReadback.unpack_iff.mpr raw))
  obtain ⟨ws,unique,proof⟩ := evidence h
  cases Option.some.inj (test.symm.trans unique)
  exact ⟨_,es,obs,raw,h,proof⟩

/-! Failure witnesses stay outside the successful six-round totals. They
concern an actual invocation of authenticate at a specified input stack.
No subsequent opening is inferred after a rejected authentication. -/

theorem stopped (reject : DenseWhir.path cap m near n l i d s = none) :
    let w := walk cap m near n l i d s
    w.result = none ∧ (w.stop = .missing ∨ w.stop = .cap) := by
  refine ⟨(walk_result cap m near n l i d s).trans reject,?_⟩
  induction n generalizing l i d s with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [DensePaths.recurse] at reject
    split at reject <;> try contradiction
    rename_i no
    rw [walk,ite_eq_right no]
    cases hr : DensePaths.read m l i s with
    | none => exact Or.inl rfl
    | some a =>
      obtain ⟨v,u⟩ := a
      rw [hr,Option.bind_some] at reject
      exact ih reject

theorem failed (bad : DenseWhir.authenticate r cap i near s = none) :
    let a := attempt r cap i near s
    a.result = none ∧
      ((a = .guardFailed ∧ a.rows = []) ∨
       (∃ data, a = .cacheFailed data ∧ a.rows = ConcreteBlocks.ordinaryLog data) ∨
       (∃ data w, a = .followed data w ∧ w.result = none ∧
         a.rows = ConcreteBlocks.ordinaryLog data ++ internal w.nodes)) := by
  have reject := (attempt_result r cap i near s).trans bad
  refine ⟨reject,?_⟩
  cases ha : attempt r cap i near s with
  | guardFailed => exact .inl ⟨rfl,rfl⟩
  | cacheFailed data => exact .inr (.inl ⟨data,rfl,rfl⟩)
  | followed data w =>
    rw [ha,Attempt.result] at reject
    refine .inr (.inr ⟨data,w,rfl,?_,rfl⟩)
    cases h : w.result with
    | none => rfl
    | some u => rw [h,Option.bind_some] at reject; contradiction

theorem stops_openings {ctx : DenseWhir.Context} {q : Query} {qs : List Query}
    {w : DenseWhir.Window}
    (bad : DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack =
      none) :
    DenseWhir.opens ctx (q::qs) w = none ∧ scan ctx.r ctx.cap (q::qs) w.stack = none := by
  constructor
  · rw [DenseWhir.opens,bad]
    all_goals rfl
  · rw [scan,bad]
    all_goals rfl

/-! An optional boundary log contains one record per compression, in
actual order. Frame numbers here are zero-based Merkle hash ordinals,
not action frame numbers. The production capture does not contain it. -/

def ports : Nat → List Words → List ActionReadback.Boundary
  | _,[] => []
  | j,w::ws =>
    ((ConcreteBlocks.ordinaryLog w).map fun e =>
      ActionReadback.boundary (ActionReadback.pack j e e.states)) ++ ports (j+1) ws

theorem port_length (j : Nat) (ws : List Words) :
    (ports j ws).length = (ws.flatMap ConcreteBlocks.ordinaryLog).length := by
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih =>
    rw [ports,List.length_append,List.length_map,ih,List.flatMap_cons,List.length_append]

def compare (vs : List Visit) (supplied : List ActionReadback.Boundary) : Bool :=
  decide (supplied = ports 0 (inputs vs))

theorem compare_sound {vs : List Visit} {supplied : List ActionReadback.Boundary}
    (h : Verified x p vs) (ok : compare vs supplied = true) :
    supplied = ports 0 (inputs vs) ∧ supplied.length = 12257 + reused vs := by
  unfold compare at ok
  have eq : supplied = ports 0 (inputs vs) := of_decide_eq_true ok
  exact ⟨eq,by rw [eq,port_length,← ordered,h.counts.exactRows]⟩

/-! Standalone diagnostics on an opening window. This variant keeps an
ordered prefix on failure. It consults the final polynomial or the
weight array before moving on, so a later path cannot leak into the
prefix after an arithmetic rejection. -/

open DenseWhir (Context Window)
open Ext (add mul zero equal dot)

def advanceWindow (ctx : Context) (q : Query) (acc : Window)
    (data : Words) (st : Stack) : Option Window := do
  let folded := if ctx.r.folds = 1 then
      DenseWhir.baseFold ctx.gamma (ctx.alphas.headD zero) q.index data
    else dot (Ext.group (2^ctx.r.folds) data) ctx.monomials
  let t := DenseWhir.power ctx.r q.index
  match ctx.finalCoeffs with
  | some cs => do
    guard (equal (Ext.horner cs t) folded)
    pure {acc with stack := st}
  | none => do
    let coeff ← ctx.weights[q.input]?
    pure (Window.mk st (add acc.correction (mul folded coeff)) (⟨t,coeff⟩::acc.entries))

theorem opens_cons (ctx : Context) (q : Query) (qs : List Query) (a : Window) :
    DenseWhir.opens ctx (q::qs) a =
      (DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) a.stack).bind
        (fun p => (advanceWindow ctx q a p.1 p.2).bind (DenseWhir.opens ctx qs)) := by
  rw [DenseWhir.opens]
  all_goals
    cases DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) a.stack with
    | none => rfl
    | some p =>
      obtain ⟨data,st⟩ := p
      simp only [Bind.bind, Option.bind_some, advanceWindow]
      cases ctx.finalCoeffs <;> simp [Option.bind_assoc]

inductive EndReason where
  | complete | authentication | correction | uncleared

structure Report where
  log : List (Query × Attempt)
  reason : EndReason
  result : Option Window

def Report.rows (u : Report) := u.log.flatMap fun p => p.2.rows
def Report.prepend (q : Query) (a : Attempt) (u : Report) : Report :=
  {u with log := (q,a)::u.log}

def inspect (ctx : Context) : List Query → Window → Report
  | [],w =>
    let out := DenseWhir.opens ctx [] w
    ⟨[],if out.isSome then .complete else .uncleared,out⟩
  | q::qs,w =>
    let a := attempt ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack
    match a.result with
    | none => ⟨[(q,a)],.authentication,none⟩
    | some (data,st) =>
      match advanceWindow ctx q w data st with
      | none => ⟨[(q,a)],.correction,none⟩
      | some u => Report.prepend q a (inspect ctx qs u)

theorem inspect_result (ctx : Context) (qs : List Query) (w : Window) :
    (inspect ctx qs w).result = DenseWhir.opens ctx qs w := by
  induction qs generalizing w with
  | nil => rfl
  | cons q qs ih =>
    rw [opens_cons]
    simp only [inspect,attempt_result]
    cases DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack with
    | none => rfl
    | some p =>
      obtain ⟨data,st⟩ := p
      simp only [Option.bind_some]
      cases advanceWindow ctx q w data st with
      | none => rfl
      | some u => exact ih u

theorem inspect_stop {ctx : Context} {q : Query} {qs : List Query} {w : Window}
    (bad : DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack =
      none) :
    let a := attempt ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack
    inspect ctx (q::qs) w = ⟨[(q,a)],.authentication,none⟩ := by
  simp only [inspect,attempt_result,bad]

theorem inspect_prefix {ctx : Context} {q : Query} {qs : List Query} {w u : Window}
    (ok : DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack =
      some (data,t))
    (next : advanceWindow ctx q w data t = some u) :
    let h : Hit := ⟨q,w.stack,qs.head?.map Query.tree,data,t⟩
    (inspect ctx (q::qs) w).rows =
      (visit ctx.r ctx.cap h).rows ++ (inspect ctx qs u).rows := by
  simp only [inspect,attempt_result,ok,next,Report.rows,Report.prepend,List.flatMap_cons]
  rw [(success ok).1]
  all_goals rfl

#print axioms pops_cons
#print axioms walk_result
#print axioms uses
#print axioms single
#print axioms Slice.separate
#print axioms empty
#print axioms taken
#print axioms join
#print axioms sibling
#print axioms edge_sizes
#print axioms account
#print axioms follow_result
#print axioms attempt_result
#print axioms success
#print axioms accounted
#print axioms one_cut
#print axioms visit_single
#print axioms no_ascent
#print axioms zero_totals
#print axioms add_totals
#print axioms unit_totals
#print axioms history
#print axioms clean
#print axioms batch
#print axioms scan_history
#print axioms open_round
#print axioms series_ok
#print axioms span_zero
#print axioms together
#print axioms Slice.span
#print axioms commit_span
#print axioms gate_span
#print axioms quadratic_span
#print axioms folds_span
#print axioms header_span
#print axioms totals
#print axioms schedule
#print axioms move
#print axioms Slice.absolute
#print axioms located_hits
#print axioms located_series
#print axioms parent_control
#print axioms ordered
#print axioms executed
#print axioms chronological
#print axioms internal_at
#print axioms recheck_all
#print axioms Counts.checked
#print axioms window_of_sequence
#print axioms Verified.occurrences
#print axioms length_of_data
#print axioms count_of_series
#print axioms forced
#print axioms evidence
#print axioms stream
#print axioms combined_sound
#print axioms stopped
#print axioms failed
#print axioms stops_openings
#print axioms port_length
#print axioms compare_sound
#print axioms opens_cons
#print axioms inspect_result
#print axioms inspect_stop
#print axioms inspect_prefix

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.MerkleReadback
