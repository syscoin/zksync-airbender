import NativeWorkWhirLists
import NativeWorkReleaseStream
import NativeSubmissionGates

/-!
Unified first-shift openings. Reason backwards from the cap, including
nodes consumed by a subsequent path and digests held across duplicates.
The reference leaves are chosen independently of the opening transcript.
A disagreement is localized to an actual leaf or an actual compression
on a retained path. No global hash injectivity or collision price is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
namespace Ledger.NativeAdaptiveOracle.WhirLocal.Openings

open RetainedEpilogue
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr (Output)
open RetainedEpilogue.Unified.Blake (hashes)
open RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Words Event Digest Plan Walk)
open NC4.Sidecar.Setup (Cache Nodes sibling cap)
open NC4.Sidecar.Stack (Item readCap climb decideLevel)
open NC4.Sidecar.Path (combine queryAt request)
open scoped Classical
attribute [local irreducible] hashes parent bitsAt drawWords Input.querySeed

/-- The reference oracle is in tree order. Level zero hashes the full leaf. -/
def node (F : Nat → Words) : Nat → Nat → Digest
  | 0, k => leafHash (F k)
  | l+1, k => parent (node F l (2*k)) (node F l (2*k+1))

attribute [local irreducible] node

def referenceCap (F : Nat → Words) : Words :=
  cap (fun a => node F 21 (a-16))

variable {F : Nat → Words} {t : Cache} {u : Nodes} {ws : Words}
  {i j l n : Nat} {s : List Item} {d : Digest} {es : List Event}

private theorem cap_read (bound : ws = referenceCap F) (idx : i < 2^25) :
    readCap (nodes ws) i = node F 21 (i >>> 21) := by
  have high : i >>> 21 < 16 := NC4.Sidecar.Path.node_bounds idx (show 21 ≤ 21 by decide)
  have len : ws.length = 128 := by rw [bound,referenceCap,NC4.Sidecar.Setup.cap_length]
  funext b
  unfold readCap
  rw [cap_exact len,bound,referenceCap,cap,NC4.Sidecar.Path.flat_index _ 16 _ high b,
    Nat.add_sub_cancel_left]
  rfl

private theorem join_node (F : Nat → Words) (i l : Nat) :
    combine parent i l (node F l (i >>> l)) (node F l ((i >>> l) ^^^ 1)) =
      node F (l+1) (i >>> (l+1)) := by
  rw [node,combine,Nat.shiftRight_succ,(NC4.Sidecar.Path.sibling_side _).2]
  generalize i >>> l = k
  have bit : k &&& 1 = k % 2 := Nat.and_two_pow_sub_one_eq_mod k 1
  rw [bit]
  split <;> congr 2 <;> omega

/-- Both kinds of sibling supply in the retained stream, including the
exact eight explicit words consumed on a cache miss. -/
inductive Supplied (t : Cache) (q : NC4.Sidecar.Setup.Query) : List Event → Digest → List Event → Prop
  | hit (a : Digest) (tail : List Event) (h : sibling t q = some a) :
      Supplied t q (.cached q (some a) :: tail) (NC4.Sidecar.Stack.decode (List.ofFn a)) tail
  | miss (w : Words) (tail : List Event) (h : sibling t q = none) (len : w.length = 8) :
      Supplied t q (.cached q none :: (w.map Event.explicit ++ tail))
        (NC4.Sidecar.Stack.decode w) tail

private theorem supplied {R : Type} {q : NC4.Sidecar.Setup.Query} {k : Digest → Plan R} {a : R}
    (w : Walk t (request q (fun v => k (NC4.Sidecar.Stack.decode v))) es a) :
    ∃ other tail, Supplied t q es other tail ∧ Walk t (k other) tail a := by
  unfold request at w
  cases w with
  | cached next =>
    cases eq : sibling t q with
    | none =>
      rw [eq,NC4.Sidecar.Path.follow,path_read] at next
      obtain ⟨v,tail,len,rfl,after⟩ := splitRead next
      exact ⟨_,_,.miss v tail eq len,after⟩
    | some a =>
      rw [eq,NC4.Sidecar.Path.follow] at next
      exact ⟨_,_,.hit a _ eq,next⟩

structure Step where
  level : Nat
  here : Digest
  other : Digest

/-- Reachable compression inputs for this occurrence. Defer performs no
compression here. Its digest will be checked by a later reuse. -/
def Visits (t : Cache) (u : Nodes) (i j : Nat) :
    Nat → Nat → List Item → Digest → List Event → Step → Prop
  | 0, _, _, _, _, _ => False
  | n+1, l, s, d, es, e =>
    match decideLevel i j l s with
    | .reuse left rest => e = ⟨l,d,left⟩ ∨ Visits t u i j n (l+1) rest (parent left d) es e
    | .defer => False
    | .ask => ∃ other tail, Supplied t (queryAt u i l) es other tail ∧
        (e = ⟨l,d,other⟩ ∨ Visits t u i j n (l+1) s (combine parent i l d other) tail e)

/-- The two different inputs give the same full parent digest in the
verifier's left/right order. -/
def Conflict (F : Nat → Words) (i : Nat) (e : Step) : Prop :=
  let a := node F e.level (i >>> e.level)
  let b := node F e.level ((i >>> e.level) ^^^ 1)
  (e.here ≠ a ∨ e.other ≠ b) ∧
    combine parent i e.level e.here e.other = combine parent i e.level a b

private theorem children {other : Digest} (safe : ¬ Conflict F i ⟨l,d,other⟩)
    (eq : combine parent i l d other = node F (l+1) (i >>> (l+1))) :
    d = node F l (i >>> l) ∧ other = node F l ((i >>> l) ^^^ 1) := by
  have same := eq.trans (join_node F i l).symm
  exact ⟨by_contra fun bad => safe ⟨.inl bad,same⟩,by_contra fun bad => safe ⟨.inr bad,same⟩⟩


-- The stack need only supply the items actually popped by subsequent
-- successful checks. A matching right child forces the top item.
private def Demand (F : Nat → Words) (i l : Nat) : List Item → Prop
  | [] => True
  | x :: xs => l ≤ x.level → x.level < 21 → (i >>> x.level) &&& 1 = 1 →
      x.hash = node F x.level ((i >>> x.level) ^^^ 1) ∧ Demand F i (x.level+1) xs

private theorem transfer (eq : i >>> l = j >>> l) (ok : Demand F j l s) :
    Demand F i l s := by
  induction s generalizing l with
  | nil => trivial
  | cons x xs ih =>
    intro lo hi right
    have same := NC4.Sidecar.Stack.shift_above eq lo
    rw [same] at right ⊢
    obtain ⟨a,b⟩ := ok lo hi right
    exact ⟨a,ih (NC4.Sidecar.Stack.shift_above same (Nat.le_succ _)) b⟩

private theorem previous (no : ¬ ((i >>> l) &&& 1 = 1 ∧ (s.map Item.level).head? = some l))
    (ok : Demand F i (l+1) s) : Demand F i l s := by
  cases s with
  | nil => trivial
  | cons x xs =>
    intro lo hi right
    have ne : x.level ≠ l := fun h => no ⟨h ▸ right,congrArg some h⟩
    exact ok (by omega) hi right

private def Clear (F : Nat → Words) (t : Cache) (u : Nodes) (i j n l : Nat)
    (s : List Item) (d : Digest) (es : List Event) : Prop :=
  ∀ e, Visits t u i j n l s d es e → ¬ Conflict F i e

/-- Reverse a successful path, including checkpoints that return before
reaching the cap. The postcondition refers to the actual next query. -/
private theorem climb_back {words : Words} {out : Leaf}
    (idx : i < 2^25) (bound : ws = referenceCap F) (depth : l+n = 21)
    (w : Walk t (climb parent (nodes ws) i j (fun after =>
      .done (Leaf.mk ⟨after,none⟩ words)) n l s d) es out)
    (post : j < 2^25 → Demand F j 0 out.saved.stack)
    (safe : Clear F t (nodes ws) i j n l s d es) :
    d = node F l (i >>> l) ∧ Demand F i l s := by
  induction n generalizing l s d es with
  | zero =>
    have hl : l = 21 := by omega
    subst l
    rw [climb] at w
    split at w
    · rename_i same
      refine ⟨(List.ofFn_injective same).trans (cap_read bound idx),?_⟩
      cases s with
      | nil => trivial
      | cons x xs => intro lo hi; omega
    · cases w
  | succ n ih =>
    rw [climb] at w
    by_cases pop : (i >>> l) &&& 1 = 1 ∧ (s.map Item.level).head? = some l
    · cases s with
      | nil => simp at pop
      | cons x xs =>
        have level : x.level = l := Option.some.inj pop.2
        have act : decideLevel i j l (x::xs) = .reuse x.hash xs := by
          simp only [decideLevel,pop.1,ite_true,level]
        rw [act] at w
        unfold Clear at safe
        simp only [Visits,act] at safe
        obtain ⟨par,tail⟩ := ih (l := l+1) (by omega) w (fun e he => safe e (.inr he))
        have eq : combine parent i l d x.hash = node F (l+1) (i >>> (l+1)) := by
          rw [combine,ite_eq_left pop.1,par]
        obtain ⟨a,b⟩ := children (safe _ (.inl rfl)) eq
        refine ⟨a,?_⟩
        rw [Demand,level]
        exact fun _ _ _ => ⟨b,tail⟩
    by_cases save : (i >>> l) &&& 1 ≠ 1 ∧ j >>> l = (i >>> l)+1
    · have act : decideLevel i j l s = .defer := by
        simp only [decideLevel,ite_eq_right save.1,ite_eq_left save.2]
      simp only [act] at w
      split at w <;> cases w
      obtain ⟨right,actual,up⟩ := NC4.Sidecar.Stack.even_handoff save.1 save.2
      have high := NC4.Sidecar.Path.node_bounds idx (show l+1 ≤ 21 by omega)
      rw [up,Nat.shiftRight_eq_div_pow,NC4.Sidecar.Setup.widthAt,
        Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.pow_sub_mul_pow _ (by omega)] at high
      have need : Demand F j 0 (⟨l,d⟩::s) := post high
      rw [Demand] at need
      obtain ⟨a,b⟩ := need (Nat.zero_le l) (show l < 21 by omega) right
      rw [actual] at a
      exact ⟨a,previous pop (transfer up b)⟩
    · have act := NC4.Sidecar.Stack.ask_case pop save
      rw [act] at w
      obtain ⟨other,tail,given,after⟩ := supplied (k := fun a =>
        climb parent (nodes ws) i j (fun after => .done (Leaf.mk ⟨after,none⟩ words))
          n (l+1) s (combine parent i l d a)) w
      unfold Clear at safe
      simp only [Visits,act] at safe
      obtain ⟨par,stack⟩ := ih (l := l+1) (by omega) after
        (fun e he => safe e ⟨other,tail,given,.inr he⟩)
      exact ⟨(children (safe _ ⟨other,tail,given,.inl rfl⟩) par).1,previous pop stack⟩


/-- The event segment is the one assigned to this role of this opening.
A duplicate with a successor performs no new parent compression. -/
def Disagreement (t : Cache) (F : Nat → Words) (ws : Words) (i j : Nat)
    (st : Saved) (es : List Event) (a : Leaf) : Prop :=
  (a.data ≠ F i ∧ leafHash a.data = leafHash (F i)) ∨
  (j ≠ i ∧ ∃ tail e, es = a.data.map Event.explicit ++ tail ∧
    Visits t (nodes ws) i j 21 0 st.stack (leafHash a.data) tail e ∧ Conflict F i e)

private def Ready (F : Nat → Words) (i : Nat) (prev : Option Nat) (st : Saved) : Prop :=
  i < 2^25 → Demand F i 0 st.stack ∧
    (prev = some i → st.held = some (node F 0 i))

private theorem path_back {prev : Option Nat} {st : Saved} {a : Leaf} {v : Words}
    (idx : i < 2^25) (bound : ws = referenceCap F)
    (w : Walk t (path ws i j prev st v) es a)
    (post : Ready F j (some i) a.saved)
    (safe : j ≠ i → Clear F t (nodes ws) i j 21 0 st.stack (leafHash v) es) :
    leafHash v = node F 0 i ∧ Ready F i prev st := by
  unfold path at w
  obtain ⟨dup,walk⟩ := splitGuard w
  rw [NC4.Sidecar.Stack.duplicate_iff] at dup
  suffices h : leafHash v = node F 0 i ∧ Demand F i 0 st.stack by
    refine ⟨h.1,fun _ => ⟨h.2,fun eq => ?_⟩⟩
    rw [dup,ite_eq_left eq]
    exact congrArg some h.1
  split at walk
  · rename_i same
    subst j
    cases walk
    exact ⟨Option.some.inj ((post idx).2 rfl),(post idx).1⟩
  · rename_i diff
    rw [rise_eq] at walk
    exact climb_back idx bound (by decide) walk (fun hj => (post hj).1) (safe diff)

private theorem leaf_back {prev : Option Nat} {st : Saved} {a : Leaf}
    (idx : i < 2^25) (bound : ws = referenceCap F)
    (w : Walk t (leaf n ws i j prev st) es a)
    (post : Ready F j (some i) a.saved)
    (safe : ¬ Disagreement t F ws i j st es a) :
    a.data = F i ∧ Ready F i prev st := by
  obtain ⟨_,_,tail,eq,walk⟩ := leaf_shape w
  obtain ⟨same,before⟩ := path_back idx bound walk post
    (fun diff e visit bad => safe (.inr ⟨diff,tail,e,eq,visit,bad⟩))
  rw [node] at same
  exact ⟨by_contra fun diff => safe (.inl ⟨diff,same⟩),before⟩

/-- The three independently committed oracles, each in tree order. -/
structure Oracles where
  memory : Nat → Words
  witness : Nat → Words
  setup : Nat → Words

def Oracles.leaf (C : Oracles) (raw : Nat) : Words :=
  C.memory (treeIndex raw) ++ C.witness (treeIndex raw) ++ C.setup (treeIndex raw)

structure Bound (C : Oracles) (p : Initial) : Prop where
  memory : p.memory = referenceCap C.memory
  witness : p.witness = referenceCap C.witness
  setup : p.setup = referenceCap C.setup

/-- Keep the role and exact path inputs in the residual, even when
several original query positions name the same tree leaf. -/
def Fault (t : Cache) (p : Initial) (C : Oracles) (y : Opening) : Prop :=
  let i := y.query.tree
  let j := y.next
  let s := y.state.paths
  ∃ a b c, y.events = a ++ (b ++ c) ∧
    Walk t (leaf cfg.memory p.memory i j y.state.prev s.memory) a y.proof.mem ∧
    Walk t (leaf cfg.witness p.witness i j y.state.prev s.witness) b y.proof.wit ∧
    Walk t (leaf cfg.setup p.setup i j y.state.prev s.setup) c y.proof.setup ∧
    (Disagreement t C.memory p.memory i j s.memory a y.proof.mem ∨
     Disagreement t C.witness p.witness i j s.witness b y.proof.wit ∨
     Disagreement t C.setup p.setup i j s.setup c y.proof.setup)

structure Matches (C : Oracles) (y : Opening) : Prop where
  memory : y.proof.mem.data = C.memory y.query.tree
  witness : y.proof.wit.data = C.witness y.query.tree
  setup : y.proof.setup.data = C.setup y.query.tree

variable {C : Oracles} {p : Initial} {xs : List Opening} {b : Pending}
  {o : Output} {r : Result} {x : Input}

private def Before (C : Oracles) (i : Nat) (a : Pending) : Prop :=
  Ready C.memory i a.prev a.paths.memory ∧ Ready C.witness i a.prev a.paths.witness ∧
    Ready C.setup i a.prev a.paths.setup

private theorem history_back {start : Starting} {qs : List Whir.Query} {a : Pending}
    (h : History t p start qs a xs b) (bound : Bound C p)
    (idx : ∀ q ∈ qs, q.tree < 2^25) (safe : ∀ y ∈ xs, ¬ Fault t p C y) :
    (∀ y ∈ xs, Matches C y) ∧ Before C (successor qs) a := by
  induction h with
  | done =>
    have no : ¬ successor [] < 2^25 := by decide
    exact ⟨by simp,fun i => (no i).elim,fun i => (no i).elim,fun i => (no i).elim⟩
  | @step q qs a b v f ys read _ ih =>
    obtain ⟨rest,pm,pw,ps⟩ := ih (fun z hz => idx z (List.mem_cons_of_mem _ hz))
      (fun z hz => safe z (List.mem_cons_of_mem _ hz))
    obtain ⟨a0,a1,a2,eq,m,w,z⟩ := (interleaved read).split
    have inside := idx q List.mem_cons_self
    have no := safe _ List.mem_cons_self
    obtain ⟨hm,bm⟩ := leaf_back inside bound.memory m pm
      (fun bad => no ⟨a0,a1,a2,eq,m,w,z,.inl bad⟩)
    obtain ⟨hw,bw⟩ := leaf_back inside bound.witness w pw
      (fun bad => no ⟨a0,a1,a2,eq,m,w,z,.inr (.inl bad)⟩)
    obtain ⟨hz,bz⟩ := leaf_back inside bound.setup z ps
      (fun bad => no ⟨a0,a1,a2,eq,m,w,z,.inr (.inr bad)⟩)
    refine ⟨?_,bm,bw,bz⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | tail
    · exact ⟨hm,hw,hz⟩
    · exact rest y tail


/-- Preserve all original positions, including repeated addresses. -/
structure Authenticated (C : Oracles) (o : Output) (x : Input) (xs : List Opening) : Prop where
  matchesAt : ∀ y ∈ xs, Matches C y
  bind : ∀ y ∈ xs, y.proof.words = C.leaf y.query.raw
  occurrences : (xs.map (fun y => (y.query.q,y.proof.words))).Perm
    ((List.range cfg.count).map fun k => (k,C.leaf (bitsAt (queryWords hashes o x) k)))

theorem Authenticated.repeat_eq (ok : Authenticated C o x xs) {y z : Opening}
    (hy : y ∈ xs) (hz : z ∈ xs) (same : y.query.raw = z.query.raw) :
    y.proof.words = z.proof.words := by
  rw [ok.bind y hy,ok.bind z hz,same]

theorem Authenticated.position (ok : Authenticated C o x xs) (k : Fin cfg.count) :
    ∃ y ∈ xs, y.query.q = k.val ∧
      y.proof.words = C.leaf (bitsAt (queryWords hashes o x) k.val) := by
  have mem := ok.occurrences.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr k.isLt))
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
  exact ⟨y,hy,Prod.mk.inj eq⟩

/-- The verifier's cap checks suffice for all three roles outside the
local binding residual. No additional ordering or uniqueness premise. -/
theorem authenticate (ev : Evidence t p o es r x xs b) (bound : Bound C p) :
    Authenticated C o x xs ∨ ∃ y ∈ xs, Fault t p C y := by
  by_cases bad : ∃ y ∈ xs, Fault t p C y
  · exact .inr bad
  left
  let v := queryWords hashes o x
  have ord : xs.map Opening.query = ordered v := ev.openings.order.1
  have inside : ∀ q ∈ ordered v, q.tree < 2^25 :=
    fun q h => (within v q h).2.2.2.2.1
  have all := (history_back ev.openings bound inside
    (fun y hy fault => bad ⟨y,hy,fault⟩)).1
  have bind (y : Opening) (hy : y ∈ xs) : y.proof.words = C.leaf y.query.raw := by
    have mem : y.query ∈ ordered v := ord ▸ List.mem_map_of_mem hy
    obtain ⟨_,_,eq,_⟩ := within v y.query mem
    obtain ⟨m,w,z⟩ := all y hy
    rw [Triple.words,m,w,z,eq,Oracles.leaf]
  refine ⟨all,bind,?_⟩
  have perm := (checked_positions ev).1.map (fun q => (q.q,C.leaf q.raw))
  rw [List.map_map,List.map_map] at perm
  refine List.Perm.trans (List.Perm.of_eq ?_) perm
  exact List.map_congr_left fun y hy => congrArg (Prod.mk y.query.q) (bind y hy)


open NC4.Sidecar (stream run run_complete)
open RetainedEpilogue.Counted (explicit_stream words)
open V33.NativeRoute.Settlement (cache)
open V33.NativeRoute.Finalized
open Blocks.Concrete.ReleaseStream (Report)

-- A fixed reader for the very same generated Unified callback.
def frontPlan (hdr : Words) :=
  Gkr.Full.reader (Whir.remaining (Complete.inject (Delegation.Complete.join Statement.fixed))) hdr

attribute [local irreducible] frontPlan

/-- The words consumed by the callback before the two query work words.
The variable GKR length includes the initial batch. -/
structure Window where
  header : Words
  prefixWords : Words

def window (src : Words) (offset width : Nat) : Window :=
  ⟨src.take 271,(src.drop offset).take (width + 150)⟩

def preInput (v : Words) : Input :=
  let a := v.drop 12
  let b := a.drop 2
  let c := b.drop 128
  ⟨v.take 12,a.take 2,b.take 128,c.take 2,(c.drop 2).take 6,[]⟩

def Window.read (v : Window) : Option (Initial × Output × Input) := do
  let a ← run V33.Pinned.Anchors.fastTables false (readInitial Plan.done) v.prefixWords
  let g ← run V33.Pinned.Anchors.fastTables false (frontPlan v.header) v.prefixWords
  if g.rest.length = 150 then some (a.answer,g.answer,preInput g.rest) else none

private def preWords (x : Input) : Words :=
  x.coeff ++ (x.nonce ++ (x.cap ++ (x.oodNonce ++ x.value)))

private theorem preamble_words (x : Input) (o : Output) :
    stream false (x.events o) = preWords x ++ x.queryNonce := by
  rw [Input.events,stream_cat,explicit_stream]
  have skip (z : List Event) : stream false (.inferred (omitted o x.coeff) :: z) =
      stream false z := rfl
  rw [skip,explicit_stream]
  simp only [preWords,List.append_assoc]

private theorem preamble_read (h : x.shape) :
    (preWords x).length = 150 ∧ preInput (preWords x) = { x with queryNonce := [] } := by
  obtain ⟨a,_,b,c,d,e,_,_⟩ := h
  constructor
  · simp only [preWords,List.length_append,a,b,c,d,e]
  · simp only [preInput,preWords,List.take_left' a,List.drop_left' a,List.take_left' b,
      List.drop_left' b,List.take_left' c,List.drop_left' c,List.take_left' d,
      List.drop_left' d,← e,List.take_length]

/-- One Unified invocation, independent of the original-position index
within its sorted WHIR history. -/
structure Segment where
  batch : Batch
  front : List Event
  o : Output
  events : List Event
  r : Result
  x : Input
  xs : List Whir.Opening
  last : Whir.Pending
  later : List Event

def Segment.leading (a : Segment) := a.batch.reads.map Event.explicit ++ a.front
def Segment.width (a : Segment) := (stream false a.leading).length

/-- The same output, accumulator and event split feed the adjacent stages. -/
structure Located (src : Words) (offset : Nat) (a : Segment) : Prop where
  shape : a.batch.shape
  setup : a.batch.init.setup = (src.take 271).take 128
  front : Walk cache (frontPlan (src.take 271)) a.leading a.o
  readout : Gkr.Readout a.front a.o
  evidence : Evidence cache a.batch.init a.o a.events a.r a.x a.xs a.last
  following : Walk cache (Later.verify Later.unified a.o.point a.r) a.later ()
  split : ∃ rest, src.drop offset = stream false a.leading ++
    (stream false a.events ++ (stream false a.later ++ rest))

variable {src : Words} {offset : Nat} {a : Segment}

theorem Located.window_read (h : Located src offset a) :
    (window src offset a.width).read =
      some (a.batch.init,a.o,{ a.x with queryNonce := [] }) := by
  obtain ⟨len,parsed⟩ := preamble_read h.evidence.input
  obtain ⟨rest,eq⟩ := h.split
  have first : (window src offset a.width).prefixWords =
      stream false a.leading ++ preWords a.x := by
    have total : (stream false a.leading ++ preWords a.x).length = a.width + 150 := by
      rw [List.length_append,len]; rfl
    unfold window
    dsimp only
    rw [eq,h.evidence.trace,stream_cat,preamble_words,List.append_assoc (preWords a.x),
      List.append_assoc (preWords a.x),← List.append_assoc (stream false a.leading),
      List.take_left' total]
  have ini : Walk cache (readInitial Plan.done)
      (a.batch.init.reads.map Event.explicit) a.batch.init :=
    initial_iff.mpr ⟨_,[],h.shape.1,(List.append_nil _).symm,.done _⟩
  have frontEq : stream false a.leading ++ preWords a.x =
      stream false (a.batch.init.reads.map Event.explicit) ++
        (a.batch.nonce ++ (a.batch.evals ++ (stream false a.front ++ preWords a.x))) := by
    simp only [Segment.leading,stream_cat,explicit_stream,Batch.reads,List.append_assoc]
  have startOk := run_complete ini false
    (a.batch.nonce ++ (a.batch.evals ++ (stream false a.front ++ preWords a.x)))
  rw [← frontEq] at startOk
  unfold Window.read
  rw [V33.Pinned.Anchors.fast_eq,first,startOk]
  rw [show (window src offset a.width).header = src.take 271 from rfl,
    run_complete h.front false (preWords a.x)]
  simp only [Bind.bind,Option.bind,parsed,len,ite_true]


/-- The retained callback offset is computed from the actual preceding
calls. Reading the historical format does not require release identity. -/
theorem fromReplay {d : Report} {sl : Statement.CompleteSlice}
    {us : List (Counted.Call Statement.Main)} {bl : List (Counted.Call Statement.Totals)}
    {m n k : Nat} (rp : Submission.Replay d.tr sl us bl m n k) (i : Fin us.length) :
    us[i.val].index = i.val ∧
      ∃ a, Located d.tr.retained (271 + (words false (us.take i.val)).length) a ∧
        us[i.val].events = a.leading ++ (a.events ++ a.later) := by
  obtain ⟨idx,inspection,both⟩ := rp.main _ _ _ (Submission.splitAtCall us i)
  obtain ⟨batch,front,w,tail,out,value,input,groups,last,_,_,_,_,_,
    pre,readout,_,_,_,joined,ev,_,_,later,_⟩ := inspection
  let a : Segment := ⟨batch,front,out,w,value,input,groups,last,tail⟩
  have hdr : d.tr.retained.take 271 = sl.h := by
    rw [rp.kept,List.append_assoc,List.take_left' rp.calls.matched.headlen]
  have split : us[i.val].events = a.leading ++ (a.events ++ a.later) := by
    rw [pre.reads]
    exact (List.append_assoc _ _ _).symm
  refine ⟨(rp.generated_at i).1,a,⟨pre.shape,?_,?_,readout,ev,later,?_⟩,split⟩
  · rw [hdr]; exact pre.setup
  · rw [hdr,frontPlan]; exact joined
  · have eq := (NC4.Sidecar.run_sound (both false)).2
    conv_rhs at eq => rw [← NC4.Sidecar.stream_eq]
    dsimp only at eq
    rw [split,stream_cat,stream_cat,List.append_assoc,List.append_assoc] at eq
    exact ⟨_,eq⟩

/-- A successful file check supplies a first callback, with no assumed
header, opening history, or caller-supplied offset. -/
theorem fromReadback {wire : V33.Guest.Buf} {files : Blocks.Concrete.ReleaseStream.Files}
    {d : Report} (ok : Blocks.Concrete.ReleaseStream.check wire files = some d) :
    ∃ a, Located d.tr.retained 271 a := by
  obtain ⟨_,_,_,_,_,_,rp⟩ :=
    Submission.replay (Blocks.Concrete.ReleaseStream.verified ok).source
  obtain ⟨_,a,h,_⟩ := fromReplay (d := d) rp ⟨0,rp.unified_positions⟩
  exact ⟨a,h⟩

/-- Offset counts retained words, so a cached sibling contributes zero.
The suffix includes all remaining groups and subsequent callbacks. -/
theorem Located.opening (h : Located src offset a) {before after : List Whir.Opening}
    {y : Whir.Opening} (pos : a.xs = before ++ y :: after) :
    ∃ rest, run cache false (openThree a.batch.init y.query.tree y.next y.state.prev y.state.paths)
      (src.drop (offset + a.width + 152 + (stream false (before.flatMap Opening.events)).length)) =
        some ⟨y.proof,y.events,stream false (after.flatMap Opening.events) ++ rest⟩ := by
  obtain ⟨rem,eq⟩ := h.split
  have member : y ∈ a.xs := pos ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨e0,e1,e2,split,m,w,z⟩ := (h.evidence.openings.checks y member).split
  have walk : Walk cache (openThree a.batch.init y.query.tree y.next y.state.prev y.state.paths)
      y.events y.proof := by
    rw [split,openThree]
    have last := bind_join (k := fun setup => Plan.done (Triple.mk y.proof.mem y.proof.wit setup))
      z (Walk.done _)
    rw [List.append_nil] at last
    exact bind_join m (bind_join w last)
  rw [h.evidence.trace,pos,List.flatMap_append,List.flatMap_cons,stream_cat,stream_cat,
    stream_cat] at eq
  refine ⟨stream false a.later ++ rem,?_⟩
  rw [← List.drop_drop,← List.drop_drop,← List.drop_drop,eq,Segment.width,List.drop_left,
    List.append_assoc,List.drop_left' (span h.evidence.input a.o).2,List.append_assoc,
    List.drop_left,List.append_assoc]
  exact run_complete walk false _


/-- The parent case is also an inequality of actual full hash inputs.
No truncated digest, search word or reduced field element is compared. -/
private theorem pair_words {a b c d : Digest} (diff : a ≠ c ∨ b ≠ d)
    (eq : parent a b = parent c d) :
    ∃ v w : Words, v ≠ w ∧ leafHash v = leafHash w := by
  unfold parent at eq
  refine ⟨List.ofFn a ++ List.ofFn b,List.ofFn c ++ List.ofFn d,?_,eq⟩
  intro same
  obtain ⟨left,right⟩ := List.append_inj same (by simp)
  exact diff.elim (fun ne => ne (List.ofFn_injective left))
    (fun ne => ne (List.ofFn_injective right))

private theorem full_inputs {st : Saved} {a : Leaf}
    (bad : Disagreement t F ws i j st es a) :
    ∃ v w : Words, v ≠ w ∧ leafHash v = leafHash w := by
  rcases bad with h | ⟨_,_,_,_,_,diff,eq⟩
  · exact ⟨_,_,h⟩
  · unfold combine at eq
    split at eq
    · exact pair_words diff.symm eq
    · exact pair_words diff eq

theorem Fault.full {y : Whir.Opening} (bad : Fault t p C y) :
    ∃ v w : Words, v ≠ w ∧ leafHash v = leafHash w := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := bad
  rcases h with h | h | h <;> exact full_inputs h

/-- Even the residual identifies an original query position and an
actual successful invocation starting at its retained word offset. -/
def Residual (src : Words) (offset : Nat) (a : Segment) (C : Oracles) : Prop :=
  ∃ before y after, a.xs = before ++ y :: after ∧
    y.query.q < 201 ∧ y.query.raw = bitsAt (queryWords hashes a.o a.x) y.query.q ∧
    y.query.tree = treeIndex y.query.raw ∧
    Fault cache a.batch.init C y ∧
    ∃ rest, run cache false (openThree a.batch.init y.query.tree y.next y.state.prev y.state.paths)
      (src.drop (offset + a.width + 152 + (stream false (before.flatMap Opening.events)).length)) =
        some ⟨y.proof,y.events,stream false (after.flatMap Opening.events) ++ rest⟩

theorem Located.bind (h : Located src offset a) (bound : Bound C a.batch.init) :
    Authenticated C a.o a.x a.xs ∨ Residual src offset a C := by
  rcases authenticate h.evidence bound with good | ⟨y,hy,bad⟩
  · exact .inl good
  · obtain ⟨before,after,pos⟩ := List.mem_iff_append.mp hy
    have mem : y.query ∈ (setupRound a.o a.x).queries :=
      h.evidence.openings.order.1 ▸ List.mem_map_of_mem hy
    obtain ⟨k,raw,tree,_⟩ := within (queryWords hashes a.o a.x) y.query mem
    exact .inr ⟨before,y,after,pos,k,raw,tree,bad,h.opening pos⟩

noncomputable section
open Syscoin.BabyBear6.E39610A6 Polynomial
open Blocks.Concrete WorkStops.CPU
open Blocks.Concrete.Composition (VectorTable)
open NativeMemoryTrials (space)
attribute [local irreducible] space FreshTrials.draws Fintype.card

/-- Fixed in advance. Each base oracle depends only on its own cap.
The next word uses the WHIR cap. Scope may use the earlier transcript,
with the query nonce removed, as in the R4 frame construction. -/
structure Selection where
  memory : Words → Nat → Words
  witness : Words → Nat → Words
  setup : Words → Nat → Words
  nextWord : Words → L → L
  scope : Initial → Output → Input → L[X] → Prop

def Selection.trees (D : Selection) (p : Initial) : Oracles :=
  ⟨D.memory p.memory,D.witness p.witness,D.setup p.setup⟩

def Selection.source (D : Selection) (p : Initial) (o : Output) (x : Input) : ShiftLists.Source :=
  ⟨(D.trees p).leaf,D.nextWord x.cap,D.scope p o { x with queryNonce := [] }⟩

def Selection.frame (D : Selection) (a : Segment) :=
  ShiftLists.frame (D.source a.batch.init a.o a.x) a.o a.x

/-- Total on the ideal product. The fallback is never used for a located
callback and cannot certify a failed read. -/
def Selection.build (D : Selection) (v : Window) : ShiftLists.Frame :=
  match v.read with
  | some (p,o,x) => ShiftLists.frame (D.source p o x) o x
  | none => ⟨⟨0,0,0,0,fun _ => 0⟩,⟨fun _ => [],fun _ => 0,fun _ => False⟩,[]⟩

theorem Located.frame (h : Located src offset a) (D : Selection) :
    D.build (window src offset a.width) = D.frame a := by
  rw [Selection.build,h.window_read]
  rfl


variable {J κ ι : Type} {slt : Packing.Slots J} {game : Scenario J κ}
  {f : VectorTable J} {D : Selection}

/-- The chronological prefix before the first reserved key, returned
in the log's reverse-time convention. Includes repeated earlier reads. -/
def unreserved (s : Packing.Slots J) (j : J) : Prop :=
  j ∉ Set.range s.key ∧ j ≠ s.delta

def earlier (s : Packing.Slots J) (log : Blocks.Log J) : Blocks.Log J :=
  (log.reverse.takeWhile (fun e => decide (unreserved s e.1))).reverse

private theorem cut (s : Packing.Slots J) (log : Blocks.Log J) :
    (∃ later, log = later ++ earlier s log) ∧
      ∀ e ∈ earlier s log, unreserved s e.1 := by
  constructor
  · refine ⟨(log.reverse.dropWhile (fun e => decide (unreserved s e.1))).reverse,?_⟩
    rw [earlier,← List.reverse_append,List.takeWhile_append_dropWhile,List.reverse_reverse]
  · intro e mem
    rw [earlier,List.mem_reverse] at mem
    generalize log.reverse = l at mem
    induction l with
    | nil => simp at mem
    | cons a rest ih =>
      rw [List.takeWhile_cons] at mem
      split at mem
      · rename_i pass
        rcases List.mem_cons.mp mem with rfl | h
        · exact of_decide_eq_true pass
        · exact ih h
      · contradiction

def available (s : Packing.Slots J) (pool : Finset J) :=
  pool.filter (unreserved s)

/-- Fixed decoder of the pre-query window. The query word keys and
delta key cannot be inputs, even if they occur in the proposed pool. -/
structure Projection (s : Packing.Slots J) where
  pool : Finset J
  extract : (↥(available s pool) → QueryOracle.Answer space) → Window

def Projection.support (R : Projection slt) (D : Selection) : ShiftLists.Support slt where
  keys := available slt R.pool
  other _ hj := (Finset.mem_filter.mp hj).2.1
  lane _ hj := (Finset.mem_filter.mp hj).2.2
  build v := D.build (R.extract v)

/-- The remaining caller correspondence. Only key presence before the
first use and recovery of raw retained words are inputs. -/
structure Captured (R : Projection slt) (game : Scenario J κ) (f : VectorTable J)
    (v : Window) : Prop where
  keys : ∀ j ∈ available slt R.pool,
    j ∈ (earlier slt (Bridge.trace game f)).map Prod.fst
  words : R.extract (fun j => f j.val) = v

theorem Located.observed (h : Located src offset a) {R : Projection slt}
    (got : Captured R game f (window src offset a.width)) (D : Selection) :
    (R.support D).Observed (Bridge.trace game f) (D.frame a) := by
  obtain ⟨⟨later,eq⟩,clean⟩ := cut slt (Bridge.trace game f)
  refine ⟨earlier slt (Bridge.trace game f),later,fun j => f j.val,eq,?_,clean,?_⟩
  · intro j
    obtain ⟨⟨k,v⟩,mem,same⟩ := List.mem_map.mp (got.keys j.val j.property)
    change k = j.val at same
    subst k
    have valid : QueryOracle.Procedure.records (fun j => (f j).val) (Bridge.trace game f) :=
      QueryOracle.Procedure.recorded (ask game) (fun j => (f j).val) game.fuel []
        (by simp [QueryOracle.Procedure.records])
    have found : (j.val,v) ∈ Bridge.trace game f := eq.symm ▸ List.mem_append_right later mem
    have answer : (f j.val).val = v := valid _ found
    rw [answer]
    exact mem
  · change D.build (R.extract (fun j => f j.val)) = _
    rw [got.words,h.frame]

/-- Compose with the unmodified list and discrepancy argument. Cap
realization is separate from binding. Membership, distance and the
next accumulator equation have their original R4 statements. -/
theorem firstShift {sched : TraceEvents.Schedule J ι n} {id : ι}
    {link : Blocks.Log J → Transcript.Link} {P : L[X]}
    (h : Located src offset a) (D : Selection) (R : Projection (sched.slots id))
    (layout : sched.lists id = ShiftLists.lists (R.support D).before)
    (got : Captured R game f (window src offset a.width))
    (atLog : link (Bridge.trace game f) cache a.batch.init a.o a.events a.r)
    (seen : Transcript.Recorded (sched.slots id) (Bridge.trace game f) a.o a.x)
    (bound : Bound (D.trees a.batch.init) a.batch.init)
    (baseDist : (D.frame a).Separated)
    (close : (D.source a.batch.init a.o a.x).oracle.Close P)
    (sel : (D.source a.batch.init a.o a.x).scope P)
    (ok : Host.Tower.decode a.r.claim = ShiftLists.accumulator a.o a.r P) :
    RoundCases.FirstShift game sched id link f ∨
      Residual src offset a (D.trees a.batch.init) := by
  rcases h.bind bound with auth | bad
  · exact .inl (ShiftLists.firstShift (S := D.source a.batch.init a.o a.x)
      (R.support D) layout (h.observed got D) atLog h.evidence seen auth.bind baseDist close sel ok)
  · exact .inr bad


theorem Residual.full (bad : Residual src offset a C) :
    ∃ v w : Words, v ≠ w ∧ leafHash v = leafHash w := by
  obtain ⟨_,_,_,_,_,_,_,fault,_⟩ := bad
  exact fault.full

/-- One can inspect an opening by its original unsorted position even
when another position supplies the same tree address. -/
theorem Located.position (h : Located src offset a) (ok : Authenticated C a.o a.x a.xs)
    (k : Fin cfg.count) :
    ∃ before y after, a.xs = before ++ y :: after ∧ y.query.q = k.val ∧
      y.query.raw = bitsAt (queryWords hashes a.o a.x) k.val ∧
      y.query.tree = treeIndex y.query.raw ∧
      y.proof.words = C.leaf y.query.raw ∧
      ∃ rest, run cache false (openThree a.batch.init y.query.tree y.next y.state.prev y.state.paths)
        (src.drop (offset + a.width + 152 + (stream false (before.flatMap Opening.events)).length)) =
          some ⟨y.proof,y.events,stream false (after.flatMap Opening.events) ++ rest⟩ := by
  obtain ⟨y,hy,q,_⟩ := ok.position k
  obtain ⟨before,after,pos⟩ := List.mem_iff_append.mp hy
  have mem : y.query ∈ (setupRound a.o a.x).queries :=
    h.evidence.openings.order.1 ▸ List.mem_map_of_mem hy
  obtain ⟨_,raw,tree,_⟩ := within (queryWords hashes a.o a.x) y.query mem
  rw [q] at raw
  exact ⟨before,y,after,pos,q,raw,tree,ok.bind y hy,h.opening pos⟩

/-- Concrete option for the R4 link. The caller identifies the files
for this log. Both the prefix reader and WHIR reader use the same NC4
retained word stream, with no supplied opening or GKR result. -/
def readbackLink (origin : Blocks.Log J → Option (V33.Guest.Buf × ReleaseStream.Files))
    (log : Blocks.Log J) : Transcript.Link := fun t p o es r =>
  t = cache ∧ ∃ wire files d width x suffix,
    origin log = some (wire,files) ∧ ReleaseStream.check wire files = some d ∧
    (window d.tr.retained 271 width).read = some (p,o,x) ∧
    run t false (Whir.round p o) (d.tr.retained.drop (271 + width)) = some ⟨r,es,suffix⟩

/-- First Unified occurrence in a checked report. The log-to-files
association remains external, as do cap realization and binding.
The link and the ordered opening evidence are derived together. -/
theorem checked {origin : Blocks.Log J → Option (V33.Guest.Buf × ReleaseStream.Files)}
    {log : Blocks.Log J} {wire : V33.Guest.Buf} {files : ReleaseStream.Files} {d : Report}
    (file : origin log = some (wire,files)) (ok : ReleaseStream.check wire files = some d) :
    ∃ a, Located d.tr.retained 271 a ∧
      readbackLink origin log cache a.batch.init a.o a.events a.r ∧
      a.xs.length = 201 ∧ (a.xs.map Opening.width).sum = 42612 ∧
      ∀ C, Bound C a.batch.init →
        Authenticated C a.o a.x a.xs ∨ Residual d.tr.retained 271 a C := by
  obtain ⟨a,h⟩ := fromReadback ok
  obtain ⟨rem,split⟩ := h.split
  obtain ⟨count,fields,_,_,_,replay⟩ := measured h.evidence
  refine ⟨a,h,⟨rfl,wire,files,d,a.width,_,stream false a.later ++ rem,file,ok,
    h.window_read,?_⟩,count,fields,fun _ => h.bind⟩
  rw [← List.drop_drop,split,Segment.width,List.drop_left]
  exact replay false _


/-- End-to-end interface for the first Unified callback. The readback
fixes the actual segment before the proximity candidate is supplied.
The caller can route the remaining binding event to a separate label. -/
theorem composeReadback {J κ ι : Type} {n : Nat}
    {game : Scenario J κ} {f : VectorTable J}
    {sched : TraceEvents.Schedule J ι n} {id : ι}
    {origin : Blocks.Log J → Option (V33.Guest.Buf × ReleaseStream.Files)}
    {wire : V33.Guest.Buf} {files : ReleaseStream.Files} {d : ReleaseStream.Report}
    (file : origin (Bridge.trace game f) = some (wire,files))
    (ok : ReleaseStream.check wire files = some d)
    (D : Selection) (R : Projection (sched.slots id))
    (layout : sched.lists id = ShiftLists.lists (R.support D).before) :
    ∃ a, Located d.tr.retained 271 a ∧
      ∀ P : L[X], Captured R game f (window d.tr.retained 271 a.width) →
      Transcript.Recorded (sched.slots id) (Bridge.trace game f) a.o a.x →
      Bound (D.trees a.batch.init) a.batch.init →
      (D.frame a).Separated →
      (D.source a.batch.init a.o a.x).oracle.Close P →
      (D.source a.batch.init a.o a.x).scope P →
      Host.Tower.decode a.r.claim = ShiftLists.accumulator a.o a.r P →
      ResidualRows.Shift game sched id f ∨
        Residual d.tr.retained 271 a (D.trees a.batch.init) := by
  obtain ⟨a,h,link,_⟩ := checked file ok
  refine ⟨a,h,?_⟩
  intro P got seen caps sep close sel eq
  exact (firstShift (link := readbackLink origin) h D R layout got link seen
    caps sep close sel eq).imp_left RoundCases.shift

#print axioms Authenticated.repeat_eq
#print axioms Authenticated.position
#print axioms authenticate
#print axioms Located.window_read
#print axioms fromReplay
#print axioms fromReadback
#print axioms Located.opening
#print axioms Fault.full
#print axioms Located.bind
#print axioms Located.frame
#print axioms Located.observed
#print axioms firstShift
#print axioms Residual.full
#print axioms Located.position
#print axioms checked
#print axioms composeReadback

end
end Ledger.NativeAdaptiveOracle.WhirLocal.Openings
