import NativeWorkLocalTree
import NativeWorkProbe
import NativeWorkEmissionRows

/-!
FF09 CPU search, transcript/src/pow.rs:906–920,954–1103 at
cf8e626aeffa349aaa7c2ff97892ec0d55da6e22.
One search with a fixed choice of policy and a scheduling function of the
current worker state. In this serialized interleaving each block poll
accompanies its first probe and a pass publishes immediately.
It makes no completeness claim about relaxed loads or delayed publication.
The only input to the executable caller is the projected history. In
particular the scheduler cannot inspect a word before selecting its probe.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker
open QueryOracle NativeAttempts FreshTrials NativeWorkSchedule
open NativeMemoryTrials (Draw space)
open Blocks (Log Request)
open Blocks.Concrete (Scenario Plan visible ask gated)
open Blocks.WorkView (Read Seen Caller Visible reveal)
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type}

structure Cell where
  count : Nat
  passed : Bool
  deriving Repr, DecidableEq

structure State where
  cells : List Cell
  winner : Option Nat
  deriving Repr, DecidableEq

structure Config (J : Type) where
  header : Header J
  seed : Seed
  cores : Nat
  deterministic : Bool
  prefer : State → Nat

def bits : Slot → Nat
  | .lookup k => (table .ff09 k).work
  | .memory => 19

def serial : Slot → Bool
  | .lookup _ => true
  | .memory => false

theorem dispatch (slot : Slot) : serial slot = decide (bits slot ≤ 16) ∧ bits slot ≤ 32 := by
  cases slot with
  | lookup k => cases k <;> decide +kernel
  | memory => decide +kernel

def sentinel : Nat := 2^64 - 1

variable (c : Config J)

def Config.size := if serial c.header.slot then 1 else c.cores
def Config.cap := if serial c.header.slot then limit else rounds c.size * 65536
def Config.fuel := c.size * c.cap + 1
def Config.pass (word : Nat) := decide (word ≤ (2^32 - 1) >>> bits c.header.slot)

theorem fuel_bound : c.fuel ≤ 2^64 - 1 := by
  suffices c.size * c.cap ≤ limit by unfold Config.fuel; unfold limit at this; omega
  unfold Config.cap
  split
  · rename_i h
    simp [Config.size,h]
  · rw [← Nat.mul_assoc,Nat.mul_comm c.size,Nat.mul_assoc,rounds,Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _

/-- Select one worker by splitting the whole list. Offsets in either
unchanged part stay put, including workers which have already returned. -/
structure Focus where
  left : List Cell
  here : Cell
  right : List Cell
  deriving Repr, DecidableEq

def splits : List Cell → List Focus
  | [] => []
  | x :: xs => ⟨[],x,xs⟩ :: (splits xs).map (fun f => {f with left := x :: f.left})

private theorem split_iff {a b : List Cell} {x : Cell} {xs : List Cell} :
    (⟨a,x,b⟩ : Focus) ∈ splits xs ↔ xs = a ++ x :: b := by
  induction xs generalizing a with
  | nil => simp [splits]
  | cons y ys ih =>
    cases a with
    | nil => simp [splits,eq_comm]
    | cons z zs =>
      simp only [splits,List.mem_cons,List.mem_map,Focus.mk.injEq,List.cons_append,
        List.cons.injEq,reduceCtorEq,false_and,false_or]
      constructor
      · rintro ⟨⟨l,u,r⟩,mem,⟨rfl,rfl⟩,rfl,rfl⟩
        exact ⟨rfl,ih.mp mem⟩
      · rintro ⟨rfl,eq⟩
        exact ⟨⟨zs,x,b⟩,ih.mpr eq,⟨rfl,rfl⟩,rfl,rfl⟩

def Config.index (f : Focus) := nonce c.size f.left.length f.here.count

theorem serial_index (i : Nat) : nonce 1 0 i = i := by
  unfold nonce
  rw [Nat.mul_one,Nat.zero_add]
  omega

theorem stride (p w i : Nat) :
    nonce p w (i + 65536) = nonce p w i + p * 65536 := by
  unfold nonce
  rw [show (i + 65536) / 65536 = i / 65536 + 1 by omega,
    show (i + 65536) % 65536 = i % 65536 by omega,Nat.succ_mul]
  omega

def Config.enabled (q : State) (f : Focus) : Bool :=
  !f.here.passed && decide (f.here.count < c.cap) &&
    (f.here.count % 65536 != 0 || match q.winner with
     | none => true
     | some i => c.deterministic && decide (c.index f < i))

def Config.pick (q : State) : Option Focus :=
  let choices := splits q.cells
  match choices.find? (fun f => f.left.length == c.prefer q && c.enabled q f) with
  | some f => some f
  | none => choices.find? (c.enabled q)

theorem joined (q : State) : c.pick q = none ↔
    ∀ a x b, q.cells = a ++ x :: b → c.enabled q ⟨a,x,b⟩ ≠ true := by
  have aux : c.pick q = none ↔ ∀ f ∈ splits q.cells, c.enabled q f ≠ true := by
    unfold Config.pick
    dsimp only
    split
    · rename_i eq
      have hit := List.find?_some eq
      simp only [Bool.and_eq_true] at hit
      exact ⟨nofun,fun h => (h _ (List.mem_of_find?_eq_some eq) hit.2).elim⟩
    · exact List.find?_eq_none
  rw [aux]
  exact ⟨fun h _ _ _ e => h _ (split_iff.mpr e),by
    rintro h ⟨a,x,b⟩ m
    exact h a x b (split_iff.mp m)⟩

private theorem selected {q : State} {f : Focus} (sel : c.pick q = some f) :
    q.cells = f.left ++ f.here :: f.right ∧ f.here.passed = false ∧ f.here.count < c.cap := by
  have pair : f ∈ splits q.cells ∧ c.enabled q f = true := by
    unfold Config.pick at sel
    dsimp only at sel
    split at sel
    · rename_i eq
      cases Option.some.inj sel
      have good := List.find?_some eq
      simp only [Bool.and_eq_true] at good
      exact ⟨List.mem_of_find?_eq_some eq,good.2⟩
    · exact ⟨List.mem_of_find?_eq_some sel,List.find?_some sel⟩
  have en := pair.2
  simp only [Config.enabled,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at en
  exact ⟨split_iff.mp pair.1,en.1⟩

def Config.initial : State := ⟨List.replicate c.size ⟨0,false⟩,none⟩

def Config.publish (old : Option Nat) (i : Nat) (hit : Bool) : Option Nat :=
  if hit then
    match old with
    | none => some i
    | some j => if c.deterministic && decide (i < j) then some i else some j
  else old

def Config.update (q : State) (f : Focus) (word : Nat) : State :=
  ⟨f.left ++ ⟨f.here.count + 1,c.pass word⟩ :: f.right,
    c.publish q.winner (c.index f) (c.pass word)⟩

/-- Full verification ends the job, even when the verification rejects. -/
def Config.replay : Seen J → Option State
  | [] => some c.initial
  | (_, .word w) :: h => do
    let q ← replay h
    let f ← c.pick q
    return c.update q f w
  | _ :: _ => none

def Config.next : Caller J := fun h => do
  let q ← c.replay h
  match c.pick q with
  | some f => some (c.header.key (c.index f), .probe)
  | none =>
    match q.winner with
    | some i => some (c.header.key i, .full)
    | none => if serial c.header.slot then none else some (c.header.key sentinel, .full)

/-- The parallel exhaustion read is not a reread. It has its own start
and physical request, including when the initial block count is zero. -/
def Config.unmatched : Header J := {c.header with key := fun _ => c.header.key sentinel}

def Config.extra (q : State) : List Start :=
  match c.pick q, q.winner with
  | none, none => if serial c.header.slot then [] else [c.unmatched.charge]
  | _, _ => []

def Config.plan : Plan J := fun h =>
  (if h.isEmpty then [c.header.charge] else []) ++
  match c.replay h with
  | some q => c.extra q
  | none => []

def Config.job (s : Scenario J K) : Scenario J K :=
  {s with next := c.next, fuel := c.fuel}

/-- Correspondence is pointwise in the request, independent of any table.
The sentinel is needed only on the parallel path. -/
structure Binding (s : Scenario J K) (width : Nat) : Prop where
  shape : c.header.shape width c.size
  positive : 0 < c.size
  candidate : ∀ i, i < limit → c.header.bound s i ∧
    (s.req (c.header.key i)).1 = c.seed ∧ (s.req (c.header.key i)).2.val = i
  exhaustion : serial c.header.slot = false → c.unmatched.bound s 0 ∧
    (s.req (c.header.key sentinel)).1 = c.seed ∧ (s.req (c.header.key sentinel)).2.val = sentinel

private theorem bound_index {f : Focus} (lt : f.left.length < c.size)
    (cap : f.here.count < c.cap) : c.index f < limit := by
  unfold Config.cap at cap
  split at cap
  · rename_i h
    have one : c.size = 1 := by simp [Config.size,h]
    have zero : f.left.length = 0 := by omega
    rw [Config.index,one,zero,serial_index]
    exact cap
  · exact nonce_bound lt cap

private theorem slot_bound {s : Scenario J K} {i : Nat} (bind : c.header.bound s i) :
    (s.test (c.header.key i)).slot = some c.header.slot := by
  unfold Header.bound at bind
  cases h : c.header.slot with
  | lookup k => rw [h] at bind; exact bind
  | memory =>
    rw [h] at bind
    rw [bind.1]
    rfl

def word (m : Bool) (x : Reply Draw) : Nat := if m then x.2.1 else x.1.1

private theorem threshold (a : Action space) (x : Reply Draw) (slot : Slot)
    (active : a.slot = some slot) :
    word (Blocks.modeOf a) x ≤ (2^32 - 1) >>> bits slot ↔ Blocks.Probe.reveal a x ≠ none := by
  cases a with
  | idle => cases active
  | lookup k xs sz =>
    cases active
    rw [Blocks.Probe.reveal,NativeSampler.limit]
    change x.1.1 ≤ (2^32 - 1) >>> (table .ff09 k).work ↔
      (if x.1.1 ≤ (2^32 - 1) >>> (table .ff09 k).work then some (Sum.inl x.1.2) else
        (none : Blocks.Probe.Result)) ≠ none
    split
    · next h => exact ⟨fun _ => nofun,fun _ => h⟩
    · next h => exact ⟨fun e => (h e).elim,fun ne => (ne rfl).elim⟩
  | memory e small =>
    cases active
    rw [Blocks.Probe.reveal,NativeSampler.limit]
    change x.2.1 ≤ (2^32 - 1) >>> 19 ↔
      (if x.2.1 ≤ (2^32 - 1) >>> 19 then some (Sum.inr x.2.2) else
        (none : Blocks.Probe.Result)) ≠ none
    split
    · next h => exact ⟨fun _ => nofun,fun _ => h⟩
    · next h => exact ⟨fun e => (h e).elim,fun ne => (ne rfl).elim⟩

open scoped Classical in
/-- Identify the Rust word comparison with the meter on the active slot. -/
theorem pass_eq (s : Scenario J K) (g : J → Answer space) (i : Nat)
    (bind : c.header.bound s i) :
    c.pass (word (Blocks.Concrete.mode s (c.header.key i)) (g (c.header.key i)).val) =
      okAt s.test g (c.header.key i) := by
  have hs := slot_bound c bind
  have active : (s.test (c.header.key i)).slot ≠ none := by rw [hs]; simp
  rw [Bool.eq_iff_iff,okAt,decide_eq_true_eq,passing_iff_reveal _ _ active,
    Config.pass,decide_eq_true_eq,Blocks.Concrete.mode,Function.comp_apply]
  exact threshold _ _ _ hs

def State.counts (q : State) := q.cells.map Cell.count

def Config.cursor (q : State) : Cursor J := ⟨c.header,some c.seed,q.counts,[]⟩

/-- An unretired worker has no pass at its previous offset. The bridge
separately propagates the complete first-pass property at every step. -/
private def Live (wins : Nat → Bool) : Nat → List Cell → Prop
  | _, [] => True
  | w, x :: xs =>
    x.count ≤ c.cap ∧ (lastPass wins (lane c.size w x.count)).isSome = x.passed ∧
    Live wins (w+1) xs

private theorem live_append (wins : Nat → Bool) (w : Nat) (a b : List Cell) :
    Live c wins w (a ++ b) ↔ Live c wins w a ∧ Live c wins (w+a.length) b := by
  induction a generalizing w with
  | nil => simp [Live]
  | cons x xs ih =>
    simp only [List.cons_append,Live,ih,List.length_cons,and_assoc]
    rw [show w + 1 + xs.length = w + (xs.length + 1) by omega]

private theorem live_sum {wins : Nat → Bool} {w : Nat} {xs : List Cell}
    (ok : Live c wins w xs) : (xs.map Cell.count).sum ≤ xs.length * c.cap := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih ok.2.2) ok.1

private structure Good (wins : Nat → Bool) (q : State) (n : Nat) : Prop where
  size : q.cells.length = c.size
  total : q.counts.sum = n
  live : Live c wins 0 q.cells
  below : ∀ i ∈ candidates q.counts, i < limit
  won : ∀ i, q.winner = some i → i ∈ candidates q.counts ∧ wins i = true
  covered : ∀ i ∈ candidates q.counts, wins i = true →
    ∃ j, q.winner = some j ∧ (c.deterministic = true → j ≤ i)
  empty : q.winner = none → ∀ x ∈ q.cells, x.passed = false

private theorem initial_good (wins : Nat → Bool) : Good c wins c.initial 0 := by
  have nil : candidates c.initial.counts = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_candidates]
    simp [Config.initial,State.counts]
  constructor
  · simp [Config.initial]
  · simp [Config.initial,State.counts]
  · suffices ∀ m w, Live c wins w (List.replicate m ⟨0,false⟩) from this _ _
    intro m
    induction m with
    | zero => exact fun _ => trivial
    | succ m ih =>
      intro w
      rw [List.replicate_succ]
      exact ⟨Nat.zero_le _,rfl,ih _⟩
  · simp [nil]
  · simp [Config.initial]
  · simp [nil]
  · intro _ x hx
    exact congrArg Cell.passed (List.eq_of_mem_replicate hx)

private theorem Good.fuel {wins : Nat → Bool} {q : State} {n : Nat}
    (ok : Good c wins q n) : n < c.fuel := by
  rw [← ok.total,Config.fuel,← ok.size]
  exact Nat.lt_succ_of_le (live_sum c ok.live)

private theorem publication (old : Option Nat) (i : Nat) (hit : Bool) :
    (∀ j, c.publish old i hit = some j → old = some j ∨ (j = i ∧ hit = true)) ∧
    (c.publish old i hit = none → old = none ∧ hit = false) := by
  cases hit with
  | false => simp [Config.publish]
  | true =>
    cases old with
    | none => simp [Config.publish,eq_comm]
    | some j =>
      unfold Config.publish
      simp only [ite_true]
      split <;> simp [eq_comm]

variable {q : State} {f : Focus} {n : Nat} {wins : Nat → Bool}

private theorem Good.bounds (ok : Good c wins q n) (sel : c.pick q = some f) :
    c.index f < limit ∧
      lastPass wins (lane c.size f.left.length f.here.count) = none := by
  obtain ⟨parts,ready,lt⟩ := selected c sel
  have len := ok.size
  rw [parts,List.length_append,List.length_cons] at len
  have live := ok.live
  rw [parts,live_append,Nat.zero_add,Live] at live
  refine ⟨bound_index c (by omega) lt,?_⟩
  have e := live.2.2.1.trans ready
  cases h : lastPass wins (lane c.size f.left.length f.here.count) with
  | none => rfl
  | some i => rw [h] at e; contradiction

private theorem count_split (parts : q.cells = f.left ++ f.here :: f.right) :
    q.counts = f.left.map Cell.count ++ f.here.count :: f.right.map Cell.count := by
  rw [State.counts,parts,List.map_append,List.map_cons]

private theorem count_next (v : Nat) :
    (c.update q f v).counts =
      f.left.map Cell.count ++ (f.here.count + 1) :: f.right.map Cell.count := by
  simp only [State.counts,Config.update,List.map_append,List.map_cons]

private theorem Good.updated (ok : Good c wins q n) (sel : c.pick q = some f)
    {v : Nat} (hit : c.pass v = wins (c.index f)) :
    Good c wins (c.update q f v) (n+1) := by
  obtain ⟨parts,_,lt⟩ := selected c sel
  have size := ok.size
  rw [parts] at size
  have add := advance (f.left.map Cell.count) (f.right.map Cell.count) f.here.count
  dsimp only at add
  rw [← count_split parts,State.counts,List.length_map,ok.size,List.length_map] at add
  have pub := publication c q.winner (c.index f) (c.pass v)
  constructor
  · simpa only [Config.update,List.length_append,List.length_cons] using size
  · rw [count_next,← ok.total,count_split parts]
    simp only [List.sum_append,List.sum_cons]
    omega
  · have live := ok.live
    rw [parts,live_append,Nat.zero_add,Live] at live
    simp only [Config.update,live_append,Nat.zero_add,Live]
    refine ⟨live.1,lt,?_,live.2.2.2⟩
    rw [lastPass,lane,List.range_succ,List.map_append,List.map_singleton,
      List.getLast?_concat,hit,Config.index]
    cases h : wins (nonce c.size f.left.length f.here.count) <;> simp [Option.filter,h]
  · intro i hi
    rw [count_next,← add.mem_iff,List.mem_cons] at hi
    rcases hi with rfl | old
    · exact (Good.bounds c ok sel).1
    · exact ok.below i old
  · intro i hi
    rw [count_next,← add.mem_iff,List.mem_cons]
    rcases pub.1 i hi with old | ⟨rfl,pass⟩
    · exact ⟨.inr (ok.won i old).1,(ok.won i old).2⟩
    · exact ⟨.inl rfl,hit.symm.trans pass⟩
  · intro i hi pass
    rw [count_next,← add.mem_iff,List.mem_cons] at hi
    change ∃ j, c.publish q.winner (c.index f) (c.pass v) = some j ∧ _
    unfold Config.publish
    rcases hi with rfl | old
    · change wins (c.index f) = true at pass
      rw [hit,pass,ite_eq_left (rfl : true = true)]
      cases q.winner with
      | none => exact ⟨_,rfl,fun _ => le_rfl⟩
      | some j =>
        dsimp only
        split
        · exact ⟨_,rfl,fun _ => le_rfl⟩
        · next cond =>
          exact ⟨_,rfl,fun d => Nat.le_of_not_lt (fun lt =>
            cond (by simp [d]; exact lt))⟩
    · obtain ⟨j,hj,le⟩ := ok.covered i old pass
      rw [hj]
      split
      · dsimp only
        split
        · next cond =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at cond
          exact ⟨_,rfl,fun d => le_trans cond.2.le (le d)⟩
        · exact ⟨_,rfl,le⟩
      · exact ⟨_,rfl,le⟩
  · intro h x hx
    obtain ⟨empty,miss⟩ := pub.2 h
    simp only [Config.update,List.mem_append,List.mem_cons] at hx
    rcases hx with pre | rfl | post
    · apply ok.empty empty
      rw [parts]
      exact List.mem_append_left _ pre
    · exact miss
    · apply ok.empty empty
      rw [parts]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ post)

variable {s : Scenario J K} {width : Nat} {g : J → Answer space}

private theorem probe_step (bind : Binding c s width)
    (ok : Good c (okAt s.test g ∘ c.header.key) q n)
    (sel : c.pick q = some f) (v : Nat) :
    Step s g (c.cursor q) (c.header.key (c.index f)) (c.cursor (c.update q f v)) := by
  obtain ⟨lt,live⟩ := Good.bounds c ok sel
  obtain ⟨action,phys⟩ := bind.candidate _ lt
  have parts := count_split (selected c sel).1
  have len : (f.left.map Cell.count ++ f.here.count :: f.right.map Cell.count).length =
      c.size := by rw [← parts,State.counts,List.length_map,ok.size]
  have idx := congrArg c.header.key
    (show nonce (f.left.map Cell.count ++ f.here.count :: f.right.map Cell.count).length
      (f.left.map Cell.count).length f.here.count = c.index f by
        rw [len,List.length_map]; rfl)
  rw [Config.cursor,Config.cursor,parts,count_next,← idx]
  apply Step.probe
  · rw [len,List.length_map]; exact live
  · rw [len,List.length_map]; exact action
  · dsimp only
    rw [len,List.length_map]
    exact phys

variable {h : Log J} {cs : List (Cursor J)} {j : J}

private def Reads (g : J → Answer space) (h : Log J) : Prop :=
  ∀ p ∈ h, (g p.1).val = p.2

private theorem reads {plan : Plan J} (run : Prefix s width g plan h cs) : Reads g h := by
  induction run with
  | nil => intro p hp; contradiction
  | reply _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · rfl
    · exact ih _ old

/-- Parametric in completions of the *observed* entries. A full reply
terminates replay, so there is no further worker obligation at that cut. -/
private def Holds (s : Scenario J K) (h : Log J) (cs : List (Cursor J)) : Prop :=
  ∀ q, c.replay (visible s h) = some q →
    cs = (if (visible s h).isEmpty then [] else [c.cursor q]) ∧
    ∀ g, Reads g h → Good c (okAt s.test g ∘ c.header.key) q h.length ∧
      (c.deterministic = false →
        (h.map Prod.fst).reverse.find? (okAt s.test g) = q.winner.map c.header.key)

private theorem init (s : Scenario J K) : Holds c s [] [] := by
  intro q eq
  change some c.initial = some q at eq
  cases Option.some.inj eq
  exact ⟨rfl,fun _ _ => ⟨initial_good c _,fun _ => rfl⟩⟩

private theorem opening {v : Seen J} {ds : List (Cursor J)}
    (bind : Binding c s width) (state : c.replay v = some q)
    (before : cs = if v.isEmpty then [] else [c.cursor q])
    (more : Batch s width g [c.cursor q] (c.extra q) [j] ds) :
    Batch s width g cs (c.plan v) [j] ds := by
  rw [Config.plan,state,before]
  cases v with
  | cons => exact more
  | nil =>
    change some c.initial = some q at state
    cases Option.some.inj state
    apply Batch.openJob (d := c.header) (p := c.size) (seed := c.seed)
      (xs := []) (ss := c.extra c.initial) bind.shape
    have first : c.cursor c.initial = Cursor.fresh c.header c.seed c.size := by
      simp only [Config.cursor,Config.initial,State.counts,List.map_replicate,Cursor.fresh]
    rw [← first]
    exact more

private theorem view_cons {r : Read} (read : s.next (visible s h) = some (j,r))
    (a : Answer space) :
    visible s ((j,a.val) :: h) =
      (j,reveal (Blocks.Concrete.mode s j) r a.val) :: visible s h := by
  change (j,reveal (Blocks.Concrete.mode s j)
    (((s.next (visible s h)).map Prod.snd).getD .probe) a.val) :: visible s h = _
  rw [read]
  rfl

private theorem finished (read : s.next (visible s h) = some (j,.full))
    (a : Answer space) (ds : List (Cursor J)) : Holds c s ((j,a.val) :: h) ds := by
  intro q eq
  rw [view_cons read a] at eq
  cases m : Blocks.Concrete.mode s j <;> rw [m] at eq <;> contradiction

private theorem after_probe (bind : Binding c s width)
    (ok : Holds c s h cs) (state : c.replay (visible s h) = some q)
    (sel : c.pick q = some f)
    (read : s.next (visible s h) = some (c.header.key (c.index f),.probe))
    (a : Answer space) :
    Holds c s ((c.header.key (c.index f),a.val) :: h) [c.cursor (c.update q f 0)] := by
  let k := c.header.key (c.index f)
  let val := word (Blocks.Concrete.mode s k) a.val
  have proj : reveal (Blocks.Concrete.mode s k) .probe a.val = .word val := by
    unfold val word
    cases Blocks.Concrete.mode s k <;> rfl
  intro q' eq
  rw [view_cons read a,proj,Config.replay,state] at eq
  change (c.pick q).bind (fun t => some (c.update q t val)) = some q' at eq
  rw [sel] at eq
  change some (c.update q f val) = some q' at eq
  cases Option.some.inj eq
  constructor
  · rw [view_cons read a]
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Config.cursor,count_next]
  · intro g record
    obtain ⟨prior,first⟩ := (ok q state).2 g (fun p hp => record p (List.mem_cons_of_mem _ hp))
    have atKey : (g k).val = a.val := record (k,a.val) List.mem_cons_self
    have action := (bind.candidate _ (Good.bounds c prior sel).1).1
    have pass := pass_eq c s g _ action
    rw [atKey] at pass
    change c.pass val = okAt s.test g (c.header.key (c.index f)) at pass
    refine ⟨Good.updated c prior sel pass,?_⟩
    intro cas
    rw [List.map_cons,List.reverse_cons,List.find?_append,first cas,List.find?_singleton]
    simp only [Config.update,Config.publish,cas,pass]
    cases q.winner <;> cases okAt s.test g (c.header.key (c.index f)) <;> rfl

private theorem chosen {j : J} (read : ask s h = some j) :
    ∃ r, s.next (visible s h) = some (j,r) := by
  change (s.next (visible s h)).map Prod.fst = some j at read
  cases eq : s.next (visible s h) with
  | none => rw [eq] at read; contradiction
  | some p =>
    obtain ⟨i,r⟩ := p
    rw [eq] at read
    cases Option.some.inj read
    exact ⟨r,rfl⟩

private theorem single_shape (bind : Binding c s width) : c.unmatched.shape width 1 := by
  have le := bind.shape
  unfold Header.shape at le
  unfold Header.shape Config.unmatched
  cases eq : c.header.slot with
  | lookup => rfl
  | memory =>
    rw [eq] at le
    exact Nat.le_trans bind.positive le

/-- A restriction may terminate a prefix before the next read. Both the
unrestricted job and the actual pre-reply gate below discharge this condition. -/
private def rule (s : Scenario J K) (bind : Binding c s width)
    (fuel : s.fuel = c.fuel)
    (restrict : ∀ v k, s.next v = some k → c.next v = some k) :
    Adaptive.Invariant s width c.plan (fun _ => []) where
  holds := Holds c s
  init := init c s
  stop := fun _ _ _ => ⟨_,.idle⟩
  progress := by
    intro g h cs j run ok request
    obtain ⟨r,read⟩ := chosen request
    have cmd := restrict _ _ read
    unfold Config.next at cmd
    cases state : c.replay (visible s h) with
    | none => rw [state] at cmd; contradiction
    | some q =>
      obtain ⟨before,prior⟩ := ok q state
      have good := (prior g (reads run)).1
      refine ⟨by rw [fuel]; exact Good.fuel c good,?_⟩
      simp only [state,Option.bind_eq_bind,Option.bind] at cmd
      cases sel : c.pick q with
      | some f =>
        rw [sel] at cmd
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
        refine ⟨[c.cursor (c.update q f 0)],opening c bind state before ?_,
          fun a _ => after_probe c bind ok state sel read a⟩
        simp only [Config.extra,sel]
        exact Batch.use (pre := []) (post := []) (probe_step c bind good sel 0)
      | none =>
        rw [sel] at cmd
        cases final : q.winner with
        | some i =>
          simp only [final] at cmd
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
          have issued := (issued_iff _ i).mpr (good.won i final).1
          refine ⟨[{c.cursor q with checks := [i]}],opening c bind state before ?_,
            fun a _ => finished c read a _⟩
          simp only [Config.extra,sel,final]
          exact Batch.use (pre := []) (post := []) (Step.recheck (c := c.cursor q) issued)
        | none =>
          simp only [final] at cmd
          split at cmd
          · contradiction
          · rename_i parallel
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
            have slot := (bind.exhaustion (Bool.eq_false_iff.mpr parallel)).1
            refine ⟨[⟨c.unmatched,none,[1],[]⟩,c.cursor q],opening c bind state before ?_,
              fun a _ => finished c read a _⟩
            simp only [Config.extra,sel,final,ite_eq_right parallel]
            exact Batch.verify (d := c.unmatched) (single_shape c bind) slot

def invariant (bind : Binding c s width) :
    Adaptive.Invariant (c.job s) width c.plan (fun _ => []) :=
  rule c _ ⟨bind.shape,bind.positive,bind.candidate,bind.exhaustion⟩ rfl (fun _ _ x => x)

noncomputable def gatedInvariant (b : Quota) (bind : Binding c s width) :
    Adaptive.Invariant (gated b c.plan (c.job s)) width c.plan (fun _ => []) := by
  refine rule c (gated b c.plan (c.job s))
    ⟨bind.shape,bind.positive,bind.candidate,bind.exhaustion⟩ rfl ?_
  intro v k read
  unfold gated at read
  dsimp only at read
  split at read
  · exact read
  · contradiction

theorem simulates (bind : Binding c s width) (g : J → Answer space) :
    Simulates (c.job s) width g c.plan :=
  (invariant c bind).simulates g

theorem gated_simulates (b : Quota) (bind : Binding c s width) (g : J → Answer space) :
    Simulates (gated b c.plan (c.job s)) width g c.plan :=
  (gatedInvariant c b bind).simulates g

theorem histories (b : Quota) (bind : Binding c s width) :
    let t := gated b c.plan (c.job s)
    Histories t.test t.trace t.req (ask t) t.fuel width b.lookups b.components b.programs :=
  gated_histories (c.job s) width c.plan b (gated_simulates c b bind)

private theorem exhausted (ok : Good c wins q n) (done : c.pick q = none)
    (empty : q.winner = none) :
    q.counts = List.replicate c.size c.cap ∧
      ∀ i ∈ candidates q.counts, wins i = false := by
  constructor
  · have full (x : Cell) (hx : x ∈ q.cells) : x.count = c.cap := by
      have miss := ok.empty empty x hx
      obtain ⟨a,b,parts⟩ := List.mem_iff_append.mp hx
      have off := (joined c q).mp done a x b parts
      have live := ok.live
      rw [parts,live_append,Live] at live
      apply Nat.le_antisymm live.2.1
      exact Nat.le_of_not_lt (fun lt => off (by simp [Config.enabled,miss,lt,empty]))
    rw [← ok.size,State.counts]
    suffices ∀ xs : List Cell, (∀ x ∈ xs, x.count = c.cap) →
        xs.map Cell.count = List.replicate xs.length c.cap from this _ full
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro all
      rw [List.map_cons,List.length_cons,List.replicate_succ,all x List.mem_cons_self,
        ih (fun y hy => all y (List.mem_cons_of_mem _ hy))]
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨j,hj,_⟩ := ok.covered i hi hit
    rw [empty] at hj
    contradiction

private theorem to_join (bind : Binding c s width) (g : J → Answer space) :
    ∃ h cs q, Prefix (c.job s) width g c.plan h cs ∧ Holds c (c.job s) h cs ∧
      c.replay (visible (c.job s) h) = some q ∧ c.pick q = none := by
  let t := c.job s
  suffices go : ∀ (m : Nat) (h : Log J) cs q, t.fuel ≤ m + h.length →
      Prefix t width g c.plan h cs → Holds c t h cs →
      c.replay (visible t h) = some q →
      ∃ k ds u, Prefix t width g c.plan k ds ∧ Holds c t k ds ∧
        c.replay (visible t k) = some u ∧ c.pick u = none by
    exact go t.fuel [] [] c.initial le_rfl .nil (init c t) rfl
  intro m
  induction m with
  | zero =>
    intro h cs q left run ok state
    have short := Good.fuel c ((ok q state).2 g (reads run)).1
    change c.fuel ≤ 0 + h.length at left
    omega
  | succ m ih =>
    intro h cs q left run ok state
    cases sel : c.pick q with
    | none => exact ⟨h,cs,q,run,ok,state,sel⟩
    | some f =>
      let k := c.header.key (c.index f)
      have read : t.next (visible t h) = some (k,.probe) := by
        change c.next _ = _
        simp only [Config.next,state,Option.bind_eq_bind,Option.bind,sel,k]
      have req : ask t h = some k := by
        change (t.next (visible t h)).map Prod.fst = _
        rw [read]; rfl
      obtain ⟨_,ds,step,keep⟩ := (invariant c bind).progress run ok req
      let v := word (Blocks.Concrete.mode t k) (g k).val
      refine ih ((k,(g k).val) :: h) ds (c.update q f v) (by rw [List.length_cons]; omega)
        (.reply run req step) (keep (g k) (fun _ => rfl)) ?_
      have proj : reveal (Blocks.Concrete.mode t k) .probe (g k).val = .word v := by
        unfold v word
        cases Blocks.Concrete.mode t k <;> rfl
      rw [view_cons read (g k),proj,Config.replay,state]
      simp only [Option.bind_eq_bind,Option.bind,sel,pure]

private theorem probes (run : Prefix s width g c.plan h cs) (ok : Holds c s h cs)
    (state : c.replay (visible s h) = some q) :
    (h.map Prod.fst).Perm ((candidates q.counts).map c.header.key) := by
  have perm := (prefix_exact s width g c.plan run).2.1
  obtain ⟨layout,prior⟩ := ok q state
  rw [layout] at perm
  split at perm
  · have len := perm.length_eq
    simp only [List.length_map,List.flatMap_nil,List.length_nil] at len
    have nil : candidates q.counts = [] := List.eq_nil_of_length_eq_zero
      ((length_candidates _).trans ((prior g (reads run)).1.total.trans len))
    rw [nil]
    exact perm
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Cursor.keys,Config.cursor,requests] using perm

def Config.finalKey (q : State) : Option J :=
  match q.winner with
  | some i => some (c.header.key i)
  | none => if serial c.header.slot then none else some (c.header.key sentinel)

private theorem finish_trace (bind : Binding c s width)
    (run : Prefix (c.job s) width g c.plan h cs) (ok : Holds c (c.job s) h cs)
    (state : c.replay (visible (c.job s) h) = some q) (done : c.pick q = none) :
    let t := c.job s
    t.next (visible t h) = (c.finalKey q).map (fun k => (k,Read.full)) ∧
    trace t g = ((c.finalKey q).toList.map (fun k => (k,(g k).val))) ++ h ∧
    ask t (trace t g) = none := by
  let t := c.job s
  have cmd : t.next (visible t h) = (c.finalKey q).map (fun k => (k,Read.full)) := by
    change c.next (visible (c.job s) h) = _
    simp only [Config.next,state,Option.bind_eq_bind,Option.bind,done,Config.finalKey]
    cases q.winner with
    | some => rfl
    | none => cases serial c.header.slot <;> rfl
  refine ⟨cmd,?_⟩
  cases fin : c.finalKey q with
  | none =>
    have stop : ask t h = none := by
      change (t.next (visible t h)).map Prod.fst = _
      rw [cmd,fin]; rfl
    have short := Good.fuel c ((ok q state).2 g (reads run)).1
    have eq : trace (c.job s) g = h := replay_stop t width g c.plan run short.le stop
    rw [eq]
    exact ⟨rfl,stop⟩
  | some j =>
    rw [fin] at cmd
    change t.next (visible t h) = some (j,.full) at cmd
    have req : ask t h = some j := by
      change (t.next (visible t h)).map Prod.fst = _
      rw [cmd]; rfl
    obtain ⟨lt,ds,step,_⟩ := (invariant c bind).progress run ok req
    have stop : ask t ((j,(g j).val) :: h) = none := by
      have closed : c.replay (visible t ((j,(g j).val) :: h)) = none := by
        rw [view_cons cmd]
        cases Blocks.Concrete.mode t j <;> rfl
      change (c.next (visible t ((j,(g j).val) :: h))).map Prod.fst = _
      rw [Config.next,closed]; rfl
    have eq : trace (c.job s) g = (j,(g j).val) :: h :=
      replay_stop t width g c.plan (.reply run req step) lt stop
    rw [eq]
    exact ⟨rfl,stop⟩

/-- Normal (ungated) completion, including the entirely failing table.
All probe occurrences survive, the winning key is already present, and
CAS takes the first pass and fetch_min the least passing issued nonce.
Verification reads the full reply, including on parallel exhaustion at
the separate sentinel. Serial exhaustion stops without verification. -/
theorem completion (bind : Binding c s width) (g : J → Answer space) :
    let t := c.job s
    ∃ q h, c.replay (visible t h) = some q ∧ c.pick q = none ∧
      q.cells.length = c.size ∧ h.length = q.counts.sum ∧
      (h.map Prod.fst).Perm ((candidates q.counts).map c.header.key) ∧
      (h.map Prod.fst).Nodup ∧
      (serial c.header.slot = false → c.header.key sentinel ∉ h.map Prod.fst) ∧
      (c.deterministic = false →
        (h.map Prod.fst).reverse.find? (okAt s.test g) = q.winner.map c.header.key) ∧
      (∀ i, q.winner = some i → c.header.key i ∈ h.map Prod.fst ∧
        okAt s.test g (c.header.key i) = true ∧
        (c.deterministic = true → ∀ j ∈ candidates q.counts,
          okAt s.test g (c.header.key j) = true → i ≤ j)) ∧
      (q.winner = none → q.counts = List.replicate c.size c.cap ∧
        ∀ i ∈ candidates q.counts, okAt s.test g (c.header.key i) = false) ∧
      t.next (visible t h) = (c.finalKey q).map (fun k => (k,Read.full)) ∧
      trace t g = ((c.finalKey q).toList.map (fun k => (k,(g k).val))) ++ h ∧
      ask t (trace t g) = none := by
  obtain ⟨h,cs,q,run,ok,state,done⟩ := to_join c bind g
  obtain ⟨good,first⟩ := (ok q state).2 g (reads run)
  have perm := probes c run ok state
  have phys (i : Nat) (hi : i ∈ candidates q.counts) :
      (s.req (c.header.key i)).2.val = i := (bind.candidate _ (good.below i hi)).2.2
  have unique : (h.map Prod.fst).Nodup := by
    apply perm.nodup_iff.mpr
    refine List.Nodup.map_on ?_ (candidates_nodup _)
    intro i hi j hj eq
    exact (phys i hi).symm.trans ((congrArg (fun k => (s.req k).2.val) eq).trans (phys j hj))
  have fresh : serial c.header.slot = false → c.header.key sentinel ∉ h.map Prod.fst := by
    intro parallel mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    have same := phys i hi
    rw [eq,(bind.exhaustion parallel).2.2] at same
    have lt := good.below i hi
    unfold sentinel at same
    unfold limit at lt
    omega
  refine ⟨q,h,state,done,good.size,good.total.symm,perm,unique,fresh,first,?_,exhausted c good done,
    finish_trace c bind run ok state done⟩
  intro i won
  obtain ⟨mem,hit⟩ := good.won i won
  refine ⟨perm.mem_iff.mpr (List.mem_map.mpr ⟨i,mem,rfl⟩),hit,?_⟩
  intro det j issued pass
  obtain ⟨k,winner,le⟩ := good.covered j issued pass
  cases Option.some.inj (won.symm.trans winner)
  exact le det

/-! One fixed seed. Distinct requests have distinct 64-bit nonce keys.
These specializations construct the bindings, including the unused
sentinel coordinate. Inputs to finish/executes/extra stay with the client. -/

abbrev Key := NativeSampler.DrawLayout.Nonce

def encode (n : Nat) : Key :=
  ⟨n % 2^64,by rw [NativeSampler.limit]; exact Nat.mod_lt _ (by decide : 0 < 2^64)⟩

structure Pool where
  seed : Seed
  cores : Nat
  deterministic : Bool
  prefer : State → Nat

variable (pool : Pool)

def Pool.request (k : Key) : Request := (pool.seed,k)

theorem injective : Function.Injective pool.request :=
  fun _ _ eq => (Prod.mk.inj eq).2

def Pool.search (slot : Slot) (components : Nat) : Config Key :=
  ⟨⟨slot,components,encode⟩,pool.seed,pool.cores,pool.deterministic,pool.prefer⟩

theorem fixed_fuel (n : Nat) (k : Kind) (full : pool.cores = workers) :
    (pool.search (.lookup k) 0).fuel = 18446744073709551615 ∧
    (pool.search .memory n).cap = 96076792050548736 ∧
    (pool.search .memory n).fuel = 18446744073705357313 := by
  simp only [Pool.search,Config.fuel,Config.cap,Config.size,full,serial]
  decide +kernel

private theorem physical (i : Nat) (lt : i < limit) :
    (pool.request (encode i)).1 = pool.seed ∧ (pool.request (encode i)).2.val = i := by
  unfold limit at lt
  exact ⟨rfl,Nat.mod_eq_of_lt (by omega : i < 2^64)⟩

open Syscoin.BabyBear6.E39610A6 (L)

variable (base : Scenario Key K) (k : Kind)
  (tuples : Key → List (L × NativeSampler.LookupWork.Tuple k))
  (fits : ∀ j, (tuples j).length ≤ (lookupLayout k).fractions)

def Pool.lookup : Scenario Key K :=
  {base with req := pool.request, test := fun j => .lookup k (tuples j) (fits j)}

theorem lookup_binding :
    Binding (pool.search (.lookup k) 0) (pool.lookup base k tuples fits) workers := by
  refine ⟨rfl,Nat.zero_lt_one,fun i lt => ⟨rfl,physical pool i lt⟩,?_⟩
  intro parallel
  contradiction

def lookupInvariant :
    let cfg := pool.search (.lookup k) 0
    Adaptive.Invariant (cfg.job (pool.lookup base k tuples fits)) workers cfg.plan (fun _ => []) :=
  invariant _ (lookup_binding pool base k tuples fits)

variable {α : Type} (caps : Caps α) (leading : Nat)
  (tables : Key → Emission.Table (Emission.inventory caps.bins leading))
  (small : caps.count ≤ 2^13 + 8)

noncomputable def Pool.memory : Scenario Key K :=
  let rows := fun j => Emission.Rows.trace (tables j) (by rw [← cap_count]; exact small)
  {base with req := pool.request, trace := rows, test := fun j => NativeMemoryTrials.action (rows j)}

theorem memory_binding (pos : 0 < pool.cores) (le : pool.cores ≤ workers) :
    Binding (pool.search .memory caps.count)
      (pool.memory base caps leading tables small) workers := by
  let t := pool.memory base caps leading tables small
  have action (d : Header Key) (slot : d.slot = .memory)
      (count : caps.count = d.components) (i : Nat) : d.bound t i :=
    Header.memory_bound t slot i caps leading count (tables (d.key i))
      (Emission.Rows.decodes _ (by rw [← cap_count]; exact small)) rfl
  refine ⟨le,pos,fun i lt => ⟨action _ rfl rfl i,physical pool i lt⟩,?_⟩
  intro _
  exact ⟨action _ rfl rfl 0,rfl,rfl⟩

noncomputable def memoryInvariant (pos : 0 < pool.cores) (le : pool.cores ≤ workers) :
    let cfg := pool.search .memory caps.count
    Adaptive.Invariant (cfg.job (pool.memory base caps leading tables small))
      workers cfg.plan (fun _ => []) :=
  invariant _ (memory_binding pool base caps leading tables small pos le)

/-! Two lanes have already started before publication. After the first
pass the lower lane finishes its in-flight probe and also passes. -/
private def two (det : Bool) : Config Key :=
  (Pool.mk (fun _ => ⟨0,by rw [NativeSampler.limit]; decide⟩)
    2 det (fun q => q.counts.sum % 2)).search .memory 1

private def command (det : Bool) (v : Seen Key) : Option (Nat × Bool) :=
  ((two det).next v).map fun p =>
    (p.1.val,match p.2 with | .probe => false | .full => true)

theorem interleaving :
    let a : Seen Key := [(encode 0,.word 8192)]
    let b := (encode 65536,Visible.word 8192) :: a
    let d := (encode 1,Visible.word 8192) :: b
    let e := (encode 65537,Visible.word 8191) :: d
    let f := (encode 2,Visible.word 0) :: e
    let probes := [some (0,false),some (65536,false),some (1,false),
      some (65537,false),some (2,false)]
    [[],a,b,d,e].map (command false) = probes ∧
    [[],a,b,d,e].map (command true) = probes ∧
    command false f = some (65537,true) ∧ command true f = some (2,true) ∧
    ((two false).replay f).map State.counts = some [3,2] ∧
    command false [(encode 0,.word 8191)] = some (0,true) ∧
    (two false).plan f = [] := by
  decide +kernel


#print axioms Cell
#print axioms State
#print axioms Config
#print axioms bits
#print axioms serial
#print axioms dispatch
#print axioms sentinel
#print axioms Config.size
#print axioms Config.cap
#print axioms Config.fuel
#print axioms Config.pass
#print axioms fuel_bound
#print axioms Focus
#print axioms splits
#print axioms Config.index
#print axioms serial_index
#print axioms stride
#print axioms Config.enabled
#print axioms Config.pick
#print axioms joined
#print axioms Config.initial
#print axioms Config.publish
#print axioms Config.update
#print axioms Config.replay
#print axioms Config.next
#print axioms Config.unmatched
#print axioms Config.extra
#print axioms Config.plan
#print axioms Config.job
#print axioms Binding
#print axioms word
#print axioms pass_eq
#print axioms State.counts
#print axioms Config.cursor
#print axioms invariant
#print axioms gatedInvariant
#print axioms simulates
#print axioms gated_simulates
#print axioms histories
#print axioms Config.finalKey
#print axioms completion
#print axioms Key
#print axioms encode
#print axioms Pool
#print axioms Pool.request
#print axioms injective
#print axioms Pool.search
#print axioms fixed_fuel
#print axioms Pool.lookup
#print axioms lookup_binding
#print axioms lookupInvariant
#print axioms Pool.memory
#print axioms memory_binding
#print axioms memoryInvariant
#print axioms interleaving
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker
