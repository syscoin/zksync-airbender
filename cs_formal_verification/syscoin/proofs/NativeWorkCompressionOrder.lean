import NativeWorkMerkleReadback
import NativeWorkActionReadback
import NativeWorkConcreteActions
import NativeWorkConcreteBlocks
import NativeWorkAppDenseWhir
import NativeWorkAppDensePaths
import NativeWorkAppDenseAbsorbs
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseGates
import NativeWorkAppDenseBatch
import NativeWorkAppDenseWireShift
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseJobClock
import NativeWorkAppDenseDrawOrder
import NativeWorkAppDenseDrawClock
import NativeWorkAppDenseDrawWire
import NativeWorkAppDenseReceived
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseShift
import NativeWorkAppDenseLinks
import NativeWorkAppDenseSavedWidth

/-!
FF09 at 41ea51f. Logical verifier order on the registered, expanded
standalone component. Worker record offsets label matching draw
occurrences. They supply no timestamps for the other verifier calls.

Use the checked MerkleReadback module as NativeWorkMerkleReadback.
In the existing IO driver, after the checked stream EOF and with x and p
from unpack and prepare, use

  let some book := CompressionOrder.check x p
    | throw (IO.userError "compression order")
  IO.println (CompressionOrder.summary book)

Open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum in that driver.
Keep the arguments APP_DIR PRODUCTS_FILE COMPONENT_DIR. The verifier
rows count logical invocations. Recomputations by this reader are excluded.

Rust source correspondences at the pin include transcript/src/blake2s.rs
and verifier/src/generated/inits_and_teardowns/native140/whir.rs.
In particular a raw block zero is a copy. An empty record group in a
phase emits no frame. A timed route is a reference to an advance.

The scope is a successful registered replay. Rust can reject an endpoint
before committing, and final agreement is checked after the final batch
of authentications in Rust. DenseWhir interleaves the final tests with
the openings. No equality of rejected Rust prefixes is claimed. The
reader does not discard failed trials from the population or convert a
rejected file into a successful log with no rows.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionOrder
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Observed (Observation)
open DenseWhir (Fold Round State)
open ConcreteActions (Event Slot Frame Span Follows ticks stamp)
open ConcreteBlocks (ordinaryLog)
open MerkleReadback (Visit)
open ActionReadback (Data Prepared Result Evidence Bytes Route)
attribute [local irreducible] Blake.hashes Statement.hash DenseWhir.digest
  DenseWhir.ordered DenseGkr.incoming DenseWhir.replay

/-! A leg consumes actual proof words together with the two transcript
suffixes. Only the initial 136 words precede the first such leg. -/

def body : Event → Words
  | .commit _ xs _ _ => xs
  | .work _ l h _ _ => [l,h]
  | .fresh _ => []

def Leg (s : State) (ks : List Slot) (t : State) :=
  ∃ es, es.map Event.slot = ks ∧ Span s es t ∧ s.c.tape = es.flatMap body ++ t.c.tape

variable {s t u : State} {ks ls : List Slot} {r : Round} {a z : Fold}

theorem append (left : Leg s ks u) (right : Leg u ls t) : Leg s (ks ++ ls) t := by
  obtain ⟨es,rfl,first,front⟩ := left
  obtain ⟨fs,rfl,second,back⟩ := right
  refine ⟨es ++ fs,List.map_append,ConcreteActions.span_append first second,?_⟩
  rw [front,back,List.flatMap_append,List.append_assoc]

theorem one (e : Event) (head : e.input = s.seed) (last : t.seed = e.next Blake.hashes)
    (clock : t.c.prior = s.c.prior + e.slot.ticks)
    (act : s.c.actions = ConcreteActions.wire (e.frames Blake.hashes s.c.prior) ++ t.c.actions)
    (rd : s.c.reads = e.read Blake.hashes ++ t.c.reads)
    (jobs : t.history.reverse = s.history.reverse ++ e.jobs)
    (cut : s.c.tape = body e ++ t.c.tape) : Leg s [e.slot] t := by
  refine ⟨[e],rfl,⟨⟨head,last⟩,?_,?_,?_,?_⟩,?_⟩
  · simpa only [ticks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using clock
  · simpa only [stamp,List.append_nil] using act
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using jobs
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using cut

theorem commit {n : Nat} {red : Bool} {xs : Words}
    (ok : DenseWhir.commit s n red = some (xs,t)) : Leg s [.commit n false 0] t := by
  obtain ⟨take,len,_,seed,tail,_,clock,rd,act,jobs⟩ := DenseWhir.commit_words ok
  have ha := DenseAbsorbs.take_prefix (DenseQuerySender.action ok)
  rw [← act] at ha
  rw [← len]
  refine one (.commit s.seed xs false 0) rfl seed clock ?_ rd.symm ?_ ?_
  · rw [ConcreteActions.commit_wire]
    exact ha
  · simp only [jobs,Event.jobs,List.append_nil]
  · rw [body,take,tail,List.take_append_drop]

theorem gate {bits n : Nat} {raw : Words}
    (ok : DenseWhir.gate s bits n = some (raw,t)) : Leg s [.work bits n] t := by
  simp only [DenseWhir.gate] at ok
  split at ok
  · rename_i lo hi tail tape
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,test,last⟩ := ok
    split at test
    · rename_i check
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
      refine one (.work s.seed lo hi bits n) rfl rfl ?_ rfl
        (DenseAbsorbs.take_prefix (beq_iff_eq.mp check)) ?_ ?_
      · exact Nat.add_assoc s.c.prior 1 n
      · simp only [List.reverse_cons,Event.jobs]
      · simp [body,DenseGkr.Cursor.skip,tape]
    · contradiction
  · contradiction

theorem fresh {d : Ext.Elem} (ok : DenseWhir.fresh s = some (d,t)) : Leg s [.fresh] t := by
  have f := DenseShift.fresh_at ok
  obtain ⟨act,rd,clock,jobs⟩ := f.next
  refine one (.fresh s.seed) rfl f.reply clock ?_ ?_ ?_ ?_
  · rw [act,ConcreteActions.fresh_wire]
    exact DenseAbsorbs.take_prefix f.actions
  · rw [rd]
    exact DenseAbsorbs.take_prefix f.reads
  · simp only [jobs,Event.jobs,List.append_nil]
  · exact (DenseWireShift.cursor ok).1.symm

theorem quad {bits : Nat} {q v w : Ext.Elem}
    (ok : DenseWhir.quadratic bits s q = some (t,v,w)) :
    Leg s (ConcreteActions.quad bits) t := by
  simp only [DenseWhir.quadratic,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨_,b⟩,com,_,_,⟨_,c⟩,work,out⟩ := ok
  simp only [Option.some.injEq,Prod.mk.injEq] at out
  obtain ⟨rfl,rfl,rfl⟩ := out
  obtain ⟨es,sch,h,tape⟩ := append (commit com) (gate work)
  exact ⟨es,sch,⟨h.path,h.clock,h.actions,h.reads,h.history⟩,tape⟩

theorem folds {xs ys : List Ext.Elem} {ns : List Nat} {bits : Nat}
    (ok : ns.foldlM (fun p _ => DenseWhir.foldOne bits p) (a,xs) = some (z,ys)) :
    Leg a.s ((List.replicate ns.length (ConcreteActions.quad bits)).flatten) z.s := by
  induction ns generalizing a xs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a,xs) = some (z,ys) from ok))
    exact ⟨[],rfl,⟨rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩,rfl⟩
  | cons i ns ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,vs⟩,step,tail⟩ := ok
    simp only [DenseWhir.foldOne,Bind.bind,pure] at step
    split at step <;> try contradiction
    obtain ⟨⟨_,_,_⟩,query,result⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    rw [List.length_cons,List.replicate_succ,List.flatten_cons]
    exact append (quad query) (ih tail)

/-- The header endpoint is the state just before opens. The final state
has only its proof cursor modified by the opening loop. -/
def Through (s : State) (ks : List Slot) (n : Nat) (t : State) :=
  ∃ u k, Leg s ks u ∧ u.c.tape = s.c.tape.drop n ∧ t = {u with c := u.c.skip k}

theorem update {as : List Ext.Elem} (ok : DenseWhir.update r a as = some z) :
    Through a.s (ConcreteActions.more r) 138 z.s := by
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,cap,⟨_,_⟩,out,⟨_,_⟩,value,⟨_,_⟩,query,⟨_,v⟩,delta,_,opened,result⟩ := ok
  cases result
  obtain ⟨k,skip⟩ := ConcreteActions.openings opened
  have first := append (commit cap) (gate out)
  have second := append (commit value) (append (gate query) (fresh delta))
  refine ⟨v,k,append first second,?_,?_⟩
  · have left := MerkleReadback.together (MerkleReadback.commit_span cap)
      (MerkleReadback.gate_span out)
    have right := MerkleReadback.together (MerkleReadback.commit_span value)
      (MerkleReadback.gate_span query)
    rw [(DenseWireShift.cursor delta).1]
    exact (MerkleReadback.together left right).tail
  · rw [skip]

theorem finishRound {as : List Ext.Elem} (ok : DenseWhir.finish r a as = some z) :
    Through a.s (ConcreteActions.last r) 14 z.s := by
  simp only [DenseWhir.finish,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,head,⟨_,v⟩,query,_,opened,tail⟩ := ok
  split at tail <;> try contradiction
  simp only [Option.bind_eq_some_iff] at tail
  obtain ⟨_,_,result⟩ := tail
  cases result
  obtain ⟨k,skip⟩ := ConcreteActions.openings opened
  refine ⟨v,k,append (commit head) (gate query),?_,?_⟩
  · exact (MerkleReadback.together (MerkleReadback.commit_span head)
      (MerkleReadback.gate_span query)).tail
  · rw [skip]

theorem header (ok : DenseWhir.round a r = some z) :
    Through a.s (ConcreteActions.layout r) (MerkleReadback.header r) z.s := by
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,start,tail⟩ := ok
  have leg := folds start
  have cut := MerkleReadback.folds_span start
  rw [List.length_range] at leg cut
  rw [ConcreteActions.layout,MerkleReadback.header]
  split at tail
  · rename_i last
    simp only [last,↓reduceIte]
    obtain ⟨v,k,h,drop,eq⟩ := finishRound tail
    refine ⟨v,k,append leg h,?_,eq⟩
    rw [drop,cut.tail,List.drop_drop]
  · rename_i more
    simp only [more,↓reduceIte]
    obtain ⟨v,k,h,drop,eq⟩ := update tail
    refine ⟨v,k,append leg h,?_,eq⟩
    rw [drop,cut.tail,List.drop_drop]

/-! The first job reads the nonce at 136. Every following GKR payload
comes from the moving cursor in DenseAbsorbs.generate. -/

theorem nonce {xs : Words} {l h : Word} (lo : xs[136]? = some l)
    (hi : xs[137]? = some h) : xs.drop 136 = l :: h :: xs.drop 138 := by
  have p : (xs.drop 136)[0]? = some l := by rw [List.getElem?_drop]; exact lo
  have q : (xs.drop 136)[1]? = some h := by rw [List.getElem?_drop]; exact hi
  have d : xs.drop 138 = (xs.drop 136).drop 2 := by rw [List.drop_drop]
  rw [d]
  generalize hw : xs.drop 136 = ws at p q ⊢
  cases ws with
  | nil => simp at p
  | cons i tail =>
    cases tail with
    | nil => simp at q
    | cons j rest =>
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at p q
      rw [p,q]
      all_goals rfl

theorem gkr_tape (f : DenseAbsorbs.Frame) (ops : List DenseAbsorbs.Op) :
    f.tape = (ConcreteActions.generate f ops).flatMap body ++
      (DenseAbsorbs.run Blake.hashes f ops).result.tape := by
  induction ops generalizing f with
  | nil => rfl
  | cons k ops ih =>
    rw [ConcreteActions.generate,DenseAbsorbs.run,List.flatMap_cons,List.append_assoc]
    let a := (DenseAbsorbs.generate Blake.hashes f k).result
    change f.tape = f.tape.take k.size ++ ((ConcreteActions.generate a ops).flatMap body ++
      (DenseAbsorbs.run Blake.hashes a ops).result.tape)
    rw [← ih a]
    exact (List.take_append_drop k.size f.tape).symm

def origin (v : View) (e tape calls reads actions : Words) : State :=
  ⟨DenseGkr.incoming v e,⟨136,tape.drop 136,calls,0,reads,actions⟩,[]⟩

variable {v : View} {e ref tape calls reads actions : Words} {l h : Word} {g : DenseGkr.State}
attribute [local irreducible] DenseAbsorbs.run DenseAbsorbs.plan ConcreteActions.generate

attribute [local irreducible] DenseGkr.plan

private theorem front_steps (go : DenseWhir.front v e ref tape calls reads actions = some g)
    (lo : tape[136]? = some l) (hi : tape[137]? = some h)
    (prior : g.rest.prior = 50) (es : List Event)
    (shape : es.map Event.slot = DenseAbsorbs.plan.map ConcreteActions.gslot)
    (path : ConcreteActions.Follows Blake.hashes (DenseAbsorbs.incoming v e l h) es g.layer.seed)
    (clock : 50 = 3 + ticks es)
    (ha : actions = ConcreteActions.wire (stamp Blake.hashes 3 es) ++ g.rest.actions)
    (hr : reads = DenseGates.lookupRead v e l h ++
      (es.flatMap (Event.read Blake.hashes) ++ g.rest.reads))
    (jobs : es.flatMap Event.jobs = [])
    (consumed : tape.drop 138 = es.flatMap body ++ tape.drop 9294) :
    Leg (origin v e tape calls reads actions) ConcreteActions.headPlan
      (DenseBatch.before v e l h g) := by
  let x := Event.work (DenseGkr.incoming v e) l h 0 2
  refine ⟨x::es,?_,⟨⟨rfl,path⟩,?_,?_,?_,?_⟩,?_⟩
  · change (x::es).map Event.slot = Slot.work 0 2 :: DenseAbsorbs.plan.map ConcreteActions.gslot
    rw [List.map_cons,shape]
    all_goals rfl
  · change g.rest.prior = 0 + ticks (x::es)
    rw [prior,Nat.zero_add]
    exact clock
  · exact ha
  · change reads = _ ++ _
    rw [List.flatMap_cons,List.append_assoc]
    exact hr
  · change [DenseGates.header v e l h] = (x::es).flatMap Event.jobs
    rw [List.flatMap_cons,jobs,List.append_nil]
    all_goals rfl
  · change tape.drop 136 = (x::es).flatMap body ++ g.rest.tape
    rw [nonce lo hi,List.flatMap_cons,List.append_assoc,
      (DenseGkr.checked_prefix (DenseWhir.from_prefix go)).2.2.1]
    rw [consumed]
    all_goals rfl

theorem front (go : DenseWhir.front v e ref tape calls reads actions = some g)
    (lo : tape[136]? = some l) (hi : tape[137]? = some h)
    (prior : g.rest.prior = 50) :
    Leg (origin v e tape calls reads actions) ConcreteActions.headPlan
      (DenseBatch.before v e l h g) := by
  let f : DenseAbsorbs.Frame := ⟨DenseAbsorbs.incoming v e l h,tape.drop 138,3⟩
  have room : (DenseAbsorbs.plan.map DenseAbsorbs.Op.size).sum ≤ f.tape.length := by
    have le := (DenseGkrPosted.front_room go).2.2
    change _ ≤ (tape.drop 138).length
    rw [DenseAbsorbs.sizes.2.1,List.length_drop]
    omega
  obtain ⟨shape,path,clock,act,rd,jobs⟩ := ConcreteActions.gkr f DenseAbsorbs.plan room
  have consumed := gkr_tape f DenseAbsorbs.plan
  obtain ⟨out,hr,ha⟩ := DenseAbsorbs.prefix_match go lo hi
  change (DenseAbsorbs.run Blake.hashes f DenseAbsorbs.plan).result =
    DenseAbsorbs.Frame.mk g.layer.seed (tape.drop 9294) 50 at out
  rw [out] at path clock consumed
  let es := ConcreteActions.generate f DenseAbsorbs.plan
  change reads = DenseGates.lookupRead v e l h ++
    (DenseAbsorbs.run Blake.hashes f DenseAbsorbs.plan).reads ++ g.rest.reads at hr
  change actions = (DenseAbsorbs.run Blake.hashes f DenseAbsorbs.plan).actions ++
    g.rest.actions at ha
  rw [act] at ha
  rw [rd,List.append_assoc] at hr
  exact front_steps go lo hi prior es shape path clock ha hr jobs consumed

/-! Insert one opening at each empty instruction. These are scheduled
positions, never positions obtained by sorting the transcript prior. -/

inductive Move where
  | tx (event : Event)
  | auth (opening : Visit)

def Move.op : Move → Option Slot
  | .tx x => some x.slot
  | .auth _ => none

def Move.words : Move → Words
  | .tx x => body x
  | .auth b => b.payload

def Move.events : Move → List Event
  | .tx x => [x]
  | .auth _ => []

def Move.visits : Move → List Visit
  | .tx _ => []
  | .auth b => [b]

def events (ms : List Move) := ms.flatMap Move.events
def visits (ms : List Move) := ms.flatMap Move.visits
def payload (ms : List Move) := ms.flatMap Move.words

def instructions (r : Round) : List (Option Slot) :=
  (ConcreteActions.layout r).map some ++ List.replicate r.queries none

def lead := ConcreteActions.headPlan ++ [Slot.work 11 1]
def program := lead.map some ++ DenseWhir.schedule.flatMap instructions

def Tagged : Nat → Nat → List Move → Prop
  | _,_,[] => True
  | i,j,.tx e::ms => Tagged (i+(body e).length) (j+e.slot.ticks) ms
  | i,j,.auth v::ms => v.pos = i ∧ v.prior = j ∧ Tagged (i+v.payload.length) j ms

theorem tagged_append (ms ns : List Move) (i j : Nat) (first : Tagged i j ms)
    (second : Tagged (i+(payload ms).length) (j+ticks (events ms)) ns) :
    Tagged i j (ms ++ ns) := by
  induction ms generalizing i j with
  | nil => exact second
  | cons m ms ih =>
    cases m with
    | tx e =>
      rw [List.cons_append,Tagged]
      apply ih _ _ first
      change Tagged (i+(body e ++ payload ms).length) (j+ticks (e::events ms)) ns at second
      simpa only [List.length_append,ticks,List.map_cons,List.sum_cons,Nat.add_assoc] using second
    | auth v =>
      rw [List.cons_append,Tagged]
      rw [Tagged] at first
      refine ⟨first.1,first.2.1,ih _ _ first.2.2 ?_⟩
      change Tagged (i+(v.payload ++ payload ms).length) (j+ticks (events ms)) ns at second
      rwa [List.length_append,← Nat.add_assoc] at second

theorem tagged_tx (es : List Event) (i j : Nat) : Tagged i j (es.map Move.tx) := by
  induction es generalizing i j with
  | nil => exact True.intro
  | cons x xs ih => exact ih _ _

theorem tagged_history {ctx : DenseWhir.Context} {qs : List DenseWhir.Query}
    {hs : List DensePaths.Hit} {s t : DenseWhir.Stack}
    (hist : DensePaths.History ctx qs s t hs) (well : DenseSavedWidth.Well s) :
    Tagged s.c.pos s.c.prior ((hs.map (MerkleReadback.visit ctx.r ctx.cap)).map Move.auth) := by
  induction hist with
  | nil => exact True.intro
  | @cons s u t q qs data hs step _ ih =>
    let hit : DensePaths.Hit := ⟨q,s,qs.head?.map DenseWhir.Query.tree,data,u⟩
    have ok : hit.checked ctx := step
    have slice := MerkleReadback.one_cut ok well
    have rest := ih (DenseSavedWidth.authenticated step well)
    change Tagged hit.after.c.pos hit.after.c.prior _ at rest
    rw [slice.span.pos,slice.separate.2.2.2] at rest
    exact ⟨rfl,rfl,rest⟩

def Part (s : State) (ops : List (Option Slot)) (vs : List Visit) (t : State) :=
  ∃ ms, ms.map Move.op = ops ∧ visits ms = vs ∧ Span s (events ms) t ∧
    s.c.tape = payload ms ++ t.c.tape ∧ Tagged s.c.pos s.c.prior ms ∧
    t.c.pos = s.c.pos + (payload ms).length

theorem concat {is js : List (Option Slot)} {vs ws : List Visit}
    (x : Part s is vs u) (y : Part u js ws t) : Part s (is ++ js) (vs ++ ws) t := by
  obtain ⟨ms,rfl,rfl,left,cut,tags,p1⟩ := x
  obtain ⟨ns,rfl,rfl,right,rest,more,p2⟩ := y
  refine ⟨ms ++ ns,List.map_append,List.flatMap_append,?_,?_,?_,?_⟩
  · rw [events,List.flatMap_append]
    exact ConcreteActions.span_append left right
  · rw [cut,rest,← List.append_assoc]
    simp only [payload,List.flatMap_append]
  · apply tagged_append _ _ _ _ tags
    rwa [← p1,← left.clock]
  · rw [p2,p1,Nat.add_assoc]
    simp only [payload,List.flatMap_append,List.length_append]

theorem only_tx (es : List Event) :
    (es.map Move.tx).map Move.op = (es.map Event.slot).map some ∧
    events (es.map Move.tx) = es ∧ visits (es.map Move.tx) = [] ∧
    payload (es.map Move.tx) = es.flatMap body := by
  induction es with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp only [events,visits,payload] at ih
    simp only [events,visits,payload,List.map_cons,List.flatMap_cons,Move.events,Move.visits,
      Move.words,Move.op,List.singleton_append,List.nil_append,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,
      and_self]

theorem only_auth (vs : List Visit) :
    (vs.map Move.auth).map Move.op = List.replicate vs.length none ∧
    events (vs.map Move.auth) = [] ∧ visits (vs.map Move.auth) = vs ∧
    payload (vs.map Move.auth) = MerkleReadback.wire vs := by
  induction vs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp only [events,visits,payload,MerkleReadback.wire] at ih
    simp only [events,visits,payload,MerkleReadback.wire,List.map_cons,List.flatMap_cons,
      Move.events,Move.visits,Move.words,Move.op,List.singleton_append,List.nil_append,
      List.length_cons,List.replicate_succ,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,and_self]

theorem firstPart (ok : Leg s ks t)
    (balance : s.c.pos + s.c.tape.length = t.c.pos + t.c.tape.length) :
    Part s (ks.map some) [] t := by
  obtain ⟨es,rfl,h,cut⟩ := ok
  obtain ⟨sch,tx,auth,words⟩ := only_tx es
  refine ⟨es.map Move.tx,sch,auth,?_,?_,tagged_tx _ _ _,?_⟩
  · rw [tx]; exact h
  · rw [words]; exact cut
  · rw [cut,List.length_append] at balance
    rw [words]
    omega

theorem roundPart {b : DensePaths.Batch} (run : DensePaths.AtRound r a z b) :
    Part a.s (instructions r) (MerkleReadback.batchVisits b) z.s := by
  obtain ⟨u,k,⟨es,shape,span,cut⟩,drop,last⟩ := header run.1
  obtain ⟨slice,_,len⟩ := MerkleReadback.batch run
  have pos := (MerkleReadback.header_span run).tail
  have tail : u.c.tape = MerkleReadback.wire (MerkleReadback.batchVisits b) ++ z.s.c.tape :=
    (drop.trans pos.symm).trans slice.1
  have finalSpan : Span a.s es z.s := by
    rw [last]
    exact ⟨span.path,span.clock,span.actions,span.reads,span.history⟩
  obtain ⟨a1,a2,a3,a4⟩ := only_tx es
  obtain ⟨b1,b2,b3,b4⟩ := only_auth (MerkleReadback.batchVisits b)
  have start := MerkleReadback.header_span run
  have width : (es.flatMap body).length = MerkleReadback.header r := by
    have h := congrArg List.length cut
    rw [List.length_append,drop,← pos] at h
    have bound := start.size
    omega
  refine ⟨es.map Move.tx ++ (MerkleReadback.batchVisits b).map Move.auth,?_,?_,?_,?_,?_,?_⟩
  · rw [List.map_append,a1,b1,shape,len,instructions]
  · rw [show ∀ xs ys, visits (xs ++ ys) = visits xs ++ visits ys from
        fun _ _ => List.flatMap_append,a3,b3,List.nil_append]
  · rw [show ∀ xs ys, events (xs ++ ys) = events xs ++ events ys from
        fun _ _ => List.flatMap_append,a2,b2,List.append_nil]
    exact finalSpan
  · rw [show ∀ xs ys, payload (xs ++ ys) = payload xs ++ payload ys from
        fun _ _ => List.flatMap_append,a4,b4,cut,tail,List.append_assoc]
  · apply tagged_append _ _ _ _ (tagged_tx _ _ _)
    rw [a4,width,← start.pos,a2,← finalSpan.clock,slice.separate.2.2.2]
    obtain ⟨_,_,_,_,empty,_,_,recorded,_⟩ := run
    have well : DenseSavedWidth.Well b.start.stack := by
      intro w mem
      rw [empty] at mem
      contradiction
    exact tagged_history recorded.2 well
  · rw [show ∀ xs ys, payload (xs ++ ys) = payload xs ++ payload ys from
        fun _ _ => List.flatMap_append,a4,b4,List.length_append,width,
        slice.span.pos,start.pos,Nat.add_assoc]

theorem sequence {rs : List Round} {bs : List DensePaths.Batch}
    (run : DensePaths.Sequence a rs z bs) :
    Part a.s (rs.flatMap instructions) (MerkleReadback.logOf bs) z.s := by
  induction run with
  | nil => exact ⟨[],rfl,rfl,⟨rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩,rfl,True.intro,rfl⟩
  | cons step _ ih =>
    rw [List.flatMap_cons,MerkleReadback.logOf,List.flatMap_cons]
    exact concat (roundPart step) ih

variable {x : Data} {p : Prepared} {vs : List Visit}

theorem partition (h : MerkleReadback.Verified x p vs) :
    Part (origin p.view x.challenges x.proof x.requests x.reads x.actions)
      program vs p.fold.s := by
  obtain ⟨g,l,r,a,bs,go,lo,hi,init,pos,_,seq,rfl⟩ := h.source
  obtain ⟨_,start⟩ := DenseBatch.actual init
  have first := append (front go lo hi start.prior) (gate start.read)
  have balance : 136 + (x.proof.drop 136).length = a.s.c.pos + a.s.c.tape.length := by
    have room := (DenseGkrPosted.front_room go).2.2
    have n : g.rest.tape.length = 2 + a.s.c.tape.length := (MerkleReadback.gate_span start.read).size
    rw [(DenseGkr.checked_prefix (DenseWhir.from_prefix go)).2.2.1,List.length_drop] at n
    rw [pos,List.length_drop]
    omega
  exact concat (firstPart first balance) (sequence seq)

/-! The independently obtained transcript witness is unique. Equal
seeds do not identify an occurrence. The matching work head supplies
the nonce, and the matching commit head supplies the entire payload. -/

theorem head_equal {a b : Event} {fs gs : List Frame} {js ks : List DenseWhir.Work}
    {p : Nat} (slot : a.slot = b.slot) (seed : a.input = b.input)
    (frames : a.frames Blake.hashes p ++ fs = b.frames Blake.hashes p ++ gs)
    (jobs : a.jobs ++ js = b.jobs ++ ks) : a = b := by
  cases a <;> cases b <;> simp only [Event.slot] at slot <;> try contradiction
  · obtain ⟨_,d,n⟩ := Slot.commit.inj slot
    simp only [Event.frames,List.cons_append] at frames
    have data := congrArg Frame.data (List.cons.inj frames).1
    simp only [Event.input] at seed
    dsimp only at data
    rw [seed,data,d,n]
  · obtain ⟨bits,n⟩ := Slot.work.inj slot
    simp only [Event.jobs,List.singleton_append] at jobs
    have key := (List.cons.inj jobs).1
    have lo := congrArg DenseWhir.Work.lo key
    have hi := congrArg DenseWhir.Work.hi key
    simp only [Event.input] at seed
    dsimp only at lo hi
    rw [seed,lo,hi,bits,n]
  · exact congrArg Event.fresh seed

theorem unique {xs ys : List Event} {seed out stop : Seed} {p : Nat}
    (left : Follows Blake.hashes seed xs out) (right : Follows Blake.hashes seed ys stop)
    (shape : xs.map Event.slot = ys.map Event.slot)
    (frames : stamp Blake.hashes p xs = stamp Blake.hashes p ys)
    (jobs : xs.flatMap Event.jobs = ys.flatMap Event.jobs) : xs = ys := by
  induction xs generalizing seed p ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at shape
  | cons a xs ih =>
    cases ys with
    | nil => simp at shape
    | cons b ys =>
      rw [List.map_cons,List.map_cons] at shape
      rw [stamp,stamp] at frames
      rw [List.flatMap_cons,List.flatMap_cons] at jobs
      obtain ⟨sa,la⟩ := left
      obtain ⟨sb,lb⟩ := right
      have eq := head_equal (List.cons.inj shape).1 (sa.trans sb.symm) frames jobs
      subst b
      have tail := ih la lb (List.cons.inj shape).2
        (List.append_cancel_left frames) (List.append_cancel_left jobs)
      rw [tail]

theorem slots (ms : List Move) :
    (events ms).map Event.slot = (ms.map Move.op).filterMap id := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold events at ih ⊢
    cases m with
    | tx e => exact congrArg (List.cons e.slot) ih
    | auth => exact ih

theorem program_slots : program.filterMap id = ConcreteActions.plan := by decide +kernel

variable {es : List Event}

theorem same_events (h : ActionReadback.Bound x p es) {ms : List Move}
    (shape : ms.map Move.op = program)
    (span : Span (origin p.view x.challenges x.proof x.requests x.reads x.actions)
      (events ms) p.fold.s) : events ms = es := by
  have inv := h.inventory
  have sch : (events ms).map Event.slot = ConcreteActions.plan := by
    rw [slots,shape,program_slots]
  have frames := ConcreteActions.stamp_marks Blake.hashes 0 (events ms)
  rw [sch] at frames
  let fs := stamp Blake.hashes 0 (events ms)
  have marks : fs.map Frame.mark = ConcreteActions.marks := frames
  have len : fs.length = 747 := by
    rw [← List.length_map (f := Frame.mark),marks,ConcreteActions.counts.1]
  have fit : ∀ m ∈ fs.map Frame.mark, ConcreteActions.Fits m := by
    rw [marks]
    exact ConcreteActions.fits
  have act : x.actions = ConcreteActions.wire fs ++ p.fold.s.c.actions := span.actions
  rw [inv.endActions] at act
  have test := ConcreteActions.parse_wire fs [] fit
  rw [len,← act] at test
  have eq : fs = p.frames := congrArg Prod.fst (Option.some.inj (test.symm.trans inv.allFrames))
  have chain := inv.chain
  have stamped := inv.frames
  rw [ConcreteBlocks.transcript_eq] at chain stamped
  have jobs : p.fold.s.history.reverse = (events ms).flatMap Event.jobs := span.history
  exact unique span.path chain (sch.trans inv.schedule.symm) (eq.trans stamped)
    (jobs.symm.trans inv.history)

/-! Reconstruction requires the proof, initial seed, public program and
visits computed by MerkleReadback. It has no event-list input. -/

def recoverEvent (seed : Seed) (xs : Words) : Slot → Option Event
  | .commit k d n => some (.commit seed (xs.take k) d n)
  | .work b n =>
    match xs with
    | l::h::_ => some (.work seed l h b n)
    | _ => none
  | .fresh => some (.fresh seed)

theorem recover_head (a : Event) (xs : Words) :
    recoverEvent a.input (body a ++ xs) a.slot = some a := by
  cases a with
  | commit => simp only [recoverEvent,Event.slot,Event.input,body,List.take_left]
  | work => rfl
  | fresh => rfl

def rebuild : List (Option Slot) → Seed → Words → List Visit → Option (List Move)
  | [],_,xs,vs => if xs.isEmpty && vs.isEmpty then some [] else none
  | some k::ops,seed,xs,vs => do
    let a ← recoverEvent seed xs k
    let tail ← rebuild ops (a.next Blake.hashes) (xs.drop (body a).length) vs
    return .tx a :: tail
  | none::_,_,_,[] => none
  | none::ops,seed,xs,v::vs => do
    guard (xs.take v.payload.length == v.payload)
    let tail ← rebuild ops seed (xs.drop v.payload.length) vs
    return .auth v :: tail

theorem rebuild_exact (ms : List Move) {seed out : Seed}
    (path : Follows Blake.hashes seed (events ms) out) :
    rebuild (ms.map Move.op) seed (payload ms) (visits ms) = some ms := by
  induction ms generalizing seed with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | tx a =>
      change Follows Blake.hashes seed (a :: events ms) out at path
      obtain ⟨eq,tail⟩ := path
      change rebuild (some a.slot :: ms.map Move.op) seed (body a ++ payload ms)
        (visits ms) = some (.tx a :: ms)
      rw [← eq]
      simp only [rebuild,recover_head,Bind.bind,Option.bind_some,List.drop_left,ih tail,pure]
    | auth v =>
      change Follows Blake.hashes seed (events ms) out at path
      change rebuild (none :: ms.map Move.op) seed (v.payload ++ payload ms)
        (v :: visits ms) = some (.auth v :: ms)
      simp only [rebuild,List.take_left,beq_self_eq_true,guard,↓reduceIte,pure,Bind.bind,
        Option.bind_some,List.drop_left,ih path]

def recover (x : Data) (p : Prepared) (vs : List Visit) :=
  rebuild program (DenseGkr.incoming p.view x.challenges) (x.proof.drop 136) vs

structure Joined (x : Data) (p : Prepared) (es : List Event) (vs : List Visit)
    (ms : List Move) : Prop where
  run : recover x p vs = some ms
  shape : ms.map Move.op = program
  transcript : events ms = es
  openings : visits ms = vs
  proof : x.proof.drop 136 = payload ms
  headWords : x.proof.take 136 = p.view.tops ++ p.view.init
  anchors : Tagged 136 0 ms
  path : Span (origin p.view x.challenges x.proof x.requests x.reads x.actions)
    (events ms) p.fold.s

theorem joined (h : ActionReadback.Bound x p es) (m : MerkleReadback.Verified x p vs) :
    ∃ ms, Joined x p es vs ms := by
  obtain ⟨ms,shape,seen,span,cut,tags,_⟩ := partition m
  change x.proof.drop 136 = payload ms ++ p.fold.s.c.tape at cut
  rw [m.finish.2,List.append_nil] at cut
  obtain ⟨_,_,_,_,_,go,_⟩ := m.source
  have first := DenseWhir.from_prefix go
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at first
  obtain ⟨_,start,_⟩ := first
  obtain ⟨_,_,cap,_⟩ := DenseGkr.checked_front start
  refine ⟨ms,?_,shape,same_events h shape span,seen,cut,cap,tags,span⟩
  rw [recover,← shape,cut,← seen]
  exact rebuild_exact ms span.path

/-! A turn owns its verifier rows. A commit owns the seeded chain and
possibly a zero-row digest view. A work check owns the ten-word hash.
Raw block zero copies an existing digest. Only later blocks add links.
A fresh turn owns its single hash through the tag-2 frame. Its timed
route and the following raw copy refer to this same row. -/

def workRows : Event → List ConcreteBlocks.Entry
  | .work seed lo hi _ _ => ordinaryLog (DenseLinks.rootInput seed lo hi)
  | _ => []

def linkRows (rs : Words) (r : Route) : List ConcreteBlocks.Entry :=
  if r.kind = .fresh then [] else ordinaryLog ((rs.drop r.keyAt).take 8)

def moreRows (rs : Words) (base : Nat) (e : Event) :=
  (ActionReadback.localRoutes base e.slot).flatMap (linkRows rs)

def Move.rows (rs : Words) (base : Nat) : Move → List ConcreteBlocks.Entry
  | .tx e => e.rows ++ workRows e ++ moreRows rs base e
  | .auth v => v.rows

def Move.width : Move → Nat
  | .tx e => e.slot.readSize
  | .auth _ => 0

def blocks (rs : Words) : Nat → List Move → List ConcreteBlocks.Entry
  | _,[] => []
  | p,m::ms => Move.rows rs p m ++ blocks rs (p+m.width) ms

def readBase (ms : List Move) := ((events ms).flatMap (Event.read ConcreteBlocks.transcript)).length
def frameBase (ms : List Move) := (stamp ConcreteBlocks.transcript 0 (events ms)).length
def actionBase (ms : List Move) :=
  (ConcreteActions.wire (stamp ConcreteBlocks.transcript 0 (events ms))).length
def jobBase (ms : List Move) := ((events ms).flatMap Event.jobs).length
def drawBase (ms : List Move) := (ActionReadback.routes 0 ((events ms).map Event.slot)).length
def proofBase (ms : List Move) := 136 + (payload ms).length

theorem read_width (ms : List Move) : readBase ms = (ms.map Move.width).sum := by
  rw [readBase,ConcreteActions.read_size]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold events at ih ⊢
    cases m <;> simp only [Move.width,Move.events,List.flatMap_cons,List.singleton_append,
      List.nil_append,List.map_cons,List.sum_cons,ih,Nat.zero_add]

theorem blocks_append (rs : Words) (i : Nat) (ms ns : List Move) :
    blocks rs i (ms ++ ns) = blocks rs i ms ++ blocks rs (i+readBase ms) ns := by
  rw [read_width]
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih =>
    rw [List.cons_append,blocks,blocks,ih,List.append_assoc,List.map_cons,
      List.sum_cons,Nat.add_assoc]

theorem link_count (rs : Words) (r : Route) (live : r.kind ≠ .fresh) :
    (linkRows rs r).length = 1 := by
  rw [linkRows,ite_eq_right live,ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,
    ConcreteBlocks.count,List.length_take]
  omega

theorem links_count (rs : Words) (kind : ActionReadback.Kind) (notFresh : kind ≠ .fresh)
    (base n : Nat) :
    ((ActionReadback.links kind base n).flatMap (linkRows rs)).length = n-1 := by
  have aux (js : List Nat) :
      ((js.map fun i => Route.mk kind (base+11*i+3) (base+11*i+14)).flatMap
        (linkRows rs)).length = js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.map_cons,List.flatMap_cons,List.length_append,
        link_count rs (Route.mk kind (base+11*j+3) (base+11*j+14)) notFresh,
        ih,List.length_cons,Nat.add_comm]
  rw [ActionReadback.links,aux,List.length_range]

def extra : Slot → Nat
  | .commit _ _ n => n-1
  | .work _ n => 1+(n-1)
  | .fresh => 0

theorem tx_count (rs : Words) (base : Nat) (e : Event) :
    (Move.rows rs base (.tx e)).length = e.rows.length + extra e.slot := by
  rw [Move.rows,List.length_append,List.length_append,Nat.add_assoc]
  cases e with
  | commit seed data d n =>
    simp only [workRows,List.length_nil,moreRows,Event.slot,ActionReadback.localRoutes,extra,
      links_count rs .gkr (by decide),Nat.zero_add]
  | work seed lo hi bits n =>
    rw [workRows,(ConcreteActions.work_record seed lo hi bits n).2.2.2,
      moreRows,Event.slot,ActionReadback.localRoutes,links_count rs .gated (by decide),extra]
  | fresh seed => rfl

theorem blocks_count (rs : Words) (base : Nat) (ms : List Move) :
    (blocks rs base ms).length =
      ((events ms).flatMap Event.rows).length +
      (((events ms).map Event.slot).map extra).sum +
      (MerkleReadback.rows (visits ms)).length := by
  induction ms generalizing base with
  | nil => rfl
  | cons m ms ih =>
    rw [blocks,List.length_append,ih]
    cases m with
    | tx e =>
      rw [tx_count]
      change _ = ((e::events ms).flatMap Event.rows).length +
        (((e::events ms).map Event.slot).map extra).sum +
        (MerkleReadback.rows (visits ms)).length
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.map_cons,List.sum_cons]
      omega
    | auth b =>
      change b.rows.length + _ = ((events ms).flatMap Event.rows).length +
        (((events ms).map Event.slot).map extra).sum +
        (MerkleReadback.rows (b::visits ms)).length
      simp only [MerkleReadback.rows,List.flatMap_cons,List.length_append]
      omega

theorem extras :
    ConcreteActions.plan.length = 441 ∧ (ConcreteActions.plan.map extra).sum = 108 ∧
    program.length = 1035 ∧
    (ConcreteActions.plan.flatMap Slot.jobs).length = 36 ∧
    (ConcreteActions.plan.map Slot.ticks).sum = 173 := by decide +kernel

theorem work_replayed (e : Event) {a : ConcreteBlocks.Entry} (mem : a ∈ workRows e) :
    ConcreteBlocks.execute a.address = a.states := by
  cases e with
  | commit => cases mem
  | fresh => cases mem
  | work => exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size mem

theorem move_replayed (rs : Words) (i : Nat) (m : Move) {a : ConcreteBlocks.Entry}
    (mem : a ∈ Move.rows rs i m) : ConcreteBlocks.execute a.address = a.states := by
  cases m with
  | auth b =>
    apply MerkleReadback.executed (vs := [b])
    exact List.mem_flatMap.mpr ⟨b,List.mem_cons_self,mem⟩
  | tx e =>
    rw [Move.rows] at mem
    rcases List.mem_append.mp mem with part | links
    · rcases List.mem_append.mp part with act | work
      · rw [← ConcreteActions.frame_rows Blake.hashes 0] at act
        obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp act
        exact ConcreteActions.executed _ j a hit
      · exact work_replayed e work
    · obtain ⟨r,_,one⟩ := List.mem_flatMap.mp links
      unfold linkRows at one
      split at one
      · cases one
      · exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size one

theorem blocks_replayed (rs : Words) (i : Nat) (ms : List Move) {a : ConcreteBlocks.Entry}
    (mem : a ∈ blocks rs i ms) : ConcreteBlocks.execute a.address = a.states := by
  induction ms generalizing i with
  | nil => cases mem
  | cons m ms ih =>
    rw [blocks] at mem
    exact (List.mem_append.mp mem).elim (move_replayed rs i m) (ih (i+m.width))

/-! The book is a compact indexed log. Each position owns a contiguous
interval of rows. The initial hash comes before turn zero. Worker
observations remain in the checked stream, referenced by job and tick.
An unframed opening, or a frame without a compression, retains its place. -/

structure Book where
  incoming : Words
  moves : List Move
  reads : Words
  jobs : List DenseWorkers.Job
  timed : DenseDrawOrder.Advances

def make (x : Data) (p : Prepared) (ms : List Move) : Book :=
  ⟨p.view.tops ++ x.challenges ++ p.view.init,ms,x.reads,p.jobs,p.draws⟩

def Book.rows (b : Book) := ordinaryLog b.incoming ++ blocks b.reads 0 b.moves
def Book.pairs (b : Book) := ActionReadback.routePlan.zip b.timed
def Book.rowBase (b : Book) (pre : List Move) :=
  (ordinaryLog b.incoming).length + (blocks b.reads 0 pre).length

structure Address where
  turn : Nat
  proofWord : Nat
  frame : Nat
  actionWord : Nat
  readWord : Nat
  prior : Nat
  job : Nat
  advance : Nat
  opening : Nat
  compression : Nat
  deriving DecidableEq

def Book.address (b : Book) (pre : List Move) : Address :=
  ⟨pre.length,proofBase pre,frameBase pre,actionBase pre,readBase pre,ticks (events pre),
    jobBase pre,drawBase pre,(visits pre).length,b.rowBase pre⟩

def Move.frames (prior : Nat) : Move → List Frame
  | .tx e => e.frames ConcreteBlocks.transcript prior
  | .auth _ => []

def Move.readWords : Move → Words
  | .tx e => e.read ConcreteBlocks.transcript
  | .auth _ => []

def Move.routes (i : Nat) : Move → List Route
  | .tx e => ActionReadback.localRoutes i e.slot
  | .auth _ => []

structure Cell where
  start : Address
  move : Move
  frames : List Frame
  readWords : Words
  jobs : List DenseWorkers.Job
  advances : List (Route × Nat × Words)
  rows : List ConcreteBlocks.Entry

def Book.cell (b : Book) (pre : List Move) (m : Move) : Cell :=
  let p := b.address pre
  ⟨p,m,Move.frames p.prior m,m.readWords,(b.jobs.drop p.job).take (m.events.flatMap Event.jobs).length,
    (b.pairs.drop p.advance).take (Move.routes p.readWord m).length,
    Move.rows b.reads p.readWord m⟩

def Book.atTurn (b : Book) (i : Nat) : Option Cell :=
  b.moves[i]?.map (b.cell (b.moves.take i))

theorem at_turn (b : Book) (pre post : List Move) (m : Move)
    (pos : b.moves = pre ++ m::post) :
    b.atTurn pre.length = some (b.cell pre m) := by
  rw [Book.atTurn,pos,List.take_left,List.getElem?_append_right (le_refl _),Nat.sub_self]
  all_goals rfl

theorem at_row (b : Book) (pre post : List Move) (m : Move) {i : Nat} {a : ConcreteBlocks.Entry}
    (pos : b.moves = pre ++ m::post) (hit : (b.cell pre m).rows[i]? = some a) :
    b.rows[b.rowBase pre + i]? = some a := by
  change (Move.rows b.reads (readBase pre) m)[i]? = some a at hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [Book.rows,pos,blocks_append,Nat.zero_add,blocks,Book.rowBase,Nat.add_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left lt,hit]

theorem replayed (b : Book) (a : ConcreteBlocks.Entry) (mem : a ∈ b.rows) :
    ConcreteBlocks.execute a.address = a.states := by
  rcases List.mem_append.mp mem with first | rest
  · exact ConcreteBlocks.member_replay ConcreteBlocks.initial_size first
  · exact blocks_replayed _ _ _ rest

theorem rechecked (b : Book) : b.rows.all MerkleReadback.recheck = true := by
  apply List.all_eq_true.mpr
  intro a mem
  unfold MerkleReadback.recheck
  apply decide_eq_true
  rw [replayed b a mem]

theorem tagged_at (pre post : List Move) (v : Visit) {i j : Nat}
    (ok : Tagged i j (pre ++ .auth v :: post)) :
    v.pos = i + (payload pre).length ∧ v.prior = j + ticks (events pre) := by
  induction pre generalizing i j with
  | nil =>
    change Tagged i j (.auth v :: post) at ok
    rw [Tagged] at ok
    exact ⟨ok.1,ok.2.1⟩
  | cons m pre ih =>
    cases m with
    | tx e =>
      rw [List.cons_append,Tagged] at ok
      have h := ih ok
      change v.pos = i + (body e ++ payload pre).length ∧
        v.prior = j + ticks (e :: events pre)
      simpa only [List.length_append,ticks,List.map_cons,List.sum_cons,Nat.add_assoc] using h
    | auth b =>
      rw [List.cons_append,Tagged] at ok
      have h := ih ok.2.2
      change v.pos = i + (b.payload ++ payload pre).length ∧ v.prior = j + ticks (events pre)
      rw [List.length_append,← Nat.add_assoc]
      exact h

variable {ms : List Move}

theorem Joined.proof_at (h : Joined x p es vs ms) (pre post : List Move) (m : Move)
    (pos : ms = pre ++ m::post) :
    (x.proof.drop (proofBase pre)).take m.words.length = m.words := by
  rw [proofBase,← List.drop_drop,h.proof,pos]
  simp only [payload,List.flatMap_append,List.flatMap_cons,List.drop_left,List.take_left]

theorem Joined.auth_at (h : Joined x p es vs ms) (pre post : List Move) (b : Visit)
    (pos : ms = pre ++ .auth b::post) :
    b.pos = proofBase pre ∧ b.prior = ticks (events pre) ∧
    vs[(visits pre).length]? = some b ∧
    (x.proof.drop b.pos).take b.payload.length = b.payload := by
  have tags := h.anchors
  rw [pos] at tags
  obtain ⟨atP,atR⟩ := tagged_at pre post b tags
  rw [Nat.zero_add] at atR
  refine ⟨atP,atR,?_,?_⟩
  · rw [← h.openings,pos]
    simp only [visits,List.flatMap_append,List.flatMap_cons,Move.visits,List.singleton_append,
      List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero]
  · rw [atP]
    exact h.proof_at pre post _ pos

theorem Joined.tx (h : Joined x p es vs ms) (pre post : List Move) (e : Event)
    (pos : ms = pre ++ .tx e::post) : es = events pre ++ e::events post := by
  rw [← h.transcript,pos]
  simp only [events,List.flatMap_append,List.flatMap_cons,Move.events,List.singleton_append]

theorem tx_at (h : ActionReadback.Bound x p es) (j : Joined x p es vs ms)
    (pre post : List Move) (e : Event) (pos : ms = pre ++ .tx e::post) :
    let fs := e.frames ConcreteBlocks.transcript (ticks (events pre))
    let rs := e.read ConcreteBlocks.transcript
    let routes := ActionReadback.localRoutes (readBase pre) e.slot
    (p.frames.drop (frameBase pre)).take fs.length = fs ∧
    (x.actions.drop (actionBase pre)).take (ConcreteActions.wire fs).length =
      ConcreteActions.wire fs ∧
    (x.reads.drop (readBase pre)).take rs.length = rs ∧
    (x.proof.drop (proofBase pre)).take (body e).length = body e ∧
    (ActionReadback.routePlan.drop (drawBase pre)).take routes.length = routes ∧
    (p.fold.s.history.reverse.drop (jobBase pre)).take e.jobs.length = e.jobs ∧
    (ConcreteActions.rows p.frames |>.drop ((events pre).flatMap Event.rows).length
       |>.take e.rows.length) = e.rows ∧ ticks (events pre) + e.slot.ticks ≤ 173 := by
  have splitE := j.tx pre post e pos
  have inv := h.inventory.toInventory
  obtain ⟨act,read,jobs,rows,prior⟩ := inv.occurrence _ _ _ splitE
  dsimp only
  refine ⟨?_,act,read,j.proof_at pre post _ pos,
    ActionReadback.routes_at inv.schedule _ _ _ splitE,jobs,rows,prior⟩
  rw [frameBase,inv.frames,splitE,ConcreteActions.stamp_append,Nat.zero_add,stamp,
    List.drop_left,List.take_left]

theorem zipped {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β} {i : Nat}
    (left : xs[i]? = some a) (right : ys[i]? = some b) :
    (xs.zip ys)[i]? = some (a,b) := by
  induction i generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp at left
    | cons x xs =>
      cases ys with
      | nil => simp at right
      | cons y ys =>
        have ex : x = a := Option.some.inj left
        have ey : y = b := Option.some.inj right
        rw [ex,ey]
        all_goals rfl
  | succ i ih =>
    cases xs with
    | nil => simp at left
    | cons x xs =>
      cases ys with
      | nil => simp at right
      | cons y ys =>
        rw [List.zip_cons_cons,List.getElem?_cons_succ]
        exact ih left right

variable {bs : Bytes} {y : Result} {os : List Observation}

/-- Advance i is both a position in this turn and a timed worker cut.
Equal offsets and identical key/reply pairs are kept by index. -/
theorem timed_at (h : Evidence x bs y es os) (j : Joined x y.plan es vs ms)
    (pre post : List Move) (e : Event) (pos : ms = pre ++ .tx e::post)
    {k : Nat} {r : Route}
    (localHit : (ActionReadback.localRoutes (readBase pre) e.slot)[k]? = some r) :
    let i := drawBase pre + k
    let b := make x y.plan ms
    ∃ d : Nat × Words,
      (b.cell pre (.tx e)).advances[k]? = some (r,d) ∧
      ActionReadback.routePlan[i]? = some r ∧ y.plan.draws[i]? = some d ∧
      (DenseDrawClock.expand ((DenseDrawClock.events 0 os).map Prod.snd))[i]? = some d.1 ∧
      x.advances[17*i]? = some (BitVec.ofNat 32 d.1) ∧ d.1 < 2^32 ∧
      (x.advances.drop (17*i+1)).take 8 = (x.reads.drop r.keyAt).take 8 ∧
      (x.advances.drop (17*i+9)).take 8 = (x.reads.drop r.replyAt).take 8 ∧
      (x.reads.drop r.keyAt).take 8 = d.2 ∧
      (x.reads.drop r.replyAt).take 8 = List.ofFn (ConcreteBlocks.ordinary d.2).get ∧
      (ordinaryLog d.2).length = 1 ∧
      linkRows x.reads r = (if r.kind = .fresh then [] else ordinaryLog d.2) := by
  have lt := (List.getElem?_eq_some_iff.mp localHit).choose
  have cut := ActionReadback.routes_at h.bound.inventory.schedule _ _ _ (j.tx pre post e pos)
  have addr : ActionReadback.routePlan[drawBase pre+k]? = some r := by
    have hit := congrArg (fun rs : List Route => rs[k]?) cut
    change ((ActionReadback.routePlan.drop (drawBase pre)).take
      (ActionReadback.localRoutes (readBase pre) e.slot).length)[k]? = _ at hit
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop] at hit
    exact hit.trans localHit
  have small := (List.getElem?_eq_some_iff.mp addr).choose
  rw [ActionReadback.layout.1] at small
  obtain ⟨r',d,site,draw,clock,time,size,key,reply,input,out,one⟩ :=
    h.advance (drawBase pre+k) small
  have same : r' = r := Option.some.inj (site.symm.trans addr)
  subst r'
  refine ⟨d,?_,addr,draw,clock,time,size,key,reply,input,out,one,?_⟩
  · change (((ActionReadback.routePlan.zip y.plan.draws).drop (drawBase pre)).take
      (ActionReadback.localRoutes (readBase pre) e.slot).length)[k]? = some (r,d)
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
    exact zipped addr draw
  · rw [linkRows,input]

theorem worker_at (h : Evidence x bs y es os) (j : Joined x y.plan es vs ms)
    (pre post : List Move) (seed : Seed) (lo hi : Word) (bits n : Nat)
    (pos : ms = pre ++ .tx (.work seed lo hi bits n)::post) :
    let k := jobBase pre
    let input := DenseLinks.rootInput seed lo hi
    let answer := List.ofFn (ConcreteBlocks.ordinary input)
    let cell := (make x y.plan ms).cell pre (.tx (.work seed lo hi bits n))
    (x.proof.drop (proofBase pre)).take 2 = [lo,hi] ∧
    (x.reads.drop (readBase pre)).take (20+11*n) =
      [0] ++ List.ofFn seed ++ [lo,hi,BitVec.ofNat 32 bits] ++ answer ++
        VerifierReads.raw n (DenseLinks.links DenseDispatch.concrete input n).flatten ∧
    (ordinaryLog input).length = 1 ∧
    ∃ job, cell.jobs = [job] ∧ y.plan.jobs[k]? = some job ∧ job.digest = answer ∧
      DenseFoldResidual.Ordered y.plan.jobs os k job := by
  have splitE := j.tx pre post _ pos
  obtain ⟨read,one,_,_,job,_,_,hit,_,digest,_⟩ :=
    h.work _ _ seed lo hi bits n splitE
  refine ⟨j.proof_at pre post _ pos,read,one,job,?_,hit,digest,
    DenseFoldResidual.chronological h.bound.jobs h.measured.replay h.measured.done hit⟩
  change (y.plan.jobs.drop (jobBase pre)).take 1 = [job]
  have head : (y.plan.jobs.drop (jobBase pre))[0]? = some job := by
    rw [List.getElem?_drop,Nat.add_zero]
    exact hit
  generalize he : y.plan.jobs.drop (jobBase pre) = js at head ⊢
  cases js with
  | nil => simp at head
  | cons a rest =>
    have eq : a = job := Option.some.inj head
    rw [eq]
    all_goals rfl

/-! Inside a turn, expose placement of the recorder actions and the
read ordinals as well as the calls. A route marks a comparison with
the timed producer tape, not a second execution of a verifier hash.
For a WHIR opening, the Visit retains the leaf and every edge and stop. -/

inductive Phase where
  | record (frames : List Frame)
  | compress (rows : List ConcreteBlocks.Entry)
  | route (r : Route)
  | verify (readAt : Nat)
  | raw (readAt : Nat)
  | opening (v : Visit)

def Phase.blocks : Phase → List ConcreteBlocks.Entry
  | .compress rows => rows
  | .opening v => v.rows
  | _ => []

def Phase.frames : Phase → List Frame
  | .record fs => fs
  | _ => []

def Phase.routes : Phase → List Route
  | .route r => [r]
  | _ => []

def continuations (rs : Words) (ls : List Route) : List Phase :=
  ls.flatMap fun r =>
    [.route r,.compress (linkRows rs r),.raw (r.replyAt-3)]

def firstRaw (base n : Nat) : List Phase := if n = 0 then [] else [.raw base]

def phases (rs : Words) (base prior : Nat) : Move → List Phase
  | .auth v => [.opening v]
  | .tx (.commit s data d n) =>
    let e := Event.commit s data d n
    let fs := e.frames ConcreteBlocks.transcript prior
    [.record (fs.take 1),.compress e.rows,.record (fs.drop 1)] ++
      firstRaw base n ++ continuations rs (ActionReadback.localRoutes base e.slot)
  | .tx (.work s lo hi bits n) =>
    let e := Event.work s lo hi bits n
    [.compress (workRows e),.verify base] ++ firstRaw (base+20) n ++
      continuations rs (ActionReadback.localRoutes base e.slot)
  | .tx (.fresh s) =>
    let e := Event.fresh s
    [.route ⟨.fresh,base-8,base+3⟩,.compress e.rows,
      .record (e.frames ConcreteBlocks.transcript prior),.raw base]

def Book.timeline (b : Book) (pre : List Move) (m : Move) :=
  phases b.reads (readBase pre) (ticks (events pre)) m

theorem continue_exact (rs : Words) (ls : List Route) :
    (continuations rs ls).flatMap Phase.blocks = ls.flatMap (linkRows rs) ∧
    (continuations rs ls).flatMap Phase.frames = [] ∧
    (continuations rs ls).flatMap Phase.routes = ls := by
  induction ls with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r ls ih =>
    unfold continuations at ih ⊢
    simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
      Phase.blocks,Phase.frames,Phase.routes,List.nil_append,List.append_nil,
      List.singleton_append,ih.1,ih.2.1,ih.2.2,and_self]

theorem phase_exact (rs : Words) (base prior : Nat) (m : Move) :
    let ps := phases rs base prior m
    ps.flatMap Phase.blocks = Move.rows rs base m ∧
    ps.flatMap Phase.frames = Move.frames prior m ∧
    ps.flatMap Phase.routes = Move.routes base m := by
  cases m with
  | auth v =>
    simp [phases,Phase.blocks,Phase.frames,Phase.routes,Move.rows,Move.frames,Move.routes]
  | tx e =>
    have aux (i n : Nat) :
        (firstRaw i n).flatMap Phase.blocks = [] ∧
        (firstRaw i n).flatMap Phase.frames = [] ∧
        (firstRaw i n).flatMap Phase.routes = [] := by
      unfold firstRaw
      split <;> exact ⟨rfl,rfl,rfl⟩
    have runs := continue_exact rs (ActionReadback.localRoutes base e.slot)
    cases e with
    | commit s data d n =>
      obtain ⟨a,b,c⟩ := aux base n
      simp only [phases,Move.rows,Move.frames,Move.routes,workRows,moreRows,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Phase.blocks,Phase.frames,
        Phase.routes,List.nil_append,List.append_nil,a,b,c,runs.1,runs.2.1,runs.2.2,
        List.take_append_drop,and_self]
    | work s lo hi bits n =>
      obtain ⟨a,b,c⟩ := aux (base+20) n
      simp only [phases,Move.rows,Move.frames,Move.routes,Event.rows,Event.frames,moreRows,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Phase.blocks,Phase.frames,
        Phase.routes,List.nil_append,List.append_nil,a,b,c,runs.1,runs.2.1,runs.2.2,and_self]
    | fresh s =>
      simp [phases,Move.rows,Move.frames,Move.routes,workRows,moreRows,Phase.blocks,
        Phase.frames,Phase.routes,Event.slot,ActionReadback.localRoutes,linkRows]

/-! Numerical cuts are functions of the verified schedule. The first
component counts turns, including earlier visits. -/

structure Cut where
  slots : Nat
  frames : Nat
  actionWords : Nat
  actionRows : Nat
  prior : Nat
  readWords : Nat
  advances : Nat
  jobs : Nat
  deriving DecidableEq

def checkpoint (i : Nat) : Cut :=
  let ks := (program.take i).filterMap id
  let marks := ks.flatMap Slot.marks
  ⟨ks.length,marks.length,(marks.map (fun m => 11+m.2)).sum,
    (marks.map ConcreteActions.Mark.blocks).sum,(ks.map Slot.ticks).sum,
    (ks.map Slot.readSize).sum,(ActionReadback.routes 0 ks).length,
    (ks.flatMap Slot.jobs).length⟩

def measuredCut (pre : List Move) : Cut :=
  ⟨(events pre).length,frameBase pre,actionBase pre,((events pre).flatMap Event.rows).length,
    ticks (events pre),readBase pre,drawBase pre,jobBase pre⟩

theorem checkpoint_at (j : Joined x p es vs ms) (pre post : List Move)
    (pos : ms = pre ++ post) : checkpoint pre.length = measuredCut pre := by
  let h := ConcreteBlocks.transcript
  let ev := events pre
  have marks := ConcreteActions.stamp_marks h 0 ev
  have n := congrArg List.length marks
  rw [List.length_map] at n
  obtain ⟨wire,rows⟩ := ConcreteActions.lengths (stamp h 0 ev)
  rw [marks] at wire
  rw [marks,ConcreteActions.stamp_rows] at rows
  have jobs := congrArg List.length (ConcreteActions.job_bits ev)
  rw [List.length_map] at jobs
  have cut : (program.take pre.length).filterMap id = ev.map Event.slot := by
    rw [← j.shape,pos,← List.map_take,List.take_left]
    exact (slots pre).symm
  unfold checkpoint
  rw [cut]
  dsimp only
  rw [List.length_map,← n,← wire,← rows,← jobs,← ConcreteActions.read_size h ev]
  all_goals rfl

theorem six_cuts :
    checkpoint 375 = ⟨375,712,17148,766,89,1024,55,5⟩ ∧
    checkpoint 718 = ⟨390,720,17468,786,115,1373,67,12⟩ ∧
    checkpoint 883 = ⟨405,728,17788,806,133,1634,71,19⟩ ∧
    checkpoint 936 = ⟨420,736,18108,826,150,1884,74,26⟩ ∧
    checkpoint 979 = ⟨433,743,18399,844,164,2092,76,32⟩ ∧
    checkpoint 1012 = ⟨441,747,18509,851,173,2227,77,36⟩ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-! The action and read inputs are exhausted independently. There is
one tape header, then exactly one shared payload, with no suffix. -/

theorem exhausted (h : Evidence x bs y es os) (j : Joined x y.plan es vs ms) :
    x.proof = (y.plan.view.tops ++ y.plan.view.init) ++ payload ms ∧
    proofBase ms = 141692 ∧
    x.actions = ConcreteActions.wire (stamp ConcreteBlocks.transcript 0 (events ms)) ∧
    x.reads = (events ms).flatMap (Event.read ConcreteBlocks.transcript) ∧
    x.advances = y.plan.draws.flatMap DenseDrawWire.frame ∧
    y.plan.jobs.map DenseWorkers.Job.key = (events ms).flatMap Event.jobs ∧
    ticks (events ms) = 173 ∧ frameBase ms = 747 ∧ actionBase ms = 18509 ∧
    readBase ms = 2227 ∧ jobBase ms = 36 ∧ drawBase ms = 77 := by
  have inv := h.bound.inventory
  have splitProof := (List.take_append_drop 136 x.proof).symm
  rw [j.proof,j.headWords] at splitProof
  have count : proofBase ms = 141692 := by
    rw [proofBase,← j.proof,List.length_drop,MerkleReadback.length_of_data h.bound]
  have time : ticks es = 173 := by rw [ticks,inv.schedule,ConcreteActions.clocks.1]
  unfold frameBase actionBase readBase jobBase drawBase
  rw [j.transcript,← inv.frames,inv.schedule]
  exact ⟨splitProof,count,inv.actionWire,inv.readWire,h.advances,h.bound.order,time,
    inv.count,inv.actionWords,inv.readWords,by rw [← inv.history,inv.searches],
    ActionReadback.layout.1⟩

structure Counts (b : Book) (vs : List Visit) : Prop where
  turns : b.moves.length = 1035
  seed : (ordinaryLog b.incoming).length = 12
  bodyRows : (blocks b.reads 0 b.moves).length = 13216 + MerkleReadback.reused vs
  exactRows : b.rows.length = 13228 + MerkleReadback.reused vs
  limit : b.rows.length ≤ 13744
  pairs : b.pairs.length = 77

theorem counts (h : Evidence x bs y es os) (j : Joined x y.plan es vs ms)
    (m : MerkleReadback.Verified x y.plan vs) : Counts (make x y.plan ms) vs := by
  have inv := h.bound.inventory
  have head := (ActionReadback.incoming h.bound.entry).2.2
  have size : ms.length = 1035 := by
    rw [← List.length_map (f := Move.op),j.shape,extras.2.2.1]
  have bodySize : (blocks x.reads 0 ms).length = 13216 + MerkleReadback.reused vs := by
    rw [blocks_count,j.transcript,j.openings,← inv.order,inv.blocks,inv.schedule,
      extras.2.1,m.counts.exactRows]
    omega
  have total : (make x y.plan ms).rows.length = 13228 + MerkleReadback.reused vs := by
    rw [Book.rows,List.length_append]
    change (ordinaryLog (y.plan.view.tops ++ x.challenges ++ y.plan.view.init)).length +
      (blocks x.reads 0 ms).length = _
    rw [head,bodySize]
    omega
  refine ⟨size,head,bodySize,total,?_,?_⟩
  · rw [total]
    have le := m.counts.popBound
    omega
  · change (ActionReadback.routePlan.zip y.plan.draws).length = 77
    rw [List.length_zip,ActionReadback.layout.1,h.count]
    all_goals rfl

/-- The fixture observation is a conditional specialization. The checker
itself never requires a particular number of saved children. -/
theorem fixture {b : Book} (n : Counts b vs) (m : MerkleReadback.Counts vs)
    (observed : MerkleReadback.reused vs = 469) :
    MerkleReadback.deferred vs = 469 ∧ MerkleReadback.parents vs = 8579 ∧
    (MerkleReadback.rows vs).length = 12726 ∧
    (blocks b.reads 0 b.moves).length = 13685 ∧ b.rows.length = 13697 := by
  rw [← m.pushes,m.parentRows,m.exactRows,n.bodyRows,n.exactRows,observed]
  all_goals decide

/-! Same raw standalone capture as the prior and fold readers. This
does not check a generated producer prefix or select a dispatcher. -/

def capture (x : Data) (bs : Bytes) : DenseRegisteredPrior.Capture :=
  ⟨x.owner,x.challenges,ActionReadback.reference x,x.proof,x.requests,x.reads,x.actions,
    bytesOf x.memStarts,bytesOf x.memEvents,bytesOf x.starts,bytesOf x.events,bs⟩

theorem prior_capture (h : Evidence x bs y es os) :
    ∃ s, DenseRegisteredPrior.Checked (capture x bs) y.plan.fold s y.plan.jobs os y.last.worker := by
  obtain ⟨_,_,_,_,parsed⟩ := App.canonical_owner h.bound.entry.owner
  obtain ⟨owner,top,mem⟩ := DenseRegisteredPrior.registered_owner
    (a := capture x bs) h.bound.registration
  obtain ⟨s,checked⟩ := DenseReceived.extract h.bound.entry.replay
  refine ⟨s,h.bound.registration,owner,top,mem,?_,h.bound.jobs,h.measured.decode,
    h.measured.replay,?_,h.discarded⟩
  · change DenseReceived.Verified (App.parse x.owner) x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions y.plan.fold s
    rw [parsed]
    exact checked
  · rw [h.measured.count]
    exact h.measured.done

theorem worker_order (h : Evidence x bs y es os) :
    ∃! xs, DenseDrawOrder.decode os y.plan.draws = some xs ∧
      xs.flatMap DenseMixTrace.events = os ∧ DenseDrawOrder.stamp 0 xs = y.plan.draws := by
  obtain ⟨xs,ok,unique⟩ := h.measured.weave
  exact ⟨xs,⟨(DenseDrawOrder.corresponds _ _ _).mpr ok,ok⟩,fun _ hk => unique _ hk.2⟩

def consistent (b : Book) : Bool :=
  b.moves.length == 1035 && b.pairs.length == 77 &&
  b.rows.length == 13228 + MerkleReadback.reused (visits b.moves) &&
  b.rows.all MerkleReadback.recheck

def check (x : Data) (p : Prepared) : Option Book := do
  let vs ← MerkleReadback.check x p
  let ms ← recover x p vs
  let b := make x p ms
  if consistent b then some b else none

def summary (b : Book) : String :=
  let vs := visits b.moves
  s!"{b.moves.length} turns, {frameBase b.moves} frames, {readBase b.moves} read words, " ++
  s!"{b.jobs.length} jobs, {b.pairs.length} timed advances, {vs.length} openings, " ++
  s!"{MerkleReadback.reused vs} pops, {(MerkleReadback.rows vs).length} Merkle rows, " ++
  s!"{b.rows.length} verifier compression rows including the incoming seed"

structure Verified (x : Data) (bs : Bytes) (y : Result) (es : List Event)
    (os : List Observation) (b : Book) : Prop where
  source : Evidence x bs y es os
  book : b = make x y.plan b.moves
  merkle : MerkleReadback.Verified x y.plan (visits b.moves)
  joined : Joined x y.plan es (visits b.moves) b.moves
  totals : Counts b (visits b.moves)
  checked : check x y.plan = some b

theorem complete (h : Evidence x bs y es os) :
    ∃ b, Verified x bs y es os b := by
  obtain ⟨vs,pass,m⟩ := MerkleReadback.evidence h
  obtain ⟨ms,j⟩ := joined h.bound m
  have n := counts h j m
  let b := make x y.plan ms
  have eq : visits b.moves = vs := j.openings
  have valid : consistent b = true := by
    change Counts b vs at n
    simp only [consistent,Bool.and_eq_true,beq_iff_eq]
    rw [eq]
    exact ⟨⟨⟨n.turns,n.pairs⟩,n.exactRows⟩,rechecked b⟩
  have computed : check x y.plan = some b := by
    change consistent (make x y.plan ms) = true at valid
    simp only [check,Bind.bind,pass,Option.bind_some,j.run,valid,↓reduceIte]
    all_goals rfl
  refine ⟨b,h,rfl,?_,?_,?_,computed⟩
  · rw [eq]; exact m
  · rw [eq]; exact j
  · rw [eq]; exact n

theorem stream {parts : List Bytes} {c : ActionReadback.Cursor}
    (prepared : ActionReadback.prepare x = some p)
    (pushed : parts.foldlM ActionReadback.push (ActionReadback.boot p.jobs) = some c)
    (eof : ActionReadback.closed c = true) :
    ∃ es os b, Verified x parts.flatten ⟨p,c⟩ es os b := by
  obtain ⟨es,os,_,h,_⟩ := MerkleReadback.stream prepared pushed eof
  exact ⟨es,os,complete h⟩

def combined (raw : ActionReadback.Raw) (parts : List Bytes) : Option (Result × Book) := do
  let y ← ActionReadback.check raw parts
  let x ← ActionReadback.unpack raw
  let b ← check x y.plan
  return (y,b)

theorem combined_sound {raw : ActionReadback.Raw} {parts : List Bytes} {b : Book}
    (ok : combined raw parts = some (y,b)) :
    ∃ (x : Data), ∃ es os, raw = x.map bytesOf ∧ Verified x parts.flatten y es os b := by
  simp only [combined,Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨_,pass,_,read,_,test,out⟩ := ok
  cases out
  obtain ⟨x,es,os,rawEq,h⟩ := ActionReadback.sound pass
  cases Option.some.inj (read.symm.trans (ActionReadback.unpack_iff.mpr rawEq))
  obtain ⟨book,v⟩ := complete h
  cases Option.some.inj (test.symm.trans v.checked)
  exact ⟨_,es,os,rawEq,v⟩

/-! The advance owner is chosen by the pinned job widths. In particular
the first report owns 24 advances, including all GKR continuations.
The proof works for the full 77-element list, including equal offsets. -/

def owners :=
  ((List.range 36).zip DenseDrawClock.widths).flatMap fun q => List.replicate q.2 q.1

theorem owner_plan :
    owners = List.replicate 24 0 ++ List.replicate 31 4 ++
      List.replicate 12 11 ++ List.replicate 4 18 ++ List.replicate 3 25 ++
      List.replicate 2 31 ++ [35] ∧ owners.all (fun i => decide (i < 36)) = true := by
  decide +kernel

def reportTime (ts : List Nat) (i : Nat) := ts[2*i+1]?.getD 0

theorem mapped_widths (f : Nat → Nat) (is ws : List Nat) :
    ((is.map f).zip ws).flatMap (fun q => List.replicate q.2 q.1) =
      ((is.zip ws).flatMap fun q => List.replicate q.2 q.1).map f := by
  induction is generalizing ws with
  | nil => rfl
  | cons i is ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      rw [List.map_cons,List.zip_cons_cons,List.zip_cons_cons,List.flatMap_cons,
        List.flatMap_cons,List.map_append,List.map_replicate,ih]

theorem owner_clock (h : Evidence x bs y es os) :
    y.plan.draws.map Prod.fst =
      owners.map (reportTime (DenseJobClock.stamps 0 y.plan.jobs)) := by
  rw [h.bound.timing,DenseJobClock.offsets,DenseDrawClock.expand]
  exact mapped_widths (reportTime (DenseJobClock.stamps 0 y.plan.jobs)) (List.range 36) DenseDrawClock.widths

theorem after_report (h : Evidence x bs y es os) {i : Nat} {d : Nat × Words}
    (hit : y.plan.draws[i]? = some d) :
    ∃ k w, owners[i]? = some k ∧ k < 36 ∧ d.1 = w+1 ∧
      os[w]? = some (.event (2*k+1)) ∧
      (DenseDrawClock.stops (DenseJobClock.stamps 0 y.plan.jobs))[k]? = some d.1 := by
  have tick : (y.plan.draws.map Prod.fst)[i]? = some d.1 := by
    rw [List.getElem?_map,hit]
    all_goals rfl
  rw [owner_clock h,List.getElem?_map] at tick
  obtain ⟨k,atK,eq⟩ := Option.map_eq_some_iff.mp tick
  have small : k < 36 := of_decide_eq_true
    (List.all_eq_true.mp owner_plan.2 k (List.mem_iff_getElem?.mpr ⟨i,atK⟩))
  obtain ⟨w,stop,report⟩ := (DenseDrawClock.position h.measured.clock).2.2 k small
  have time : (DenseDrawClock.stops (DenseJobClock.stamps 0 y.plan.jobs))[k]? = some d.1 := by
    rw [DenseDrawClock.stops,List.getElem?_map,List.getElem?_range small,Option.map_some]
    exact congrArg some eq
  exact ⟨k,w,atK,small,Option.some.inj (time.symm.trans stop),report,time⟩

/-- The measured stream retains unsuccessful and discarded issues.
The verifier row subtotal does not include these producer operations. -/
theorem speculative (h : Evidence x bs y es os) :
    (DenseWorkers.tickets 0 os).length = y.last.worker.issued ∧
    ∃ skipped : Finset Nat, skipped.card = y.last.worker.issued - 36 ∧
      ∀ i, i ∈ skipped ↔ i ∈ ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset ∧
        ¬ DenseWinners.IsWinner y.plan.jobs os i := by
  obtain ⟨_,sid,_,skipped,cost,all⟩ := h.discarded
  rw [sid] at cost
  exact ⟨h.measured.issued.symm,skipped,cost,all⟩

/-! Optional independent comparison. A Sample carries the actual input,
control, and states. Here frameNo is used as the global row number and
blockNo is the ordinal within a hash. No such capture is synthesized or
presumed to exist. The test compares every row and the two endpoints. -/

def samples (b : Book) : List ActionReadback.Sample :=
  b.rows.zipIdx.map fun q => ActionReadback.pack q.2 q.1 q.1.states

def compare (b : Book) (supplied : List ActionReadback.Sample) :=
  decide (supplied = samples b)

theorem compare_sound (b : Book) (supplied : List ActionReadback.Sample)
    (ok : compare b supplied = true) :
    supplied.length = b.rows.length ∧
    ∀ i a, b.rows[i]? = some a →
      supplied[i]? = some (ActionReadback.pack i a (ConcreteBlocks.execute a.address)) := by
  unfold compare at ok
  have eq := of_decide_eq_true ok
  rw [eq,samples]
  constructor
  · simp
  · intro i a hit
    have mem := List.mem_iff_getElem?.mpr ⟨i,hit⟩
    rw [replayed b a mem,List.getElem?_map,List.getElem?_zipIdx,hit]
    all_goals simp

/-! One linearization for inspection. Read offsets in verify and raw
refer to the original read file. Pair the route projection by ordinal
with Book.timed. An opening expands to Visit.rows with its path decisions
retained even when no parent was computed. -/

def Move.ticks : Move → Nat
  | .tx e => e.slot.ticks
  | .auth _ => 0

def Phase.openings : Phase → List Visit
  | .opening v => [v]
  | _ => []

def linear (rs : Words) : Nat → Nat → List Move → List Phase
  | _,_,[] => []
  | p,q,m::ms => phases rs p q m ++ linear rs (p+m.width) (q+m.ticks) ms

def Book.log (b : Book) : List Phase := .compress (ordinaryLog b.incoming) ::
  linear b.reads 0 0 b.moves

theorem phase_visits (rs : Words) (p q : Nat) (m : Move) :
    (phases rs p q m).flatMap Phase.openings = m.visits := by
  have first (i n : Nat) : (firstRaw i n).flatMap Phase.openings = [] := by
    unfold firstRaw
    split <;> rfl
  have more (ls : List Route) : (continuations rs ls).flatMap Phase.openings = [] := by
    induction ls with
    | nil => rfl
    | cons r ls ih =>
      unfold continuations at ih ⊢
      simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Phase.openings,
        List.nil_append,ih]
  cases m with
  | auth => rfl
  | tx e =>
    cases e <;> simp only [phases,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      Phase.openings,List.nil_append,first,more,Move.visits]

theorem linear_exact (rs : Words) (p q : Nat) (ms : List Move) :
    let ps := linear rs p q ms
    ps.flatMap Phase.blocks = blocks rs p ms ∧
    ps.flatMap Phase.frames = stamp ConcreteBlocks.transcript q (events ms) ∧
    ps.flatMap Phase.routes = ActionReadback.routes p ((events ms).map Event.slot) ∧
    ps.flatMap Phase.openings = visits ms := by
  induction ms generalizing p q with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨rows,frames,routes,openings⟩ := ih (p+m.width) (q+m.ticks)
    obtain ⟨own,act,timed⟩ := phase_exact rs p q m
    dsimp only
    simp only [linear,List.flatMap_append,own,act,timed,phase_visits,rows,frames,routes,openings]
    cases m with
    | auth => exact ⟨rfl,rfl,rfl,rfl⟩
    | tx => exact ⟨rfl,rfl,rfl,rfl⟩

theorem projections {b : Book} (h : Verified x bs y es os b) :
    b.log.flatMap Phase.blocks = b.rows ∧
    b.log.flatMap Phase.frames = y.plan.frames ∧
    b.log.flatMap Phase.openings = visits b.moves ∧
    b.log.flatMap Phase.routes = ActionReadback.routePlan ∧
    (b.log.flatMap Phase.routes).zip b.timed = b.pairs ∧
    b.timed = y.plan.draws ∧ b.jobs = y.plan.jobs ∧ b.reads = x.reads := by
  obtain ⟨rows,frames,routes,openings⟩ := linear_exact b.reads 0 0 b.moves
  have inv := h.source.bound.inventory
  rw [h.joined.transcript,← inv.frames] at frames
  rw [h.joined.transcript,inv.schedule] at routes
  have times : b.timed = y.plan.draws := congrArg Book.timed h.book
  have jobs : b.jobs = y.plan.jobs := congrArg Book.jobs h.book
  have reads : b.reads = x.reads := congrArg Book.reads h.book
  have rs : b.log.flatMap Phase.routes = ActionReadback.routePlan := by
    simp only [Book.log,List.flatMap_cons,Phase.routes,List.nil_append]
    exact routes
  refine ⟨?_,?_,?_,rs,?_,times,jobs,reads⟩
  · rw [Book.log,List.flatMap_cons,Phase.blocks,rows,Book.rows]
  · simp only [Book.log,List.flatMap_cons,Phase.frames,List.nil_append,frames]
  · simp only [Book.log,List.flatMap_cons,Phase.openings,List.nil_append,openings]
  · rw [rs,Book.pairs]

/-- All five fresh comparisons are references to the corresponding
frame, in order. The preceding raw digest supplies the key. -/
theorem fresh_views {b : Book} (h : Verified x bs y es os b) :
    let fs := b.log.flatMap Phase.frames
    let rs := b.log.flatMap Phase.routes
    ActionReadback.positions ActionReadback.freshMark 0 (fs.map Frame.mark) =
      [711,719,727,735,742] ∧
    ActionReadback.positions ActionReadback.freshRoute 0 rs = [54,66,70,73,75] ∧
    (ActionReadback.onlyKind .fresh rs).map (ActionReadback.fromRead b.reads) =
      fs.flatMap ActionReadback.fromFresh ∧
    (ActionReadback.onlyKind .fresh rs).flatMap (linkRows b.reads) = [] := by
  obtain ⟨_,frames,_,routes,_,_,_,reads⟩ := projections h
  dsimp only
  rw [frames,routes,reads]
  obtain ⟨marks,positions,same⟩ := h.source.bound.fresh_positions
  refine ⟨marks,positions,same,?_⟩
  have clear (rs : List Route) :
      (ActionReadback.onlyKind .fresh rs).flatMap (linkRows x.reads) = [] := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      unfold ActionReadback.onlyKind at ih ⊢
      by_cases fresh : r.kind = .fresh
      · simp only [List.filter_cons,decide_eq_true_eq,fresh,↓reduceIte,List.flatMap_cons,
          linkRows,List.nil_append,ih]
      · simp only [List.filter_cons,decide_eq_true_eq,fresh,↓reduceIte,ih]
  exact clear _

/-- Indices are computed from transitions in the program, including
the last window which runs all the way to the end. -/
def windows : Nat → Bool → List (Option Slot) → List Nat
  | _,_,[] => []
  | i,openNow,none::ops =>
    if openNow then windows (i+1) true ops else i::windows (i+1) true ops
  | i,_,some _::ops => windows (i+1) false ops

theorem starts (j : Joined x p es vs ms) :
    windows 0 false (ms.map Move.op) = [375,718,883,936,979,1012] := by
  rw [j.shape]
  decide +kernel

/-! Read offsets in the phase sequence. A verify record consumes 20
words. Each raw record consumes 11, with the output starting at +3. -/

def Phase.intervals : Phase → List (Nat × Nat)
  | .verify i => [(i,20)]
  | .raw i => [(i,11)]
  | _ => []

def rawIntervals (i n : Nat) :=
  (List.range n).map fun k => ((i+11*k,11) : Nat × Nat)

def Move.intervals (i : Nat) : Move → List (Nat × Nat)
  | .auth _ => []
  | .tx (.work _ _ _ _ n) => (i,20) :: rawIntervals (i+20) n
  | .tx (.commit _ _ _ n) => rawIntervals i n
  | .tx (.fresh _) => [(i,11)]

theorem continuation_intervals (rs : Words) (ls : List Route) :
    (continuations rs ls).flatMap Phase.intervals =
      ls.map fun r => (r.replyAt-3,11) := by
  induction ls with
  | nil => rfl
  | cons r ls ih =>
    unfold continuations at ih ⊢
    simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Phase.intervals,
      List.nil_append,List.singleton_append,List.map_cons,ih]

theorem raw_intervals (rs : Words) (kind : ActionReadback.Kind) (base n : Nat) :
    (firstRaw base n).flatMap Phase.intervals ++
      (continuations rs (ActionReadback.links kind base n)).flatMap Phase.intervals =
      rawIntervals base n := by
  rw [continuation_intervals,ActionReadback.links,rawIntervals]
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.succ_sub_one,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_map]
    change (base,11) :: _ = (base,11) :: _
    apply congrArg (List.cons (base,11))
    apply List.map_congr_left
    intro k _
    change (base+11*k+14-3,11) = (base+11*(k+1),11)
    exact Prod.ext (by change base+11*k+14-3 = base+11*(k+1); omega) rfl

theorem phase_intervals (rs : Words) (i j : Nat) (m : Move) :
    (phases rs i j m).flatMap Phase.intervals = Move.intervals i m := by
  cases m with
  | auth => rfl
  | tx e =>
    cases e with
    | fresh => rfl
    | commit seed xs d n =>
      simp only [phases,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Phase.intervals,
        List.nil_append,Event.slot,ActionReadback.localRoutes,raw_intervals,Move.intervals]
    | work seed lo hi bits n =>
      simp only [phases,List.flatMap_append,List.flatMap_cons,Phase.intervals,
        List.nil_append,Event.slot,ActionReadback.localRoutes,Move.intervals,
        List.cons_append,raw_intervals]

theorem initial_message {b : Book} (ok : Verified x bs y es os b) :
    DenseGkr.incoming y.plan.view x.challenges = ConcreteBlocks.ordinary b.incoming ∧
    b.incoming.length = 178 ∧ (ordinaryLog b.incoming).length = 12 ∧
    b.rows.take 12 = ordinaryLog b.incoming := by
  have msg : b.incoming = y.plan.view.tops ++ x.challenges ++ y.plan.view.init :=
    congrArg Book.incoming ok.book
  refine ⟨?_,?_,ok.totals.seed,?_⟩
  · rw [msg]
    exact (ActionReadback.incoming ok.source.bound.entry).1
  · rw [msg]
    exact (ActionReadback.incoming ok.source.bound.entry).2.1
  · rw [Book.rows,← ok.totals.seed,List.take_left]

/-! Direct addressing inside a turn. The suffix may contain an identical
opening or another copy of the very same parent input. No search by
address, digest or transcript prior occurs. -/

theorem turn_slice (b : Book) (pre post : List Move) (m : Move)
    (pos : b.moves = pre ++ m::post) :
    (b.rows.drop (b.rowBase pre)).take (b.cell pre m).rows.length =
      (b.cell pre m).rows := by
  change (b.rows.drop (b.rowBase pre)).take (Move.rows b.reads (readBase pre) m).length =
    Move.rows b.reads (readBase pre) m
  rw [Book.rows,pos,blocks_append,Nat.zero_add,blocks,Book.rowBase,
    ← List.drop_drop,List.drop_left,List.drop_left,List.take_left]

theorem leaf_at (b : Book) (pre post : List Move) (v : Visit)
    (pos : b.moves = pre ++ .auth v::post) {k : Nat} {a : ConcreteBlocks.Entry}
    (hit : (ordinaryLog v.data)[k]? = some a) :
    b.rows[b.rowBase pre+k]? = some a := by
  apply at_row b pre post _ pos
  change (ordinaryLog v.data ++ MerkleReadback.internal v.nodes)[k]? = some a
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]

theorem parent_at (b : Book) (pre post : List Move) (v : Visit)
    (pos : b.moves = pre ++ .auth v::post)
    (before after : List MerkleReadback.Edge) (e : MerkleReadback.Edge)
    (path : v.nodes = before ++ e::after) {a : ConcreteBlocks.Entry} (hit : e.rows[0]? = some a) :
    b.rows[b.rowBase pre + ((ordinaryLog v.data).length +
      (MerkleReadback.internal before).length)]? = some a := by
  apply at_row b pre post _ pos
  change (ordinaryLog v.data ++ MerkleReadback.internal v.nodes)[
    (ordinaryLog v.data).length + (MerkleReadback.internal before).length]? = some a
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,path]
  simp only [MerkleReadback.internal,List.flatMap_append,List.flatMap_cons]
  rw [List.getElem?_append_right (le_refl _),Nat.sub_self,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]

theorem continuation_at (b : Book) (pre post : List Move) (e : Event)
    (pos : b.moves = pre ++ .tx e::post) (before after : List Route) (r : Route)
    (cut : ActionReadback.localRoutes (readBase pre) e.slot = before ++ r::after)
    (live : r.kind ≠ .fresh) {a : ConcreteBlocks.Entry}
    (hit : (ordinaryLog ((b.reads.drop r.keyAt).take 8))[0]? = some a) :
    b.rows[b.rowBase pre + ((e.rows ++ workRows e).length +
      (before.flatMap (linkRows b.reads)).length)]? = some a := by
  apply at_row b pre post _ pos
  change ((e.rows ++ workRows e) ++ moreRows b.reads (readBase pre) e)[
    (e.rows ++ workRows e).length + (before.flatMap (linkRows b.reads)).length]? = some a
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    moreRows,cut,List.flatMap_append,List.getElem?_append_right (le_refl _),Nat.sub_self,
    List.flatMap_cons,linkRows,ite_eq_right live,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]

/-- Any two successful readings of the same checked files give the same
ordered book, even if different event witnesses are used. -/
theorem deterministic {b c : Book} {es' : List Event} {os' : List Observation}
    (left : Verified x bs y es os b) (right : Verified x bs y es' os' c) : b = c :=
  Option.some.inj (left.checked.symm.trans right.checked)

#print axioms append
#print axioms one
#print axioms commit
#print axioms gate
#print axioms fresh
#print axioms quad
#print axioms folds
#print axioms update
#print axioms finishRound
#print axioms header
#print axioms nonce
#print axioms gkr_tape
#print axioms front
#print axioms tagged_append
#print axioms tagged_tx
#print axioms tagged_history
#print axioms concat
#print axioms only_tx
#print axioms only_auth
#print axioms firstPart
#print axioms roundPart
#print axioms sequence
#print axioms partition
#print axioms head_equal
#print axioms unique
#print axioms slots
#print axioms program_slots
#print axioms same_events
#print axioms recover_head
#print axioms rebuild_exact
#print axioms joined
#print axioms read_width
#print axioms blocks_append
#print axioms link_count
#print axioms links_count
#print axioms tx_count
#print axioms blocks_count
#print axioms extras
#print axioms work_replayed
#print axioms move_replayed
#print axioms blocks_replayed
#print axioms at_turn
#print axioms at_row
#print axioms replayed
#print axioms rechecked
#print axioms tagged_at
#print axioms Joined.proof_at
#print axioms Joined.auth_at
#print axioms Joined.tx
#print axioms tx_at
#print axioms zipped
#print axioms timed_at
#print axioms worker_at
#print axioms continue_exact
#print axioms phase_exact
#print axioms checkpoint_at
#print axioms six_cuts
#print axioms exhausted
#print axioms counts
#print axioms fixture
#print axioms prior_capture
#print axioms worker_order
#print axioms complete
#print axioms stream
#print axioms combined_sound
#print axioms owner_plan
#print axioms mapped_widths
#print axioms owner_clock
#print axioms after_report
#print axioms speculative
#print axioms compare_sound
#print axioms phase_visits
#print axioms linear_exact
#print axioms projections
#print axioms fresh_views
#print axioms starts
#print axioms continuation_intervals
#print axioms raw_intervals
#print axioms phase_intervals
#print axioms initial_message
#print axioms turn_slice
#print axioms leaf_at
#print axioms parent_at
#print axioms continuation_at
#print axioms deterministic

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionOrder
