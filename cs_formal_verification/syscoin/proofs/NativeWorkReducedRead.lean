import NativeWorkOpeningTrace
import NativeWorkAppDenseWhir
import NativeStatementColumns
import NativeWorkGeometry

/-!
FF09-SC-Joint-21f9974. The input of the bridge guest.

The selected entry is verify_unrolled_recursion_layer, with BASE_LAYER
false. There is no dispatch opcode, folded I/T count, SHA count, sidecar
header or terminal expansion bound on this input.

Source map (full_statement_verifier/src).
* soundness_modes.rs, unrolled_circuit_params.rs, delegation_params.rs
  select the four setups, separate I/T and six delegation count words.
* unrolled_proof_statement.rs supplies the register bank, external
  challenges, loops, transcript, products, work and recursive exit.
* program_proof.rs fixes the order of the regions. native_count.rs
  charges each count before the corresponding iterations.
* OpeningTrace.reducedEnd already implements the recursive image update.

The four generated machine continuations are parameters. All four
read one witness commitment. The continuation cannot supply the memory
factors, change the cap sizes or modify the consumed preamble.
The standalone verifier uses per-occurrence read logs and an exact extent.
The BLAKE path uses the existing emitted gates and full-input reader.
Successful checks give a model execution. Identifying the code, trace,
cache and invocation with production remains a separate obligation.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 680000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader

open NativeChain NativeReceiptBudget
open NC4.Sidecar (Word Words Event Walk stream run run_complete)
open NC4.Sparse (wordsOf bytesOf)
open RetainedEpilogue (readN splitRead requireOK splitGuard splitBind atWord)
open RetainedEpilogue.Counted (Step Call Series explicit_stream)
open RetainedEpilogue.Unified
open V33.NativeRoute.Settlement (cache)
open V33.Counter.Image (Program)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open OpeningTrace (Frame Segments Book Here Delivery FullRead ReducedRead
  Middle Dispatch Top Raw ReadPrefix install localSize reducedEnd target)

attribute [local irreducible] Blake.hashes V33.Pinned.digest V33.Pinned.imageHash
  V33.Pinned.Unrolled.words V33.Pinned.Bridge.words V33.Pinned.Unified.words

/-! Each call returns precisely its own contribution. No previous total
or count can be replaced by a component callback. -/

structure Piece where
  tops : Words
  memory : Words
  rd : Ext.Elem
  wr : Ext.Elem

def emptyPiece : Piece := ⟨[],[],Ext.one,Ext.one⟩

def factors (ts mem xs : Words) : Piece :=
  ⟨ts,mem,Gkr.rangeProduct xs 0,Gkr.rangeProduct xs 16⟩

structure Standalone where
  size : Nat
  calls : Words
  reads : Words
  actions : Words

/-- Supply the generated residual programs once, independently of the
particular transcript. The last argument contains the consumed preamble.
Only I/T has per-occurrence auxiliary logs. -/
structure Code where
  continuation : Kind → Words → Batch → NC4.Sidecar.Plan Unit
  standaloneAt : Nat → Option Standalone

/-- A view starting at the fourth setup, for the existing externalWords
and initialProducts offsets. None of the four setups enters the global
memory message. -/
def header (g : Frame) (e : Words) :=
  g.call.result.caps.drop 384 ++ g.call.result.registers ++ e

theorem header_external {g : Frame} {e : Words}
    (hc : g.call.result.caps.length = 512)
    (hr : g.call.result.registers.length = 99) (he : e.length = 42) :
    externalWords (header g e) = e := by
  have len : (g.call.result.caps.drop 384 ++ g.call.result.registers).length = 227 := by
    rw [List.length_append,List.length_drop,hc,hr]
  rw [externalWords,header,List.drop_left' len]
  exact List.take_of_length_le he.le

/-- Each family gets its own 128-word slice, including in a proof
where earlier families have no occurrences. -/
def cap (g : Frame) (slot : Nat) :=
  (g.call.result.caps.drop (128*slot)).take 128

def registered (slot : Nat) :=
  (V33.Pinned.Unrolled.words.drop (16+128*slot)).take 128

theorem registered_caps {g : Frame} (ok : g.params = OpeningTrace.target 0) (i : Fin 4) :
    cap g i.val = registered i.val ∧ (cap g i.val).length = 128 := by
  have len : g.call.result.caps.length = 512 :=
    OpeningTrace.cap_width (f := g) (j := 0) ok
  have eq : g.call.result.caps = V33.Pinned.Unrolled.words.drop 16 := by
    change V33.Pinned.Anchors.endWords (atWord g.call.result.registers 96)
      g.call.result.caps = V33.Pinned.Unrolled.words at ok
    have width : (atWord g.call.result.registers 96 :: List.replicate 15 0).length = 16 := by
      rw [List.length_cons,List.length_replicate]
    rw [← ok,V33.Pinned.Anchors.endWords,List.drop_left' width]
  constructor
  · rw [cap,eq,List.drop_drop,registered]
  · rw [cap,List.length_take,List.length_drop,len]
    omega

/-- The generated tail starts after 8 groups of 16 Ext6 evaluations.
It receives the external words and the batch, including the witness
caps and the two nonce limbs. It has no access to the remaining count. -/
def machine (v : Code) (h : Words) (k : Kind) (expected : Words) :
    NC4.Sidecar.Plan Piece :=
  readN 128 fun setup =>
  readN 128 fun mem =>
  readN 128 fun witness =>
  readN 2 fun nonce =>
  let p : Initial := ⟨[],setup,mem,witness⟩
  requireOK (Whir.work (Ledger.table .ff09 k).work
    ((Batch.mk p nonce []).powSeed Blake.hashes h)) <|
  readFields 768 fun xs =>
  RetainedEpilogue.bind (v.continuation k (externalWords h) ⟨p,nonce,xs⟩) fun _ =>
  requireOK (Gkr.lookupOK xs && setup == expected) <|
  .done (factors [] mem xs)

structure Front (h : Words) (k : Kind) (expected : Words)
    (b : Batch) : Prop where
  noTops : b.init.tops = []
  width : b.init.setup.length = 128
  identity : b.init.setup = expected
  memory : b.init.memory.length = 128
  witness : b.init.witness.length = 128
  nonce : b.nonce.length = 2
  length : b.evals.length = 768
  fields : b.evals.all canonical = true
  work : Whir.work (Ledger.table .ff09 k).work (b.powSeed Blake.hashes h) = true
  lookups : Gkr.lookupOK b.evals = true

theorem machine_walk {v : Code} {h expected : Words} {k : Kind}
    {es : List Event} {p : Piece} (ok : Walk cache (machine v h k expected) es p) :
    ∃ b tail, Front h k expected b ∧
      es = b.reads.map Event.explicit ++ tail ∧
      Walk cache (v.continuation k (externalWords h) b) tail () ∧
      p = factors [] b.init.memory b.evals := by
  unfold machine at ok
  obtain ⟨u,_,lu,rfl,s⟩ := splitRead ok
  obtain ⟨m,_,lm,rfl,t⟩ := splitRead s
  obtain ⟨w,_,lw,rfl,a⟩ := splitRead t
  obtain ⟨n,_,ln,rfl,z⟩ := splitRead a
  obtain ⟨pow,r⟩ := splitGuard z
  obtain ⟨xs,_,lx,fields,rfl,y⟩ := fields_iff.mp r
  obtain ⟨reply,tail,_,rfl,walk,last⟩ := splitBind y
  cases reply
  obtain ⟨checks,done⟩ := splitGuard last
  rw [Bool.and_eq_true,beq_iff_eq] at checks
  cases done
  refine ⟨⟨⟨[],u,m,w⟩,n,xs⟩,tail,
    ⟨rfl,lu,checks.2,lm,lw,ln,lx,fields,pow,checks.1⟩,?_,walk,rfl⟩
  simp only [Batch.reads,Initial.reads,List.map_append,List.nil_append,
    List.append_assoc,List.append_nil]

/-- All four generated machines use the same physical prefix. Fixing
the one witness commitment determines the nonce offset as well as the
start of the generated continuation. No length is inferred from a
successful tail. -/
theorem machine_offsets {v : Code} {h expected : Words} {k : Kind}
    {es : List Event} {p : Piece} (ok : Walk cache (machine v h k expected) es p)
    (enc : Bool) :
    ∃ b tail, Front h k expected b ∧
      (stream enc es).take 1154 = b.reads ∧
      ((stream enc es).drop 256).take 128 = b.init.witness ∧
      ((stream enc es).drop 384).take 2 = b.nonce ∧
      ((stream enc es).drop 386).take 768 = b.evals ∧
      (stream enc es).drop 1154 = stream enc tail ∧
      Walk cache (v.continuation k (externalWords h) b) tail () := by
  obtain ⟨b,tail,f,eq,next,_⟩ := machine_walk ok
  have two : (b.init.setup ++ b.init.memory).length = 256 := by
    rw [List.length_append,f.width,f.memory]
  have three : b.init.reads.length = 384 := by
    rw [Initial.reads,f.noTops,List.nil_append,List.length_append,two,f.witness]
  have four : (b.init.reads ++ b.nonce).length = 386 := by
    rw [List.length_append,three,f.nonce]
  have all : b.reads.length = 1154 := by
    rw [Batch.reads,List.length_append,four,f.length]
  refine ⟨b,tail,f,?_,?_,?_,?_,?_,next⟩
  · rw [eq,stream_cat,explicit_stream,List.take_left' all]
  · rw [eq,stream_cat,explicit_stream,Batch.reads,Initial.reads,f.noTops,List.nil_append,
      List.append_assoc _ b.evals,List.append_assoc _ b.nonce,List.append_assoc _ b.init.witness,
      List.drop_left' two,List.take_left' f.witness]
  · rw [eq,stream_cat,explicit_stream,Batch.reads,List.append_assoc _ b.evals,
      List.append_assoc _ b.nonce,List.drop_left' three,List.take_left' f.nonce]
  · rw [eq,stream_cat,explicit_stream,Batch.reads,List.append_assoc _ b.evals,
      List.drop_left' four,List.take_left' f.length]
  · rw [eq,stream_cat,explicit_stream,List.drop_left' all]

theorem machine_caps {v : Code} {h expected : Words} {k : Kind}
    {es : List Event} {p : Piece} (ok : Walk cache (machine v h k expected) es p)
    (enc : Bool) :
    (stream enc es).take 128 = expected ∧
    ((stream enc es).drop 128).take 128 = p.memory ∧
    p.memory.length = 128 ∧ p.tops = [] := by
  obtain ⟨b,tail,hb,ev,_,rfl⟩ := machine_walk ok
  rw [ev,stream_cat,explicit_stream,Batch.reads,Initial.reads,hb.noTops,List.nil_append]
  simp only [List.append_assoc]
  rw [List.take_left' hb.width,List.drop_left' hb.width,List.take_left' hb.memory]
  exact ⟨hb.identity,rfl,hb.memory,rfl⟩

/-! For standalone calls the supplied size is a delimiting hint. Both
the tape and all three logs must run to the end of this one occurrence.
The reference argument is the received frame itself. -/

def itView (ws : Words) : CommitmentBook.App.View :=
  ⟨ws.take 8,(ws.drop 8).take 128,[],[],[]⟩

def itEvals (ws : Words) := (ws.drop 138).take 192

def replayIT (q : Standalone) (e ws : Words) :=
  CommitmentBook.App.DenseWhir.replay (itView ws) e (itEvals ws) ws q.calls q.reads q.actions

def itOK (q : Standalone) (e ws : Words) : Bool :=
  match replayIT q e ws with
  | none => false
  | some f => CommitmentBook.App.DenseWhir.finished f.s

def itReader (v : Code) (h : Words) (j : Nat) : NC4.Sidecar.Plan Piece :=
  match v.standaloneAt j with
  | none => .reject
  | some q =>
    readN q.size fun ws =>
    requireOK (itOK q (externalWords h) ws) <|
    .done (factors (itView ws).tops (itView ws).init (itEvals ws))

theorem it_walk {v : Code} {h : Words} {j : Nat} {es : List Event} {p : Piece}
    (ok : Walk cache (itReader v h j) es p) :
    let ws := stream true es
    ∃ q g f, v.standaloneAt j = some q ∧ ws.length = q.size ∧
      CommitmentBook.App.DenseWhir.front (itView ws) (externalWords h) (itEvals ws)
        ws q.calls q.reads q.actions = some g ∧
      g.rest.pos = 9294 ∧ g.rest.tape = ws.drop 9294 ∧
      replayIT q (externalWords h) ws = some f ∧
      f.s.c.tape = [] ∧ f.s.c.calls = [] ∧ f.s.c.reads = [] ∧ f.s.c.actions = [] ∧
      f.s.c.prior = 173 ∧
      f.s.history.reverse.map CommitmentBook.App.DenseWhir.Work.bits =
        0 :: WorkStops.CPU.Widths.ff09 .inits_and_teardowns ∧
      p.tops.length = 8 ∧ p.memory.length = 128 ∧
      p = factors (ws.take 8) ((ws.drop 8).take 128) (itEvals ws) := by
  unfold itReader at ok
  split at ok
  · cases ok
  · rename_i q hq
    obtain ⟨ws,_,len,rfl,w⟩ := splitRead ok
    obtain ⟨good,done⟩ := splitGuard w
    cases done
    dsimp only
    rw [List.append_nil,explicit_stream]
    unfold itOK at good
    split at good
    · contradiction
    · rename_i f pass
      have path := pass
      simp only [replayIT,CommitmentBook.App.DenseWhir.replay,Bind.bind,Option.bind_eq_some_iff] at path
      obtain ⟨g,front,_⟩ := path
      obtain ⟨_,pos,tape,_⟩ := CommitmentBook.App.DenseGkr.checked_prefix (CommitmentBook.App.DenseWhir.from_prefix front)
      have start := CommitmentBook.App.DenseWhir.from_prefix front
      simp only [CommitmentBook.App.DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at start
      obtain ⟨s,entry,_⟩ := start
      obtain ⟨_,_,_,_,_,_,frame,_⟩ := CommitmentBook.App.DenseGkr.checked_front entry
      simp only [CommitmentBook.App.Reduction.frame,Bool.and_eq_true,beq_iff_eq] at frame
      have size : (itEvals ws).length = 192 := frame.1
      rw [itEvals,List.length_take,List.length_drop] at size
      simp only [CommitmentBook.App.DenseWhir.finished,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at good
      obtain ⟨⟨⟨⟨⟨pt,pc⟩,pr⟩,pa⟩,count⟩,widths⟩ := good
      refine ⟨q,g,f,hq,len,front,pos,tape,pass,pt,pc,pr,pa,count,
        widths.trans CommitmentBook.App.DenseWhir.sizes.1,?_,?_,rfl⟩
      · change (ws.take 8).length = 8
        rw [List.length_take]
        omega
      · change ((ws.drop 8).take 128).length = 128
        rw [List.length_take,List.length_drop]
        omega

def blakeCallback : Delegation.Callback Piece :=
  ⟨Delegation.Gate.emitted,Delegation.releaseSetup,
    fun _ _ x o => ⟨[],x.memory,o.permRead,o.permWrite⟩⟩

/-- Recover the actual initial transcript of the BLAKE call. -/
theorem blake_front {h : Words} {front : List Event} {p : Initial} {o : Gkr.Output}
    (w : Walk cache (Delegation.reader Delegation.Gate.emitted h) front (p,o)) :
    ∃ (b : Batch) (tail : List Event), front = b.reads.map Event.explicit ++ tail ∧
      Delegation.Preamble Blake.hashes h b ∧ b.init = p := by
  unfold Delegation.reader Delegation.gkr at w
  obtain ⟨x,_,rfl,pre,_,body⟩ := Delegation.starts_size (h:=Blake.hashes) (header:=h) w
  obtain ⟨pos,_⟩ := Delegation.layout_counts
  obtain ⟨_,_,_,rfl,_,_,_,_,_,last⟩ := Delegation.stages_size pos body
  obtain ⟨_,_,_,rfl,w1⟩ := splitRead last
  obtain ⟨_,w2⟩ := splitGuard w1
  obtain ⟨_,after⟩ := splitGuard w2
  cases after
  exact ⟨x,_,rfl,pre,rfl⟩

theorem blake_caps {h : Words} {j : Nat} {es : List Event} {a p : Piece}
    (w : Walk cache (Delegation.callback blakeCallback h j a) es p) (enc : Bool) :
    (stream enc es).take 128 = V33.Pinned.Anchors.registeredCap .delegation ∧
    ((stream enc es).drop 128).take 128 = p.memory ∧
    p.memory.length = 128 ∧ p.tops = [] ∧ 77132 ≤ (stream true es).length := by
  have len := (Delegation.every_call w).1
  obtain ⟨_,_,_,x,o,_,rfl,_,_,read,_,_,eq,out⟩ := Delegation.decompose w
  obtain ⟨b,_,rfl,pre,same⟩ := blake_front (h := h) read
  refine ⟨?_,?_,?_,?_,len⟩
  · rw [List.append_assoc,stream_cat,explicit_stream,Batch.reads,Initial.reads,pre.tops,
      List.nil_append]
    simp only [List.append_assoc]
    rw [List.take_left' pre.setup,same]
    exact eq
  · rw [List.append_assoc,stream_cat,explicit_stream,Batch.reads,Initial.reads,pre.tops,
      List.nil_append]
    simp only [List.append_assoc]
    rw [List.drop_left' pre.setup,List.take_left' pre.memory]
    exact (congrArg Initial.memory same).trans (congrArg Piece.memory out.symm)
  · rw [out]
    change x.init.memory.length = 128
    rw [← same]
    exact pre.memory
  · simp only [out,blakeCallback]

def step (v : Code) (g : Frame) (e : Words) : Kind → Step Piece
  | .add_sub_lui_auipc_mop => fun _ _ =>
      machine v (header g e) .add_sub_lui_auipc_mop (cap g 0)
  | .jump_branch_slt => fun _ _ => machine v (header g e) .jump_branch_slt (cap g 1)
  | .shift_binop => fun _ _ => machine v (header g e) .shift_binop (cap g 2)
  | .mem_word_only => fun _ _ => machine v (header g e) .mem_word_only (cap g 3)
  | .inits_and_teardowns => fun j _ => itReader v (header g e) j
  | .blake2_with_extended_control => Delegation.callback blakeCallback (header g e)
  | _ => fun _ _ => .reject

/-! Iterate on the actual remaining source. Each call is a full-input
run. Counted.Series records the transitions, including equal neighbors. -/

abbrev Calls := List (Call Piece)

def blocks (xs : Calls) : List Words := xs.map fun x => stream true x.events

def many (f : Step Piece) : Nat → Nat → Piece → Words → Option (Calls × Words)
  | 0, _, _, src => some ([],src)
  | n+1, i, a, src => do
    let r ← NC4.Sidecar.run cache true (f i a) src
    let q ← many f n (i+1) r.answer r.rest
    return (⟨i,a,r.answer,r.events⟩ :: q.1,q.2)

theorem many_sound {f : Step Piece} {n i : Nat} {a : Piece} {src : Words}
    {q : Calls × Words} (ok : many f n i a src = some q) :
    (∃ z, Series cache f i a q.1 z) ∧ q.1.length = n ∧
    src = (blocks q.1).flatten ++ q.2 := by
  induction n generalizing i a src q with
  | zero =>
    rw [many] at ok
    cases Option.some.inj ok
    exact ⟨⟨_,.nil _ _⟩,rfl,rfl⟩
  | succ n ih =>
    rw [many] at ok
    obtain ⟨r,read,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨s,rest,ret⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj ret
    obtain ⟨walk,tape⟩ := NC4.Sidecar.run_sound read
    obtain ⟨⟨z,seq⟩,len,eq⟩ := ih rest
    refine ⟨⟨z,.step walk seq⟩,congrArg Nat.succ len,?_⟩
    change src = (stream true r.events ++ (blocks s.1).flatten) ++ s.2
    rw [List.append_assoc,← eq]
    exact tape

theorem many_complete {f : Step Piece} {i : Nat} {a z : Piece} {xs : Calls}
    (seq : Series cache f i a xs z) (suffix : Words) :
    many f xs.length i a ((blocks xs).flatten ++ suffix) = some (xs,suffix) := by
  induction seq with
  | nil => rfl
  | @step j x y _ es ys first _ ih =>
    change many f (ys.length+1) j x
      ((stream true es ++ (blocks ys).flatten) ++ suffix) = _
    simp only [List.append_assoc,many,run_complete first,Bind.bind,Option.bind_some,ih,pure]

structure Region where
  calls : Calls
  rest : Words
  total : Nat

def region (f : Step Piece) (stand : Bool) (used : Nat) : Words → Option Region
  | [] => none
  | w :: src =>
    if used + w.toNat ≤ 4095 ∧ (stand = true → 0 < w.toNat ∧ w.toNat ≤ 8) then
      (many f w.toNat 0 emptyPiece src).map fun q => ⟨q.1,q.2,used + w.toNat⟩
    else none

def Walks (f : Step Piece) (xs : Calls) := ∃ z, Series cache f 0 emptyPiece xs z

structure Split (f : Step Piece) (stand : Bool) (used : Nat) (src : Words)
    (r : Region) : Prop where
  series : Walks f r.calls
  source : src = OpeningTrace.block (blocks r.calls) ++ r.rest
  count : r.total = used + r.calls.length
  bound : r.total ≤ 4095
  windows : stand = true → 0 < r.calls.length ∧ r.calls.length ≤ 8

theorem region_sound {f : Step Piece} {stand : Bool} {used : Nat} {src : Words} {r : Region}
    (h : region f stand used src = some r) : Split f stand used src r := by
  cases src with
  | nil => cases h
  | cons w src =>
    rw [region] at h
    split at h
    · rename_i guardOK
      obtain ⟨q,read,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨walk,len,tape⟩ := many_sound read
      refine ⟨walk,?_,congrArg (fun n => used + n) len.symm,guardOK.1,?_⟩
      swap
      · change stand = true → 0 < q.1.length ∧ q.1.length ≤ 8
        rw [len]
        exact guardOK.2
      change w :: src = OpeningTrace.block (blocks q.1) ++ q.2
      have n : (blocks q.1).length = w.toNat := by rw [blocks,List.length_map,len]
      rw [OpeningTrace.block,n,BitVec.ofNat_toNat,BitVec.setWidth_eq,List.cons_append,tape]
    · contradiction

theorem region_meter {f : Step Piece} {stand : Bool} {used : Nat} {src : Words} {r : Region}
    (h : region f stand used src = some r) :
    NC1.charge 4095 used r.calls.length = some r.total := by
  have s := region_sound h
  have le := s.bound
  rw [s.count] at le
  have room : r.calls.length ≤ 4095 - used := by omega
  rw [NC1.charge,ite_eq_left room,s.count]

theorem region_reject {f : Step Piece} {stand : Bool} {used : Nat} {w : Word} {ws : Words}
    (bad : 4095 < used + w.toNat ∨ stand = true ∧ (w.toNat = 0 ∨ 8 < w.toNat)) :
    region f stand used (w :: ws) = none := by
  rw [region]
  split
  · rename_i valid
    rcases bad with high | ⟨it,no⟩
    · exact (Nat.not_le.mpr high valid.1).elim
    · obtain ⟨pos,lo⟩ := valid.2 it
      omega
  · rfl

theorem failed_step {f : Step Piece} {i n : Nat} {a : Piece} {src : Words}
    (fail : NC4.Sidecar.run cache true (f i a) src = none) :
    many f (n+1) i a src = none := by
  simp only [many,fail,Bind.bind,Option.bind_none]

/-- A body is replayable at its exact occurrence on every continuation.
The index comes from the count loop, independently of body equality. -/
def Occurs (f : Step Piece) (j : Nat) (ws : Words) :=
  ∃ x : Call Piece, x.index = j ∧ stream true x.events = ws ∧
    Walk cache (f j x.before) x.events x.after ∧
    ∀ suffix, NC4.Sidecar.run cache true (f j x.before) (ws ++ suffix) =
      some ⟨x.after,x.events,suffix⟩

theorem call_index {f : Step Piece} {xs : Calls} {i j : Nat} {a z : Piece} {x : Call Piece}
    (seq : Series cache f i a xs z) (loc : xs[j]? = some x) :
    x.index = i+j ∧ Walk cache (f x.index x.before) x.events x.after := by
  induction seq generalizing j with
  | nil => simp at loc
  | @step k u b out es ys w tail ih =>
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at loc
      subst x
      exact ⟨rfl,w⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at loc
      obtain ⟨idx,walk⟩ := ih loc
      exact ⟨by omega,walk⟩

theorem at_index {f : Step Piece} {xs : Calls} {j : Nat} {ws : Words}
    (seq : Walks f xs) (atJ : (blocks xs)[j]? = some ws) : Occurs f j ws := by
  obtain ⟨z,path⟩ := seq
  rw [blocks,List.getElem?_map] at atJ
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp atJ
  obtain ⟨jx,w⟩ := call_index path hx
  rw [Nat.zero_add] at jx
  rw [jx] at w
  exact ⟨x,jx,rfl,w,run_complete w true⟩

structure Body where
  add : Calls
  jump : Calls
  shift : Calls
  mem : Calls
  it : Calls
  blake : Calls

def Body.machines (b : Body) := b.add.length + b.jump.length + b.shift.length + b.mem.length
def Body.size (b : Body) := b.machines + b.it.length + b.blake.length

def Body.source (b : Body) : Words :=
  OpeningTrace.block (blocks b.add) ++ OpeningTrace.block (blocks b.jump) ++
  OpeningTrace.block (blocks b.shift) ++ OpeningTrace.block (blocks b.mem) ++
  OpeningTrace.block (blocks b.it) ++ OpeningTrace.block (blocks b.blake)

structure Loops (v : Code) (g : Frame) (e : Words) (b : Body) : Prop where
  add : Walks (step v g e .add_sub_lui_auipc_mop) b.add
  jump : Walks (step v g e .jump_branch_slt) b.jump
  shift : Walks (step v g e .shift_binop) b.shift
  mem : Walks (step v g e .mem_word_only) b.mem
  it : Walks (step v g e .inits_and_teardowns) b.it
  blake : Walks (step v g e .blake2_with_extended_control) b.blake
  low : 0 < b.it.length
  high : b.it.length ≤ 8
  budget : b.size ≤ 4095

def six (v : Code) (g : Frame) (e src : Words) : Option (Body × Words) := do
  let a ← region (step v g e .add_sub_lui_auipc_mop) false 0 src
  let j ← region (step v g e .jump_branch_slt) false a.total a.rest
  let s ← region (step v g e .shift_binop) false j.total j.rest
  let m ← region (step v g e .mem_word_only) false s.total s.rest
  let i ← region (step v g e .inits_and_teardowns) true m.total m.rest
  let b ← region (step v g e .blake2_with_extended_control) false i.total i.rest
  return (⟨a.calls,j.calls,s.calls,m.calls,i.calls,b.calls⟩,b.rest)

theorem six_sound {v : Code} {g : Frame} {e src : Words} {out : Body × Words}
    (ok : six v g e src = some out) :
    Loops v g e out.1 ∧ src = out.1.source ++ out.2 := by
  unfold six at ok
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,hj,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,hs,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,hi,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,hb,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  have A := region_sound ha
  have J := region_sound hj
  have S := region_sound hs
  have M := region_sound hm
  have I := region_sound hi
  have B := region_sound hb
  refine ⟨⟨A.series,J.series,S.series,M.series,I.series,B.series,
    (I.windows rfl).1,(I.windows rfl).2,?_⟩,?_⟩
  · have le := B.bound
    rw [B.count,I.count,M.count,S.count,J.count,A.count,Nat.zero_add] at le
    exact le
  · simp only [Body.source,A.source,J.source,S.source,M.source,I.source,B.source,
      List.append_assoc]

/-- The machine bound applies at every increment of the cycle counter.
The I/T windows are not part of the Rust permutation-elements guard. -/
theorem geometry {v : Code} {g : Frame} {e : Words} {b : Body}
    (p : Loops v g e b) :
    (∀ i, i < b.machines → (i+1) * 2^24 < 2^36) ∧
    b.machines * WorkStops.Positions.ordinary .add_sub_lui_auipc_mop +
      b.blake.length * WorkStops.Positions.ordinary .blake2_with_extended_control < 2^40 ∧
    0 < b.it.length ∧ b.it.length * 8 ≤ 64 := by
  have le := p.budget
  unfold Body.size at le
  have hi := p.high
  refine ⟨fun i lt => ?_,?_,p.low,by omega⟩
  · omega
  · have lim := Statement.term_bound (u := b.machines) (b := b.blake.length) (by omega)
    unfold Statement.terms at lim
    rw [Nat.mul_assoc b.machines (2^24) 4] at lim
    exact lim

/-- Split the exact input prefix before processing any count word. -/
def beginRead (g : Frame) (ws : Words) : Option (Words × Words) :=
  let bank := g.call.result.caps ++ g.call.result.registers
  let e := (ws.drop 611).take 42
  if g.params = OpeningTrace.target 0 ∧ g.call.result.registers.length = 99 ∧
     ws.take 611 = bank ∧ atWord g.call.result.registers 0 = 0 ∧
     e.length = 42 ∧ e.all canonical = true then
    some (e,(ws.drop 611).drop 42)
  else none

structure Head (g : Frame) (ws e rest : Words) : Prop where
  programWords : g.params = OpeningTrace.target 0
  caps : g.call.result.caps.length = 512
  bank : g.call.result.registers.length = 99
  zero : atWord g.call.result.registers 0 = 0
  width : e.length = 42
  fields : e.all canonical = true
  tape : ws = g.call.result.caps ++ g.call.result.registers ++ (e ++ rest)

theorem begin_sound {g : Frame} {ws : Words} {q : Words × Words}
    (ok : beginRead g ws = some q) : Head g ws q.1 q.2 := by
  simp only [beginRead,Option.ite_none_right_eq_some,Option.some.injEq] at ok
  obtain ⟨⟨prog,bank,eq,zero,len,fields⟩,rfl⟩ := ok
  refine ⟨prog,OpeningTrace.cap_width (f := g) (j := 0) prog,bank,zero,len,fields,?_⟩
  change ws = _ ++ (((ws.drop 611).take 42) ++ (ws.drop 611).drop 42)
  rw [← eq,List.take_append_drop,List.take_append_drop]

structure Last where
  lo : Word
  hi : Word
  preimage : Words

def Last.source (z : Last) : Words := List.replicate 5 0 ++ [z.lo,z.hi] ++ z.preimage

def ending (ws : Words) : Option Last :=
  if ws.take 5 = List.replicate 5 0 then
    match ws.drop 5 with
    | lo :: hi :: xs => if xs.length = 64 then some ⟨lo,hi,xs⟩ else none
    | _ => none
  else none

theorem ending_sound {ws : Words} {z : Last} (ok : ending ws = some z) :
    ws = z.source ∧ z.preimage.length = 64 := by
  unfold ending at ok
  split at ok
  · rename_i unused
    split at ok
    · rename_i lo hi xs eq
      split at ok
      · rename_i len
        cases Option.some.inj ok
        refine ⟨?_,len⟩
        have lhs := List.take_append_drop 5 ws
        rw [unused,eq] at lhs
        exact lhs.symm
      · contradiction
    · contradiction
  · contradiction

theorem ending_reject {ws : Words}
    (bad : ws.take 5 ≠ List.replicate 5 0 ∨ ws.length ≠ 71) :
    ending ws = none := by
  cases ok : ending ws with
  | none => rfl
  | some z =>
    obtain ⟨rfl,len⟩ := ending_sound ok
    rcases bad with wrong | wrong
    · exact (wrong (by rfl)).elim
    · exact (wrong (by simp [Last.source,len])).elim

structure Readout where
  ext : Words
  body : Body
  last : Last

def Readout.cuts (q : Readout) : Segments :=
  ⟨blocks q.body.add,blocks q.body.jump,blocks q.body.shift,blocks q.body.mem,
    blocks q.body.it,blocks q.body.blake,q.ext,q.last.lo,q.last.hi,q.last.preimage⟩

def framed (g : Frame) (q : Readout) :=
  g.call.result.caps ++ g.call.result.registers ++ q.cuts.middle ++ q.cuts.preimage

def parse (v : Code) (g : Frame) (ws : Words) : Option Readout := do
  let a ← beginRead g ws
  let b ← six v g a.1 a.2
  let z ← ending b.2
  return ⟨a.1,b.1,z⟩

structure Parsed (v : Code) (g : Frame) (ws : Words) (q : Readout) : Prop where
  source : ws = framed g q
  registeredPC : g.params = OpeningTrace.target 0
  caps : g.call.result.caps.length = 512
  bank : g.call.result.registers.length = 99
  zero : atWord g.call.result.registers 0 = 0
  width : q.ext.length = 42
  fields : q.ext.all canonical = true
  loops : Loops v g q.ext q.body
  last : q.last.preimage.length = 64

theorem parse_sound {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (ok : parse v g ws = some q) : Parsed v g ws q := by
  unfold parse at ok
  obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,mid,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z,right,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  have front := begin_sound left
  obtain ⟨loops,body⟩ := six_sound mid
  obtain ⟨tail,len⟩ := ending_sound right
  refine ⟨?_,front.programWords,front.caps,front.bank,front.zero,front.width,front.fields,loops,len⟩
  rw [front.tape,body,tail]
  simp only [framed,Readout.cuts,Segments.middle,Body.source,Last.source,List.append_assoc]

theorem exact_meter (q : Readout) :
    (q.cuts.bins.map Prod.snd).sum = q.body.size := by
  simp only [Readout.cuts,Segments.bins,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,blocks,List.length_map,Body.size,Body.machines,Nat.add_zero,Nat.add_assoc]

theorem exact_scan {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (p : Parsed v g ws q) :
    NC1.scan 4095 0 (q.cuts.bins.map Prod.snd) = some q.body.size := by
  apply (NC1.scan_spec _ (Nat.zero_le _)).mpr
  exact ⟨by rw [Nat.zero_add,exact_meter],p.loops.budget⟩

/-- The original bytes determine all counts and boundaries once the code
and its per-call logs have been fixed. -/
theorem unique {v : Code} {g : Frame} {ws : Words} {p q : Readout}
    (a : parse v g ws = some p) (b : parse v g ws = some q) : p = q :=
  Option.some.inj (a.symm.trans b)

theorem each {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (p : Parsed v g ws q) :
    ∀ k xs, (k,xs) ∈ q.cuts.groups → ∀ (i : Nat) (w : Words), xs[i]? = some w →
      Occurs (step v g q.ext k) i w := by
  intro k xs hx
  simp only [Readout.cuts,Segments.groups,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hx
  rcases hx with a|a|a|a|a|a|a|a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a
  · exact fun _ _ atI => at_index p.loops.add atI
  · exact fun _ _ atI => at_index p.loops.jump atI
  · exact fun _ _ atI => at_index p.loops.shift atI
  · exact fun _ _ atI => at_index p.loops.mem atI
  · exact fun _ _ atI => at_index p.loops.it atI
  · exact fun _ _ atI => at_index p.loops.blake atI
  all_goals simp


/-! Relate each counted walk to the cap actually used in the transcript.
A setup equality is per occurrence. Inactive slots are still present in
the registered header. -/

def MachineCaps (xs : Calls) (i : Nat) : Prop :=
  ∀ x ∈ xs, (stream true x.events).take 128 = registered i ∧
    ((stream true x.events).drop 128).take 128 = x.after.memory ∧
    x.after.memory.length = 128 ∧ x.after.tops = []

def ITCaps (xs : Calls) : Prop :=
  ∀ x ∈ xs, (stream true x.events).take 8 = x.after.tops ∧
    ((stream true x.events).drop 8).take 128 = x.after.memory ∧
    x.after.memory.length = 128 ∧ x.after.tops.length = 8

def BlakeCaps (xs : Calls) : Prop :=
  ∀ x ∈ xs, (stream true x.events).take 128 = V33.Pinned.Anchors.registeredCap .delegation ∧
    ((stream true x.events).drop 128).take 128 = x.after.memory ∧
    x.after.memory.length = 128 ∧ x.after.tops = [] ∧
    77132 ≤ (stream true x.events).length

structure Caps (b : Body) : Prop where
  add : MachineCaps b.add 0
  jump : MachineCaps b.jump 1
  shift : MachineCaps b.shift 2
  mem : MachineCaps b.mem 3
  it : ITCaps b.it
  blake : BlakeCaps b.blake

theorem walk_at {f : Step Piece} {xs : Calls} (runs : Walks f xs)
    (x : Call Piece) (mem : x ∈ xs) :
    Walk cache (f x.index x.before) x.events x.after := by
  obtain ⟨z,seq⟩ := runs
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  exact (RetainedEpilogue.Counted.focus seq).2.1

theorem four {v : Code} {g : Frame} {e : Words} {k : Kind} {xs : Calls}
    (ok : g.params = OpeningTrace.target 0) (i : Fin 4)
    (runs : Walks (fun _ _ => machine v (header g e) k (cap g i.val)) xs) :
    MachineCaps xs i.val := by
  intro x hx
  have w : Walk cache (machine v (header g e) k (cap g i.val)) x.events x.after :=
    walk_at runs x hx
  obtain ⟨setup,rest⟩ := machine_caps w true
  exact ⟨setup.trans (registered_caps ok i).1,rest⟩

theorem actual_caps {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (p : Parsed v g ws q) : Caps q.body := by
  refine ⟨four (v := v) (e := q.ext) (k := .add_sub_lui_auipc_mop)
      p.registeredPC 0 p.loops.add,
    four (v := v) (e := q.ext) (k := .jump_branch_slt) p.registeredPC 1 p.loops.jump,
    four (v := v) (e := q.ext) (k := .shift_binop) p.registeredPC 2 p.loops.shift,
    four (v := v) (e := q.ext) (k := .mem_word_only) p.registeredPC 3 p.loops.mem,?_,?_⟩
  · intro x hx
    have w : Walk cache (itReader v (header g q.ext) x.index) x.events x.after :=
      walk_at p.loops.it x hx
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nt,nm,out⟩ := it_walk w
    exact ⟨congrArg Piece.tops out.symm,congrArg Piece.memory out.symm,nm,nt⟩
  · intro x hx
    have w : Walk cache (Delegation.callback blakeCallback (header g q.ext)
        x.index x.before) x.events x.after := walk_at p.loops.blake x hx
    exact blake_caps w true

/-! One tag per nonempty family. The memory digest includes the
timestamps in the PC triple. The endpoint hash in reducedEnd clears
those two words. Standalone tops are checked across call boundaries. -/

def tag (id : Word) (xs : Calls) : Words :=
  if xs.isEmpty then [] else id :: List.replicate 15 0

def mainWords (id : Word) (xs : Calls) : Words :=
  tag id xs ++ xs.flatMap fun x => x.after.memory

def itWords (xs : Calls) : Words :=
  tag 255 xs ++ xs.flatMap fun x =>
    x.after.memory ++ x.after.tops ++ List.replicate 8 0

def Body.tops (b : Body) := b.it.flatMap fun x => x.after.tops

def message (g : Frame) (b : Body) : Words :=
  g.call.result.registers ++ List.replicate 13 0 ++
    mainWords 1 b.add ++ mainWords 2 b.jump ++ mainWords 3 b.shift ++
    mainWords 16 b.mem ++ itWords b.it ++ mainWords 1991 b.blake

def Body.order (b : Body) :=
  b.add ++ b.jump ++ b.shift ++ b.mem ++ b.it ++ b.blake

def totals (g : Frame) (b : Body) : Statement.Totals :=
  ⟨message g b,
   b.order.foldl (fun z x => Ext.mul z x.after.rd) Ext.one,
   b.order.foldl (fun z x => Ext.mul z x.after.wr) Ext.one⟩

def guardMemory (g : Frame) (q : Readout) : Bool :=
  let h := header g q.ext
  let z := totals g q.body
  decide (q.body.tops.Pairwise (fun a b => a.toNat < b.toNat)) &&
    q.body.tops.all (fun w => decide (w.toNat < 64)) &&
    Statement.challengeOK h (Blake.hashes.hash z.message) q.last.lo q.last.hi &&
    Statement.sameProduct z (Statement.initialProducts h)

def active (xs : Calls) : Nat := if xs.isEmpty then 0 else 1

theorem flat_size (f : Call Piece → Words) (xs : Calls) (n : Nat)
    (len : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,len x List.mem_cons_self,
      ih (fun y hy => len y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem tag_size (id : Word) (xs : Calls) : (tag id xs).length = 16 * active xs := by
  cases xs <;> rfl

theorem main_size (id : Word) (xs : Calls) (len : ∀ x ∈ xs, x.after.memory.length = 128) :
    (mainWords id xs).length = 16 * active xs + xs.length * 128 := by
  rw [mainWords,List.length_append,tag_size]
  exact congrArg (fun n => 16 * active xs + n) (flat_size (fun x => x.after.memory) xs 128 len)

def Body.tags (b : Body) :=
  active b.add + active b.jump + active b.shift + active b.mem + active b.it + active b.blake

theorem message_size {g : Frame} {b : Body} (hr : g.call.result.registers.length = 99)
    (p : Caps b) :
    (message g b).length = 16 * (7 + b.tags + 8 * b.size + b.it.length) ∧
    b.tops.length = b.it.length * 8 ∧ b.order.length = b.size := by
  have it : (itWords b.it).length = 16 * active b.it + b.it.length * 144 := by
    rw [itWords,List.length_append,tag_size]
    apply congrArg (fun n => 16 * active b.it + n)
    apply flat_size
    intro x hx
    obtain ⟨_,_,mem,top⟩ := p.it x hx
    rw [List.length_append,List.length_append,List.length_replicate,mem,top]
  refine ⟨?_,flat_size (fun x => x.after.tops) b.it 8 (fun x hx => (p.it x hx).2.2.2),?_⟩
  · simp only [message,List.length_append,List.length_replicate,hr,it,
      main_size 1 b.add (fun x hx => (p.add x hx).2.2.1),
      main_size 2 b.jump (fun x hx => (p.jump x hx).2.2.1),
      main_size 3 b.shift (fun x hx => (p.shift x hx).2.2.1),
      main_size 16 b.mem (fun x hx => (p.mem x hx).2.2.1),
      main_size 1991 b.blake (fun x hx => (p.blake x hx).2.2.1),
      Body.tags,Body.size,Body.machines]
    omega
  · simp only [Body.order,List.length_append,Body.size,Body.machines]

/-- Every Ext6 limb is compared after multiplying by the separate
contributions of the register file and PC. -/
structure Memory (g : Frame) (q : Readout) : Prop where
  caps : Caps q.body
  sorted : q.body.tops.Pairwise (fun a b => a.toNat < b.toNat)
  slots : ∀ w ∈ q.body.tops, w.toNat < 64
  work : (Statement.workSeed (Blake.hashes.hash (message g q.body))
    q.last.lo q.last.hi 0).toNat ≤ 8191
  draw : q.ext = Statement.challenges (Statement.workSeed (Blake.hashes.hash (message g q.body))
    q.last.lo q.last.hi)
  product : ∀ i : Fin 6,
    Ext.mul (totals g q.body).read (Statement.initialProducts (header g q.ext)).1 i =
    Ext.mul (totals g q.body).write (Statement.initialProducts (header g q.ext)).2 i

theorem memory_sound {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (p : Parsed v g ws q) (h : guardMemory g q = true) : Memory g q := by
  simp only [guardMemory,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Statement.challengeOK_iff,Statement.sameProduct,Ext.equal,beq_iff_eq,
    List.ofFn_injective.eq_iff,funext_iff] at h
  obtain ⟨⟨⟨sorted,slots⟩,work,ext⟩,products⟩ := h
  rw [header_external p.caps p.bank p.width] at ext
  exact ⟨actual_caps p,sorted,slots,work,ext,products⟩


/-! Executable exit checks. The PC, operand registers, stack words, ROM
loads and decoded result are checked by HistoryProjection.counterOK.
The infinite ROM function is identified separately with the loaded bin.
No proof of x29 forwarding is requested of the caller. -/

def Loaded (f : Frame) := f.entry.rom = V33.Group4.Guest.rom f.call.input.bin

def bankOK (p : Program) (f : Frame) (o : Receipt) : Bool :=
  HistoryProjection.counterOK p f.entry f.out.wire &&
    decide (NC1.decode o.wire =
      some (NC1.U32.view (p.registers f.entry),(p.total f.entry).toNat) ∧
      V33.NativeRoute.raw f.out = V33.NativeRoute.raw o)

theorem bank_delivery {p : Program} {f : Frame} {o : Receipt}
    (rom : Loaded f) (ok : bankOK p f o = true) : Delivery p f o := by
  rw [bankOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨placed,decoded,pair⟩ := ok
  have checked := placed
  simp only [HistoryProjection.counterOK,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨_,_,_,_,_,out⟩ := checked
  have le := ((NC1.decode_spec ..).mp out).2.2.2.2
  have same : f.out.wire = o.wire := Option.some.inj
    (((NC1.finish_spec le).mpr out).symm.trans ((NC1.finish_spec le).mpr decoded))
  refine ⟨rom,congrArg bytesOf pair,congrArg NC1.Regs.unrolled same,
    congrArg NC1.Regs.unified same,congrArg NC1.Regs.compression same,?_,?_⟩
  · rw [← same]
    exact placed
  · intro t ht
    obtain ⟨s,hs,_,_,_,w⟩ := HistoryProjection.counter p placed
    have eq := Option.some.inj (ht.symm.trans hs)
    rw [eq]
    exact w.symm

def replaceCuts (f : Frame) (q : Readout) : Frame := {f with cuts := q.cuts}

/-- Original bytes only. No use of f.cuts, no guessed suffix and no
successful branch when the unrolled epilogue or delivery fails. -/
def check (v : Code) (f g : Frame) : Option Readout := do
  let ws ← wordsOf f.call.input.tape
  let q ← parse v g ws
  if guardMemory g q then
    let o ← reducedEnd (replaceCuts f q) g
    if bankOK .bridge f o then some q else none
  else none

structure Evidence (v : Code) (f g : Frame) (q : Readout) : Prop where
  bytes : f.call.input.tape = bytesOf (framed g q)
  split : Parsed v g (framed g q) q
  memory : Memory g q
  read : ReducedRead (replaceCuts f q) g
  meter : NC1.scan 4095 0 (q.cuts.bins.map Prod.snd) = some q.body.size
  endEq : reducedEnd (replaceCuts f q) g = some f.out

theorem sound {v : Code} {f g : Frame} {q : Readout}
    (rom : Loaded f) (ok : check v f g = some q) : Evidence v f g q := by
  unfold check at ok
  obtain ⟨ws,tape,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,rd,last⟩ := Option.bind_eq_some_iff.mp next
  split at last
  · rename_i mem
    obtain ⟨o,endingOK,ret⟩ := Option.bind_eq_some_iff.mp last
    split at ret
    · rename_i bank
      have same : r = q := Option.some.inj ret
      subst q
      have p := parse_sound rd
      have delivered : Delivery .bridge (replaceCuts f r) o :=
        bank_delivery (f := replaceCuts f r) rom bank
      have eq : f.out = o := OpeningTrace.delivered (f := replaceCuts f r) delivered
      have flat : wordsOf f.call.input.tape = some (framed g r) :=
        tape.trans (congrArg some p.source)
      have price : localSize (replaceCuts f r) = r.body.size := exact_meter r
      have live : 0 < r.cuts.it.length := by
        change 0 < (blocks r.body.it).length
        rw [blocks,List.length_map]
        exact p.loops.low
      refine ⟨(NC4.Sparse.bytes_words flat).symm,?_,memory_sound p mem,
        ⟨flat,p.zero,p.width,p.fields,live,price.le.trans p.loops.budget,p.last,
          o,endingOK,delivered⟩,exact_scan p,endingOK.trans (congrArg some eq.symm)⟩
      exact Eq.mp (congrArg (fun x => Parsed v g x r) p.source) p
    · cases ret
  · cases last

/-! The converse uses the counted walks themselves. It is useful for
rejection tests because the parser cannot choose alternate boundaries
or silently consume words beyond a supplied split. -/

theorem region_complete {f : Step Piece} {stand : Bool} {used : Nat} {xs : Calls}
    (seq : Walks f xs) (le : used + xs.length ≤ 4095)
    (it : stand = true → 0 < xs.length ∧ xs.length ≤ 8) (rest : Words) :
    region f stand used (OpeningTrace.block (blocks xs) ++ rest) =
      some ⟨xs,rest,used + xs.length⟩ := by
  obtain ⟨z,path⟩ := seq
  have count : (BitVec.ofNat 32 (blocks xs).length).toNat = xs.length := by
    have small : xs.length < 2^32 := by omega
    rw [BitVec.toNat_ofNat,blocks,List.length_map,Nat.mod_eq_of_lt small]
  simp only [OpeningTrace.block,List.cons_append,region,count,ite_eq_left (And.intro le it),
    many_complete path,Option.map_some]

theorem six_complete {v : Code} {g : Frame} {e : Words} {b : Body}
    (p : Loops v g e b) (tail : Words) :
    six v g e (b.source ++ tail) = some (b,tail) := by
  have le := p.budget
  unfold Body.size Body.machines at le
  have a := region_complete (used := 0) (stand := false) p.add
    (by omega) (by simp)
  have j := region_complete (used := b.add.length) (stand := false) p.jump
    (by omega) (by simp)
  have s := region_complete (used := b.add.length + b.jump.length) (stand := false)
    p.shift (by omega) (by simp)
  have m := region_complete (used := b.add.length + b.jump.length + b.shift.length)
    (stand := false) p.mem (by omega) (by simp)
  have i := region_complete (used := b.machines) (stand := true) p.it
    (by unfold Body.machines; omega) (fun _ => ⟨p.low,p.high⟩)
  have bl := region_complete (used := b.machines + b.it.length) (stand := false)
    p.blake p.budget (by simp)
  simp only [Body.machines] at i bl
  simp only [six,Body.source,List.append_assoc,Bind.bind,a,Option.bind_some,Nat.zero_add,
    j,s,m,i,bl,pure]

theorem begin_complete {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (p : Parsed v g ws q) (rest : Words) :
    beginRead g (g.call.result.caps ++ g.call.result.registers ++ (q.ext ++ rest)) =
      some (q.ext,rest) := by
  have len : (g.call.result.caps ++ g.call.result.registers).length = 611 := by
    rw [List.length_append,p.caps,p.bank]
  simp only [beginRead,List.take_left' len,List.drop_left' len,List.take_left' p.width,
    List.drop_left' p.width]
  exact ite_eq_left ⟨p.registeredPC,p.bank,trivial,p.zero,p.width,p.fields⟩

theorem ending_complete {z : Last} (ok : z.preimage.length = 64) :
    ending z.source = some z := by
  have u : z.source.take 5 = List.replicate 5 0 := rfl
  have w : z.source.drop 5 = z.lo :: z.hi :: z.preimage := rfl
  simp [ending,u,w,ok]

theorem parse_iff {v : Code} {g : Frame} {ws : Words} {q : Readout} :
    parse v g ws = some q ↔ Parsed v g ws q := by
  refine ⟨parse_sound,fun p => ?_⟩
  have layout : ws = g.call.result.caps ++ g.call.result.registers ++
      (q.ext ++ (q.body.source ++ q.last.source)) := by
    rw [p.source]
    simp only [framed,Readout.cuts,Segments.middle,Body.source,Last.source,List.append_assoc]
  rw [layout]
  simp only [parse,Bind.bind,begin_complete p,Option.bind_some,
    six_complete p.loops,ending_complete p.last,pure]

theorem memory_complete {v : Code} {g : Frame} {ws : Words} {q : Readout}
    (p : Parsed v g ws q) (m : Memory g q) : guardMemory g q = true := by
  simp only [guardMemory,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Statement.challengeOK_iff,Statement.sameProduct,Ext.equal,beq_iff_eq,
    List.ofFn_injective.eq_iff,funext_iff]
  rw [header_external p.caps p.bank p.width]
  exact ⟨⟨⟨m.sorted,m.slots⟩,m.work,m.draw⟩,m.product⟩

theorem bank_complete {p : Program} {f : Frame} {o : Receipt}
    (h : Delivery p f o) : bankOK p f o = true := by
  have operands := h.placed
  simp only [HistoryProjection.counterOK,Bool.and_eq_true,decide_eq_true_eq] at operands
  obtain ⟨_,_,_,_,_,decoded⟩ := operands
  rw [bankOK,Bool.and_eq_true,decide_eq_true_eq,OpeningTrace.delivered h]
  exact ⟨h.placed,decoded,rfl⟩

theorem check_iff {v : Code} {f g : Frame} {q : Readout} (rom : Loaded f) :
    check v f g = some q ↔ Evidence v f g q := by
  refine ⟨sound rom,fun proof => ?_⟩
  have rd := parse_iff.mpr proof.split
  have m := memory_complete proof.split proof.memory
  obtain ⟨o,done,del⟩ := proof.read.returned
  have out : reducedEnd (replaceCuts f q) g = some o := done
  have sent : bankOK .bridge f o = true := bank_complete (f := replaceCuts f q) del
  simp only [check,proof.bytes,NC4.Sparse.words_bytes,Bind.bind,Option.bind_some,
    rd,m,ite_true,out,sent]

theorem rejection {v : Code} {f g : Frame} (rom : Loaded f) :
    check v f g = none ↔ ¬ ∃ q, Evidence v f g q := by
  constructor
  · rintro h ⟨q,ok⟩
    have impossible := (check_iff rom).mpr ok
    rw [h] at impossible
    contradiction
  · intro absent
    cases h : check v f g with
    | none => rfl
    | some q => exact (absent ⟨q,sound rom h⟩).elim

/-- No canonical result is manufactured on rejection. An unobserved
input, an incomplete standalone log and a failed verification can all
fail this test. None implies that a production verifier rejected. -/
theorem missing_log {v : Code} {f g : Frame} {q : Readout}
    (rom : Loaded f) (ok : check v f g = some q) (j : Nat) (lt : j < q.body.it.length) :
    ∃ log, v.standaloneAt j = some log := by
  have seq := (sound rom ok).split.loops.it
  obtain ⟨z,path⟩ := seq
  have loc := List.getElem?_eq_getElem (l := q.body.it) (i := j) lt
  obtain ⟨idx,w⟩ := call_index path loc
  rw [Nat.zero_add] at idx
  rw [idx] at w
  have walk : Walk cache (itReader v (header g q.ext) j) q.body.it[j].events
      q.body.it[j].after := w
  obtain ⟨q',_,_,found,_⟩ := it_walk walk
  exact ⟨q',found⟩

def full (f : Frame) : Bool :=
  match wordsOf f.call.input.tape with
  | none => false
  | some ws =>
    match NC4.Sidecar.run cache true (ReturnBridge.guarded Statement.iterations) ws with
    | none => false
    | some tr => tr.rest.isEmpty && bankOK .unified f tr.answer

theorem full_sound {f : Frame} (rom : Loaded f) (ok : full f = true) :
    ∃ tr, FullRead f tr := by
  unfold full at ok
  split at ok
  · contradiction
  · rename_i ws bytes
    split at ok
    · contradiction
    · rename_i tr pass
      rw [Bool.and_eq_true,List.isEmpty_iff] at ok
      have eq : f.tape = ws := by rw [Frame.tape,bytes,Option.getD_some]
      refine ⟨tr,?_,?_,ok.1,bank_delivery rom ok.2⟩
      · rw [eq]
        exact bytes
      · rw [eq]
        exact pass


/-! Bind the local relation to this occurrence. A dispatch snapshot
certifies the requested inputs. It cannot authenticate the origin of a
CPU state. The original issued predicate is therefore retained. -/

structure Inputs (C B : Type) where
  app : FixedExecution.App C
  fsv : FixedExecution.Fsv B
  rows : List (FixedExecution.Row B)
  frames : List V33.Guest.Buf
  last : Nat

variable {C B : Type}

def Inputs.atCall (j : Inputs C B) (d : Nat) (x : DispatchExit.Entry) : Prop :=
  ∃ y, j.rows[j.last-d]? = some y ∧
    j.frames[j.last-d]? = some (FixedExecution.Row.frame j.app.id y) ∧
    x.input = DispatchRecord.row j.app j.fsv y ∧
    wordsOf x.input.tape = some (FixedExecution.request j.app j.fsv y.task).nd ∧
    DispatchRecord.good j.app j.fsv y = true

def Inputs.covers (j : Inputs C B) {a : Book} {r stop : Nat} (d : Dispatch a r stop) :=
  j.last = d.last ∧
  DispatchRecord.checkRows j.app j.fsv j.rows j.frames (d.log.map DispatchExit.Entry.input) = true

theorem actual_input {j : Inputs C B} {a : Book} {r stop : Nat}
    (d : Dispatch a r stop) (snap : j.covers d) (i : Nat) (le : i ≤ stop) :
    j.atCall i (a.frame i).call := by
  have atX := d.atCall i le
  have rows := (DispatchRecord.exact_rows snap.2).2.2
  have get := congrArg (fun xs : List DispatchRecord.Snapshot => xs[d.last-i]?) rows
  rw [List.getElem?_map,atX,List.getElem?_map] at get
  unfold Inputs.atCall
  rw [snap.1]
  cases eq : j.rows[d.last-i]? with
  | none => simp [eq] at get
  | some y =>
    obtain ⟨fr,_,nd,good⟩ := DispatchRecord.occurrence snap.2 eq
    rw [List.getElem?_map,atX] at nd
    rw [eq] at get
    exact ⟨y,rfl,fr,Option.some.inj get,nd,good⟩

/-- No arbitrary component or memory relation survives on the reduced
edge. Both are tied to the actual byte stream and counted bodies. -/
def book (v : Code) (a : Book) (j : Inputs C B) (r : Nat) (q : Readout) : Book :=
  let g := a.frame (r+1)
  {a with
    frame := fun d => {a.frame d with cuts := if d = r then q.cuts else (a.frame d).cuts}
    issued := fun d x s => a.issued d x s ∧ j.atCall d x
    component := fun d x z k i ws =>
      d = r ∧ x = (a.frame r).call ∧ z = q.cuts ∧ Occurs (step v g z.challenges k) i ws
    memory := fun d x z =>
      d = r ∧ x = (a.frame r).call ∧ z = q.cuts ∧
      x.input.tape = bytesOf (framed g q) ∧ Parsed v g (framed g q) q ∧ Memory g q}

theorem frame_eq (v : Code) (a : Book) (j : Inputs C B) (r : Nat) (q : Readout) :
    (book v a j r q).frame r = replaceCuts (a.frame r) q ∧
    ∀ i, i ≠ r → (book v a j r q).frame i = a.frame i := by
  constructor
  · simp [book,replaceCuts]
  · intro i ne
    simp [book,ne]

theorem dispatch {a : Book} {r : Nat} (v : Code) (j : Inputs C B) (q : Readout)
    (d : Dispatch a r (r+1)) (snap : j.covers d) :
    Nonempty (Dispatch (book v a j r q) r (r+1)) := by
  exact ⟨⟨d.log,d.last,d.enough,d.audit,d.atCall,
    fun i hi => ⟨d.origin i hi,actual_input d snap i hi⟩,d.targets⟩⟩

theorem raw_zero {v : Code} {a : Book} {r : Nat} {q : Readout} (j : Inputs C B)
    (ok : Evidence v (a.frame r) (a.frame (r+1)) q) :
    OpeningTrace.Raw (book v a j r q) r 0 := by
  obtain ⟨here,other⟩ := frame_eq v a j r q
  rw [OpeningTrace.Raw,here,other (r+1) (by omega)]
  refine ⟨ok.read,?_⟩
  unfold Middle
  rw [here]
  constructor
  · intro k xs hx i ws atI
    exact ⟨rfl,rfl,rfl,each ok.split k xs hx i ws atI⟩
  · exact ⟨rfl,rfl,rfl,ok.bytes,ok.split,ok.memory⟩

theorem read_prefix {v : Code} {a : Book} {r : Nat} {q : Readout} (j : Inputs C B)
    (rom : ∀ i, i ≤ r → Loaded (a.frame i))
    (earlier : ∀ i, i < r → full (a.frame i) = true)
    (last : check v (a.frame r) (a.frame (r+1)) = some q) :
    ReadPrefix (book v a j r q) r (r+1) := by
  intro i lt
  by_cases eq : i = r
  · subst i
    rw [Nat.sub_self]
    exact raw_zero j (sound (rom r le_rfl) last)
  · have before : i < r := by omega
    rw [show r-i = (r-i-1)+1 by omega,OpeningTrace.Raw,(frame_eq v a j r q).2 i eq]
    exact full_sound (rom i before.le) (earlier i before)

/-- This comparison is only on the preserved part of the accepted
terminal input. The actual 99-word length is a consequence. -/
def savedBank (a : Book) (t : Trial Nat) : Bool :=
  decide ((OpeningMass.header t).take 227 =
    (a.frame 0).call.result.caps ++ (a.frame 0).call.result.registers)

theorem first {valid : Digest → Prop} {t : Trial Nat} {a : Book}
    (yes : accepted (ReleaseReadback.model valid) t)
    (d : Dispatch a t.record.answer.wire.unified (t.record.answer.wire.unified+1))
    (saved : savedBank a t = true) : Top a t := by
  obtain ⟨_,core⟩ := OpeningTrace.terminal_rank yes
  have pos := core.1
  have prog := d.targets 0 (Nat.zero_le _)
  rw [Nat.sub_zero,show t.record.answer.wire.unified+1 =
    (t.record.answer.wire.unified-1)+2 by omega] at prog
  have reg : (a.frame 0).params = V33.Pinned.Unified.words := prog
  have cap : (a.frame 0).call.result.caps.length = 128 :=
    OpeningTrace.cap_width (f := a.frame 0) (j := 2) reg
  have wire : NC4.Wire.verify cache
      (RetainedEpilogue.terminal (RetainedEpilogue.Counted.components Statement.iterations)
        ReturnBridge.outer V33.Pinned.digest) t.wire = some t.record := yes.2.1
  obtain ⟨s,ok,_,_,head,_,_,_,_,_⟩ := RetainedEpilogue.splitWire wire
  have he : OpeningMass.header t = s.h := head
  unfold savedBank at saved
  have eq := of_decide_eq_true saved
  have len := congrArg List.length eq
  rw [List.length_take,he,ok.headlen,List.length_append,cap] at len
  exact ⟨⟨d.origin 0 (Nat.zero_le _),by omega⟩,reg,congrArg bytesOf eq⟩

/-- All Here lengths, including the final child, come from the terminal
bank and the actual neighboring dispatch snapshots. Origin is unchanged. -/
theorem here_all {valid : Digest → Prop} {t : Trial Nat} {a : Book}
    (yes : accepted (ReleaseReadback.model valid) t)
    (d : Dispatch a t.record.answer.wire.unified (t.record.answer.wire.unified+1))
    (saved : savedBank a t = true) (i : Nat) (le : i ≤ t.record.answer.wire.unified+1) :
    Here a i := by
  have top := first yes d saved
  cases i with
  | zero => exact top.first
  | succ i =>
    exact (OpeningTrace.dispatch_bound d top.first le_rfl i le).2.1

/-- Only the full input bytes and checked windows enter the two reader
tests. The previous Book's cut hints, component facts and memory facts
are never premises. The source remains tied to the selected occurrence
even if another row has identical bytes. -/
theorem through {valid : Digest → Prop} {t : Trial Nat} {a : Book} {v : Code}
    {q : Readout} {j : Inputs C B}
    (d : Dispatch a t.record.answer.wire.unified (t.record.answer.wire.unified+1))
    (snap : j.covers d)
    (ok : OpeningMass.Ground (ReleaseReadback.model valid)
      (OpeningTrace.install (book v a j t.record.answer.wire.unified q) t))
    (saved : savedBank a t = true)
    (rom : ∀ i, i ≤ t.record.answer.wire.unified → Loaded (a.frame i))
    (earlier : ∀ i, i < t.record.answer.wire.unified → full (a.frame i) = true)
    (last : check v (a.frame t.record.answer.wire.unified)
      (a.frame (t.record.answer.wire.unified+1)) = some q) :
    let r := t.record.answer.wire.unified
    let b := book v a j r q
    let u := OpeningTrace.install b t
    (∀ i, i ≤ r+1 → Here b i ∧ j.atCall i (a.frame i).call) ∧
    Evidence v (a.frame r) (a.frame (r+1)) q ∧
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root (r+2) (r+2) ∧
    (∀ i : Fin 10, i.val < r+2 →
      OpeningMass.Pass (ReleaseReadback.model valid) u (OpeningMass.readback u) i) ∧
    ∃ N k, RetainedEpilogue.coreProfile u.record.answer r N ∧
      NC1.decode (u.projected.receipt (r+2)).wire = some (NC1.start,k) ∧
      0 < k ∧ r+3 ≤ 10 ∧ N ≤ 4095 ∧
      N = k + (components (layers u.projected (r+2) u.root)).length := by
  intro r b u
  obtain ⟨joined⟩ := dispatch v j q d snap
  have yes : accepted (ReleaseReadback.model valid) t := ok.1
  have bank : savedBank b t = true := saved
  have top : Top b t := first yes joined bank
  have reads : ReadPrefix b r (r+1) := read_prefix j rom earlier last
  refine ⟨fun i hi => ⟨here_all yes joined bank i hi,actual_input d snap i hi⟩,
    sound (rom r le_rfl) last,?_⟩
  exact OpeningTrace.through_unrolled (a := b) (t := t) ok top joined reads


/-! End-to-end interface for a supplied observation. This part reconstructs
Dispatch rather than requiring a proof of each target or each list index.
The target at the very last index was already checked by beginRead. -/

def rowOK (a : Book) (r last : Nat) (xs : List DispatchExit.Entry) (i : Nat) : Bool :=
  match xs[last-i]? with
  | none => false
  | some x =>
    let f := a.frame i
    decide (x.input = f.call.input ∧ x.result.caps = f.call.result.caps ∧
      x.result.registers = f.call.result.registers ∧ (i ≤ r → f.params = OpeningTrace.target (r+1-i)))

theorem row_sound {a : Book} {r last : Nat} {xs : List DispatchExit.Entry} {i : Nat}
    (ok : rowOK a r last xs i = true) :
    xs[last-i]? = some (a.frame i).call ∧
      (i ≤ r → (a.frame i).params = OpeningTrace.target (r+1-i)) := by
  unfold rowOK at ok
  split at ok
  · contradiction
  · rename_i x eq
    obtain ⟨inp,caps,regs,prog⟩ := of_decide_eq_true ok
    have entry : x = (a.frame i).call := by
      have outputs : x.result = (a.frame i).call.result :=
        congrArg₂ DispatchExit.Output.mk caps regs
      exact congrArg₂ DispatchExit.Entry.mk inp outputs
    exact ⟨eq.trans (congrArg some entry),prog⟩

def dispatchOK (a : Book) (j : Inputs C B) (r : Nat) (xs : List DispatchExit.Entry) : Bool :=
  decide (r+1 ≤ j.last) && DispatchExit.audit xs &&
    DispatchRecord.checkRows j.app j.fsv j.rows j.frames (xs.map DispatchExit.Entry.input) &&
    (List.range (r+2)).all (rowOK a r j.last xs)

theorem dispatch_of_rows {a : Book} {j : Inputs C B} {r : Nat} {xs : List DispatchExit.Entry}
    (rows : dispatchOK a j r xs = true)
    (origin : ∀ i, i ≤ r+1 → a.issued i (a.frame i).call (a.frame i).entry)
    (endPoint : (a.frame (r+1)).params = OpeningTrace.target 0) :
    ∃ d : Dispatch a r (r+1), j.covers d := by
  simp only [dispatchOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at rows
  obtain ⟨⟨⟨le,audit⟩,snap⟩,eachRow⟩ := rows
  have atCall (i : Nat) (hi : i ≤ r+1) :=
    row_sound (eachRow i (by omega))
  have targets (i : Nat) (hi : i ≤ r+1) : (a.frame i).params = OpeningTrace.target (r+1-i) := by
    by_cases prev : i ≤ r
    · exact (atCall i hi).2 prev
    · rw [show i = r+1 by omega,Nat.sub_self]
      exact endPoint
  exact ⟨⟨xs,j.last,le,audit,fun i hi => (atCall i hi).1,origin,targets⟩,rfl,snap⟩

/-- Finite audit on the original trial and reverse-indexed frames.
No conditioning on audit availability or on a successful audit. -/
def audit (v : Code) (a : Book) (j : Inputs C B) (xs : List DispatchExit.Entry)
    (t : Trial Nat) : Option Readout :=
  let r := t.record.answer.wire.unified
  if savedBank a t && dispatchOK a j r xs &&
      (List.range r).all (fun i => full (a.frame i)) then
    check v (a.frame r) (a.frame (r+1))
  else none

theorem audited {valid : Digest → Prop} {t : Trial Nat} {a : Book} {v : Code}
    {q : Readout} {j : Inputs C B} {xs : List DispatchExit.Entry}
    (good : OpeningMass.Ground (ReleaseReadback.model valid)
      (OpeningTrace.install (book v a j t.record.answer.wire.unified q) t))
    (origin : ∀ i, i ≤ t.record.answer.wire.unified+1 →
      a.issued i (a.frame i).call (a.frame i).entry)
    (rom : ∀ i, i ≤ t.record.answer.wire.unified → Loaded (a.frame i))
    (read : audit v a j xs t = some q) :
    let r := t.record.answer.wire.unified
    let b := book v a j r q
    let u := OpeningTrace.install b t
    (∀ i, i ≤ r+1 → Here b i ∧ j.atCall i (a.frame i).call) ∧
    Evidence v (a.frame r) (a.frame (r+1)) q ∧
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root (r+2) (r+2) ∧
    (∀ i : Fin 10, i.val < r+2 →
      OpeningMass.Pass (ReleaseReadback.model valid) u (OpeningMass.readback u) i) ∧
    ∃ N k, RetainedEpilogue.coreProfile u.record.answer r N ∧
      NC1.decode (u.projected.receipt (r+2)).wire = some (NC1.start,k) ∧
      0 < k ∧ r+3 ≤ 10 ∧ N ≤ 4095 ∧
      N = k + (components (layers u.projected (r+2) u.root)).length := by
  dsimp only [audit] at read
  split at read
  · rename_i pass
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at pass
    obtain ⟨⟨saved,rows⟩,prev⟩ := pass
    have ev := sound (rom _ le_rfl) read
    obtain ⟨d,snap⟩ := dispatch_of_rows rows origin ev.split.registeredPC
    exact through d snap good saved rom prev read
  · contradiction


/-- Invert the actual recursive return, without presupposing the child's
stage or its acceptance. Even the local limit 4095 is unattainable for
a returning reduced reader because the decoded child contributes at
least one occurrence. This is an accounting identity, with no credit
for a failed invocation. -/
theorem inherited_count {v : Code} {f g : Frame} {q : Readout}
    (p : Evidence v f g q) :
    ∃ s k, NC1.decode g.out.wire = some (s,k) ∧ 0 < k ∧
      NC1.decode f.out.wire = some (OpeningTrace.advanceU s,k + q.body.order.length) ∧
      k + q.body.order.length ≤ 4095 ∧ q.body.size < 4095 := by
  have done := p.endEq
  unfold reducedEnd at done
  obtain ⟨⟨st,total⟩,inherited,guards⟩ := Option.bind_eq_some_iff.mp done
  dsimp only at guards
  split at guards
  · contradiction
  split at guards
  · contradiction
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp guards
  obtain ⟨wire,fin,ret⟩ := Option.bind_eq_some_iff.mp next
  have output : wire = f.out.wire := congrArg Receipt.wire (Option.some.inj ret)
  have count : localSize (replaceCuts f q) = q.body.size := exact_meter q
  rw [count] at inherited
  cases eq : NC1.decode g.out.wire with
  | none => simp [NC1.inherit,eq] at inherited
  | some pair =>
    obtain ⟨s,k⟩ := pair
    obtain ⟨rfl,amount,lim⟩ := NC1.inherit_spec p.meter eq inherited
    have low := ((NC1.decode_spec ..).mp eq).2.2.2.1
    unfold NC1.depth at low
    have paid := (NC1.finish_spec lim).mp fin
    have len := (message_size p.split.bank p.memory.caps).2.2
    rw [exact_meter] at amount
    rw [output,amount] at paid
    refine ⟨st,k,rfl,by omega,?_,by omega,by omega⟩
    rw [len]
    exact paid

theorem local_limit_reject {v : Code} {f g : Frame} {ws : Words} {q : Readout}
    (rom : Loaded f) (tape : wordsOf f.call.input.tape = some ws)
    (parsed : parse v g ws = some q) (saturated : 4095 ≤ q.body.size) :
    check v f g = none := by
  cases result : check v f g with
  | none => rfl
  | some x =>
    have ev := sound rom result
    have same : ws = framed g x :=
      Option.some.inj (tape.symm.trans ev.read.flat)
    rw [same] at parsed
    have eq := unique parsed (parse_iff.mpr ev.split)
    obtain ⟨_,_,_,_,_,_,small⟩ := inherited_count ev
    rw [eq] at saturated
    exact (Nat.not_lt_of_ge saturated small).elim


#print axioms header_external
#print axioms registered_caps
#print axioms machine_walk
#print axioms machine_offsets
#print axioms machine_caps
#print axioms it_walk
#print axioms blake_front
#print axioms blake_caps
#print axioms many_sound
#print axioms many_complete
#print axioms region_sound
#print axioms region_meter
#print axioms region_reject
#print axioms failed_step
#print axioms call_index
#print axioms at_index
#print axioms six_sound
#print axioms geometry
#print axioms begin_sound
#print axioms ending_sound
#print axioms ending_reject
#print axioms parse_sound
#print axioms exact_meter
#print axioms exact_scan
#print axioms unique
#print axioms each
#print axioms walk_at
#print axioms four
#print axioms actual_caps
#print axioms flat_size
#print axioms tag_size
#print axioms main_size
#print axioms message_size
#print axioms memory_sound
#print axioms bank_delivery
#print axioms sound
#print axioms region_complete
#print axioms six_complete
#print axioms begin_complete
#print axioms ending_complete
#print axioms parse_iff
#print axioms memory_complete
#print axioms bank_complete
#print axioms check_iff
#print axioms rejection
#print axioms missing_log
#print axioms full_sound
#print axioms actual_input
#print axioms frame_eq
#print axioms dispatch
#print axioms raw_zero
#print axioms read_prefix
#print axioms first
#print axioms here_all
#print axioms through
#print axioms row_sound
#print axioms dispatch_of_rows
#print axioms audited
#print axioms inherited_count
#print axioms local_limit_reject

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader
