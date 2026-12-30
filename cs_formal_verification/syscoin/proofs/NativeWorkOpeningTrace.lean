import NativeWorkOpeningMass
import NativeWorkDispatchExit
import NativeWorkHistoryProjection
import NativeAnchorCaps
import CapStepsBridge
import CapStepsUnrolled

/-!
FF09-SC-Release-17aecfe.  Nonterminal reads of the plain registered chain.

Depth zero is the retained verifier. Frame i is the CPU exit exposed at
depth i+1. Its input proves the program whose exit is frame i+1. Thus a
Unified executable may check the bridge or a repeated Unified program,
and the bridge executable checks the four-cap unrolled program.

The full Unified read below uses run in full-input mode, including the
actual memory decision and the full image guards. No sidecar size bound
is imposed on an inner input. The reduced unrolled body has no corresponding
full reader in these imports. Its internal calls and memory decision require
separate evidence on the *same segments*. We check the framing, registration,
count, preimage and output of that case here.

All host joins are on occurrences. A failed join or an unauthenticated
frame provides no child. Nothing conditions the population on having logs.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningTrace

open NativeChain NativeReceiptBudget
open NC4.Sidecar (Word Words)
open NC4.Sparse (wordsOf bytesOf)
open V33.NativeRoute (raw)
open V33.Counter.Image (Program)
open RetainedEpilogue (atWord child layer unified prev image)
open RetainedEpilogue.Unified.Statement (iterations CompleteSlice)
open V33.NativeRoute.Settlement (cache)
open scoped Classical

attribute [local irreducible] V33.Pinned.digest V33.Pinned.imageHash
  V33.Pinned.Unrolled.words V33.Pinned.Bridge.words V33.Pinned.Unified.words

abbrev Report := NC4.Sidecar.Receipt Receipt

/-- Read x10 through x29 from the value cells, skipping both timestamps. -/
def exit (xs : Words) : Receipt :=
  ⟨fun i => atWord xs (3 * (10 + i.val)), fun i => atWord xs (3 * (18 + i.val)),
   ⟨(atWord xs (3*26)).toNat, (atWord xs (3*27)).toNat,
    (atWord xs (3*28)).toNat, (atWord xs (3*29)).toNat⟩⟩

theorem bank (h : Words) :
    exit ((h.drop 128).take 99) = child h := by
  have value (r : Nat) (hr : r < 32) :
      atWord ((h.drop 128).take 99) (3*r) = RetainedEpilogue.value h r := by
    rw [RetainedEpilogue.value,atWord,List.getElem?_take_of_lt (by omega : 3*r < 99),
      List.getElem?_drop]
    rfl
  rw [exit,child,Receipt.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · funext i
    exact value _ (by omega)
  · funext i
    exact value _ (by omega)
  · rw [value 26 (by decide),value 27 (by decide),value 28 (by decide),value 29 (by decide)]

/-- Consecutive producer and consumer snapshots, before any deduplication. -/
theorem joined_bank {x y : DispatchExit.Entry} {ws : Words} {m : Nat}
    (ok : DispatchExit.joined x y = true)
    (caps : x.result.caps.length = m) (read : wordsOf y.input.tape = some ws) :
    x.result.registers.length = 99 ∧ ws.take m = x.result.caps ∧
    (ws.drop m).take 99 = x.result.registers := by
  obtain ⟨v,bytes,_,len,tail,eq⟩ := (DispatchExit.joined_iff x y).mp ok
  have same := Option.some.inj (read.symm.trans bytes)
  rw [same,eq,← caps,List.take_left,List.drop_left,List.take_left' len]
  exact ⟨len,rfl,rfl⟩

/-- This implication uses the actual 99 words even if other occurrences
have the same final statement. -/
theorem joined_child {x y : DispatchExit.Entry} {ws : Words}
    (ok : DispatchExit.joined x y = true)
    (caps : x.result.caps.length = 128) (read : wordsOf y.input.tape = some ws) :
    exit x.result.registers = child (ws.take 271) := by
  obtain ⟨_,_,regs⟩ := joined_bank ok caps read
  rw [← bank, List.drop_take, List.take_take]
  exact congrArg exit regs.symm

/-- Ordered proof segments from the reduced unrolled invocation. The
first four are families 1, 2, 3, 16. Standalone I/T has its own count. -/
structure Segments where
  add : List Words
  jump : List Words
  shift : List Words
  mem : List Words
  it : List Words
  blake : List Words
  challenges : Words
  lo : Word
  hi : Word
  preimage : Words

def block (xs : List Words) : Words := BitVec.ofNat 32 xs.length :: xs.flatten

def Segments.middle (z : Segments) : Words :=
  z.challenges ++ block z.add ++ block z.jump ++ block z.shift ++ block z.mem ++
  block z.it ++ block z.blake ++ List.replicate 5 0 ++ [z.lo,z.hi]

def Segments.bins (z : Segments) : List (Kind × Nat) :=
  [(.add_sub_lui_auipc_mop,z.add.length), (.jump_branch_slt,z.jump.length),
   (.shift_binop,z.shift.length), (.mem_word_only,z.mem.length),
   (.inits_and_teardowns,z.it.length), (.blake2_with_extended_control,z.blake.length),
   (.bigint_with_extended_control,0),(.keccak_special5,0),
   (.keccak_theta_rho,0),(.keccak_column_parity,0),(.keccak_chi5,0)]

def Segments.groups (z : Segments) : List (Kind × List Words) :=
  [(.add_sub_lui_auipc_mop,z.add), (.jump_branch_slt,z.jump),
   (.shift_binop,z.shift), (.mem_word_only,z.mem),
   (.inits_and_teardowns,z.it), (.blake2_with_extended_control,z.blake),
   (.bigint_with_extended_control,[]),(.keccak_special5,[]),
   (.keccak_theta_rho,[]),(.keccak_column_parity,[]),(.keccak_chi5,[])]

theorem group_counts (z : Segments) :
    z.groups.map (fun q => (q.1,q.2.length)) = z.bins := rfl

structure Frame where
  call : DispatchExit.Entry
  entry : RV.State
  cuts : Segments

def Frame.out (f : Frame) := exit f.call.result.registers
def Frame.tape (f : Frame) := (wordsOf f.call.input.tape).getD []
def Frame.head (f : Frame) := f.tape.take 271
def Frame.tail (f : Frame) := f.tape.drop (f.tape.length - 64)

def Frame.params (f : Frame) :=
  V33.Pinned.Anchors.endWords (atWord f.call.result.registers 96) f.call.result.caps

/-- The snapshot must refer to the counter code in the very same ROM.
The exit words are observed after the store. The memory-to-register
transfer of x29 is a trace obligation, not an assumed packed count. -/
structure Delivery (p : Program) (f : Frame) (o : Receipt) : Prop where
  rom : f.entry.rom = V33.Group4.Guest.rom f.call.input.bin
  pair : bytesOf (raw f.out) = bytesOf (raw o)
  x26 : f.out.wire.unrolled = o.wire.unrolled
  x27 : f.out.wire.unified = o.wire.unified
  x28 : f.out.wire.compression = o.wire.compression
  placed : HistoryProjection.counterOK p f.entry o.wire = true
  forward : ∀ t, RV.run (p.ops.length + 5) f.entry = some t →
    f.out.wire.word = (RV.read t.loadView (p.destination f.entry) 4).toNat

theorem delivered {p : Program} {f : Frame} {o : Receipt} (h : Delivery p f o) :
    f.out = o := by
  obtain ⟨t,run,_,_,_,value⟩ := HistoryProjection.counter p h.placed
  have last := (h.forward t run).trans value
  have eq := congrArg ReleaseReadback.project h.pair
  unfold raw at eq
  rw [ReleaseReadback.project_raw,ReleaseReadback.project_raw] at eq
  obtain ⟨high,low⟩ := Prod.mk.inj (Option.some.inj eq)
  have eqR (a b : Receipt) (hs : a.statement = b.statement) (hd : a.digest = b.digest)
      (u : a.wire.unrolled = b.wire.unrolled) (v : a.wire.unified = b.wire.unified)
      (w : a.wire.compression = b.wire.compression) (m : a.wire.word = b.wire.word) :
      a = b := by
    rcases a with ⟨_,_,⟨_,_,_,_⟩⟩
    rcases b with ⟨_,_,⟨_,_,_,_⟩⟩
    rw [Receipt.mk.injEq,NC1.Regs.mk.injEq]
    exact ⟨hs,hd,u,v,w,m⟩
  exact eqR _ _ low high h.x26 h.x27 h.x28 last

/-- j=0 proves Unrolled, j=1 proves Bridge, j=2+i proves Loop i.
The index is reconstructed from the reached output, not the executable name. -/
def prior : Nat → Stage
  | 0 => .app
  | 1 => .unrolled
  | j+2 => prev j

def state (j : Nat) := (prior j).next.state

theorem state_next (j : Nat) : state (j+1) = ⟨0,j,0,3⟩ := by
  cases j with
  | zero => rfl
  | succ j => rw [state,prior,RetainedEpilogue.prev_next]; rfl

theorem inherited_state (j : Nat) : (prior (j+1)).state = state j := by
  cases j with
  | zero => rfl
  | succ j => rw [prior,RetainedEpilogue.prev_state,state_next]

def number (s : NC1.Regs) := if s.word = 1 then 0 else s.unified + 1

theorem number_state (j : Nat) : number (state j) = j := by
  cases j with
  | zero => rfl
  | succ j => rw [state_next]; rfl

def reducedLayer (f g : Frame) : Layer := ⟨V33.Pinned.digest g.params,f.cuts.bins⟩

def binsFor (f g : Frame) (j cost : Nat) : Layer :=
  match j with
  | 0 => reducedLayer f g
  | _+1 => layer V33.Pinned.digest f.head (BitVec.ofNat 32 (cost - unified f.head))

def localSize (f : Frame) := (f.cuts.bins.map Prod.snd).sum

theorem reduced_layout {f g : Frame} (pos : 0 < f.cuts.it.length) :
    shape Stage.unrolled (reducedLayer f g) := by
  refine ⟨rfl,?_⟩
  intro k n mem
  simp only [reducedLayer,Segments.bins,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
    simp [delegates,pos]

/-! The zero-round case is outside FinalImage.full_iff. Invert the
guarded write. In particular the verified program goes into slot 3. -/

theorem bridge_origin {s : NC1.Regs} (legal : NC1.allowed s.word)
    (post : RetainedEpilogue.advance s = Stage.bridge.state) :
    s = Stage.unrolled.state := by
  cases s with
  | mk u v w m =>
    change NC1.allowed m at legal
    unfold NC1.allowed at legal
    rcases legal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) [RetainedEpilogue.advance,Stage.state] at post ⊢
    exact post

theorem bridge_write {i j : Image} {id : Digest}
    (ok : RetainedEpilogue.FinalImage.write Stage.unrolled.state i id = some j) :
    i.app ≠ blank ∧ j = record Stage.unrolled i id := by
  have present := (RetainedEpilogue.FinalImage.transition _ _ _).2 j ok
  refine ⟨present.1.1 ▸ present.1.2,?_⟩
  unfold RetainedEpilogue.FinalImage.write at ok
  split at ok
  · contradiction
  · have bit : ¬ Stage.unrolled.state.word / 2 % 2 = 1 := by decide
    have legal : NC1.allowed (Stage.unrolled.state.word ||| 2) := by decide
    rw [ite_eq_right bit,ite_eq_left legal] at ok
    exact (Option.some.inj ok).symm

theorem bridge_link {c : Checks} {o : Receipt} {n : Nat} {s : CompleteSlice}
    (ok : RetainedEpilogue.Matched cache (RetainedEpilogue.Counted.components iterations) s)
    (done : RetainedEpilogue.FinalImage.full c V33.Pinned.digest s.h s.b s.xs = some o)
    (dec : NC1.decode o.wire = some (Stage.bridge.state,n))
    (seen : c.verified .bridge (layer V33.Pinned.digest s.h s.b)
      (some (child s.h)) (child s.h).statement) :
    Link c o (child s.h) .unrolled (layer V33.Pinned.digest s.h s.b) (image s.xs)
      (unified s.h + s.b.toNat) n := by
  unfold RetainedEpilogue.FinalImage.full at done
  obtain ⟨⟨st,total⟩,inheritedCount,guards⟩ := Option.bind_eq_some_iff.mp done
  dsimp only at guards
  split at guards
  · contradiction
  split at guards
  · contradiction
  rename_i auth
  obtain ⟨i,write,next⟩ := Option.bind_eq_some_iff.mp guards
  obtain ⟨wire,fin,ret⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj ret
  have bill := RetainedEpilogue.bill V33.Pinned.digest ok.cap
  obtain ⟨k,kd⟩ : ∃ k, NC1.decode (child s.h).wire = some (st,k) := by
    cases e : NC1.decode (child s.h).wire with
    | none => simp [NC1.inherit,e] at inheritedCount
    | some q =>
      obtain ⟨a,k⟩ := q
      obtain ⟨rfl,_,_⟩ := NC1.inherit_spec bill e inheritedCount
      exact ⟨k,rfl⟩
  obtain ⟨_,_,cap⟩ := NC1.inherit_spec bill kd inheritedCount
  obtain ⟨post,rfl⟩ := Prod.mk.inj (Option.some.inj
    (((NC1.finish_spec cap).mp fin).symm.trans dec))
  have st_eq := bridge_origin ((NC1.decode_spec ..).mp kd).2.1 post
  subst st
  obtain ⟨present,eq⟩ := bridge_write write
  have layout := RetainedEpilogue.layout ok.headOK V33.Pinned.digest s.b 0
  rw [RetainedEpilogue.prev_next] at layout
  have bridgeShape : shape .bridge (layer V33.Pinned.digest s.h s.b) := by
    refine ⟨rfl,?_⟩
    intro k m mem
    obtain ⟨positive,empty⟩ := layout.2 k m mem
    exact ⟨positive,fun _ => empty (by intro e; cases e)⟩
  refine ⟨bridgeShape,seen,rfl,?_,present,?_,bill,inheritedCount,?_,?_⟩
  · exact Boundary.ofFn_eq (Classical.byContradiction auth)
  · intro j impossible
    cases impossible
  · rw [post] at fin
    exact fin
  · exact congrArg c.hash eq

/-- The two dispatch cases of one and the same guarded full reader. -/
theorem unified_link {c : Checks} {o : Receipt} {r n : Nat} {s : CompleteSlice}
    (ok : RetainedEpilogue.Matched cache (RetainedEpilogue.Counted.components iterations) s)
    (done : RetainedEpilogue.FinalImage.full c V33.Pinned.digest s.h s.b s.xs = some o)
    (dec : NC1.decode o.wire = some (state (r+1),n))
    (seen : c.verified (prior (r+1)).next (layer V33.Pinned.digest s.h s.b)
      (some (child s.h)) (child s.h).statement) :
    Link c o (child s.h) (prior (r+1)) (layer V33.Pinned.digest s.h s.b)
      (image s.xs) (unified s.h + s.b.toNat) n := by
  cases r with
  | zero => exact bridge_link ok done dec seen
  | succ r =>
    rw [state_next] at dec
    have core : RetainedEpilogue.coreProfile o (r+1) n := ⟨Nat.succ_pos _,dec⟩
    rw [prior,RetainedEpilogue.prev_next] at seen
    exact RetainedEpilogue.endLink ok.headOK ok.cap
      (RetainedEpilogue.FinalImage.to_finish core done) core seen

/-- The PC is taken from the 33rd triple. Compare the complete PC block
and all setup words with the corresponding generated certificate. -/
def target : Nat → Words
  | 0 => V33.Pinned.Unrolled.words
  | 1 => V33.Pinned.Bridge.words
  | _+2 => V33.Pinned.Unified.words

def identity : Nat → Digest
  | 0 => V33.Pinned.unrolled
  | 1 => V33.Pinned.bridge
  | _+2 => V33.Pinned.unified

theorem target_id (j : Nat) :
    V33.Pinned.digest (target j) = identity j := by
  match j with
  | 0 => exact V33.Pinned.Unrolled.endpoint
  | 1 => exact V33.Pinned.Bridge.endpoint
  | _+2 => exact V33.Pinned.Unified.endpoint

theorem target_width (j : Nat) :
    (target j).length = 16 + (if j = 0 then 512 else 128) := by
  cases j with
  | zero => decide +kernel
  | succ j =>
    cases j with
    | zero => decide +kernel
    | succ j =>
      exact (by decide +kernel : V33.Pinned.Unified.words.length = 16 + 128)

theorem cap_width {f : Frame} {j : Nat} (h : f.params = target j) :
    f.call.result.caps.length = (if j = 0 then 512 else 128) := by
  have len := congrArg List.length h
  rw [target_width,Frame.params,V33.Pinned.Anchors.endWords,List.length_append,
    List.length_cons,List.length_replicate] at len
  exact Nat.add_left_cancel len

/-- Bank and setup on the actual query of the registered full reader. -/
theorem parameters {f g : Frame} (join : DispatchExit.joined g.call f.call = true)
    (cap : g.call.result.caps.length = 128)
    (rd : wordsOf f.call.input.tape = some f.tape) :
    g.out = child f.head ∧
    RetainedEpilogue.program V33.Pinned.digest f.head = V33.Pinned.digest g.params := by
  obtain ⟨_,setups,regs⟩ := joined_bank join cap rd
  have pc : atWord f.head 224 = atWord g.call.result.registers 96 := by
    rw [← regs, Frame.head,atWord,atWord,
      List.getElem?_take_of_lt (by decide : 224 < 271),
      List.getElem?_take_of_lt (by decide : 96 < 99),List.getElem?_drop]
  have capEq : f.head.take 128 = g.call.result.caps := by
    rw [Frame.head,List.take_take,Nat.min_eq_left (by decide : 128 ≤ 271)]
    exact setups
  refine ⟨joined_child join cap rd,?_⟩
  rw [RetainedEpilogue.program,pc,capEq,Frame.params,V33.Pinned.Anchors.endWords]

/-! The reduced unrolled epilogue. Keep the repeat branch until we
recover the output state demanded by this particular path. -/

def advanceU (s : NC1.Regs) : NC1.Regs :=
  if s.word % 2 = 1 then {s with unrolled := s.unrolled + 1}
  else {s with word := s.word ||| 1}

def putU (s : NC1.Regs) (old : Image) (id : Digest) : Option Image :=
  if s.word / 2 % 2 = 1 then none else
  if s.word % 2 = 1 then
    if 2^32 ≤ s.unrolled + 1 then none else
    if s.unrolled = 0 then some {old with moreUnrolled := id}
    else if List.ofFn id = List.ofFn old.moreUnrolled then some old else none
  else some {old with unrolled := id}

theorem unrolled_origin {s : NC1.Regs} (legal : NC1.allowed s.word)
    (post : advanceU s = Stage.unrolled.state) : s = Stage.app.state := by
  cases s with
  | mk u v w m =>
    change NC1.allowed m at legal
    unfold NC1.allowed at legal
    rcases legal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) [advanceU,Stage.state,NC1.start] at post ⊢
    exact post

def reducedEnd (f g : Frame) : Option Receipt := do
  let (s,n) ← NC1.inherit (localSize f) g.out.wire
  let i := image f.tail
  if ¬ RetainedEpilogue.FinalImage.counters s ∨
      ¬ RetainedEpilogue.FinalImage.emptySlots s i then none else
  if List.ofFn i.app = List.ofFn blank ∨
      List.ofFn (V33.Pinned.imageHash i) ≠ List.ofFn g.out.digest then none else
  let new ← putU s i (V33.Pinned.digest g.params)
  let wire ← NC1.finish (advanceU s) n
  return ⟨g.out.statement,V33.Pinned.imageHash new,wire⟩

/-- No inherited count, parent total, child stage or local scan witness
is an input to the epilogue inversion. -/
theorem reduced_link {c : Checks} {o : Receipt} {f g : Frame} {n : Nat}
    (hash : c.hash = V33.Pinned.imageHash)
    (pos : 0 < f.cuts.it.length) (bound : localSize f ≤ 4095)
    (done : reducedEnd f g = some o)
    (dec : NC1.decode o.wire = some (Stage.unrolled.state,n))
    (seen : c.verified .unrolled (reducedLayer f g) (some g.out) g.out.statement) :
    Link c o g.out .app (reducedLayer f g) (image f.tail) (localSize f) n := by
  have bill : NC1.scan 4095 0 (charges (reducedLayer f g)) = some (localSize f) :=
    (NC1.scan_spec _ (by decide : 0 ≤ 4095)).mpr ⟨(Nat.zero_add _).symm,bound⟩
  unfold reducedEnd at done
  obtain ⟨⟨st,total⟩,inheritedCount,guards⟩ := Option.bind_eq_some_iff.mp done
  dsimp only at guards
  split at guards
  · contradiction
  split at guards
  · contradiction
  rename_i auth
  obtain ⟨i,write,next⟩ := Option.bind_eq_some_iff.mp guards
  obtain ⟨wire,fin,ret⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj ret
  obtain ⟨k,kd⟩ : ∃ k, NC1.decode g.out.wire = some (st,k) := by
    cases e : NC1.decode g.out.wire with
    | none => simp [NC1.inherit,e] at inheritedCount
    | some q =>
      obtain ⟨a,k⟩ := q
      obtain ⟨rfl,_,_⟩ := NC1.inherit_spec bill e inheritedCount
      exact ⟨k,rfl⟩
  obtain ⟨_,_,cap⟩ := NC1.inherit_spec bill kd inheritedCount
  obtain ⟨post,rfl⟩ := Prod.mk.inj (Option.some.inj
    (((NC1.finish_spec cap).mp fin).symm.trans dec))
  have st_eq := unrolled_origin ((NC1.decode_spec ..).mp kd).2.1 post
  subst st
  have put : record .app (image f.tail) (reducedLayer f g).program = i :=
    Option.some.inj write
  refine ⟨reduced_layout pos,seen,rfl,?_,?_,?_,bill,inheritedCount,?_,?_⟩
  · rw [hash]
    exact Boundary.ofFn_eq (Classical.byContradiction fun bad => auth (.inr bad))
  · intro same
    exact auth (.inl (congrArg List.ofFn same))
  · intro j impossible
    cases impossible
  · rw [post] at fin
    exact fin
  · rw [hash,put]

/-- External data have occurrence indices, including when the program
endpoint, input or receipt repeats. 'issued' authenticates a successful
dispatch with this ROM, target, ND tape, counter window and exit.
Only the reduced unrolled reader needs component and memory evidence.
The former concerns one actual call, with its setup and external input.
The latter concerns the ordered transcript, cycle and I/T limits, work
challenge and final product check. Neither takes a projected child. -/
structure Book where
  frame : Nat → Frame
  issued : Nat → DispatchExit.Entry → RV.State → Prop
  component : Nat → DispatchExit.Entry → Segments → Kind → Nat → Words → Prop
  memory : Nat → DispatchExit.Entry → Segments → Prop
  rootOrigin : Prop
  base : Nat → Entry Nat
  appCheck : Layer → Digest → Prop

/-- Sequence positions are retained even if two proof bodies coincide. -/
def Middle (a : Book) (d : Nat) : Prop :=
  let f := a.frame d
  (∀ k xs, (k,xs) ∈ f.cuts.groups → ∀ (i : Nat) (ws : Words),
    xs[i]? = some ws → a.component d f.call f.cuts k i ws) ∧
  a.memory d f.call f.cuts

def Here (a : Book) (d : Nat) : Prop :=
  let f := a.frame d
  a.issued d f.call f.entry ∧ f.call.result.registers.length = 99

/-- Compare the actual LE input with a successful full read. The
uncompressed ND stream starts at the supplied setup, with no NC4 header. -/
structure FullRead (f : Frame) (tr : Report) : Prop where
  bytes : wordsOf f.call.input.tape = some f.tape
  run : NC4.Sidecar.run cache true (ReturnBridge.guarded iterations) f.tape = some tr
  consumed : tr.rest = []
  returned : Delivery .unified f tr.answer

/-- This is the raw check for the bridge executable. The trace must
name one segment per invocation in read order, including empty bins. -/
structure ReducedRead (f g : Frame) : Prop where
  flat : wordsOf f.call.input.tape = some
    (g.call.result.caps ++ g.call.result.registers ++ f.cuts.middle ++ f.cuts.preimage)
  x0 : atWord g.call.result.registers 0 = 0
  size : f.cuts.challenges.length = 42
  canonical : f.cuts.challenges.all (fun w => decide (w.toNat < 2013265921)) = true
  live : 0 < f.cuts.it.length
  small : localSize f ≤ 4095
  last : f.cuts.preimage.length = 64
  returned : ∃ o, reducedEnd f g = some o ∧ Delivery .bridge f o

theorem reduced_tail {f g : Frame} (h : ReducedRead f g) :
    f.tail = f.cuts.preimage := by
  rw [Frame.tail,Frame.tape,h.flat,Option.getD_some,List.length_append,h.last,
    Nat.add_sub_cancel,List.drop_left]

/-- Failed authentication is separate from local arithmetic or read
failures. One cannot manufacture an occurrence from a matching digest. -/
def Bound (a : Book) (d j : Nat) : Prop :=
  Here a d ∧ Here a (d+1) ∧
  DispatchExit.joined (a.frame (d+1)).call (a.frame d).call = true ∧
  (a.frame d).params = target (j+1) ∧ (a.frame (d+1)).params = target j

def Raw (a : Book) (d : Nat) : Nat → Prop
  | 0 => ReducedRead (a.frame d) (a.frame (d+1)) ∧ Middle a d
  | _+1 => ∃ tr, FullRead (a.frame d) tr

/-- Evidence which is *derived* for the local relation of an inner
Unified invocation. Includes the exact component walks, their counts and
the setup consumed by every callback, for either stream representation. -/
def Walked (f g : Frame) (l : Layer) : Prop :=
  ∃ (tr : Report) (s : CompleteSlice), ∃ us bs,
    FullRead f tr ∧
    RetainedEpilogue.Counted.Partition cache iterations s us bs ∧
    tr.events = s.events ∧ f.head = s.h ∧ f.tail = s.xs ∧
    g.out = child s.h ∧ l = layer V33.Pinned.digest s.h s.b ∧
    (charges l).sum = us.length + bs.length ∧
    ∀ enc, (∀ x ∈ us, V33.Pinned.Anchors.setupSlice 2 enc x.events = g.call.result.caps) ∧
      (∀ y ∈ bs, V33.Pinned.Anchors.setupSlice 0 enc y.events =
        V33.Pinned.Anchors.registeredCap .delegation)

theorem full_read {f g : Frame} {tr : Report}
    (join : DispatchExit.joined g.call f.call = true)
    (caps : g.call.result.caps.length = 128)
    (h : FullRead f tr) :
    ∃ s : CompleteSlice,
      RetainedEpilogue.Matched cache (RetainedEpilogue.Counted.components iterations) s ∧
      RetainedEpilogue.FinalImage.full ReturnBridge.outer V33.Pinned.digest
        s.h s.b s.xs = some f.out ∧
      f.head = s.h ∧ f.tail = s.xs ∧ g.out = child s.h ∧
      Walked f g (layer V33.Pinned.digest s.h s.b) := by
  obtain ⟨walk,input⟩ := NC4.Sidecar.run_sound h.run
  unfold ReturnBridge.guarded RetainedEpilogue.FinalImage.exactTerminal at walk
  obtain ⟨s,ok,es,done⟩ := RetainedEpilogue.FinalImage.plan_iff.mp walk
  obtain ⟨us,bs,part⟩ := RetainedEpilogue.Counted.partition (v := iterations) ok
  rw [h.consumed,List.append_nil,part.source es true] at input
  have head : f.head = s.h := by
    rw [Frame.head,input,List.append_assoc,List.append_assoc,List.append_assoc,
      List.take_left' ok.headlen]
  have tail : f.tail = s.xs := by
    rw [Frame.tail,input,RetainedEpilogue.Slice.last,← List.append_assoc,
      List.length_append,ok.tailLen,Nat.add_sub_cancel,List.drop_left]
  obtain ⟨childEq,_⟩ := parameters (f := f) (g := g) join caps h.bytes
  rw [head] at childEq
  have same := delivered h.returned
  rw [← same] at done
  refine ⟨s,ok,done,head,tail,childEq,tr,s,us,bs,h,part,es,head,tail,childEq,rfl,?_,?_⟩
  · rw [part.machineCount,part.blakeCount]
    simp [charges,layer]
  · intro enc
    obtain ⟨m,b⟩ := V33.Pinned.Anchors.for_each
      (v := RetainedEpilogue.Unified.Statement.fixed) part enc
    have headCap : s.h.take 128 = g.call.result.caps := by
      rw [← head,Frame.head,List.take_take,Nat.min_eq_left (by decide : 128 ≤ 271)]
      exact (joined_bank join caps h.bytes).2.1
    exact ⟨fun x hx => (m x hx).trans headCap,b⟩

/-! Bind the interpretation to checked data from this book. There is
no oracle for the verified relation of a recursive layer. In particular
a successful outer walk cannot be used as an application check. -/

def Tested (a : Book) (d : Nat) (l : Layer) : Nat → Prop
  | 0 => ReducedRead (a.frame d) (a.frame (d+1)) ∧
    (a.frame d).tail = (a.frame d).cuts.preimage ∧
    l = reducedLayer (a.frame d) (a.frame (d+1)) ∧
    (a.frame (d+1)).call.result.caps.length = 512 ∧ Middle a d
  | _+1 => Walked (a.frame d) (a.frame (d+1)) l

def Local (a : Book) (tr : Report) (s : Stage) (l : Layer)
    (ch : Option Receipt) (z : Digest) : Prop :=
  (s = .app ∧ ch = none ∧ a.appCheck l z) ∨
  (∃ r n, RetainedEpilogue.coreProfile tr.answer r n ∧
    (RetainedEpilogue.observed cache (RetainedEpilogue.Counted.components iterations)
      V33.Pinned.imageHash V33.Pinned.digest tr.events (r-1)).verified s l ch z) ∨
  ∃ d j n, Bound a d j ∧
    NC1.decode (a.frame d).out.wire = some (state j,n) ∧
    s = (prior j).next ∧ l.program = identity j ∧
    ch = some (a.frame (d+1)).out ∧ z = (a.frame (d+1)).out.statement ∧
    Tested a d l j

def checker (a : Book) (tr : Report) : Checks :=
  ⟨V33.Pinned.imageHash,Local a tr⟩

theorem base_only {a : Book} {tr : Report} {l : Layer} {z : Digest} :
    Local a tr .app l none z ↔ a.appCheck l z := by
  constructor
  · rintro (h | ⟨_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,_,_,e,_⟩)
    · exact h.2.2
    · cases e
    · cases e
  · exact fun h => .inl ⟨rfl,rfl,h⟩

def row (a : Book) (d : Nat) : Entry Nat :=
  let f := a.frame d
  let g := a.frame (d+1)
  match NC1.decode f.out.wire with
  | none => .absent
  | some (s,n) =>
    if s.word = 0 then a.base d else
    match NC1.decode g.out.wire with
    | none => .absent
    | some (_,k) =>
      .parent (d+2) (prior (number s)) (binsFor f g (number s) (n-k))
        (image f.tail) (n-k) n

/-- Install the extractor at the input of the experiment. The theorem
for a supplied trial below requires agreement, with disagreement retained
as a separate residual. No acceptance or ideal table is changed here. -/
def projection (a : Book) (t : Trial Nat) : Projection Nat where
  receipt := fun
    | 0 => t.record.answer
    | d+1 => (a.frame d).out
  admitted := fun
    | 0 => a.rootOrigin
    | d+1 => Here a d
  entry := fun
    | 0 => OpeningMass.terminalRow t 1
    | d+1 => row a d

def install (a : Book) (t : Trial Nat) : Trial Nat :=
  {t with projected := projection a t, root := 0, localCheck := Local a t.record}

theorem install_idem (a : Book) (t : Trial Nat) :
    install a (install a t) = install a t := rfl

theorem admission_unchanged (v : Release) (a : Book) (t : Trial Nat) :
    accepted v (install a t) ↔ accepted v t := Iff.rfl

variable {a : Book} {t : Trial Nat} {d j n : Nat} {valid : Digest → Prop}

theorem row_eq {k : Nat} {r : NC1.Regs}
    (here : NC1.decode (a.frame d).out.wire = some (state j,n))
    (next : NC1.decode (a.frame (d+1)).out.wire = some (r,k)) :
    row a d = .parent (d+2) (prior j)
      (binsFor (a.frame d) (a.frame (d+1)) j (n-k))
      (image (a.frame d).tail) (n-k) n := by
  have nz : (state j).word ≠ 0 := by
    cases j with
    | zero => decide
    | succ j =>
      rw [state_next]
      exact (by decide : (3 : Nat) ≠ 0)
  simp only [row,here,nz,ite_false,next,number_state]

/-- All data for one occurrence come from its own chronological neighbor.
No projected read, Link, Opens, Below or child verifier success is input. -/
theorem inner_link (tr : Report)
    (bind : Bound a d j)
    (dec : NC1.decode (a.frame d).out.wire = some (state j,n))
    (src : Raw a d j) :
    ∃ k, NC1.decode (a.frame (d+1)).out.wire = some ((prior j).state,k) ∧
      k < n ∧
      Link (checker a tr) (a.frame d).out (a.frame (d+1)).out (prior j)
        (binsFor (a.frame d) (a.frame (d+1)) j (n-k))
        (image (a.frame d).tail) (n-k) n := by
  let f := a.frame d
  let g := a.frame (d+1)
  have reg : V33.Pinned.digest g.params = identity j :=
    (congrArg V33.Pinned.digest bind.2.2.2.2).trans (target_id j)
  cases j with
  | zero =>
    obtain ⟨read,body⟩ := src
    have cap : g.call.result.caps.length = 512 :=
      cap_width (f := g) (j := 0) bind.2.2.2.2
    obtain ⟨o,done,ret⟩ := read.returned
    have out := delivered ret
    rw [← out] at done
    have seen : (checker a tr).verified .unrolled (reducedLayer f g)
        (some g.out) g.out.statement :=
      Or.inr (Or.inr ⟨d,0,n,bind,dec,rfl,reg,rfl,rfl,read,reduced_tail read,rfl,cap,body⟩)
    have link := reduced_link (c := checker a tr) (f := f) (g := g)
      rfl read.live read.small done dec seen
    obtain ⟨_,k,kd,lt⟩ := link.descend
    have sum := (NC1.inherit_spec link.meter kd link.inherited).2.1
    change n = k + localSize f at sum
    refine ⟨k,kd,lt,?_⟩
    rw [show n - k = localSize f by omega]
    exact link
  | succ r =>
    obtain ⟨w,read⟩ := src
    have cap : g.call.result.caps.length = 128 :=
      cap_width (f := g) (j := r+1) bind.2.2.2.2
    have join := bind.2.2.1
    obtain ⟨s,ok,done,head,tail,inner,walked⟩ :=
      full_read (f := f) (g := g) join cap read
    have id : (layer V33.Pinned.digest s.h s.b).program = identity (r+1) := by
      change RetainedEpilogue.program V33.Pinned.digest s.h = _
      rw [← head]
      exact (parameters (f := f) (g := g) join cap read.bytes).2.trans reg
    have seen : (checker a tr).verified (prior (r+1)).next
        (layer V33.Pinned.digest s.h s.b) (some g.out) g.out.statement :=
      Or.inr (Or.inr ⟨d,r+1,n,bind,dec,rfl,id,rfl,rfl,walked⟩)
    rw [inner] at seen
    have finalRead : RetainedEpilogue.FinalImage.full (checker a tr)
        V33.Pinned.digest s.h s.b s.xs = some f.out := done
    have link := unified_link (c := checker a tr) (r := r) ok finalRead dec seen
    obtain ⟨_,k,kd,lt⟩ := link.descend
    have sum := (NC1.inherit_spec link.meter kd link.inherited).2.1
    have amount := ((NC1.scan_spec _ (by decide : 0 ≤ 4095)).mp link.meter).1
    have cost : n-k = unified s.h + s.b.toNat := by omega
    have word : n-k-unified s.h = s.b.toNat := by omega
    refine ⟨k,?_⟩
    change NC1.decode g.out.wire = some ((prior (r+1)).state,k) ∧ k < n ∧
      Link (checker a tr) f.out g.out (prior (r+1))
        (layer V33.Pinned.digest f.head (BitVec.ofNat 32 (n-k-unified f.head)))
        (image f.tail) (n-k) n
    rw [inner,head,tail,word,cost]
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ⟨kd,lt,link⟩

/-! Start at the supplied receipt. No admission or output for a looked-up
target is postulated. The first CPU exit must occur in the checked bank. -/

structure Top (a : Book) (t : Trial Nat) : Prop where
  first : Here a 0
  programWords : (a.frame 0).params = V33.Pinned.Unified.words
  saved : bytesOf ((OpeningMass.header t).take 227) =
    bytesOf ((a.frame 0).call.result.caps ++ (a.frame 0).call.result.registers)

theorem first_bank (h : Top a t) :
    (a.frame 0).out = child (OpeningMass.header t) := by
  have eq := congrArg wordsOf h.saved
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at eq
  have regs := congrArg (List.drop 128) eq
  have cap : (a.frame 0).call.result.caps.length = 128 :=
    cap_width (f := a.frame 0) (j := 2) h.programWords
  rw [List.drop_take,List.drop_left' cap] at regs
  rw [← bank]
  exact congrArg exit regs.symm

theorem top_binding (ok : OpeningMass.Ground (ReleaseReadback.model valid) (install a t))
    (top : Top a t) : OpeningMass.TerminalBinding (install a t) 1 := by
  refine ⟨top.first,first_bank (t := t) top,rfl,?_⟩
  have checked : Boundary.checked cache
      (RetainedEpilogue.terminal (RetainedEpilogue.Counted.components iterations)
        ReturnBridge.outer V33.Pinned.digest)
      V33.Guest.keccak t.wire
      (Boundary.typed (t.index (V33.Guest.keccak
        (Boundary.payload (ReleaseReadback.model valid).id t.claim)))) t.record := ok.1.2
  obtain ⟨s,r,n,k,matched,es,ret,core,kd,total,_,_,link⟩ :=
    RetainedEpilogue.Root.observedLink checked
  have head : OpeningMass.header t = s.h := by
    rw [OpeningMass.header,ret,List.append_assoc,List.take_left' matched.headlen]
  have word : n-k-unified s.h = s.b.toNat := by omega
  change OpeningMass.Interpreted (install a t) (OpeningMass.terminalRow t 1)
  unfold OpeningMass.terminalRow
  rw [head,core.2,kd]
  simp only [word,BitVec.ofNat_toNat,BitVec.setWidth_eq,OpeningMass.Interpreted]
  change Local a t.record (prev (r-1)).next (layer V33.Pinned.digest s.h s.b)
    (some (child (OpeningMass.header t))) t.record.answer.statement
  rw [head]
  exact Or.inr (Or.inl ⟨r,n,core,link.verified⟩)

/-- A path segment where the two executable cases may be freely
interleaved with other *observations*. The role at d is forced by the
terminal NC1 counter. No obligation is imposed at or after stop. -/
def Backed (a : Book) (r stop : Nat) : Prop :=
  ∀ d, d < stop → Bound a d (r-d)

def ReadPrefix (a : Book) (r stop : Nat) : Prop :=
  ∀ d, d < stop → Raw a d (r-d)

def Unauthenticated (a : Book) (t : Trial Nat) (r stop : Nat) : Prop :=
  t ≠ install a t ∨ ¬ Top a t ∨ ¬ Backed a r stop

/-- Use the original NC1 total and a checked prefix of any length up to
the bridge guest. At stop = r+1 the next invocation checks the application.
Nothing here assumes it has an opening. -/
theorem prefix_path {r N stop : Nat}
    (ok : OpeningMass.Ground (ReleaseReadback.model valid) (install a t))
    (top : Top a t) (core : RetainedEpilogue.coreProfile t.record.answer r N)
    (limit : stop ≤ r+1) (auth : Backed a r stop) (read : ReadPrefix a r stop) :
    Below (checker a t.record) (projection a t) 0 (stop+1) (stop+1) ∧
    ∃ k, NC1.decode (a.frame stop).out.wire =
      some ((if stop ≤ r then state (r-stop) else NC1.start),k) := by
  induction stop with
  | zero =>
    obtain ⟨path,r',m,k,other,kd,_⟩ := OpeningMass.terminal_next ok (top_binding ok top)
    have eq : (⟨0,r',0,3⟩ : NC1.Regs) = ⟨0,r,0,3⟩ :=
      (Prod.mk.inj (Option.some.inj (other.2.symm.trans core.2))).1
    have same : r' = r := congrArg NC1.Regs.unified eq
    subst r'
    have index : state r = ⟨0,r-1,0,3⟩ := by
      have pos := core.1
      cases r with
      | zero => omega
      | succ r => exact state_next r
    refine ⟨path,k,?_⟩
    rw [ite_eq_left (Nat.zero_le _),Nat.sub_zero,index]
    exact kd
  | succ d ih =>
    have upto : d ≤ r := by omega
    obtain ⟨path,n,dec⟩ := ih (by omega)
      (fun i hi => auth i (by omega)) (fun i hi => read i (by omega))
    rw [ite_eq_left upto] at dec
    obtain ⟨k,kd,_,link⟩ := inner_link t.record (auth d (by omega)) dec (read d (by omega))
    have entry : (projection a t).entry (d+1) = _ := row_eq dec kd
    have admitted : (projection a t).admitted (d+2) := (auth d (by omega)).2.1
    refine ⟨.step path entry link admitted,k,?_⟩
    by_cases more : d+1 ≤ r
    · rw [ite_eq_left more]
      have stateEq : (prior (r-d)).state = state (r-(d+1)) := by
        rw [show r-d = (r-(d+1))+1 by omega,inherited_state]
      rw [stateEq] at kd
      exact kd
    · rw [ite_eq_right more]
      rw [show r-d = 0 by omega] at kd
      exact kd

/-- Pointwise use in the existing OpeningMass experiment. A failed
provenance check stays outside this implication. A present but invalid
read still has to be accounted for separately. The equality in the last
line prices every expanded component once, including equal programs. -/
theorem extract {r N stop : Nat}
    (ok : OpeningMass.Ground (ReleaseReadback.model valid) t)
    (core : RetainedEpilogue.coreProfile t.record.answer r N)
    (limit : stop ≤ r+1) (auth : ¬ Unauthenticated a t r stop)
    (read : ReadPrefix a r stop) :
    Below (checks (ReleaseReadback.model valid) t) t.projected t.root (stop+1) (stop+1) ∧
    (∀ i : Fin 10, i.val ≤ stop →
      OpeningMass.Pass (ReleaseReadback.model valid) t (OpeningMass.readback t) i) ∧
    ∃ k, NC1.decode (t.projected.receipt (stop+1)).wire =
        some ((if stop ≤ r then state (r-stop) else NC1.start),k) ∧
      0 < k ∧ stop+1 < NC1.depth ⟨0,r,0,3⟩ ∧ NC1.depth ⟨0,r,0,3⟩ ≤ 10 ∧ N ≤ 4095 ∧
      N = k + (components (layers t.projected (stop+1) t.root)).length := by
  have eq : t = install a t := Classical.byContradiction fun bad => auth (.inl bad)
  have top : Top a t := Classical.byContradiction fun bad => auth (.inr (.inl bad))
  have backed : Backed a r stop :=
    Classical.byContradiction fun bad => auth (.inr (.inr bad))
  have good : OpeningMass.Ground (ReleaseReadback.model valid) (install a t) :=
    Eq.mp (congrArg (OpeningMass.Ground (ReleaseReadback.model valid)) eq) ok
  obtain ⟨path,k,kd⟩ := prefix_path good top core limit backed read
  rw [eq]
  refine ⟨path,?_,k,kd,?_⟩
  · intro i hi
    have earlier : ∀ l, l ≤ stop →
        Below (checker a t.record) (projection a t) 0 (l+1) (l+1) := by
      intro l le
      exact (prefix_path (stop := l) good top core (by omega)
        (fun d hd => backed d (by omega)) (fun d hd => read d (by omega))).1
    have peel {c : Checks} {p : Projection Nat} {x y m : Nat}
        (q : Below c p x (m+1) y) : ∃ z, Below c p x m z ∧ Opens c p z := by
      cases q with
      | step pathHere rd link adm => exact ⟨_,pathHere,.parent rd link adm⟩
    obtain ⟨z,atZ,opens⟩ := peel (earlier i.val hi)
    exact OpeningMass.readback_pass (v := ReleaseReadback.model valid)
      (u := install a t) (i := i) (x := z) atZ opens
  · obtain ⟨_,m,current,_,cost,pos,lt,cap,high⟩ :=
      OpeningMass.balance (top := ⟨0,r,0,3⟩) (N := N) path core.2
    have same : m = k := (Prod.mk.inj (Option.some.inj (current.symm.trans kd))).2
    rw [same] at pos cost
    exact ⟨pos,lt,cap,high,cost⟩

/-! Read the adjacency information from the CPU log in its original
order. Index zero of a book is the last recursive CPU job, not the first
job in the forward dispatch list. -/

structure Dispatch (a : Book) (r stop : Nat) where
  log : List DispatchExit.Entry
  last : Nat
  enough : stop ≤ last
  audit : DispatchExit.audit log = true
  atCall : ∀ d, d ≤ stop → log[last-d]? = some (a.frame d).call
  origin : ∀ d, d ≤ stop → a.issued d (a.frame d).call (a.frame d).entry
  targets : ∀ d, d ≤ stop → (a.frame d).params = target (r+1-d)

theorem dispatch_bound {r stop : Nat} (h : Dispatch a r stop)
    (first : Here a 0) (limit : stop ≤ r+1) : Backed a r stop := by
  have joined (d : Nat) (lt : d < stop) :
      DispatchExit.joined (a.frame (d+1)).call (a.frame d).call = true ∧
      (a.frame (d+1)).call.result.registers.length = 99 := by
    have enough := h.enough
    have right := h.atCall d lt.le
    rw [show h.last-d = h.last-(d+1)+1 by omega] at right
    have ok := DispatchExit.adjacent h.audit (h.atCall (d+1) lt) right
    obtain ⟨ws,next⟩ := ok
    exact ⟨(DispatchExit.joined_iff _ _).mpr ⟨ws,next⟩,next.2.2.1⟩
  have present (d : Nat) (le : d ≤ stop) : Here a d := by
    cases d with
    | zero => exact first
    | succ d => exact ⟨h.origin _ le,(joined d le).2⟩
  intro d lt
  refine ⟨present d lt.le,present _ lt,(joined d lt).1,?_,?_⟩
  · rw [h.targets d lt.le,show r+1-d = (r-d)+1 by omega]
  · rw [h.targets (d+1) lt,show r+1-(d+1) = r-d by omega]

/-- Direct specialization at the existing fixed-input boundary.
Only the proof projection, occurrence key and interpretation are filled
in. Program selection, wire, output, reader, counters and index are fixed. -/
def attach {W : Type} (a : Book) (v : Release) (i : FixedInputs.Selection W)
    (p : FixedInputs.ProofData Nat) : FixedInputs.ProofData Nat :=
  let t := NativeReceiptBudget.Machine.trial v (FixedInputs.install i p)
  ⟨p.wire,projection a t,0,Local a t.record⟩

theorem attached {W : Type} (a : Book) (v : Release) (i : FixedInputs.Selection W)
    (p : FixedInputs.ProofData Nat) :
    NativeReceiptBudget.Machine.trial v (FixedInputs.install i (attach a v i p)) =
    install a (NativeReceiptBudget.Machine.trial v (FixedInputs.install i p)) := rfl

/-- The observed positive round count is recovered directly from the
original terminal answer. No independent choice of chain length is needed. -/
theorem terminal_rank {v : Release} (ok : accepted v t) :
    ∃ N, RetainedEpilogue.coreProfile t.record.answer t.record.answer.wire.unified N := by
  obtain ⟨r,N,pos,dec⟩ := ok.2.2.1
  have wire := ((NC1.decode_spec ..).mp dec).1
  have same : t.record.answer.wire.unified = r := congrArg NC1.Regs.unified wire
  rw [same]
  exact ⟨N,pos,dec⟩

/-- The fully modeled part in isolation. Only Unified inputs are
replayed here. Even the last such input proves a bridge program using
the zero-round transition. No unrolled component or memory fact is used. -/
theorem through_bridge
    (ok : OpeningMass.Ground (ReleaseReadback.model valid) (install a t))
    (top : Top a t)
    (dispatch : Dispatch a t.record.answer.wire.unified t.record.answer.wire.unified)
    (inputs : ∀ d, d < t.record.answer.wire.unified → ∃ tr, FullRead (a.frame d) tr) :
    let u := install a t
    let r := t.record.answer.wire.unified
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root (r+1) (r+1) ∧
    (∀ i : Fin 10, i.val ≤ r →
      OpeningMass.Pass (ReleaseReadback.model valid) u (OpeningMass.readback u) i) ∧
    ∃ N k, RetainedEpilogue.coreProfile u.record.answer r N ∧
      NC1.decode (u.projected.receipt (r+1)).wire = some (Stage.unrolled.state,k) ∧
      0 < k ∧ N ≤ 4095 ∧
      N = k + (components (layers u.projected (r+1) u.root)).length := by
  intro u r
  have orig : accepted (ReleaseReadback.model valid) t := ok.1
  obtain ⟨N,core⟩ := terminal_rank orig
  have auth : ¬ Unauthenticated a u r r := by
    rintro (bad|bad|bad)
    · exact bad (install_idem a t).symm
    · exact bad ⟨top.first,top.programWords,top.saved⟩
    · exact bad (dispatch_bound dispatch top.first (Nat.le_succ _))
  have reads : ReadPrefix a r r := by
    intro d lt
    rw [show r-d = (r-d-1)+1 by omega]
    exact inputs d lt
  obtain ⟨path,passes,k,kd,pos,_,_,cap,cost⟩ :=
    extract (a := a) (t := u) (r := r) (stop := r) ok core (Nat.le_succ _) auth reads
  rw [ite_eq_left (Nat.le_refl r),Nat.sub_self] at kd
  exact ⟨path,passes,N,k,core,kd,pos,cap,cost⟩

/-- Full nonterminal prefix. The application is reached with the exact
remaining charge. Its own verification and execution are left open.
In particular this theorem uses no field of a.base or a.appCheck. -/
theorem through_unrolled
    (ok : OpeningMass.Ground (ReleaseReadback.model valid) (install a t))
    (top : Top a t)
    (dispatch : Dispatch a t.record.answer.wire.unified (t.record.answer.wire.unified+1))
    (reads : ReadPrefix a t.record.answer.wire.unified (t.record.answer.wire.unified+1)) :
    let u := install a t
    let r := t.record.answer.wire.unified
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root (r+2) (r+2) ∧
    (∀ i : Fin 10, i.val < r+2 →
      OpeningMass.Pass (ReleaseReadback.model valid) u (OpeningMass.readback u) i) ∧
    ∃ N k, RetainedEpilogue.coreProfile u.record.answer r N ∧
      NC1.decode (u.projected.receipt (r+2)).wire = some (NC1.start,k) ∧
      0 < k ∧ r+3 ≤ 10 ∧ N ≤ 4095 ∧
      N = k + (components (layers u.projected (r+2) u.root)).length := by
  intro u r
  have orig : accepted (ReleaseReadback.model valid) t := ok.1
  obtain ⟨N,core⟩ := terminal_rank orig
  have backed : Backed a r (r+1) := dispatch_bound dispatch top.first le_rfl
  have auth : ¬ Unauthenticated a u r (r+1) := by
    rintro (bad|bad|bad)
    · exact bad (install_idem a t).symm
    · exact bad ⟨top.first,top.programWords,top.saved⟩
    · exact bad backed
  obtain ⟨path,passes,k,kd,pos,_,depth,cap,cost⟩ :=
    extract (a := a) (t := u) (r := r) (stop := r+1) ok core le_rfl auth reads
  rw [ite_eq_right (Nat.not_succ_le_self r)] at kd
  have size : NC1.depth ⟨0,r,0,3⟩ = r+3 := by
    simp [NC1.depth,NC1.bits]
    omega
  rw [size] at depth
  exact ⟨path,fun i hi => passes i (by omega),N,k,core,kd,pos,depth,cap,cost⟩

#print axioms bank
#print axioms joined_bank
#print axioms joined_child
#print axioms group_counts
#print axioms delivered
#print axioms state_next
#print axioms inherited_state
#print axioms number_state
#print axioms reduced_layout
#print axioms bridge_origin
#print axioms bridge_write
#print axioms bridge_link
#print axioms unified_link
#print axioms target_id
#print axioms target_width
#print axioms cap_width
#print axioms parameters
#print axioms unrolled_origin
#print axioms reduced_link
#print axioms reduced_tail
#print axioms full_read
#print axioms base_only
#print axioms install_idem
#print axioms admission_unchanged
#print axioms row_eq
#print axioms inner_link
#print axioms first_bank
#print axioms top_binding
#print axioms prefix_path
#print axioms extract
#print axioms dispatch_bound
#print axioms attached
#print axioms terminal_rank
#print axioms through_bridge
#print axioms through_unrolled

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningTrace
