import NativeWorkProbePacket
import NativeWorkWorkerProgress

/-!
FF09 CPU finalizer and standalone verification, cf8e626 plus the two R4
interfaces. Join Event::Verification to Observation::Digest by event id
before packing the row. Neither a start id nor an event id is on this wire.

A faithful pre-assertion digest can fail the work test. The verifier view
always has probe depth. For a passing finalizer the worker can instead use
one full projection, deterministically expanding that very digest. This
projection is a value model. Evidence of an actual subsequent draw, the
choice of the published winner and event order belong to the caller.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FinalizeRead
open HashRead WorkView RetainedEpilogue.Unified
open ProbePacket (Launch Packet)
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf bytes_words words_bytes)
open NativeSampler.DrawLayout (consume buffer)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

structure Row where
  seed : Block
  lo : Word
  hi : Word
  bits : Word
  output : Block

def Row.words (r : Row) : Words :=
  List.ofFn r.seed ++ r.lo :: r.hi :: r.bits :: List.ofFn r.output

def Row.bytes (r : Row) := bytesOf r.words

private def eight (ws : Words) : Option Block :=
  if h : ws.length = 8 then some (fun i => ws[i.val]'(by rw [h]; exact i.isLt)) else none

private theorem eight_iff (ws : Words) (b : Block) :
    eight ws = some b ↔ ws = List.ofFn b := by
  constructor
  · intro ok
    unfold eight at ok
    split at ok
    · rename_i len
      rw [← Option.some.inj ok]
      apply List.ext_getElem
      · rw [List.length_ofFn,len]
      intro i _ _
      rw [List.getElem_ofFn]
    contradiction
  · rintro rfl
    simp only [eight,List.length_ofFn,dite_true,Option.some.injEq]
    funext i
    rw [List.getElem_ofFn]

def unpack (ws : Words) : Option Row := do
  let seed ← eight (ws.take 8)
  match ws.drop 8 with
  | lo :: hi :: bits :: rest => (eight rest).map (fun d => ⟨seed,lo,hi,bits,d⟩)
  | _ => none

theorem unpack_iff (ws : Words) (r : Row) : unpack ws = some r ↔ ws = r.words := by
  simp only [unpack,Bind.bind,Option.bind_eq_some_iff,eight_iff]
  constructor
  · rintro ⟨seed,front,ok⟩
    split at ok
    · rename_i lo hi bits rest tail
      obtain ⟨d,back,rfl⟩ := Option.map_eq_some_iff.mp ok
      have eq := List.take_append_drop 8 ws
      rw [front,tail,(eight_iff _ _).mp back] at eq
      exact eq.symm
    contradiction
  · rintro rfl
    rw [Row.words,List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn]
    exact ⟨r.seed,rfl,Option.map_eq_some_iff.mpr ⟨r.output,(eight_iff _ _).mpr rfl,rfl⟩⟩

theorem size (r : Row) : r.words.length = 19 ∧ r.bytes.length = 76 := by
  have n : r.words.length = 19 := by simp [Row.words]
  have bytes (ws : Words) : (bytesOf ws).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons x xs ih =>
      change (NC4.Sparse.le x ++ bytesOf xs).length = _
      rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  exact ⟨n,by rw [Row.bytes,bytes,n]⟩

def decode (bs : List Byte) : Option Row :=
  if bs.length = 76 then (wordsOf bs).bind unpack else none

theorem decode_iff (bs : List Byte) (r : Row) : decode bs = some r ↔ bs = r.bytes := by
  rw [decode,Option.ite_none_right_eq_some,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,ws,le,ok⟩
    rw [(unpack_iff _ _).mp ok] at le
    exact (bytes_words le).symm
  · rintro rfl
    exact ⟨(size r).2,r.words,words_bytes _,(unpack_iff _ _).mpr rfl⟩

def Row.nonce (r : Row) := UInt64.ofNatLT (Statement.packedNonce r.lo r.hi)
  (Statement.limbs r.lo r.hi).1

def Row.args (r : Row) (l : Launch) : Args :=
  ⟨l.src,r.seed,r.nonce,r.lo,r.hi,r.bits.toNat⟩

def Row.passed (r : Row) := passes (r.output 0) r.bits.toNat
def Row.verify (r : Row) := Reading.verify r.output r.passed

/-- The reported output is checked even when the assertion will fail.
The expected nonce is external, independent of both limbs in the row. -/
def check (l : Launch) (expected : UInt64) (r : Row) : Bool :=
  decide (r.nonce = expected) && decide (r.bits.toNat = l.bits) &&
  ReadCheck.block r.seed l.seed && ReadCheck.reading (r.args l) r.verify

structure Rechecked (l : Launch) (expected : UInt64) (r : Row) : Prop where
  launch : l.Valid
  nonce : r.nonce = expected
  args : (r.args l).Valid
  verify : Reading.Checked (r.args l) r.verify

variable {l : Launch} {n : UInt64} {r : Row}

theorem check_iff (h : l.Valid) (expected : UInt64) (row : Row) :
    check l expected row = true ↔ Rechecked l expected row := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,ReadCheck.block,List.ofFn_inj,
    ReadCheck.reading_iff]
  obtain ⟨_,low,high⟩ := Statement.limbs row.lo row.hi
  exact ⟨fun ⟨⟨⟨eq,b⟩,s⟩,v⟩ => ⟨h,eq,⟨s.trans h.seed,low.symm,high.symm,b.trans h.width⟩,v⟩,
    fun a => ⟨⟨⟨a.nonce,a.args.width.trans h.width.symm⟩,a.args.seed.trans h.seed.symm⟩,a.verify⟩⟩

/-- For several rechecks of the same launch use decode and check with
the same prepared launch. This single-row wrapper also checks its header. -/
def recheck (l : Launch) (expected : UInt64) (bs : List Byte) : Option Row :=
  if ProbePacket.header l then (decode bs).filter (check l expected) else none

theorem recheck_iff (l : Launch) (n : UInt64) (bs : List Byte) (r : Row) :
    recheck l n bs = some r ↔ bs = r.bytes ∧ Rechecked l n r := by
  rw [recheck,Option.ite_none_right_eq_some,ProbePacket.header_iff,
    Option.filter_eq_some_iff,decode_iff]
  exact ⟨fun ⟨h,eq,v⟩ => ⟨eq,(check_iff h _ _).mp v⟩,
    fun ⟨eq,a⟩ => ⟨a.launch,eq,(check_iff a.launch _ _).mpr a⟩⟩

theorem Rechecked.fields (v : Rechecked l n r) :
    r.seed = l.seed ∧ r.lo.toNat = n.toNat % 2^32 ∧ r.hi.toNat = n.toNat / 2^32 ∧
    r.bits.toNat = l.bits ∧ r.output = (Statement.workSeed l.src.seed r.lo r.hi).get := by
  rw [← v.nonce]
  have out : r.output = (r.args l).root.get := v.verify.1
  rw [(encoding v.args).2.2.2] at out
  exact ⟨v.args.seed.trans v.launch.seed.symm,v.args.low,v.args.high,
    v.args.width.trans v.launch.width.symm,out⟩

theorem Rechecked.request (v : Rechecked l n r) :
    (r.args l).request = (Statement.digest l.src.seed,n.toFin) := by
  rw [← v.nonce]
  exact (encoding v.args).1

theorem Rechecked.native (v : Rechecked l n r) :
    NativeRead (Statement.digest l.src.seed,n.toFin) l.src.isMemory .probe
      (.word (r.output 0).toNat) := by
  have ok := HashRead.native v.args v.verify
  rw [v.request] at ok
  exact ok

theorem Rechecked.verify_eq (v : Rechecked l n r) :
    r.verify = render (r.args l) .verify ∧ r.verify.depth = .probe := by
  have out : r.output = (r.args l).root.get := v.verify.1
  rw [Row.verify,Row.passed,out]
  exact ⟨rfl,rfl⟩

variable {p : Packet} {w i : Nat} {prefixes : List Nat} {ps : List Packet}

/-- Equality of the work lane and the pass result is derived by replay.
This also applies to a second verification of a failed candidate. -/
theorem Rechecked.agreement (v : Rechecked l n r) (probe : ProbePacket.Verified l w i p)
    (hit : p.value = n.toNat) :
    p.lo = r.lo ∧ p.hi = r.hi ∧ p.raw = r.output 0 ∧ p.passed = r.passed := by
  have eq : (p.args l).nonce = (r.args l).nonce :=
    UInt64.toNat_inj.mp (hit.trans (congrArg UInt64.toNat v.nonce.symm))
  have same : (p.args l).request = (r.args l).request := by
    apply Prod.ext
    · rw [(encoding probe.args).1,(encoding v.args).1]; rfl
    · exact congrArg UInt64.toFin eq
  have low := probe.args.low
  have high := probe.args.high
  rw [eq] at low high
  have words := HashRead.verification probe.probe v.verify probe.args v.args same
    (probe.args.width.trans v.args.width.symm)
  exact ⟨BitVec.eq_of_toNat_eq (low.trans v.args.low.symm),
    BitVec.eq_of_toNat_eq (high.trans v.args.high.symm),words.1,words.2.1⟩

/-- Match the reported winner against the actual issued set. The counts
are certified by ProbePacket.audit. A standalone recheck has no such
requirement. No winner is chosen from the order of packet serialization. -/
def finalize (l : Launch) (prefixes : List Nat) (winner : UInt64) (bs : List Byte) :
    Option Row :=
  if NativeWorkSchedule.issued prefixes winner.toNat then
    (recheck l winner bs).filter Row.passed
  else none

structure Winner (l : Launch) (n : UInt64) (r : Row) (p : Packet) (i : Nat) : Prop where
  checked : Rechecked l n r
  issued : ProbePacket.Verified l p.index i p
  nonce : p.value = n.toNat
  passed : p.passed = true

theorem Winner.agreement (win : Winner l n r p i) :
    p.lo = r.lo ∧ p.hi = r.hi ∧ p.raw = r.output 0 ∧ r.passed = true := by
  obtain ⟨lo,hi,word,pass⟩ := win.checked.agreement win.issued win.nonce
  exact ⟨lo,hi,word,pass.symm.trans win.passed⟩

/-- Locate the passing probe by nonce in this checked launch. All
other passing probes remain in the prefix, including discarded ones. -/
theorem finalize_iff (log : ProbePacket.Checked l prefixes ps) (n : UInt64)
    (bs : List Byte) (r : Row) :
    finalize l prefixes n bs = some r ↔ bs = r.bytes ∧
      ∃ pre p post, ps = pre ++ p :: post ∧ Winner l n r p (ProbePacket.ordinal p.index pre) := by
  rw [finalize,Option.ite_none_right_eq_some,NativeWorkSchedule.issued_iff,
    Option.filter_eq_some_iff,recheck_iff]
  constructor
  · rintro ⟨seen,⟨bytes,v⟩,paid⟩
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (log.order.mem_iff.mpr seen)
    obtain ⟨pre,post,cut⟩ := List.mem_iff_append.mp hp
    have probe := (log.packets pre p post cut).1
    have same := (v.agreement probe eq).2.2.2
    exact ⟨bytes,pre,p,post,cut,v,probe,eq,same.trans paid⟩
  · rintro ⟨bytes,pre,p,post,cut,win⟩
    refine ⟨log.order.mem_iff.mp (List.mem_map.mpr ⟨p,?_,win.nonce⟩),
      ⟨bytes,win.checked⟩,win.agreement.2.2.2⟩
    rw [cut]
    exact List.mem_append_right _ (List.mem_cons_self ..)

theorem unique_probe (log : ProbePacket.Checked l prefixes ps)
    {p q : Packet} (hp : p ∈ ps) (hq : q ∈ ps) (same : p.value = q.value) : p = q := by
  have distinct := log.order.nodup_iff.mpr (NativeWorkSchedule.candidates_nodup prefixes)
  exact (List.inj_on_of_nodup_map distinct) hp hq same

/-- Local check when the extractor supplies a specific packet and its
worker ordinal. The same launch header is checked once. Winner.agreement
derives the work word equality from the two independent replays. -/
def pair (l : Launch) (n : UInt64) (w i : Nat) (packet bs : List Byte) :
    Option (Packet × Row) := do
  let p ← ProbePacket.checkAt l w i packet
  if p.value = n.toNat ∧ p.passed = true then
    ((decode bs).filter (check l n)).map fun r => (p,r)
  else none

theorem pair_iff (l : Launch) (n : UInt64) (w i : Nat) (packet bs : List Byte)
    (p : Packet) (r : Row) :
    pair l n w i packet bs = some (p,r) ↔
      packet = p.bytes ∧ bs = r.bytes ∧ p.index = w ∧ Winner l n r p i := by
  simp only [pair,Bind.bind,Option.bind_eq_some_iff,ProbePacket.checkAt_iff,
    Option.ite_none_right_eq_some,Option.map_eq_some_iff,Option.filter_eq_some_iff,
    decode_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨q,⟨h,pack,verified⟩,⟨nonce,pass⟩,row,⟨data,ok⟩,rfl,rfl⟩
    obtain rfl := verified.worker
    exact ⟨pack,data,rfl,(check_iff h _ _).mp ok,verified,nonce,pass⟩
  · rintro ⟨pack,data,rfl,win⟩
    exact ⟨p,⟨win.checked.launch,pack,win.issued⟩,⟨win.nonce,win.passed⟩,
      r,⟨data,(check_iff win.checked.launch _ _).mpr win.checked⟩,rfl,rfl⟩

/-- End-to-end check on the two raw byte strings. Use finalize_iff
instead when the same probe log already has a checked certificate. -/
def audit (l : Launch) (prefixes : List Nat) (packets : List Byte)
    (n : UInt64) (bs : List Byte) : Option Row :=
  if ProbePacket.audit l prefixes packets then finalize l prefixes n bs else none

theorem audit_iff (l : Launch) (prefixes : List Nat) (packets : List Byte)
    (n : UInt64) (bs : List Byte) (r : Row) :
    audit l prefixes packets n bs = some r ↔
    bs = r.bytes ∧ ∃ pre p post,
      packets = ProbePacket.wire (pre ++ p :: post) ∧
      ProbePacket.Checked l prefixes (pre ++ p :: post) ∧
      Winner l n r p (ProbePacket.ordinal p.index pre) := by
  rw [audit,Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨probes,fin⟩
    obtain ⟨qs,data,log⟩ := ProbePacket.audit_sound probes
    obtain ⟨bytes,pre,p,post,rfl,win⟩ := (finalize_iff log n bs r).mp fin
    exact ⟨bytes,pre,p,post,data,log,win⟩
  · rintro ⟨bytes,pre,p,post,rfl,log,win⟩
    exact ⟨(ProbePacket.audit_iff _ _ _).mpr log,
      (finalize_iff log _ _ _).mpr ⟨bytes,pre,p,post,rfl,win⟩⟩

/-- Restore precisely eight lanes of the recorded post-hash state. -/
def Row.post (r : Row) : Seed := ⟨(List.ofFn r.output).toArray⟩

theorem post_words (r : Row) : r.post.get = r.output := by
  funext j
  simp only [Row.post,Seed.get,List.getElem?_toArray,List.getElem?_ofFn,
    dite_eq_left j.isLt,Option.getD_some]

def Row.blocks (r : Row) (k : Nat) : Fin (k+1) → Block :=
  fun j => (Statement.advance r.post j.val).get

/-- Rehash only the preceding eight words after block zero. -/
private theorem links (v : Rechecked l n r) (k : Nat) : Chain (r.args l) (r.blocks k) := by
  refine ⟨(post_words r).trans v.verify.1,fun j => ?_⟩
  rw [Row.blocks,Fin.val_succ,Statement.step]
  rfl

/-- This is a choice of view for one call, never a second event. A
standalone caller can always keep Row.verify, even on a pass. -/
def Row.project (r : Row) (l : Launch) : Reading :=
  if r.passed then
    if l.src.isMemory then .memory (r.blocks 5) else .lookup (r.blocks 1)
  else r.verify

theorem Rechecked.projection (v : Rechecked l n r) :
    Reading.Checked (r.args l) (r.project l) ∧
    (r.project l).depth = (if r.passed then Read.full else Read.probe) ∧
    first (r.project l).view = (r.output 0).toNat := by
  have firstBlock (k : Nat) : r.blocks k 0 = r.output := post_words r
  cases pass : r.passed with
  | false =>
    rw [Row.project,ite_eq_right (by simp [pass])]
    exact ⟨v.verify,rfl,rfl⟩
  | true =>
    rw [Row.project,ite_eq_left pass]
    cases tag : l.src.isMemory with
    | false =>
      exact ⟨⟨tag,links v 1⟩,rfl,congrArg (fun b : Block => (b 0).toNat) (firstBlock 1)⟩
    | true =>
      exact ⟨⟨tag,links v 5⟩,rfl,congrArg (fun b : Block => (b 0).toNat) (firstBlock 5)⟩

theorem Rechecked.full (v : Rechecked l n r) (pass : r.passed = true) :
    r.project l = render (r.args l) .full ∧
    NativeRead (Statement.digest l.src.seed,n.toFin) l.src.isMemory .full (r.project l).view := by
  have drawn (k : Nat) : r.blocks k = draw (r.args l) k := by
    funext j
    rw [chain_words v.args (links v k) j,draw,(encoding v.args).2.2.2]
  have rd := HashRead.native v.args v.projection.1
  rw [v.request,v.projection.2.1,ite_eq_left pass] at rd
  refine ⟨?_,rd⟩
  rw [Row.project,ite_eq_left pass,drawn,drawn]
  rfl

/-- The raw prefix excludes work and padding. The last digest is retained
whole. This also keeps the three or five spare lanes out of challenges. -/
structure Sample where
  padded : Words
  raw : Words
  last : Block

def Sample.reduced (a : Sample) : Words := a.raw.map reduceRaw

private def expand (s : Seed) (blocks length : Nat) : Sample :=
  let x := Gkr.draw Blake.hashes s blocks
  ⟨x.1,(x.1.drop 1).take length,x.2.get⟩

def Row.sample? (r : Row) (l : Launch) : Option Sample :=
  if r.passed then
    some (if l.src.isMemory then expand r.post 6 42 else expand r.post 2 12)
  else none

theorem rejected (v : Rechecked l n r) (fail : r.passed = false) :
    Reading.Checked (r.args l) r.verify ∧ r.project l = r.verify ∧
    (r.project l).depth = .probe ∧ r.sample? l = none ∧
    ∀ prefixes bs, finalize l prefixes n bs ≠ some r := by
  refine ⟨v.verify,?_,?_,?_,?_⟩
  · simp only [Row.project,fail,Bool.false_eq_true,ite_false]
  · rw [v.projection.2.1,fail]; rfl
  · simp only [Row.sample?,fail,Bool.false_eq_true,ite_false]
  · intro counts bs ok
    rw [finalize,Option.ite_none_right_eq_some,Option.filter_eq_some_iff] at ok
    exact Bool.false_ne_true (fail.symm.trans ok.2.2)

variable {J K : Type}

/-- A rejected or non-winning recheck is recorded at its own key. -/
theorem Rechecked.toMatches (v : Rechecked l n r) (s : Scenario J K) (j : J)
    (discarded : Bool) (req : s.req j = (Statement.digest l.src.seed,n.toFin))
    (slot : (s.test j).slot = some l.src.slot) :
    Matches s ⟨j,r.args l,r.verify,discarded⟩ :=
  ⟨v.args,v.verify,req.trans v.request.symm,slot⟩

/-- A caller expecting a work-only recheck can retain this occurrence
in its history regardless of the assertion result. -/
theorem Rechecked.record (v : Rechecked l n r) {s : Scenario J K} {j : J}
    {h : Seen J} (prior : authentic s h) (cmd : s.next h = some (j,.probe))
    (req : s.req j = (Statement.digest l.src.seed,n.toFin))
    (slot : (s.test j).slot = some l.src.slot) :
    authentic s ((j,r.verify.view) :: h) :=
  ⟨prior,.probe,cmd,read_at_key (v.toMatches s j true req slot)⟩

theorem Winner.toMatches (win : Winner l n r p i) (s : Scenario J K) (j : J)
    (discarded : Bool) (req : s.req j = (Statement.digest l.src.seed,n.toFin))
    (slot : (s.test j).slot = some l.src.slot) :
    Matches s ⟨j,r.args l,r.project l,discarded⟩ ∧
    (r.project l).depth = .full ∧ first (r.project l).view = p.raw.toNat := by
  obtain ⟨ok,depth,word⟩ := win.checked.projection
  rw [ite_eq_left win.agreement.2.2.2] at depth
  exact ⟨⟨win.checked.args,ok,req.trans win.checked.request.symm,slot⟩,depth,
    word.trans (congrArg BitVec.toNat win.agreement.2.2.1.symm)⟩

/-- Optional comparison with an independently observed draw. Compare
the padded buffer, reduced words handed to the caller and retained state.
Use after recheck or finalize. This comparison adds no wire fields. -/
def checkDraw (l : Launch) (r : Row) (padded reduced : Words) (last : Block) : Bool :=
  match r.sample? l with
  | none => false
  | some x =>
    decide (padded = x.padded) && decide (reduced = x.reduced) && ReadCheck.block last x.last

theorem checkDraw_iff (l : Launch) (r : Row) (padded reduced : Words) (last : Block) :
    checkDraw l r padded reduced last = true ↔
    ∃ x, r.sample? l = some x ∧ padded = x.padded ∧ reduced = x.reduced ∧ last = x.last := by
  cases eq : r.sample? l <;>
    simp only [checkDraw,eq,Bool.and_eq_true,decide_eq_true_eq,ReadCheck.block,
      List.ofFn_inj,Option.some.injEq,reduceCtorEq,exists_eq_left',false_and,
      exists_false,Bool.false_eq_true,and_assoc]

private def streamFrom (s : Seed) : NativeSampler.DrawLayout.Stream :=
  fun k => Statement.digest (Statement.advance s k)

private theorem from_output (v : Rechecked l n r) :
    Statement.result l.src.seed r.lo r.hi = streamFrom r.post := by
  have eq := (post_words r).trans v.fields.2.2.2.2
  funext k
  rw [Statement.concrete,streamFrom]
  cases k with
  | zero =>
    funext j
    exact congrArg Statement.encode (congrFun eq.symm j)
  | succ k => rw [Statement.advance,Statement.advance,eq]

variable {a : Sample}

/-- Exact equality with the word iterator and with the padded buffer of
the generated sampler. The first word is consumed by the work test. -/
theorem Rechecked.sampler (v : Rechecked l n r) (got : r.sample? l = some a) :
    let d := Statement.result l.src.seed r.lo r.hi
    let count := if l.src.isMemory then 7 else 2
    r.passed = true ∧ a.raw.length = count * 6 ∧
    a.padded.length = (if l.src.isMemory then 48 else 16) ∧
    a.padded.take (1 + count * 6) = r.output 0 :: a.raw ∧
    a.padded.map BitVec.toNat = buffer d count ∧
    consume d (1 + count * 6) 0 0 =
      ((r.output 0).toNat :: a.raw.map BitVec.toNat,fun j => Statement.encode (a.last j)) := by
  dsimp only
  rw [Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq] at got
  obtain ⟨paid,rfl⟩ := got
  rw [from_output v,← post_words r]
  cases l.src.isMemory <;> exact ⟨paid,rfl,rfl,rfl,rfl,rfl⟩

private theorem emitted_at (s : Seed) (k len t : Nat) (h : t < len) (fit : 1 + t < 8*k) :
    (expand s k len).raw[t]? = some (Statement.lane s (1+t)) := by
  have ht := Statement.draw_at s k ((1+t)/8) ⟨(1+t)%8,by omega⟩ (by omega)
  dsimp only at ht
  rw [Nat.add_comm (8 * _),Nat.mod_add_div] at ht
  rw [expand,List.getElem?_take,ite_eq_left h,List.getElem?_drop]
  exact ht

/-- Resolve every base offset 1 + 6*j, including blocks crossed by
an Ext6. Both the raw and the reduced values are tied to sample. -/
theorem Rechecked.lane (v : Rechecked l n r) (got : r.sample? l = some a)
    (j : Nat) (hj : j < if l.src.isMemory then 7 else 2) (k : Fin 6) :
    let word := NativeSampler.DrawLayout.sample (Statement.result l.src.seed r.lo r.hi) j k
    a.raw[j*6 + k.val]? = some (Statement.asWord word) ∧
    (a.reduced.map BitVec.toNat)[j*6 + k.val]? = some (NativeSampler.reduce word.val) := by
  dsimp only
  have raw : a.raw[j*6 + k.val]? = some (Statement.lane r.post (1+(j*6+k.val))) := by
    rw [Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq] at got
    rw [← got.2]
    split
    · rename_i mem
      rw [ite_eq_left mem] at hj
      exact emitted_at _ _ _ _ (by omega) (by omega)
    · rename_i look
      rw [ite_eq_right look] at hj
      exact emitted_at _ _ _ _ (by omega) (by omega)
  rw [from_output v,Sample.reduced,List.getElem?_map,List.getElem?_map,raw]
  let b := Statement.lane r.post (1 + (j*6+k.val))
  have reduced : (reduceRaw b).toNat = NativeSampler.reduce b.toNat :=
    (reduce_raw b).1.trans (NativeSampler.reduction b.toNat b.isLt).1.symm
  simp only [NativeSampler.DrawLayout.sample,NativeSampler.DrawLayout.position,
    show 1 + j*6 + k.val = 1 + (j*6+k.val) by omega]
  exact ⟨rfl,congrArg some reduced⟩

/-- Flatten only visible coordinates. The two lookup values and the
seven memory columns retain their original Ext6 ordering. -/
def exposed : Visible → List Nat
  | .word w => [w]
  | .lookup (w,x,y) => w :: (x ++ y)
  | .memory (w,linear,add) =>
    w :: ((List.ofFn (fun j => NativeSampler.words (linear j))).flatten ++ NativeSampler.words add)

theorem Rechecked.exposed_words (v : Rechecked l n r) (got : r.sample? l = some a) :
    a.padded.take 8 = List.ofFn r.output ∧
    exposed r.verify.view = [(r.output 0).toNat] ∧
    exposed (r.project l).view = (r.output 0).toNat :: a.raw.map BitVec.toNat ∧
    (r.project l).view = active l.src.isMemory .full (Statement.result l.src.seed r.lo r.hi) := by
  have paid := (v.sampler got).1
  have full := native_read (v.full paid).2
  rw [← v.nonce] at full
  refine ⟨?_,rfl,?_,full⟩
  · rw [Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq] at got
    rw [← got.2,← post_words r]
    cases l.src.isMemory <;> rfl
  · rw [Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq] at got
    rw [← got.2,Row.project,ite_eq_left paid,← post_words r]
    cases l.src.isMemory <;> rfl

/-- In particular the work lane in all three views comes from the
same winning occurrence. Only the full view includes challenges. -/
theorem Winner.prefix_words (win : Winner l n r p i) :
    ∃ a, r.sample? l = some a ∧ a.padded.take 8 = List.ofFn r.output ∧
      a.padded.take (if l.src.isMemory then 43 else 13) = p.raw :: a.raw ∧
      exposed (r.project l).view = p.raw.toNat :: a.raw.map BitVec.toNat := by
  have pay := win.agreement.2.2.2
  obtain ⟨a,got⟩ : ∃ a, r.sample? l = some a := by
    rw [Row.sample?,ite_eq_left pay]
    exact ⟨_,rfl⟩
  obtain ⟨front,_,activeWords,_⟩ := win.checked.exposed_words got
  obtain ⟨_,_,_,used,_,_⟩ := win.checked.sampler got
  rw [win.agreement.2.2.1]
  exact ⟨a,got,front,by cases h : l.src.isMemory <;> rw [h] at used <;> exact used,activeWords⟩

private theorem same_draw (s t : Seed) (h : s.get = t.get) (k : Nat) :
    (Gkr.draw Blake.hashes s k).1 = (Gkr.draw Blake.hashes t k).1 := by
  cases k with
  | zero => rfl
  | succ k => rw [Gkr.draw,Gkr.draw,h]; split <;> rfl

/-- Agreement with the initial lookup reader, including the second
digest carried into the evaluation commitment. -/
theorem Rechecked.lookup (v : Rechecked l n r) (got : r.sample? l = some a)
    {kind : Kind} {b : Batch} {hdr : Words} (src : l.src = .lookup kind b.init hdr)
    (limbs : b.nonce = [r.lo,r.hi]) :
    a.reduced = b.challenges Blake.hashes hdr ∧ a.last = (b.afterPow Blake.hashes hdr).get ∧
    (lookupValue (r.blocks 1)).2.1.map NativeSampler.reduce = NativeLookupHash.stored b hdr 0 ∧
    (lookupValue (r.blocks 1)).2.2.map NativeSampler.reduce = NativeLookupHash.stored b hdr 1 := by
  have h : r.post.get = (b.powSeed Blake.hashes hdr).get := by
    rw [post_words,v.fields.2.2.2.2,src,Batch.powSeed,limbs]
    rfl
  have shape : l.src.isMemory = false := by rw [src]; rfl
  rw [Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq,shape] at got
  refine ⟨?_,?_,lookup_stored v.args (links v 1) src limbs⟩
  · change a.raw.map reduceRaw = _
    rw [← got.2]
    change (((Gkr.draw Blake.hashes r.post 2).1.drop 1).take 12).map reduceRaw = _
    rw [same_draw _ _ h]
    rfl
  · rw [← got.2]
    change (Blake.hashes.hash (List.ofFn r.post)).get = _
    rw [h]
    rfl

/-- The challenge comparison remains explicit. A passing work word
alone does not imply consistency of the header's 42 stored words. -/
theorem Rechecked.memory (v : Rechecked l n r) (got : r.sample? l = some a)
    {hdr ms ds : Words} {count : Word} (src : l.src = .memory hdr count ms ds) :
    a.reduced = Statement.challenges (Statement.workSeed l.src.seed r.lo r.hi) ∧
    (Statement.challengeOK hdr l.src.seed r.lo r.hi = true ↔ externalWords hdr = a.reduced) ∧
    ∀ j : Fin 7, column (r.blocks 5) j =
      NativeSampler.DrawLayout.sample (Statement.result l.src.seed r.lo r.hi) j.val := by
  have paid := (v.sampler got).1
  have h := (post_words r).trans v.fields.2.2.2.2
  have shape : l.src.isMemory = true := by rw [src]; rfl
  have eq : a.reduced = Statement.challenges (Statement.workSeed l.src.seed r.lo r.hi) := by
    rw [Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq,ite_eq_left shape] at got
    rw [← got.2]
    change (((Gkr.draw Blake.hashes r.post 6).1.drop 1).take 42).map reduceRaw = _
    rw [same_draw _ _ h]
    rfl
  refine ⟨eq,?_,(memory_lanes v.args (links v 5)).2⟩
  rw [eq,Statement.challengeOK_iff]
  apply and_iff_right
  rw [Row.passed,passes,decide_eq_true_eq,v.fields.2.2.2.1,v.launch.width,v.fields.2.2.2.2] at paid
  have width : l.src.width = 19 := by rw [src]; rfl
  rw [width] at paid
  exact paid

/-- A verification record alone never exposes the full view. In
particular a failed unmatched exhaustion verification cannot justify
a worker full read merely because its pre-assertion digest was captured. -/
theorem verify_not_full (r : Row) (req : Request) (m : Bool) :
    ¬ NativeRead req m .full r.verify.view := by
  intro ok
  have eq := native_read ok
  cases m <;> cases eq

open WorkStops.CPU.Bridge

variable {c : Worker.Config J} {s : Scenario J K} {width : Nat}

/-- The worker reserves one additional step. Recover its fuel inequality
from the checked counts in the serial and parallel cases. -/
theorem worker_fuel (log : ProbePacket.Checked l prefixes ps)
    (role : c.header.slot = l.src.slot) (cores : c.cores = l.cores) :
    ps.length + 1 ≤ c.fuel := by
  have bits : Worker.bits c.header.slot = l.bits := by
    rw [role,log.launch.width]
    cases l.src <;> rfl
  have serial : Worker.serial c.header.slot = decide (l.bits ≤ 16) := by
    rw [(Worker.dispatch _).1,bits]
  have num : c.size = l.workers := by
    simp only [Worker.Config.size,serial,decide_eq_true_eq,cores,Launch.workers]
  have cap : c.cap = l.capacity := by
    simp only [Worker.Config.cap,serial,decide_eq_true_eq,num,Launch.capacity]
  have count := log.order.length_eq
  rw [List.length_map,NativeWorkSchedule.length_candidates] at count
  have bound := List.sum_le_length_nsmul prefixes l.capacity log.prefix_bound
  rw [Worker.Config.fuel,num,cap,count,← log.width]
  exact Nat.add_le_add_right bound 1

private theorem worker_key (win : Winner l n r p i) (bind : Worker.Binding c s width)
    (seed : c.seed = Statement.digest l.src.seed) (role : c.header.slot = l.src.slot) :
    let j := c.header.key n.toNat
    (c.job s).req j = (Statement.digest l.src.seed,n.toFin) ∧
    ((c.job s).test j).slot = some l.src.slot := by
  have lt := win.issued.below_limit
  rw [win.nonce] at lt
  obtain ⟨bound,req,idx⟩ := bind.candidate n.toNat lt
  refine ⟨Prod.ext (req.trans seed) (Fin.ext idx),?_⟩
  change (s.test (c.header.key n.toNat)).slot = some l.src.slot
  rw [← role]
  unfold Header.bound at bound
  cases tag : c.header.slot with
  | lookup k => rw [tag] at bound; exact bound
  | memory => rw [tag] at bound; rw [bound.1]; rfl

/-- The caller supplies the pre-finalizer history, its joined worker
state and the published winner. The byte check gives a valid .verify
record and a matching .full projection of the *same* call. Only the
latter satisfies Worker.next and is prepended to the worker history.
The packet order does not prescribe the caller history. -/
theorem finalize_worker {bs : List Byte} {h : Seen J} {q : Worker.State}
    (log : ProbePacket.Checked l prefixes ps) (ok : finalize l prefixes n bs = some r)
    (bind : Worker.Binding c s width) (seed : c.seed = Statement.digest l.src.seed)
    (role : c.header.slot = l.src.slot) (cores : c.cores = l.cores)
    (prior : authentic (c.job s) h) (count : h.length = ps.length)
    (state : c.replay h = some q) (joined : c.pick q = none) (won : q.winner = some n.toNat) :
    let t := c.job s
    let j := c.header.key n.toNat
    let out := (j,(r.project l).view) :: h
    Matches t ⟨j,r.args l,r.verify,false⟩ ∧
    Matches t ⟨j,r.args l,r.project l,false⟩ ∧
    t.next h = some (j,.full) ∧ (r.project l).depth = .full ∧
    complete t out ∧ out = fixed t := by
  obtain ⟨_,pre,p,post,_,win⟩ := (finalize_iff log _ _ _).mp ok
  obtain ⟨req,slot⟩ := worker_key win bind seed role
  let t := c.job s
  let j := c.header.key n.toNat
  let out := (j,(r.project l).view) :: h
  have vr := win.checked.toMatches t j false req slot
  obtain ⟨full,depth,_⟩ := win.toMatches t j false req slot
  have cmd : t.next h = some (j,.full) := by
    change c.next h = _
    simp only [Worker.Config.next,state,Option.bind_eq_bind,Option.bind,joined,won,j]
  have done : t.next out = none := by
    change c.next ((j,(r.project l).view) :: h) = none
    cases e : r.project l <;> rw [e] at depth <;> first | contradiction | rfl
  have visits : authentic t out := by
    refine ⟨prior,(r.project l).depth,?_,read_at_key full⟩
    rw [depth,cmd]
  have budget : out.length ≤ t.fuel := by
    change h.length + 1 ≤ c.fuel
    rw [count]
    exact worker_fuel log role cores
  have result : complete t out := ⟨visits,budget,done⟩
  exact ⟨vr,full,cmd,depth,result,full_play t out result⟩

/-! LE32 regression vectors, pinned ERC-20 terminal reads. Source
slices and nonce positions are those in syscoin/archive_work.py. The
two byte literals match the Rust unified and memory16 exports. The
independently calculated lookup coefficients and the archived memory
header check every used word. These tests concern decoding and digest
expansion. Launch provenance and the choice of winner remain external. -/
namespace Terminal

private def unified : List Byte :=
  [162,175,195,208,204,56,213,4,
   127,12,34,116,106,251,52,229,
   149,47,51,165,103,210,206,195,
   210,115,236,182,147,244,167,243,
   15,0,0,0,0,0,0,0,
   5,0,0,0,152,102,95,1,
   44,228,31,221,132,50,58,231,
   130,252,172,223,249,41,64,151,
   17,193,227,181,155,51,155,73,
   23,184,184,107]

private def memory : List Byte :=
  [195,100,95,78,27,30,231,237,
   137,198,79,56,19,137,157,138,
   160,1,119,68,167,63,65,124,
   106,55,180,105,115,104,252,147,
   18,1,5,0,0,0,0,0,
   19,0,0,0,67,7,0,0,
   241,65,38,219,196,208,225,155,
   159,83,204,240,94,191,136,55,
   244,190,159,186,98,168,117,252,
   152,82,244,26]

private def exampleDraw (bs : List Byte) (n : UInt64) (width : Nat) (word : Word)
    (blocks : Nat) (expected : Words) (last : Block) : Bool :=
  match decode bs with
  | none => false
  | some r =>
    let x := expand r.post blocks expected.length
    decide (r.nonce = n) && decide (r.bits.toNat = width) &&
      decide (r.output 0 = word) && r.passed &&
      ReadCheck.block r.output (Blake.hashes.hash (List.ofFn r.seed ++ [r.lo,r.hi])).get &&
      decide (x.reduced = expected) && ReadCheck.block x.last last

private def lookupTest (bs : List Byte) : Bool :=
  exampleDraw bs 15 5 23029400 2
  [1696588843,1866084995,1739390081,524298744,1038336272,1234908059,1807267863,944718324,
   939367682,94342504,1209778192,1975090560]
  ![0xb04f41f5,0xaffd9d03,0x7d9f8d69,0xc01bc011,0x75b97d80,0x06135df1,0xe527c28b,0xe858ec0a]

private def memoryTest (bs : List Byte) : Bool :=
  exampleDraw bs 327954 19 1859 6
  [1663451632,602001603,13390749,931708766,1117765363,209037408,452219544,170119301,
   1720298441,50180597,1084738654,60420656,797201721,1096644982,278865473,1791460640,
   1259141165,1256653953,777683529,444691433,1677514419,1201783729,769014332,499935283,
   1205487410,129506476,17152215,1235198215,1416662494,731409813,1542232928,1410198235,
   1816610372,1953902183,1999319548,167295343,1006087807,1894069632,712347751,1039502198,
   206253308,451846800]
  ![0x3df58b76,0x844b2cfd,0x92eea291,0x5144a0b8,0xaf7b951e,0x50821b0c,0x273a8447,0x9d15d2cd]

#guard lookupTest unified
#guard memoryTest memory
#guard (decode (unified.take 75)).isNone
#guard (decode (memory ++ [0])).isNone
#guard (decode (unified ++ memory)).isNone
#guard !lookupTest (unified.set 0 0)
#guard !memoryTest (memory.set 36 1)
#guard !lookupTest (unified.set 40 3)
#guard !memoryTest (memory.set 75 0)

end Terminal

#print axioms unpack_iff
#print axioms size
#print axioms decode_iff
#print axioms check_iff
#print axioms recheck_iff
#print axioms Rechecked.fields
#print axioms Rechecked.request
#print axioms Rechecked.native
#print axioms Rechecked.verify_eq
#print axioms Rechecked.agreement
#print axioms Winner.agreement
#print axioms finalize_iff
#print axioms unique_probe
#print axioms pair_iff
#print axioms audit_iff
#print axioms post_words
#print axioms Rechecked.projection
#print axioms Rechecked.full
#print axioms rejected
#print axioms Rechecked.toMatches
#print axioms Rechecked.record
#print axioms Winner.toMatches
#print axioms checkDraw_iff
#print axioms Rechecked.sampler
#print axioms Rechecked.lane
#print axioms Rechecked.exposed_words
#print axioms Winner.prefix_words
#print axioms Rechecked.lookup
#print axioms Rechecked.memory
#print axioms verify_not_full
#print axioms worker_fuel
#print axioms finalize_worker
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FinalizeRead
