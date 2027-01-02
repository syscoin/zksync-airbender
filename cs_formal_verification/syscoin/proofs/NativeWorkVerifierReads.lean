import NativeWorkFinalizeRead
import NativeWorkWidths

/-! The verifier's two draw paths have different observations. Raw draws
copy whole blocks. The memory iterator consumes 43 words, retaining the
last block with its five unused words. Each record includes the work
assertion's digest. A rejected check cannot supply an accepting trace. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.VerifierReads
open HashRead FinalizeRead RetainedEpilogue.Unified
open NC4.Sidecar (Words Word)
open NC4.Sparse (Byte bytesOf)
open ProbePacket (Launch)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def raw (n : Nat) (ws : Words) : Words :=
  (List.range n).flatMap fun k =>
    [1,BitVec.ofNat 32 k,BitVec.ofNat 32 n] ++ (ws.drop (8*k)).take 8

def nextWords (ws : Words) : Words :=
  (List.range 43).flatMap fun k =>
    [2,BitVec.ofNat 32 (k%8)] ++ (ws.drop (8*(k/8))).take 8

def emitted (mem : Bool) (ws : Words) :=
  if mem then nextWords ws else raw 2 ws

/-- The reader's launch has one logical verifier. No assertion on
the search pool size is inferred from a verifier trace. -/
def launch (s : Source) (r : FinalizeRead.Row) : Launch := ⟨s,r.seed,r.bits.toNat,1⟩

def sample (s : Source) (n : UInt64) (r : FinalizeRead.Row) : Option Sample :=
  let l := launch s r
  if ProbePacket.header l && FinalizeRead.check l n r then r.sample? l else none

variable {s : Source} {n : UInt64} {r : FinalizeRead.Row} {a : Sample}

theorem sample_iff : sample s n r = some a ↔
    Rechecked (launch s r) n r ∧ r.sample? (launch s r) = some a := by
  rw [sample,Option.ite_none_right_eq_some,Bool.and_eq_true,ProbePacket.header_iff]
  constructor
  · rintro ⟨⟨v,c⟩,got⟩
    exact ⟨(FinalizeRead.check_iff v _ _).mp c,got⟩
  · rintro ⟨v,got⟩
    exact ⟨⟨v.launch,(FinalizeRead.check_iff v.launch _ _).mpr v⟩,got⟩

def capture (s : Source) (n : UInt64) (r : FinalizeRead.Row) (bs : List Byte) : Option Sample := do
  let a ← sample s n r
  if bs = bytesOf (0 :: (r.words ++ emitted s.isMemory a.padded)) then some a else none

theorem capture_iff {bs : List Byte} : capture s n r bs = some a ↔
    Rechecked (launch s r) n r ∧ r.sample? (launch s r) = some a ∧
    bs = bytesOf (0 :: (r.words ++ emitted s.isMemory a.padded)) := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq,sample_iff]
  constructor
  · rintro ⟨b,⟨v,d⟩,h,rfl⟩
    exact ⟨v,d,h⟩
  · rintro ⟨v,d,h⟩
    exact ⟨a,⟨v,d⟩,h,rfl⟩

theorem coefficients {bs : List Byte} (ok : capture s n r bs = some a)
    (j : Nat) (hj : j < if s.isMemory then 7 else 2) (k : Fin 6) :
    let word := NativeSampler.DrawLayout.sample (Statement.result s.seed r.lo r.hi) j k
    a.raw[j*6 + k.val]? = some (Statement.asWord word) ∧
    (a.reduced.map BitVec.toNat)[j*6 + k.val]? = some (NativeSampler.reduce word.val) := by
  obtain ⟨v,d,_⟩ := capture_iff.mp ok
  exact v.lane d j hj k

theorem memory {hdr ms ds : Words} {count : Word} {bs : List Byte}
    (ok : capture (.memory hdr count ms ds) n r bs = some a)
    (stored : externalWords hdr = a.reduced) :
    Statement.challengeOK hdr (Source.memory hdr count ms ds).seed r.lo r.hi = true := by
  obtain ⟨v,d,_⟩ := capture_iff.mp ok
  exact (v.memory d (hdr := hdr) (count := count) (ms := ms) (ds := ds) rfl).2.1.mpr stored

/-- An independent draw between work checks can start from another
commitment. Its initial state must still be linked by the protocol. -/
structure Extra where
  count : Nat
  start : Block

def seedOf (b : Block) : Seed := ⟨(List.ofFn b).toArray⟩
def Extra.words (e : Extra) :=
  raw e.count (Gkr.draw Blake.hashes (seedOf e.start) e.count).1

structure Entry where
  row : FinalizeRead.Row
  first : Nat
  rest : List Extra

def Entry.bits (e : Entry) := e.row.bits.toNat
def Entry.chunks (e : Entry) := e.first :: e.rest.map Extra.count
def Entry.root (e : Entry) :=
  Statement.workSeed (seedOf e.row.seed) e.row.lo e.row.hi

def Entry.valid (e : Entry) : Bool :=
  decide (e.bits ≤ 32) && e.row.passed &&
  ReadCheck.block e.row.output e.root.get &&
  e.chunks.all fun n => decide (0 < n ∧ n < 2^32)

def Entry.padded (e : Entry) := (Gkr.draw Blake.hashes e.row.post e.first).1
def Entry.body (e : Entry) (mem : Bool) : Words :=
  0 :: (e.row.words ++ (if mem then nextWords e.padded else raw e.first e.padded))

def Entry.words (e : Entry) (mem : Bool) := e.body mem ++ e.rest.flatMap Extra.words

theorem valid_iff (e : Entry) : e.valid = true ↔
    e.bits ≤ 32 ∧ e.row.passed = true ∧ e.row.output = e.root.get ∧
      ∀ n ∈ e.chunks, 0 < n ∧ n < 2^32 := by
  simp only [Entry.valid,ReadCheck.block,Bool.and_eq_true,decide_eq_true_eq,List.ofFn_inj,
    List.all_eq_true,and_assoc]

/-- The memory job is last. The schedule includes the two lookup checks,
the two generated WHIR schedules in slot order and the final memory check. -/
def schedule :=
  (5 :: WorkStops.CPU.Widths.ff09 .unified_reduced_machine) ++
  (3 :: WorkStops.CPU.Widths.ff09 .blake2_with_extended_control) ++ [19]

def wire (es : List Entry) (mem : Entry) :=
  bytesOf (es.flatMap (fun e => e.words false) ++ mem.words true)

def audit (es : List Entry) (mem : Entry) (bs : List Byte) : Bool :=
  decide ((es ++ [mem]).map Entry.bits = schedule) &&
  (es ++ [mem]).all Entry.valid && decide (mem.first = 6) &&
  decide (mem.rest.length = 0) && decide (bs = wire es mem)

theorem lengths : schedule.length = 68 ∧
    (WorkStops.CPU.Widths.ff09 .unified_reduced_machine).length = 33 ∧
    (WorkStops.CPU.Widths.ff09 .blake2_with_extended_control).length = 32 := by
  decide +kernel

variable {es : List Entry} {mem : Entry} {bs : List Byte}
theorem accounted (ok : audit es mem bs = true) :
    es.length = 67 ∧ (es ++ [mem]).map Entry.bits = schedule ∧
    mem.first = 6 ∧ mem.rest = [] ∧ bs = wire es mem ∧
    ∀ e ∈ es ++ [mem], e.bits ≤ 32 ∧ e.row.passed = true ∧
      e.row.output = e.root.get ∧ ∀ n ∈ e.chunks, 0 < n ∧ n < 2^32 := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.length_eq_zero_iff] at ok
  obtain ⟨⟨⟨⟨w,all⟩,n⟩,t⟩,b⟩ := ok
  have len := congrArg List.length w
  rw [List.length_map,List.length_append,lengths.1] at len
  exact ⟨Nat.succ.inj len,w,n,t,b,fun e h => (valid_iff e).mp (all e h)⟩

theorem located (ok : audit es mem bs = true) (pre post : List Entry)
    (e : Entry) (atPos : es = pre ++ e :: post) :
    bs = bytesOf (pre.flatMap (fun x => x.words false) ++ e.body false ++
      e.rest.flatMap Extra.words ++ post.flatMap (fun x => x.words false) ++ mem.words true) := by
  rw [(accounted ok).2.2.2.2.1,atPos,wire,List.flatMap_append,List.flatMap_cons]
  simp only [Entry.words,List.append_assoc]

theorem complete (ok : audit es mem bs = true) :
    bs = bytesOf (es.flatMap (fun e => e.words false) ++ mem.body true) := by
  rw [(accounted ok).2.2.2.2.1,wire]
  simp only [Entry.words,(accounted ok).2.2.2.1,List.flatMap_nil,List.append_nil]

theorem observed {e : Entry}
    (blocks : e.first = if s.isMemory then 6 else 2)
    (got : sample s n e.row = some a) :
    capture s n e.row (bytesOf (e.body s.isMemory)) = some a := by
  obtain ⟨v,d⟩ := sample_iff.mp got
  apply capture_iff.mpr
  refine ⟨v,d,?_⟩
  rw [FinalizeRead.Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq] at d
  rw [← d.2,Entry.body,Entry.padded,blocks]
  cases s <;> rfl

#print axioms valid_iff
#print axioms lengths
#print axioms accounted
#print axioms located
#print axioms complete
#print axioms observed

#print axioms sample_iff
#print axioms capture_iff
#print axioms coefficients
#print axioms memory
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.VerifierReads
