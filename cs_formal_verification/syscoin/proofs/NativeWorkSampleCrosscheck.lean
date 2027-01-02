import NativeWorkGuestSample
import NativeWorkReleaseStream
import GuestRoute

/-!
One public block on 5757/57. Start from typed field values and the CLI
result separately. Neither the 32-byte runner output nor the 64-byte
guest result is a recursive verifier return. No release trace is assumed.

The closed calculations use the existing Keccak byte function. The
optional file check reads the sample directory and the full CLI line.
It checks the tape profile, content digest and length without executing
its body. The caller must pin the two image files by SHA-256 separately.

For a read-only test in a separate Lean client, import this module and use
  open Ledger.NativeAdaptiveOracle.Blocks.Concrete.SampleCrosscheck
  #eval regress "distribution/app.bin" "distribution/app.text" "fields" "logs/cli-run.log"
with the working directory at the capture root. The expected value is true.
Use lean -j1 -s524288 -DwarningAsError=true for the test client.
-/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SampleCrosscheck
open NativeChain (Digest blank)
open NativeChain.Boundary (Hash typed)
open NC4.Sidecar (Words)
open NC4.Sparse (bytesOf wordsOf)
open V33.Guest (Buf Batch be config out keccak hashVector inputBytes outputBytes outputStatement
  regs regs_bytes key queryBytes receiptId)
open V33.NativeRoute (uint copyOut raw)
open V33.NativeRoute.Finalized (Scalar Stored Pending guestBatch direct)
attribute [local irreducible] keccak hashVector outputBytes inputBytes outputStatement
  V33.Pinned.imageHash ReleaseStream.check GuestSample.check

/-- A 32-byte constant written in display order, including leading zeroes. -/
def bytes32 (x : Scalar) : Hash := fun i =>
  (be 32 x.toNat)[i.val]'(by simp)

theorem bytes32_eq (x : Scalar) : List.ofFn (bytes32 x) = be 32 x.toNat := by
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [List.getElem_ofFn]
  rfl

/-- The two state commitments, DA and log root are public field values.
They are not reconstructed from a state tree. -/
def batch : Batch where
  prior := bytes32 0x905d813687b61b44f0434c675ce84f0e7891c51ebeb53b662349effd2d917eb6
  next := bytes32 0x20152654372a125dfddc630453c6ae7b703b447ad4f0343115a44b9dd0ac403b
  firstTime := 1001
  lastTime := 1001
  da := bytes32 0x6526a00b270276334dd03202e97118e33dc03568f9e4f19bc8d63d1df2ed7111
  countL1 := 0
  countL2 := 0
  priority := bytes32 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
  logs := bytes32 0xd76f53da6c180dc0ddc4a301011e8ed1dc3fad1b023044999dabbd3fd6038a11
  upgrade := V33.NativeRoute.zero
  interop := V33.NativeRoute.zero

/-- ChainConfig::hash writes the bool and mode into the last byte of
a zeroed slot. The gas cap occupies its low eight bytes. -/
def configWire : Buf :=
  be 32 5757 ++ (List.replicate 31 0 ++ [0]) ++
  (List.replicate 24 0 ++ be 8 (2^24)) ++ (List.replicate 31 0 ++ [0])

def packed : Buf := V33.Guest.Source.packed batch true

def configRoot := bytes32 0xd0a5b681cb27dd05925457a2ff502ca8d394759a6c5efb38655077a4adfbf54a
def outputRoot := bytes32 0x8d3640930ed39771636ac953a3c0f89c7242d7f20e39d36e566fb41c4d432cad
def publicWire : Buf := List.ofFn batch.prior ++ List.ofFn batch.next ++
  List.ofFn configRoot ++ List.ofFn outputRoot

def value : Scalar := 0xc061bd863898f6d5342d745bb81f66394231e83d6b832b9ce7d7ac5a0aee4011
def statement := bytes32 value
def expectedId := bytes32 0x7697cddbe2aa910b9b3bd02d19a8f45613accd6ddf695b36c0adaff98faf43b7

theorem layouts :
    configWire = config ∧ packed = out batch ∧
    V33.Guest.Source.packed batch false = packed ∧
    configWire.length = 128 ∧ packed.length = 304 ∧ publicWire.length = 128 := by
  obtain ⟨a,b⟩ := V33.Guest.Source.both_match batch
  exact ⟨by decide +kernel,a,b.trans a.symm,by decide +kernel,by decide +kernel,by simp [publicWire]⟩

private theorem digest_eq {bs : Buf} {h : Hash}
    (test : (hashVector bs).toList = List.ofFn h) : keccak bs = h := by
  apply NativeChain.Boundary.ofFn_eq
  rw [V33.Guest.keccak,← test,← Vector.toList_ofFn]
  apply congrArg Vector.toList
  ext i hi
  rw [Vector.getElem_ofFn]
  rfl

theorem priority_hash : keccak [] = batch.priority :=
  digest_eq (by decide +kernel)

theorem config_hash : keccak configWire = configRoot :=
  digest_eq (by decide +kernel)

theorem packed_hash : keccak packed = outputRoot :=
  digest_eq (by decide +kernel)

theorem public_hash : keccak publicWire = statement :=
  digest_eq (by decide +kernel)

theorem query_hash : keccak (List.ofFn key ++ List.ofFn statement) = expectedId :=
  digest_eq (by decide +kernel)

theorem preimage_eq : inputBytes batch = publicWire := by
  rw [V33.Guest.inputBytes_eq,V33.Guest.preimage,← layouts.1,← layouts.2.1,
    config_hash,packed_hash]
  rfl

theorem statement_eq : outputStatement batch = statement := by
  rw [outputStatement,V33.Guest.claim]
  rw [← V33.Guest.inputBytes_eq,preimage_eq,public_hash]

theorem host_eq : outputBytes batch = List.ofFn statement := by
  rw [V33.Guest.outputBytes_eq,statement_eq]

theorem receipt_eq : receiptId batch = expectedId ∧ expectedId ≠ V33.NativeRoute.zero := by
  refine ⟨?_,?_⟩
  · rw [receiptId,queryBytes,statement_eq,query_hash]
  · intro eq
    have e := congrFun eq 0
    exact (by decide +kernel : expectedId 0 ≠ V33.NativeRoute.zero 0) e

/-- Exact CLI observation in x10..x25 order. The Rust runner exports only
the first eight of these sixteen words to registers.bin. -/
def cli : Words :=
  [2260558272,3589707832,1534340404,962994104,1038627138,2620097387,1521276903,289467914,
   0,0,0,0,0,0,0,0]

def runner := bytesOf (cli.take 8)

theorem cli_words : cli = List.ofFn (regs statement) ++ List.ofFn blank ∧
    cli.length = 16 ∧ cli.drop 8 = List.replicate 8 0 := by decide +kernel

theorem runner_bytes :
    runner = List.ofFn statement ∧ wordsOf runner = some (List.ofFn (regs statement)) ∧
    bytesOf cli = runner ++ List.replicate 32 0 := by
  have low : cli.take 8 = List.ofFn (regs statement) := by
    rw [cli_words.1,List.take_left' List.length_ofFn]
  rw [runner,low,NC4.Sparse.words_bytes,cli_words.1,V33.Guest.JobTape.bytes_append]
  exact ⟨regs_bytes _,rfl,rfl⟩

def job : V33.Guest.Exit.Job := ⟨batch,runner,cli,typed expectedId⟩

theorem matched : job.matches := by
  change runner = List.ofFn (outputStatement batch) ∧
    cli = List.ofFn (regs (outputStatement batch)) ++ List.ofFn blank ∧
    typed expectedId = typed (receiptId batch)
  rw [statement_eq,receipt_eq.1]
  exact ⟨runner_bytes.1,cli_words.1,rfl⟩

theorem project_guest :
    ReleaseReadback.project (bytesOf cli) = some (blank,regs statement) ∧
    ReleaseReadback.project runner = none ∧
    ReleaseReadback.project (bytesOf cli) ≠ some (regs key,regs statement) := by
  have h := ReleaseReadback.project_raw blank (regs statement)
  rw [← cli_words.1] at h
  rw [h]
  exact ⟨rfl,by decide +kernel,fun eq =>
    (by decide +kernel : blank 0 ≠ regs key 0) (congrFun (Prod.mk.inj (Option.some.inj eq)).1 0)⟩

/-- One full-width uint256, ABI offsets from the end of the selector and
an empty proof array. The high bit is set for this particular statement. -/
def callBytes : Buf :=
  [0xb8,0x64,0xf5,0xa9] ++ (be 32 64 ++ (be 32 128 ++ (be 32 1 ++ (runner ++ be 32 0))))

theorem field_wire :
    uint (outputStatement batch) = value ∧ 2^255 ≤ value.toNat ∧
    be 32 value.toNat = runner ∧ direct (outputStatement batch) = callBytes ∧
    callBytes.length = 164 ∧ (callBytes.drop 100).take 32 = runner ∧
    V33.NativeRoute.Finalized.decode callBytes = some ([value],[]) := by
  have word : uint statement = value := by decide +kernel
  have wire : be 32 value.toNat = runner := by
    rw [← word,V33.NativeRoute.uint_bytes,runner_bytes.1]
  obtain ⟨shape,len,decode⟩ := V33.NativeRoute.Finalized.direct_shape statement
  have eq : direct statement = callBytes := by
    rw [shape,callBytes,runner_bytes.1]
    rfl
  rw [eq,word] at decode
  rw [eq] at len
  rw [statement_eq]
  exact ⟨word,by decide +kernel,wire,eq,len,by decide +kernel,decode⟩

/-- Batch numbers, old metadata, and destination are immaterial to this
field equality. This does not establish adjacency or transaction eligibility. -/
def pending (n : BitVec 64) : Pending :=
  ⟨n,batch.next,1001,1001,batch.da,0,0,batch.priority,batch.logs,none,batch.interop⟩

open V33.NativeRoute.Finalized in
theorem finalized (old : Stored) (num : BitVec 64) (d : Address)
    (prior : old.state = batch.prior) :
    guestBatch old (pending num) = batch ∧ packedOutput (pending num) = packed ∧
    server old (pending num) configHash = statement ∧
    eraInput 5757 (2^24) 0 (projection old (intoStored (pending num))) = value ∧
    eraCall d (wide num) (wide num) (proveCall d old (intoStored (pending num))) =
      some callBytes := by
  have b : guestBatch old (pending num) = batch := by
    rw [guestBatch,prior]
    rfl
  have call := era_calldata d old (pending num)
  rw [b,field_wire.2.2.2.1] at call
  rw [(output_fields old (pending num)).1,era_statement,server_statement,b]
  exact ⟨rfl,layouts.2.1.symm,statement_eq,field_wire.1,call⟩

/-- The base verifier reads 32 triples starting with x0. Each value is
followed by two timestamp limbs. Only use this projection on a complete
96-word region. No timestamps are supplied by the sample. -/
def bank (xs : Words) (r : Nat) : Digest := fun i =>
  xs[(r + i.val) * 3]?.getD 0

def baseRead (xs : Words) : Option Digest :=
  if xs.length = 96 ∧ xs[0]? = some 0 ∧ List.ofFn (bank xs 18) = List.ofFn blank
  then some (bank xs 10) else none

theorem slot_values (i : Fin 8) :
    cli[i.val]? = some (regs statement i) ∧ cli[8+i.val]? = some 0 := by
  have all : ∀ j : Fin 8,
      cli[j.val]? = some (regs statement j) ∧ cli[8+j.val]? = some 0 := by decide +kernel
  exact all i

private theorem complete_slot {xs : Words} (len : xs.length = 96) (i : Fin 8) :
    xs[(10+i.val)*3]? = some (bank xs 10 i) ∧
    xs[(18+i.val)*3]? = some (bank xs 18 i) := by
  simp only [bank,List.getElem?_eq_getElem (by omega : (10+i.val)*3 < xs.length),
    List.getElem?_eq_getElem (by omega : (18+i.val)*3 < xs.length),Option.getD_some,and_self]

/-- Exact positions on the input side of unrolled_proof_statement.rs.
A truncated buffer cannot make missing high words count as zeroes. -/
theorem base_iff (xs : Words) :
    baseRead xs = some (regs (outputStatement batch)) ↔
      xs.length = 96 ∧ xs[0]? = some 0 ∧
      ∀ i : Fin 8, xs[(10+i.val)*3]? = cli[i.val]? ∧
        xs[(18+i.val)*3]? = cli[8+i.val]? := by
  rw [baseRead,Option.ite_none_right_eq_some,Option.some.injEq,statement_eq]
  constructor
  · rintro ⟨⟨len,z,b⟩,a⟩
    refine ⟨len,z,fun i => ?_⟩
    obtain ⟨low,high⟩ := complete_slot len i
    rw [low,high,a,NativeChain.Boundary.ofFn_eq b,(slot_values i).1,(slot_values i).2]
    exact ⟨rfl,rfl⟩
  · rintro ⟨len,z,h⟩
    have eq (i : Fin 8) : bank xs 10 i = regs statement i ∧ bank xs 18 i = blank i := by
      obtain ⟨low,high⟩ := complete_slot len i
      have p := h i
      rw [low,high,(slot_values i).1,(slot_values i).2] at p
      exact ⟨Option.some.inj p.1,Option.some.inj p.2⟩
    exact ⟨⟨len,z,congrArg List.ofFn (funext fun i => (eq i).2)⟩,funext fun i => (eq i).1⟩

open V33.Guest.Exit in
theorem stopped_iff (s : RV.State) :
    fullOutput s batch ↔ V33.Guest.Exit.stopped s ∧
      List.ofFn (result s 10) ++ List.ofFn (result s 18) = cli := by
  rw [fullOutput,statement_eq,cli_words.1]
  constructor
  · rintro ⟨done,a,b⟩
    exact ⟨done,by rw [a,b]⟩
  · rintro ⟨done,e⟩
    obtain ⟨a,b⟩ := List.append_inj e (by simp)
    exact ⟨done,NativeChain.Boundary.ofFn_eq a,NativeChain.Boundary.ofFn_eq b⟩

open V33.Guest.Exit in
/-- Reusable for an actual base input capture and the final state of
GuestCycles. Only the value positions are relevant to this local test. -/
theorem of_execution {s : RV.State} {xs : Words} (done : fullOutput s batch)
    (len : xs.length = 96) (zero : xs[0]? = some 0)
    (atExit : ∀ i : Fin 8, xs[(10+i.val)*3]? = some (result s 10 i) ∧
      xs[(18+i.val)*3]? = some (result s 18 i)) :
    baseRead xs = some (regs statement) ∧ checkOutput job s = true ∧
    HistoryProjection.registerId s = expectedId := by
  obtain ⟨_,lo,hi⟩ := id done
  rw [statement_eq] at lo
  refine ⟨?_,(checkOutput_iff job s).mpr ⟨done,matched⟩,?_⟩
  · rw [← statement_eq,base_iff]
    exact ⟨len,zero,fun i => by
      rw [(atExit i).1,(atExit i).2,lo,hi,(slot_values i).1,(slot_values i).2]
      exact ⟨rfl,rfl⟩⟩
  rw [HistoryProjection.registerId,lo,regs_bytes,query_hash]

/-- The order in a registered terminal register dump is statement first.
The order after Core's copy is identity first. These are expected bytes. -/
def terminalBytes := runner ++ List.ofFn key

theorem terminal_layout :
    ReleaseReadback.project terminalBytes = some (regs key,regs statement) ∧
    terminalBytes ≠ bytesOf cli ∧
    copyOut (List.ofFn (regs statement) ++ List.ofFn (regs key)) = queryBytes batch ∧
    queryBytes batch = List.ofFn key ++ runner := by
  have p := ReleaseReadback.project_raw (regs key) (regs statement)
  rw [V33.Guest.JobTape.bytes_append,regs_bytes,regs_bytes,← runner_bytes.1] at p
  refine ⟨p,fun h => project_guest.2.2 (h ▸ p),?_,?_⟩
  · rw [copyOut,List.drop_left' List.length_ofFn,List.take_left' List.length_ofFn,
      V33.Guest.JobTape.bytes_append,regs_bytes,regs_bytes,queryBytes,statement_eq]
  rw [queryBytes,statement_eq,runner_bytes.1]

variable {wire : Buf} {f : ReleaseStream.Files} {d : ReleaseStream.Report}

private theorem halves (ok : ReleaseStream.check wire f = some d) :
    d.value.take 32 = f.registers.drop 32 ∧ d.value.drop 32 = f.registers.take 32 := by
  have len : (f.registers.drop 32).length = 32 := by
    rw [List.length_drop,(ReleaseStream.byte_sizes (ReleaseStream.verified ok).parsed).2.1]
  rw [(ReleaseStream.layout ok).2.1,List.take_left' len,List.drop_left' len]
  exact ⟨rfl,rfl⟩

private theorem paired (ok : ReleaseStream.check wire f = some d)
    (eq : f.registers = terminalBytes) :
    d.tr.answer.digest = regs key ∧ d.tr.answer.statement = regs statement ∧
    d.value = queryBytes batch ∧ f.carrier = typed expectedId := by
  obtain ⟨p,order,tag,_⟩ := ReleaseStream.layout ok
  rw [eq,terminal_layout.1] at p
  have pair := Prod.mk.inj (Option.some.inj p.symm)
  have len : runner.length = 32 := by rw [runner_bytes.1,List.length_ofFn]
  rw [eq,terminalBytes,List.drop_left' len,List.take_left' len,← terminal_layout.2.2.2] at order
  rw [order,show keccak (queryBytes batch) = expectedId from receipt_eq.1] at tag
  exact ⟨pair.1,pair.2,order,tag⟩

/-- With the common checker retained, the entire batch-specific filter
reduces to one exact 64-byte comparison. In particular the nonzero test
is discharged by the concrete query computation. -/
theorem terminal_iff :
    ReleaseStream.validate wire f batch = some d ↔
      ReleaseStream.check wire f = some d ∧ f.registers = terminalBytes := by
  rw [ReleaseStream.validate_iff]
  constructor
  · rintro ⟨ok,id,lo,_⟩
    have hi := of_decide_eq_true (ReleaseStream.registered_iff d |>.mpr id)
    obtain ⟨a,b⟩ := halves ok
    rw [a] at hi
    rw [b,host_eq,← runner_bytes.1] at lo
    exact ⟨ok,by rw [terminalBytes,← lo,← hi,List.take_append_drop]⟩
  · rintro ⟨ok,eq⟩
    obtain ⟨a,_,q,c⟩ := paired ok eq
    refine ⟨ok,a,?_,?_⟩
    · rw [q,queryBytes,List.drop_left' List.length_ofFn,V33.Guest.outputBytes_eq]
    rw [c]
    intro h
    exact receipt_eq.2 (NativeChain.Boundary.ofFn_eq (List.cons.inj h).2)

/-- Carry the CLI statement through the verifier's actual input slots.
The 128-word leading region belongs only to the Unified terminal. -/
theorem observed_terminal (ok : ReleaseStream.validate wire f batch = some d) :
    V33.NativeRoute.observed job d.tr.answer ∧ d.value = List.ofFn key ++ runner ∧
    f.carrier = typed expectedId ∧
    ∀ i : Fin 8, d.a.stream[128 + 3*(10+i.val)]? = cli[i.val]? := by
  obtain ⟨h,eq⟩ := terminal_iff.mp ok
  obtain ⟨id,low,out,tag⟩ := paired h eq
  have v := ReleaseStream.verified h
  refine ⟨(V33.NativeRoute.observed_iff id (low.trans (congrArg regs statement_eq.symm))).mpr
    matched,out.trans terminal_layout.2.2.2,tag,?_⟩
  intro i
  have slot := v.copies i
  have e := congrArg (fun xs : Words => xs[i.val]?) v.output
  rw [raw,low,List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)] at e
  rw [List.getElem?_ofFn,dite_eq_left (by omega)] at e
  rw [slot,e,cli_words.1,List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]

/-- Exact decimal rendering from tools/cli. The expected text covers
all sixteen words and the newline. No u32 truncation of parsed numbers. -/
def line (vs : Words) : Buf :=
  ("Result: " ++ String.intercalate ", " (vs.map fun x => toString x.toNat) ++ "\n").toUTF8.data.toList.map
    UInt8.toBitVec

/-- Pin both public serializations before joining the two observations. -/
def sameFields (a : GuestSample.Input) (log : Buf) : Bool :=
  decide (a.preimage = publicWire ∧ a.fields = packed ∧ a.host = List.ofFn statement ∧
    a.registers = runner ∧ log = line cli)

theorem decoded_fields : GuestSample.extract publicWire packed = batch := by
  apply V33.Guest.encoded_eq
  · apply NativeChain.Boundary.ofFn_eq
    decide +kernel
  · apply NativeChain.Boundary.ofFn_eq
    decide +kernel
  · decide +kernel

/-- A content check for the public tape, additional to the header and
length checks. No uniqueness property of a digest is used. -/
def tapeHash := bytes32 0xbc10f72f20f5018388ba1bd7c038f11c5401af7ce6b5483d38dc0e106782cc29

open V33.Guest.Metadata (Fields wireTime)
variable {image text : ByteArray} {a : GuestSample.Input} {log : Buf}
  {m : Fields} {rest : Words}

def check (image text : ByteArray) (a : GuestSample.Input) (log : Buf) :
    Option (Fields × Words) :=
  if V33.Group4.Guest.accepts image text = true ∧ sameFields a log = true ∧
      a.tape.length = 15544 ∧ (hashVector a.tape).toList = List.ofFn tapeHash then
    (HistoryProjection.inspect image a.tape).filter fun z => decide (wireTime z.1 = 1001)
  else none

theorem evidence (ok : check image text a log = some (m,rest)) :
    V33.Group4.Guest.accepts image text = true ∧ sameFields a log = true ∧
    a.tape.length = 15544 ∧ keccak a.tape = tapeHash ∧
    HistoryProjection.inspect image a.tape = some (m,rest) ∧ wireTime m = 1001 := by
  rw [check,Option.ite_none_right_eq_some,Option.filter_eq_some_iff] at ok
  obtain ⟨⟨inv,g,len,h⟩,p,q⟩ := ok
  exact ⟨inv,g,len,digest_eq h,p,of_decide_eq_true q⟩

/-- Derive the coordinator's check from the independently constructed
batch and the tape metadata. The check is not a premise here. -/
theorem sample (ok : check image text a log = some (m,rest)) :
    GuestSample.check image a = some ⟨batch,m,rest⟩ ∧
    a.host = outputBytes batch ∧ wordsOf a.registers = some (List.ofFn (regs statement)) ∧
    log = line (List.ofFn (regs (outputStatement batch)) ++ List.ofFn blank) := by
  obtain ⟨_,same,_,_,p,q⟩ := evidence ok
  unfold sameFields at same
  obtain ⟨outer,inner,host,file,l⟩ := of_decide_eq_true same
  refine ⟨?_,host.trans host_eq.symm,file ▸ runner_bytes.2.1,?_⟩
  · rw [GuestSample.check,p]
    simp only [Option.bind_eq_bind,Option.bind_some,outer,inner,decoded_fields,
      ← layouts.2.1,preimage_eq,host_eq,host,file,runner_bytes.1,q]
    exact ite_eq_left ⟨trivial,trivial,trivial,trivial,rfl,rfl⟩
  rw [l,statement_eq,← cli_words.1]

theorem tape_fields (ok : check image text a log = some (m,rest)) :
    let ws := V33.Guest.Boot.batchHeader ++ V33.Guest.Metadata.reply m rest
    wordsOf a.tape = some ws ∧ ws.length = 3886 ∧ rest.length = 3837 ∧
    ws.take 10 = [1,8,5757,0,0,0,16777216,0,0,0] ∧
    m 27 ++ m 26 = (1001 : BitVec 64) := by
  obtain ⟨_,_,len,_,p,q⟩ := evidence ok
  have bytes := V33.Guest.JobTape.split_iff.mp (HistoryProjection.inspect_sound p).2.1
  have size (xs : Words) : (bytesOf xs).length = 4 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (NC4.Sparse.le x ++ bytesOf xs).length = _
      rw [List.length_append,ih,List.length_cons,show (NC4.Sparse.le x).length = 4 by rfl]
      omega
  rw [← bytes,size] at len
  dsimp only
  rw [← bytes,NC4.Sparse.words_bytes]
  simp only [List.length_append,V33.Guest.Metadata.reply,List.length_cons,List.length_ofFn,
    show V33.Guest.Boot.batchHeader.length = 10 by rfl] at len ⊢
  exact ⟨trivial,by omega,by omega,rfl,q⟩

theorem report_eq {x : GuestSample.Report} (ok : check image text a log = some (m,rest))
    (other : GuestSample.check image a = some x) :
    x.b = batch ∧ x.f = m ∧ x.rest = rest := by
  cases Option.some.inj (other.symm.trans (sample ok).1)
  exact ⟨rfl,rfl,rfl⟩

/-- On RV32 the oracle returns four low/high limb pairs, including
the boolean and content mode. Repack only this one-block, full-pubdata
profile, preserving the chain ID and gas cap from the tape. -/
def configAt (ws : Words) : Option Buf :=
  match ws.take 10 with
  | [1,8,c0,c1,0,0,g0,g1,0,0] =>
    some (be 32 (c1 ++ c0).toNat ++ be 32 0 ++ be 32 (g1 ++ g0).toNat ++ be 32 0)
  | _ => none

theorem public_fields (ok : check image text a log = some (m,rest)) :
    ∃ ws, wordsOf a.tape = some ws ∧ ws.length = 3886 ∧ configAt ws = some configWire ∧
      a.fields = V33.Guest.Source.packed batch false ∧
      a.preimage = List.ofFn batch.prior ++ List.ofFn batch.next ++
        List.ofFn (keccak configWire) ++ List.ofFn (keccak a.fields) ∧
      List.ofFn (keccak a.preimage) = a.host ∧
      a.host = bytesOf (cli.take 8) ∧ a.registers = a.host := by
  obtain ⟨wsRead,n,_,shape,_⟩ := tape_fields ok
  have result := (evidence ok).2.1
  unfold sameFields at result
  obtain ⟨p,f,h,r,_⟩ := of_decide_eq_true result
  refine ⟨_,wsRead,n,?_,?_⟩
  · rw [configAt,shape]
    decide +kernel
  rw [p,f,h,r,layouts.2.2.1,config_hash,packed_hash,public_hash,← runner_bytes.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Supply only the part of validation that is specific to these
fields. The common verifier still has to accept the very same files. -/
theorem verifier_join (ok : check image text a log = some (m,rest)) :
    let b := GuestSample.extract a.preimage a.fields
    ((direct (outputStatement b)).drop 100).take 32 = a.host ∧
    V33.NativeRoute.Finalized.decode (direct (outputStatement b)) = some ([value],[]) ∧
    (ReleaseStream.validate wire f b = some d ↔
      ReleaseStream.check wire f = some d ∧ f.registers = a.registers ++ List.ofFn key) := by
  have same := (evidence ok).2.1
  unfold sameFields at same
  obtain ⟨p,q,h,r,_⟩ := of_decide_eq_true same
  dsimp only
  rw [p,q,decoded_fields,h,r,← runner_bytes.1,field_wire.2.2.2.1]
  exact ⟨field_wire.2.2.2.2.2.1,field_wire.2.2.2.2.2.2,terminal_iff⟩

open V33.Guest.Exit in
theorem at_exit {s : RV.State} {x : GuestSample.Report}
    (ok : check image text a log = some (m,rest))
    (other : GuestSample.check image a = some x) (done : fullOutput s x.b) :
    checkOutput job s = true ∧ HistoryProjection.registerId s = expectedId ∧
    log = line (List.ofFn (result s 10) ++ List.ofFn (result s 18)) ∧
    a.host = bytesOf (List.ofFn (result s 10)) := by
  rw [(report_eq ok other).1] at done
  have low := done.2.1.trans (congrArg regs statement_eq)
  obtain ⟨_,host,_,l⟩ := sample ok
  refine ⟨(checkOutput_iff job s).mpr ⟨done,matched⟩,?_,?_,?_⟩
  · rw [HistoryProjection.registerId,low,regs_bytes,query_hash]
  · rw [l,done.2.1,done.2.2]
  rw [host,host_eq,low,regs_bytes]

theorem reject_guest_as_terminal {f : ReleaseStream.Files}
    (guest : f.registers = bytesOf cli) (wire : Buf) :
    ReleaseStream.validate wire f batch = none := by
  cases e : ReleaseStream.validate wire f batch with
  | none => rfl
  | some _ => exact (terminal_layout.2.1 ((terminal_iff.mp e).2.symm.trans guest)).elim

theorem wrong_log (wrong : log ≠ line cli) :
    check image text a log = none := by
  cases h : check image text a log with
  | none => rfl
  | some pair =>
    obtain ⟨u,v⟩ := pair
    have g := (evidence h).2.1
    unfold sameFields at g
    exact (wrong (of_decide_eq_true g).2.2.2.2).elim

/-- Controls that need no input files. The two different byte orders
in the Rust hash fields and the returned register words are intentional. -/
theorem rejected :
    runner.reverse ≠ runner ∧
    (cli.take 8).flatMap (fun w => be 4 w.toNat) ≠ runner ∧
    be 32 (value.toNat / 256) ≠ runner ∧
    runner ++ List.ofFn key ≠ List.ofFn key ++ runner ∧
    (cli.set 15 1).take 8 = cli.take 8 ∧ (cli.set 15 1).drop 8 ≠ List.ofFn blank ∧
    packed.set 47 0 ≠ packed ∧ packed.set 303 0 ≠ packed := by decide +kernel

private def readBytes (path : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile path).data.toList.map UInt8.toBitVec

def load (dir : System.FilePath) : IO GuestSample.Input := do
  return ⟨← readBytes (dir / "words.le32"),← readBytes (dir / "preimage.bin"),
    ← readBytes (dir / "packed.bin"),← readBytes (dir / "public-input.bin"),
    ← readBytes (dir / "registers.bin")⟩

/-- The canonical public capture has one 'Result' line, terminated by LF.
Both the sample decoder and this client read the same buffers. -/
def replayFiles (image text dir cliLog : System.FilePath) : IO Bool := do
  let img ← IO.FS.readBinFile image
  let code ← IO.FS.readBinFile text
  let input ← load dir
  let resultLog ← readBytes cliLog
  let some (fields,rest) := check img code input resultLog | return false
  let some r := GuestSample.check img input | return false
  return decide (List.ofFn fields = List.ofFn r.f ∧ rest = r.rest ∧
    V33.Guest.Source.packed r.b true = packed ∧
    direct (outputStatement r.b) = callBytes ∧
    V33.NativeRoute.Finalized.decode callBytes = some ([value],[]) ∧
    V33.Guest.typedBytes r.b = typed expectedId)

/-- Read-only regression on the captured data. In particular, the last
upper register is changed while leaving the entire runner file alone. -/
def regress (image text dir cliLog : System.FilePath) : IO Bool := do
  unless ← replayFiles image text dir cliLog do return false
  let a ← load dir
  let l ← readBytes cliLog
  let invalid := fun (b : GuestSample.Input) => !(sameFields b l)
  let fieldsRejected := invalid {a with fields := a.fields.set 47 0} &&
    invalid {a with fields := a.fields.set 303 0} &&
    invalid {a with fields := a.fields.dropLast} &&
    invalid {a with preimage := a.preimage.drop 32 ++ a.preimage.take 32} &&
    invalid {a with preimage := a.preimage.set 64 0} &&
    invalid {a with host := a.host.reverse} &&
    invalid {a with registers := bytesOf cli} &&
    invalid {a with registers := a.registers.dropLast} &&
    invalid {a with registers := (cli.take 8).flatMap (fun w => be 4 w.toNat)}
  let logsRejected := !(sameFields a (line (cli.take 8))) &&
    !(sameFields a (line (cli.set 8 1))) && !(sameFields a (line (cli.set 15 1))) &&
    !(sameFields a (line (cli ++ [0])))
  let img ← IO.FS.readBinFile image
  let code ← IO.FS.readBinFile text
  let changed := {a with tape := a.tape.dropLast ++ [a.tape.getLast?.getD 0 ^^^ 1]}
  return fieldsRejected && logsRejected && (check img code changed l).isNone

#print axioms bytes32
#print axioms bytes32_eq
#print axioms batch
#print axioms configWire
#print axioms packed
#print axioms configRoot
#print axioms outputRoot
#print axioms publicWire
#print axioms value
#print axioms statement
#print axioms expectedId
#print axioms layouts
#print axioms priority_hash
#print axioms config_hash
#print axioms packed_hash
#print axioms public_hash
#print axioms query_hash
#print axioms preimage_eq
#print axioms statement_eq
#print axioms host_eq
#print axioms receipt_eq
#print axioms cli
#print axioms runner
#print axioms cli_words
#print axioms runner_bytes
#print axioms job
#print axioms matched
#print axioms project_guest
#print axioms callBytes
#print axioms field_wire
#print axioms pending
#print axioms finalized
#print axioms bank
#print axioms baseRead
#print axioms slot_values
#print axioms base_iff
#print axioms stopped_iff
#print axioms of_execution
#print axioms terminalBytes
#print axioms terminal_layout
#print axioms terminal_iff
#print axioms observed_terminal
#print axioms line
#print axioms sameFields
#print axioms decoded_fields
#print axioms tapeHash
#print axioms check
#print axioms evidence
#print axioms sample
#print axioms tape_fields
#print axioms report_eq
#print axioms configAt
#print axioms public_fields
#print axioms verifier_join
#print axioms at_exit
#print axioms reject_guest_as_terminal
#print axioms wrong_log
#print axioms rejected
#print axioms load
#print axioms replayFiles
#print axioms regress

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SampleCrosscheck
