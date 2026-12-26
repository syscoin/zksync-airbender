import GuestCount
import Proven.KernelRfl

/-!
SYSCOIN. The two registered 5757 jobs have one block, followed by
an 8-word response common to the batch. This path ends after
checking its length, before dispatching any application work.
-/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace V33.Guest.Boot
open RV V33.Guest.Exit

def batchHeader : List Word := [1,8,5757,0,0,0,16777216,0,0,0]

def configTail : Program :=
  block 0x02eb54 [
    0x00458593, 0x7c059073, 0x7c051073, 0x7c001673, 0x0240e5b7,
    0x54958593, 0x01e00513, 0x00061463] ++
  block 0x02eb78 [
    0x7c0016f3, 0x10d12c23, 0x0240e6b7, 0x56768693, 0x00e61463] ++
  block 0x02eb90 [
    0x00200713, 0x7c0017f3, 0x10f12a23, 0x00e61463] ++
  block 0x02eba4 [
    0x00300793, 0x7c001773, 0x00f61463] ++
  block 0x02ebb4 [
    0x7c0017f3, 0x00f76833, 0x02080063] ++
  block 0x02ebdc [
    0x10012823, 0x00400713, 0x00e61463] ++
  block 0x02ebec [
    0x00500713, 0x7c0017f3, 0x12f12223, 0x00e61463] ++
  block 0x02ec00 [
    0x00600713, 0x7c001d73, 0x00e61463] ++
  block 0x02ec10 [
    0x7c001c73, 0x00700713, 0x01f00513, 0x00068593, 0x00e61463] ++
  block 0x02ec28 [
    0x7c0016f3, 0x0fec7713, 0x0240e5b7, 0xde458593, 0x01700513,
    0x00070463] ++
  block 0x02ec44 [
    0x100c3713, 0x0016b693, 0x00e6f6b3, 0x00069463] ++
  block 0x02ec58 [
    0x00800513, 0x00a60463]

def headerCode : Program := countCode ++ configTail

def headerOK (image : ByteArray) : Bool :=
  countOK image && loaded (Group4.Guest.rom image) configTail

def setupHeader (s : State) (rest : List Word) : State :=
  { s with
    pc := 0x2eb4c
    input := batchHeader ++ rest
    regFile := fun i => if i = 2 then 0x22f8c00 else if i = 14 then 1 else s.regFile i }

theorem header_eq {s : State} {image : ByteArray} {rest : List Word}
    (h : Waiting image (batchHeader ++ rest) s) : setupHeader s rest = s := by
  have reg : (setupHeader s rest).regFile = s.regFile := by
    funext i
    simp only [setupHeader]
    split_ifs
    · subst i; exact h.sp.symm
    · subst i; exact h.one.symm
    · rfl
  change { s with
    pc := 0x2eb4c, input := batchHeader ++ rest, regFile := (setupHeader s rest).regFile } = s
  rw [reg,← h.input,← h.pc]

/-- The count is at sp+288. The chain ID halves are not adjacent in
little-endian order on the stack, so check their addresses separately.
The high word of the per-transaction gas limit remains in x26. -/
def decodedHeader (s : State) : Bool :=
  s.pc == 0x2ec64 && s.getReg 2 == 0x22f8c00 &&
    read s.mem countAddress 4 == 1 && s.getReg 12 == 8 &&
    read s.mem 0x22f8d18 4 == 5757 && read s.mem 0x22f8d14 4 == 0 &&
    read s.mem 0x22f8d10 4 == 0 &&
    read s.mem 0x22f8d24 4 == 16777216 && s.getReg 26 == 0 && s.getReg 24 == 0

theorem headerTrace (s : State) (rest : List Word) :
    ((replay headerCode (setupHeader s rest)).map decodedHeader).getD false = true := by kernel_rfl

theorem header_cost : inputCost headerCode = 10 := by decide +kernel

def afterHeader (image : ByteArray) (rest : List Word) : State :=
  (Exit.run 76076 (boot image (batchHeader ++ rest))).getD (boot image (batchHeader ++ rest))

theorem read_config {image : ByteArray} (ok : headerOK image) (rest : List Word) :
    Exit.run 76076 (boot image (batchHeader ++ rest)) = some (afterHeader image rest) ∧
    (afterHeader image rest).input = rest ∧
    decodedHeader (afterHeader image rest) := by
  simp only [headerOK,countOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨initial,loads⟩,count⟩,tail⟩ := ok
  obtain ⟨r,wait⟩ := before initial loads (batchHeader ++ rest)
  let s := atRead image (batchHeader ++ rest)
  have trace := headerTrace s rest
  rw [header_eq wait] at trace
  cases step : replay headerCode s with
  | none => simp [step,s] at trace
  | some t =>
    rw [step,Option.map_some,Option.getD_some] at trace
    have localCode : loaded s.rom headerCode := by
      simp only [s,wait.rom,loaded,headerCode,List.all_append,Bool.and_eq_true]
      exact ⟨count,tail⟩
    have total : Exit.run 76076 (boot image (batchHeader ++ rest)) = some t :=
      run_join r (replay_run localCode step)
    have endEq : afterHeader image rest = t := by rw [afterHeader,total,Option.getD_some]
    rw [endEq]
    refine ⟨total,?_,trace⟩
    rw [remaining_input step,header_cost,wait.input]
    rfl

/-- Read each machine field in its current location. The encoded chains
use a fixed 32-byte big-endian word for each field, as in ChainConfig::hash. -/
def machineConfig (s : State) : Buf :=
  be 32 ((read s.mem 0x22f8d14 4).toNat * 2^32 + (read s.mem 0x22f8d18 4).toNat) ++
  be 32 (read s.mem 0x22f8d10 4).toNat ++
  be 32 ((s.getReg 26).toNat * 2^32 + (read s.mem 0x22f8d24 4).toNat) ++
  be 32 (s.getReg 24).toNat

theorem config_bytes {s : State} (ok : decodedHeader s) :
    machineConfig s = V33.Guest.config := by
  simp only [decodedHeader,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,lo⟩,hi⟩,fri⟩,gasLo⟩,gasHi⟩,mode⟩ := ok
  rw [machineConfig,lo,hi,fri,gasLo,gasHi,mode]
  rfl

theorem config_in_statement {image : ByteArray} (ok : headerOK image)
    (rest : List Word) (b : Batch) :
    preimage keccak b =
      List.ofFn b.prior ++ List.ofFn b.next ++
      List.ofFn (keccak (machineConfig (afterHeader image rest))) ++
      List.ofFn (keccak (out b)) := by
  rw [config_bytes (read_config ok rest).2.2]
  rfl

#print axioms config_bytes
#print axioms config_in_statement
#print axioms header_eq
#print axioms headerTrace
#print axioms header_cost
#print axioms read_config
end V33.Guest.Boot
