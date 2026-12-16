import GuestConfig
import Proven.KernelRfl

/-!
SYSCOIN. Enter the first block's metadata query on the registered guest.
This path reloads the count and transaction gas limit from the preceding
header. Replay from the previously proved count point, so these are the
actual loaded bytes rather than assumptions on an unrelated RAM.
-/
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000

namespace V33.Guest.Metadata
open RV V33.Guest.Exit V33.Guest.Boot

def zeroHead : Program :=
  block 0x120254 [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00357693,
    0x00163713, 0x0016b693, 0x00d766b3, 0x00068663, 0x00050693,
    0x0300006f] ++
  block 0x1202ac [
    0x00367793, 0xffc67713, 0x00078e63] ++
  block 0x1202d0 [
    0x08070863, 0x010107b7, 0x0ff5f593, 0x10178793, 0x02f585b3,
    0x04000793, 0x04f66a63, 0x03f00613]

def zeroEnd : Program :=
  block 0x12033c [
    0x02000613, 0x02c77863, 0x01077613, 0x04061a63, 0x00877613,
    0x06061463, 0x00477713, 0x00070463] ++
  block 0x120360 [
    0x00c12083, 0x00812403, 0x01010113, 0x00008067]

def prepare : Program :=
  block 0x02ec64 [
    0x00103537, 0xa0050513, 0x00a10933, 0x00080537, 0x20010593,
    0x00080637, 0x78060613, 0x00c10db3, 0x00a58a33, 0x20010513,
    0x10000613, 0x00000593, 0x20010a93, 0x5bcf10ef] ++
  zeroHead ++ zeroLine ++ zeroLine ++ zeroLine ++ zeroLine ++ zeroEnd ++
  block 0x02ec9c [
    0x58012023, 0x58012223, 0x58012423, 0x58012623, 0x58012823,
    0x58012a23, 0x58012c23, 0x58012e23, 0x00200b93, 0x3d7a00a3,
    0x3c0a2423, 0x3c0a2623, 0x400a2023, 0x440a2a23, 0x460a2c23,
    0x460a2e23, 0x4a0a2023, 0x1ff00513, 0x4a0a2223, 0x4a0a2823,
    0x4a0a2a23, 0x4caa1023, 0x5a012023, 0x5a012423, 0x30012023,
    0x0146d537, 0x3c23f5b7, 0x2c550513, 0x78658593, 0xb27d8637,
    0xc003c6b7, 0xe9260613, 0x7dc68693, 0x40a12023, 0x40b12223,
    0x40c12423, 0x40d12623, 0x53b60537, 0x3b2785b7, 0x0e550513,
    0x2ca58593, 0x04d90637, 0x70a486b7, 0xa7b60613, 0x55d68693,
    0x40a12823, 0x40b12a23, 0x40c12c23, 0x40d12e23, 0x42012023,
    0x50010513, 0x400a2223, 0x420a2423, 0x420a2623, 0x440a2823,
    0x08000613, 0x00000593, 0x4d4f10ef] ++
  zeroHead ++ zeroLine ++ zeroLine ++ zeroEnd ++
  block 0x02ed84 [
    0x12012503, 0x0e912e23, 0x00051463] ++
  block 0x02ed94 [
    0x11412023, 0x12412503, 0x01855513, 0x00ad6533, 0x00051463] ++
  block 0x02edac [
    0x00000993, 0x00002cb7, 0x01990cb3, 0x00002637, 0x28060513,
    0x001035b7, 0xa0058593, 0x00b105b3, 0x00a58533, 0x10a12223,
    0x00001537, 0x82650513, 0x10a12e23, 0x005dd537, 0x167715b7,
    0xde450513, 0x0ea12823, 0x5b258513, 0x0ea12623, 0x04000537,
    0x100085b7, 0xfff50513, 0x0ea12423, 0x00558593, 0x0eb12223,
    0x27f1c537, 0x10cb85b7, 0x53a50513, 0x0ea12023, 0xa0258513,
    0x0ca12e23, 0x335b1537, 0x200035b7, 0x75350513, 0x0ca12c23,
    0x93558513, 0x0ca12a23, 0x00100513, 0x00100913, 0x00b51513,
    0x10a12623, 0xff860493, 0x00007537, 0x00150513, 0x0ea12c23,
    0x00008537, 0x00650513, 0x0ea12a23, 0x00010537, 0x00850513,
    0x0ca12823, 0x00000593, 0x11812423, 0x1e912e23, 0x1fa12823,
    0x40070537]

def queryOK (image : ByteArray) : Bool :=
  headerOK image && loaded (Group4.Guest.rom image) prepare

/-- Registers just before the ID and empty request length are written
to 0x7c0. The ISA models writes as no-ops. Check their operands here. -/
def query (s : State) : Bool :=
  s.pc == 0x2ee8c && s.getReg 2 == 0x22f8c00 &&
    s.getReg 10 == 0x40070000 && s.getReg 19 == 0 && s.getReg 18 == 1

theorem prepare_trace (s : State) (rest : List Word) :
    ((replay (headerCode ++ prepare) (setupHeader s rest)).map query).getD false = true := by
  kernel_rfl

theorem prepare_cost : inputCost (headerCode ++ prepare) = 10 := by decide +kernel

def beforeQuery (image : ByteArray) (rest : List Word) : State :=
  (Exit.run 318 (afterHeader image rest)).getD (afterHeader image rest)

theorem to_query {image : ByteArray} (ok : queryOK image) (rest : List Word) :
    Exit.run 318 (afterHeader image rest) = some (beforeQuery image rest) ∧
    (beforeQuery image rest).input = rest ∧ query (beforeQuery image rest) := by
  have head := (read_config (Bool.and_eq_true_iff.mp ok).1 rest).1
  simp only [queryOK,headerOK,countOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨initial,loads⟩,count⟩,tail⟩,more⟩ := ok
  obtain ⟨r,wait⟩ := before initial loads (batchHeader ++ rest)
  let s := atRead image (batchHeader ++ rest)
  have trace := prepare_trace s rest
  rw [header_eq wait] at trace
  cases step : replay (headerCode ++ prepare) s with
  | none => simp [step,s] at trace
  | some t =>
    rw [step,Option.map_some,Option.getD_some] at trace
    have localCode : loaded s.rom (headerCode ++ prepare) := by
      simp only [s,wait.rom,loaded,headerCode,List.all_append,Bool.and_eq_true]
      exact ⟨⟨count,tail⟩,more⟩
    have total := run_join r (replay_run localCode step)
    rw [show waitSteps + (headerCode ++ prepare).length = 76076+318 by decide +kernel,
      run_append,head,Option.bind_some] at total
    have endEq : beforeQuery image rest = t := by rw [beforeQuery,total,Option.getD_some]
    rw [endEq]
    refine ⟨total,?_,trace⟩
    rw [remaining_input step,prepare_cost,wait.input]
    rfl

#print axioms prepare_trace
#print axioms prepare_cost
#print axioms to_query
end V33.Guest.Metadata
