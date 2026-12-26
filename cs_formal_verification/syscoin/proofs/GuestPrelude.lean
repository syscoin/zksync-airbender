import GuestStack
import Proven.KernelRfl

/-!
SYSCOIN. Restore the stack, set up the allocator and issue the two
guest CSR writes. Decode every instruction on the concrete control path
before the read. The release app.bin selects both code and constant data.
-/
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 1600000

namespace V33.Guest.Boot
open RV V33.Guest.Exit

def zeroLine : Program :=
  block 0x1202f0 [
    0x00b6a023, 0x00b6a223, 0x00b6a423, 0x00b6a623, 0x00b6a823,
    0x00b6aa23, 0x00b6ac23, 0x00b6ae23, 0x02b6a023, 0x02b6a223,
    0x02b6a423, 0x02b6a623, 0xfc070713, 0x02b6a823, 0x02b6aa23,
    0x02b6ac23, 0x02b6ae23, 0x04068693, 0xfae66ce3]

def preludeCode : Program :=
  block 0x11d0bc [
    0x00c12083, 0x00812403, 0x01010113, 0x00008067] ++
  block 0x11c8a0 [
    0x02421537, 0x00050513, 0x02421637, 0x00060613, 0x40a60633,
    0x001515b7, 0x00058593, 0x00c12083, 0x00812403, 0x01010113,
    0x0340006f] ++
  block 0x11c8fc [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00a5e6b3,
    0x0036f693, 0x02068863] ++
  block 0x11c944 [
    0x04000693, 0x12d66463] ++
  block 0x11ca70 [
    0x00050693, 0x6180006f] ++
  block 0x11d08c [
    0x02000713, 0x02e67e63, 0x01067713, 0x08071263, 0x00867713,
    0x0a071663, 0x00467713, 0x0c071263, 0x00267713, 0x0c071a63,
    0x00167613, 0x0e061263, 0x00c12083, 0x00812403, 0x01010113,
    0x00008067] ++
  block 0x02ea90 [
    0x030ea0ef] ++
  block 0x118ac0 [
    0xfe010113, 0x00112e23, 0x00812c23, 0x00912a23, 0x01212823,
    0x01312623, 0x01412423, 0x01512223, 0x02010413, 0x02421a37,
    0x000a0a13, 0x02600937, 0x00090913, 0xffb00513, 0x000a2823,
    0x000a2023, 0x000a2223, 0x000a2423, 0x000a2623, 0x1d256463,
    0x3be009b7, 0x00098993, 0x1b397e63, 0x41298ab3, 0x10800513,
    0x1aaae863, 0x00100513, 0x00a92023, 0x00490493, 0x10000613,
    0x00048513, 0x00000593, 0x714070ef] ++
  block 0x120254 [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00357693,
    0x00163713, 0x0016b693, 0x00d766b3, 0x00068663, 0x00050693,
    0x0300006f] ++
  block 0x1202ac [
    0x00367793, 0xffc67713, 0x00078e63] ++
  block 0x1202d0 [
    0x08070863, 0x010107b7, 0x0ff5f593, 0x10178793, 0x02f585b3,
    0x04000793, 0x04f66a63, 0x03f00613]
 ++
  zeroLine ++ zeroLine ++ zeroLine ++ zeroLine ++
  block 0x12033c [
    0x02000613, 0x02c77863, 0x01077613, 0x04061a63, 0x00877613,
    0x06061463, 0x00477713, 0x00070463] ++
  block 0x120360 [
    0x00c12083, 0x00812403, 0x01010113, 0x00008067] ++
  block 0x118b44 [
    0xef8a8513, 0x00b00593, 0x009a2823, 0x00a5fc63, 0x04000593,
    0x02b57663] ++
  block 0x118b84 [
    0x08000593, 0x00b57863] ++
  block 0x118b98 [
    0x00155593, 0x00b565b3, 0x0025d613, 0x00c5e5b3, 0x0045d613,
    0x00c5e5b3, 0x0085d613, 0x00c5e5b3, 0x0105d613, 0x00c5e5b3,
    0x55555637, 0xfff5c593, 0x55560613, 0x0015d693, 0x00c6f633,
    0x333336b7, 0x40c585b3, 0x33368613, 0x0025d693, 0x00c5f5b3,
    0x00c6f633, 0x00c585b3, 0x0045d613, 0x0f0f16b7, 0x00c585b3,
    0xf0f68613, 0x010106b7, 0x00c5f5b3, 0x10168613, 0x02c585b3,
    0x0185d593, 0x01e00613, 0x40b60633, 0x00c55633, 0x00159593,
    0x40b60633, 0x04360593, 0x03f00613, 0x00c5e463, 0x03f00593,
    0x00259613, 0x00c90633, 0x00462683, 0x00460613, 0x00068e63] ++
  block 0x118c64 [
    0x02000693, 0x00d5e663, 0x00c00693, 0x0080006f] ++
  block 0x118c78 [
    0x00da06b3, 0x0006a703, 0x00100793, 0x00b795b3, 0x10890793,
    0x00b745b3, 0x00b6a023, 0x10092423, 0x10c92623, 0x00f62023,
    0x10a92823, 0x00390593, 0xfea9ae23, 0x10b92223, 0x01c12083,
    0x01812403, 0x01412483, 0x01012903, 0x00c12983, 0x00812a03,
    0x00412a83, 0x02010113, 0x00008067] ++
  block 0x02ea94 [
    0x580510ef] ++
  block 0x080014 [
    0xfd010113, 0x02112623, 0x02812423, 0x03010413, 0x00810513,
    0x081000ef] ++
  block 0x0808a8 [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00c12083,
    0x00812403, 0x01010113, 0x9d4ae06f] ++
  block 0x02ea98 [
    0x81010113, 0x7e112623, 0x7e812423, 0x7e912223, 0x7f212023,
    0x7d312e23, 0x7d412c23, 0x7d512a23, 0x7d612823, 0x7d712623,
    0x7d812423, 0x7d912223, 0x7da12023, 0x7bb12e23, 0x7f010413,
    0x001075b7, 0xb1058593, 0x40b10133, 0xf0017113, 0x00050493,
    0x00000513, 0x024215b7, 0x02058593, 0x0605a823, 0x0605aa23,
    0x0605ac23, 0x0605ae23, 0x00100713, 0x0605a023, 0x0605a223,
    0x0605a423, 0x0605a623, 0x08e5a023, 0x0805a223, 0x0805a423,
    0x0805a623, 0xdeadc637, 0xeef60613, 0x0805a823, 0x0805aa23,
    0x0805ac23, 0x0805ae23, 0x7c061073, 0x7c051073, 0x400705b7]

def addressesOK (s : State) : Bool :=
  s.pc == 0x2eb4c && s.getReg 2 == 0x22f8c00 && s.getReg 10 == 0 &&
    s.getReg 11 == 0x40070000 && s.getReg 12 == 0xdeadbeef && s.getReg 14 == 1

theorem addressTrace (s : State) :
    ((replay preludeCode (normalize s)).map addressesOK).getD false = true := by kernel_rfl

theorem silentTrace : silent preludeCode := by decide +kernel

structure Waiting (image : ByteArray) (tape : List Word) (s : State) : Prop where
  rom : s.rom = Group4.Guest.rom image
  input : s.input = tape
  pc : s.pc = 0x2eb4c
  sp : s.getReg 2 = 0x22f8c00
  zero : s.getReg 10 = 0
  tag : s.getReg 11 = 0x40070000
  sent : s.getReg 12 = 0xdeadbeef
  one : s.getReg 14 = 1

abbrev waitSteps := initSteps + 326

def atRead (image : ByteArray) (tape : List Word) : State :=
  (Exit.run waitSteps (boot image tape)).getD (boot image tape)

theorem before {image : ByteArray} (readyOK : layoutOK image)
    (codeOK : loaded (Group4.Guest.rom image) preludeCode) (tape : List Word) :
    Exit.run waitSteps (boot image tape) = some (atRead image tape) ∧
      Waiting image tape (atRead image tape) := by
  obtain ⟨r,init⟩ := relocate_all readyOK tape
  have trace := addressTrace (initialized image tape)
  rw [normalize_eq readyOK] at trace
  cases path : replay preludeCode (initialized image tape) with
  | none => simp [path] at trace
  | some t =>
    rw [path,Option.map_some,Option.getD_some] at trace
    have localCode : loaded (initialized image tape).rom preludeCode := by
      rw [init.copied.rom]
      exact codeOK
    have total : Exit.run waitSteps (boot image tape) = some t :=
      run_join r (replay_run localCode path)
    have endEq : atRead image tape = t := by rw [atRead,total,Option.getD_some]
    rw [endEq]
    simp only [addressesOK,Bool.and_eq_true,beq_iff_eq] at trace
    obtain ⟨⟨⟨⟨⟨pc,sp⟩,zero⟩,tag⟩,sent⟩,one⟩ := trace
    exact ⟨total,run_rom total,(unchanged_input silentTrace path).trans init.copied.input,
      pc,sp,zero,tag,sent,one⟩

#print axioms addressTrace
#print axioms silentTrace
#print axioms before
end V33.Guest.Boot
