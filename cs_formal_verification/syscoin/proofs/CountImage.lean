import CountBlock

/-!
SYSCOIN. Exact instruction windows of the two pinned recursion ROMs.
A register snapshot here starts just before the four chain words are read.
The postcondition ends when x10 holds the packed word, before the store.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
namespace V33.Counter.Image
open RV Block
open Guest.Exit (atPC)

inductive Program | unified | bridge
  deriving DecidableEq

namespace Program

def start : Program → Word
  | .unified => 0xbfe4
  | .bridge => 0x5654

def bad : Program → Word
  | .unified => 0xc1a8
  | .bridge => 0x5814

def stop : Program → Word
  | .unified => 0xc0e0
  | .bridge => 0x574c

def words : Program → List Word
  | .unified => [
    0x05cba503, 0x00f00593, 0x1aa5ee63, 0x0000c5b7, 0x0cf58593, 0x00a5d5b3,
    0x0015f593, 0x1a058463, 0x555555b7, 0x00155613, 0x55558593, 0x00b675b3,
    0x40b505b3, 0x33333637, 0x33360613, 0x0025d693, 0x00c5f5b3, 0x00c6f633,
    0x00c585b3, 0x0045d613, 0x0f0f16b7, 0x00c585b3, 0xf0f68613, 0x00c5f5b3,
    0x00859613, 0x00c58633, 0x050ba583, 0x01061693, 0x00d60633, 0x01865613,
    0x00900713, 0x40c706b3, 0x04812f03, 0x04412f83, 0x04012483, 0x03c12903,
    0x03812983, 0x03412a03, 0x03012a83, 0x02c12b03, 0x12b6e263, 0x054ba683,
    0x00c585b3, 0x40b70733, 0x10d76a63, 0x058ba603, 0x00158593, 0x00d586b3,
    0x00a00593, 0x40d585b3, 0x0ec5ee63, 0x0cc12583, 0x6a412703, 0x00e585b3,
    0x00c68633, 0x0ec5e463, 0x00001637, 0x07060613, 0x00c10633, 0x00459593,
    0xe60106b7, 0x00a5e533, 0x00d56533]
  | .bridge => [
    0x47ce2503, 0x00f00593, 0x1aa5ec63, 0x0000c5b7, 0x0cf58593, 0x00a5d5b3,
    0x0015f593, 0x1a058263, 0x555555b7, 0x00155613, 0x55558593, 0x00b675b3,
    0x40b505b3, 0x33333637, 0x33360613, 0x0025d693, 0x00c5f5b3, 0x00c6f633,
    0x00c585b3, 0x0045d613, 0x0f0f16b7, 0x00c585b3, 0xf0f68613, 0x00c5f5b3,
    0x00859613, 0x00c58633, 0x470e2583, 0x01061693, 0x00d60633, 0x01865613,
    0x00900713, 0x40c706b3, 0x05812f03, 0x05412f83, 0x05012483, 0x04c12903,
    0x04812983, 0x04412a03, 0x04012a83, 0x03c12b03, 0x12b6e063, 0x474e2683,
    0x00c585b3, 0x40b70733, 0x10d76863, 0x478e2603, 0x00158593, 0x00d586b3,
    0x00a00593, 0x40d585b3, 0x0ec5ec63, 0x09812583, 0x2a812703, 0x00e585b3,
    0x00c68633, 0x0ec5e263, 0x7ff10613, 0x77160613, 0x00459593, 0xe60106b7,
    0x00a5e533, 0x00d56533]

open Block.Move in
def ops (p : Program) : List Move :=
  let u := p == .unified
  let b : Reg := if u then 23 else 28
  [
    load 10 b (if u then 92 else 1148), imm .add 11 0 15,
    trap .ltu 11 10 (if u then 444 else 440), upper 11 0xc000, imm .add 11 11 207,
    bin .srl 11 11 10, imm .and 11 11 1, trap .eq 11 0 (if u then 424 else 420),
    upper 11 0x55555000, imm .srl 12 10 1, imm .add 11 11 1365, bin .and 11 12 11,
    bin .sub 11 10 11, upper 12 0x33333000, imm .add 12 12 819, imm .srl 13 11 2,
    bin .and 11 11 12, bin .and 12 13 12, bin .add 11 11 12, imm .srl 12 11 4,
    upper 13 0xf0f1000, bin .add 11 11 12, imm .add 12 13 0xffffff0f, bin .and 11 11 12,
    imm .sll 12 11 8, bin .add 12 11 12, load 11 b (if u then 80 else 1136),
    imm .sll 13 12 16, bin .add 12 12 13, imm .srl 12 12 24, imm .add 14 0 9,
    bin .sub 13 14 12, load 30 2 (if u then 72 else 88),
    load 31 2 (if u then 68 else 84), load 9 2 (if u then 64 else 80),
    load 18 2 (if u then 60 else 76), load 19 2 (if u then 56 else 72),
    load 20 2 (if u then 52 else 68), load 21 2 (if u then 48 else 64),
    load 22 2 (if u then 44 else 60), trap .ltu 13 11 (if u then 292 else 288),
    load 13 b (if u then 84 else 1140), bin .add 11 11 12, bin .sub 14 14 11,
    trap .ltu 14 13 (if u then 276 else 272), load 12 b (if u then 88 else 1144),
    imm .add 11 11 1, bin .add 13 11 13, imm .add 11 0 10, bin .sub 11 11 13,
    trap .ltu 11 12 (if u then 252 else 248), load 11 2 (if u then 204 else 152),
    load 14 2 (if u then 1700 else 680), bin .add 11 11 14, bin .add 12 13 12,
    trap .ltu 11 12 (if u then 232 else 228)] ++
    (if u then [upper 12 0x1000, imm .add 12 12 112, bin .add 12 2 12]
     else [imm .add 12 2 2047, imm .add 12 12 1905]) ++
    [imm .sll 11 11 4, upper 13 0xe6010000, bin .or 10 11 10, bin .or 10 10 13]

def loaded (p : Program) (rom : Word → BitVec 8) : Bool :=
  atPC rom p.start p.ops.length == p.words && read rom p.bad 4 == 0xc0001073

theorem decoded (p : Program) : p.words.map RV.decode =
    p.ops.map fun i => some i.instr := by cases p <;> rfl

theorem legal (p : Program) : valid p.bad p.ops p.start = true := by
  cases p <;> decide +kernel

theorem execute (p : Program) {s : State} (atEntry : s.pc = p.start)
    (image : p.loaded s.rom = true) :
    RV.run p.ops.length s = if pass p.ops s then some (result p.ops s) else none := by
  simp only [loaded,Bool.and_eq_true,beq_iff_eq] at image
  apply correct _ _ p.bad
  · rw [atEntry]; exact p.legal
  · rw [code,atEntry,image.1,p.decoded]
  · rw [image.2]; rfl

#print axioms decoded
#print axioms legal
#print axioms execute
end Program
end V33.Counter.Image
