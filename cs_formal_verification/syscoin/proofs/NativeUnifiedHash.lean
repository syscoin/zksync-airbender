import NativeUnified

/-! SYSCOIN. Executable value specification of the ten-round
BabyBear transcript. Block lengths are in words on this path.
A full block is only final when no words remain. -/
set_option autoImplicit false
namespace RetainedEpilogue.Unified.Blake
open NC4.Sidecar (Word Words)

def iv : Array UInt32 := #[
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def sigma : Array (Array Nat) := #[
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

def rotr (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

def mix (v : Array UInt32) (i j k l : Nat) (x y : UInt32) :=
  let a := v[i]?.getD 0 + v[j]?.getD 0 + x
  let d := rotr (v[l]?.getD 0 ^^^ a) 16
  let c := v[k]?.getD 0 + d
  let b := rotr (v[j]?.getD 0 ^^^ c) 12
  let a := a + b + y
  let d := rotr (d ^^^ a) 8
  let c := c + d
  let b := rotr (b ^^^ c) 7
  (((v.setIfInBounds i a).setIfInBounds j b).setIfInBounds k c).setIfInBounds l d

def compress (h m : Array UInt32) (count : Nat) (last : Bool) : Array UInt32 := Id.run do
  let mut v := h ++ iv
  v := v.setIfInBounds 12 (v[12]?.getD 0 ^^^ count.toUInt32)
  if last then v := v.setIfInBounds 14 (~~~ (v[14]?.getD 0))
  for s in sigma do
    let word := fun j : Nat => m[s[j]?.getD 0]?.getD 0
    v := mix v 0 4 8 12 (word 0) (word 1)
    v := mix v 1 5 9 13 (word 2) (word 3)
    v := mix v 2 6 10 14 (word 4) (word 5)
    v := mix v 3 7 11 15 (word 6) (word 7)
    v := mix v 0 5 10 15 (word 8) (word 9)
    v := mix v 1 6 11 12 (word 10) (word 11)
    v := mix v 2 7 8 13 (word 12) (word 13)
    v := mix v 3 4 9 14 (word 14) (word 15)
  return Array.ofFn fun i : Fin 8 =>
    h[i.val]?.getD 0 ^^^ v[i.val]?.getD 0 ^^^ v[i.val+8]?.getD 0

def absorb (seed : Array UInt32) (ws : Words) : Seed := Id.run do
  let m := (ws.map fun w => w.toNat.toUInt32).toArray
  let n := max 1 ((m.size + 15)/16)
  let mut h := seed
  for j in [:n] do
    let stop := min (16*(j+1)) m.size
    h := compress h (m.extract (16*j) stop) (4 * stop) (j+1 == n)
  return ⟨h.map UInt32.toBitVec⟩

def hashes : Hashes := {
  hash := absorb (iv.setIfInBounds 0 (0x6A09E667 ^^^ 0x01010000 ^^^ 32))
  chain := fun seed => absorb (Array.ofFn fun i => (seed i).toNat.toUInt32)
}

#print axioms hashes
end RetainedEpilogue.Unified.Blake
