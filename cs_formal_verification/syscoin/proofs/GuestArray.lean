import GuestKeccak

/-! Avoid building or appending a full List of millions of cells in the interpreter.
    Keep the exact GuestKeccak absorb and squeeze operations. -/
set_option autoImplicit false
namespace V33.Guest
open NC4.Sparse

def hashArray (x : Array Byte) : Vector Byte 32 :=
  let n := 136 - x.size % 136
  let ending : Buf := if n = 1 then [0x81] else [1] ++ List.replicate (n-2) 0 ++ [0x80]
  let input := x ++ ending.toArray
  let state := (List.range (input.size / 136)).foldl (absorb input) (Vector.replicate 25 0)
  Vector.ofFn (squeeze state)

theorem hashArray_eq (x : Array Byte) : hashArray x = hashVector x.toList := by
  have h (ys : Buf) : (x.toList ++ ys).toArray = x ++ ys.toArray := by
    apply Array.toList_inj.mp
    simp
  simp only [hashArray, hashVector, pad, Array.length_toList, h]

def byteView (x : ByteArray) : Array Byte :=
  x.data.map (fun b => BitVec.ofNat 8 b.toNat)

theorem hashBytes_eq (x : ByteArray) :
    hashArray (byteView x) = hashVector (x.data.toList.map (fun b => BitVec.ofNat 8 b.toNat)) := by
  simp [hashArray_eq,byteView]

#print axioms hashArray_eq
#print axioms hashBytes_eq
end V33.Guest
