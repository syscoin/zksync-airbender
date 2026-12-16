import NativeUnifiedExt

/-! SYSCOIN. Header-side register and PC factors of
produce_initial_permutation_product_separate_contributions.
External challenge limbs already use raw Montgomery representation.
Numerical register indices, halfwords and timestamp limbs require
conversion. The returned pair is in read, write order. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words)
open Ext

structure Cell where
  word : Word
  low : Word
  high : Word

def cell (hdr : Words) (off : Nat) : Cell :=
  ⟨atWord hdr off,atWord hdr (off+1),atWord hdr (off+2)⟩

def register (hdr : Words) (i : Nat) := cell hdr (128+3*i)
def finalPC (hdr : Words) := cell hdr 224
def initialPC : Cell := ⟨0,4,0⟩

def halves (w : Word) : Nat × Nat := (w.toNat % 65536,w.toNat / 65536)

def numeral (n : Nat) : Elem :=
  packed fun i => if i.val = 0 then limb (n*R) else 0

def timestampLimb (w : Word) := numeral (reduceRaw w).toNat

def addr (ext : Words) (i : Nat) :=
  add (numeral 0) (mul (get ext 0) (numeral i))

def withTime (ext : Words) (a : Elem) (c : Cell) :=
  let v := add a (mul (get ext 2) (timestampLimb c.low))
  add v (mul (get ext 3) (timestampLimb c.high))

def withValue (ext : Words) (a : Elem) (c : Cell) :=
  let v := add a (mul (get ext 4) (numeral (halves c.word).1))
  add v (mul (get ext 5) (numeral (halves c.word).2))

def firstRegister (ext : Words) (i : Nat) :=
  add (addr ext i) (get ext 6)

def lastRegister (ext : Words) (i : Nat) (c : Cell) :=
  add (withValue ext (withTime ext (addr ext i) c) c) (get ext 6)

def pcTerm (ext : Words) (c : Cell) :=
  add (withTime ext (withValue ext (numeral 2) c) c) (get ext 6)

def multiplyRows (factor : Nat → Elem) :=
  (List.range 32).foldl (fun p i => mul p (factor i)) one

def readRegisters (hdr : Words) :=
  multiplyRows fun i => lastRegister (externalWords hdr) i (register hdr i)

def writeRegisters (hdr : Words) :=
  multiplyRows (firstRegister (externalWords hdr))

def initialProducts (hdr : Words) : Elem × Elem :=
  let ext := externalWords hdr
  let write := mul (writeRegisters hdr) (pcTerm ext initialPC)
  let read := mul (readRegisters hdr) (pcTerm ext (finalPC hdr))
  (read,write)

theorem read_write (hdr : Words) :
    (initialProducts hdr).1 = mul (readRegisters hdr) (pcTerm (externalWords hdr) (finalPC hdr)) ∧
    (initialProducts hdr).2 = mul (writeRegisters hdr) (pcTerm (externalWords hdr) initialPC) :=
  ⟨rfl,rfl⟩

#print axioms read_write
end RetainedEpilogue.Unified.Statement
