import NativeUnified
import NC4Tail

/-! SYSCOIN. Raw Montgomery-word operations for the BabyBear Ext6 tower.
At rest u²=11, v³=1+u. Use unbounded Nat for intermediates. No field
axiom, irreducibility, hidden inverse oracle or host overflow assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace RetainedEpilogue.Unified.Ext
open NC4.Sidecar (Word Words)

def limb (n : Nat) : Word := BitVec.ofNat 32 (n % prime)

theorem limb_val (n : Nat) : (limb n).toNat = n % prime := by
  rw [limb,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact Nat.lt_trans (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)

def R := 2^32 % prime
def Rinv := 943718400

theorem radix : R = 268435454 ∧ R * Rinv % prime = 1 := by decide +kernel

/-- Wrapper keeps recursive field products eager in the interpreter. -/
structure Elem where
  vec : Array Word

def Elem.raw (x : Elem) : NC4.Sidecar.Tail := fun i => x.vec[i.val]?.getD 0

def packed (x : NC4.Sidecar.Tail) : Elem := ⟨Array.ofFn x⟩

theorem packed_raw (x : NC4.Sidecar.Tail) : (packed x).raw = x := by
  funext i
  simp [packed,Elem.raw]

instance : CoeFun Elem (fun _ => NC4.Sidecar.Tail) := ⟨Elem.raw⟩

def zero : Elem := packed (fun _ => 0)
def one : Elem := packed (fun i => if i.val == 0 then limb R else 0)
def equal (a b : Elem) := List.ofFn a == List.ofFn b
def add (a b : Elem) : Elem := packed (fun i => limb ((a i).toNat + (b i).toNat))
def sub (a b : Elem) : Elem := packed (fun i => limb ((a i).toNat + prime - (b i).toNat % prime))
def get (ws : Words) (j : Nat) : Elem := packed (fun i => atWord ws (6*j+i.val))

def toList (a : Elem) := List.ofFn a
def group (n : Nat) (ws : Words) : List Elem := (List.range n).map (fun j => get ws j)

/-- Keep input pairs as ordinary Nats. Apply a single Montgomery factor
to each product at the end of the operation. -/
abbrev Q := Nat × Nat
def fst2 (x : Elem) : Q := ((x 0).toNat,(x 1).toNat)
def snd2 (x : Elem) : Q := ((x 2).toNat,(x 3).toNat)
def trd2 (x : Elem) : Q := ((x 4).toNat,(x 5).toNat)
def mk (x y z : Q) : Elem := packed (fun i =>
  limb (match i.val with
  | 0 => x.1
  | 1 => x.2
  | 2 => y.1
  | 3 => y.2
  | 4 => z.1
  | _ => z.2))

def qmul (a b : Q) : Q := (a.1*b.1+11*a.2*b.2, a.1*b.2+a.2*b.1)
def plus (a b : Q) : Q := (a.1+b.1,a.2+b.2)
def minus (a b : Q) : Q := (a.1+prime-b.1%prime,a.2+prime-b.2%prime)
def nr (a : Q) : Q := (a.1+11*a.2,a.1+a.2)
def scale (n : Nat) (a : Q) : Q := (a.1*n%prime,a.2*n%prime)

def mul (x y : Elem) : Elem :=
  let a := fst2 x
  let b := snd2 x
  let c := trd2 x
  let d := fst2 y
  let e := snd2 y
  let f := trd2 y
  let r0 := plus (qmul a d) (nr (plus (qmul b f) (qmul c e)))
  let r1 := plus (plus (qmul a e) (qmul b d)) (nr (qmul c f))
  let r2 := plus (plus (qmul a f) (qmul b e)) (qmul c d)
  mk (scale Rinv r0) (scale Rinv r1) (scale Rinv r2)

/-- Fermat candidate, independently checked before any successful use. -/
def invBase (a : Nat) : Nat := Id.run do
  let mut x := a % prime
  let mut y := 1
  for i in [:31] do
    if (prime - 2).testBit i then y := y*x%prime
    x := x*x%prime
  return y

def inv2 (a : Q) := scale (invBase (a.1*a.1+prime-11*a.2*a.2%prime))
    (a.1,prime-a.2%prime)

def invCandidate (x : Elem) : Elem :=
  let a := fst2 x
  let b := snd2 x
  let c := trd2 x
  let h0 := minus (qmul a a) (nr (qmul c b))
  let h1 := minus (nr (qmul c c)) (qmul a b)
  let h2 := minus (qmul b b) (qmul a c)
  let d := plus (qmul a h0) (nr (plus (qmul c h1) (qmul b h2)))
  let z := scale (R*R) (inv2 d)
  mk (qmul z h0) (qmul z h1) (qmul z h2)

def inv (x : Elem) : Option Elem :=
  let y := invCandidate x
  if equal (mul x y) one then some y else none

def eqs : List Elem → List Elem
  | [] => [one]
  | c::cs =>
    let w := eqs cs
    w.flatMap fun p => let r := mul p c; [sub p r,r]

def dot (xs ys : List Elem) : Elem :=
  (xs.zip ys).foldl (fun acc xy => add acc (mul xy.1 xy.2)) zero

def horner (xs : List Elem) (base : Elem) :=
  xs.foldr (fun x acc => add x (mul acc base)) zero

theorem eqs_len (cs : List Elem) : (eqs cs).length = 2^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have helper (xs : List Elem) :
        (xs.flatMap fun p => let r := mul p c; [sub p r,r]).length = xs.length * 2 := by
      induction xs with
      | nil => rfl
      | cons x xs h => rw [List.flatMap_cons,List.length_append,h,List.length_cons]; simp; omega
    rw [eqs,helper,ih,List.length_cons,Nat.pow_succ]

open NC4.Sidecar.Coef (valid)

theorem limb_lt (n : Nat) : (limb n).toNat < 2013265921 := by
  rw [limb_val]
  exact Nat.mod_lt _ (by decide +kernel)

theorem add_valid (x y : Elem) : valid (add x y) := by
  rw [add,packed_raw]; exact fun _ => limb_lt _
theorem sub_valid (x y : Elem) : valid (sub x y) := by
  rw [sub,packed_raw]; exact fun _ => limb_lt _
theorem mul_valid (x y : Elem) : valid (mul x y) := by
  unfold mul mk
  dsimp only
  rw [packed_raw]
  exact fun _ => limb_lt _

theorem horner_valid (xs : List Elem) (b : Elem) : valid (horner xs b) := by
  cases xs with
  | nil => change valid zero; rw [zero,packed_raw]; intro i; exact Nat.zero_lt_succ _
  | cons x xs => exact add_valid _ _

#print axioms horner_valid
#print axioms eqs_len
#print axioms radix
#print axioms limb_val
end RetainedEpilogue.Unified.Ext
