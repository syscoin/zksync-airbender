import NativeHostBase

/-! SYSCOIN. Non-riscv32 tower multiplication. Evaluate each temporary
at the source width. Preserve the direction and order of the six outer
Karatsuba products and the non-residue applied to the third diagonal. -/
set_option autoImplicit false
namespace RetainedEpilogue.Unified.Host.Tower
open NC4.Sidecar (Word)
open NC4.Sidecar.Coef (addWord subWord)
open Ext (Elem packed)

abbrev Pair := Word × Word

def plus (x y : Pair) : Pair := (addWord x.1 y.1,addWord x.2 y.2)
def minus (x y : Pair) : Pair := (subWord x.1 y.1,subWord x.2 y.2)
def times11 (w : Word) := Host.mul w (Host.fromWord 11)

def product (x y : Pair) : Pair :=
  let v0 := Host.mul x.1 y.1
  let v1 := Host.mul x.2 y.2
  let sum := addWord x.2 x.1
  let tmp := addWord y.1 y.2
  let imag := subWord (subWord (Host.mul sum tmp) v0) v1
  (addWord v0 (times11 v1),imag)

def twist (x : Pair) : Pair := (addWord x.1 (times11 x.2),addWord x.2 x.1)

def a (x : Elem) : Pair := (x 0,x 1)
def b (x : Elem) : Pair := (x 2,x 3)
def c (x : Elem) : Pair := (x 4,x 5)

def join (x y z : Pair) : Elem := packed (fun i => match i.val with
  | 0 => x.1
  | 1 => x.2
  | 2 => y.1
  | 3 => y.2
  | 4 => z.1
  | _ => z.2)

def mul (x y : Elem) : Elem :=
  let aa := product (a x) (a y)
  let bb := product (b x) (b y)
  let cc := product (c x) (c y)
  let t1 := product (plus (b y) (c y)) (plus (b x) (c x))
  let t1 := plus (twist (minus (minus t1 bb) cc)) aa
  let t3 := product (plus (a y) (c y)) (plus (a x) (c x))
  let t3 := minus (plus (minus t3 aa) bb) cc
  let t2 := product (plus (a y) (b y)) (plus (a x) (b x))
  let t2 := plus (minus (minus t2 aa) bb) (twist cc)
  join t1 t2 t3

theorem split_join (x y z : Pair) :
    a (join x y z) = x ∧ b (join x y z) = y ∧ c (join x y z) = z :=
  ⟨rfl, rfl, rfl⟩

#print axioms split_join
end RetainedEpilogue.Unified.Host.Tower
