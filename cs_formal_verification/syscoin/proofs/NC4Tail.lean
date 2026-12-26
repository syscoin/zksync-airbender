import NC4Stream

/-! SYSCOIN. Six raw Montgomery words, ordered 1,u,v,uv,v²,uv².
    Executable model for the non-riscv32 subtraction loop in the pinned
    native sidecar, including the wrapping underflow adjustment and the
    branch that leaves all coefficients explicit. The nonunit normalizer
    is supplied separately. See NC4TailField for the tower interpretation. -/
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace NC4.Sidecar.Coef

abbrev p : Nat := 2013265921
def valid (x : Tail) := ∀ i, (x i).toNat < p

def subWord (x y : Word) : Word :=
  let diff := x - y
  if x < y then diff + 2013265921 else diff

def addWord (x y : Word) : Word :=
  let s := x + y
  if 2013265921 ≤ s then s - 2013265921 else s

def sub (x y : Tail) : Tail := fun i => subWord (x i) (y i)
def add (x y : Tail) : Tail := fun i => addWord (x i) (y i)

def tail2 (q a b : Tail) := sub (sub (sub q a) a) b
def tail3 (q a b c : Tail) := sub (tail2 q a b) c

theorem sub_word {x y : Word} (hx : x.toNat < p) (hy : y.toNat < p) :
    (subWord x y).toNat = (x.toNat + p - y.toNat) % p := by
  have hp : (2013265921 : Word).toNat = p := rfl
  unfold subWord
  dsimp only
  simp only [BitVec.lt_def]
  split
  · rw [BitVec.toNat_add, BitVec.toNat_sub, hp]
    unfold p at *
    omega
  · rw [BitVec.toNat_sub]
    unfold p at *
    omega

theorem add_word {x y : Word} (hx : x.toNat < p) (hy : y.toNat < p) :
    (addWord x y).toNat = (x.toNat + y.toNat) % p := by
  have hp : (2013265921 : Word).toNat = p := rfl
  unfold addWord
  dsimp only
  simp only [BitVec.le_def, BitVec.toNat_add, hp]
  split
  · rw [BitVec.toNat_sub,BitVec.toNat_add,hp]
    unfold p at *
    omega
  · rw [BitVec.toNat_add]
    unfold p at *
    omega

variable {x y z q a b c : Tail}

theorem valid_sub (hx : valid x) (hy : valid y) : valid (sub x y) := by
  intro i
  rw [sub, sub_word (hx i) (hy i)]
  exact Nat.mod_lt _ (by decide)

theorem valid_add (hx : valid x) (hy : valid y) : valid (add x y) := by
  intro i
  rw [add, add_word (hx i) (hy i)]
  exact Nat.mod_lt _ (by decide)

theorem valid2 (hq : valid q) (ha : valid a) (hb : valid b) : valid (tail2 q a b) :=
  valid_sub (valid_sub (valid_sub hq ha) ha) hb

theorem valid3 (hq : valid q) (ha : valid a) (hb : valid b) (hc : valid c) :
    valid (tail3 q a b c) := valid_sub (valid2 hq ha hb) hc

theorem sub_eq (hx : valid x) (hy : valid y) (hz : valid z) :
    sub x y = z ↔ add y z = x := by
  rw [funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := add y z i), sub, add,
      sub_word (hx i) (hy i), add_word (hy i) (hz i)]
  have := hx i
  have := hy i
  have := hz i
  unfold p at *
  omega

theorem reassoc (hx : valid x) (hy : valid y) (hz : valid z) :
    add x (add y z) = add (add x y) z := by
  funext i
  apply BitVec.eq_of_toNat_eq
  rw [add,add_word (hx i) (valid_add hy hz i),add,add_word (hy i) (hz i),
      add,add_word (valid_add hx hy i) (hz i),add,add_word (hx i) (hy i),
      Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

theorem implicit_iff (q a b c : Tail) (hq : valid q) (ha : valid a)
    (hb : valid b) (hc : valid c) :
    tail2 q a b = c ↔ add a (add (add a b) c) = q := by
  rw [tail2,sub_eq (valid_sub (valid_sub hq ha) ha) hb hc,
      eq_comm,sub_eq (valid_sub hq ha) ha (valid_add hb hc),
      eq_comm,sub_eq hq ha (valid_add ha (valid_add hb hc)),reassoc ha hb hc]

theorem unit_iff (q a b c d : Tail) (hq : valid q) (ha : valid a)
    (hb : valid b) (hc : valid c) (hd : valid d) :
    tail3 q a b c = d ↔ add a (add (add (add a b) c) d) = q := by
  rw [tail3,sub_eq (valid2 hq ha hb) hc hd,eq_comm,
      implicit_iff q a b _ hq ha hb (valid_add hc hd),reassoc (valid_add ha hb) hc hd]

#print axioms sub_word
#print axioms add_word
#print axioms valid2
#print axioms valid3
#print axioms implicit_iff
#print axioms unit_iff
end NC4.Sidecar.Coef
