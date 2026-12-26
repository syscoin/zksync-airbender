import SHA4Prefix

namespace SHA4.Numbering
open Syscoin.SHA256Group4.E39610A6

def primesBelow (n : Nat) := (List.range n).filter (fun i => decide i.Prime)

theorem enumerated : primesBelow 312 = primeTable := by decide +kernel

theorem count : primeTable.length = 64 := by rfl

theorem members (n : Nat) : n ∈ primeTable ↔ n < 312 ∧ Nat.Prime n := by
  rw [← enumerated,primesBelow,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem prime_at (i : Fin 64) :
    Nat.Prime (primeTable[i.val]?.getD 0) := by
  have bound : i.val < primeTable.length := count.symm ▸ i.isLt
  rw [List.getElem?_eq_getElem bound,Option.getD_some]
  exact ((members _).mp (List.getElem_mem bound)).2

def squareSpec (n k : Nat) : Prop :=
  let a := if n < 4 then 1 else if n < 9 then 2 else if n < 16 then 3 else 4
  let q := a * 4294967296 + k
  0 < n ∧ a^2 ≤ n ∧ n < (a+1)^2 ∧ k < 4294967296 ∧
    q^2 ≤ n * 2^64 ∧ n * 2^64 < (q+1)^2

theorem iv_certificates : ∀ i : Fin 8,
    squareSpec (primeTable[i.val]?.getD 0) (Caller.stateWord (Packed.deserialize Prefix.iv) i).toNat := by
  unfold squareSpec
  decide +kernel

/-- Extending the primality search beyond 311 cannot add or remove any
    entry among the first 64 primes. -/
theorem first_primes (limit : Nat) (h : 312 ≤ limit) :
    (primesBelow limit).take 64 = primeTable := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  have eq := enumerated
  unfold primesBelow at eq ⊢
  rw [List.range_add,List.filter_append,eq]
  exact List.take_left (l₁ := primeTable)

/-- The floor of the d-th root of n is a and the floor after scaling by
    2^32 is q. The low 32 bits of q are precisely the fractional bits. -/
def RootBits (d n k : Nat) : Prop :=
  ∃ a : Nat, let q := a*2^32 + k
    a^d ≤ n ∧ n < (a+1)^d ∧ k < 2^32 ∧
    q^d ≤ n*2^(32*d) ∧ n*2^(32*d) < (q+1)^d

private theorem floor_unique {n d x y : Nat} (a : x^d ≤ n) (b : n < (x+1)^d)
    (c : y^d ≤ n) (e : n < (y+1)^d) : x = y := by
  rcases Nat.lt_trichotomy x y with xl|eq|yl
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left xl _) c)) b)
  · exact eq
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left yl _) a)) e)

theorem root_unique {n d x y : Nat} (a : RootBits d n x) (b : RootBits d n y) : x = y := by
  obtain ⟨i,hi,hi',_,hx,hx'⟩ := a
  obtain ⟨j,hj,hj',_,hy,hy'⟩ := b
  have eq := floor_unique hi hi' hj hj'
  have e := floor_unique hx hx' hy hy'
  rw [eq] at e
  exact Nat.add_left_cancel e

private theorem square_bits {n k : Nat} (ok : squareSpec n k) : RootBits 2 n k :=
  ⟨if n < 4 then 1 else if n < 9 then 2 else if n < 16 then 3 else 4,ok.2⟩

private theorem cube_bits {n k : Nat} (ok : cubeSpec n k) : RootBits 3 n k :=
  ⟨if n < 8 then 1 else if n < 27 then 2 else if n < 64 then 3
    else if n < 125 then 4 else if n < 216 then 5 else 6,ok.2⟩

theorem initial (i : Fin 8) :
    RootBits 2 (primeTable[i.val]?.getD 0) (Caller.stateWord (Packed.deserialize Prefix.iv) i).toNat :=
  square_bits (iv_certificates i)

theorem round_bits (i : Fin 64) :
    RootBits 3 (primeTable[i.val]?.getD 0) (Packed.constantAt i.val).toNat := by
  let g : Fin 16 := ⟨i.val/4,by omega⟩
  let j : Fin 4 := ⟨i.val%4,by omega⟩
  have idx : g.val * 4 + j.val = i.val := by dsimp [g,j]; omega
  have h := (Syscoin.SHA256Group4.E39610A6.table g j).2.2.2
  rw [idx,Selected.sameTable g j,show index g.val j.val = i.val from idx] at h
  have hc : Packed.constantAt i.val = constants i.val := by
    rw [Packed.constantAt,dite_eq_left i.isLt,constants]
    exact congrArg SHA4.table.get (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)
  rw [hc]
  exact cube_bits h

#print axioms enumerated
#print axioms first_primes
#print axioms prime_at
#print axioms root_unique
#print axioms initial
#print axioms round_bits

end SHA4.Numbering
