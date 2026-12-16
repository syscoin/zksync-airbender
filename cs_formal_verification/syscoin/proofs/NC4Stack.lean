import NC4Path

/-! Positive path and pending-left-subtree invariants for a 25-bit WHIR
    setup tree. The model is relative to a consistent lower tree. Its upper
    nodes, selected by the exact setup cap, obey the frozen NC4 setup model. -/
set_option autoImplicit false
namespace NC4.Sidecar.Stack
open Setup Path

/-- The supplied lower tree and the cached table meet at the level-nine anchors. -/
structure Tree where
  c : Compress
  a : Anchor
  cache : Cache
  u : Nodes
  lower : Nodes
  chosen : Chosen cache u
  filled : Filled a c (WIDTH-16) u
  linked : ∀ p, WIDTH ≤ p → p < 2^25 →
    c (lower (2*p)) (lower (2*p+1)) = (if p < 2*WIDTH then u p else lower p)

variable {m : Tree} {i j l k : Nat}

def row (m : Tree) (l : Nat) : Nodes := if l < 9 then m.lower else m.u
def onPath (m : Tree) (i l : Nat) := row m l (addressAt i l)
def mate (m : Tree) (i l : Nat) := row m l (address (queryAt m.u i l))

theorem joins (m : Tree) (idx : i < 2^25) (hi : l < 21) :
    combine m.c i l (onPath m i l) (mate m i l) = onPath m i (l+1) := by
  by_cases lo : l < 9
  · have lt : l+1 ≤ 9 := by omega
    have wl : WIDTH ≤ widthAt (l+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ 25-(l+1) by omega)
    have wh : widthAt (l+1) ≤ 2^24 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 25-(l+1) ≤ 24 by omega)
    have limit := node_bounds idx (show l+1 ≤ 21 by omega)
    have bounds : WIDTH ≤ addressAt i (l+1) ∧ addressAt i (l+1) < 2^25 := by
      unfold addressAt
      generalize i >>> (l+1) = z at *
      omega
    have h := m.linked _ bounds.1 bounds.2
    have target : (if addressAt i (l+1) < 2*WIDTH
                   then m.u (addressAt i (l+1)) else m.lower (addressAt i (l+1))) =
        onPath m i (l+1) := by
      unfold onPath row
      by_cases below : l+1 < 9
      · have middle : 2*WIDTH ≤ widthAt (l+1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (show 17 ≤ 25-(l+1) by omega)
        have over : 2*WIDTH ≤ addressAt i (l+1) := Nat.le_trans middle (Nat.le_add_right _ _)
        rw [ite_eq_left below,ite_eq_right (Nat.not_lt.mpr over)]
      · have eq : l+1 = 9 := by omega
        have within : addressAt i (l+1) < 2*WIDTH := by
          unfold addressAt
          rw [eq] at limit ⊢
          change i >>> 9 < WIDTH at limit
          change WIDTH + (i >>> 9) < 2*WIDTH
          generalize i >>> 9 = z at limit ⊢
          omega
        rw [ite_eq_right below,ite_eq_left within]
    rw [target] at h
    change combine m.c i l (row m l (addressAt i l)) (row m l _) = _
    have order := parent_order m.u i l hi
    dsimp only at order
    have r : row m l = m.lower := ite_eq_left lo
    rw [r,combine]
    split
    · rename_i right
      rw [ite_eq_left right] at order
      rw [order.1,order.2]
      exact h
    · rename_i left
      rw [ite_eq_right left] at order
      rw [order.1,order.2]
      exact h
  · have later : ¬ l+1 < 9 := by omega
    simp only [onPath,mate,row,ite_eq_right lo,ite_eq_right later]
    exact combine_matches m.filled idx (by omega) hi

/-- Independent unshared path. Every step takes both nodes from the reference. -/
def plain (m : Tree) (i : Nat) : Nat → Digest
  | 0 => onPath m i 0
  | l+1 => combine m.c i l (plain m i l) (mate m i l)

theorem plain_node (m : Tree) (idx : i < 2^25) (hi : l ≤ 21) :
    plain m i l = onPath m i l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [plain,ih (by omega),joins m idx (by omega)]

def readCap (u : Nodes) (i : Nat) : Digest :=
  fun b => (cap u)[(i >>> 21)*8+b.val]?.getD 0

theorem top (m : Tree) (idx : i < 2^25) :
    readCap m.u i = onPath m i 21 := by
  have high : i >>> 21 < 16 := node_bounds idx (show 21 ≤ 21 by decide)
  funext b
  unfold readCap cap
  rw [flat_index m.u 16 _ high b]
  rfl

/-- The model stores pending items top-first, so the array-pop order is the list order. -/
structure Item where
  level : Nat
  hash : Digest

/-- Every pending item is the *left* sibling of the current query at its own level.
    The strict nesting places a bound on capacity independent of the query count. -/
inductive Good (m : Tree) (i : Nat) : Nat → List Item → Prop
  | nil (l : Nat) : Good m i l []
  | cons {l k : Nat} {v : Digest} {s : List Item}
      (idx : i < 2^25) (lo : l ≤ k) (hi : k < 21)
      (right : (i >>> k) &&& 1 = 1) (saved : v = mate m i k)
      (tail : Good m i (k+1) s) : Good m i l (⟨k,v⟩::s)

variable {s : List Item}

theorem Good.bound (h : Good m i l s) (lim : l ≤ 21) : s.length + l ≤ 21 := by
  induction h with
  | nil => simpa using lim
  | cons _ _ hi _ _ _ ih =>
    rw [List.length_cons]
    specialize ih hi
    omega

theorem Good.empty (h : Good m i 21 s) : s = [] := by
  have := h.bound (by decide)
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem Good.outside (h : Good m i l s) (outside : 2^25 ≤ i) : s = [] := by
  cases h with
  | nil => rfl
  | cons idx => omega

theorem shift_above (eq : i >>> l = j >>> l) (lo : l ≤ k) :
    i >>> k = j >>> k := by
  rw [← Nat.add_sub_of_le lo,Nat.shiftRight_add,Nat.shiftRight_add,eq]

theorem Good.change (h : Good m i l s) (eq : i >>> l = j >>> l)
    (inside : j < 2^25) : Good m j l s := by
  induction h with
  | nil => exact .nil _
  | cons _ lo hi right saved _ ih =>
    have above := shift_above eq lo
    apply Good.cons inside lo hi
    · rw [← above]; exact right
    · unfold mate queryAt; rw [← above]; exact saved
    · exact ih (shift_above eq (by omega))

theorem Good.advance (h : Good m i l s) (noPop : (s.map Item.level).head? ≠ some l) :
    Good m i (l+1) s := by
  cases h with
  | nil => exact .nil _
  | @cons _ k v tail idx lo hi right saved rest =>
    have ne : k ≠ l := fun e => noPop (congrArg some e)
    exact .cons idx (by omega) hi right saved rest

theorem Good.onLeft (h : Good m i l s) (left : (i >>> l) &&& 1 ≠ 1) :
    (s.map Item.level).head? ≠ some l := by
  cases h with
  | nil => simp
  | @cons _ k v s _ _ _ right =>
    change some k ≠ some l
    exact fun e => left (Option.some.inj e ▸ right)


theorem even_handoff (left : (i >>> l) &&& 1 ≠ 1)
    (toNext : j >>> l = (i >>> l)+1) :
    (j >>> l) &&& 1 = 1 ∧ ((j >>> l) ^^^ 1) = i >>> l ∧
      i >>> (l+1) = j >>> (l+1) := by
  have one (n : Nat) : n &&& 1 = n%2 := Nat.and_two_pow_sub_one_eq_mod n 1
  rw [one] at left
  rw [(sibling_side _).2,one,Nat.shiftRight_succ,Nat.shiftRight_succ,toNext]
  generalize i >>> l = n at left ⊢
  have newSide : (n+1)%2 = 1 := by omega
  rw [ite_eq_left newSide]
  omega

theorem Good.push (h : Good m i l s) (idx : i < 2^25) (hi : l < 21)
    (left : (i >>> l) &&& 1 ≠ 1) (toNext : j >>> l = (i >>> l)+1) :
    s.length < 21 ∧ Good m j 0 (⟨l,onPath m i l⟩::s) := by
  obtain ⟨right,actual,parent⟩ := even_handoff left toNext
  have inside : j < 2^25 := by
    have bound := node_bounds idx (show l+1 ≤ 21 by omega)
    rw [parent,Nat.shiftRight_eq_div_pow,widthAt,
      Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.pow_sub_mul_pow _ (by omega)] at bound
    exact bound
  have tail := h.advance (h.onLeft left)
  have count := tail.bound hi
  refine ⟨by omega,.cons inside (by omega) hi right ?_ (tail.change parent inside)⟩
  unfold onPath addressAt mate address queryAt
  simp only [actual]

theorem Good.pop {x : Item} (h : Good m i l (x::s)) (matchesLevel : x.level = l) :
    x.hash = mate m i l ∧ Good m i (l+1) s := by
  cases h with
  | @cons _ k _ _ _ _ _ _ saved rest =>
    change k = l at matchesLevel
    subst k
    exact ⟨saved,rest⟩

/-- Bit-for-bit OR of XORs on the duplicate slot. -/
def delta (a b : Digest) : Word :=
  (List.ofFn fun j => a j ^^^ b j).foldl (· ||| ·) 0

theorem delta_zero (a b : Digest) : delta a b = 0 ↔ a = b := by
  have allZero (xs : Words) (init : Word) :
      xs.foldl (· ||| ·) init = 0 ↔ init = 0 ∧ ∀ x ∈ xs, x = 0 := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      have clean : init ||| x = 0 ↔ init = 0 ∧ x = 0 := BitVec.or_eq_zero_iff
      rw [List.foldl_cons,ih,clean]
      simp only [List.forall_mem_cons,and_assoc]
  rw [delta,allZero]
  constructor
  · rintro ⟨_,h⟩
    funext j
    exact BitVec.xor_eq_zero_iff.mp (h _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro w hw
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hw
    exact BitVec.xor_eq_zero_iff.mpr rfl

#print axioms joins
#print axioms plain_node
#print axioms top
#print axioms Good.bound
#print axioms Good.outside
#print axioms Good.change
#print axioms Good.advance
#print axioms Good.push
#print axioms Good.pop
#print axioms delta_zero
end NC4.Sidecar.Stack
