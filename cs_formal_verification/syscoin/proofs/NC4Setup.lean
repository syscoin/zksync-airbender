import Init

/-! Heap and exact setup selection at the NC4 word boundary.
    Airbender 06ce4450 full_statement_verifier/src/native_sidecar/setup.rs. -/
set_option autoImplicit false
namespace NC4.Sidecar

abbrev Word := BitVec 32
abbrev Byte := BitVec 8
abbrev Words := List Word
abbrev Digest := Fin 8 → Word

namespace Setup

abbrev WIDTH : Nat := 65536
abbrev Anchor := Nat → Byte
abbrev Nodes := Nat → Digest
abbrev Compress := Digest → Digest → Digest

/-- Word offset in anchor.as_chunks::<4>().0. -/
def wordPos (i : Nat) (j : Fin 8) := (i-WIDTH)*8 + j.val

def leaf (a : Anchor) (i : Nat) : Digest := fun j =>
  let k := wordPos i j * 4
  a (k+3) ++ a (k+2) ++ a (k+1) ++ a k

theorem anchor_bounds {i : Nat} (l : WIDTH ≤ i) (h : i < 2*WIDTH) (j : Fin 8) (k : Fin 4) :
    wordPos i j < WIDTH*8 ∧ wordPos i j * 4 + k.val < WIDTH*32 := by
  unfold wordPos
  omega

theorem leaf_byte (a : Anchor) (i : Nat) (j : Fin 8) (k : Fin 4) :
    (leaf a i j).extractLsb' (8*k.val) 8 = a (wordPos i j * 4 + k.val) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  simp only [leaf,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,decide_eq_true ht,Bool.true_and]
  repeat' split
  all_goals congr 2 <;> omega

theorem children {i : Nat} (l : 16 ≤ i) (h : i < WIDTH) :
    i < 2*i ∧ 2*i < 2*WIDTH ∧ i < 2*i+1 ∧ 2*i+1 < 2*WIDTH := by omega

/-- Start with the immutable anchor above the zeroed upper array, then visit
    each internal node in descending heap order. Unreachable cells are irrelevant. -/
def build (a : Anchor) (c : Compress) : Nat → Nodes
  | 0 => fun i => if i < WIDTH then fun _ => 0 else leaf a i
  | n+1 =>
    let old := build a c n
    let k := WIDTH-1-n
    fun i => if i = k then c (old (2*k)) (old (2*k+1)) else old i

structure Filled (a : Anchor) (c : Compress) (n : Nat) (t : Nodes) : Prop where
  base : ∀ i, WIDTH ≤ i → i < 2*WIDTH → t i = leaf a i
  upper : ∀ i, WIDTH-n ≤ i → i < WIDTH → t i = c (t (2*i)) (t (2*i+1))

theorem built (a : Anchor) (c : Compress) (n : Nat) (h : n ≤ WIDTH-16) :
    Filled a c n (build a c n) := by
  induction n with
  | zero =>
    constructor
    · intro i l _
      simp only [build, ite_eq_right (show ¬ (i < WIDTH) by omega)]
    · intro i l hi
      omega
  | succ n ih =>
    have ok := ih (by omega)
    have same (i : Nat) (l : WIDTH-1-n < i) :
        build a c (n+1) i = build a c n i := by
      simp only [build, ite_eq_right (show i ≠ WIDTH-1-n by omega)]
    constructor
    · intro i l hi
      rw [same _ (by omega),ok.base _ l hi]
    · intro i l hi
      rw [same (2*i) (by omega), same (2*i+1) (by omega)]
      by_cases eq : i = WIDTH-1-n
      · subst i
        simp only [build, ite_true]
      · rw [same _ (by omega),ok.upper _ (by omega) hi]

def table (a : Anchor) (c : Compress) := build a c (WIDTH-16)

theorem table_full (a : Anchor) (c : Compress) : Filled a c (WIDTH-16) (table a c) :=
  built a c _ (Nat.le_refl _)

/-- Any table satisfying the local equations has the same reachable nodes,
    even if the values of the 16 unused cells differ. -/
theorem unique {a : Anchor} {c : Compress} {t u : Nodes}
    (ht : Filled a c (WIDTH-16) t) (hu : Filled a c (WIDTH-16) u)
    (i : Nat) (l : 16 ≤ i) (h : i < 2*WIDTH) : t i = u i := by
  induction e : 2*WIDTH-i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hi : WIDTH ≤ i
    · rw [ht.base i hi h,hu.base i hi h]
    · rw [ht.upper i l (by omega),hu.upper i l (by omega)]
      rw [ih (2*WIDTH-2*i) (by omega) (2*i) (by omega) (by omega) rfl,
          ih (2*WIDTH-(2*i+1)) (by omega) (2*i+1) (by omega) (by omega) rfl]

/-- The cap is upper[16..32] flattened in heap order. -/
def flatten (t : Nodes) (n : Nat) : Words := (List.range n).flatMap fun i => List.ofFn (t (16+i))
def cap (t : Nodes) : Words := flatten t 16

theorem flat_step (t : Nodes) (n : Nat) :
    flatten t (n+1) = flatten t n ++ List.ofFn (t (16+n)) := by
  simp only [flatten,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

theorem flat_length (t : Nodes) (n : Nat) : (flatten t n).length = n*8 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flat_step,List.length_append,List.length_ofFn,ih,Nat.succ_mul]

theorem cap_length (t : Nodes) : (cap t).length = 128 := flat_length _ _

theorem digest_injective {x y : Digest} (eq : List.ofFn x = List.ofFn y) : x = y := by
  funext j
  have ex := congrArg (fun z => z[j.val]?) eq
  simpa only [List.getElem?_ofFn,dite_eq_left j.isLt,Option.some.injEq] using ex

theorem flat_eq (t u : Nodes) (n : Nat) :
    flatten t n = flatten u n ↔ ∀ i, i < n → t (16+i) = u (16+i) := by
  induction n with
  | zero => simp [flatten]
  | succ n ih =>
    rw [flat_step,flat_step]
    constructor
    · intro h
      obtain ⟨l,r⟩ := List.append_inj h (by rw [flat_length,flat_length])
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · exact digest_injective r
      · exact ih.mp l _ lt
    · intro h
      rw [ih.mpr (fun i hi => h i (by omega)),h n (by omega)]

theorem caps_equal (t u : Nodes) :
    cap t = cap u ↔ ∀ i, i < 16 → t (16+i) = u (16+i) := flat_eq _ _ _

structure Cache where
  unified : Nodes
  blake : Nodes

def builtin (unified blake : Anchor) (c : Compress) : Cache :=
  ⟨table unified c,table blake c⟩

structure Query where
  capWords : Words
  depth : Nat
  level : Nat
  index : Nat

def widthAt (level : Nat) : Nat := 2^(25-level)
def address (q : Query) := widthAt q.level + q.index

def Allowed (q : Query) : Prop :=
  q.depth = 21 ∧ 9 ≤ q.level ∧ q.level ≤ 20 ∧ q.capWords.length = 128 ∧
    q.index < widthAt q.level

instance (q : Query) : Decidable (Allowed q) := by unfold Allowed; infer_instance

/-- First exact cap wins, even if both full slices were equal. -/
def sibling (t : Cache) (q : Query) : Option Digest :=
  if Allowed q then
    if q.capWords = cap t.unified then some (t.unified (address q)) else
    if q.capWords = cap t.blake then some (t.blake (address q)) else none
  else none

theorem hit_iff (t : Cache) (q : Query) (d : Digest) :
    sibling t q = some d ↔ Allowed q ∧
    ((q.capWords = cap t.unified ∧ t.unified (address q) = d) ∨
      (q.capWords ≠ cap t.unified ∧ q.capWords = cap t.blake ∧ t.blake (address q) = d)) := by
  unfold sibling
  by_cases a : Allowed q
  · by_cases m : q.capWords = cap t.unified
    · simp only [a,m,ite_true,Option.some.injEq,true_and,ne_eq,not_true_eq_false,false_and,or_false]
    · simp only [a,m,ite_true,ite_false,ne_eq]
      by_cases n : q.capWords = cap t.blake <;> simp [n]
  · simp [a]

theorem miss_iff (t : Cache) (q : Query) :
    sibling t q = none ↔ ¬ Allowed q ∨
      (q.capWords ≠ cap t.unified ∧ q.capWords ≠ cap t.blake) := by
  unfold sibling
  by_cases a : Allowed q
  · by_cases m : q.capWords = cap t.unified
    · simp [a,m]
    · simp only [a,m,ite_true,ite_false,ne_eq]
      by_cases n : q.capWords = cap t.blake <;> simp [n]
  · simp [a]

theorem exact_window {q : Query} (h : Allowed q) :
    widthAt q.level ≤ address q ∧ address q < 2 * widthAt q.level ∧
    32 ≤ address q ∧ address q < 2*WIDTH ∧
    (WIDTH ≤ address q ↔ q.level = 9) := by
  obtain ⟨_,lo,hi,_,ix⟩ := h
  have wl : 32 ≤ widthAt q.level :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 25-q.level by omega)
  have wh : widthAt q.level ≤ WIDTH :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 25-q.level ≤ 16 by omega)
  unfold address
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  by_cases eq : q.level = 9
  · rw [eq]
    exact ⟨fun _ => rfl,fun _ => Nat.le_add_right _ _⟩
  · have upper : widthAt q.level ≤ 32768 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 25-q.level ≤ 15 by omega)
    unfold WIDTH
    omega

theorem window_complete (c : Words) (hc : c.length = 128) (l : Nat) (lo : 9 ≤ l) (hi : l ≤ 20)
    (i : Nat) (a : widthAt l ≤ i) (b : i < 2*widthAt l) :
    ∀ j, (Allowed ⟨c,21,l,j⟩ ∧ address ⟨c,21,l,j⟩ = i) ↔ j = i-widthAt l := by
  intro j
  constructor
  · rintro ⟨_,e⟩
    dsimp only [address] at e
    omega
  · rintro rfl
    refine ⟨⟨rfl,lo,hi,hc,?_⟩,?_⟩ <;> dsimp only [address] <;> omega

theorem reach {t : Cache} {q : Query} {d : Digest} (h : sibling t q = some d) :
    (32 ≤ address q ∧ address q < WIDTH ∧ 10 ≤ q.level ∧ q.level ≤ 20) ∨
    (WIDTH ≤ address q ∧ address q < WIDTH*2 ∧ q.level = 9 ∧
      ∀ j : Fin 8, ∀ k : Fin 4, wordPos (address q) j * 4 + k.val < WIDTH*32) := by
  have a := ((hit_iff t q d).mp h).1
  obtain ⟨_,_,l,u,e⟩ := exact_window a
  by_cases top : WIDTH ≤ address q
  · exact Or.inr ⟨top,by omega,e.mp top,fun j k => (anchor_bounds top u j k).2⟩
  · have nine := a.2.1
    exact Or.inl ⟨l,by omega,by omega,a.2.2.1⟩

/-- Equal anchor bytes at the used offsets suffice, without assuming
    anything about bytes beyond either fixed file. -/
def SameAnchor (a b : Anchor) := ∀ i, i < WIDTH*32 → a i = b i

theorem change_anchor {a b : Anchor} {c : Compress} {n : Nat} {t : Nodes}
    (ab : SameAnchor a b) (ht : Filled a c n t) : Filled b c n t := by
  refine ⟨?_,ht.upper⟩
  intro i l h
  rw [ht.base i l h]
  funext j
  have last := (anchor_bounds l h j 3).2
  change wordPos i j * 4 + 3 < WIDTH * 32 at last
  unfold leaf
  dsimp only
  rw [ab _ last,ab _ (by omega),ab _ (by omega),ab _ (by omega)]

def SameNodes (u v : Nodes) := ∀ i, 16 ≤ i → i < 2*WIDTH → u i = v i

theorem same_cap {u v : Nodes} (eq : SameNodes u v) : cap u = cap v :=
  (caps_equal u v).mpr fun i hi => eq _ (by omega) (by unfold WIDTH; omega)

theorem same_hit {u v : Cache} (hu : SameNodes u.unified v.unified)
    (hb : SameNodes u.blake v.blake) (q : Query) : sibling u q = sibling v q := by
  unfold sibling
  by_cases h : Allowed q
  · obtain ⟨_,_,l,r,_⟩ := exact_window h
    rw [same_cap hu,same_cap hb,hu _ (by omega) r,hb _ (by omega) r]
  · simp [h]

theorem pinned {a b a' b' : Anchor} (u : SameAnchor a a') (v : SameAnchor b b')
    (c : Compress) (q : Query) :
    sibling (builtin a b c) q = sibling (builtin a' b' c) q :=
  same_hit (unique (change_anchor u (table_full a c)) (table_full a' c))
           (unique (change_anchor v (table_full b c)) (table_full b' c)) q

#print axioms anchor_bounds
#print axioms leaf_byte
#print axioms children
#print axioms table_full
#print axioms unique
#print axioms cap_length
#print axioms caps_equal
#print axioms hit_iff
#print axioms miss_iff
#print axioms exact_window
#print axioms window_complete
#print axioms reach
#print axioms same_hit
#print axioms pinned

end Setup
end NC4.Sidecar
