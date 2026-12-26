import NC4Setup

/-! The upper heap is finite. A lookup outside it uses the original anchor
    function, including beyond the last reachable leaf. The array stores each
    compressed digest by value so reading its eight words shares the work. -/
set_option autoImplicit false
namespace NC4.Sidecar.Setup

private abbrev Upper := Array (Vector Word 8)

private def view (a : Anchor) (xs : Upper) (i : Nat) : Digest :=
  match xs[i]? with
  | some v => fun j => v[j]
  | none => leaf a i

variable {α : Type}

private def put (a : Anchor) (c : Digest → Digest → α) (read : α → Digest) (xs : Upper) (n : Nat) : Upper :=
  let k := WIDTH-1-n
  let d := c (view a xs (2*k)) (view a xs (2*k+1))
  xs.setIfInBounds k (Vector.ofFn (read d))

private def upper (a : Anchor) (c : Digest → Digest → α) (read : α → Digest) (n : Nat) : Upper :=
  (List.range n).foldl (put a c read) (Array.replicate WIDTH (Vector.replicate 8 0))

private theorem view_set (a : Anchor) (xs : Upper) (k : Nat) (d : Digest)
    (hk : k < xs.size) (i : Nat) :
    view a (xs.setIfInBounds k (Vector.ofFn d)) i =
      if i = k then d else view a xs i := by
  by_cases h : i = k
  · subst i
    funext j
    simp [view,hk]
  · simp only [view,Array.getElem?_setIfInBounds,ite_eq_right (Ne.symm h),ite_eq_right h]

private theorem upper_spec (a : Anchor) (c : Digest → Digest → α) (read : α → Digest)
    (n : Nat) :
    (upper a c read n).size = WIDTH ∧ view a (upper a c read n) = build a (fun x y => read (c x y)) n := by
  induction n with
  | zero =>
    constructor
    · simp [upper]
    · funext i j
      simp only [upper,List.range_zero,List.foldl_nil,view,Array.getElem?_replicate,build]
      split <;> simp
  | succ n ih =>
    have step : upper a c read (n+1) = put a c read (upper a c read n) n := by
      simp only [upper,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step]
    constructor
    · simp only [put,Array.size_setIfInBounds,ih.1]
    · have bound : WIDTH-1-n < (upper a c read n).size := by
        rw [ih.1]
        unfold WIDTH
        omega
      funext i
      rw [put,view_set _ _ _ _ bound,ih.2]
      rfl

/-- Keep the arrays outside the returned function bodies. Otherwise Lean can
    eta-expand a Nodes-valued definition and rebuild the heap on each read.
    A concrete compression result also shares a digest across limb reads. -/
def arrayCacheBy (unified blake : Anchor) (c : Digest → Digest → α) (read : α → Digest) : Cache :=
  let u := upper unified c read (WIDTH-16)
  let b := upper blake c read (WIDTH-16)
  ⟨view unified u, view blake b⟩

theorem arrayCacheBy_eq (a b : Anchor) (c : Digest → Digest → α) (read : α → Digest) :
    arrayCacheBy a b c read = builtin a b (fun x y => read (c x y)) := by
  unfold arrayCacheBy builtin table
  dsimp only
  rw [(upper_spec a c read _).2,(upper_spec b c read _).2]

@[macro_inline] def arrayTable (a : Anchor) (c : Compress) : Nodes :=
  view a (upper a c id (WIDTH-16))

def arrayCache (unified blake : Anchor) (c : Compress) : Cache :=
  arrayCacheBy unified blake c id

private theorem upper_id (a : Anchor) (c : Compress) (n : Nat) :
    view a (upper a c id n) = build a c n := (upper_spec a c id n).2

theorem arrayTable_eq (a : Anchor) (c : Compress) : arrayTable a c = table a c :=
  by unfold arrayTable table; exact upper_id a c (WIDTH-16)

theorem arrayCache_eq (a b : Anchor) (c : Compress) : arrayCache a b c = builtin a b c :=
  arrayCacheBy_eq a b c id

#print axioms arrayCacheBy_eq
#print axioms arrayTable_eq
#print axioms arrayCache_eq
end NC4.Sidecar.Setup
