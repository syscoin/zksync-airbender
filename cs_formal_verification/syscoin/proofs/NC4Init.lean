import NC4Sticky

/-! SYSCOIN. After both independent builders finish, any two published
tables satisfying their original node equations give the same answers
for every cap and every query, including misses. This abstracts away
thread scheduling. The premise requires complete tables in fixed order. -/
set_option autoImplicit false
namespace NC4.Sidecar.Setup
variable {u b : Anchor} {c : Compress} {t : Cache}

structure Ready (u b : Anchor) (c : Compress) (t : Cache) : Prop where
  machine : Filled u c (WIDTH-16) t.unified
  delegation : Filled b c (WIDTH-16) t.blake

theorem serial_ready (u b : Anchor) (c : Compress) : Ready u b c (builtin u b c) :=
  ⟨table_full _ _, table_full _ _⟩

theorem Ready.caps (h : Ready u b c t) :
    cap t.unified = cap (table u c) ∧ cap t.blake = cap (table b c) := by
  constructor
  · apply (caps_equal _ _).mpr
    intro i hi
    exact unique h.machine (table_full _ _) _ (by omega) (by unfold WIDTH; omega)
  · apply (caps_equal _ _).mpr
    intro i hi
    exact unique h.delegation (table_full _ _) _ (by omega) (by unfold WIDTH; omega)

theorem Ready.same_sibling (h : Ready u b c t) (q : Query) :
    sibling t q = sibling (builtin u b c) q := by
  by_cases a : Allowed q
  · obtain ⟨_,_,lo,hi,_⟩ := exact_window a
    have m := unique h.machine (table_full _ _) (address q) (by omega) hi
    have d := unique h.delegation (table_full _ _) (address q) (by omega) hi
    simp only [sibling, builtin, h.caps.1, h.caps.2, m, d] <;> rfl
  · simp only [sibling, a, ite_false]

/-- Covers both encoding and decoding. Each next request can depend on
the value just recovered. No assumption that the two caps differ. -/
theorem Ready.same_walk {R : Type} (h : Ready u b c t) (enc : Bool)
    (bad : Word → Word) (p : Plan R) (s : Cursor.State) :
    Cursor.execute t enc bad p s =
    Cursor.execute (builtin u b c) enc bad p s := by
  induction p generalizing s with
  | done a => rfl
  | reject => rfl
  | read v next ih => simp only [Cursor.execute, ih]
  | infer tail next ih => simp only [Cursor.execute, ih]
  | cache q next ih => simp only [Cursor.execute, h.same_sibling q, ih]

#print axioms serial_ready
#print axioms Ready.caps
#print axioms Ready.same_sibling
#print axioms Ready.same_walk
end NC4.Sidecar.Setup
