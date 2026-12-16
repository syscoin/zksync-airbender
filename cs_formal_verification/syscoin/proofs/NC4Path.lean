import NC4Stream

/-! Heap indices at the cache request site, conditional on a fresh sibling
    being needed. This models one upward path without sharing stack entries. -/
set_option autoImplicit false
namespace NC4.Sidecar.Path
open Setup

def addressAt (index level : Nat) : Nat := widthAt level + (index >>> level)

def queryAt (u : Nodes) (index level : Nat) : Query :=
  ⟨cap u,21,level,(index >>> level) ^^^ 1⟩

theorem node_bounds {index level : Nat} (idx : index < 2^25) (hi : level ≤ 21) :
    index >>> level < widthAt level := by
  rw [Nat.shiftRight_eq_div_pow,widthAt,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      Nat.pow_sub_mul_pow _ (by omega)]
  exact idx

theorem sibling_side (n : Nat) :
    (n ^^^ 1) / 2 = n / 2 ∧
    (n ^^^ 1) = (if n &&& 1 = 1 then n-1 else n+1) := by
  have parent : (n ^^^ 1) / 2 = n / 2 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← Nat.testBit_succ,← Nat.testBit_succ,Nat.testBit_xor]
    have one : (1:Nat).testBit j.succ = false := by
      rw [Nat.testBit_succ]
      change (0:Nat).testBit j = false
      simp [Nat.testBit]
    rw [one,Bool.xor_false]
  have low : (n ^^^ 1) % 2 = (n%2 ^^^ 1) :=
    Nat.xor_mod_two_pow (n := 1)
  have side : n &&& 1 = n%2 := Nat.and_two_pow_sub_one_eq_mod n 1
  rw [side]
  refine ⟨parent,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with zero|one
  · rw [zero] at low ⊢
    change (n ^^^ 1) % 2 = 1 at low
    rw [ite_eq_right (by decide)]
    omega
  · rw [one] at low ⊢
    change (n ^^^ 1) % 2 = 0 at low
    rw [ite_eq_left rfl]
    omega

theorem allowed_iff (u : Nodes) {index level : Nat} (idx : index < 2^25) (hi : level < 21) :
    Allowed (queryAt u index level) ↔ 9 ≤ level := by
  refine ⟨fun h => h.2.1,fun lo => ⟨rfl,lo,Nat.le_of_lt_succ hi,cap_length _,?_⟩⟩
  apply Nat.xor_lt_two_pow (node_bounds idx (by omega))
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < 25-level by omega)

theorem halve {l : Nat} (hi : l < 21) : widthAt l = widthAt (l+1)*2 := by
  unfold widthAt
  rw [show 25-l = 25-(l+1)+1 by omega,Nat.pow_succ]

theorem parent_order (u : Nodes) (i l : Nat) (hi : l < 21) :
    let p := addressAt i (l+1)
    let self := addressAt i l
    let sib := address (queryAt u i l)
    if (i >>> l) &&& 1 = 1 then sib = 2*p ∧ self = 2*p+1
    else self = 2*p ∧ sib = 2*p+1 := by
  simp only [addressAt,queryAt,address,halve hi,Nat.shiftRight_succ,(sibling_side _).2]
  have side : (i >>> l) &&& 1 = (i >>> l)%2 := Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [side]
  generalize i >>> l = n
  split <;> omega

/-- An exact cap can select the second table only when the first differs. -/
def Chosen (t : Cache) (u : Nodes) :=
  u = t.unified ∨ (u = t.blake ∧ cap u ≠ cap t.unified)

theorem cached {t : Cache} {u : Nodes} (chosen : Chosen t u)
    {i l : Nat} (idx : i < 2^25) (low : 9 ≤ l) (hi : l < 21) :
    sibling t (queryAt u i l) = some (u (address (queryAt u i l))) := by
  apply (hit_iff ..).mpr
  refine ⟨(allowed_iff u idx hi).mpr low,?_⟩
  rcases chosen with rfl|⟨rfl,h⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨h,rfl,rfl⟩

theorem ordinary {t : Cache} (u : Nodes) (i l : Nat) (lo : l < 9) :
    sibling t (queryAt u i l) = none := by
  exact (miss_iff ..).mpr (Or.inl fun a => Nat.not_le_of_gt lo a.2.1)

def combine (c : Compress) (i l : Nat) (d other : Digest) : Digest :=
  if (i >>> l) &&& 1 = 1 then c other d else c d other

theorem combine_matches {a : Anchor} {c : Compress} {u : Nodes} (ok : Filled a c (WIDTH-16) u)
    {i l : Nat} (idx : i < 2^25) (lo : 9 ≤ l) (hi : l < 21) :
    combine c i l (u (addressAt i l)) (u (address (queryAt u i l))) =
    u (addressAt i (l+1)) := by
  have wl : 16 ≤ widthAt (l+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 25-(l+1) by omega)
  have wh : widthAt (l+1) ≤ 32768 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 25-(l+1) ≤ 15 by omega)
  have lim := node_bounds idx (show l+1 ≤ 21 by omega)
  have valid : WIDTH-(WIDTH-16) ≤ addressAt i (l+1) ∧ addressAt i (l+1) < WIDTH := by
    unfold WIDTH addressAt
    generalize i >>> (l+1) = n at lim ⊢
    omega
  rw [ok.upper _ valid.1 valid.2]
  have order := parent_order u i l hi
  dsimp only at order
  unfold combine
  split
  · rename_i right
    rw [ite_eq_left right] at order
    rw [order.1,order.2]
  · rename_i left
    rw [ite_eq_right left] at order
    rw [order.1,order.2]

/-- Model only a path asking for an external sibling at every cached level.
    Starting state is the exact anchor digest, before the level-nine call. -/
def ascend (t : Cache) (u : Nodes) (c : Compress) (i : Nat) (d : Digest) : Nat → Option Digest
  | 0 => some d
  | n+1 =>
    let l := 9+n
    (ascend t u c i d n).bind fun current =>
      (sibling t (queryAt u i l)).map fun other => combine c i l current other

theorem path_exact {a : Anchor} {c : Compress} {t : Cache} {u : Nodes}
    (chosen : Chosen t u) (ok : Filled a c (WIDTH-16) u) (i : Nat) (idx : i < 2^25)
    (n : Nat) (size : n ≤ 12) :
    ascend t u c i (leaf a (addressAt i 9)) n = some (u (addressAt i (9+n))) := by
  induction n with
  | zero =>
    have bound : i >>> 9 < WIDTH := node_bounds idx (show 9 ≤ 21 by decide)
    have shape : addressAt i 9 = WIDTH + (i >>> 9) := rfl
    rw [ascend,ok.base _ (by rw [shape];omega) (by rw [shape];omega)]
  | succ n ih =>
    have high : 9+n < 21 := by omega
    rw [ascend,ih (by omega)]
    simp only [Option.bind_some,cached chosen idx (by omega : 9 ≤ 9+n) high,Option.map_some,
      combine_matches ok idx (by omega : 9 ≤ 9+n) high]
    rfl

theorem flat_index (u : Nodes) (n i : Nat) (hi : i < n) (j : Fin 8) :
    (flatten u n)[i*8+j.val]? = some (u (16+i) j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flat_step]
    by_cases eq : i = n
    · subst i
      rw [List.getElem?_append_right (by rw [flat_length];omega),flat_length,
          Nat.add_sub_cancel_left,List.getElem?_ofFn,dite_eq_left j.isLt]
    · rw [List.getElem?_append_left (by rw [flat_length];omega)]
      exact ih (by omega)

theorem cap_result {a : Anchor} {c : Compress} {t : Cache} {u : Nodes}
    (chosen : Chosen t u) (ok : Filled a c (WIDTH-16) u) (i : Nat) (idx : i < 2^25) :
    ∃ d, ascend t u c i (leaf a (addressAt i 9)) 12 = some d ∧
      ∀ j : Fin 8, (i >>> 21)*8+j.val < 128 ∧ (cap u)[(i >>> 21)*8+j.val]? = some (d j) := by
  refine ⟨_,path_exact chosen ok i idx 12 (by decide),?_⟩
  have hi : i >>> 21 < 16 := node_bounds idx (show 21 ≤ 21 by decide)
  exact fun j => ⟨by omega,flat_index u 16 _ hi j⟩

variable {R : Type}

def readWords : Nat → (Words → Plan R) → Plan R
  | 0,k => k []
  | n+1,k => .read (fun _ => true) fun w => readWords n (fun rest => k (w::rest))

def follow (k : Words → Plan R) : Option Digest → Plan R
  | none => readWords 8 k
  | some d => k (List.ofFn d)

def request (q : Query) (k : Words → Plan R) : Plan R := .cache q (follow k)

theorem read_words {t : Cache} {k : Words → Plan R} {ev : List Event} {r : R}
    {ws : Words} (h : Walk t (k ws) ev r) :
    Walk t (readWords ws.length k) (ws.map Event.explicit ++ ev) r := by
  induction ws generalizing k with
  | nil => exact h
  | cons w ws ih =>
    rw [List.length_cons,readWords,List.map_cons,List.cons_append]
    exact .explicit rfl (ih (k := fun x => k (w::x)) h)

theorem hit_then {t : Cache} {k : Words → Plan R} {ev : List Event} {r : R}
    {q : Query} {d : Digest} (hit : sibling t q = some d) (h : Walk t (k (List.ofFn d)) ev r) :
    Walk t (request q k) (.cached q (some d) :: ev) r := by
  rw [request,← hit]
  apply Walk.cached
  rw [hit]
  exact h

theorem miss_then {t : Cache} {k : Words → Plan R} {ev : List Event} {r : R}
    {q : Query} (miss : sibling t q = none) {ws : Words} (len : ws.length = 8)
    (h : Walk t (k ws) ev r) :
    Walk t (request q k) (.cached q none :: (ws.map Event.explicit ++ ev)) r := by
  rw [request,← miss]
  apply Walk.cached
  rw [miss,follow,←len]
  exact read_words h

theorem hit_input (t : Cache) (q : Query) (d : Digest) (hit : sibling t q = some d)
    (enc : Bool) (src : Words) :
    replay t enc (request q Plan.done) src = some ⟨List.ofFn d,[.cached q (some d)],[]⟩ ↔
      src = if enc then List.ofFn d else [] := by
  rw [accepted]
  have path := hit_then (k := Plan.done) hit (Walk.done (List.ofFn d))
  have len : (List.ofFn d).length ≤ maxWords := by rw [List.length_ofFn];decide
  constructor
  · intro h
    cases enc <;> exact h.2.1
  · intro h
    refine ⟨path,by cases enc <;> exact h,rfl,?_⟩
    simpa [Receipt.full,Event.all] using len

theorem miss_input (t : Cache) (q : Query) (miss : sibling t q = none)
    (enc : Bool) (ws : Words) (len : ws.length = 8) :
    replay t enc (request q Plan.done) ws =
      some ⟨ws,.cached q none :: ws.map Event.explicit,[]⟩ := by
  have literal (w : Words) (e : Bool) : stream e (w.map Event.explicit) = w := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,stream,List.flatMap_cons]
      cases e <;> exact congrArg (List.cons x) ih
  have eq (e : Bool) : stream e (.cached q none :: ws.map Event.explicit) = ws := by
    rw [stream,List.flatMap_cons]
    cases e <;> exact literal _ _
  have path := miss_then (k := Plan.done) miss len (Walk.done ws)
  rw [List.append_nil] at path
  rw [accepted]
  refine ⟨path,by rw [← stream_eq];exact (eq enc).symm,rfl,?_⟩
  change (stream true (.cached q none :: ws.map Event.explicit)).length ≤ maxWords
  rw [eq,len]
  decide

#print axioms node_bounds
#print axioms sibling_side
#print axioms allowed_iff
#print axioms parent_order
#print axioms cached
#print axioms ordinary
#print axioms combine_matches
#print axioms cap_result
#print axioms hit_then
#print axioms miss_then
#print axioms hit_input
#print axioms miss_input

end NC4.Sidecar.Path
