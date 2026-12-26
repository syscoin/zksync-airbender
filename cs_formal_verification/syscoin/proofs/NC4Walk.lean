import NC4Stack

/-! The retained-level emitter and digest verifier are separate programs. This
    file connects their recursion to NC4 requests with arbitrary continuations. -/
set_option autoImplicit false
namespace NC4.Sidecar.Stack
open Setup Path

variable {R : Type} {m : Tree} {i j l fuel : Nat} {s : List Item}

def decode (w : Words) : Digest := fun b => w[b.val]?.getD 0

theorem roundtrip (d : Digest) : decode (List.ofFn d) = d := by
  funext b
  rw [decode,List.getElem?_ofFn,dite_eq_left b.isLt]
  rfl

/-- The normalized event list includes the failed lookup below level nine.
    Only that failed lookup's continuation makes eight explicit reads. -/
def supplied (m : Tree) (i l : Nat) : List Event :=
  if l < 9 then .cached (queryAt m.u i l) none :: (List.ofFn (mate m i l)).map Event.explicit
  else [.cached (queryAt m.u i l) (some (mate m i l))]

theorem reads (idx : i < 2^25) (hi : l < 21)
    {k : Digest → Plan R} {tail : List Event} {r : R}
    (next : Walk m.cache (k (mate m i l)) tail r) :
    Walk m.cache (request (queryAt m.u i l) (fun w => k (decode w)))
      (supplied m i l ++ tail) r := by
  have after : Walk m.cache (k (decode (List.ofFn (mate m i l)))) tail r := by
    rw [roundtrip]; exact next
  unfold supplied
  split
  · rename_i lo
    exact miss_then (k := fun w => k (decode w)) (ordinary _ _ _ lo) List.length_ofFn after
  · rename_i hi'
    have hit : sibling m.cache (queryAt m.u i l) = some (mate m i l) := by
      rw [mate,row,ite_eq_right hi']
      exact cached m.chosen idx (by omega) hi
    exact hit_then (k := fun w => k (decode w)) hit after

/-- Proof utility (multiproof.rs 351–366), projected to one nonduplicate walk.
    First component is the ordered levels for which a sibling must be emitted. -/
def ship (i j : Nat) : Nat → Nat → List Nat → List Nat × List Nat
  | 0, _, levels => ([],levels)
  | n+1, l, levels =>
    if (i >>> l) &&& 1 = 1 ∧ levels.head? = some l then ship i j n (l+1) levels.tail
    else if (i >>> l) &&& 1 ≠ 1 ∧ j >>> l = (i >>> l)+1 then ([],l::levels)
    else
      let p := ship i j n (l+1) levels
      (l::p.1,p.2)

/-- The verifier uses real saved digests, unlike the proof utility. -/
inductive Action where
  | defer
  | reuse (left : Digest) (rest : List Item)
  | ask

def decideLevel (i j l : Nat) (s : List Item) : Action :=
  if (i >>> l) &&& 1 = 1 then
    match s with
    | [] => .ask
    | x::xs => if x.level = l then .reuse x.hash xs else .ask
  else if j >>> l = (i >>> l)+1 then .defer else .ask

/-- `u` only supplies the cap. The verifier has no access to reference lower nodes. -/
def climb (c : Compress) (u : Nodes) (i j : Nat) (finish : List Item → Plan R) :
    Nat → Nat → List Item → Digest → Plan R
  | 0, _, s, d =>
    if List.ofFn d = List.ofFn (readCap u i) then finish s else .reject
  | n+1, l, s, d =>
    match decideLevel i j l s with
    | .reuse left rest => climb c u i j finish n (l+1) rest (c left d)
    | .defer => if s.length < 21 then finish (⟨l,d⟩::s) else .reject
    | .ask => request (queryAt u i l) fun w =>
        climb c u i j finish n (l+1) s (combine c i l d (decode w))

/-- Flags and array-top comparisons in the separate programs agree exactly. -/
theorem pop_case (h : Good m i l s) (right : (i >>> l) &&& 1 = 1)
    (matched : (s.map Item.level).head? = some l) :
    decideLevel i j l s = .reuse (mate m i l) s.tail ∧ Good m i (l+1) s.tail := by
  cases s with
  | nil => simp at matched
  | cons x xs =>
    have level : x.level = l := Option.some.inj matched
    obtain ⟨correct,rest⟩ := h.pop level
    rw [decideLevel,ite_eq_left right]
    simp only [ite_eq_left level,correct,List.tail_cons,true_and]
    exact rest

theorem ask_case (noPop : ¬ ((i >>> l) &&& 1 = 1 ∧ (s.map Item.level).head? = some l))
    (noSave : ¬ ((i >>> l) &&& 1 ≠ 1 ∧ j >>> l = (i >>> l)+1)) :
    decideLevel i j l s = .ask := by
  unfold decideLevel
  split
  · rename_i right
    cases s with
    | nil => rfl
    | cons x xs =>
      have ne : x.level ≠ l := fun e => noPop ⟨right,congrArg some e⟩
      exact ite_eq_right ne
  · rename_i left
    exact ite_eq_right (fun eq => noSave ⟨left,eq⟩)


/-- A prefix hashed from the plain tree may be continued by the real stack.
    Every deferred digest is the correct future sibling. Only levels shipped
    by the separate level-only producer consume any supplier events. -/
theorem climb_ship (m : Tree) (i j l fuel : Nat) (s : List Item)
    (idx : i < 2^25) (room : fuel+l = 21) (h : Good m i l s) :
    ∃ out, Good m j 0 out ∧
      (ship i j fuel l (s.map Item.level)).2 = out.map Item.level ∧
      ∀ (finish : List Item → Plan R) (tail : List Event) (r : R),
        Walk m.cache (finish out) tail r →
        Walk m.cache (climb m.c m.u i j finish fuel l s (onPath m i l))
          (((ship i j fuel l (s.map Item.level)).1.flatMap (supplied m i)) ++ tail) r := by
  induction fuel generalizing s l with
  | zero =>
    have eq : l = 21 := by omega
    subst l
    have empty := h.empty
    subst s
    refine ⟨[],.nil _,rfl,?_⟩
    intro finish tail r k
    rw [climb,top m idx,ite_eq_left rfl]
    exact k
  | succ n ih =>
    have hi : l < 21 := by omega
    have remain : n+(l+1) = 21 := by omega
    by_cases take : (i >>> l) &&& 1 = 1 ∧ (s.map Item.level).head? = some l
    · obtain ⟨step,rest⟩ := pop_case (j := j) h take.1 take.2
      obtain ⟨out,live,levels,later⟩ := ih (l+1) _ remain rest
      have move := joins m idx hi
      rw [combine,ite_eq_left take.1] at move
      have sched : ship i j (n+1) l (s.map Item.level) =
          ship i j n (l+1) (s.tail.map Item.level) := by
        rw [ship,ite_eq_left take]
        cases s <;> rfl
      refine ⟨out,live,sched ▸ levels,?_⟩
      intro finish tail r k
      rw [climb,step,sched]
      simp only [move]
      exact later finish tail r k
    · by_cases hold : (i >>> l) &&& 1 ≠ 1 ∧ j >>> l = (i >>> l)+1
      · obtain ⟨space,live⟩ := h.push idx hi hold.1 hold.2
        have step : decideLevel i j l s = .defer := by
          unfold decideLevel
          rw [ite_eq_right hold.1,ite_eq_left hold.2]
        rw [ship,ite_eq_right take,ite_eq_left hold]
        refine ⟨_,live,rfl,?_⟩
        intro finish tail r k
        rw [climb,step]
        exact (ite_eq_left space).symm ▸ k
      · have step := ask_case take hold
        have noTop : (s.map Item.level).head? ≠ some l := by
          by_cases right : (i >>> l) &&& 1 = 1
          · exact fun eq => take ⟨right,eq⟩
          · exact h.onLeft right
        obtain ⟨out,live,levels,later⟩ := ih (l+1) _ remain (h.advance noTop)
        rw [ship,ite_eq_right take,ite_eq_right hold]
        refine ⟨out,live,levels,?_⟩
        intro finish tail r k
        rw [climb,step]
        simp only [List.flatMap_cons,List.append_assoc]
        apply reads (k := fun d => climb m.c m.u i j finish n (l+1) s
          (combine m.c i l (onPath m i l) d)) idx hi
        rw [joins m idx hi]
        exact later finish tail r k

#print axioms roundtrip
#print axioms reads
#print axioms pop_case
#print axioms ask_case
#print axioms climb_ship
end NC4.Sidecar.Stack
