import NC4Setup

/-! The accepted word-level executions of NC4 Stream for a shared verifier walk.
    Airbender 06ce4450 full_statement_verifier/src/native_sidecar/mod.rs. -/
set_option autoImplicit false
namespace NC4.Sidecar
open Setup

def maxWords : Nat := 524288

theorem max_words : maxWords = ((2:Nat) <<< 20) / 4 := by decide

abbrev Tail := Fin 6 → Word

/-- A failed cache lookup contributes no words. Its continuation can use
    ordinary reads, just as the calling verifier does. -/
inductive Event where
  | explicit (w : Word)
  | inferred (tail : Tail)
  | cached (q : Query) (d : Option Digest)

def Event.all : Event → Words
  | .explicit w => [w]
  | .inferred tail => List.ofFn tail
  | .cached _ none => []
  | .cached _ (some d) => List.ofFn d

def Event.kept : Event → Words
  | .explicit w => [w]
  | _ => []

def Event.cost : Event → Nat
  | .explicit _ => 1
  | .inferred _ => 6
  | .cached _ none => 0
  | .cached _ (some _) => 8

theorem event_lengths (e : Event) : e.all.length = e.cost ∧ e.kept.length ≤ e.cost := by
  cases e with
  | explicit => exact ⟨rfl,Nat.le_refl _⟩
  | inferred => exact ⟨List.length_ofFn,Nat.zero_le _⟩
  | cached q d => cases d <;> simp [Event.all,Event.kept,Event.cost]

/-- Each continuation may carry the whole transcript. The next request can
    depend on previous reads and cache hits. An invalid field word or a failed
    verifier check is modeled as an absorbing rejection. -/
inductive Plan (R : Type) where
  | done (answer : R)
  | reject
  | read (valid : Word → Bool) (next : Word → Plan R)
  | infer (tail : Tail) (next : Plan R)
  | cache (q : Query) (next : Option Digest → Plan R)

structure Receipt (R : Type) where
  answer : R
  events : List Event
  rest : Words

variable {R : Type}

def Receipt.full (r : Receipt R) := r.events.flatMap Event.all
def Receipt.retained (r : Receipt R) := r.events.flatMap Event.kept
def Receipt.expanded (r : Receipt R) := (r.events.map Event.cost).sum
def Receipt.source (enc : Bool) (r : Receipt R) := if enc then r.full else r.retained
def Receipt.prepend (e : Event) (r : Receipt R) := {r with events := e :: r.events}
def Receipt.trailing (r : Receipt R) (suffix : Words) := {r with rest := suffix}

theorem sizes (r : Receipt R) :
    r.full.length = r.expanded ∧ r.retained.length ≤ r.expanded := by
  unfold Receipt.full Receipt.retained Receipt.expanded
  induction r.events with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e es ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact ⟨by rw [(event_lengths e).1,ih.1],Nat.add_le_add (event_lengths e).2 ih.2⟩

/-- Successful implicit comparison checks every word in order. -/
def skip : Words → Words → Option Words
  | [], xs => some xs
  | _::_, [] => none
  | w::ws, x::xs => if x = w then skip ws xs else none

theorem skip_iff (xs src rem : Words) : skip xs src = some rem ↔ src = xs ++ rem := by
  induction xs generalizing src with
  | nil => simp [skip]
  | cons w ws ih =>
    cases src with
    | nil => simp [skip]
    | cons x xs =>
      by_cases eq : x = w
      · simp [skip,eq,ih]
      · simp [skip,eq]

def omission (enc : Bool) (e : Event) (next : Words → Option (Receipt R)) (src : Words) :=
  (if enc then skip e.all src else some src).bind fun rest =>
    (next rest).map (Receipt.prepend e)

def run (t : Cache) (enc : Bool) : Plan R → Words → Option (Receipt R)
  | .done answer, xs => some ⟨answer,[],xs⟩
  | .reject, _ => none
  | .read _ _, [] => none
  | .read valid k, w::ws =>
    if valid w then (run t enc (k w) ws).map (Receipt.prepend (.explicit w)) else none
  | .infer tail k, xs => omission enc (.inferred tail) (run t enc k) xs
  | .cache q k, xs =>
    let d := sibling t q
    omission enc (.cached q d) (run t enc (k d)) xs

def replay (t : Cache) (enc : Bool) (p : Plan R) (input : Words) : Option (Receipt R) := do
  let r ← run t enc p input
  if r.rest = [] ∧ r.expanded ≤ maxWords then some r else none

theorem replay_iff {t : Cache} {enc : Bool} {p : Plan R} {src : Words} {r : Receipt R} :
    replay t enc p src = some r ↔
      run t enc p src = some r ∧ r.rest = [] ∧ r.expanded ≤ maxWords := by
  unfold replay
  cases h : run t enc p src with
  | none => simp
  | some s =>
    change (if s.rest = [] ∧ s.expanded ≤ maxWords then some s else none) = some r ↔
      some s = some r ∧ r.rest = [] ∧ r.expanded ≤ maxWords
    constructor
    · split
      · rename_i cond
        intro eq
        exact ⟨eq,Option.some.inj eq ▸ cond⟩
      · intro bad
        cases bad
    · rintro ⟨eq,cond⟩
      have h' := Option.some.inj eq
      subst s
      rw [ite_eq_left cond]

def Event.source (enc : Bool) (e : Event) := if enc then e.all else e.kept

theorem source_prepend (enc : Bool) (e : Event) (r : Receipt R) :
    (r.prepend e).source enc = e.source enc ++ r.source enc := by
  cases enc <;> rfl

private theorem skip_or_keep {e : Event} (z : e.kept = []) (enc : Bool) (src rem : Words) :
    (if enc then skip e.all src else some src) = some rem ↔ src = e.source enc ++ rem := by
  cases enc
  · simp [Event.source,z]
  · exact skip_iff _ _ _

private theorem omission_iff {e : Event} (z : e.kept = []) (enc : Bool)
    (k : Words → Option (Receipt R)) (src : Words) (r : Receipt R) :
    omission enc e k src = some r ↔
      ∃ rem next, src = e.source enc ++ rem ∧ k rem = some next ∧ next.prepend e = r := by
  rw [omission,Option.bind_eq_some_iff]
  simp only [skip_or_keep z,Option.map_eq_some_iff]
  constructor
  · rintro ⟨rest,h,next,o,eq⟩
    exact ⟨rest,next,h,o,eq⟩
  · rintro ⟨rest,next,h,o,eq⟩
    exact ⟨rest,h,next,o,eq⟩

/-- The verifier can branch on the current input or a returned sibling.
    No fixed sequence of requests or equal round-count assumption is needed. -/
inductive Walk (t : Cache) : Plan R → List Event → R → Prop
  | done (answer : R) : Walk t (.done answer) [] answer
  | explicit {valid : Word → Bool} {w : Word} {k : Word → Plan R} {events answer}
      (h : valid w = true) (next : Walk t (k w) events answer) :
      Walk t (.read valid k) (.explicit w :: events) answer
  | inferred {tail : Tail} {k : Plan R} {events answer}
      (next : Walk t k events answer) :
      Walk t (.infer tail k) (.inferred tail :: events) answer
  | cached {q : Query} {k : Option Digest → Plan R} {events answer}
      (next : Walk t (k (sibling t q)) events answer) :
      Walk t (.cache q k) (.cached q (sibling t q) :: events) answer

theorem run_sound {t : Cache} {enc : Bool} {p : Plan R} {src : Words} {r : Receipt R}
    (h : run t enc p src = some r) :
    Walk t p r.events r.answer ∧ src = r.source enc ++ r.rest := by
  induction p generalizing src r with
  | done ans =>
    rw [run] at h
    cases Option.some.inj h
    exact ⟨.done ans,by cases enc <;> rfl⟩
  | reject => cases h
  | read valid k ih =>
    cases src with
    | nil => cases h
    | cons w ws =>
      rw [run] at h
      split at h
      · rename_i ok
        obtain ⟨next,good,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨path,srcEq⟩ := ih w good
        refine ⟨.explicit ok path,?_⟩
        rw [source_prepend,srcEq]
        cases enc <;> rfl
      · cases h
  | infer tail k ih =>
    rw [run,omission_iff rfl] at h
    obtain ⟨rem,next,srcEq,good,rfl⟩ := h
    obtain ⟨path,hrem⟩ := ih good
    refine ⟨.inferred path,?_⟩
    rw [source_prepend,List.append_assoc,srcEq,hrem]
    rfl
  | cache q k ih =>
    rw [run] at h
    rw [omission_iff rfl] at h
    obtain ⟨rem,next,srcEq,good,rfl⟩ := h
    obtain ⟨path,hrem⟩ := ih _ good
    refine ⟨.cached path,?_⟩
    rw [source_prepend,List.append_assoc,srcEq,hrem]
    rfl

def stream (enc : Bool) (events : List Event) := events.flatMap (Event.source enc)

theorem stream_eq (enc : Bool) (r : Receipt R) : stream enc r.events = r.source enc := by
  cases enc <;> rfl

theorem run_complete {t : Cache} {p : Plan R} {ev : List Event} {a : R}
    (walk : Walk t p ev a) (enc : Bool) (suffix : Words) :
    run t enc p (stream enc ev ++ suffix) = some ⟨a,ev,suffix⟩ := by
  induction walk with
  | done answer => rfl
  | @explicit valid w k events answer ok _ ih =>
    have first : stream enc (.explicit w :: events) = w :: stream enc events := by
      cases enc <;> rfl
    rw [first,List.cons_append,run,ite_eq_left ok,ih]
    rfl
  | @inferred tail k events answer _ ih =>
    rw [run,omission_iff rfl]
    refine ⟨_,_,?_,ih,rfl⟩
    rw [stream,List.flatMap_cons,List.append_assoc]
    rfl
  | @cached q k events answer _ ih =>
    rw [run,omission_iff rfl]
    refine ⟨_,_,?_,ih,rfl⟩
    rw [stream,List.flatMap_cons,List.append_assoc]
    rfl

theorem run_iff (t : Cache) (enc : Bool) (p : Plan R) (src : Words) (r : Receipt R) :
    run t enc p src = some r ↔ Walk t p r.events r.answer ∧ src = r.source enc ++ r.rest := by
  refine ⟨run_sound,?_⟩
  rintro ⟨h,e⟩
  rw [e,← stream_eq]
  exact run_complete h _ _

theorem walk_same {t u : Cache} (same : ∀ q, sibling t q = sibling u q)
    {p : Plan R} {ev : List Event} {a : R} (h : Walk t p ev a) : Walk u p ev a := by
  induction h with
  | done => exact .done _
  | explicit ok _ ih => exact .explicit ok ih
  | inferred _ ih => exact .inferred ih
  | @cached q k events answer _ ih =>
    rw [same q] at ih ⊢
    exact .cached ih

/-- Exact end conditions, including the original stream's complete length.
    Empty streams are handled here at the Stream layer, before outer guards. -/
theorem accepted (t : Cache) (enc : Bool) (p : Plan R) (src : Words) (r : Receipt R) :
    replay t enc p src = some r ↔
    Walk t p r.events r.answer ∧ src = r.source enc ∧ r.rest = [] ∧ r.full.length ≤ maxWords := by
  rw [replay_iff,run_iff,(sizes r).1]
  constructor
  · rintro ⟨⟨path,h⟩,endOk,n⟩
    exact ⟨path,by rwa [endOk,List.append_nil] at h,endOk,n⟩
  · rintro ⟨path,h,endOk,n⟩
    exact ⟨⟨path,by rwa [endOk,List.append_nil]⟩,endOk,n⟩

variable {t u : Cache} {enc : Bool} {p : Plan R} {src : Words} {r : Receipt R}

theorem retained_bound (h : replay t enc p src = some r) :
    r.retained.length ≤ r.full.length ∧ r.full.length ≤ maxWords := by
  refine ⟨?_,((accepted _ _ _ _ _).mp h).2.2.2⟩
  rw [(sizes r).1]
  exact (sizes r).2

theorem same_walk (h : replay t enc p src = some r)
    (same : ∀ q, sibling t q = sibling u q) (mode : Bool) :
    replay u mode p (r.source mode) = some r := by
  obtain ⟨path,_,endOk,n⟩ := (accepted _ _ _ _ _).mp h
  exact (accepted _ _ _ _ _).mpr ⟨walk_same same path,rfl,endOk,n⟩

/-- Both the answer and the order of all explicit, inferred, and setup
    events are preserved, not just a multiset or a final count. -/
theorem reconstruct (h : replay t true p src = some r) :
    replay t false p r.retained = some r ∧ r.full = src ∧
    r.rest = [] ∧ r.expanded = src.length ∧ r.retained.length ≤ maxWords := by
  obtain ⟨_,eq,e,_⟩ := (accepted _ _ _ _ _).mp h
  change src = r.full at eq
  have lim := retained_bound h
  exact ⟨same_walk h (fun _ => rfl) false,eq.symm,e,
    by rw [eq,(sizes r).1],Nat.le_trans lim.1 lim.2⟩

/-- Conversely, decoding determines a full stream whose export gives the
    original retained words. No statement about byte packing is needed. -/
theorem recover (h : replay t false p src = some r) :
    replay t true p r.full = some r ∧ r.retained = src ∧ r.rest = [] ∧
    r.expanded = r.full.length ∧ r.full.length ≤ maxWords := by
  obtain ⟨_,eq,e,n⟩ := (accepted _ _ _ _ _).mp h
  exact ⟨same_walk h (fun _ => rfl) true,eq.symm,e,(sizes r).1.symm,n⟩

theorem exact_suffix (h : replay t enc p src = some r)
    (same : ∀ q, sibling t q = sibling u q) (mode : Bool) (suffix : Words) :
    run u mode p (r.source mode ++ suffix) = some (r.trailing suffix) := by
  have path := walk_same same (((accepted _ _ _ _ _).mp h).1)
  rw [← stream_eq]
  exact run_complete path mode suffix

theorem trailing_refused (h : replay t enc p src = some r) (suffix : Words)
    (ne : suffix ≠ []) : replay t enc p (src ++ suffix) = none := by
  have eq := ((accepted _ _ _ _ _).mp h).2.1
  unfold replay
  rw [eq,exact_suffix h (fun _ => rfl)]
  change (if suffix = [] ∧ _ then some _ else none) = none
  exact ite_eq_right (fun h => ne h.1)

theorem over_limit_refused (h : run t enc p src = some r) (big : maxWords < r.expanded) :
    replay t enc p src = none := by
  unfold replay
  rw [h]
  change (if r.rest = [] ∧ r.expanded ≤ maxWords then some r else none) = none
  exact ite_eq_right (fun h => Nat.not_le_of_lt big h.2)

theorem full_unique {x y : Words} {a b : Receipt R}
    (ha : replay t true p x = some a) (hb : replay t true p y = some b)
    (eq : a.retained = b.retained) : x = y ∧ a = b := by
  have ta := reconstruct ha
  have tb := reconstruct hb
  have first := ta.1
  rw [eq,tb.1] at first
  have same := (Option.some.inj first).symm
  exact ⟨ta.2.1.symm.trans ((congrArg Receipt.full same).trans tb.2.1),same⟩

theorem pinned_replay {a b a' b' : Anchor} {c : Compress}
    (h : replay (builtin a b c) true p src = some r) (hu : SameAnchor a a') (hb : SameAnchor b b') :
    replay (builtin a' b' c) false p r.retained = some r ∧ r.full = src :=
  ⟨same_walk h (pinned hu hb c) false,(reconstruct h).2.1⟩

#print axioms max_words
#print axioms sizes
#print axioms skip_iff
#print axioms run_iff
#print axioms accepted
#print axioms retained_bound
#print axioms same_walk
#print axioms reconstruct
#print axioms recover
#print axioms exact_suffix
#print axioms trailing_refused
#print axioms over_limit_refused
#print axioms full_unique
#print axioms pinned_replay

end NC4.Sidecar
