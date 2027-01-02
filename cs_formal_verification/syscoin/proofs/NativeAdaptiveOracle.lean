import NativeCoupling
import QueryTerminal

/-!
A finite vector oracle for the FF09 receipt experiment. A permutation swaps
the first occurrence of each adaptive key with an independent padding word.
The transcript keeps the original reply on every repeat. Unused draws after
stopping and padding on repeats are invisible to the strategy. The construction
does not identify a table key with any particular concrete hash invocation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle
open Finset QueryOracle QueryOracle.History FreshTrials NativeAttempts NativeReceiptBudget
open scoped Classical

/-- A finite product, with one extra independent coordinate per possible call. -/
def Pads (A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => A × Pads A n

variable {A T J M K : Type}

def deck (A : Type) [Fintype A] : (n : Nat) → Finset (Pads A n)
  | 0 => ({()} : Finset Unit)
  | n+1 => (univ : Finset A) ×ˢ deck A n

theorem all_deck [Fintype A] (n : Nat) (t : Pads A n) : t ∈ deck A n := by
  induction n with
  | zero => change Unit at t; cases t; exact mem_singleton_self _
  | succ n ih => exact mem_product.mpr ⟨mem_univ _,ih _⟩

theorem size [Fintype A] (n : Nat) : (deck A n).card = Fintype.card A ^ n := by
  induction n with
  | zero => exact card_singleton _
  | succ n ih =>
    change ((univ : Finset A) ×ˢ deck A n).card = _
    rw [card_product,card_univ,ih,pow_succ']

/-- One reversible step, followed by an arbitrary continuation indexed by
the answer just emitted. Inverting uses this same answer before undoing the step. -/
def weave {B : Type} (e : (T × A) ≃ (T × A)) (next : A → (T × B) ≃ (T × B)) :
    (T × A × B) ≃ (T × A × B) :=
  let f := fun z : T × A × B =>
    let (t,x) := e (z.1,z.2.1)
    let (v,b) := next x (t,z.2.2)
    (v,x,b)
  let g := fun z : T × A × B =>
    let (t,b) := (next z.2.1).symm (z.1,z.2.2)
    let (v,x) := e.symm (t,z.2.1)
    (v,x,b)
  ⟨f,g,by rintro ⟨t,x,b⟩; simp [f,g],by rintro ⟨t,x,b⟩; simp [f,g]⟩

variable {space : Finset M}
attribute [local irreducible] draws hits

def emit (space : Finset M) : (q : Nat) → Pads (Answer space) q →
    List (Reply M) → List (Reply M)
  | 0, _, h => h
  | n+1, (x,t), h => emit space n t (x.val :: h)

theorem exact_count (space : Finset M) (event : List (Reply M) → Bool)
    (q : Nat) (h : List (Reply M)) :
    ((deck (Answer space) q).filter fun t => event (emit space q t h) = true).card =
      NativeAttempts.count (draws space) event q h := by
  induction q generalizing h with
  | zero =>
    change (({()} : Finset Unit).filter fun _ => event h = true).card = _
    cases e : event h <;> simp [NativeAttempts.count,e]
  | succ n ih =>
    change (((univ : Finset (Answer space)) ×ˢ deck (Answer space) n).filter
      fun p => event (emit space n p.2 (p.1.val :: h)) = true).card = _
    rw [card_filter,sum_product,NativeAttempts.count]
    simp only [← card_filter,ih]
    exact sum_attach (draws space) (fun x => NativeAttempts.count (draws space) event n (x :: h))

variable [DecidableEq J]

/-- The route selects a fresh key or consumes independent padding.
The permutation exists for any adaptive route. -/
def step (space : Finset M) (k : Option J) :
    ((J → Answer space) × Answer space) ≃ ((J → Answer space) × Answer space) :=
  match k with
  | some i => exchange i
  | none => Equiv.refl _

def rotate (space : Finset M) (route : List (Reply M) → Option J) :
    (q : Nat) → List (Reply M) →
    ((J → Answer space) × Pads (Answer space) q) ≃
      ((J → Answer space) × Pads (Answer space) q)
  | 0, _ => Equiv.refl _
  | n+1, h => weave (step space (route h)) (fun x => rotate space route n (x.val :: h))

variable [Fintype J]

def tables (J : Type) [Fintype J] (space : Finset M) :=
  (univ : Finset (J → Answer space))

theorem have_table (J : Type) [Fintype J] (live : (draws space).Nonempty) :
    (tables J space).Nonempty := by
  obtain ⟨x,hx⟩ := live
  exact ⟨fun _ => ⟨x,hx⟩,mem_univ _⟩

/-- Both marginals hold for all predicates, including events that depend on
the entire tape. The discarded table remains in the sample space. -/
def pairing (route : List (Reply M) → Option J) (q : Nat)
    (live : (draws space).Nonempty) :
    Pairing (tables J space) space q ((J → Answer space) × Pads (Answer space) q) where
  pool := tables J space ×ˢ deck (Answer space) q
  live := by
    apply Nonempty.product (have_table J live)
    apply card_pos.mp
    rw [size,Fintype.card_coe]
    exact Nat.pow_pos (card_pos.mpr live)
  implementation := Prod.fst
  tape := fun w => emit space q ((rotate space route q []) w).2 []
  left := by
    intro f
    rw [filter_product_left f,card_product,card_product]
    ac_rfl
  right := by
    intro g
    let e := rotate space route q []
    let good := (deck (Answer space) q).filter fun t => g (emit space q t []) = true
    have eq : ((tables J space ×ˢ deck (Answer space) q).filter
        fun w => g (emit space q (e w).2 []) = true).card =
        (tables J space ×ˢ good).card := by
      apply card_equiv e
      intro w
      simp only [good,tables,mem_filter,mem_product,mem_univ,all_deck,true_and]
    rw [eq,card_product,card_product,size,Fintype.card_coe]
    unfold good
    rw [exact_count]
    ac_rfl

section Replay
omit [Fintype J]

def answerAt (i : J) : Past J A → Option A
  | [] => none
  | (j,x) :: prev => if i = j then some x else answerAt i prev

def transcript (ask : Strategy J A) : List A → Past J A
  | [] => []
  | x :: past =>
    let h := transcript ask past
    match ask h with
    | none => h
    | some i => (i,(answerAt i h).getD x) :: h

def route (ask : Strategy J A) (past : List A) : Option J :=
  let h := transcript ask past
  match ask h with
  | none => none
  | some i => if answerAt i h = none then some i else none

/-- Future lookups use stored answers for visited keys. Only entries that
have never been read must still agree with the original table. -/
def Consistent (f g : J → Answer space) (h : Past J (Reply M)) : Prop :=
  ∀ i, (answerAt i h).getD (g i).val = (f i).val

theorem keep (f g : J → Answer space) (h : Past J (Reply M)) (i : J)
    (ok : Consistent f g h) :
    Consistent f g ((i,(f i).val) :: h) := by
  intro j
  by_cases eq : j = i
  · simp [answerAt,eq]
  · simpa only [answerAt,eq,↓reduceIte] using ok j

theorem replace (f g : J → Answer space) (h : Past J (Reply M)) (i : J)
    (x : Answer space) (ok : Consistent f g h) :
    Consistent f (Function.update g i x) ((i,(f i).val) :: h) := by
  intro j
  by_cases eq : j = i
  · simp [answerAt,eq]
  · simpa only [answerAt,eq,↓reduceIte,Function.update_of_ne eq] using ok j

omit [DecidableEq J] in
theorem stopped (ask : Strategy J A) (f : J → A) (h : Past J A) (stop : ask h = none)
    (q : Nat) : Procedure.terminal ask f q h = h := by
  cases q <;> simp [Procedure.terminal,stop]

theorem one (ask : Strategy J (Reply M)) (past : List (Reply M))
    (f g : J → Answer space) (pad : Answer space) (ok : Consistent f g (transcript ask past)) :
    let z := step space (route ask past) (g,pad)
    let h := transcript ask (z.2.val :: past)
    h = Procedure.terminal ask (fun i => (f i).val) 1 (transcript ask past) ∧
    Consistent f z.1 h := by
  dsimp only
  cases a : ask (transcript ask past) with
  | none =>
    simp only [transcript,route,a,step,Equiv.refl_apply,Procedure.terminal]
    exact ⟨trivial,ok⟩
  | some i =>
    have ans := ok i
    cases r : answerAt i (transcript ask past) with
    | none =>
      simp only [r,Option.getD_none] at ans
      simp only [route,a,r,↓reduceIte,step,exchange,Equiv.coe_fn_mk,transcript,
        Option.getD_none,Procedure.terminal,ans]
      exact ⟨trivial,replace f g _ i pad ok⟩
    | some x =>
      simp only [r,Option.getD_some] at ans
      simp only [route,a,r,reduceCtorEq,↓reduceIte,step,Equiv.refl_apply,transcript,
        Option.getD_some,Procedure.terminal,ans]
      exact ⟨trivial,keep f g _ i ok⟩

omit [DecidableEq J] in
theorem advance (ask : Strategy J A) (f : J → A) (h : Past J A) (n : Nat) :
    Procedure.terminal ask f n (Procedure.terminal ask f 1 h) =
      Procedure.terminal ask f (n+1) h := by
  cases e : ask h with
  | none => rw [stopped ask f h e,stopped ask f h e,stopped ask f h e]
  | some i => simp only [Procedure.terminal,e]

theorem exact_run (ask : Strategy J (Reply M)) (q : Nat) (f g : J → Answer space)
    (pads : Pads (Answer space) q) (past : List (Reply M))
    (ok : Consistent f g (transcript ask past)) :
    transcript ask (emit space q (rotate space (route ask) q past (g,pads)).2 past) =
      Procedure.terminal ask (fun i => (f i).val) q (transcript ask past) := by
  induction q generalizing g past with
  | zero => rfl
  | succ n ih =>
    change Answer space × Pads (Answer space) n at pads
    obtain ⟨pad,tail⟩ := pads
    let z := step space (route ask past) (g,pad)
    have ready := one ask past f g pad ok
    have next := ih z.1 tail (z.2.val :: past) ready.2
    rw [ready.1,advance] at next
    exact next
end Replay

/-- For every table and all padding, decoding the projected tape delivers
the exact adaptive history, including all repeated queries in order. -/
theorem from_table (ask : Strategy J (Reply M)) (q : Nat)
    (live : (draws space).Nonempty)
    (w : (J → Answer space) × Pads (Answer space) q) :
    transcript ask ((pairing (route ask) q live).tape w) =
      Procedure.terminal ask (fun i => (w.1 i).val) q [] :=
  exact_run ask q w.1 w.1 w.2 [] (fun _ => rfl)


/-- Each key denotes a single test. A changed test needs a distinct fresh
key with a justified distribution, an inclusion proof, or a separate loss.
An exact reread uses the original answer and consumes no new work credit. -/
def billed (ask : Strategy J (Reply M)) (tests : J → Action space) : Plan space :=
  fun h => match route ask h with
    | none => .idle
    | some i => tests i

omit [Fintype J] in
theorem was_recorded {i : J} {a : A} {h : Past J A}
    (read : answerAt i h = some a) : (i,a) ∈ h := by
  induction h with
  | nil => cases read
  | cons pair h ih =>
    obtain ⟨j,b⟩ := pair
    rw [answerAt] at read
    split at read
    · obtain rfl := Option.some.inj read
      subst j
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih read)

omit [Fintype J] in
theorem all_visits (ask : Strategy J (Reply M)) (tests : J → Action space)
    {h : List (Reply M)} (good : clean (billed ask tests) h) :
    ∀ z ∈ transcript ask h, z.2 ∉ hits (tests z.1).choice := by
  induction h with
  | nil => simp [transcript]
  | cons x h ih =>
    have miss := good.2
    have earlier := ih good.1
    cases a : ask (transcript ask h) with
    | none => simpa only [transcript,a] using earlier
    | some i =>
      simp only [transcript,a]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | old
      · cases r : answerAt i (transcript ask h) with
        | none =>
          simp only [billed,route,a,r,↓reduceIte] at miss
          exact miss
        | some v => exact earlier (i,v) (was_recorded r)
      · exact earlier z old

#print axioms size
#print axioms exact_count
#print axioms pairing
#print axioms one
#print axioms exact_run
#print axioms from_table
#print axioms all_visits
end Ledger.NativeAdaptiveOracle
end
