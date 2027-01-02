import NativeWorkQuantumRestricted
import NativeWorkQuantumPoly
import Mathlib.Algebra.Group.Fin.Basic

/-!
FF09. The work-only marginal of the full Block* family.

Sample one bijection for every 16-word key, uniformly on the dependent
product. For repeated-word keys it preserves the class of four constant
rows and its complement. The family persists for the entire experiment.

Only the two final, one-block interfaces of lengths 8 and 10 are exposed.
The unused input coordinates of Tape 0 are filled independently and
integrated out. No primitive, auxiliary half or inverse is exposed.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.BlockStar
open Finset ReceiptPort NativeSampler.DrawLayout
open scoped Classical
attribute [local irreducible] Fintype.card

abbrev Message := Fin 16 → W

def Repeated (m : Message) : Prop := ∃ x : W, List.ofFn m = List.replicate 16 x
def InRows (x : Cell) : Prop := ∃ a : Four, x = rows a
def Eligible (m : Message) (x : Cell) : Prop := Repeated m → ¬ InRows x

/-- A bijection is stored just once, as its forward function. At an
ordinary key the second conjunct is vacuous. At a repeated-word key
this is precisely membership preservation in both directions. -/
abbrev AtKey (m : Message) :=
  {p : Cell → Cell // Function.Bijective p ∧ (Repeated m → ∀ x, InRows (p x) ↔ InRows x)}

/-- Uniform counting on this dependent product gives every tuple
of per-key permutations exactly one representative. -/
abbrev Family := (m : Message) → AtKey m

/-- The same sample space in permutation notation, with the restriction
on the whole weak class for every repeated-word key. -/
abbrev Permutations :=
  {F : Message → (Cell ≃ Cell) //
    ∀ m, Repeated m → ∀ x, InRows (F m x) ↔ InRows x}

def asFamily : Permutations ≃ Family where
  toFun F m := ⟨(F.val m).toFun,(F.val m).bijective,F.property m⟩
  invFun E := ⟨fun m => Equiv.ofBijective (E m).val (E m).property.1,
    fun m => (E m).property.2⟩
  left_inv F := by
    apply Subtype.ext
    funext m
    apply Equiv.ext
    intro x
    rfl
  right_inv E := by
    funext m
    apply Subtype.ext
    rfl

theorem asFamily_apply (F : Permutations) (m : Message) (x : Cell) :
    (asFamily F m).val x = F.val m x := rfl

def identityAt (m : Message) : AtKey m :=
  ⟨fun x => x, ⟨by intro x y h; exact h, fun x => ⟨x,rfl⟩⟩, fun _ _ => Iff.rfl⟩

def composeAt {m : Message} (p q : AtKey m) : AtKey m :=
  ⟨fun x => p.val (q.val x), p.property.1.comp q.property.1,
   fun h x => (p.property.2 h (q.val x)).trans (q.property.2 h x)⟩

theorem composeAt_inj {m : Message} (p : AtKey m) : Function.Injective (composeAt p) := by
  intro q r h
  apply Subtype.ext
  funext x
  apply p.property.1.1
  exact congrArg (fun t : AtKey m => t.val x) h

theorem stays {m : Message} (p : AtKey m) {x : Cell} (hx : Eligible m x) :
    Eligible m (p.val x) :=
  fun h w => hx h ((p.property.2 h x).mp w)

/-- This also covers coincident endpoints. -/
def exchange (a b x : Cell) : Cell :=
  if x = a then b else if x = b then a else x

theorem exchange_left (a b : Cell) : exchange a b a = b := by
  simp [exchange]

theorem exchange_right (a b : Cell) : exchange a b b = a := by
  by_cases h : b = a <;> simp [exchange,h]

theorem exchange_off {a b x : Cell} (ha : x ≠ a) (hb : x ≠ b) :
    exchange a b x = x := by
  simp [exchange,ha,hb]

theorem exchange_bij (a b : Cell) : Function.Bijective (exchange a b) := by
  have inv (x : Cell) : exchange a b (exchange a b x) = x := by
    by_cases h : x = a
    · subst x
      rw [exchange_left,exchange_right]
    by_cases k : x = b
    · subst x
      rw [exchange_right,exchange_left]
    rw [exchange_off h k,exchange_off h k]
  constructor
  · intro x y h
    exact (inv x).symm.trans ((congrArg (exchange a b) h).trans (inv y))
  · exact fun x => ⟨exchange a b x,inv x⟩

def swapAt {m : Message} {a b : Cell} (ha : Eligible m a) (hb : Eligible m b) : AtKey m := by
  refine ⟨exchange a b,exchange_bij a b,?_⟩
  intro h x
  by_cases u : x = a
  · subst x
    rw [exchange_left]
    exact iff_of_false (hb h) (ha h)
  by_cases v : x = b
  · subst x
    rw [exchange_right]
    exact iff_of_false (ha h) (hb h)
  rw [exchange_off u v]

/-- One or two transpositions suffice even when the pairs overlap.
The second transposition fixes the first prescribed image. -/
theorem align {m : Message} {a b c d : Cell}
    (ha : Eligible m a) (hb : Eligible m b) (hc : Eligible m c) (hd : Eligible m d)
    (ab : a ≠ b) (cd : c ≠ d) :
    ∃ p : AtKey m, p.val a = c ∧ p.val b = d := by
  let p := swapAt ha hc
  have ac : p.val a = c := exchange_left a c
  have ne : c ≠ p.val b := fun h => ab (p.property.1.1 (ac.trans h))
  refine ⟨composeAt (swapAt (stays p hb) hd) p,?_,exchange_left (p.val b) d⟩
  change exchange (p.val b) d (p.val a) = c
  rw [ac,exchange_off ne cd]

/-! Identify the exact message keys using WorkQuantum's padding. -/

theorem pad_words (xs : List W) (k : Nat) (len : xs.length + k = 16) :
    List.ofFn (pad xs) = xs ++ List.replicate k zword := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,List.length_replicate,len]
  · intro i _ _
    rw [List.getElem_ofFn]
    by_cases h : i < xs.length
    · rw [List.getElem_append_left h]
      simp only [pad,List.getElem?_eq_getElem h,Option.getD_some]
    · have le := Nat.le_of_not_gt h
      rw [List.getElem_append_right le,List.getElem_replicate]
      change xs[i]?.getD zword = zword
      exact congrArg (fun o : Option W => o.getD zword) (List.getElem?_eq_none le)

def shortKey (x : D) : Message := pad (List.ofFn x)
def longKey (x : D) (n : Nonce) : Message := pad (input x n)

theorem short_words (x : D) : List.ofFn (shortKey x) = key32 x :=
  pad_words (List.ofFn x) 8 (by simp)

theorem long_words (x : D) (n : Nonce) : List.ofFn (longKey x n) = key40 x n :=
  pad_words (input x n) 6 (by simp [input])

theorem alias_key (x : D) : shortKey x = longKey x znonce := by
  apply List.ofFn_injective
  exact (short_words x).trans (((key_alias x x znonce).mpr ⟨rfl,rfl⟩).trans
    (long_words x znonce).symm)

theorem long_inj {x y : D} {n k : Nonce} (h : longKey x n = longKey y k) :
    x = y ∧ n = k := by
  apply (key40_eq x y n k).mp
  rw [← long_words,← long_words,h]

theorem repeated_long {x : D} {n : Nonce} (h : Repeated (longKey x n)) :
    x = zd ∧ n = znonce := by
  obtain ⟨a,ha⟩ := h
  rw [long_words] at ha
  have z := constant40 x n a ha
  exact ⟨z.1,z.2.1⟩

theorem repeated_zero : Repeated (longKey zd znonce) :=
  ⟨zword,(long_words zd znonce).trans zero_messages.2⟩

/-- Disjoint union of the two exposed input types. -/
abbrev Query := D ⊕ (D × Nonce)

def slot : Query → Work
  | .inl x => Paired.link 0 x
  | .inr p => Paired.root 0 p.1 p.2

theorem different (x y : D) (n : Nonce) : Paired.link 0 x ≠ Paired.root 0 y n := by
  intro h
  exact (work_inputs y x n).2.2 (congrArg addr h.symm)

theorem slot_inj : Function.Injective slot := by
  rintro (x | ⟨x,n⟩) (y | ⟨y,k⟩) h
  · have eq : Paired.link 0 x = Paired.link 0 y := h
    have xy : x = y := Paired.link_injective 0 eq
    rw [xy]
  · exact (different x y k h).elim
  · exact (different y x n h.symm).elim
  · obtain ⟨rfl,rfl⟩ := (Paired.root_eq 0 x y n k).mp h
    rfl

def message : Query → Message
  | .inl x => shortKey x
  | .inr p => longKey p.1 p.2

def bytes : Query → W
  | .inl _ => ⟨32,by decide⟩
  | .inr _ => ⟨40,by decide⟩

attribute [local irreducible] NativeSampler.limit

def start (j : Query) : Cell :=
  (ReceiptPort.initial,lastHalf (bytes j).val.toUInt32)

theorem address (j : Query) :
    addr (slot j) = (ReceiptPort.initial,message j,bytes j,true) := by
  cases j with
  | inl x =>
    refine Prod.ext rfl (Prod.ext ?_ (work_inputs zd x znonce).2.1)
    change pad (Paired.unpack (Paired.link 0 x)) = pad (List.ofFn x)
    rw [Paired.link,Paired.recover]
  | inr p =>
    obtain ⟨x,n⟩ := p
    refine Prod.ext rfl (Prod.ext ?_ (work_inputs x zd n).1)
    change pad (Paired.unpack (Paired.root 0 x n)) = pad (input x n)
    rw [Paired.root,Paired.recover]

def draw (E : Family) (j : Query) : Cell := (E (message j)).val (start j)
def answer (E : Family) (j : Query) : D := (feed (draw E j)).1

/-! Projection of the entire family to the finite tape. -/

/-- The coordinates of the independent filler at work inputs go unused. -/
abbrev Filler := Work → Cell
abbrev Sample := Family × Filler

def atSlot (s : Sample) (q : Work) : Cell :=
  if h : ∃ j, slot j = q then draw s.1 (Classical.choose h) else s.2 q

theorem at_work (s : Sample) (j : Query) : atSlot s (slot j) = draw s.1 j := by
  have h : ∃ i, slot i = slot j := ⟨j,rfl⟩
  rw [atSlot,dite_eq_left h,slot_inj (Classical.choose_spec h)]

def encodeTape (f : Work → Cell) : Tape 0 :=
  (fun q => (feed (f q)).1, fun q => (feed (f q)).2)

theorem read_encoded (f : Work → Cell) (q : Work) :
    raw (encodeTape f) q = f q := by
  rw [raw,cell,encodeTape]
  change feed ((feed (f q)).1,(feed (f q)).2) = f q
  generalize f q = x
  exact feed_twice x

def project (s : Sample) : Tape 0 := encodeTape (atSlot s)

theorem project_raw (s : Sample) (q : Work) :
    raw (project s) q = atSlot s q :=
  read_encoded (atSlot s) q

theorem project_work (s : Sample) (j : Query) :
    raw (project s) (slot j) = draw s.1 j :=
  (project_raw s _).trans (at_work s j)

theorem project_digest (s : Sample) :
    (fun j => (project s).1 (slot j)) = answer s.1 := by
  funext j
  change (feed (atSlot s (slot j))).1 = (feed (draw s.1 j)).1
  rw [at_work]

theorem draw_pair (E : Family) (x : D) :
    draw E (.inl x) ≠ draw E (.inr (x,znonce)) := by
  change (E (shortKey x)).val (ReceiptPort.initial,lastHalf 32) ≠
    (E (longKey x znonce)).val (ReceiptPort.initial,lastHalf 40)
  rw [alias_key]
  exact fun h => counter_separation ((E (longKey x znonce)).property.1.1 h)

theorem draw_strong (E : Family) (j : Query) : Eligible (message j) (draw E j) := by
  apply stays (E (message j)) (x := start j)
  rintro _ ⟨a,h⟩
  exact strong_input (lastHalf (bytes j).val.toUInt32) a h

theorem project_allowed (s : Sample) : project s ∈ allowed 0 := by
  apply (allowed_iff _).mpr
  constructor
  · intro x
    change raw (project s) (slot (.inl x)) ≠ raw (project s) (slot (.inr (x,znonce)))
    rw [project_work,project_work]
    exact draw_pair s.1 x
  · intro a b
    cases b with
    | false =>
      change raw (project s) (slot (.inl zd)) ≠ rows a
      rw [project_work]
      have rep : Repeated (shortKey zd) := by rw [alias_key]; exact repeated_zero
      exact fun h => draw_strong s.1 (.inl zd) rep ⟨a,h⟩
    | true =>
      change raw (project s) (slot (.inr (zd,znonce))) ≠ rows a
      rw [project_work]
      exact fun h => draw_strong s.1 (.inr (zd,znonce)) repeated_zero ⟨a,h⟩

/-! Simultaneous completion for every allowed pair of tapes. -/

def leftCell (u : Tape 0) (x : D) := raw u (Paired.link 0 x)
def rightCell (u : Tape 0) (x : D) (n : Nonce) := raw u (Paired.root 0 x n)

theorem left_ok {u : Tape 0} (hu : u ∈ allowed 0) (x : D) :
    Eligible (longKey x znonce) (leftCell u x) := by
  rintro rep ⟨a,h⟩
  have eq := (repeated_long rep).1
  subst x
  exact ((allowed_iff u).mp hu).2 a false h

theorem right_ok {u : Tape 0} (hu : u ∈ allowed 0) (x : D) (n : Nonce) :
    Eligible (longKey x n) (rightCell u x n) := by
  rintro rep ⟨a,h⟩
  obtain ⟨rfl,rfl⟩ := repeated_long rep
  exact ((allowed_iff u).mp hu).2 a true h

/-- The short input at x is a second address of exactly the message
key of (x,0). An unused message key needs no adjustment. -/
def Fits (u v : Tape 0) (m : Message) (p : AtKey m) : Prop :=
  ∀ (x : D) (n : Nonce), longKey x n = m →
    p.val (rightCell u x n) = rightCell v x n ∧
    (n = znonce → p.val (leftCell u x) = leftCell v x)

theorem fit_key {u v : Tape 0} (hu : u ∈ allowed 0) (hv : v ∈ allowed 0) (m : Message) :
    ∃ p : AtKey m, Fits u v m p := by
  by_cases used : ∃ x n, longKey x n = m
  · obtain ⟨x,n,rfl⟩ := used
    by_cases hz : n = znonce
    · subst n
      obtain ⟨p,l,r⟩ := align (left_ok hu x) (right_ok hu x znonce)
        (left_ok hv x) (right_ok hv x znonce)
        (((allowed_iff u).mp hu).1 x) (((allowed_iff v).mp hv).1 x)
      refine ⟨p,?_⟩
      intro y k eq
      have same := long_inj eq
      rw [same.1,same.2]
      exact ⟨r,fun _ => l⟩
    · refine ⟨swapAt (right_ok hu x n) (right_ok hv x n),?_⟩
      intro y k eq
      have same := long_inj eq
      rw [same.1,same.2]
      exact ⟨exchange_left (rightCell u x n) (rightCell v x n),fun h => (hz h).elim⟩
  · exact ⟨identityAt m,fun x n h => (used ⟨x,n,h⟩).elim⟩

def Aligns (P : Family) (u v : Tape 0) : Prop :=
  ∀ j, (P (message j)).val (raw u (slot j)) = raw v (slot j)

theorem fit_family {u v : Tape 0} (hu : u ∈ allowed 0) (hv : v ∈ allowed 0) :
    ∃ P : Family, Aligns P u v := by
  let P : Family := fun m => Classical.choose (fit_key hu hv m)
  have ok (m : Message) : Fits u v m (P m) := Classical.choose_spec (fit_key hu hv m)
  refine ⟨P,?_⟩
  rintro (x | ⟨x,n⟩)
  · change (P (shortKey x)).val (leftCell u x) = leftCell v x
    rw [alias_key]
    exact (ok (longKey x znonce) x znonce rfl).2 rfl
  · exact (ok (longKey x n) x n rfl).1

/-- Postcompose every permutation, and independently relabel each fill
cell. This map is injective on the whole sample space. -/
def transport (P : Family) (u v : Tape 0) (s : Sample) : Sample :=
  (fun m => composeAt (P m) (s.1 m),fun q => exchange (raw u q) (raw v q) (s.2 q))

theorem transport_inj (P : Family) (u v : Tape 0) :
    Function.Injective (transport P u v) := by
  intro s t h
  apply Prod.ext
  · funext m
    apply composeAt_inj (P m)
    exact congrArg (fun z : Sample => z.1 m) h
  · funext q
    apply (exchange_bij (raw u q) (raw v q)).1
    exact congrArg (fun z : Sample => z.2 q) h

theorem transport_project {P : Family} {u v : Tape 0} (hp : Aligns P u v)
    {s : Sample} (hs : project s = u) : project (transport P u v s) = v := by
  apply tape_ext
  intro q
  apply feed_inj
  change raw (project (transport P u v s)) q = raw v q
  by_cases h : ∃ j, slot j = q
  · obtain ⟨j,rfl⟩ := h
    have old : draw s.1 j = raw u (slot j) := by rw [← hs,project_work]
    rw [project_work]
    change (P (message j)).val (draw s.1 j) = raw v (slot j)
    rw [old]
    exact hp j
  · have old : s.2 q = raw u q := by rw [← hs,project_raw,atSlot,dite_eq_right h]
    rw [project_raw,atSlot,dite_eq_right h]
    change exchange (raw u q) (raw v q) (s.2 q) = raw v q
    rw [old,exchange_left]

def completions (u : Tape 0) : Finset Sample :=
  univ.filter fun s => project s = u

theorem completion_le {u v : Tape 0} (hu : u ∈ allowed 0) (hv : v ∈ allowed 0) :
    (completions u).card ≤ (completions v).card := by
  obtain ⟨P,hp⟩ := fit_family hu hv
  refine card_le_card_of_injOn (transport P u v) ?_ (transport_inj P u v).injOn
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,transport_project hp (mem_filter.mp hs).2⟩

theorem equal_fibers {u v : Tape 0} (hu : u ∈ allowed 0) (hv : v ∈ allowed 0) :
    (completions u).card = (completions v).card :=
  Nat.le_antisymm (completion_le hu hv) (completion_le hv hu)

def base : Sample := (identityAt,fun _ => (zd,zd))
def multiplicity := (completions (project base)).card

theorem mult_pos : 0 < multiplicity :=
  card_pos.mpr ⟨base,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem supported (u : Tape 0) :
    (completions u).Nonempty ↔ u ∈ allowed 0 := by
  constructor
  · rintro ⟨s,hs⟩
    have e : project s = u := (mem_filter.mp hs).2
    rw [← e]
    exact project_allowed s
  · intro hu
    apply card_pos.mp
    rw [equal_fibers hu (project_allowed base)]
    exact mult_pos

/-- Histogram identity, before division. The multiplicity does not
depend on the tape or the statistic. -/
theorem sum_project {R : Type} [Semiring R] (f : Tape 0 → R) :
    (∑ s : Sample, f (project s)) = (multiplicity : R) * ∑ u ∈ allowed 0, f u := by
  calc
    (∑ s : Sample, f (project s)) =
        ∑ s : Sample, ∑ u ∈ allowed 0, if project s = u then f u else 0 := by
      refine sum_congr rfl ?_
      intro s _
      have one : ((allowed 0).filter fun u => project s = u) = {project s} := by
        apply Finset.ext
        intro u
        rw [mem_filter,mem_singleton]
        refine ⟨fun h => h.2.symm,?_⟩
        rintro rfl
        exact ⟨project_allowed s,rfl⟩
      rw [← sum_filter,one,sum_singleton]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl ?_
      intro u hu
      have count : (completions u).card = multiplicity :=
        equal_fibers hu (project_allowed base)
      rw [← sum_filter]
      change (∑ _s ∈ completions u, f u) = _
      rw [sum_const,nsmul_eq_mul,count]

theorem cardinality_of_sum {A B : Type} [Fintype A] (f : A → B)
    (g : Finset B) (n : Nat)
    (h : ∀ p : B → Nat, (∑ a : A, p (f a)) = (n : Nat) * ∑ b ∈ g, p b) :
    Fintype.card A = n * g.card := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] using h (fun _ => 1)

theorem sample_size :
    Fintype.card Sample = multiplicity * (allowed 0).card := by
  apply cardinality_of_sum project
  intro f
  have h := sum_project (R := Nat) f
  rw [Nat.cast_id] at h
  exact h

theorem family_pos : 0 < Fintype.card Family := by
  let _ : Nonempty Family := ⟨identityAt⟩
  exact Fintype.card_pos

section Means
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Exact pushforward of the permutation product with independent filler. -/
theorem project_mean (f : Tape 0 → R) :
    (∑ s : Sample, f (project s)) / (Fintype.card Sample : R) =
      (∑ u ∈ allowed 0, f u) / ((allowed 0).card : R) := by
  have k : (multiplicity : R) ≠ 0 := (Nat.cast_pos.mpr mult_pos : (0 : R) < _).ne'
  rw [sum_project,sample_size,Nat.cast_mul,mul_div_mul_left _ _ k]

theorem forget_filler (f : Family → R) :
    (∑ s : Sample, f s.1) / (Fintype.card Sample : R) =
      (∑ E : Family, f E) / (Fintype.card Family : R) := by
  let _ : Nonempty Filler := ⟨base.2⟩
  have pos : (Fintype.card Filler : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_comm (Fintype.card Family : R),mul_div_mul_left _ _ pos]

/-- Joint law of all 8- and 10-word replies, with no filler in the
permutation experiment and no restriction on the statistic. -/
theorem work_mean (score : (Query → D) → R) :
    (∑ E : Family, score (answer E)) / (Fintype.card Family : R) =
      (∑ u ∈ allowed 0, score (fun j => u.1 (slot j))) / ((allowed 0).card : R) := by
  let f : Tape 0 → R := fun u => score (fun j => u.1 (slot j))
  have h := project_mean f
  have onSample (s : Sample) : f (project s) = score (answer s.1) :=
    congrArg score (project_digest s)
  simp only [onSample] at h
  exact (forget_filler (fun E => score (answer E))).symm.trans h

/-! Coherent restriction. The address register is unchanged by XOR.
Values chosen for the extension outside the work subspace never enter
the restricted action. -/

abbrev Registers (Z : Type) := Query × Output × Z

def unSlot (q : Work) : Query :=
  if h : ∃ j, slot j = q then Classical.choose h else .inl zd

theorem unSlot_slot (j : Query) : unSlot (slot j) = j := by
  have h : ∃ i, slot i = slot j := ⟨j,rfl⟩
  rw [unSlot,dite_eq_left h]
  exact slot_inj (Classical.choose_spec h)

def workGate {Z S : Type} (t : Query → D) (ψ : Registers Z → S) (b : Registers Z) : S :=
  ψ (b.1, fun i => b.2.1 i ^^^ RetainedEpilogue.Unified.Statement.asWord (t b.1 i), b.2.2)

/-- The same intertwining holds for arbitrary amplitudes on all other
addresses. In particular it holds for the zero extension. -/
theorem restrict_action {Z S : Type} (t : Table 0) (ψ : Restricted.Register Z → S)
    (b : Registers Z) :
    Restricted.gate t ψ (slot b.1,b.2) =
      workGate (fun j => t (slot j)) (fun z => ψ (slot z.1,z.2)) b := rfl

theorem preserves_support {Z S : Type} [Zero S] (t : Table 0)
    (ψ : Restricted.Register Z → S)
    (supp : ∀ b : Restricted.Register Z, (¬ ∃ j, slot j = b.1) → ψ b = 0) :
    ∀ b : Restricted.Register Z, (¬ ∃ j, slot j = b.1) → Restricted.gate t ψ b = 0 := by
  intro b h
  unfold Restricted.gate
  apply supp
  exact h

def pull {Z S : Type}
    (g : (Restricted.Register Z → S) → (Restricted.Register Z → S))
    (ψ : Registers Z → S) (b : Registers Z) : S :=
  g (fun x => ψ (unSlot x.1,x.2)) (slot b.1,b.2)

theorem pull_gate {Z S : Type} (t : Table 0) :
    pull (Z := Z) (S := S) (Restricted.gate t) =
      workGate (fun j => t (slot j)) := by
  funext ψ b
  simp only [pull,Restricted.gate,unSlot_slot,workGate]

/-- No cost for passing from Block* to the restricted tape experiment. -/
theorem gate_mean {Z S : Type}
    (score : ((Registers Z → S) → (Registers Z → S)) → R) :
    (∑ E : Family, score (workGate (answer E))) / (Fintype.card Family : R) =
      (∑ u ∈ allowed 0, score (workGate (fun j => u.1 (slot j)))) /
        ((allowed 0).card : R) :=
  work_mean (fun t => score (workGate t))

/-- The only error is that of Restricted.experiment. A single sampled
family or table supplies the entire operator to the statistic. This
does not permit direct access to the underlying permutations. -/
theorem experiment {Z S : Type}
    (score : ((Registers Z → S) → (Registers Z → S)) → R)
    (prob : ∀ t, 0 ≤ score (workGate t) ∧ score (workGate t) ≤ 1) :
    |(∑ E : Family, score (workGate (answer E))) / (Fintype.card Family : R) -
        (∑ t : Table 0, score (workGate (fun j => t (slot j)))) /
          (Fintype.card (Table 0) : R)| ≤ 2 / (2 : R)^256 := by
  have h := Restricted.experiment (W := Z) (S := S) (fun g => score (pull g)) (by
    intro t
    rw [pull_gate]
    exact prob _)
  simp only [pull_gate] at h
  rw [gate_mean]
  exact h

/-- Erase all dummy work coordinates also on the ideal side. The restriction
has a right inverse even at the two lengths with identical padding. -/
theorem ideal_mean (score : (Query → D) → R) :
    (∑ t : Table 0, score (fun j => t (slot j))) / (Fintype.card (Table 0) : R) =
      (∑ t : Query → D, score t) / (Fintype.card (Query → D) : R) := by
  let _ : NeZero NativeSampler.limit := ⟨by unfold NativeSampler.limit; decide⟩
  let take : Table 0 → Query → D := fun t j => t (slot j)
  have surj : Function.Surjective take := by
    intro t
    refine ⟨fun q => t (unSlot q),?_⟩
    funext j
    exact congrArg t (unSlot_slot j)
  exact Bounded.Poly.onto take (fun _ _ => rfl) surj score

/-- Compare the exact work-only gates using only the two exposed
input lengths on either side. A circuit's acceptance probability
is an example of a bounded statistic of its oracle gate. -/
theorem work_only {Z S : Type}
    (score : ((Registers Z → S) → (Registers Z → S)) → R)
    (prob : ∀ t, 0 ≤ score (workGate t) ∧ score (workGate t) ≤ 1) :
    |(∑ E : Family, score (workGate (answer E))) / (Fintype.card Family : R) -
        (∑ t : Query → D, score (workGate t)) / (Fintype.card (Query → D) : R)| ≤
      2 / (2 : R)^256 := by
  rw [← ideal_mean (fun t => score (workGate t))]
  exact experiment score prob

end Means

#print axioms asFamily
#print axioms asFamily_apply
#print axioms composeAt_inj
#print axioms stays
#print axioms exchange_left
#print axioms exchange_right
#print axioms exchange_off
#print axioms exchange_bij
#print axioms align
#print axioms pad_words
#print axioms short_words
#print axioms long_words
#print axioms alias_key
#print axioms long_inj
#print axioms repeated_long
#print axioms repeated_zero
#print axioms different
#print axioms slot_inj
#print axioms address
#print axioms at_work
#print axioms read_encoded
#print axioms project_raw
#print axioms project_work
#print axioms project_digest
#print axioms draw_pair
#print axioms draw_strong
#print axioms project_allowed
#print axioms left_ok
#print axioms right_ok
#print axioms fit_key
#print axioms fit_family
#print axioms transport_inj
#print axioms transport_project
#print axioms completion_le
#print axioms equal_fibers
#print axioms mult_pos
#print axioms supported
#print axioms sum_project
#print axioms cardinality_of_sum
#print axioms sample_size
#print axioms family_pos
#print axioms project_mean
#print axioms forget_filler
#print axioms work_mean
#print axioms unSlot_slot
#print axioms restrict_action
#print axioms preserves_support
#print axioms pull_gate
#print axioms gate_mean
#print axioms experiment
#print axioms ideal_mean
#print axioms work_only

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.BlockStar
end
