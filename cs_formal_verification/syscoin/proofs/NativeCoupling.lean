import NativeReceiptBudget

/-!
Transfer a finite classical bound to a separately specified implementation
experiment. The supplied joint experiment must realize both distributions
for ALL predicates. A gap in acceptance, identity, public words or application
semantics is charged before the integer budget is rounded to bits.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Ledger.NativeReceiptBudget
open NativeChain NativeAttempts FreshTrials
open scoped Classical

variable {K M A Ω : Type} {space : Finset M}

/-- Rejection has no public output. Success has an identity and a statement
in the order of the native Core result. The execution relation can depend
on the sampled implementation context. -/
structure Outcome where
  result : Option (Digest × Digest)
  executes : Digest → Prop

def wrong (v : Release) (x : Outcome) : Prop :=
  ∃ id claim, x.result = some (id,claim) ∧ (id ≠ v.id ∨ ¬ x.executes claim)

def agrees (v : Release) (x : Outcome) (t : Trial K) : Prop :=
  ∀ id claim, x.result = some (id,claim) →
    id = v.id ∧ claim = t.claim ∧ accepted v t ∧ (v.valid claim → x.executes claim)

theorem transfer_one (v : Release) (x : Outcome) (t : Trial K)
    (w : wrong v x) (same : agrees v x t) : accepted v t ∧ ¬ v.valid t.claim := by
  obtain ⟨id,claim,ok,fail⟩ := w
  obtain ⟨hid,hclaim,yes,runs⟩ := same id claim ok
  exact ⟨yes,fun good => fail.elim (fun ne => ne hid) (fun stop => stop (runs (hclaim.symm ▸ good)))⟩

/-- Uniform finite samples, with multiplicity encoded by separate indices.
Pairing does not require independence of the two experiments. -/
structure Pairing (real : Finset A) (space : Finset M) (q : Nat) (Ω : Type) where
  pool : Finset Ω
  live : pool.Nonempty
  implementation : Ω → A
  tape : Ω → List (Reply M)
  left : ∀ f : A → Prop,
    (pool.filter fun w => f (implementation w)).card * real.card =
      (real.filter f).card * pool.card
  right : ∀ g : List (Reply M) → Bool,
    (pool.filter fun w => g (tape w) = true).card * (draws space).card ^ q =
      count (draws space) g q [] * pool.card

variable {real : Finset A} {q : Nat}

def gaps (j : Pairing real space q Ω) (v : Release) (impl : A → Outcome)
    (o : Observe K M) :=
  j.pool.filter fun w => ¬ agrees v (impl (j.implementation w)) (o (j.tape w))

theorem split_pair (j : Pairing real space q Ω) (v : Release) (impl : A → Outcome)
    (o : Observe K M) :
    (j.pool.filter fun w => wrong v (impl (j.implementation w))).card ≤
      (j.pool.filter fun w => bad v o (j.tape w) = true).card + (gaps j v impl o).card := by
  apply Nat.le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro w hw
  obtain ⟨mem,fail⟩ := Finset.mem_filter.mp hw
  apply Finset.mem_union.mpr
  by_cases h : agrees v (impl (j.implementation w)) (o (j.tape w))
  · exact .inl (Finset.mem_filter.mpr ⟨mem,decide_eq_true (transfer_one v _ _ fail h)⟩)
  · exact .inr (Finset.mem_filter.mpr ⟨mem,h⟩)

private theorem scale {a b c d t : Nat} (pos : 0 < d) (eq : a*d = c*b)
    (cap : c*2^209 ≤ t*d) : a*2^209 ≤ t*b := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm a,eq,Nat.mul_right_comm c,Nat.mul_right_comm t]
  exact Nat.mul_le_mul_right _ cap

/-- Full adaptive tapes. The plan must fit the same trial budget across
histories, but the frames need not share a circuit mix or successful receipt.
Amounts are integral multiples of 2^-209. -/
theorem coupled_units (j : Pairing real space q Ω) (v : Release) (impl : A → Outcome)
    (o : Observe K M) (extra : List (Reply M) → Bool) (plan : Plan space)
    {b a r d : Nat} (nonempty : (draws space).Nonempty)
    (trials : Fits (fun h => (plan h).choice) q [] b)
    (localBound : count (draws space) (algebra v o extra plan) q [] * 2^209 ≤
      a * (draws space).card ^ q)
    (outside : count (draws space) (residual v o extra) q [] * 2^209 ≤
      r * (draws space).card ^ q)
    (couplingLoss : (gaps j v impl o).card * 2^209 ≤ d * j.pool.card) :
    (real.filter fun x => wrong v (impl x)).card * 2^209 ≤ (b + a + r + d) * real.card := by
  have split := NativeAttempts.partition plan _ _ _ q [] (classify v o extra plan q [] trivial)
  have h := Nat.mul_le_mul_right (2^209) split
  rw [Nat.add_mul,Nat.add_mul] at h
  have cost := h.trans (Nat.add_le_add (Nat.add_le_add
    (path_budget _ _ _ _ trials) localBound) outside)
  rw [← Nat.add_mul,← Nat.add_mul] at cost
  have ideal := scale (Nat.pow_pos (Finset.card_pos.mpr nonempty)) (j.right (bad v o)) cost
  have pair := Nat.mul_le_mul_right (2^209) (split_pair j v impl o)
  rw [Nat.add_mul] at pair
  have total := pair.trans (Nat.add_le_add ideal couplingLoss)
  rw [← Nat.add_mul] at total
  exact scale (Finset.card_pos.mpr j.live) (j.left (fun x => wrong v (impl x))).symm total

theorem to_140 {cost n m : Nat} (paid : n * 2^209 ≤ cost * m) (room : cost ≤ target) :
    n * 2^140 ≤ m := by
  have actual := paid.trans (Nat.mul_le_mul_right _ room)
  change n * 2^209 ≤ 2^69 * m at actual
  rw [show 209 = 140 + 69 by rfl,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (2^69)] at actual
  exact Nat.le_of_mul_le_mul_right actual (by decide)

theorem coupled_140 (j : Pairing real space q Ω) (v : Release) (impl : A → Outcome)
    (o : Observe K M) (extra : List (Reply M) → Bool) (plan : Plan space)
    {b a r d : Nat} (live : real.Nonempty) (nonempty : (draws space).Nonempty)
    (trials : Fits (fun h => (plan h).choice) q [] b)
    (localBound : count (draws space) (algebra v o extra plan) q [] * 2^209 ≤
      a * (draws space).card ^ q)
    (outside : count (draws space) (residual v o extra) q [] * 2^209 ≤
      r * (draws space).card ^ q)
    (couplingLoss : (gaps j v impl o).card * 2^209 ≤ d * j.pool.card)
    (room : b + a + r + d ≤ target) :
    0 < real.card ∧ (real.filter fun x => wrong v (impl x)).card * 2^140 ≤ real.card := by
  exact ⟨Finset.card_pos.mpr live, to_140 (coupled_units j v impl o extra plan nonempty
    trials localBound outside couplingLoss) room⟩

/-- Specialize the flexible budget to one conservative NC1 allowance.
No second copy of the remaining headroom is available for the coupling. -/
theorem fund {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (allowance : Accepted c s ls out seen)
    (plan : Plan space) {l m r d : Nat}
    (covered : Covered plan q [] (slots (components ls) ls.length) l m)
    (room : extraCost l m + r + d ≤ remaining) :
    ∃ b, Fits (fun h => (plan h).choice) q [] b ∧
      b + ((components ls).map other).sum + r + d ≤ target := by
  refine ⟨_,covered_fits plan covered (Nat.le_refl _),?_⟩
  have cap := metered_run allowance.run (coverage ls)
  simp only [counts,List.length_map] at cap
  have sum := exact_split (components ls) ls.length
  have eq := comparison.2.2.2
  unfold credit
  omega

/-- Scheduled FF09 corollary. The allowance is a single budget witness.
Coverage, local reduction and residual billing must hold for the same plan
and both marginals of the same pairing. No assumption of independence. -/
theorem ff09_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (allowance : Accepted c s ls out seen)
    (j : Pairing real space q Ω) (v : Release) (impl : A → Outcome)
    (o : Observe K M) (extra : List (Reply M) → Bool) (plan : Plan space)
    {l m r d : Nat} (live : real.Nonempty) (nonempty : (draws space).Nonempty)
    (covered : Covered plan q [] (slots (components ls) ls.length) l m)
    (localBound : count (draws space) (algebra v o extra plan) q [] * 2^209 ≤
      ((components ls).map other).sum * (draws space).card ^ q)
    (outside : count (draws space) (residual v o extra) q [] * 2^209 ≤
      r * (draws space).card ^ q)
    (couplingLoss : (gaps j v impl o).card * 2^209 ≤ d * j.pool.card)
    (room : extraCost l m + r + d ≤ remaining) :
    0 < real.card ∧ (real.filter fun x => wrong v (impl x)).card * 2^140 ≤ real.card := by
  obtain ⟨_,fits,paid⟩ := fund allowance plan covered room
  exact coupled_140 j v impl o extra plan live nonempty fits localBound outside couplingLoss paid

/-- With the cap allowance, a loss as large as 2^-142 by itself no longer
fits. 2^-143 can fit if there is room for every other term as well. -/
theorem loss_example :
    remaining < 2^(209-142) ∧ 2^(209-143) + 70228585314057212998 = remaining :=
  by decide +kernel

#print axioms ff09_140
#print axioms loss_example
#print axioms transfer_one
#print axioms split_pair
#print axioms coupled_units
#print axioms to_140
#print axioms coupled_140
#print axioms fund
end Ledger.NativeReceiptBudget
end
