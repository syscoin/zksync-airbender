import NativeWorkGate

/-!
SYSCOIN. Couple finite plays by matching public returns within a fixed
classification of the external coins. Each row on the left has a dummy
table. A permutation sends rows to the full product on the right. Neither
endpoint conditions on acceptance. Matching acts on finished plays only.

For each public return, match the smaller eligible multiplicity. Charge
the public shortfall and then just the decrease in matchable pairs caused
by the all-claims execution checks. Neither input counts wrong receipts.
Deterministic replay supplies no distributional bound on fixed BLAKE2s.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.DecisionTransfer
open Finset NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open WorkView WorkStops.CPU
open NativeSampler.DrawLayout.Paired (tableHash)
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit

section Matching
variable {Ω A : Type} [Fintype Ω] (x y : Ω → Option A)

def countAt (a : Option A) := (univ.filter fun w => x w = a).card

/-- Compare all non-rejected labels, with multiplicities and no absolute
value on the reverse difference. Only the finite support of x is needed. -/
def shortfall :=
  ∑ a ∈ (univ.image x).erase none, (countAt x a - countAt y a)

def keep (p : Ω → Prop) (w : Ω) := if p w then x w else none

/-- Additional pairs removed by eligibility tests, capped separately in
each bin at the number of pairs that could match before those tests. -/
def erosion (p q : Ω → Prop) :=
  ∑ a ∈ (univ.image x).erase none, (min (countAt x a) (countAt y a) -
    min (countAt (keep x p) a) (countAt (keep y q) a))

def lost (p q : Ω → Prop) (σ : Equiv.Perm Ω) :=
  univ.filter fun w => x w ≠ none ∧
    ¬ (keep x p w = x w ∧ keep y q (σ w) = x w)

private theorem mem_lost (p q : Ω → Prop) (σ : Equiv.Perm Ω) (w : Ω) :
    w ∈ lost x y p q σ ↔ x w ≠ none ∧ ¬ (keep x p w = x w ∧ keep y q (σ w) = x w) := by
  simp only [lost,mem_filter,mem_univ,true_and]

/-- Choose distinct rows for each requested copy of each label. -/
private theorem select_rows (n : Option A → Nat) (small : ∀ a, n a ≤ countAt x a) :
    ∃ u : ((a : Option A) × Fin (n a)) ↪ Ω, ∀ a i, x (u ⟨a,i⟩) = a := by
  have pick (a : Option A) : Nonempty (Fin (n a) ↪ {w // x w = a}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_subtype]
    exact small a
  let f := fun a => Classical.choice (pick a)
  let u := (Function.Embedding.sigmaMap (Function.Embedding.refl (Option A)) f).trans
    (Equiv.sigmaFiberEquiv x).toEmbedding
  exact ⟨u,fun a i => (f a i).property⟩

private theorem extend_rows {I : Type} (u v : I ↪ Ω) :
    ∃ σ : Equiv.Perm Ω, ∀ i, σ (u i) = v i := by
  let b := (Equiv.ofInjective u u.injective).symm.trans (Equiv.ofInjective v v.injective)
  refine ⟨b.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem b _ (show u i ∈ Set.range u from ⟨i,rfl⟩)]
  simp only [b,Equiv.trans_apply,Equiv.ofInjective_symm_apply,Equiv.ofInjective_apply]

private theorem pair_bins : ∃ σ : Equiv.Perm Ω, ∀ a,
    ((univ.filter fun w => x w = a).filter fun w => y (σ w) = a).card =
      min (countAt x a) (countAt y a) := by
  let n := fun a => min (countAt x a) (countAt y a)
  obtain ⟨u,hu⟩ := select_rows x n (fun a => min_le_left _ _)
  obtain ⟨v,hv⟩ := select_rows y n (fun a => min_le_right _ _)
  obtain ⟨σ,hσ⟩ := extend_rows u v
  refine ⟨σ,fun a => ?_⟩
  let rows := univ.filter fun w => x w = a
  let paired := rows.filter fun w => y (σ w) = a
  have lo : n a ≤ paired.card := by
    let f := fun i : Fin (n a) => u ⟨a,i⟩
    have inj : Function.Injective f := u.injective.comp (Function.Embedding.sigmaMk a).injective
    have sub : univ.image f ⊆ paired := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu a i⟩,by
        rw [show f i = u ⟨a,i⟩ from rfl,hσ,hv]⟩
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub
  have hi : paired.card ≤ countAt y a :=
    card_le_card_of_injOn σ (fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩)
      σ.injective.injOn
  exact Nat.le_antisymm (le_min (card_filter_le _ _) hi) lo

omit [Fintype Ω] in
private theorem kept {a : Option A} (ne : a ≠ none) (p : Ω → Prop) (w : Ω)
    (h : keep x p w = a) : p w ∧ x w = a := by
  unfold keep at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (ne h.symm).elim

/-- Match the eligible rows in every bin simultaneously. The public
deficit and the loss of eligible pairs partition the unmatched returns. -/
theorem match_returns (p q : Ω → Prop) :
    ∃ σ : Equiv.Perm Ω, (lost x y p q σ).card = shortfall x y + erosion x y p q := by
  obtain ⟨σ,pairs⟩ := pair_bins (keep x p) (keep y q)
  refine ⟨σ,?_⟩
  let labels := (univ.image x).erase none
  have cover : (lost x y p q σ).filter (fun w => x w ∈ labels) = lost x y p q σ :=
    filter_eq_self.mpr fun w hw => mem_erase.mpr
      ⟨(mem_filter.mp hw).2.1,mem_image_of_mem x (mem_univ w)⟩
  unfold shortfall erosion
  rw [← cover,← sum_card_fiberwise_eq_card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ne := (mem_erase.mp ha).1
  let rows := univ.filter fun w => x w = a
  let ok := fun w => keep x p w = a ∧ keep y q (σ w) = a
  have diff : (lost x y p q σ).filter (fun w => x w = a) =
      rows.filter (fun w => ¬ ok w) := by
    ext w
    simp only [lost,rows,ok,mem_filter,mem_univ,true_and]
    by_cases eq : x w = a
    · simp only [eq,true_and,and_true]
      exact ⟨And.right,fun h => ⟨ne,h⟩⟩
    · simp only [eq,and_false,false_and]
  have size : (rows.filter ok).card =
      min (countAt (keep x p) a) (countAt (keep y q) a) := by
    rw [← pairs a]
    congr 1
    ext w
    simp only [rows,ok,mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.2,fun h => ⟨(kept x ne p _ h.1).2,h⟩⟩
  have sub : countAt (keep y q) a ≤ countAt y a :=
    card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,(kept y ne q w (mem_filter.mp hw).2).2⟩
  have split := card_filter_add_card_filter_not (s := rows) ok
  rw [size] at split
  change _ = countAt x a at split
  rw [diff]
  omega

end Matching

variable {C J K L : Type} (coins : Finset C) (e : Nat)

/-- A dummy table on the fixed side supplies the exact common denominator.
Coins index occurrences. Two identical scenarios can have different indices. -/
abbrev Row := ↥coins × Table e

theorem right_marginal (σ : Equiv.Perm (Row coins e)) (P : C → Table e → Prop) :
    (univ.filter fun w => P (σ w).1.val (σ w).2).card =
      ∑ c ∈ coins, (univ.filter (P c)).card := by
  let f := fun w : Row coins e => if P w.1.val w.2 then 1 else 0
  rw [card_filter]
  change (∑ w, f (σ w)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type,univ_eq_attach]
  simpa only [card_filter] using sum_attach coins (fun c => (univ.filter (P c)).card)

theorem left_marginal (P : C → Prop) :
    (univ.filter fun w : Row coins e => P w.1.val).card =
      (coins.filter P).card * Fintype.card (Table e) := by
  have h := right_marginal coins e (Equiv.refl _) (fun c _ => P c)
  refine h.trans ?_
  rw [card_filter P, sum_mul]
  apply sum_congr rfl
  intro c _
  by_cases yes : P c <;> simp [yes]

variable (v : Release) (key : Boundary.Hash) (game : C → Scenario J K)

/-- One and the same table answers every visit in this play. In particular
a full read following a probe cannot sample another work word. -/
def tablePlay (s : Scenario J K) (f : Table e) :=
  play s.next (atHash s.req (mode s) (tableHash f)) s.fuel []

def model (s : Scenario J K) (h : Seen J) :=
  outcome v key (s.finish h) (s.executes h)

/-- Interface for an ordered BLAKE2s emitter. This identifies a particular
checked log, without requiring a returned log on rejected samples. -/
theorem replay_left (b : Quota) (plan : Concrete.Plan J) (s : Scenario J K) (h : Seen J)
    (reads : authentic s h) (len : h.length ≤ s.fuel) (stop : s.next h = none)
    (fits : check b (issued plan h) = true) (z : J → Raw) :
    let t := gated b plan s
    h = visible t (blakeLog t.req t.test (ask t) t.fuel e z) ∧
      model v key s h = model v key t (fixed t) := by
  intro t
  have eq := recorded_blake t h (gated_complete b plan s h ⟨reads,len,stop⟩ fits) e z
  have same : h = fixed t := eq.trans (WorkView.blake t.next t.req t.fuel t.test z)
  exact ⟨eq,congrArg (model v key t) same⟩

def left (w : Row coins e) :=
  model v key (game w.1.val) (fixed (game w.1.val))

def right (w : Row coins e) :=
  model v key (game w.1.val) (tablePlay e (game w.1.val) w.2)

section Events
variable {Ω : Type} [Fintype Ω] (X Y : Ω → Outcome)

def failures := univ.filter fun w => wrong v (X w)

/-- Compare the two decisions, retaining the reverse mass for cancellation. -/
def forward (σ : Equiv.Perm Ω) := failures v X \ failures v (Y ∘ σ)
def reverse (σ : Equiv.Perm Ω) := failures v (Y ∘ σ) \ failures v X

private theorem cancel (σ : Equiv.Perm Ω) :
    (failures v X).card - (failures v (Y ∘ σ)).card =
      (forward v X Y σ).card - (reverse v X Y σ).card := by
  have h := card_sdiff_add_card (failures v X) (failures v (Y ∘ σ))
  have k := card_sdiff_add_card (failures v (Y ∘ σ)) (failures v X)
  rw [union_comm] at k
  unfold forward reverse
  omega

end Events

variable {bits : Nat}

private theorem decision_iff (p : Profile v key bits) (s : Scenario J K) (h : Seen J) :
    wrong v (model v key s h) ↔ decision s v key h :=
  Adapter.wrong_iff p _ _

/-- Exact truncated excess for *any* permutation, even if it couples
different schedules. The ideal marginal is joint in coin and table. -/
theorem excess_eq (p : Profile v key bits) (σ : Equiv.Perm (Row coins e)) :
    let X := left coins e v key game
    let Y := right coins e v key game
    excess v key coins game e =
      (forward v X Y σ).card - (reverse v X Y σ).card := by
  intro X Y
  rw [← cancel]
  have l : (failures v X).card =
      (fixedLoss v key coins game).card * Fintype.card (Table e) := by
    simp only [failures,X,left,decision_iff v key p]
    exact left_marginal coins e (fun c => decision (game c) v key (fixed (game c)))
  have r : (failures v (Y ∘ σ)).card = ∑ c ∈ coins, idealCount (game c) v key e := by
    simp only [failures,Y,Function.comp_apply,right,decision_iff v key p]
    exact right_marginal coins e σ (fun c f =>
      decision (game c) v key (tablePlay e (game c) f))
  rw [l,r]
  rfl

section Transfer
variable {Ω : Type} [Fintype Ω] (label : Ω → L) (policy : L → Digest → Prop)
    (X Y : Ω → Outcome)

/-- The label is fixed from external inputs. A ticket contains neither
the execution judgment nor an indication of whether this return is wrong. -/
def ticket (w : Ω) := (X w).result.map (fun r => (label w,r))

def supports (w : Ω) := ∀ d, policy (label w) d → (X w).executes d

def reflects (w : Ω) := ∀ d, (Y w).executes d → policy (label w) d

/-- The forward disagreement can occur only on an unmatched fixed
return. Both execution implications hold for every claim in the class. -/
theorem forward_subset (σ : Equiv.Perm Ω) :
    forward v X Y σ ⊆ lost (ticket label X) (ticket label Y)
      (supports label policy X) (reflects label policy Y) σ := by
  intro w hw
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hw
  obtain ⟨id,d,returned,bad⟩ := (mem_filter.mp hx).2
  have eq : ticket label X w = some (label w,id,d) := by
    simp only [ticket,returned,Option.map_some]
  have ne : ticket label X w ≠ none := by rw [eq]; simp
  rw [mem_lost]
  refine ⟨ne,?_⟩
  rintro ⟨h,k⟩
  have ok := (kept _ ne _ _ h).1
  obtain ⟨compatible,same⟩ := kept _ ne _ _ k
  have pair := same.trans eq
  unfold ticket at pair
  cases ret : (Y (σ w)).result with
  | none => simp [ret] at pair
  | some r =>
    simp only [ret,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pair
    apply hy
    refine mem_filter.mpr ⟨mem_univ _,id,d,ret.trans (congrArg some pair.2),?_⟩
    apply bad.imp_right
    intro no yes
    apply no
    apply ok d
    rw [← pair.1]
    exact compatible d yes

end Transfer

variable (tag : C → L) (policy : L → Digest → Prop)

def classOf (w : Row coins e) := tag w.1.val

/-- Fixed versus shared-table public return frequencies across all coins.
This quantity does not inspect the execution relation. -/
def publicLoss :=
  let label := classOf coins e tag
  shortfall (ticket label (left coins e v key game)) (ticket label (right coins e v key game))

/-- Decrease in matchable mass when enforcing the two semantic implications.
A bin with no public match costs nothing here, even if both sides fail
their semantic checks. -/
def executionLoss :=
  let label := classOf coins e tag
  let X := left coins e v key game
  let Y := right coins e v key game
  erosion (ticket label X) (ticket label Y) (supports label policy X) (reflects label policy Y)

theorem excess_le (p : Profile v key bits) :
    excess v key coins game e ≤ publicLoss coins e v key game tag +
      executionLoss coins e v key game tag policy := by
  let label := classOf coins e tag
  let X := left coins e v key game
  let Y := right coins e v key game
  obtain ⟨σ,matched⟩ := match_returns (ticket label X) (ticket label Y)
    (supports label policy X) (reflects label policy Y)
  rw [excess_eq coins e v key game p σ]
  exact (Nat.sub_le _ _).trans
    ((card_le_card (forward_subset v label policy X Y σ)).trans_eq matched)

/-- Independent distributional inputs for the same classified ensemble.
Both rates use 2^-256. No conditioning on a successful return is allowed. -/
structure Comparison (pub sem : Nat) : Prop where
  publicBound : publicLoss coins e v key game tag * 2^256 ≤
    pub * (coins.card * Fintype.card (Table e))
  executionBound : executionLoss coins e v key game tag policy * 2^256 ≤
    sem * (coins.card * Fintype.card (Table e))

variable (b : Quota) (plans : C → Concrete.Plan J) {pub sem delta : Nat}

/-- Exact advantage argument of Concrete.gated_140. No overlap or
implementation cost is included in the fixed-hash comparison. -/
theorem gated_advantage (p : Profile v key bits)
    (dist : Comparison coins e v key (fun c => gated b (plans c) (game c)) tag policy pub sem)
    (budget : pub + sem ≤ delta) :
    excess v key coins (fun c => gated b (plans c) (game c)) e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)) := by
  have bound := Nat.mul_le_mul_right (2^256)
    (excess_le coins e v key (fun c => gated b (plans c) (game c)) tag policy p)
  rw [Nat.add_mul] at bound
  refine (bound.trans (Nat.add_le_add dist.publicBound dist.executionBound)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ budget

/-- Use the existing shared-stream charge and round delta only once.
All other inputs of the stopped receipt theorem remain explicit. -/
theorem compared_140 [Fintype J] (live : coins.Nonempty)
    (logbook : C → Seen J) (impl : C → Outcome)
    {width a r d m : Nat} {fallback : Adapter.Reader} (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Paid (gated b (plans c) (game c)) v key bits fallback
      width b.lookups b.components b.programs a r d)
    (dist : Comparison coins e v key (fun c => gated b (plans c) (game c)) tag policy pub sem)
    (budget : pub + sem ≤ delta)
    (correspondence : (coins.filter fun c =>
      ¬ certified b (plans c) (game c) v key (logbook c) (impl c)).card *
        2^209 ≤ m * coins.card)
    (room : price width b.lookups b.components b.programs a r d + units delta + m ≤ target) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  gated_140 b coins live plans game logbook impl p paid
    (gated_advantage coins e v key game tag policy b plans p dist budget) correspondence room

#print axioms match_returns
#print axioms right_marginal
#print axioms left_marginal
#print axioms replay_left
#print axioms excess_eq
#print axioms forward_subset
#print axioms excess_le
#print axioms gated_advantage
#print axioms compared_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.DecisionTransfer
end
