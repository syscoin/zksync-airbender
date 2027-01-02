import NativeWhirCoverage
import WhirProgress
import WhirCertificate
import NativeWorkWidths
import NativeTableAudit

/-!
Unified native140, Shift(i=1). One preselected query-work trial on a finite
pool, including rejected outcomes. This is a local implication, with no
sampling conclusion from the Rust schedule, fixed hash or number of starts.

The GKR output is reused as-is. Its batching draw has already occurred.
The shift uses neither a new GKR event nor the batch, fold or OOD charges.
The next list is Johnson, while the query miss factor is still unique decoding.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal
open RetainedEpilogue.Unified (Seed)
open RetainedEpilogue.Unified.Whir
open Syscoin.BabyBear6.E39610A6
open Finset Polynomial
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] NativeSampler.support

/-- The full query triples, including original positions, survive sorting.
In particular equal raw addresses need not be distinct. -/
theorem checked_positions {t p o es r x xs b} (h : Evidence t p o es r x xs b) :
    let ws := queryWords RetainedEpilogue.Unified.Blake.hashes o x
    (xs.map Opening.query).Perm ((List.range cfg.count).map (readQuery ws)) ∧
    ∀ y ∈ xs, y.query.q < cfg.count ∧ recover y.query.tree = y.query.raw ∧
      ∀ col < cfg.cols, 2*col < y.proof.words.length ∧ 2*col+1 < y.proof.words.length := by
  let ws := queryWords RetainedEpilogue.Unified.Blake.hashes o x
  have eq : xs.map Opening.query = ordered ws := h.openings.order.1
  refine ⟨eq ▸ ?_, ?_⟩
  · exact List.mergeSort_perm _ first
  · intro y hy
    have mem : y.query ∈ ordered ws := eq ▸ List.mem_map_of_mem hy
    obtain ⟨bound,_,_,_,_,inv⟩ := within ws _ mem
    exact ⟨bound,inv,pairs (h.openings.checks y hy)⟩

/-- Project the first six words of the *fresh* digest after all query
words. The ungated lane order starts at word zero. -/
def deltaWords (s : Seed) : List Nat :=
  NativeSampler.words (NC4.Whir.sample 0 (fun j => ⟨(s j).toNat,(s j).isLt⟩))

private theorem delta_mem (s : Seed) : deltaWords s ∈ NativeSampler.support NativeSampler.limit := by
  have anyDraw (n : Nat) (d : NativeSampler.Draw n) :
      NativeSampler.words d ∈ NativeSampler.support n := by
    rw [NativeSampler.support]
    exact mem_image_of_mem _ (mem_univ d)
  exact anyDraw _ (NC4.Whir.sample 0 (fun j => ⟨(s j).toNat,(s j).isLt⟩))

/-- An occurrence on the ambient pool. The agreement set is chosen before
the queries. The discrepancy vectors may depend on the ordered draws but
must be fixed before delta. Sampling below specifies the needed fiber laws. -/
structure Trial where
  workWord : Nat
  raw : Nat → Nat
  block : List Nat
  agree : Finset Nat
  vectors : Finset (Nat → L)

def passes (a : Trial) := a.workWord ≤ (2^32 - 1) >>> cfg.queryBits

def matchesThrough (a : Trial) (n : Nat) := passes a ∧ ∀ i < n, a.raw i ∈ a.agree

/-- Coefficients 0 and 1 are the carried discrepancy and the OOD difference.
Query position i has exponent i+2, even on a repeated raw address. -/
def correction (v : Nat → L) (d : L) : L :=
  ∑ i ∈ range (cfg.count + 2), v i * d^i

def poly (v : Nat → L) : L[X] :=
  ∑ i ∈ range (cfg.count + 2), C (v i) * X^i

private theorem degree (v : Nat → L) : (poly v).natDegree ≤ cfg.count + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem collision {v : Nat → L} {i : Nat} {d : L}
    (hi : i < cfg.count) (ne : v (i+2) ≠ 0) (eq : correction v d = 0) :
    poly v ≠ 0 ∧ (poly v).eval d = 0 := by
  constructor
  · have index : i+2 ∈ range (cfg.count+2) := mem_range.mpr (Nat.add_lt_add_right hi 2)
    have c : (poly v).coeff (i+2) = v (i+2) := by
      rw [poly,finsetSum_coeff]
      simp only [coeff_C_mul_X_pow, sum_ite_eq, ite_eq_left index]
    intro zero
    exact ne (by rw [← c,zero,coeff_zero])
  · simpa only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,correction] using eq

/-- The zero polynomial contributes no exceptional blocks. -/
def rootsFor (v : Nat → L) : Finset (List Nat) :=
  (NativeSampler.support NativeSampler.limit).filter fun w =>
    poly v ≠ 0 ∧ (poly v).eval (Native.point w) = 0

private theorem root_count (v : Nat → L) :
    (rootsFor v).card ≤ 729 * (cfg.count + 1) := by
  by_cases hz : poly v = 0
  · simp [rootsFor,hz]
  have mem : ∀ w ∈ (rootsFor v).toList, w ∈ NativeSampler.support NativeSampler.limit ∧
      (poly v).eval (Native.point w) = 0 := by
    intro w hw
    obtain ⟨m,_,eq⟩ := mem_filter.mp (mem_toList.mp hw)
    exact ⟨m,eq⟩
  have b := Native.fixedPolynomial _ hz _ (rootsFor v).nodup_toList
    (fun w h => (NativeSampler.valid (mem w h).1).1)
    (fun w h => (NativeSampler.valid (mem w h).1).2) (fun w h => (mem w h).2)
  rw [length_toList] at b
  exact b.trans (Nat.mul_le_mul_left _ (degree v))

/-- The semantic premise for one checked shift. For each opening outside
the pre-query agreement set, the next-oracle argument must produce a
candidate with a nonzero discrepancy there and a matching corrected claim.
This includes interpretation of the committed leaves and native Ext6 words.
There is no hypothesis that either the query miss or the root event is rare. -/
def checkedShift (a : Trial) : Prop :=
  ∃ t p o es r x xs b, Evidence t p o es r x xs b ∧
    a.workWord = (x.querySeed RetainedEpilogue.Unified.Blake.hashes o 0).toNat ∧
    (∀ i < cfg.count, a.raw i = bitsAt (queryWords RetainedEpilogue.Unified.Blake.hashes o x) i) ∧
    a.block = deltaWords (setupRound o x).seed ∧
    ∀ y ∈ xs, y.query.raw ∉ a.agree →
      ∃ v ∈ a.vectors, v (y.query.q+2) ≠ 0 ∧ correction v (Native.point a.block) = 0

theorem shift_cases {a : Trial} (h : checkedShift a) :
    matchesThrough a cfg.count ∨ (passes a ∧ a.block ∈ a.vectors.biUnion rootsFor) := by
  obtain ⟨t,p,o,es,r,x,xs,b,ev,word,raw,block,link⟩ := h
  have paid : passes a := by
    rw [passes,word]
    exact of_decide_eq_true ev.work.query
  by_cases all : ∀ i < cfg.count, a.raw i ∈ a.agree
  · exact .inl ⟨paid,all⟩
  push Not at all
  obtain ⟨i,hi,miss⟩ := all
  let ws := queryWords RetainedEpilogue.Unified.Blake.hashes o x
  have mem : readQuery ws i ∈ xs.map Opening.query :=
    (checked_positions ev).1.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hi))
  obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
  rw [raw i hi] at miss
  have bad : y.query.raw ∉ a.agree := by rw [e]; exact miss
  obtain ⟨v,hv,ne,eq⟩ := link y hy bad
  have hit := collision ((checked_positions ev).2 y hy).1 ne eq
  exact .inr ⟨paid,mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨block ▸ delta_mem _,hit⟩⟩⟩

variable {Ω B D : Type}

/-- Conditional point mass, stated as counts so empty fibers are harmless.
No independence between events or distinctness of sampled values is needed. -/
def PointCap [DecidableEq B] [DecidableEq D] (s : Finset Ω) (label : Ω → B)
    (draw : Ω → D) (size : Nat) : Prop :=
  ∀ b ∈ s.image label, ∀ z,
    ((s.filter fun w => label w = b).filter fun w => draw w = z).card * size ≤
      (s.filter fun w => label w = b).card

private theorem fiber_bound [DecidableEq B] [DecidableEq D]
    {s t : Finset Ω} {label : Ω → B} {draw : Ω → D} {size : Nat}
    (law : PointCap s label draw size) (sub : t ⊆ s)
    (sets : B → Finset D) (cap : ℝ)
    (small : ∀ w ∈ s, ((sets (label w)).card : ℝ) ≤ cap)
    (covered : ∀ w ∈ t, draw w ∈ sets (label w)) :
    (t.card : ℝ) * size ≤ cap * s.card := by
  have mt : Set.MapsTo label ↑t ↑(s.image label) :=
    fun _ hw => mem_image_of_mem _ (sub hw)
  have ms : Set.MapsTo label ↑s ↑(s.image label) := fun _ hw => mem_image_of_mem _ hw
  rw [card_eq_sum_card_fiberwise mt,card_eq_sum_card_fiberwise ms,
      Nat.cast_sum,Nat.cast_sum,sum_mul,mul_sum]
  refine sum_le_sum fun b hb => ?_
  let src := s.filter fun w => label w = b
  let dst := t.filter fun w => label w = b
  have md : Set.MapsTo draw ↑dst ↑(sets b) := by
    intro w hw
    obtain ⟨mem,e⟩ := mem_filter.mp hw
    exact e ▸ covered w mem
  have count : dst.card * size ≤ (sets b).card * src.card := by
    rw [card_eq_sum_card_fiberwise md,sum_mul]
    calc
      _ ≤ ∑ _z ∈ sets b, src.card := by
        refine sum_le_sum fun z _ => ?_
        have le : (dst.filter fun w => draw w = z) ⊆ (src.filter fun w => draw w = z) :=
          filter_subset_filter _ (filter_subset_filter _ sub)
        exact (Nat.mul_le_mul_right _ (card_le_card le)).trans (law b hb z)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have h : (dst.card : ℝ) * size ≤ ((sets b).card : ℝ) * src.card := by exact_mod_cast count
  obtain ⟨w,hw,e⟩ := mem_image.mp hb
  have lim : ((sets b).card : ℝ) ≤ cap := e ▸ small w hw
  exact h.trans (mul_le_mul_of_nonneg_right lim (Nat.cast_nonneg _))

def base := (Whir.config .l24_4x).base
def nextRound := (Whir.config .l24_4x).inner.headD base

theorem pinned :
    cfg.count = base.queries ∧ cfg.queryBits = base.queryWork ∧
    cfg.foldBits = base.foldWork ∧ cfg.oodBits = nextRound.oodWork ∧
    base.m = 0 ∧ base.rateLog = 2 ∧ nextRound.m = 8 ∧ nextRound.rateLog = 3 ∧
    (WorkStops.CPU.Widths.ff09 .unified_reduced_machine).take 4 =
      [10,cfg.foldBits,cfg.oodBits,cfg.queryBits] ∧
    (NC4.Whir.blocks .unified_reduced_machine).head? = some (cfg.steps,cfg.foldBits) := by
  decide +kernel

variable (s : Finset Ω) (a : Ω → Trial)
def paid := s.filter fun w => passes (a w)
def streak (n : Nat) := s.filter fun w => matchesThrough (a w) n
def cancel := (paid s a).filter fun w => (a w).block ∈ (a w).vectors.biUnion rootsFor

/-- Work is for a fixed opportunity, never a postselected winner. Query
point caps condition on work, prior matches and the agreement set. The
six-word cap conditions on work and the entire list of candidate vectors. -/
structure Laws : Prop where
  work : (paid s a).card * 2^cfg.queryBits ≤ s.card
  proximity : ∀ w ∈ paid s a, (a w).agree.card ≤ 5 * 2^22
  queries : ∀ i < cfg.count, PointCap (streak s a i) (fun w => (a w).agree)
    (fun w => (a w).raw i) (2^cfg.width)
  johnson : ∀ w ∈ paid s a, ((a w).vectors.card : ℝ) ≤ Whir.listSize nextRound
  fresh : PointCap (paid s a) (fun w => (a w).vectors) (fun w => (a w).block) (2^192)

private theorem misses (h : Laws s a) (n : Nat) (hn : n ≤ cfg.count) :
    ((streak s a n).card : ℝ) ≤ Whir.miss base ^ n * (paid s a).card := by
  have rate : Whir.miss base = 5/8 := by
    rw [Whir.miss_eq,ite_eq_left pinned.2.2.2.2.1]
    change ((4:Nat) + 1 : ℝ) / (2 * (4:Nat)) = _
    norm_num
  induction n with
  | zero => simp [streak,matchesThrough,paid]
  | succ i ih =>
    have sub : streak s a (i+1) ⊆ streak s a i := by
      intro w hw
      obtain ⟨m,g,q⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨m,g,fun j hj => q j (Nat.lt_succ_of_lt hj)⟩
    have b := fiber_bound (h.queries i hn) sub id (Whir.miss base * ↑(2^cfg.width : Nat))
      (by
        intro w hw
        have e := mem_filter.mp hw
        have p := h.proximity w (mem_filter.mpr ⟨e.1,e.2.1⟩)
        rw [rate]
        change ((a w).agree.card : ℝ) ≤ 5/8 * ↑(2^25 : Nat)
        exact (Nat.cast_le.mpr p).trans (by norm_num))
      (fun _ hw => (mem_filter.mp hw).2.2 i (Nat.lt_succ_self i))
    rw [mul_right_comm (Whir.miss base)] at b
    rw [pow_succ',mul_assoc]
    exact (le_of_mul_le_mul_right b (by positivity)).trans
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (by rw [rate]; norm_num))

private theorem cancels (h : Laws s a) :
    ((cancel s a).card : ℝ) ≤
      Whir.listSize nextRound * (base.queries + 1) * Whir.mass * (paid s a).card := by
  have b := fiber_bound h.fresh (show cancel s a ⊆ paid s a from filter_subset _ _)
    (fun vs => vs.biUnion rootsFor) (Whir.listSize nextRound * (729 * (base.queries + 1)))
    (by
      intro w hw
      have le : ((a w).vectors.biUnion rootsFor).card ≤
          (a w).vectors.card * (729 * (cfg.count + 1)) := by
        apply card_biUnion_le.trans
        exact (sum_le_sum (fun v _ => root_count v)).trans (by rw [sum_const,smul_eq_mul])
      rw [pinned.1] at le
      apply (Nat.cast_le.mpr le).trans
      push_cast
      exact mul_le_mul_of_nonneg_right (h.johnson w hw) (by positivity))
    (fun _ hw => (mem_filter.mp hw).2)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(2^192 : Nat) by positivity)
  apply b.trans
  unfold Whir.mass
  push_cast
  exact le_of_eq (by ring)

def shiftError := (Whir.miss base ^ base.queries +
  Whir.listSize nextRound * (base.queries + 1) * Whir.mass) / 2^base.queryWork

/-- Zero-based slot 5, after the five OOD entries. -/
theorem slot : Whir.Floor shiftError 155 :=
  (Whir.component_floors .unified_reduced_machine).get (i := 5)
    (by decide +kernel) (by decide +kernel)

theorem shift_bound (h : Laws s a) :
    (s.filter fun w => checkedShift (a w)).card * 2^209 ≤ 2^54 * s.card := by
  have sub : (s.filter fun w => checkedShift (a w)) ⊆ streak s a cfg.count ∪ cancel s a := by
    intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    rcases shift_cases e with l|⟨g,r⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨m,l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,g⟩,r⟩)
  have u := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at u
  have b := u.trans (add_le_add (misses s a h cfg.count le_rfl) (cancels s a h))
  rw [← add_mul,pinned.1] at b
  have power : ((paid s a).card : ℝ) * 2^base.queryWork ≤ s.card := by
    rw [← pinned.2.1]
    exact_mod_cast h.work
  have model : ((s.filter fun w => checkedShift (a w)).card : ℝ) ≤ shiftError * s.card := by
    apply b.trans
    rw [show Whir.miss base ^ base.queries +
      Whir.listSize nextRound * (base.queries + 1) * Whir.mass =
        shiftError * 2^base.queryWork from (div_mul_cancel₀ _ (by positivity)).symm,
      mul_assoc,mul_comm _ ((paid s a).card : ℝ)]
    exact mul_le_mul_of_nonneg_left power (le_trans (by positivity) slot.1.le)
  have lim := model.trans (mul_le_mul_of_nonneg_right slot.2 (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at lim
  have n : (s.filter fun w => checkedShift (a w)).card * 2^155 ≤ s.card := by exact_mod_cast lim
  rw [show 209 = 155 + 54 by rfl,pow_add,← Nat.mul_assoc,Nat.mul_comm (2^54)]
  exact Nat.mul_le_mul_right _ n

open QueryOracle QueryOracle.History FreshTrials NativeAttempts
open NativeMemoryTrials (Draw space)
attribute [local irreducible] draws space

variable {ι J K : Type} [Fintype J]

/-- Index by occurrence, even when components have the same kind.
This is only the portion of pending with a checked Shift(i=1) witness. -/
def indexed (P : Ω → Prop) (tr : ι → Ω → Trial) (i : ι) (w : Ω) :=
  P w ∧ checkedShift (tr i w)

def unhandled (P : Ω → Prop) (ids : Finset ι) (tr : ι → Ω → Trial) (w : Ω) :=
  P w ∧ ∀ i ∈ ids, ¬ checkedShift (tr i w)

/-- One allowance per indexed trial, with no assumption of independent
events. No other term is charged here. In particular, allocating one
trial per component does require a separate coverage argument. -/
theorem pending_cover (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → Action space)
    (finish : Past J (Reply Draw) → NativeReceiptBudget.Machine.Input K)
    (v : NativeReceiptBudget.Release) (extra : Past J (Reply Draw) → Bool)
    (ids : Finset ι) (tr : ι → (J → Answer space) → Trial)
    (law : ∀ i ∈ ids, Laws (tables J space) (tr i)) :
    let P := Audit.pending ask q test finish v extra
    let T := tables J space
    (∀ i ∈ ids, (T.filter (indexed P tr i)).card * 2^209 ≤ 2^54 * T.card) ∧
    (∀ w, P w → unhandled P ids tr w ∨ ∃ i ∈ ids, indexed P tr i w) ∧
    (T.filter P).card * 2^209 ≤ (T.filter (unhandled P ids tr)).card * 2^209 +
      ids.card * 2^54 * T.card := by
  intro P T
  let E := fun i => T.filter (indexed P tr i)
  let U := T.filter (unhandled P ids tr)
  have each : ∀ i ∈ ids, (E i).card * 2^209 ≤ 2^54 * T.card := by
    intro i hi
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (shift_bound T (tr i) (law i hi))
    intro w hw
    obtain ⟨m,_,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨m,e⟩
  have cover : ∀ w, P w → unhandled P ids tr w ∨ ∃ i ∈ ids, indexed P tr i w := by
    intro w hw
    by_cases hit : ∃ i ∈ ids, checkedShift (tr i w)
    · obtain ⟨i,hi,e⟩ := hit
      exact .inr ⟨i,hi,hw,e⟩
    · exact .inl ⟨hw,fun i hi e => hit ⟨i,hi,e⟩⟩
  refine ⟨each,cover,?_⟩
  have sub : T.filter P ⊆ U ∪ ids.biUnion E := by
    intro w hw
    obtain ⟨m,p⟩ := mem_filter.mp hw
    rcases cover w p with left|⟨i,hi,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨m,left⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨m,e⟩⟩)
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  apply (Nat.mul_le_mul_right (2^209) count).trans
  rw [Nat.add_mul,sum_mul]
  apply Nat.add_le_add_left
  exact (sum_le_sum each).trans (by rw [sum_const,smul_eq_mul,Nat.mul_assoc])

#print axioms checked_positions
#print axioms shift_cases
#print axioms pinned
#print axioms slot
#print axioms shift_bound
#print axioms pending_cover
end Ledger.NativeAdaptiveOracle.WhirLocal
end
