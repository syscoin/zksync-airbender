import NativeWorkRoundCases
import NativeLaterPlan

/-!
Unified first shift. Recover the verifier's field equation from its
opening history, including the original power attached to each query.
A single consistent member of the pre-query list yields one vector
that works for every miss. The vector list uses no delta coordinate.

The caller must bind both received words to the committed oracles,
supply proximity and consistency for a covered candidate and price
all uncovered cases. The lists are mathematical objects only.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal.ShiftLists

open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr (Output)
open RetainedEpilogue.Unified.Blake (hashes)
open RetainedEpilogue.Unified.Whir
open RetainedEpilogue.Unified.Ext (Elem)
open RetainedEpilogue.Unified.Host.Tower (decode norm interp cast_limb pair_add model_mul)
open NC4.Sidecar (Words Event)
open NC4.Sidecar.Setup (Cache)
open Syscoin.BabyBear6.E39610A6
open Finset Polynomial
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] NativeMemoryTrials.space FreshTrials.draws
  Fintype.card bitsAt hashes drawWords Input.querySeed

-- The addition and unit identities in NativeWorkGkrLocal are private.
private theorem triple_add (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem decode_add (x y : Elem) : decode (Ext.add x y) = decode x + decode y := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [norm,interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,pair_add,triple_add]

private theorem decode_one : decode Ext.one = 1 := by
  have h : (Ext.R : F) = Native.R := (cast_limb (2^32)).trans (by rfl)
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.one
  rw [Ext.packed_raw]
  simp [norm,interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,cast_limb,h,Native.radix_ne_zero]

/-- The stateful power generator returns the old accumulator first. -/
theorem power_at (d : Elem) (n i : Nat) (hi : i < n) :
    decode ((powers d n)[i]?.getD Ext.zero) = decode d ^ i := by
  let next : Nat → StateM Elem Elem := fun _ => do
    let a ← MonadState.get
    MonadState.set (Ext.mul a d)
    return a
  have aux (xs : List Nat) (a : Elem) (j : Nat) (hj : j < xs.length) :
      decode ((show List Elem from (xs.mapM next).run' a)[j]?.getD Ext.zero) = decode a * decode d ^ j := by
    induction xs generalizing a j with
    | nil => simp at hj
    | cons x xs ih =>
      rw [List.mapM_cons]
      change decode ((a :: (xs.mapM next).run' (Ext.mul a d))[j]?.getD Ext.zero) = _
      cases j with
      | zero => simp
      | succ j =>
        rw [List.getElem?_cons_succ,ih _ _ (Nat.lt_of_succ_lt_succ hj),model_mul,pow_succ]
        ring
  exact (aux (List.range n) Ext.one i (by simpa only [List.length_range] using hi)).trans
    (by rw [decode_one,one_mul])

/-- All sorted openings contribute, including multiple occurrences of
the same raw query. -/
theorem history_sum {t : Cache} {p : Initial} {s : Starting} {qs : List Query}
    {a b : Pending} {xs : List Opening} (h : History t p s qs a xs b) :
    decode b.correction = decode a.correction +
      (xs.map fun y => decode (contribution s y.query y.proof)).sum := by
  induction h with
  | done => simp
  | step _ _ ih =>
    rw [ih]
    simp only [RetainedEpilogue.Unified.Whir.step,decode_add,List.map_cons,List.sum_cons,add_assoc]

attribute [local irreducible] NativeSampler.limit

/-- An unweighted opened value, in the same column and fold order as
Whir.contribution. The input leaf is indexed by raw address. -/
def unweighted (gamma : List Elem) (alpha : Elem) (raw : Nat) (ws : Words) : L :=
  let (a,b) := batchPair gamma ws
  let ratio := Ext.mul alpha (ofNat (powBase generatorInv raw))
  decode (Ext.mul (Ext.add (Ext.add a b) (Ext.mul (Ext.sub a b) ratio)) half)

/-- Values fixed before the queries. No opening order or delta enters. -/
structure Message where
  claim : L
  ood : L
  point : L
  factor : L
  value : Nat → L

def message (h : Hashes) (o : Output) (x : Input) (leaf : Nat → Words) : Message :=
  let alpha := afterPow (x.alphaSeed h o)
  let z := o.point.headD Ext.zero
  let factor := Ext.add (Ext.sub Ext.one alpha)
    (Ext.mul (Ext.sub (Ext.add alpha alpha) Ext.one) z)
  let fold := Ext.horner [Ext.get x.coeff 0,Ext.get x.coeff 1,Ext.packed (omitted o x.coeff)] alpha
  ⟨decode fold,decode (Ext.get x.value 0),decode (afterPow (x.oodSeed h o)),decode factor,
    fun k => unweighted (powers o.batch cfg.cols) alpha k (leaf k)⟩

/-- The address of the next polynomial is the *squared* base point. -/
def node (raw : Nat) : L := decode (ofNat (powBase generator (2*raw)))

def combine (a b : L) (v : Nat → L) (d : L) : L :=
  a + b*d + ∑ i ∈ range cfg.count, v i * d^(i+2)

private theorem start_values (h : Hashes) (o : Output) (x : Input) (leaf : Nat → Words) :
    let s := beginRound h o x
    let m := message h o x leaf
    decode s.foldedClaim = m.claim ∧ decode s.correction = m.ood * decode s.delta ∧
    s.weights = (powers s.delta (cfg.count+2)).drop 2 ∧
    (∀ k, unweighted s.gamma (s.alphas.headD Ext.zero) k (leaf k) = m.value k) ∧
    decode s.oodPoint = m.point ∧ decode s.initialPrefactor = m.factor := by
  unfold beginRound
  generalize drawWords h (x.querySeed h o) = pair
  cases pair
  exact ⟨rfl,model_mul _ _,rfl,fun _ => rfl,rfl,rfl⟩

attribute [local irreducible] beginRound message unweighted node

variable {t : Cache} {u : Initial} {o : Output} {es : List Event}
  {r : Result} {x : Input} {xs : List Opening} {b : Pending} {leaf : Nat → Words}

private theorem contribution_eq (s : Starting) (q : Query) (a : Triple)
    (weights : s.weights = (powers s.delta (cfg.count+2)).drop 2)
    (hi : q.q < cfg.count) :
    decode (contribution s q a) =
      unweighted s.gamma (s.alphas.headD Ext.zero) q.raw a.words * decode s.delta ^ (q.q+2) := by
  have weight : decode (s.weights[q.q]?.getD Ext.zero) = decode s.delta ^ (q.q+2) := by
    rw [weights,List.getElem?_drop,Nat.add_comm 2,power_at _ _ _ (by omega)]
  unfold contribution unweighted
  generalize batchPair s.gamma a.words = pair
  cases pair
  exact (model_mul _ _).trans (congrArg (_ * ·) weight)

private theorem reorder (ev : Evidence t u o es r x xs b)
    (v : Query → L) :
    (xs.map fun y => v y.query).sum =
      ∑ i ∈ range cfg.count, v (readQuery (queryWords hashes o x) i) := by
  have perm := ((checked_positions ev).1.map v).sum_eq
  rw [List.map_map,List.map_map] at perm
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  exact perm

/-- The actual corrected claim. Only the leaf binding is supplied in
addition to verifier evidence. Sorting is undone by original position. -/
theorem claim_eq (ev : Evidence t u o es r x xs b)
    (bind : ∀ y ∈ xs, y.proof.words = leaf y.query.raw) :
    let m := message hashes o x leaf
    decode r.claim = combine m.claim m.ood
      (fun i => m.value (bitsAt (queryWords hashes o x) i)) (decode (setupRound o x).delta) := by
  let s := setupRound o x
  let m := message hashes o x leaf
  let v := fun q : Query => m.value q.raw * decode s.delta ^ (q.q+2)
  obtain ⟨fold,first,wts,baseVal,_⟩ := start_values hashes o x leaf
  have eq : (xs.map fun y => decode (contribution s y.query y.proof)) =
      xs.map fun y => v y.query := by
    refine List.map_congr_left fun y hy => ?_
    unfold v
    rw [contribution_eq _ _ _ wts ((checked_positions ev).2 y hy).1,bind y hy,baseVal]
  rw [ev.output]
  change decode (Ext.add s.foldedClaim b.correction) = _
  have hist := history_sum ev.openings
  rw [eq,reorder ev v] at hist
  change decode b.correction = decode s.correction + _ at hist
  rw [decode_add,hist,← add_assoc,fold,first]
  rfl

/- The next oracle is a word on a set of distinct field points. Its
domain and received values are fixed by the commitment. The following
bound is uniform over such words. It uses the pinned next rate 1/8
and m = 8, independently of the unique base regime. -/
structure Oracle where
  domain : Finset L
  word : L → L

def Oracle.matchesAt (a : Oracle) (P : L[X]) (z : L) : Nat :=
  if P.eval z = a.word z then 1 else 0

def Oracle.hits (a : Oracle) (P : L[X]) : Nat :=
  ∑ z ∈ a.domain, a.matchesAt P z

def Oracle.Close (a : Oracle) (P : L[X]) : Prop :=
  8 * P.natDegree < a.domain.card ∧
    Ledger.Whir.miss nextRound * a.domain.card ≤ (a.hits P : ℝ)

private theorem next_constants :
    (3:ℝ)/8 ≤ Ledger.Whir.miss nextRound ∧
    (24:ℝ) ≤ Ledger.Whir.listSize nextRound := by
  have hn : nextRound.m ≠ 0 := by decide +kernel
  rw [Ledger.Whir.miss_eq,ite_eq_right hn,Ledger.Whir.list_size_eq _ hn,
    show nextRound.u = 17 by rfl,show nextRound.inv = 8 by rfl,show nextRound.m = 8 by rfl]
  have l : (48:ℝ)/17 ≤ Real.sqrt 8 := Real.le_sqrt_of_sq_le (by norm_num)
  push_cast
  constructor <;> linarith

variable {a : Oracle} {P Q : L[X]}

private theorem enough (h : a.Close P) : 3 * a.domain.card ≤ 8 * a.hits P := by
  have lo := (mul_le_mul_of_nonneg_right next_constants.1 (Nat.cast_nonneg _)).trans h.2
  have r : (3:ℝ) * a.domain.card ≤ 8 * a.hits P := by linarith
  exact_mod_cast r

private theorem overlap (hp : a.Close P) (hq : a.Close Q) :
    8 * (∑ z ∈ a.domain, a.matchesAt P z * a.matchesAt Q z) ≤
      a.domain.card + if P = Q then 8 * a.hits P else 0 := by
  by_cases eq : P = Q
  · subst Q
    rw [ite_eq_left rfl]
    have idm (z : L) : a.matchesAt P z * a.matchesAt P z = a.matchesAt P z := by
      unfold Oracle.matchesAt
      split <;> simp
    simp only [idm,Oracle.hits]
    exact Nat.le_add_left _ _
  rw [ite_eq_right eq,add_zero]
  let roots := (P-Q).roots.toFinset
  have le : (∑ z ∈ a.domain, a.matchesAt P z * a.matchesAt Q z) ≤ roots.card := by
    calc
      _ ≤ ∑ z ∈ a.domain, if z ∈ roots then 1 else 0 := by
        apply sum_le_sum
        intro z _
        unfold Oracle.matchesAt
        split
        next h =>
          split
          next k =>
            have yes : z ∈ roots := by
              rw [Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr eq),IsRoot.def,eval_sub,h,k,sub_self]
            simp [yes]
          next => simp
        next => simp
      _ = (a.domain.filter (· ∈ roots)).card := (card_filter _ _).symm
      _ ≤ roots.card := card_le_card fun z hz => (mem_filter.mp hz).2
  have bound := le.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_sub_le P Q)))
  exact (Nat.mul_le_mul_left 8 bound).trans (by
    rcases le_total P.natDegree Q.natDegree with h | h
    · rw [max_eq_right h]; exact hq.1.le
    · rw [max_eq_left h]; exact hp.1.le)

/-- Incidence counting on 25 candidates. A pair of distinct polynomials
can share at most one eighth of the domain. Count the diagonal using the
actual number of hits and use (k - 9)^2 ≥ 0 at each point. -/
private theorem no_twenty_five (a : Oracle) (T : Finset L[X]) (sz : T.card = 25)
    (close : ∀ P ∈ T, a.Close P) : False := by
  let k := fun z => ∑ P ∈ T, a.matchesAt P z
  have pos : 0 < a.domain.card := by
    obtain ⟨P,h⟩ := card_pos.mp (show 0 < T.card by omega)
    exact lt_of_le_of_lt (Nat.zero_le _) (close P h).1
  have hitSum : (∑ P ∈ T, a.hits P) = ∑ z ∈ a.domain, k z := sum_comm
  have many := sum_le_sum (s := T) (fun P h => enough (close P h))
  rw [sum_const,smul_eq_mul,sz,← mul_sum,hitSum] at many
  have upper : 8 * (∑ z ∈ a.domain, k z * k z) ≤
      25 * (25 * a.domain.card) + 8 * (∑ z ∈ a.domain, k z) := by
    have exchange : (∑ z ∈ a.domain, k z * k z) =
        ∑ P ∈ T, ∑ Q ∈ T, ∑ z ∈ a.domain, a.matchesAt P z * a.matchesAt Q z := by
      simp only [k,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [exchange,← hitSum,mul_sum,← sz,← smul_eq_mul,← sum_const,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro P hp
    rw [mul_sum]
    refine (sum_le_sum (fun Q hq => overlap (close P hp) (close Q hq))).trans ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,ite_eq_left hp]
  have lower (j : Nat) : 18*j ≤ j*j + 81 := by
    have h : 18 * (j:ℤ) ≤ (j:ℤ)*j + 81 := by nlinarith [sq_nonneg ((j:ℤ)-9)]
    exact_mod_cast h
  have small := sum_le_sum (s := a.domain) (fun z _ => lower (k z))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at small
  omega

private theorem finite_close (a : Oracle) : {P | a.Close P}.Finite := by
  by_contra inf
  obtain ⟨T,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf 25
  exact no_twenty_five a T sz (fun _ h => sub h)

/-- The complete next list, without an externally supplied enumeration. -/
def Oracle.list (a : Oracle) := (finite_close a).toFinset

theorem mem_list : P ∈ a.list ↔ a.Close P := (finite_close a).mem_toFinset

theorem card_limit (a : Oracle) : a.list.card ≤ 24 := by
  by_contra h
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 25 ≤ a.list.card by omega)
  exact no_twenty_five a T sz (fun _ m => mem_list.mp (sub m))

theorem johnson (a : Oracle) : (a.list.card : ℝ) ≤ Ledger.Whir.listSize nextRound :=
  le_trans (by exact_mod_cast card_limit a) next_constants.2

-- Distinct field points for the two domains.

private def tick (e i : Nat) (s : Nat × Nat) : Id (ForInStep (Nat × Nat)) :=
  if e.testBit i then pure (.yield (s.1*s.1%prime,s.2*s.1%prime))
  else pure (.yield (s.1*s.1%prime,s.2))

private def runPowers (e i n a y : Nat) : Nat :=
  (forIn (List.range' i n) (a,y) (tick e)).run.2

private theorem tick_next (e i n a y : Nat) :
    runPowers e i (n+1) a y =
      runPowers e (i+1) n (a*a%prime) (if e.testBit i then y*a%prime else y) := by
  unfold runPowers
  rw [List.range'_succ,List.forIn_cons]
  cases flag : e.testBit i <;> simp only [tick,flag,↓reduceIte,Bool.false_eq_true] <;> rfl

private theorem invariant (e i n a y : Nat) (small : e / 2^i < 2^n) :
    (runPowers e i n a y : F) = (y:F) * (a:F)^(e / 2^i) := by
  induction n generalizing i a y with
  | zero =>
    have hz : e / 2^i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    rw [hz,pow_zero,mul_one]
    rfl
  | succ n ih =>
    have rest : e / 2^(i+1) < 2^n := by
      rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (by decide)]
      exact small
    rw [tick_next,ih _ _ _ rest,cast_limb,Nat.cast_mul,
      Nat.testBit_eq_decide_div_mod_eq,← pow_two,← pow_mul]
    simp only [decide_eq_true_eq]
    have express : e / 2^i = e / 2^i % 2 + 2 * (e / 2^(i+1)) := by
      rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]
    rcases Nat.mod_two_eq_zero_or_one (e / 2^i) with k|k
    · rw [k,zero_add] at express
      rw [ite_eq_right (by omega),express]
    · rw [k] at express
      rw [ite_eq_left k,cast_limb,Nat.cast_mul,express,pow_add (a:F) 1,pow_one,mul_assoc]

theorem pow_value (x e : Nat) (h : e < 2^27) :
    (powBase x e : F) = (x:F)^e := by
  have aux := invariant e 0 27 x 1 (by simpa using h)
  rw [pow_zero,Nat.div_one,Nat.cast_one,one_mul] at aux
  change ((forIn [:cfg.domainLog+1] (x,1) (tick e)).run.2 : F) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact aux

private theorem generator_order : orderOf (generator : F) = 2^26 := by
  have hi := (pow_value generator (2^26) (by decide)).symm
  have lo := (pow_value generator (2^25) (by decide)).symm
  rw [RetainedEpilogue.Unified.Whir.roots.2.1,Nat.cast_one] at hi
  rw [RetainedEpilogue.Unified.Whir.roots.2.2.1] at lo
  apply orderOf_eq_prime_pow (n := 25) _ hi
  rw [lo]
  decide +kernel

private theorem coord (n : Nat) : Native.coeff (decode (ofNat n)) 0 0 = (n:F) := by
  have r : (Ext.R : F) = Native.R :=
    (cast_limb (2^32)).trans (by unfold Native.R NativeSampler.limit; rfl)
  unfold Native.coeff decode norm interp Native.triple Native.pair Ext.fst2 ofNat embed
  rw [Ext.packed_raw,LinearEquiv.apply_symm_apply,Matrix.cons_val_zero,
    LinearEquiv.apply_symm_apply,Matrix.cons_val_zero]
  simp [Ext.limb_val,cast_limb,r,Native.radix_ne_zero]

def domainPoint (j : Nat) := decode (ofNat (powBase generator j))

theorem domain_injective : Set.InjOn domainPoint ↑(range (2^26)) := by
  intro i hi j hj he
  have il : i < 2^26 := mem_range.mp hi
  have jl : j < 2^26 := mem_range.mp hj
  have eq := congrArg (fun z => Native.coeff z 0 0) he
  simp only [domainPoint,coord,pow_value _ i (by omega),pow_value _ j (by omega)] at eq
  apply pow_injOn_Iio_orderOf (x := (generator:F)) _ _ eq
  · rw [Set.mem_Iio,generator_order]; exact il
  · rw [Set.mem_Iio,generator_order]; exact jl

/-- The generator used by the first inner reader is exactly the
generator used for the first shift. -/
theorem first_generator :
    Later.generator (Later.unified.inner.headD Later.unified.last) = generator := by
  decide +kernel

def fullDomain := (range (2^26)).image domainPoint

theorem domain_size : fullDomain.card = 2^26 :=
  (card_image_of_injOn domain_injective).trans (card_range _)

theorem node_injective : Set.InjOn node ↑(range (2^25)) := by
  intro i hi j hj eq
  have small {k : Nat} (hk : k ∈ range (2^25)) : 2*k ∈ range (2^26) := by
    rw [mem_range] at hk ⊢
    omega
  have h : 2*i = 2*j := domain_injective (small hi) (small hj) (by
    unfold node at eq
    exact eq)
  omega

/-- The specialized unique-decoding distance after the single base
fold. Two different degree-bounded polynomials agree on fewer than a
quarter of the 2^25 addresses. -/
theorem base_distance {P Q : L[X]} (hp : P.natDegree < 2^23) (hq : Q.natDegree < 2^23)
    (ne : P ≠ Q) :
    ((range (2^25)).filter fun k => P.eval (node k) = Q.eval (node k)).card < 2^23 := by
  let E := (range (2^25)).filter fun k => P.eval (node k) = Q.eval (node k)
  have inj : Set.InjOn node ↑E := node_injective.mono (by
    intro k hk
    exact (mem_filter.mp hk).1)
  have sub : E.image node ⊆ (P-Q).roots.toFinset := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr ne),IsRoot.def,eval_sub,
      (mem_filter.mp hk).2,sub_self]
  rw [← card_image_of_injOn inj]
  exact lt_of_le_of_lt ((card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_sub_le P Q)))) (max_lt hp hq)

def errors (w : Nat → L) (P : L[X]) :=
  (range (2^25)).filter fun k => w k ≠ P.eval (node k)

/-- A different candidate has to miss the unique radius even at the
outermost permitted Hamming distance of the reference. -/
theorem reference_distance (w : Nat → L) {P Q : L[X]}
    (hp : P.natDegree < 2^23) (hq : Q.natDegree < 2^23) (ne : P ≠ Q)
    (near : (errors w Q).card ≤ 3 * 2^22) :
    3 * 2^22 < (errors w P).card := by
  let E := (range (2^25)).filter fun k => P.eval (node k) = Q.eval (node k)
  have cover : range (2^25) ⊆ (errors w P ∪ errors w Q) ∪ E := by
    intro k hk
    by_cases h : w k = P.eval (node k)
    · by_cases h' : w k = Q.eval (node k)
      · exact mem_union_right _ (mem_filter.mpr ⟨hk,h.symm.trans h'⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,h'⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk,h⟩))
  have lo := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at lo
  have hi := card_union_le (errors w P) (errors w Q)
  have few : E.card < 2^23 := base_distance hp hq ne
  omega

/-- Encode a mathematical candidate in the pinned six-word coefficient
order. This is the hypothetical polynomial at handoff to the next
round, before that round's further folds. -/
def encode (v : L) := Ext.packed (NC4.Raw.inferred v)

private theorem decode_encode (v : L) : decode (encode v) = v := by
  rw [← Host.Tower.raw_value,Ext.toList,encode,Ext.packed_raw,NC4.Raw.inferred_words,
    NC4.Raw.decode_packet]

private theorem decode_zero : decode Ext.zero = 0 := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
  rw [Ext.packed_raw]
  simp [norm,interp,Native.triple_eq,Native.pair_eq]

private theorem horner_aux (f : Nat → L) (z : Elem) (n : Nat) :
    decode (Ext.horner ((List.range n).map (fun i => encode (f i))) z) =
      ∑ i ∈ range n, f i * decode z ^ i := by
  induction n generalizing f with
  | zero => simp [Ext.horner,decode_zero]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    change decode (Ext.add (encode (f 0)) (Ext.mul
      (Ext.horner ((List.range n).map fun i => encode (f (i+1))) z) z)) = _
    rw [decode_add,decode_encode,model_mul,ih (fun i => f (i+1)),sum_range_succ',sum_mul]
    simp only [pow_zero,mul_one,pow_succ,mul_assoc]
    rw [add_comm]

def mono (P : L[X]) : List Elem := (List.range (2^23)).map fun i => encode (P.coeff i)

theorem horner_value (P : L[X]) (hp : P.natDegree < 2^23) (z : Elem) :
    decode (Ext.horner (mono P) z) = P.eval (decode z) :=
  (horner_aux P.coeff z _).trans (eval_eq_sum_range' hp _).symm

attribute [local irreducible] mono

def remaining (coords : List Elem) (P : L[X]) : L :=
  decode (((coords.drop Later.unified.skip).foldl
    (fun ws z => Later.reducePairs z ws) (mono P)).headD Ext.zero)

/-- The raw verifier's accumulator functional evaluated on one next
polynomial, with every base entry included in the returned order. -/
def accumulator (o : Output) (r : Result) (P : L[X]) : L :=
  decode (Later.expected (Later.init Later.unified o.point r).acc (mono P))

/-- Fixed pre-query data. The scope can include the entire next list.
A restriction must be justified for the consistent candidate of each
covered occurrence. -/
structure Source where
  leaf : Nat → Words
  word : L → L
  scope : L[X] → Prop

def Source.oracle (S : Source) : Oracle := ⟨fullDomain,S.word⟩

theorem close_degree {S : Source} (h : S.oracle.Close P) : P.natDegree < 2^23 := by
  have lt : 8 * P.natDegree < fullDomain.card := h.1
  rw [domain_size] at lt
  omega

structure Frame where
  msg : Message
  src : Source
  coords : List Elem

def frame (S : Source) (o : Output) (x : Input) : Frame :=
  ⟨message hashes o x S.leaf,S,o.point⟩

/-- An equation on the verifier output. It uses exactly the returned
OOD pair and scalar/coefficient entries, in the returned order. -/
def nextValue (r : Result) (o : Output) (P : L[X]) : L :=
  decode r.initialPrefactor * remaining o.point P +
    P.eval (decode r.oodPoint) * decode r.oodCoefficient +
    (r.baseEntries.map fun e => P.eval (decode e.scalar) * decode e.coefficient).sum

private theorem entries_value (P : L[X]) (hp : P.natDegree < 2^23)
    (bs : List BaseEntry) (start : Elem) :
    decode ((bs.map fun e => Later.Entry.mk e.scalar Ext.one e.coefficient).foldl
      (fun acc e => Ext.add acc (Ext.mul (Ext.mul (Ext.horner (mono P) e.point)
        e.factor) e.coefficient)) start) =
    decode start + (bs.map fun e => P.eval (decode e.scalar) * decode e.coefficient).sum := by
  induction bs generalizing start with
  | nil => simp
  | cons e bs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    simp only [decode_add,model_mul,decode_one,horner_value P hp,mul_one,
      List.map_cons,List.sum_cons,add_assoc]

theorem accumulator_eq (r : Result) (o : Output) (P : L[X]) (hp : P.natDegree < 2^23) :
    accumulator o r P = nextValue r o P := by
  unfold accumulator Later.expected Later.init
  dsimp only
  rw [entries_value _ hp]
  simp only [List.foldl_cons,List.foldl_nil,decode_add,model_mul,horner_value P hp,
    decode_one,mul_one,nextValue,remaining]

def predicted (A : Frame) (P : L[X]) (raw : Nat → Nat) (d : L) : L :=
  combine (A.msg.factor * remaining A.coords P) (P.eval A.msg.point)
    (fun i => P.eval (node (raw i))) d

theorem next_eq (ev : Evidence t u o es r x xs b) (S : Source) (P : L[X]) :
    nextValue r o P = predicted (frame S o x) P
      (bitsAt (queryWords hashes o x)) (decode (setupRound o x).delta) := by
  let s := setupRound o x
  let v := fun q : Query => P.eval (node q.raw) * decode s.delta ^ (q.q+2)
  obtain ⟨_,_,wts,_,pt,pref⟩ := start_values hashes o x S.leaf
  have orderedEntries : (s.queries.map (entry s)).map
      (fun e => P.eval (decode e.scalar) * decode e.coefficient) =
      xs.map (fun y => v y.query) := by
    have ord : xs.map Opening.query = s.queries := ev.openings.order.1
    rw [← ord,List.map_map,List.map_map]
    refine List.map_congr_left fun y hy => ?_
    have hi := (checked_positions ev).2 y hy |>.1
    have weight : decode (s.weights[y.query.q]?.getD Ext.zero) =
        decode s.delta ^ (y.query.q+2) := by
      rw [wts,List.getElem?_drop,Nat.add_comm 2,power_at _ _ _ (by omega)]
    simp only [Function.comp_apply,entry,weight,v,node]
  rw [ev.output,nextValue]
  change decode s.initialPrefactor * remaining o.point P +
    P.eval (decode s.oodPoint) * decode s.delta + _ = _
  rw [pref,pt]
  have entries := (congrArg List.sum orderedEntries).trans (reorder ev v)
  exact congrArg (_ + ·) entries

/-- The constant, OOD and individual query coefficients are distinct.
Equal raw addresses at different positions still give separate powers. -/
def vector (A : Frame) (raw : Nat → Nat) (P : L[X]) : Nat → L
  | 0 => A.msg.claim - A.msg.factor * remaining A.coords P
  | 1 => A.msg.ood - P.eval A.msg.point
  | i+2 => A.msg.value (raw i) - P.eval (node (raw i))

theorem difference (A : Frame) (raw : Nat → Nat) (P : L[X]) (d : L) :
    correction (vector A raw P) d =
      combine A.msg.claim A.msg.ood (A.msg.value ∘ raw) d - predicted A P raw d := by
  unfold correction
  rw [sum_range_succ',sum_range_succ']
  simp only [vector,pow_zero,mul_one,sub_mul,sum_sub_distrib,
    predicted,combine,Function.comp_apply]
  ring

variable {S : Source}

/-- A single global consistency equation cancels the full correction.
The same candidate works at every position. -/
theorem corrected (ev : Evidence t u o es r x xs b)
    (bind : ∀ y ∈ xs, y.proof.words = S.leaf y.query.raw)
    (ok : decode r.claim = nextValue r o P) :
    correction (vector (frame S o x) (bitsAt (queryWords hashes o x)) P)
      (decode (setupRound o x).delta) = 0 := by
  rw [difference,sub_eq_zero]
  exact (claim_eq ev bind).symm.trans (ok.trans (next_eq ev S P))

-- Base agreement and the ordered list of discrepancy vectors.

def Frame.far (A : Frame) := (range (2^25)).filter fun k =>
  ∀ P ∈ A.src.oracle.list, A.src.scope P → A.msg.value k ≠ P.eval (node k)

/-- Base distance for the preselected scope. This is a joint condition
on addresses when several candidates are in scope. The next Johnson
list bound alone gives no such union bound. -/
def Frame.Separated (A : Frame) := 3 * 2^22 ≤ A.far.card

/-- The unique base case needs only an ordinary Hamming lower bound
for one word once uniqueness in scope has been justified. -/
theorem separated_of_unique (A : Frame) (P : L[X])
    (unique : ∀ Q, A.src.oracle.Close Q → A.src.scope Q → Q = P)
    (dist : 3 * 2^22 ≤ ((range (2^25)).filter fun k =>
      A.msg.value k ≠ P.eval (node k)).card) : A.Separated := by
  refine dist.trans (card_le_card ?_)
  intro k hk
  obtain ⟨mem,ne⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨mem,?_⟩
  intro Q hQ scope
  rw [unique Q (mem_list.mp hQ) scope]
  exact ne

/-- In the unique case a nearby reference different from the scoped
candidate suffices. No size assumption on the base agreement set is
needed in this case. The hypothesis of uniqueness concerns only scope,
never the whole next list. -/
theorem separated_by_reference (A : Frame) (P Q : L[X])
    (close : A.src.oracle.Close P)
    (unique : ∀ T, A.src.oracle.Close T → A.src.scope T → T = P)
    (deg : Q.natDegree < 2^23) (ne : P ≠ Q)
    (near : (errors A.msg.value Q).card ≤ 3 * 2^22) : A.Separated :=
  separated_of_unique A P unique
    (reference_distance A.msg.value (close_degree close) deg ne near).le

/-- Proof-only list. A frame without the base distance receives no
agreement credit. The constructor below requires separation on every
covered frame. Other frames have to be accounted for separately. -/
def Frame.agree (A : Frame) :=
  if A.Separated then range (2^25) \ A.far else ∅

theorem base_size (A : Frame) : A.agree.card ≤ 5 * 2^22 := by
  unfold Frame.agree
  split
  next h =>
    have sub : A.far ⊆ range (2^25) := filter_subset _ _
    rw [card_sdiff_of_subset sub,card_range]
    unfold Frame.Separated at h
    omega
  next => simp

theorem nonzero (A : Frame) (raw : Nat → Nat) (P : L[X]) (h : A.Separated)
    (close : A.src.oracle.Close P) (sel : A.src.scope P)
    (i : Nat) (inRange : raw i < 2^25) (miss : raw i ∉ A.agree) :
    vector A raw P (i+2) ≠ 0 := by
  rw [Frame.agree,ite_eq_left h] at miss
  have far : raw i ∈ A.far := by
    by_contra no
    exact miss (mem_sdiff.mpr ⟨mem_range.mpr inRange,no⟩)
  exact sub_ne_zero.mpr ((mem_filter.mp far).2 P (mem_list.mpr close) sel)

/-- Build every vector before the fresh delta. Retain all candidates,
including candidates outside the base agreement scope. -/
def Frame.vectors (A : Frame) (w : Packing.Input) :=
  A.src.oracle.list.image (vector A (bitsAt (Packing.words w)))

theorem vector_size (A : Frame) (w : Packing.Input) :
    ((A.vectors w).card : ℝ) ≤ Ledger.Whir.listSize nextRound :=
  (Nat.cast_le.mpr (card_image_le (s := A.src.oracle.list)
    (f := vector A (bitsAt (Packing.words w))))).trans (johnson _)

variable {R J : Type}

def lists (before : R → Packing.Word → Frame) : Packing.Lists R where
  agree c w := (before c w).agree
  vectors c w := (before c w).vectors

theorem sizes [Fintype J] (s : Packing.Slots J)
    (before : Packing.Context s → Packing.Word → Frame) :
    Packing.Sizes s (lists before) := by
  constructor
  · exact fun f _ => base_size (before (Packing.productTable s f).1 (Packing.productTable s f).2.1)
  · exact fun f _ => vector_size (before (Packing.productTable s f).1
      (Packing.productTable s f).2.1) (Packing.productTable s f).2.2.1

private theorem repack (ws : Words) (h : ws.length = 159) :
    Packing.words (Transcript.inputWords ws) = ws := by
  apply List.ext_getElem ((Packing.length _).trans h.symm)
  intro i _ hr
  simp only [Packing.words,List.getElem_ofFn,Transcript.inputWords,List.getElem?_eq_getElem hr,
    Option.getD_some,BitVec.ofFin_toFin]

/-- One candidate in the next oracle's radius and one consistency
equation suffice for all misses. No witness is requested per opening. -/
theorem discrepancy {before : R → Packing.Word → Frame} {c : R}
    (ev : Evidence t u o es r x xs b)
    (prior : before c (x.querySeed hashes o 0).toFin = frame S o x)
    (bind : ∀ y ∈ xs, y.proof.words = S.leaf y.query.raw)
    (baseDist : (frame S o x).Separated)
    (close : S.oracle.Close P) (sel : S.scope P)
    (ok : decode r.claim = nextValue r o P) :
    Transcript.Discrepancy (lists before) c o x := by
  have back : Packing.words (Transcript.inputWords (queryWords hashes o x)) =
      queryWords hashes o x := repack _ (words_available hashes (x.querySeed hashes o))
  unfold Transcript.Discrepancy Transcript.actual lists
  dsimp only
  rw [prior]
  intro i _ miss
  let raw := bitsAt (queryWords hashes o x)
  refine ⟨vector (frame S o x) raw P,?_,?_,corrected ev bind ok⟩
  · rw [Frame.vectors,back]
    exact mem_image_of_mem _ (mem_list.mpr close)
  · exact nonzero _ raw P baseDist close sel i (address _ i).1 miss

/-- Match the rates and the coefficient count to the two pinned readers. -/
theorem profile :
    cfg.width = 25 ∧ cfg.count = 201 ∧ base.m = 0 ∧ base.inv = 4 ∧
    nextRound.m = 8 ∧ nextRound.inv = 8 ∧
    Later.unified.coordinates - Later.unified.skip = 23 ∧
    (Later.unified.inner.headD Later.unified.last).domain = 26 ∧
    8 * 2^23 = (2:Nat)^26 ∧ 2^25 - 3 * 2^22 = (5:Nat) * 2^22 := by
  decide +kernel

open Blocks.Concrete WorkStops.CPU
open NativeMemoryTrials (space)
open Blocks.Concrete.Composition (VectorTable)
open Packing (Slots Context productTable)
open Transcript (Link Recorded)

variable {κ ι : Type} {n : Nat} {s : Packing.Slots J} {game : Scenario J κ}
  {f : VectorTable J} {p : TraceEvents.Schedule J ι n} {i : ι}

/-- A concrete dependency discipline for the pre-query frame. Each
support key contributes its full answer and is disjoint from both
the packed word keys and the final lane key. No work or delta input
is passed to the builder. -/
structure Support (s : Slots J) where
  keys : Finset J
  other : ∀ j ∈ keys, j ∉ Set.range s.key
  lane : ∀ j ∈ keys, j ≠ s.delta
  build : (↥keys → QueryOracle.Answer space) → Frame

def Support.before (B : Support s) (c : Context s) (_ : Packing.Word) : Frame :=
  B.build fun j => Packing.cell.symm
    (c.1 j.val,c.2.1 ⟨j.val,B.other j.val j.property⟩,c.2.2 ⟨j.val,B.lane j.val j.property⟩)

theorem Support.recover (B : Support s) (g : VectorTable J) (w : Packing.Word) :
    B.before (productTable s g).1 w = B.build (fun j => g j.val) := by
  unfold Support.before
  apply congrArg B.build
  funext j
  exact Packing.cell.symm_apply_apply (g j.val)

/-- Earlier calls are a suffix because the log is in reverse time.
The witness supplies their actual replies and a frame built from them.
The prefix cannot contain a read of a reserved query or delta key. -/
def Support.Observed (B : Support s) (h : Blocks.Log J) (A : Frame) : Prop :=
  ∃ (earlier later : Blocks.Log J) (replies : ↥B.keys → QueryOracle.Answer space),
    h = later ++ earlier ∧ (∀ j, (j.val,(replies j).val) ∈ earlier) ∧
    (∀ e ∈ earlier, e.1 ∉ Set.range s.key ∧ e.1 ≠ s.delta) ∧ B.build replies = A

theorem Support.Observed.bound {B : Support s} {A : Frame}
    (obs : B.Observed (Bridge.trace game f) A) :
    B.keys ⊆ Bridge.used game f ∧ ∀ w, B.before (productTable s f).1 w = A := by
  obtain ⟨earlier,later,replies,eq,read,_,built⟩ := obs
  have mem (j : ↥B.keys) : (j.val,(replies j).val) ∈ Bridge.trace game f :=
    eq.symm ▸ List.mem_append_right later (read j)
  constructor
  · intro j hj
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem ⟨j,hj⟩,rfl⟩)
  · intro w
    have valid : QueryOracle.Procedure.records (fun j => (f j).val) (Bridge.trace game f) :=
      QueryOracle.Procedure.recorded (ask game) (fun j => (f j).val) game.fuel []
        (by simp [QueryOracle.Procedure.records])
    have same : (fun j : ↥B.keys => f j.val) = replies :=
      funext fun j => Subtype.ext (valid _ (mem j))
    rw [B.recover,same,built]

theorem localLists (B : Support (p.slots i)) (layout : p.lists i = lists B.before)
    (sub : B.keys ⊆ Bridge.used game f)
    (seen : Recorded (p.slots i) (Bridge.trace game f) o x) :
    RoundCases.LocalLists game p i f := by
  have obs := (RoundCases.used_slots seen).1
  let build := fun a : ↥(Bridge.used game f) → QueryOracle.Answer space =>
    let A := B.build fun j => a ⟨j.val,sub j.property⟩
    let tail : Packing.Input := fun j =>
      (Packing.cell (a ⟨(p.slots i).key (some j),obs (some j)⟩)).2.1
    (A.agree,A.vectors tail)
  refine ⟨Bridge.used game f,Subset.rfl,build,?_⟩
  intro g
  unfold TraceEvents.shifts
  rw [layout]
  simp only [Packing.sample,Packing.trial,lists,B.recover]
  rfl

/-- A direct interface to RoundCases. The assumed equation concerns
the accumulator initialized by the *same* first round. Establishing
that equation for a close candidate is a separate semantic obligation,
not a consequence of accepting some later transcript. -/
theorem firstShift {link : Blocks.Log J → Link}
    (B : Support (p.slots i)) (layout : p.lists i = lists B.before)
    (prior : B.Observed (Bridge.trace game f) (frame S o x))
    (atLog : link (Bridge.trace game f) t u o es r)
    (ev : Evidence t u o es r x xs b)
    (seen : Recorded (p.slots i) (Bridge.trace game f) o x)
    (bind : ∀ y ∈ xs, y.proof.words = S.leaf y.query.raw)
    (baseDist : (frame S o x).Separated)
    (close : S.oracle.Close P) (sel : S.scope P)
    (ok : decode r.claim = accumulator o r P) :
    RoundCases.FirstShift game p i link f := by
  obtain ⟨sub,built⟩ := prior.bound
  have actual := ok.trans (accumulator_eq r o P (close_degree close))
  refine ⟨localLists B layout sub seen,t,u,o,es,r,x,xs,b,atLog,ev,seen,?_⟩
  rw [layout]
  exact discrepancy ev (built _) bind baseDist close sel actual

/-- The size input of JointBound.prepare holds over the whole ideal
product for every selected index assigned these proof lists. -/
theorem schedule_sizes [Fintype J] (p : TraceEvents.Schedule J ι n)
    (built : ∀ i ∈ p.ids, ∃ B : Support (p.slots i), p.lists i = lists B.before) :
    ∀ i ∈ p.ids, Packing.Sizes (p.slots i) (p.lists i) := by
  intro i hi
  obtain ⟨B,hB⟩ := built i hi
  rw [hB]
  exact sizes _ _

#print axioms power_at
#print axioms history_sum
#print axioms claim_eq
#print axioms mem_list
#print axioms card_limit
#print axioms johnson
#print axioms pow_value
#print axioms domain_injective
#print axioms first_generator
#print axioms domain_size
#print axioms node_injective
#print axioms base_distance
#print axioms reference_distance
#print axioms horner_value
#print axioms close_degree
#print axioms accumulator_eq
#print axioms next_eq
#print axioms difference
#print axioms corrected
#print axioms separated_of_unique
#print axioms separated_by_reference
#print axioms base_size
#print axioms nonzero
#print axioms vector_size
#print axioms sizes
#print axioms discrepancy
#print axioms profile
#print axioms Support.recover
#print axioms Support.Observed.bound
#print axioms localLists
#print axioms firstShift
#print axioms schedule_sizes

end Ledger.NativeAdaptiveOracle.WhirLocal.ShiftLists
end
