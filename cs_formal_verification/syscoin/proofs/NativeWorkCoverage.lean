import NativeWorkSchedule
import NativeQueryCost
import NativeWorkAverage

/-!
SYSCOIN. Count work across a complete interaction, not a successful path
extracted from it. An inventory may depend on the table. The two ceilings
for requests and units are fixed for the entire experiment.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Meter
open NativeWorkSchedule NativeAttempts FreshTrials QueryOracle QueryOracle.History Finset
open scoped Classical
attribute [local irreducible] draws hits

variable {J M : Type} [DecidableEq J] {D : Finset M}

/-- One CPU search, possibly abandoned. A serial run uses a singleton
prefix list. Only reruns of an issued key with the same test go in
rechecks. A separate verification or an unmatched finalization may
always be represented by a fresh singleton job. -/
structure Job (J : Type) where
  prefixes : List Nat
  rechecks : List Nat
  key : Nat → J
  slot : Slot
  repeated : ∀ i ∈ rechecks, i ∈ candidates prefixes

def Job.keys (j : Job J) := (requests j.prefixes j.rechecks).map j.key
def Job.steps (j : Job J) := j.prefixes.sum + j.rechecks.length
def Job.units (j : Job J) := j.prefixes.sum * fee j.slot

def Job.tagged (j : Job J) (test : J → Action D) : Prop :=
  ∀ i ∈ candidates j.prefixes, (test (j.key i)).slot = some j.slot

omit [DecidableEq J] in
theorem request_count (jobs : List (Job J)) :
    (jobs.flatMap Job.keys).length = (jobs.map Job.steps).sum := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    rw [Job.keys,List.length_map,length_requests,Job.steps]

variable (test : J → Action D)

private theorem job_price (j : Job J) (ok : j.tagged test) :
    (∑ i ∈ j.keys.toFinset, price (test i).choice) =
      ((candidates j.prefixes).map j.key).toFinset.card * fee j.slot := by
  have keys : j.keys.toFinset = ((candidates j.prefixes).map j.key).toFinset := by
    ext i
    simp only [Job.keys,requests,List.mem_toFinset,List.mem_map,List.mem_append]
    exact ⟨fun ⟨n,h,e⟩ => ⟨n,h.elim id (j.repeated n),e⟩,fun ⟨n,h,e⟩ => ⟨n,.inl h,e⟩⟩
  rw [keys,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  rw [Action.fee_eq,ok n hn]
  rfl

private theorem job_le (j : Job J) (ok : j.tagged test) :
    (∑ i ∈ j.keys.toFinset, price (test i).choice) ≤ j.units := by
  rw [job_price test j ok]
  have size := List.toFinset_card_le ((candidates j.prefixes).map j.key)
  rw [List.length_map,length_candidates] at size
  exact Nat.mul_le_mul_right _ size

theorem job_exact (j : Job J) (ok : j.tagged test)
    (inj : Set.InjOn j.key {n | n ∈ candidates j.prefixes}) :
    (∑ i ∈ j.keys.toFinset, price (test i).choice) = j.units := by
  have nodup : ((candidates j.prefixes).map j.key).Nodup :=
    (candidates_nodup _).map_on fun _ ha _ hb => inj ha hb
  rw [job_price test j ok,List.toFinset_card_of_nodup nodup,List.length_map,length_candidates]
  rfl

/-- The low and high words must encode the actual candidate nonce. This
is enough to prevent aliasing within a job, even for a parallel search. -/
theorem nonce_price (j : Job J) (ok : j.tagged test) (req : J → Blocks.Request)
    (encoded : ∀ i ∈ candidates j.prefixes, (req (j.key i)).2.val = i) :
    (∑ i ∈ j.keys.toFinset, price (test i).choice) = j.units := by
  apply job_exact test j ok
  intro i hi k hk eq
  exact (encoded i hi).symm.trans
    ((congrArg (fun x => (req x).2.val) eq).trans (encoded k hk))

/-- An isolated search at one seed. The nonce indexes the keys. -/
def fixtureJob : Job Nat where
  prefixes := [587201]
  rechecks := [587200,587200,587200]
  key := id
  slot := .memory
  repeated := by
    intro i hi
    rw [serial,List.mem_range]
    simp at hi
    omega

theorem fixture_exact (tag : Nat → Action D) (ok : fixtureJob.tagged tag) :
    fixtureJob.steps = 587204 ∧
    (∑ i ∈ fixtureJob.keys.toFinset, price (tag i).choice) = 471127060803089212857 := by
  rw [job_exact tag fixtureJob ok (fun _ _ _ _ h => h)]
  exact ⟨rfl,rfl⟩

/-- Interleaving and cross-job reuse are unrestricted. The sum is an
upper bound because a key may occur in more than one job. -/
theorem cost_bound {h : Past J (Reply M)} {jobs : List (Job J)}
    (order : (h.map Prod.fst).Perm (jobs.flatMap Job.keys))
    (ok : ∀ j ∈ jobs, j.tagged test) :
    cost test h ≤ (jobs.map Job.units).sum := by
  have same : (h.map Prod.fst).toFinset = (jobs.flatMap Job.keys).toFinset := by
    ext i
    simp only [List.mem_toFinset,order.mem_iff]
  rw [cost,same]
  clear order same
  induction jobs with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,List.toFinset_append,List.map_cons,List.sum_cons]
    have tail := ih (fun k hk => ok k (List.mem_cons_of_mem _ hk))
    have one := job_le test j (ok _ (List.mem_cons_self ..))
    exact (Nat.le_add_right _ _).trans (sum_union_inter.le.trans (Nat.add_le_add one tail))

omit [DecidableEq J] in
/-- The witness run must actually stop. Reaching a fuel cutoff alone
cannot certify that all discarded calls were counted. -/
theorem finished {A : Type} (ask : Strategy J A) (f : J → A) (h : Past J A) (n q : Nat)
    (stop : ask (Procedure.terminal ask f n h) = none)
    (short : (Procedure.terminal ask f n h).length ≤ q + h.length) :
    Procedure.terminal ask f q h = Procedure.terminal ask f n h := by
  induction n generalizing h q with
  | zero => exact stopped ask f h stop q
  | succ n ih =>
    cases e : ask h with
    | none => rw [stopped ask f h e,stopped ask f h e]
    | some i =>
      simp only [Procedure.terminal,e] at short stop
      cases q with
      | zero =>
        have lower (k : Nat) (p : Past J A) :
            p.length ≤ (Procedure.terminal ask f k p).length := by
          induction k generalizing p with
          | zero => exact Nat.le_refl _
          | succ k hk =>
            rw [Procedure.terminal]
            split
            · exact Nat.le_refl _
            · exact Nat.le_trans (by simp) (hk _)
        have bad := Nat.le_trans (lower n ((i,f i) :: h)) short
        rw [List.length_cons,Nat.zero_add] at bad
        omega
      | succ q =>
        simp only [Procedure.terminal,e]
        exact ih _ _ stop (by rw [List.length_cons]; omega)

variable (ask : Strategy J (Reply M)) (q b : Nat)

/-- Unpadded executions on all tables. Both bounds are common across
tables. A request omitted from the job list fails the permutation check. -/
def Accounted : Prop :=
  ∀ f : J → Answer D, ∃ (n : Nat) (jobs : List (Job J)),
    let h := Procedure.terminal ask (fun i => (f i).val) n []
    ask h = none ∧ (h.map Prod.fst).Perm (jobs.flatMap Job.keys) ∧
    (∀ j ∈ jobs, j.tagged test) ∧ (jobs.map Job.steps).sum ≤ q ∧
    (jobs.map Job.units).sum ≤ b

theorem complete (audit : Accounted test ask q b) (f : J → Answer D) :
    let h := Procedure.terminal ask (fun i => (f i).val) q []
    ask h = none ∧ cost test h ≤ b := by
  obtain ⟨n,jobs,stop,order,ok,steps,units⟩ := audit f
  have size := order.length_eq
  rw [List.length_map,request_count] at size
  have eq := finished ask (fun i => (f i).val) [] n q stop
    (by rw [List.length_nil,Nat.add_zero,size]; exact steps)
  dsimp only
  rw [eq]
  exact ⟨stop,(cost_bound test order ok).trans units⟩

theorem coverage (live : (draws D).Nonempty) (audit : Accounted test ask q b) :
    Fits (fun h => (billed ask test h).choice) q [] b :=
  fits ask test live fun f => (complete test ask q b audit f).2

#print axioms request_count
#print axioms job_exact
#print axioms nonce_price
#print axioms fixture_exact
#print axioms cost_bound
#print axioms finished
#print axioms complete
#print axioms coverage
end Ledger.NativeAdaptiveOracle.Meter

namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle FreshTrials Finset Adapter Audit
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space Fintype.card NativeSampler.limit

/-- Separate the receipt reduction from the price assigned to unchecked rows. -/
theorem from_charges_units {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {b a r d : Nat}
    (unchecked : ((tables J space).filter fun f => ¬ checkedRows test (calls ask q f)).card *
      2^209 ≤ b * (tables J space).card)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) {o : Nat}
    (aliases : (overlap req (modeOf ∘ test) ask q e).card * 2^209 ≤ o * Fintype.card (J → Raw)) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^209 ≤
        (b + a + r + d + o) * Fintype.card (Joint J e) := by
  let T := tables J space
  let U := T.filter fun f => ¬ checkedRows test (calls ask q f)
  let A := T.filter (pending ask q test finish v extra)
  let R := T.filter (rest ask q finish v extra)
  let G := T.filter fun f =>
    discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))
  let bad := fun h => hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim
  let B := @Finset.filter _ (fun f => bad (calls ask q f)) (fun _ => Classical.propDecidable _) T
  have split : B ⊆ U ∪ A ∪ R ∪ G := by
    intro f hf
    obtain ⟨mem,yes⟩ := (@mem_filter _ _ (fun f =>
      Classical.propDecidable (bad (calls ask q f))) _ _).mp hf
    have seen : hit v key (actual ask q finish f) := yes.1
    rw [mem_union,mem_union,mem_union]
    by_cases gap : discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))
    · exact .inr (mem_filter.mpr ⟨mem,gap⟩)
    left
    by_cases outsideEvent : rest ask q finish v extra f
    · exact .inr (mem_filter.mpr ⟨mem,outsideEvent⟩)
    left
    by_cases check : checkedRows test (calls ask q f)
    · right
      have ok := (selected fallback p (actual ask q finish f)).mpr
        ⟨seen,Classical.byContradiction fun no => gap ⟨seen,.inl no⟩⟩
      have invalid : ¬ v.valid (trial v (actual ask q finish f)).claim :=
        fun valid => gap ⟨seen,.inr ⟨valid,yes.2⟩⟩
      have fault := (false_acceptance v _ ok invalid).resolve_left
        (fun h => outsideEvent (.inr ⟨ok,h⟩))
      exact mem_filter.mpr ⟨mem,check,outsideEvent,ok,fault⟩
    · exact .inl (mem_filter.mpr ⟨mem,check⟩)
  have count : B.card ≤ U.card + A.card + R.card + G.card := by
    have one := card_union_le U A
    have two := card_union_le (U ∪ A) R
    have three := card_union_le (U ∪ A ∪ R) G
    exact (card_le_card split).trans (by omega)
  have paid : B.card * 2^209 ≤
      (b + a + r + d) * T.card := by
    apply (Nat.mul_le_mul_right _ count).trans
    simp only [Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      unchecked localBound) outside) transport
  have priced := switch_units req (modeOf ∘ test) ask q e bad paid aliases
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  exact ⟨Fintype.card_pos,priced⟩

theorem from_charges_140 {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {b a r d : Nat}
    (unchecked : ((tables J space).filter fun f => ¬ checkedRows test (calls ask q f)).card *
      2^209 ≤ b * (tables J space).card)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) {o : Nat}
    (aliases : (overlap req (modeOf ∘ test) ask q e).card * 2^209 ≤ o * Fintype.card (J → Raw))
    (room : b + a + r + d + o ≤ target) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  obtain ⟨pos,priced⟩ := from_charges_units req ask q test finish executes v extra fallback p
    unchecked localBound outside transport e aliases
  exact ⟨pos,to_140 priced room⟩

/-- Charge overlap using the common request limit. -/
theorem from_unchecked_140 {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {b a r d : Nat}
    (unchecked : ((tables J space).filter fun f => ¬ checkedRows test (calls ask q f)).card *
      2^209 ≤ b * (tables J space).card)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : b + a + r + d + overlapUnits q ≤ target) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  exact from_charges_140 req ask q test finish executes v extra fallback p unchecked
    localBound outside transport e (rounded req ask q (modeOf ∘ test) e unique) room

/-- Averaging is over every uniform vector table with multiplicity.
No truncation on long searches, conditioning on acceptance or observed
mean of sampled proof runs can justify this hypothesis. -/
theorem average_140 {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {b a r d : Nat}
    (budget : (∑ f ∈ tables J space, Meter.cost test (calls ask q f)) ≤ b * (tables J space).card)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : b + a + r + d + overlapUnits q ≤ target) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  exact from_unchecked_140 req ask q test finish executes v extra fallback p
    ((unchecked_units ask q test live).trans budget) localBound outside transport e unique room

/-- Substitute the complete work inventory for recursive prefix coverage.
Here b pays for ALL lookup and memory trials, including scheduled ones.
The local term a pays separately for GKR and WHIR. -/
theorem accounted_140 {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {b a r d : Nat}
    (account : Meter.Accounted test ask q b)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : b + a + r + d + overlapUnits q ≤ target) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  apply average_140 req ask q test finish executes v extra fallback p live
    (b := b) _ localBound outside transport e unique room
  calc
    _ ≤ ∑ _f ∈ tables J space, b :=
      sum_le_sum fun f _ => (Meter.complete test ask q b account f).2
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

/-- Arithmetic regression for the isolated one-worker 19-bit test.
The search issues 587201 probes. Finalization, the host draw and one
verifier replay revisit the winner. The nonce itself is checked by the Rust test.
Assume one scheduled memory slot and no earlier use of these keys. -/
theorem fixture_units :
    overlapUnits (587201 + 2) = 1 ∧ overlapUnits (587201 + 3) = 1 ∧
    extraCost 0 587200 = 471126258476354750400 ∧
    remaining < extraCost 0 587200 := by decide +kernel

#print axioms from_charges_units
#print axioms from_charges_140
#print axioms from_unchecked_140
#print axioms average_140
#print axioms accounted_140
#print axioms fixture_units
end Ledger.NativeAdaptiveOracle.Blocks
end
