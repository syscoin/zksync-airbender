import NativeWorkAppDenseQChallenge
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseMixVolume

/-!
Classical first-correction accounting. The same finite table supplies the
caller, the chosen ten-word root, all continuations and the final reply.
The concrete recorded route, the generated physical message and a general
independent offer have different conclusions. No model switch is made.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstPopulation

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseDispatch (Oracle concrete)
open DenseReceived (Session Verified)
open DenseWorkers (Job)
open DenseMix (Policy)
open DensePrefixRead (chunk)
open DenseBatch (gamma)
open DenseBaseError (capOf conflict)
open DenseDomain (oracle)
open DenseJournal (Call Checked)
open DensePrior (Log)
open DenseVisitLabels (Offer values)
open DenseEightKeys (keys)
open DenseVisitChain (pause)
open DenseLinks (path)
open DenseWorkerSeven (prior)
open DenseWorkerBucket (addresses volume)
open DenseWorkerCharge (losses residual)
open DenseQuerySender (Source Sender packet select past received physical Disagreement)
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.foldOne
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance DenseControl.view
attribute [local irreducible] DenseMix.run DenseMix.advance DenseDriver.run DenseDriver.next
attribute [local irreducible] DenseBaseCall.run DenseQueryCall.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseProposal.produce DenseMixing.mix DenseBranches.make
attribute [local irreducible] DenseBaseError.capOf DenseBaseError.conflict DenseDomain.restrict
attribute [local irreducible] DenseVisitReceipt.compatible DenseKeptTransfer.clears
attribute [local irreducible] DenseVisitChain.root DenseLinks.path
attribute [local irreducible] DenseLinks.reads DenseLinks.block DenseEightKeys.keys
attribute [local irreducible] DenseVisitFresh.key
attribute [local irreducible] DenseVisitLabels.values DenseFramePath.request DenseDomain.domain
attribute [local irreducible] DensePrefixForms.affine DensePrefixSets.atQuery NativeSampler.support

noncomputable section
variable {m n : Nat} {p : Call Offer}

/-- A single actual reply test, with the terminal address recomputed from
the selected offer. There is no family of possible offers in this test. -/
def cancels (t : Blocks.Table m) (o : Offer) : Prop :=
  DenseQChallenge.line o ≠ 0 ∧
    (DenseQChallenge.line o).eval
      (Native.point (DenseQChallenge.raw (t (DenseQChallenge.terminal m (oracle t) o)))) = 0

theorem cancels_iff (t : Blocks.Table m) (p : Call Offer) :
    cancels t (p (oracle t)).value ↔ DenseVisitFresh.success p (oracle t) := by
  rw [cancels,← DenseQChallenge.root_iff,DenseQChallenge.read_raw,
    DenseVisitFresh.success,DenseVisitFresh.key]

theorem receipt_root {t : Blocks.Table m} (mem : t ∈ losses m p) :
    cancels t (p (oracle t)).value :=
  (cancels_iff t p).mpr (DenseVisitReceipt.loss (mem_filter.mp mem).2)

/- The targets at the i-th pause include the input itself, if it has
width eight. The dummy digest is never looked at by keys. -/
def pool (x : DenseJournal.Entry (Offer × Words)) : Finset Words :=
  (keys (x.log ++ [.full x.value.2 (fun _ => 0)])).toFinset

theorem keys_append (xs ys : Log) : keys (xs ++ ys) = keys xs ++ keys ys := by
  simp [keys,DenseEightLog.keep,List.filter_append]

theorem single_key (k : Words) (d : Fin 8 → NC4.Sidecar.Word) :
    keys [.full k (fun _ => 0)] = keys [.full k d] := by
  by_cases h : k.length = 8 <;>
    simp [keys,DenseEightLog.keep,DenseDriver.partialKey,h]

theorem pool_eq (p : Call Offer) (H : Oracle) (i : Nat) :
    pool (pause p i H) = (keys (pause p (i+1) H).log).toFinset := by
  simp only [pool,pause,DenseLinks.reads,List.range_succ,List.map_append,
    List.map_cons,List.map_nil,← List.append_assoc]
  simp only [keys_append]
  rw [single_key _ (DenseLinks.block H (DenseVisitChain.root (p H).value) i)]

/-- The work input has length ten and contributes no eight-word target.
There are at most i further inputs, including the current one. -/
theorem chain_size (H : Oracle) (o : Offer) (i : Nat) :
    (keys (DenseLinks.reads H (DenseVisitChain.root o) (i+1))).length ≤ i := by
  let k := DenseVisitChain.root o
  let xs : Log := ((List.range i).map Nat.succ).map
    fun j => .full (path H k j) (DenseLinks.block H k j)
  have eq : DenseLinks.reads H k (i+1) = .full k (DenseLinks.block H k 0) :: xs := by
    rw [DenseLinks.reads,List.range_succ_eq_map,List.map_cons,DenseLinks.path]
  change (keys (DenseLinks.reads H k (i+1))).length ≤ _
  have ten : k.length = 10 := DenseVisitChain.width o
  have drop : DenseEightLog.keep (.full k (DenseLinks.block H k 0) :: xs) =
      DenseEightLog.keep xs := by
    simp [DenseEightLog.keep,DenseDriver.partialKey,ten]
  rw [eq,keys,drop,List.length_map,DenseEightLog.keep]
  exact (List.length_filter_le _ _).trans (by simp [xs])

theorem pool_size (p : Call Offer) (H : Oracle) (i : Nat) :
    (pool (pause p i H)).card ≤ (addresses p H).card + i := by
  rw [pool_eq,pause,keys_append,List.toFinset_append,addresses]
  exact (card_union_le ..).trans
    (Nat.add_le_add_left ((List.toFinset_card_le _).trans (chain_size H (p H).value i)) _)

/-- Return to a previous address, or a repetition internal to this chain.
Full inputs already exposed are excluded. Partial probes are allowed. -/
def enters (p : Call Offer) (H : Oracle) (i : Nat) : Prop :=
  let x := pause p i H
  ¬ prior x.log x.value.2 ∧ List.ofFn (H x.value.2) ∈ pool x

def entrySet (m : Nat) (p : Call Offer) (i : Nat) :=
  univ.filter fun t : Blocks.Table m => enters p (oracle t) i

theorem local_price (ok : Checked m p) (H : Oracle) (i : Nat) :
    let T := DenseJournal.tables m (pause p i) H
    (T.filter fun f => enters p (oracle f) i).card * 2^224 ≤
      ((addresses p H).card + i) * T.card := by
  let q := pause p i
  let k := (q H).value.2
  let T := DenseJournal.tables m q H
  let A := T.filter fun f => enters p (oracle f) i
  change A.card * _ ≤ _ * T.card
  have len : k.length ≤ m+10 := by
    simp only [k,q,pause]
    cases i with
    | zero => rw [path,DenseVisitChain.width]; omega
    | succ j => rw [DenseVisitChain.key_size]; omega
  have same (f : Blocks.Table m) (hf : f ∈ A) :
      ¬ prior (q H).log k ∧ List.ofFn (oracle f k) ∈ pool (q H) := by
    obtain ⟨mem,back⟩ := mem_filter.mp hf
    have eq : pause p i (oracle f) = pause p i H := (mem_filter.mp mem).2
    simp only [enters,eq] at back
    exact back
  by_cases hit : A.Nonempty
  · obtain ⟨u,hu⟩ := hit
    have sub : A ⊆ T.filter (fun f => List.ofFn (oracle f k) ∈ pool (q H)) :=
      fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,(same f hf).2⟩
    refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
    exact (DenseWorkerSeven.multiple (DenseVisitChain.checked ok i) H len (same u hu).1
      (pool (q H))).trans (Nat.mul_le_mul_right _ (pool_size p H i))
  · rw [not_nonempty_iff_eq_empty.mp hit,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

theorem position (ok : Checked m p) (i : Nat) :
    (entrySet m p i).card * 2^224 ≤ volume m p + i * Fintype.card (Blocks.Table m) := by
  let r := fun f : Blocks.Table m => pause p i (oracle f)
  let S := DenseJournal.paths m (pause p i)
  have maps : ∀ f ∈ univ, r f ∈ S := fun f _ => mem_image_of_mem r (mem_univ f)
  have keep : (entrySet m p i).filter (fun f => r f ∈ S) = entrySet m p i :=
    filter_true_of_mem fun f _ => maps f (mem_univ f)
  have total : volume m p + i * Fintype.card (Blocks.Table m) =
      ∑ f : Blocks.Table m, ((addresses p (oracle f)).card + i) := by
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_comm _ i,volume]
  rw [total,← sum_fiberwise_of_maps_to maps,← keep,← sum_card_fiberwise_eq_card_filter,sum_mul]
  apply sum_le_sum
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  let T := DenseJournal.tables m (pause p i) (oracle u)
  have bucket : ((entrySet m p i).filter fun f => r f = pause p i (oracle u)) =
      T.filter fun f => enters p (oracle f) i := by
    ext f
    simp only [T,DenseJournal.tables,entrySet,mem_filter,mem_univ,true_and,r]
    exact and_comm
  rw [bucket]
  refine (local_price ok (oracle u) i).trans ?_
  rw [mul_comm]
  apply le_of_eq
  symm
  apply sum_const_nat
  intro f hf
  have eq : pause p i (oracle f) = pause p i (oracle u) := (mem_filter.mp hf).2
  rw [addresses,addresses,DenseWorkerBucket.previous ok eq]

/-- If the final key was already visible at its pause, either there
was a charged entry or the complete chain was cached in the original
call. Backwards induction first reaches each full predecessor. Forward
substitution eliminates every read introduced by the pauses. -/
theorem rewind (p : Call Offer) (H : Oracle) (i : Nat)
    (old : (pause p i H).value.2 ∈ keys (pause p i H).log)
    (avoid : ∀ j < i, ¬ enters p H j) :
    ∀ j < i, prior (p H).log (path H (DenseVisitChain.root (p H).value) j) := by
  induction i with
  | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
  | succ i ih =>
    let k := DenseVisitChain.root (p H).value
    have seen : prior (pause p i H).log (pause p i H).value.2 := by
      by_contra miss
      apply avoid i (Nat.lt_succ_self i)
      refine ⟨miss,?_⟩
      rw [pool_eq,List.mem_toFinset]
      change path H k (i+1) ∈ keys (pause p (i+1) H).log at old
      rw [path] at old
      exact old
    have prev : ∀ j < i, prior (p H).log (path H k j) := by
      intro j small
      have len : (pause p i H).value.2.length = 8 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact DenseVisitChain.key_size H k d
      exact ih (DenseWorkerReturn.full8 len seen) (fun a ha => avoid a (by omega)) j small
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
    · exact prev j lt
    rw [eq]
    change prior ((p H).log ++ DenseLinks.reads H k i) (path H k i) at seen
    rw [prior,List.filterMap_append,List.mem_append] at seen
    rcases seen with orig | chain
    · exact orig
    obtain ⟨a,mem,h⟩ := List.mem_filterMap.mp chain
    rw [DenseLinks.reads] at mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    have same : path H k b = path H k i := Option.some.inj h
    have earlier := prev b (List.mem_range.mp hb)
    rw [same] at earlier
    exact earlier

/-- The three-way cover uses only the last sampling pause. -/
theorem cover (m : Nat) (p : Call Offer) :
    losses m p ⊆ (DenseVisitFresh.group m p 30 ∪
      (range 31).biUnion (entrySet m p)) ∪ residual m p := by
  intro t ht
  let H := oracle t
  by_cases old : (pause p 31 H).value.2 ∈ keys (pause p 31 H).log
  · by_cases hit : ∃ i < 31, enters p H i
    · obtain ⟨i,small,back⟩ := hit
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_range.mpr small,mem_filter.mpr ⟨mem_univ _,back⟩⟩))
    have cache := rewind p H 31 old (fun j lt mem => hit ⟨j,lt,mem⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨ht,cache,?_⟩
    let k := DenseVisitChain.root (p H).value
    change path H k 31 ∈ keys ((p H).log ++ DenseLinks.reads H k 31) at old
    rw [keys_append,List.mem_append] at old
    rw [DenseVisitFresh.key]
    rcases old with orig | internal
    · exact orig
    obtain ⟨i,small,same⟩ := DenseVisitChain.earlier internal
    have full : prior (p H).log (path H k i) := cache i small
    rw [same] at full
    exact DenseWorkerReturn.full8 (DenseVisitChain.key_size H k 30) full
  · apply mem_union_left
    apply mem_union_left
    have good := DenseVisitReceipt.loss (p := p) (H := H) (mem_filter.mp ht).2
    rw [DenseVisitFresh.success,DenseVisitFresh.key] at good
    exact mem_filter.mpr ⟨mem_univ _,old,good⟩

theorem triangular (n : Nat) :
    2 * (∑ i ∈ range n, i) = n * (n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.mul_add,ih,Nat.succ_sub_one]
    cases n with
    | zero => rfl
    | succ j =>
      rw [Nat.succ_sub_one]
      ring

theorem entries (ok : Checked m p) :
    ((range 31).biUnion (entrySet m p)).card * 2^224 ≤
      31 * volume m p + 465 * Fintype.card (Blocks.Table m) := by
  have sum31 : (∑ i ∈ range 31, i) = 465 := by
    have eq := triangular 31
    omega
  refine (Nat.mul_le_mul_right _ (card_biUnion_le (s := range 31)
    (t := entrySet m p))).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := range 31) (fun i _ => position ok i)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_mul,sum31]

/-- At most one six-lane test. The additional 465 targets cover possible
internal repetitions. The old fully cached residual is unchanged. -/
theorem price (ok : Checked m p) :
    (losses m p).card * 2^224 ≤ (729 * 2^32 + 465) * Fintype.card (Blocks.Table m) +
      31 * volume m p + (residual m p).card * 2^224 := by
  have sub := (card_le_card (cover m p)).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  refine (Nat.mul_le_mul_right _ sub).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add ?_ (le_refl _)
  have fresh := Nat.mul_le_mul_right (2^32) (DenseVisitFresh.price ok 30)
  rw [Nat.mul_assoc _ (2^192) (2^32),← pow_add] at fresh
  refine (Nat.add_le_add fresh (entries ok)).trans ?_
  exact le_of_eq (by ring)

/- A separate independent caller may submit after learning a full
terminal reply. Price that cache on its FIRST eight-word visit. Each
forecast is computed by ranging over continuations of the same history.
Even after seeing the reply the selector need not honour any list. -/
def envelope (a : DenseVisit.Policy m) (n : Nat) (choose : Log → Offer) :
    DenseVisitPrice.Forecast := fun xs k =>
  let q := DenseVisitSelect.submit a n choose
  (univ.filter fun t : Blocks.Table m =>
    (∃ i < n, DenseVisit.history a (oracle t) i = xs) ∧
    DenseWorkerReturn.already q (oracle t) ∧ DenseVisitFresh.key q (oracle t) = k).biUnion
      fun t => values (q (oracle t)).value

theorem cached_price (a : DenseVisit.Policy m) (n : Nat) (choose : Log → Offer) :
    (residual m (DenseVisitSelect.submit a n choose)).card * 2^192 ≤
      ∑ t : Blocks.Table m, DenseVisitTotal.bill a (envelope a n choose) (oracle t) n := by
  let q := DenseVisitSelect.submit a n choose
  have sub : residual m q ⊆ (range n).biUnion (DenseVisitPrice.events a (envelope a n choose)) := by
    intro t ht
    obtain ⟨mem,full,old⟩ := mem_filter.mp ht
    have hit : DenseVisitFresh.success q (oracle t) := DenseVisitReceipt.loss (mem_filter.mp mem).2
    have pre : DenseVisitFresh.key q (oracle t) ∈ DenseVisitFirst.visited a (oracle t) n :=
      List.mem_toFinset.mpr old
    obtain ⟨i,lt,eq⟩ := DenseVisitFirst.exists_before.mp pre
    refine mem_biUnion.mpr ⟨i,mem_range.mpr lt,?_⟩
    rw [DenseVisitPrice.events,mem_filter]
    refine ⟨mem_univ _,_,eq,?_⟩
    rw [DenseVisitFresh.success] at hit
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,⟨i,lt,rfl⟩,full,rfl⟩,hit⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (DenseVisitTotal.finite a _ n)

theorem independent (a : DenseVisit.Policy m) (n : Nat) (choose : Log → Offer) :
    let q := DenseVisitSelect.submit a n choose
    (losses m q).card * 2^224 ≤ (729 * 2^32 + 465) * Fintype.card (Blocks.Table m) +
      31 * volume m q +
      (∑ t : Blocks.Table m, DenseVisitTotal.bill a (envelope a n choose) (oracle t) n) * 2^32 := by
  intro q
  refine (price (DenseVisitSelect.checked a n choose)).trans (Nat.add_le_add_left ?_ _)
  rw [show 224 = 192 + 32 by rfl,pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (cached_price a n choose)

/- Physical generation on arbitrary ordinary tables. Recover the actual
seed triple and read the six words out of the output with any suffix.
Use the table-relative seeds here, never the fixed-hash prefix decoder. -/
open DenseQuerySender (data messages startView wire)
variable {v : View} {e ref tape calls reads actions : Words}
variable {u : DenseWhir.Fold} {s : Session}

theorem data_zero (jobs : Masks.Jobs) (d a x : Seed) :
    DenseAffineBase.discrepancy (DenseBaseEval.table jobs (gamma d) (gamma a))
      (List.ofFn x) (data (jobs 6) d a x) = 0 := by
  rw [DenseAffineBase.discrepancy,DenseShift.err,data,DenseBalance.back,
    DenseOutside.correct,DenseMixing.value,DenseBaseEval.table]
  exact sub_self _

theorem emitted (jobs : Masks.Jobs) (t : Blocks.Table m) (ys : Words) {seed : Seed}
    (top : Masks.TopOK v.tops = true) (wide : (DenseCausal.lead v).length = 138)
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) v e (oracle t)).value = some seed) :
    let H := oracle t
    let out := DenseOutside.run (jobs 6) v e H
    let xs := out.value.words ++ ys
    ∃ z i d k a l x,
      (DenseLaunch.gkr (jobs 6) v e H).value.status = .ready z ∧
      DenseSignal.read z out.value = some ⟨z,i,d,k,a,l,x⟩ ∧
      (DenseQuerySender.staged (jobs 6) v e H).Read xs ∧
      chunk xs 9446 6 = data (jobs 6) d a x ∧
      Blake.hashes.chain x (chunk xs 9446 6) = seed ∧
      (∀ c : L, DensePrefixSets.exceptional 1
        (Polynomial.C c + Polynomial.C (DenseAffineBase.discrepancy
          (DenseBaseEval.table jobs (gamma d) (gamma a)) (List.ofFn x)
          (chunk xs 9446 6)) * Polynomial.X) = ∅) := by
  intro H out xs
  obtain ⟨z,i,d,k,a,l,x,ready,bs,fs,_,signal,sent,chain⟩ := DenseQuerySender.emitted hit
  let pre := messages (jobs 6) v e z i d a H
  have start := DenseLaunch.through v e jobs H top wide
  rw [DensePassage.Reaches,ready] at start
  have size : DenseQuerySender.Sized pre :=
    ⟨start.1,DenseProposal.width (DenseMixing.mix (jobs 6) (gamma d))
      (DenseOpening.resume v e z DenseProposal.blank i d),
      (DenseBranches.total (DenseMixing.mix (jobs 6) (gamma d)) (gamma a) H).1⟩
  have seg := DenseQuerySender.pieces pre size i k l (data (jobs 6) d a x) ys List.length_ofFn
  rw [← sent] at seg
  obtain ⟨prev,_,_,_,val⟩ := seg
  have word : chunk xs 9446 6 = data (jobs 6) d a x := val
  refine ⟨z,i,d,k,a,l,x,ready,signal,?_,word,?_,?_⟩
  · rw [DenseQuerySender.staged_eq ready bs fs start.1]
    exact prev
  · rw [word,chain]
  · intro c
    rw [word,data_zero,map_zero,zero_mul,add_zero,DenseQuerySender.empty_constant]

/-- A fixed verifier projection with empty exceptional set excludes
every ordinary completion, including cached replies and all nonces. -/
theorem empty_prefix {jobs : Masks.Jobs}
    (empty : DensePrefixSets.atQuery jobs v e tape = ∅) (t : Blocks.Table m) (o : Offer)
    (same : DenseMixChoice.matchesPre o jobs v e tape) : ¬ cancels t o := by
  have eq : DenseQChallenge.agrees o ⟨jobs,v,e,tape⟩ := same
  have none : values o = ∅ := by
    rw [DenseQChallenge.equal_values eq,values]
    exact empty
  rw [cancels,← DenseQChallenge.root_iff,none]
  simp

theorem generated (jobs : Masks.Jobs) (f : DensePaths.Leaves) (a : DenseContest.Policy)
    (base : View) (e ys : Words) {seed : Seed}
    (top : Masks.TopOK base.tops = true)
    (wide : (DenseCausal.lead (startView f base)).length = 138)
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (startView f base) e concrete).value = some seed)
    (h : Verified (startView f base) e ref (wire f a (jobs 6) base e ++ ys)
      calls reads actions u s) (p : Call Offer) (m : Nat) :
    ¬ DenseKeptTransfer.clears s jobs ∧
    ((losses m p).filter fun t => DenseMixChoice.matchesPre (p (oracle t)).value
      jobs (startView f base) e (wire f a (jobs 6) base e ++ ys)) = ∅ := by
  obtain ⟨_,empty,_,keep,_⟩ := DenseQuerySender.generated_no_loss jobs f a base e ys top wide hit h
  refine ⟨keep,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro t ht
  obtain ⟨mem,same⟩ := mem_filter.mp ht
  exact empty_prefix empty t _ same (receipt_root mem)

/- A selected receipt contains the fixed verifier's evidence. The map
into Option Receipt is arbitrary. No submission, rejection and abort
can all return none. They still have their original table weight. -/
structure Receipt where
  view : View
  external : Words
  reference : Words
  words : Words
  calls : Words
  reads : Words
  actions : Words
  fold : DenseWhir.Fold
  session : Session
  verified : Verified view external reference words calls reads actions fold session

def message (jobs : Masks.Jobs) (r : Receipt) :=
  received r.session (physical (jobs 6)) []

def chaining (jobs : Masks.Jobs) (r : Receipt) :=
  Disagreement r.session (message jobs r)

def differentCap (jobs : Masks.Jobs) (r : Receipt) :=
  r.view.init ≠ capOf jobs

def authentication (jobs : Masks.Jobs) (r : Receipt) :=
  conflict jobs r.session.next (gamma r.session.foldSeed) r.session.opening

/-- Only the independent branch needs to match the chosen offer and
the table's actual chain. A failure of either test remains visible. -/
def aligned (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) :=
  DenseVisitReceipt.Matches (p (oracle t)).value jobs r.view r.external r.words ∧
  DenseFrameFits.Same (oracle t) (DenseFramePath.request r.view r.external r.words) r.session

inductive Label where
  | chain | cap | auth | unmatched | sample
  deriving DecidableEq

def label (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) : Label :=
  if chaining jobs r then .chain
  else if differentCap jobs r then .cap
  else if authentication jobs r then .auth
  else if aligned jobs p t r then .sample else .unmatched

abbrev Output (m : Nat) := Blocks.Table m → Option Receipt

def event (jobs : Masks.Jobs) (out : Output m) :=
  univ.filter fun t => ∃ r, out t = some r ∧ DenseKeptTransfer.clears r.session jobs

def bucket (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) (l : Label) :=
  (event jobs out).filter fun t => (out t).map (label jobs p t) = some l

variable {jobs : Masks.Jobs} {out : Output m} {t : Blocks.Table m} {r : Receipt}

theorem separate (jobs : Masks.Jobs) (p : Call Offer) (out : Output m)
    {a b : Label} (ne : a ≠ b) :
    Disjoint (bucket jobs p out a) (bucket jobs p out b) := by
  apply disjoint_left.mpr
  intro t ha hb
  exact ne (Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))

theorem partition (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) :
    (event jobs out).card = (bucket jobs p out .chain).card +
      (bucket jobs p out .cap).card + (bucket jobs p out .auth).card +
      (bucket jobs p out .unmatched).card + (bucket jobs p out .sample).card := by
  have count (A : Finset (Blocks.Table m)) : A.card = ∑ _ ∈ A, (1 : Nat) := by simp
  simp only [bucket,count,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  obtain ⟨x,eq,_⟩ := (mem_filter.mp ht).2
  rw [eq,Option.map_some]
  cases label jobs p t x <;> simp

theorem member {l : Label} (pick : out t = some r)
    (clear : DenseKeptTransfer.clears r.session jobs) (h : label jobs p t r = l) :
    t ∈ bucket jobs p out l := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r,pick,clear⟩,?_⟩
  rw [pick,Option.map_some,h]

theorem sample_sub (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) :
    bucket jobs p out .sample ⊆ losses m p := by
  intro t ht
  obtain ⟨mem,code⟩ := mem_filter.mp ht
  obtain ⟨r,pick,clear⟩ := (mem_filter.mp mem).2
  rw [pick,Option.map_some,Option.some.injEq,label] at code
  by_cases bad : chaining jobs r
  · simp [bad] at code
  by_cases cap : differentCap jobs r
  · simp [bad,cap] at code
  by_cases auth : authentication jobs r
  · simp [bad,cap,auth] at code
  by_cases fit : aligned jobs p t r
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [DenseVisitReceipt.compatible]
    exact ⟨jobs,r.view,r.external,r.reference,r.words,r.calls,r.reads,r.actions,
      r.fold,r.session,r.verified,fit.1,fit.2,not_not.mp cap,auth,clear⟩
  · simp [bad,cap,auth,fit] at code

/-- An exact adapter for an independent submission made after the replies.
If both checks pass, a clearing receipt is never left unmatched. -/
theorem matched (pick : out t = some r) (clear : DenseKeptTransfer.clears r.session jobs)
    (ok : aligned jobs p t r) :
    t ∉ bucket jobs p out .unmatched ∧
      (chaining jobs r ∨ differentCap jobs r ∨ authentication jobs r ∨
        (t ∈ bucket jobs p out .sample ∧ cancels t (p (oracle t)).value)) := by
  constructor
  · intro mem
    have h := (mem_filter.mp mem).2
    rw [pick,Option.map_some,Option.some.injEq,label] at h
    rw [ite_eq_left ok] at h
    split_ifs at h
  · by_cases bad : chaining jobs r
    · exact .inl bad
    by_cases cap : differentCap jobs r
    · exact .inr (.inl cap)
    by_cases auth : authentication jobs r
    · exact .inr (.inr (.inl auth))
    have hs : t ∈ bucket jobs p out .sample :=
      member pick clear (by simp [label,bad,cap,auth,ok])
    exact .inr (.inr (.inr ⟨hs,receipt_root (sample_sub jobs p out hs)⟩))

/- Recover what the physical sender actually sent, even if the source
was adversarial and supplied a short body. The two nonce limbs cannot
pad a short message to a match at 9454. -/
theorem recover_six {body data tail xs : Words} (short : body.length ≤ 9446)
    (six : data.length = 6) (two : tail.length = 2) (long : 9454 ≤ xs.length)
    (eq : ((body ++ data).take 9452 ++ tail).take 9454 = xs.take 9454) :
    data = chunk xs 9446 6 := by
  have len := congrArg List.length eq
  simp only [List.length_take,List.length_append,six,two] at len
  have width : body.length = 9446 := by omega
  have full : (body ++ data).length = 9452 := by rw [List.length_append,width,six]
  rw [List.take_of_length_le full.le] at eq
  have cut := congrArg (List.take 9452) eq
  simp only [List.take_take,Nat.min_eq_left (show 9452 ≤ 9454 by decide),
    List.take_left' full] at cut
  rw [← DensePrefixRead.restrict_chunk xs (show 9446+6 ≤ 9452 by decide),← cut,
    chunk,← width,List.drop_left,List.take_of_length_le six.le]

def observed (hs : List DenseMix.Notice) (s : Session) : Prop :=
  let ds := (DenseQueryForecast.replies hs).take 4
  ds[1]?.getD [] = List.ofFn s.batchSeed ∧ ds[2]?.getD [] = List.ofFn s.foldSeed ∧
    ds[3]?.getD [] = s.opening.outside

variable {st ev : List NC4.Sparse.Byte} {js : List Job} {j : Job} {rows : List DenseMixTrace.Row}

theorem observed_of_plan (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) {hs : List DenseMix.Notice}
    (seen : DenseQueryForecast.replies hs = DenseQuerySender.full js) :
    observed hs s := by
  obtain ⟨_,_,_,a,b,c⟩ := DenseQuerySender.slots h plan
  have small : (DenseQuerySender.full js).length ≤ 4 := by
    rw [DenseQuerySender.full,List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  simp only [observed,seen,List.take_of_length_le small,a,b,c,Option.getD_some,and_self]

theorem selected_data (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (src : Source) (f : DenseMix.Frame) (seen : observed f.history s)
    (agree : DenseVisitReceipt.Matches
      (DenseMixChoice.choose (select jobs v e ref src (physical (jobs 6))) f) jobs v e tape) :
    received s (physical (jobs 6)) [] = s.opening.data := by
  let hs := f.history
  let msg := DenseQuerySender.body (src (DenseQuerySender.earlier hs))
    ((DenseQuerySender.reports hs).take 4)
  let body := (msg.take 138 ++ ref) ++ chunk msg 330 9116
  have size : ref.length ≤ 192 := by
    rw [← (DenseGkr.checked_prefix (DenseWhir.from_prefix h.front)).1,List.length_take]
    exact Nat.min_le_left _ _
  have short : body.length ≤ 9446 := by
    simp only [body,chunk,List.length_append,List.length_take]
    omega
  let ds := (DenseQueryForecast.replies hs).take 4
  let val := DenseQuerySender.send (physical (jobs 6)) (DenseQuerySender.earlier hs) ds
  have six : val.length = 6 := DenseQuerySender.six ..
  let result : DenseDriver.Result := {state := f.cursor,reason := .fuel}
  let tail := [DenseDispatch.low (DenseWorkerOffer.nonce result),
    DenseDispatch.high (DenseWorkerOffer.nonce result)]
  have copy : ((body ++ val.take 6).take 9452 ++ tail).take 9454 = tape.take 9454 :=
    agree.2.2.2
  rw [List.take_of_length_le six.le] at copy
  have eq : val = received s (physical (jobs 6)) [] := by
    obtain ⟨a,b,c⟩ := seen
    simp only [val,ds,hs,DenseQuerySender.send,a,b,c,received,physical]
  rw [← eq,(DensePrefixQuery.before h).2.2.1]
  exact recover_six (tail := tail) short six rfl (DensePrefixQuery.checked h).1 copy

/-- Pointwise on every table. A matching physical offer with the three
actual public digest occurrences has no exceptional reply, whether or
not it was read earlier. No successful-worker law or prior body
agreement is assumed. -/
theorem physical_table (r : Receipt) (jobs : Masks.Jobs) (src : Source)
    (q : Policy m) (n : Nat) (t : Blocks.Table m)
    (seen : observed (DenseMix.run q n DenseMix.boot (oracle t)).value.history r.session)
    (agree : DenseVisitReceipt.Matches (DenseMixChoice.submit q
      (select jobs r.view r.external r.reference src (physical (jobs 6))) n (oracle t)).value
      jobs r.view r.external r.words) :
    let z := select jobs r.view r.external r.reference src (physical (jobs 6))
    let a := DenseMixChoice.submit q z n
    values (a (oracle t)).value = ∅ ∧ t ∉ losses m a := by
  intro z a
  have sent := selected_data r.verified jobs src
    (DenseMix.run q n DenseMix.boot (oracle t)).value seen agree
  have empty := DenseQuerySender.empty r.verified jobs (DenseQuerySender.zero r.verified jobs sent)
  have no : values (a (oracle t)).value = ∅ := (DenseVisitReceipt.project agree).2.trans empty
  refine ⟨no,?_⟩
  intro mem
  have root := (cancels_iff t a).mp (receipt_root mem)
  rw [DenseVisitFresh.success,no] at root
  simp at root

/-- A concrete first-correction exclusion. Merely observing the three
selected digest occurrences suffices here. If the submitter changed
the wire, alignment is tested by the classifier, not postulated. -/
theorem physical_exclusion (r : Receipt) (jobs : Masks.Jobs) (src : Source)
    (q : Policy m) (n : Nat) (pick : out t = some r)
    (seen : observed (DenseMix.run q n DenseMix.boot (oracle t)).value.history r.session) :
    let a := DenseMixChoice.submit q
      (select jobs r.view r.external r.reference src (physical (jobs 6))) n
    t ∉ bucket jobs a out .sample := by
  intro a ht
  have code := (mem_filter.mp ht).2
  rw [pick,Option.map_some,Option.some.injEq,label] at code
  have agree : aligned jobs a t r := by
    by_contra miss
    rw [ite_eq_right miss] at code
    split_ifs at code
  exact (physical_table r jobs src q n t seen agree.1).2 (sample_sub jobs a out ht)

/-- Only the three priority-ordered events are possible for the physical
route. This adapter requires neither a guessed prefix nor any match on
the submitter's reference, prior GKR body or tape suffix. -/
theorem recorded (r : Receipt) (jobs : Masks.Jobs) (src : Source) (base : Policy m)
    (plan : DenseWorkers.inputs r.fold.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fuel : rows.length ≤ n)
    (fit : DenseMixTrace.posted (DenseQuerySender.route base (packet jobs r.view r.external r.reference src
      (physical (jobs 6)))) js rows DenseMix.boot)
    (pick : out t = some r) (clear : DenseKeptTransfer.clears r.session jobs)
    (p : Call Offer) :
    t ∈ bucket jobs p out .chain ∨ t ∈ bucket jobs p out .cap ∨ t ∈ bucket jobs p out .auth := by
  have cases3 : chaining jobs r ∨ differentCap jobs r ∨ authentication jobs r :=
    DenseQuerySender.recorded_physical r.verified plan cut fuel jobs src base fit clear
  by_cases bad : chaining jobs r
  · exact .inl (member pick clear (by rw [label,ite_eq_left bad]))
  by_cases cap : differentCap jobs r
  · exact .inr (.inl (member pick clear (by rw [label,ite_eq_right bad,ite_eq_left cap])))
  have auth := (cases3.resolve_left bad).resolve_left cap
  exact .inr (.inr (member pick clear (by rw [label,ite_eq_right bad,ite_eq_right cap,ite_eq_left auth])))

/-- Independent sender at the actual chosen nonce. The old cached
case implies a prior full nonwork exposure or an earlier winner. -/
theorem chosen (r : Receipt) (jobs : Masks.Jobs) (src : Source) (b : Sender) (q : Policy m)
    (plan : DenseWorkers.inputs r.fold.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fuel : rows.length ≤ n)
    (fit : DenseMixTrace.posted q js rows DenseMix.boot)
    (prev : (src (past q n)).Read r.words)
    (sent : received r.session b (past q n) = r.session.opening.data) :
    let z := select jobs r.view r.external r.reference src b
    let a := DenseMixChoice.submit q z n
    let t := DenseDomain.restrict m concrete
    aligned jobs a t r ∧
    DenseVisitChain.root (a (oracle t)).value = DenseCharges.chosen j ∧
    (t ∈ residual m a → prior (rows.flatMap DenseMixTrace.nonwork) (DenseCharges.chosen j) ∨
      DenseCharges.chosen j ∈ (js.take 4).map DenseCharges.chosen) := by
  intro z a t
  have pre := (DenseQuerySender.controller r.verified plan cut fit fuel jobs src b prev sent).2.1
  have agree := DenseMixReceipt.align r.verified plan cut fit fuel pre
  have same : a (oracle t) = a concrete :=
    DenseVisitReceipt.retained (DenseMixChoice.checked q z n) concrete
  refine ⟨⟨?_,DenseVisitReceipt.concrete_chain r.verified m⟩,?_,?_⟩
  · rw [same]
    exact agree.1
  · rw [same]
    exact agree.2
  · exact DenseMixReceipt.cached r.verified plan cut fit fuel pre

/-- A concrete independent sender needs only the GKR handoff and
three public action-frame comparisons. In particular the offer is
reconstructed at the launch, not copied from the submitted tape. -/
theorem action_receipt (r : Receipt) (jobs : Masks.Jobs) (src : Source) (b : Sender)
    (q : Policy m) (out : Output m)
    (plan : DenseWorkers.inputs r.fold.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fuel : rows.length ≤ n)
    (fit : DenseMixTrace.posted q js rows DenseMix.boot)
    {k : Nat} (lt : k < rows.length)
    (launch : DenseQueryForecast.Launch q js j (DenseQuerySender.atTime q k))
    (head : (src (past q k)).gkr = r.words.take 9294)
    (quad : r.session.f.s.c.actions.take 29 = DenseQuerySender.earlierFrame 52 18
      ((DenseQuerySender.full js)[1]?.getD []) (src (past q k)).quadratic)
    (cap : r.session.next.s.c.actions.take 139 = DenseQuerySender.earlierFrame 54 128
      ((DenseQuerySender.full js)[2]?.getD []) (src (past q k)).cap)
    (val : DenseQuerySender.emitAction b (DenseQuerySender.atTime q k).history =
      r.session.opening.v.c.actions.take 17)
    (pick : out (DenseDomain.restrict m concrete) = some r)
    (clear : DenseKeptTransfer.clears r.session jobs) :
    let t := DenseDomain.restrict m concrete
    let a := DenseMixChoice.submit q (select jobs r.view r.external r.reference src b) n
    DenseVisitChain.root (a (oracle t)).value = DenseCharges.chosen j ∧
      t ∉ bucket jobs a out .unmatched ∧
      (chaining jobs r ∨ differentCap jobs r ∨ authentication jobs r ∨
        (t ∈ bucket jobs a out .sample ∧ cancels t (a (oracle t)).value)) := by
  intro t a
  have prev := DenseQuerySender.from_actions r.verified plan (src (past q k)) head quad cap
  have sent : received r.session b (past q k) = r.session.opening.data :=
    (DenseQuerySender.action_match r.verified plan b launch.2.2.2.1).mp val
  have frozen := DenseQuerySender.frozen cut fit fuel lt (k := k) launch
  rw [frozen] at prev sent
  obtain ⟨agree,root,_⟩ := chosen r jobs src b q plan cut fuel fit prev sent
  exact ⟨root,matched pick clear agree⟩

/- First exposures inside the mixed caller. Enumerate possible
(address, six-word target) pairs from ALL continuations of a prefix.
The defining filter makes no test of a correction or verifier outcome.
It suffices to consider fully cached chains for this particular bill. -/
def before (q : Policy m) (i : Nat) := DenseMix.run q i DenseMix.boot

theorem first {q : Policy m} {H : Oracle} {k : Words}
    (old : k ∈ keys (before q n H).log) :
    ∃ i < n, k ∉ keys (before q i H).log ∧ k ∈ keys (before q (i+1) H).log := by
  induction n with
  | zero =>
    simp [before,DenseMix.run,DenseJournal.fixed,keys,DenseEightLog.keep] at old
  | succ n ih =>
    by_cases seen : k ∈ keys (before q n H).log
    · obtain ⟨i,lt,h⟩ := ih seen
      exact ⟨i,by omega,h⟩
    · exact ⟨n,Nat.lt_succ_self _,seen,old⟩

abbrev Pair := Words × List Nat

def candidates (q : Policy m) (p : Call Offer) (i : Nat)
    (x : DenseJournal.Entry DenseMix.Frame) : Finset Pair :=
  (univ.filter fun t : Blocks.Table m =>
    let H := oracle t
    let k := DenseVisitFresh.key p H
    before q i H = x ∧ k ∉ keys x.log ∧ k ∈ keys (before q (i+1) H).log ∧
      DenseWorkerReturn.already p H).biUnion fun t =>
    (values (p (oracle t)).value).image fun ys => (DenseVisitFresh.key p (oracle t),ys)

theorem eligible {q : Policy m} {i : Nat} {x : DenseJournal.Entry DenseMix.Frame}
    {z : Pair} (hz : z ∈ candidates q p i x) :
    z.1.length = 8 ∧ z.1 ∉ keys x.log := by
  obtain ⟨t,ht,mem⟩ := mem_biUnion.mp hz
  obtain ⟨ys,_,rfl⟩ := mem_image.mp mem
  refine ⟨?_,(mem_filter.mp ht).2.2.1⟩
  change (DenseVisitFresh.key p (oracle t)).length = 8
  rw [DenseVisitFresh.key]
  exact DenseVisitChain.key_size _ _ 30

def found (q : Policy m) (p : Call Offer) (i : Nat) (H : Oracle) :=
  ∃ z ∈ candidates q p i (before q i H), DenseSixCells.value H z.1 = z.2

theorem first_position (q : Policy m) (p : Call Offer) (i : Nat) :
    (univ.filter fun t : Blocks.Table m => found q p i (oracle t)).card * 2^192 ≤
      ∑ t : Blocks.Table m, (candidates q p i (before q i (oracle t))).card := by
  apply DenseVisitSplit.partition (m := m) (before q i) (fun x => (candidates q p i x).card)
    (found q p i)
  intro H
  let T := DenseJournal.tables m (before q i) H
  let B := candidates q p i (before q i H)
  let A := fun z : Pair =>
    T.filter fun t => DenseSixCells.value (oracle t) z.1 ∈ ({z.2} : Finset (List Nat))
  have sub : (T.filter fun t => found q p i (oracle t)) ⊆ B.biUnion A := by
    intro t ht
    obtain ⟨mem,z,hz,val⟩ := mem_filter.mp ht
    have eq : before q i (oracle t) = before q i H := (mem_filter.mp mem).2
    rw [eq] at hz
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem,mem_singleton.mpr val⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have cost (z : Pair) (hz : z ∈ B) : (A z).card * 2^192 ≤ T.card := by
    obtain ⟨len,fresh⟩ := eligible (q := q) (p := p) (i := i) (x := before q i H) hz
    have ok : Checked m (before q i) := DenseMix.checked q i DenseMix.boot
    have le := DenseSixCells.multiple ok H (k := z.1) (by omega) {z.2}
    rw [DenseEightKeys.new_key len fresh,show (2^32 : Nat)^6 = 2^192 by decide,
      card_singleton,Nat.one_mul] at le
    exact le
  refine (sum_le_sum (s := B) cost).trans ?_
  rw [sum_const,smul_eq_mul]

def cacheBill (q : Policy m) (p : Call Offer) (n : Nat) :=
  ∑ i ∈ range n, ∑ t : Blocks.Table m, (candidates q p i (before q i (oracle t))).card

/-- A derived alternative to carrying the entire cached residual.
No forecasting, independence, or per-table choice premise. -/
theorem mixed_cache (q : Policy m) (b : DenseMixChoice.Select) (n : Nat) :
    let a := DenseMixChoice.submit q b n
    (residual m a).card * 2^192 ≤ cacheBill q a n := by
  intro a
  let B := fun i => univ.filter fun t : Blocks.Table m => found q a i (oracle t)
  have sub : residual m a ⊆ (range n).biUnion B := by
    intro t ht
    obtain ⟨mem,full,old⟩ := mem_filter.mp ht
    let H := oracle t
    let k := DenseVisitFresh.key a H
    have hit : DenseVisitFresh.success a H := DenseVisitReceipt.loss (mem_filter.mp mem).2
    rw [DenseVisitFresh.success] at hit
    have old' : k ∈ keys (before q n H).log := old
    obtain ⟨i,lt,absent,new⟩ := first old'
    refine mem_biUnion.mpr ⟨i,mem_range.mpr lt,mem_filter.mpr ⟨mem_univ _,
      (k,DenseSixCells.value H k),?_,rfl⟩⟩
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl,absent,new,full⟩,
      mem_image.mpr ⟨_,hit,rfl⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => first_position q a i

/- Aggregate the disjoint receipt population. Only uncached, actually
matched submissions incur the fresh-sampling and return bound. -/
def otherCount (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) :=
  (bucket jobs p out .chain).card + (bucket jobs p out .cap).card +
  (bucket jobs p out .auth).card + (bucket jobs p out .unmatched).card

def cold (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) :=
  bucket jobs p out .sample \ residual m p

def warm (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) :=
  bucket jobs p out .sample ∩ residual m p

theorem exact_split (jobs : Masks.Jobs) (p : Call Offer) (out : Output m) :
    (event jobs out).card =
      otherCount jobs p out + ((cold jobs p out).card + (warm jobs p out).card) := by
  rw [partition jobs p out,cold,warm,card_sdiff_add_card_inter,otherCount]

theorem cold_price (ok : Checked m p) (jobs : Masks.Jobs) (out : Output m) :
    (cold jobs p out).card * 2^224 ≤
      (729 * 2^32 + 465) * Fintype.card (Blocks.Table m) + 31 * volume m p := by
  have sub : cold jobs p out ⊆ losses m p \ residual m p := by
    intro t ht
    obtain ⟨sel,miss⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨sample_sub jobs p out sel,miss⟩
  have split : (losses m p \ residual m p).card + (residual m p).card = (losses m p).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have le := price ok
  rw [← split,Nat.add_mul] at le
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (Nat.le_of_add_le_add_right le)

/-- The total reach is the sum of distinct eight-word addresses on
every mixed prefix, with the full prior log used for the cache test. -/
def freshBill (jobs : Masks.Jobs) (q : Policy m) (b : DenseMixChoice.Select)
    (n : Nat) (out : Output m) :=
  if (cold jobs (DenseMixChoice.submit q b n) out).Nonempty then
    (729 * 2^32 + 465) * Fintype.card (Blocks.Table m) + 31 * DenseMixVolume.reach q n
  else 0

def bill (jobs : Masks.Jobs) (q : Policy m) (b : DenseMixChoice.Select)
    (n : Nat) (out : Output m) :=
  let a := DenseMixChoice.submit q b n
  otherCount jobs a out * 2^224 + (freshBill jobs q b n out +
    min ((warm jobs a out).card * 2^224) (cacheBill q a n * 2^32))

theorem population (jobs : Masks.Jobs) (q : Policy m) (b : DenseMixChoice.Select)
    (n : Nat) (out : Output m) :
    (event jobs out).card * 2^224 ≤ bill jobs q b n out := by
  let a := DenseMixChoice.submit q b n
  rw [exact_split jobs a out,Nat.add_mul,Nat.add_mul,bill]
  refine Nat.add_le_add (le_refl _) (Nat.add_le_add ?_ ?_)
  · rw [freshBill]
    split
    · have le := cold_price (DenseMixChoice.checked q b n) jobs out
      simpa only [a,volume,addresses,DenseMixChoice.projection,DenseMixVolume.reach] using le
    · rename_i empty
      change ¬ (cold jobs a out).Nonempty at empty
      rw [not_nonempty_iff_eq_empty.mp empty,card_empty,Nat.zero_mul]
  · apply le_min (le_refl _)
    have sub : warm jobs a out ⊆ residual m a := inter_subset_right
    refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
    rw [show 224 = 192 + 32 by rfl,pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (mixed_cache q b n)

/-- Explicit bound with no term on the right depending on the size or
nonemptiness of the sampled event. For purely recorded physical output
the sharper exact result below removes even the sampler allowance. -/
theorem numerical (jobs : Masks.Jobs) (q : Policy m) (b : DenseMixChoice.Select)
    (n : Nat) (out : Output m) :
    let a := DenseMixChoice.submit q b n
    (event jobs out).card * 2^224 ≤ otherCount jobs a out * 2^224 +
      ((729 * 2^32 + 465) * Fintype.card (Blocks.Table m) +
        31 * DenseMixVolume.reach q n + cacheBill q a n * 2^32) := by
  intro a
  refine (population jobs q b n out).trans ?_
  rw [bill]
  refine Nat.add_le_add (le_refl _) (Nat.add_le_add ?_ (min_le_right ..))
  rw [freshBill]
  split
  · exact le_refl _
  · exact Nat.zero_le _

theorem visit_population (jobs : Masks.Jobs) (a : DenseVisit.Policy m)
    (n : Nat) (choose : Log → Offer) (out : Output m) :
    let q := DenseVisitSelect.submit a n choose
    (event jobs out).card * 2^224 ≤ otherCount jobs q out * 2^224 +
      ((729 * 2^32 + 465) * Fintype.card (Blocks.Table m) + 31 * volume m q +
        (∑ t : Blocks.Table m, DenseVisitTotal.bill a (envelope a n choose) (oracle t) n) *
          2^32) := by
  intro q
  rw [partition jobs q out,Nat.add_mul,otherCount]
  refine Nat.add_le_add (le_refl _) ?_
  exact (Nat.mul_le_mul_right _ (card_le_card (sample_sub jobs q out))).trans
    (independent a n choose)

/-- Recorded physical mode. Every table still contributes to the
denominator. No independent sampler, unmatched or cache term survives. -/
def recordedOutput (jobs : Masks.Jobs) (src : Source) (base : Policy m)
    (n : Nat) (out : Output m) (t : Blocks.Table m) : Option Receipt :=
  (out t).bind fun r =>
    if ∃ st ev js rows j, DenseWorkers.inputs r.fold.s st ev = some js ∧
        DenseMixCut.Fifth js rows j ∧ rows.length ≤ n ∧ DenseMixTrace.posted
          (DenseQuerySender.route base (packet jobs r.view r.external r.reference src (physical (jobs 6))))
          js rows DenseMix.boot then some r else none

theorem recorded_exact (jobs : Masks.Jobs) (src : Source) (base : Policy m)
    (n : Nat) (out : Output m) (p : Call Offer) :
    let y := recordedOutput jobs src base n out
    (event jobs y).card = (bucket jobs p y .chain).card +
      (bucket jobs p y .cap).card + (bucket jobs p y .auth).card := by
  intro y
  have tags (t : Blocks.Table m) (ht : t ∈ event jobs y) :
      t ∈ bucket jobs p y .chain ∨ t ∈ bucket jobs p y .cap ∨ t ∈ bucket jobs p y .auth := by
    obtain ⟨r,pick,clear⟩ := (mem_filter.mp ht).2
    have data := pick
    rw [show y = recordedOutput jobs src base n out from rfl,recordedOutput] at data
    obtain ⟨z,_,yes⟩ := Option.bind_eq_some_iff.mp data
    split at yes
    · rename_i fit
      cases Option.some.inj yes
      obtain ⟨st,ev,js,rows,j,plan,cut,fuel,posted⟩ := fit
      exact recorded _ jobs src base plan cut fuel posted pick clear p
    · contradiction
  have none (l : Label) (hc : Label.chain ≠ l) (hd : Label.cap ≠ l) (ha : Label.auth ≠ l) :
      bucket jobs p y l = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases tags t (mem_filter.mp ht).1 with c | d | a
    · exact disjoint_left.mp (separate jobs p y hc) c ht
    · exact disjoint_left.mp (separate jobs p y hd) d ht
    · exact disjoint_left.mp (separate jobs p y ha) a ht
  rw [partition jobs p y,none .unmatched (by decide) (by decide) (by decide),
    none .sample (by decide) (by decide) (by decide),card_empty,Nat.add_zero]

/-- Retain every excluded clearing receipt in the full population. -/
theorem recorded_remainder (jobs : Masks.Jobs) (src : Source) (base : Policy m)
    (n : Nat) (out : Output m) (p : Call Offer) :
    let y := recordedOutput jobs src base n out
    (event jobs out).card = (event jobs out \ event jobs y).card +
      ((bucket jobs p y .chain).card + (bucket jobs p y .cap).card +
        (bucket jobs p y .auth).card) := by
  intro y
  have sub : event jobs y ⊆ event jobs out := by
    intro t ht
    obtain ⟨r,pick,clear⟩ := (mem_filter.mp ht).2
    rw [show y = recordedOutput jobs src base n out from rfl,recordedOutput] at pick
    obtain ⟨z,eq,yes⟩ := Option.bind_eq_some_iff.mp pick
    split at yes
    · cases Option.some.inj yes
      exact mem_filter.mpr ⟨mem_univ _,_,eq,clear⟩
    · contradiction
  have eq : (event jobs y).card = _ := recorded_exact jobs src base n out p
  rw [← eq,card_sdiff_add_card_eq_card sub]

open DenseMixSchedule (mass actual excess)
variable {ι : Type} [Fintype ι]

/-- One external schedule fixes one policy, selector and fuel cap.
The selection of a receipt can still depend on the whole table.
Schedule excess is transferred once for the complete event. -/
theorem weighted (jobs : ι → Masks.Jobs) (q : ι → Policy m) (b : ι → DenseMixChoice.Select)
    (n : ι → Nat) (out : ι → Output m) (w : ι → Nat)
    (joint : ι → Blocks.Table m → Nat) :
    actual joint (fun i => event (jobs i) (out i)) * 2^224 ≤
      (∑ i, w i * bill (jobs i) (q i) (b i) (n i) (out i)) + excess w joint * 2^224 := by
  have le := Nat.mul_le_mul_right (2^224) (DenseMixSchedule.transfer w joint
    (fun i => event (jobs i) (out i)))
  rw [Nat.add_mul,DenseMixSchedule.cost,sum_mul] at le
  refine le.trans (Nat.add_le_add_right (sum_le_sum ?_) _)
  intro i _
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (population (jobs i) (q i) (b i) (n i) (out i))

theorem units (jobs : ι → Masks.Jobs) (q : ι → Policy m) (b : ι → DenseMixChoice.Select)
    (n : ι → Nat) (out : ι → Output m) (w : ι → Nat)
    (joint : ι → Blocks.Table m → Nat) {u : Nat}
    (same : (∑ i, ∑ t, joint i t) = mass w m)
    (room : (∑ i, w i * bill (jobs i) (q i) (b i) (n i) (out i)) +
      excess w joint * 2^224 ≤ u * mass w m * 2^15) :
    actual joint (fun i => event (jobs i) (out i)) * 2^209 ≤ u * (∑ i, ∑ t, joint i t) := by
  rw [same]
  exact DenseMixVolume.convert209 ((weighted jobs q b n out w joint).trans room)

#print axioms cancels
#print axioms cancels_iff
#print axioms receipt_root
#print axioms pool
#print axioms keys_append
#print axioms single_key
#print axioms pool_eq
#print axioms chain_size
#print axioms pool_size
#print axioms enters
#print axioms entrySet
#print axioms local_price
#print axioms position
#print axioms rewind
#print axioms cover
#print axioms triangular
#print axioms entries
#print axioms price
#print axioms envelope
#print axioms cached_price
#print axioms independent
#print axioms data_zero
#print axioms emitted
#print axioms empty_prefix
#print axioms generated
#print axioms Receipt
#print axioms message
#print axioms chaining
#print axioms differentCap
#print axioms authentication
#print axioms aligned
#print axioms Label
#print axioms label
#print axioms Output
#print axioms event
#print axioms bucket
#print axioms separate
#print axioms partition
#print axioms member
#print axioms sample_sub
#print axioms matched
#print axioms recover_six
#print axioms observed
#print axioms observed_of_plan
#print axioms selected_data
#print axioms physical_table
#print axioms physical_exclusion
#print axioms recorded
#print axioms chosen
#print axioms action_receipt
#print axioms before
#print axioms first
#print axioms Pair
#print axioms candidates
#print axioms eligible
#print axioms found
#print axioms first_position
#print axioms cacheBill
#print axioms mixed_cache
#print axioms otherCount
#print axioms cold
#print axioms warm
#print axioms exact_split
#print axioms cold_price
#print axioms freshBill
#print axioms bill
#print axioms population
#print axioms numerical
#print axioms visit_population
#print axioms recordedOutput
#print axioms recorded_exact
#print axioms recorded_remainder
#print axioms weighted
#print axioms units

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstPopulation
