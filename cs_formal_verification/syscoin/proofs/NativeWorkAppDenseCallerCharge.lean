import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseJoint
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseWorkers
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDenseDriver
import NativeWorkAppDenseControl
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseRank
import NativeWorkAppDenseDrawClock
import NativeWorkAppDenseDrawSlices
import NativeWorkAppDenseDrawPlan
import NativeWorkAppDenseMixTrace
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDenseCharges
import NativeWorkAppDenseDrawWeave
import NativeWorkAppDenseDrawWire
import NativeWorkAppDenseDrawOrder
import NativeWorkAppDenseJobClock
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseMix
import NativeWorkAppDenseCaller
import NativeWorkAppDenseSegment
import NativeWorkAppDenseJournal
import NativeWorkAppDenseExposure
import NativeWorkAppDenseDomain
import NativeWorkAppDenseLinks
import NativeWorkAppDenseBill
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkFirstCoverage
import NativeWorkFirstAdmission

/-!
FF09 v33. Caller charges at ec21aff096a03a3007c80e4b23cf21c2da876e21.

The registered causal program ends at the sixth launch. The worker and
timed-draw files reach further. We keep the two sources separate, compare
their distinct cells, and keep both logs. Neither a successful file decode
nor inclusion of cells establishes ordered execution.

Source constraints used here are the deterministic worker loop and
finalizer in transcript/src/pow.rs and the full reread in
transcript/src/blake2s.rs. Only the low word is exposed at probe time.
An audit limit on packets cannot impose a relative progress bound.
The preset first mismatch at tick 7829 is retained.

The last section uses one common finite table, including aborts. The
joint comparison is a bound in the restricted work-gate experiment.
It gives no fixed-hash or general QROM conclusion.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCallerCharge

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job State)
open DenseDispatch (Oracle Input key input concrete)
open DenseDriver (Exposure)
open DenseMix (Frame)
open DenseJournal (Call Checked nextCall)
open DenseExposure (Cell seen slots)
open DenseCausalSchedule (Source initialLog suffix laneCounts)
open DenseLaneBounds (Slice Log Within Modeled Measured joint priority)
open DensePhysicalStream (selectOps)
open DenseParallelFifth (bill)
open DenseWinners (winner)
open DenseDrawOrder (Advances)
open DenseRegisteredPrior (Capture)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseQueryCall.run
attribute [local irreducible] DenseMixing.mix DenseProposal.produce DenseContest.search
attribute [local irreducible] DenseJournal.search DenseNextCommit.run Fintype.card

/-! ## A key-only counter and exact incremental charges -/

/-- This fold never compares answer functions. The first argument to
fee is the proposed addition, the second is the existing ledger. -/
def insertRead (s : Finset Cell) : Exposure → Finset Cell
  | .partialWord k _ => insert (k,0) s
  | .full k _ => s ∪ (Finset.univ : Finset (Fin 8)).image (fun i => (k,i))

def inventory (xs : Log) := xs.foldl insertRead ∅

def fee (xs old : Log) := (inventory xs \ inventory old).card

def withinWords (xs old : Log) (allowance : Nat) : Bool :=
  decide (fee xs old ≤ allowance)

/-- An integer certificate at the native 256-bit denominator.
The argument additional counts tables outside the already priced union.
Used only with the separate preflight check (entries ≤ 2916).
A certified upper bound for this count is sufficient. -/
def fits209 (entries additional population : Nat) : Bool :=
  decide (additional * 2^256 ≤ (2^47 - (1485 * entries + 2)) * population)

noncomputable section

theorem fold_inventory (xs : Log) (s : Finset Cell) :
    xs.foldl insertRead s = s ∪ seen xs := by
  induction xs generalizing s with
  | nil => rw [List.foldl_nil,DenseExposure.empty,Finset.union_empty]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,DenseExposure.cons,← Finset.union_assoc]
    have h : insertRead s x = s ∪ slots x := by
      cases x with
      | full => rfl
      | partialWord k w =>
        ext z
        simp only [insertRead,slots,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
        exact or_comm
    rw [h]

theorem inventory_eq (xs : Log) : inventory xs = seen xs := by
  rw [inventory,fold_inventory,Finset.empty_union]

theorem fee_eq (xs ys : Log) : fee xs ys = (seen xs \ seen ys).card := by
  rw [fee,inventory_eq,inventory_eq]

theorem within_iff (xs ys : Log) (n : Nat) :
    withinWords xs ys n = true ↔ (seen xs \ seen ys).card ≤ n := by
  rw [withinWords,decide_eq_true_eq,fee_eq]

theorem common (A B : Finset Cell) :
    (A \ B).card + (A ∩ B).card = A.card := by
  have sub : A ∩ B ⊆ A := fun _ h => (Finset.mem_inter.mp h).1
  have eq : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have h := Finset.card_sdiff_of_subset sub
  rw [eq] at h
  have le := Finset.card_le_card sub
  omega

theorem union_count {γ : Type} [DecidableEq γ] (A B : Finset γ) :
    (A ∪ B).card = A.card + (B \ A).card := by
  have sub : A ⊆ A ∪ B := Finset.subset_union_left
  have eq : (A ∪ B) \ A = B \ A := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  have h := Finset.card_sdiff_of_subset sub
  rw [eq] at h
  have le := Finset.card_le_card sub
  omega

theorem extend (xs ys : Log) : (seen (xs ++ ys)).card = (seen xs).card + fee ys xs := by
  rw [DenseExposure.append,union_count,fee_eq]

theorem add_fee (xs ys base : Log) :
    fee (xs ++ ys) base = fee xs base + fee ys (base ++ xs) := by
  have h := extend base (xs ++ ys)
  rw [← List.append_assoc,extend (base ++ xs),extend base xs] at h
  omega

theorem reduce_fee {xs ys : Log} (a : seen xs ⊆ seen ys) (old : Log) :
    fee xs old ≤ fee ys old := by
  rw [fee_eq,fee_eq]
  exact Finset.card_le_card (fun _ h =>
    Finset.mem_sdiff.mpr ⟨a (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)

theorem fee_le (xs ys : Log) : fee xs ys ≤ (seen xs).card := by
  rw [fee_eq]
  exact Finset.card_le_card (fun _ h => (Finset.mem_sdiff.mp h).1)

/-- Additional exposure over a baseline and an arbitrary number of later
calls. A repeated occurrence is retained even if it contributes zero. -/
def charges : Log → List Log → List Nat
  | _,[] => []
  | prior,x :: xs => fee x prior :: charges (prior ++ x) xs

theorem conservation (bills : List Log) (prior : Log) :
    (charges prior bills).length = bills.length ∧
    (charges prior bills).sum = fee bills.flatten prior := by
  induction bills generalizing prior with
  | nil => simp [charges,fee_eq,DenseExposure.empty]
  | cons x xs ih =>
    rw [charges,List.length_cons,List.length_cons,List.sum_cons,List.flatten_cons,add_fee,
      (ih (prior ++ x)).1,(ih (prior ++ x)).2]
    exact ⟨rfl,rfl⟩

/-! ## Which fifth-job differences can survive in a whole caller? -/

section
variable {H : Oracle} {c : Input} {w : Nat} {ns ms : List Nat} {es fs : Log}

theorem word_zero (a : Slice H c w ns es) {x : Cell} (h : x ∈ seen es) :
    x.1.length = 10 ∧ x.2 = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := DenseLaneBounds.row_out a.account h
  simp [key]

theorem no_root (a : Slice H c w ns es) (b : Slice H c w ms fs)
    {x : Cell} (d : x ∈ seen es \ seen fs) : x.1 ≠ key c w := by
  obtain ⟨h,no⟩ := Finset.mem_sdiff.mp d
  intro eq
  apply no
  rcases b.best.best_ok with last | ⟨_,hit,_⟩
  · subst w
    have le : Within ns ms := by
      unfold Within
      rw [DenseLaneBounds.exhausted a (by decide : 0 < 2),
          DenseLaneBounds.exhausted a (by decide : 1 < 2),
          DenseLaneBounds.exhausted b (by decide : 0 < 2),
          DenseLaneBounds.exhausted b (by decide : 1 < 2)]
      exact ⟨le_rfl,le_rfl⟩
    exact DenseLaneBounds.sub_of_counts a.wide a.account b.account le h
  · have coord : x = (key c w,0) := Prod.ext eq (word_zero a h).2
    rw [coord]
    exact Finset.mem_biUnion.mpr ⟨.partialWord (key c w) (H (key c w) 0),
      List.mem_toFinset.mpr hit,Finset.mem_singleton.mpr rfl⟩

/-- Inspect a symbolic list of keys. No evaluation of a link path is
needed to recover the width of a cell in its tail. -/
theorem rooted_keys (H : Oracle) (k : Words) (ks : List Words) (xs : Log)
    (order : xs = .full k (H k) :: ks.map (fun r => .full r (H r)))
    (width : ∀ r ∈ ks, r.length = 8) :
    seen [.full k (H k)] ⊆ seen xs ∧
    ∀ x ∈ seen xs, x.1 = k ∨ x.1.length = 8 := by
  subst xs
  have full (x : Cell) (r : Words) (hr : x ∈ slots (.full r (H r))) : x.1 = r := by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hr
    rfl
  rw [DenseExposure.cons,DenseExposure.empty,Finset.union_empty,DenseExposure.cons]
  refine ⟨Finset.subset_union_left,?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with root | child
  · exact Or.inl (full x k root)
  · obtain ⟨y,mem,atY⟩ := Finset.mem_biUnion.mp child
    obtain ⟨r,link,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact Or.inr ((congrArg List.length (full x r atY)).trans (width r link))

theorem suffix_pass (H : Oracle) (k : Words)
    (pass : HashRead.passes (H k 0) 21 = true) :
    suffix H k = .full k (H k) ::
      (DenseLinks.links H k 31).map (fun r => .full r (H r)) := by
  unfold suffix
  rewrite [ite_eq_left pass]
  exact DenseLinks.itinerary H k 31

theorem suffix_cells (H : Oracle) (k : Words) :
    seen [.full k (H k)] ⊆ seen (suffix H k) ∧
    ∀ x ∈ seen (suffix H k), x.1 = k ∨ x.1.length = 8 := by
  by_cases pass : HashRead.passes (H k 0) 21 = true
  · exact rooted_keys H k (DenseLinks.links H k 31) (suffix H k)
      (suffix_pass H k pass) (DenseLinks.widths H k 31).2
  · have stop : suffix H k = [.full k (H k)] := by
      unfold suffix
      exact ite_eq_right pass
    exact rooted_keys H k [] (suffix H k) stop (by simp)

theorem suffix_key (H : Oracle) (k : Words) {x : Cell} (hx : x ∈ seen (suffix H k)) :
    x.1 = k ∨ x.1.length = 8 := by
  exact (suffix_cells H k).2 x hx

theorem untouched (a : Slice H c w ns es) (b : Slice H c w ms fs) :
    Disjoint (seen es \ seen fs) (seen (suffix H (key c w))) := by
  apply Finset.disjoint_left.mpr
  intro x d hx
  rcases suffix_key H (key c w) hx with eq | eight
  · exact no_root a b d eq
  · have ten := (word_zero a (Finset.mem_sdiff.mp d).1).1
    omega

def billed (H : Oracle) (c : Input) (w : Nat) (head probes : Log) :=
  head ++ (probes ++ suffix H (key c w))

/-- right is allowed to depend on the other caller's entire public
history. It need not agree with the later reads on the left. -/
theorem remaining (a : Slice H c w ns es) (b : Slice H c w ms fs)
    (head right : Log) :
    seen (billed H c w head es) \ seen (billed H c w head fs ++ right) =
      (seen es \ seen fs) \ seen (head ++ right) := by
  ext x
  have sep : x ∈ seen es \ seen fs → x ∈ seen (suffix H (key c w)) → False :=
    fun hx hy => Finset.disjoint_left.mp (untouched a b) hx hy
  simp only [billed,DenseExposure.append,Finset.mem_sdiff,Finset.mem_union] at sep ⊢
  tauto

theorem exact_charge (a : Slice H c w ns es) (b : Slice H c w ms fs)
    (head left right : Log) :
    let x := billed H c w head es
    let y := billed H c w head fs
    fee (x ++ left) (y ++ right) =
      (DenseLaneBounds.excess ns ms - ((seen es \ seen fs) ∩ seen (head ++ right)).card) +
        fee left ((y ++ right) ++ x) := by
  intro x y
  have step : fee x (y ++ right) =
      DenseLaneBounds.excess ns ms - ((seen es \ seen fs) ∩ seen (head ++ right)).card := by
    have h := common (seen es \ seen fs) (seen (head ++ right))
    rw [DenseLaneBounds.raw_difference a b] at h
    unfold x y
    rw [fee_eq,remaining a b]
    omega
  rw [add_fee,step]

theorem eight_unchanged (a : Slice H c w ns es) (b : Slice H c w ms fs)
    (head : Log) {x : Cell} (width : x.1.length = 8) :
    x ∈ seen (billed H c w head es) ↔ x ∈ seen (billed H c w head fs) := by
  have noA : x ∉ seen es := by
    intro h
    have ten := (word_zero a h).1
    omega
  have noB : x ∉ seen fs := by
    intro h
    have ten := (word_zero b h).1
    omega
  simp only [billed,DenseExposure.append,Finset.mem_union,noA,noB]

end

/-! ## Complete worker and draw files -/

def workers (js : List Job) (os : List Observation) : Log :=
  os.flatMap (DenseControl.bill js)

def draws (ks : List Words) : Log := ks.map (fun k => .full k (concrete k))

def stream (js : List Job) (rows : List DenseMixTrace.Row) : Log :=
  rows.flatMap (DenseMixTrace.bill js)

theorem weave_regular (a xs ys zs : Log) (ih : seen xs = seen ys ∪ seen zs) :
    seen (a ++ xs) = seen ys ∪ seen (a ++ zs) := by
  rw [DenseExposure.append a xs,ih,DenseExposure.append a zs,
    ← Finset.union_assoc,Finset.union_comm (seen a) (seen ys),Finset.union_assoc]

theorem weave_worker (a xs ys zs : Log) (ih : seen xs = seen ys ∪ seen zs) :
    seen (a ++ xs) = seen (a ++ ys) ∪ seen zs := by
  rw [DenseExposure.append a xs,ih,DenseExposure.append a ys,Finset.union_assoc]

theorem weave (js : List Job) (rows : List DenseMixTrace.Row) :
    seen (stream js rows) =
      seen (workers js (rows.flatMap DenseMixTrace.events)) ∪
        seen (rows.flatMap DenseMixTrace.nonwork) := by
  unfold stream workers
  induction rows with
  | nil => simp only [List.flatMap_nil,DenseExposure.empty,Finset.union_empty]
  | cons r rows ih =>
    cases r with
    | regular k =>
      simp only [List.flatMap_cons,DenseMixTrace.bill,DenseMixTrace.events,
        DenseMixTrace.nonwork,List.nil_append]
      exact weave_regular [.full k (concrete k)] _ _ _ ih
    | worker o =>
      simp only [List.flatMap_cons,DenseMixTrace.bill,DenseMixTrace.events,
        DenseMixTrace.nonwork,List.nil_append,List.singleton_append]
      exact weave_worker (DenseControl.bill js o) _ _ _ ih

theorem draw_cells (ks : List Words) :
    seen (draws ks) = ks.toFinset ×ˢ (Finset.univ : Finset (Fin 8)) := by
  ext ⟨k,i⟩
  simp only [draws,seen,Finset.mem_biUnion,List.mem_toFinset,List.mem_map,
    Finset.mem_product,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨_,⟨a,mem,rfl⟩,hit⟩
    obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hit
    have same : a = k := (Prod.mk.inj eq).1
    rwa [← same]
  · intro mem
    exact ⟨_,⟨k,mem,rfl⟩,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem draw_count (ks : List Words) : (seen (draws ks)).card = ks.toFinset.card * 8 := by
  rw [draw_cells,Finset.card_product,Finset.card_univ,Fintype.card_fin]

theorem draw_bound (ks : List Words) : (seen (draws ks)).card ≤ ks.length * 8 := by
  rw [draw_count]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

theorem draw_split (ks ts : List Words) :
    draws (ks ++ ts) = draws ks ++ draws ts := by
  rewrite [draws,List.map_append]
  rfl

theorem independent_fee {xs ys : Log} (dis : Disjoint (seen xs) (seen ys)) (prior : Log) :
    fee (xs ++ ys) prior = fee xs prior + fee ys prior := by
  have h : seen ys \ seen (prior ++ xs) = seen ys \ seen prior := by
    ext x
    have sep : x ∈ seen xs → x ∈ seen ys → False := fun hx hy => Finset.disjoint_left.mp dis hx hy
    simp only [DenseExposure.append,Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [add_fee,fee_eq ys,h,fee_eq ys]

section
variable {a : Capture} {u : DenseWhir.Fold} {s : DenseReceived.Session}
variable {js : List Job} {os : List Observation} {stop : State} {j : Job}
variable {ds : Advances} {ws : Words}

theorem recorded_clock (h : DenseRegisteredPrior.Checked a u s js os stop) :
    DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) os.length =
      some (DenseJobClock.stamps 0 js) := by
  have num := DenseJobClock.numbered h.steps
  obtain ⟨st,_,sid,_,_⟩ := DenseWorkers.closed h.done
  change List.range 0 ++ (DenseDrawClock.events 0 os).map Prod.fst =
    List.range (DenseJobClock.index stop) at num
  simp only [List.range_zero,List.nil_append,DenseJobClock.index,st,sid] at num
  change (DenseDrawClock.events 0 os).map Prod.fst = List.range 72 at num
  simp [DenseDrawClock.summary,DenseDrawClock.checked,num,
    (DenseJobClock.complete h.steps h.done).2]

/-- The fields are consequences of the two readers. The worker term
counts all issues, the draw term includes the complete 77-entry list. -/
structure LedgerFacts (js : List Job) (os : List Observation) (stop : State)
    (ds : Advances) (rows : List DenseMixTrace.Row) : Prop where
  order : rows.flatMap DenseMixTrace.events = os
  timing : DenseDrawOrder.stamp 0 rows = ds
  length : ds.length = 77
  workerSize : (seen (workers js os)).card ≤ stop.issued + 252
  exactSize : (seen (stream js rows)).card =
    (DenseCharges.partialKeys (workers js os)).card +
      (js.map DenseCharges.chosen).toFinset.card * 7 +
      (ds.map Prod.snd).toFinset.card * 8
  bounded : (seen (stream js rows)).card ≤ stop.issued + 868
  separate : ∀ prior, fee (stream js rows) prior =
    fee (workers js os) prior + fee (draws (ds.map Prod.snd)) prior
  domain : ∀ m, seen (stream js rows) ⊆ DenseDomain.domain m

theorem separated_sum (xs ys zs : Log) (split : seen xs = seen ys ∪ seen zs)
    (apart : Disjoint (seen ys) (seen zs)) (prior : Log) :
    fee xs prior = fee ys prior + fee zs prior := by
  have eq := split.trans (DenseExposure.append ys zs).symm
  rw [fee_eq xs,eq,← fee_eq (ys ++ zs)]
  exact independent_fee apart prior

theorem recorded (h : DenseRegisteredPrior.Checked a u s js os stop)
    (file : DenseJobClock.check u a.tape a.st a.ev ws = some (js,ds)) :
    ∃! rows, LedgerFacts js os stop ds rows := by
  obtain ⟨_,demand,clock⟩ := DensePhysicalStream.plan_of_check file
  obtain ⟨length,sizes,_⟩ := DenseDrawWire.decoded (DenseDrawWire.accepted demand).1
  obtain ⟨rows,⟨ev,timing⟩,uniq⟩ :=
    DenseDrawWeave.uniqueStream (ds := ds) (recorded_clock h) clock
  refine ⟨rows,?_,fun r other => uniq r ⟨other.order,other.timing⟩⟩
  let wk := workers js os
  let ks := ds.map Prod.snd
  have tape : seen (stream js rows) = seen wk ∪ seen (draws ks) := by
    rw [weave,ev,← DenseDrawOrder.ledger 0 rows,timing]
    unfold ks
    rewrite [draws,List.map_map]
    rfl
  have same : (DenseControl.expose js os concrete).reads = wk :=
    (DenseControl.recovery h.plan h.steps h.done).2.1
  have ten (x : Cell) (mem : x ∈ seen wk) : x.1.length = 10 := by
    rw [← same] at mem
    exact DenseDomain.bounded concrete (DenseControl.controls (js.map input) os) os.length x mem
  have eight (x : Cell) (mem : x ∈ seen (draws ks)) : x.1.length = 8 := by
    rw [draw_cells] at mem
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_product.mp mem).1)
    rw [← eq]
    exact (sizes p hp).2
  have dis : Disjoint (seen wk) (seen (draws ks)) := by
    apply Finset.disjoint_left.mpr
    intro x l r
    have lt := ten x l
    have rt := eight x r
    omega
  obtain ⟨_,_,_,sz,lim,_⟩ := DenseCharges.totals h.plan h.steps h.done
  rw [same] at sz lim
  have len : ks.length = 77 := by unfold ks; rw [List.length_map,length]
  refine ⟨ev,timing,length,lim,?_,?_,?_,?_⟩
  · rw [tape,Finset.card_union_of_disjoint dis,sz,draw_count]
  · rw [tape,Finset.card_union_of_disjoint dis]
    have small := draw_bound ks
    rw [len] at small
    exact (Nat.add_le_add lim small).trans_eq (Nat.add_assoc stop.issued 252 (77*8))
  · exact separated_sum (stream js rows) wk (draws ks) tape dis
  · intro m x mem
    rw [tape] at mem
    rcases Finset.mem_union.mp mem with left | right
    · exact DenseDomain.mem_iff.mpr (by rw [ten x left]; omega)
    · exact DenseDomain.mem_iff.mpr (by rw [eight x right]; omega)

theorem middle_cells (pre xs ys post whole : Log)
    (order : whole = pre ++ (xs ++ (ys ++ post))) : seen (xs ++ ys) ⊆ seen whole := by
  subst whole
  rw [DenseExposure.append xs ys,DenseExposure.append pre,
    DenseExposure.append xs (ys ++ post),DenseExposure.append ys post]
  intro x hx
  rcases Finset.mem_union.mp hx with l | r
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl l)))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inr (Finset.mem_union.mpr (.inl r)))))

/-- Import the parser's literal layout before substituting its scan,
ticket bounds and digest. The projecting function here is arbitrary. -/
theorem import_rows (read : Observation → Log)
    (all pre ops post : List Observation) (beginRow joined digest : Observation)
    (verify : Log)
    (order : all = pre ++ beginRow :: (ops ++ joined :: digest :: post))
    (startNil : read beginRow = []) (endNil : read joined = [])
    (paid : read digest = verify) :
    seen (ops.flatMap read ++ verify) ⊆ seen (all.flatMap read) := by
  refine middle_cells (pre.flatMap read) (ops.flatMap read) verify (post.flatMap read)
    (all.flatMap read) ?_
  rw [order,List.flatMap_append,List.flatMap_cons,startNil,List.nil_append,
    List.flatMap_append,List.flatMap_cons,endNil,List.nil_append,List.flatMap_cons,paid]

/-- The physical fifth probes and the complete verification word
vector occur in the all-jobs bill. No scheduling comparison is used. -/
theorem fifth_in (h : DenseRegisteredPrior.Checked a u s js os stop)
    (data : Measured js os j) :
    let k := key (input j) (winner j)
    seen (bill js (selectOps js 4 j os) ++ [.full k (concrete k)]) ⊆
      seen (workers js os) := by
  intro k
  have past : 4 < stop.sid := by rw [(DenseWorkers.closed h.done).2.2.1]; decide
  obtain ⟨layout,_⟩ := DensePhysicalStream.interval h.steps data.pos past
  obtain ⟨tail,eq⟩ := layout
  have dig : DenseControl.bill js (.digest (2*4) j.digest) = [.full k (concrete k)] := by
    rewrite [DenseControl.bill,show 2*4/2 = 4 by rfl,data.pos]
    rfl
  exact import_rows (DenseControl.bill js) os (os.take (DensePhysicalStream.base js 4))
    (DenseParallelFifth.rows (selectOps js 4 j os)) (.event (2*4+1) :: tail)
    (.start 4) (.event (2*4)) (.digest (2*4) j.digest)
    [.full k (concrete k)] eq rfl rfl dig

theorem first_children {p : DenseLinks.Plan} {i : Nat} {k : Words}
    (pos : p[i]? = some (k,31)) (start : DenseDrawSlices.cursor p i = 0) :
    ∃ rest, DenseLinks.children concrete p = DenseLinks.links concrete k 31 ++ rest := by
  induction p generalizing i with
  | nil => simp at pos
  | cons a tail ih =>
    change ∃ rest, DenseLinks.links concrete a.1 a.2 ++ DenseLinks.children concrete tail =
      DenseLinks.links concrete k 31 ++ rest
    cases i with
    | zero =>
      have eq : a = (k,31) := Option.some.inj pos
      subst a
      exact ⟨_,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at pos
      have sum : a.2 + DenseDrawSlices.cursor tail i = 0 := by
        rw [DenseDrawSlices.cursor,List.take_succ_cons,List.map_cons,List.sum_cons] at start
        exact start
      have nil : DenseLinks.links concrete a.1 a.2 = [] := by
        apply List.length_eq_zero_iff.mp
        rw [(DenseLinks.widths ..).1]
        omega
      rw [nil,List.nil_append]
      exact ih pos (by omega)

theorem window_length (front mid back : List Words)
    (keys : ds.map Prod.snd = front ++ (mid ++ back))
    (total : ds.length = 77) (f : front.length = 24) (d : mid.length = 31) :
    back.length = 22 := by
  have size := congrArg List.length keys
  rw [List.length_map,total,List.length_append,f,List.length_append,d] at size
  omega

theorem draw_pass (k : Words) (pass : HashRead.passes (concrete k 0) 21 = true) :
    suffix concrete k = .full k (concrete k) :: draws (DenseLinks.links concrete k 31) := by
  unfold draws
  exact suffix_pass concrete k pass

/-- Exactly 31 of the 77 *positions* are inside the modeled continuation.
There is no claim that these positions have distinct addresses. -/
theorem draw_window (h : DenseRegisteredPrior.Checked a u s js os stop)
    (file : DenseJobClock.check u a.tape a.st a.ev ws = some (js,ds))
    (data : Measured js os j) :
    let k := key (input j) (winner j)
    ∃ front back : List Words, front.length = 24 ∧ back.length = 22 ∧
      ds.map Prod.snd = front ++ (DenseLinks.links concrete k 31 ++ back) ∧
      suffix concrete k = .full k (concrete k) :: draws (DenseLinks.links concrete k 31) := by
  intro k
  obtain ⟨job,_,_,phys,request,_⟩ :=
    DenseParallelFifth.received h.verified h.plan h.steps h.done
  have same : job = j := Option.some.inj (phys.pos.symm.trans data.pos)
  subst job
  obtain ⟨rd,keys⟩ := DenseDrawWire.accepted (DensePhysicalStream.plan_of_check file).2.1
  obtain ⟨front,p,inputs,len,pos,zero⟩ :=
    DenseFifthDelivery.scheduled_keys (DenseFrameSlot.fifth h.verified)
  obtain ⟨back,rest⟩ := first_children pos zero
  rewrite [inputs,rest,← request] at keys
  have pass : HashRead.passes (concrete k 0) 21 = true := by
    rw [← data.bits]
    exact phys.auth.2.2.2
  have backLen := window_length front (DenseLinks.links concrete k 31) back keys
    (DenseDrawWire.decoded rd).1 len (DenseLinks.widths concrete k 31).1
  exact ⟨front,back,len,backLen,keys,draw_pass k pass⟩

theorem erase_window (ks front mid back : List Words) (prior : Log)
    (keys : ks = front ++ (mid ++ back)) (sub : seen (draws mid) ⊆ seen prior) :
    fee (draws ks) prior = fee (draws (front ++ back)) prior := by
  rw [keys,draw_split front (mid ++ back),draw_split mid back,draw_split front back,
    fee_eq,fee_eq,DenseExposure.append,DenseExposure.append,DenseExposure.append]
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  simp only [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨l | (m | r),off⟩
    · exact ⟨Or.inl l,off⟩
    · exact False.elim (off (sub m))
    · exact ⟨Or.inr r,off⟩
  · rintro ⟨l | r,off⟩
    · exact ⟨Or.inl l,off⟩
    · exact ⟨Or.inr (Or.inr r),off⟩

theorem draw_remainder {front back : List Words} {k : Words} {prior : Log}
    (keys : ds.map Prod.snd = front ++ (DenseLinks.links concrete k 31 ++ back))
    (sub : seen (draws (DenseLinks.links concrete k 31)) ⊆ seen prior) :
    fee (draws (ds.map Prod.snd)) prior = fee (draws (front ++ back)) prior := by
  exact erase_window (ds.map Prod.snd) front (DenseLinks.links concrete k 31)
    back prior keys sub

/-- A known sublog gives credit even when the enclosing order differs.
Use this with the all-worker log and its actual fifth sublog. -/
theorem credit {part whole prior : Log} (inside : seen part ⊆ seen whole) :
    fee whole prior + (seen part).card ≤ (seen whole).card + fee part prior := by
  have le : (seen part ∩ seen prior).card ≤ (seen whole ∩ seen prior).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨inside l,r⟩
  rw [fee_eq,fee_eq]
  have hp := common (seen part) (seen prior)
  have hw := common (seen whole) (seen prior)
  omega

theorem verification_credit (head es fs root tail : Log) (part : seen root ⊆ seen tail) :
    fee (es ++ root) (head ++ (fs ++ tail)) ≤ fee es fs := by
  rw [fee_eq,fee_eq,DenseExposure.append es root,DenseExposure.append head,
    DenseExposure.append fs tail]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp mem with l | r
  · exact Finset.mem_sdiff.mpr ⟨l,fun h =>
      off (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl h))))⟩
  · exact False.elim (off (Finset.mem_union.mpr
      (.inr (Finset.mem_union.mpr (.inr (part r))))))

/-- Only differences in the probes can remain from this job.
The verification vector is present on both sides. -/
theorem paid_job {c : Input} {w : Nat} (head es fs : Log) :
    fee (es ++ [.full (key c w) (concrete (key c w))]) (billed concrete c w head fs)
      ≤ fee es fs := by
  exact verification_credit head es fs [.full (key c w) (concrete (key c w))]
    (suffix concrete (key c w)) (suffix_cells concrete (key c w)).1

theorem billed_tail (head probes tail reads : Log) (root : Exposure)
    (eq : tail = root :: reads) : seen reads ⊆ seen (head ++ (probes ++ tail)) := by
  subst tail
  rw [DenseExposure.append head,DenseExposure.append probes,DenseExposure.cons]
  intro x hx
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inr hx)))))

/-- Keep the arithmetic independent of the implementation of the
worker scan, the ticket selectors, and the 31-link continuation. -/
theorem file_arithmetic (total work draw size words cost issued paid extra : Nat)
    (split : total = work + draw) (worker : work + words ≤ size + paid)
    (support : words = cost) (refund : paid ≤ extra) (width : draw ≤ 46 * 8)
    (limit : size ≤ issued + 252) :
    total + cost ≤ issued + 620 + extra := by
  omega

theorem file_estimate (xs wk prior raw root fs : Log) (other : List Words)
    (cost issued : Nat)
    (split : fee xs prior = fee wk prior + fee (draws other) prior)
    (inside : seen (raw ++ root) ⊆ seen wk)
    (support : (seen (raw ++ root)).card = cost)
    (refund : fee (raw ++ root) prior ≤ fee raw fs)
    (len : other.length = 46) (limit : (seen wk).card ≤ issued + 252) :
    fee xs prior + cost ≤ issued + 620 + fee raw fs := by
  have width := (fee_le (draws other) prior).trans (draw_bound other)
  rw [len] at width
  exact file_arithmetic (fee xs prior) (fee wk prior) (fee (draws other) prior)
    (seen wk).card (seen (raw ++ root)).card cost issued (fee (raw ++ root) prior)
    (fee raw fs) split (credit (prior := prior) inside) support refund width limit

/-- Compare all checked worker and advance rows with the registered
through-sixth-launch caller. A continuation or another attempt may
already have paid some of the remainder. -/
theorem file_charge {rows : List DenseMixTrace.Row} {ns : List Nat} {fs : Log}
    (h : DenseRegisteredPrior.Checked a u s js os stop)
    (file : DenseJobClock.check u a.tape a.st a.ev ws = some (js,ds))
    (data : Measured js os j) (facts : LedgerFacts js os stop ds rows)
    (model : Slice concrete (input j) (winner j) ns fs) (head : Log) :
    let prior := billed concrete (input j) (winner j) head fs
    let raw := bill js (selectOps js 4 j os)
    let total := fee (stream js rows) prior
    (∃ other : List Words, other.length = 46 ∧
       total = fee (workers js os) prior + fee (draws other) prior) ∧
    total + DenseBill.cost j.lengths (winner j) ≤ stop.issued + 620 + fee raw fs ∧
    fee raw fs = DenseLaneBounds.excess j.lengths ns ∧
    ∀ later, fee (stream js rows ++ later) prior =
      total + fee later (prior ++ stream js rows) := by
  intro prior raw total
  obtain ⟨front,back,len1,len2,keys,suf⟩ := draw_window h file data
  let k := key (input j) (winner j)
  have sub : seen (draws (DenseLinks.links concrete k 31)) ⊆ seen prior :=
    billed_tail head fs (suffix concrete k) (draws (DenseLinks.links concrete k 31))
      (.full k (concrete k)) suf
  have sum : total = fee (workers js os) prior + fee (draws (front ++ back)) prior :=
    (facts.separate prior).trans (congrArg (fun n => fee (workers js os) prior + n)
      (draw_remainder (k := k) keys sub))
  have len : (front ++ back).length = 46 := by rw [List.length_append,len1,len2]
  have bound := file_estimate (stream js rows) (workers js os) prior raw
    [.full k (concrete k)] fs (front ++ back) (DenseBill.cost j.lengths (winner j))
    stop.issued sum (fifth_in h data) (DenseBill.support data.slice.account data.slice.best)
    (paid_job (c := input j) (w := winner j) head raw fs) len facts.workerSize
  exact ⟨⟨front ++ back,len,sum⟩,bound,
    (fee_eq raw fs).trans (DenseLaneBounds.raw_difference data.slice model),
    fun later => add_fee (stream js rows) later prior⟩

end

/-! ## The saved comparison, with no schedule-equality premise -/

namespace Dense67a

open DenseLaneBounds.Dense67a (fieldsOK fields_iff firstDecision)

theorem cap_transfer (xs old prior raw fs : Log) (cost issued n : Nat)
    (order : old = prior) (wc : cost = 2026385)
    (delta : fee raw fs = 1048576 - n)
    (le : fee xs prior + cost ≤ issued + 620 + fee raw fs) :
    fee xs old + 2026385 ≤ issued + 620 + (1048576 - n) := by
  rw [order,← wc,← delta]
  exact le

theorem measured_cap (debit issued n : Nat)
    (diff : 1048576 - n = 0 ∨ 1048576 - n = 65536)
    (le : debit + 2026385 ≤ issued + 620 + (1048576 - n)) (total : issued = 13628421) :
    debit ≤ 11668192 ∧ (1048576 ≤ n → debit ≤ 11602656) := by
  omega

theorem stream_weight {m : Nat} {q : Call Frame} (H : Oracle) (xs : Log)
    (good : Checked m q) (domain : seen xs ⊆ DenseDomain.domain m) :
    DenseJournal.weight m (q H) =
      (DenseJoint.tables m H (seen ((q H).log ++ xs))).card *
        (2^32)^(fee xs (q H).log) := by
  rw [← DenseJournal.free good,DenseLaneBounds.by_cells good,DenseExposure.append,fee_eq]
  exact DenseLaneBounds.split_mass m H (good.bound H) domain

theorem complete {a : Capture} {u : DenseWhir.Fold}
    {js : List Job} {os : List Observation} {stop : State} {j : Job}
    {jobs : Masks.Jobs} {pol : DenseContest.Policy} {base : View}
    {ws : Words} {ds : Advances} {m : Nat}
    (space : 192 ≤ m+10) (ok : a.inspect = some (u,js,os,stop))
    (file : DenseJobClock.check u a.tape a.st a.ev ws = some (js,ds))
    (link : a.sourceOK jobs pol base = true)
    (pos : js[4]? = some j) (fields : fieldsOK j = true) :
    ∃ rows, LedgerFacts js os stop ds rows ∧
      (∀ b, DenseCausalSchedule.verdict (priority 0) m b js os = false) ∧
      (DensePhysicalStream.base js 4 = 7828 → ∀ l old,
        os[7829]? = some (.work (.poll 4 1 l old)) →
        firstDecision ∈ DensePhysicalStream.decisions (DensePhysicalStream.boot js) os ∧
        DenseParallelFifth.turn none firstDecision.menu = .worker (.poll 0) ∧
        DensePhysicalStream.agrees (fun _ _ => none) firstDecision = false) ∧
      ∀ S : Source,
        let q := DenseCausalSchedule.run S m jobs base a.e
        let through := (q concrete).log
        let debit := fee (stream js rows) through
        let n := DenseLaneBounds.atLane (laneCounts S m jobs base a.e) 0
        Checked m q ∧
        debit + 2026385 ≤ stop.issued + 620 + (1048576 - n) ∧
        (stop.issued = 13628421 → debit ≤ 11668192 ∧ (1048576 ≤ n → debit ≤ 11602656)) ∧
        DenseJournal.weight m (q concrete) =
          (DenseJoint.tables m concrete (seen (through ++ stream js rows))).card *
            (2^32)^debit ∧
        (∀ later, fee (stream js rows ++ later) through =
          debit + fee later (through ++ stream js rows)) := by
  obtain ⟨s,k,h,data⟩ := DenseLaneBounds.inspected ok
  have id : k = j := Option.some.inj (data.pos.symm.trans pos)
  subst k
  obtain ⟨rows,facts,_⟩ := recorded h file
  obtain ⟨room,all⟩ := DenseLaneBounds.source space h link data
  have v := (fields_iff j).mp fields
  have past : 4 < stop.sid := by rw [(DenseWorkers.closed h.done).2.2.1]; decide
  refine ⟨rows,facts,DenseLaneBounds.Dense67a.rejected data v m,
    fun start _ _ row => DenseLaneBounds.Dense67a.conflict h.steps past data start row,?_⟩
  intro S q through debit n
  have good : Checked m q := DenseCausalSchedule.checked S m jobs base a.e room
  obtain ⟨fs,model,order⟩ := (all S).1
  let head := initialLog jobs base a.e concrete
  change through = billed concrete (input j) (winner j) head fs at order
  have wc : DenseBill.cost j.lengths (winner j) = 2026385 := by
    have win := (DenseLaneBounds.Dense67a.measured_results data v).2.2.2
    rewrite [DenseBill.cost,v.counts,win]
    decide +kernel
  obtain ⟨_,_,_,_,d,_,bound,_⟩ := DenseLaneBounds.Dense67a.deviations data v model
  change (seen (bill js (selectOps js 4 j os)) \ seen fs).card = 1048576 - n at d
  have diff : 1048576 - n = 0 ∨ 1048576 - n = 65536 := by
    rw [← d]
    exact bound
  let raw := bill js (selectOps js 4 j os)
  have le := cap_transfer (stream js rows) through
    (billed concrete (input j) (winner j) head fs) raw fs (DenseBill.cost j.lengths (winner j))
    stop.issued n order wc ((fee_eq raw fs).trans d)
    (file_charge h file data facts model head).2.1
  exact ⟨good,le,measured_cap debit stop.issued n diff le,
    stream_weight concrete (stream js rows) good (facts.domain m),
    fun later => add_fee (stream js rows) later through⟩

end Dense67a

/-! ## History-dependent continuations and interruptions -/

/-- An optional later mixed call is parametric in the returned public
frame. Fuel is the caller's own instruction count. Zero leaves the
registered log unchanged. -/
def continueWith (q : Call Frame) {m : Nat} (p : DenseMix.Policy m) (n : Nat) :=
  nextCall q (DenseMix.run p n)

section
variable {m : Nat} {q r : Call Frame}

theorem continue_checked (good : Checked m q) (p : DenseMix.Policy m) (n : Nat) :
    Checked m (continueWith q p n) :=
  DenseJournal.compose good (DenseMix.checked p n)

theorem driver_one (c : DenseDriver.Cursor) (ctl : DenseDriver.Controller) (H : Oracle) :
    (DenseDriver.run H ctl 1 c []).reads.length ≤ 1 := by
  rw [DenseDriver.run]
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  · rename_i node _
    change (node.see H ++ ([] : Log)).length ≤ 1
    rw [List.append_nil]
    cases node <;> simp [DenseDriver.Node.see]

theorem step_length (s : Frame) (cmd : DenseMix.Instruction m) (H : Oracle) :
    (DenseMix.advance s cmd H).log.length ≤ 1 := by
  cases cmd with
  | stop => exact Nat.zero_le _
  | regular => exact le_rfl
  | worker a =>
    change ((DenseDriver.run H (fun _ => some a) 1 s.cursor []).reads ++
      ([] : Log)).length ≤ 1
    rw [List.append_nil]
    exact driver_one ..

theorem mix_length (p : DenseMix.Policy m) (n : Nat) (s : Frame) (H : Oracle) :
    (DenseMix.run p n s H).log.length ≤ n := by
  induction n generalizing s with
  | zero => simp [DenseMix.run,DenseJournal.fixed]
  | succ n ih =>
    rw [DenseMix.run]
    split
    · rw [nextCall]
      change ((DenseMix.advance s (p s.history) H).log ++
        (DenseMix.run p n (DenseMix.advance s (p s.history) H).value H).log).length ≤ _
      rw [List.length_append]
      have a := step_length s (p s.history) H
      have b := ih (DenseMix.advance s (p s.history) H).value
      omega
    · exact Nat.zero_le _

theorem log_limit (xs : Log) : (seen xs).card ≤ xs.length * 8 := by
  induction xs with
  | nil => simp [DenseExposure.empty]
  | cons x xs ih =>
    have size : (slots x).card ≤ 8 := by
      cases x with
      | partialWord => simp [slots]
      | full k d =>
        rw [slots]
        refine Finset.card_image_le.trans_eq ?_
        rw [Finset.card_univ,Fintype.card_fin]
    rw [DenseExposure.cons,List.length_cons]
    have le := Finset.card_union_le (slots x) (seen xs)
    omega

theorem after_limit (p : DenseMix.Policy m) (n : Nat) (s : Frame) (H : Oracle) (prior : Log) :
    fee (DenseMix.run p n s H).log prior ≤ n * 8 :=
  (fee_le ..).trans ((log_limit _).trans (Nat.mul_le_mul_right 8 (mix_length p n s H)))

/-- Both later policies use their own public histories. The exact
exponent applies on every table, including no launch or either rejection. -/
theorem continued (a : Checked m q) (b : Checked m r)
    (p t : DenseMix.Policy m) (n k : Nat) (H : Oracle) :
    let x := continueWith q p n
    let y := continueWith r t k
    let z := joint x y
    let lhs := (x H).log
    let base := (r H).log
    let more := (DenseMix.run t k (r H).value H).log
    let extra := fee base lhs + fee more (lhs ++ base)
    Checked m z ∧
    (∑ e ∈ DenseJournal.paths m z, DenseJournal.weight m e) = Fintype.card (Blocks.Table m) ∧
    fee (y H).log lhs = extra ∧ extra ≤ fee base lhs + k * 8 ∧
    DenseJournal.weight m (x H) = DenseJournal.weight m (z H) * (2^32)^extra ∧
    ((r H).value.live = false → extra = fee base lhs) := by
  intro x y z lhs base more extra
  have cx : Checked m x := continue_checked a p n
  have cy : Checked m y := continue_checked b t k
  have cz : Checked m z := DenseLaneBounds.joint_checked cx cy
  have delta : fee (y H).log lhs = extra := add_fee base more lhs
  refine ⟨cz,DenseJournal.conservation cz,delta,
    Nat.add_le_add_left (after_limit t k _ H _) _,?_,?_⟩
  · rw [← delta,fee_eq]
    exact (DenseLaneBounds.joint_factor cx cy H).1
  · intro dead
    have nil : more = [] := DenseCausalSchedule.silent t k _ H dead
    unfold extra
    simp [nil,fee_eq,DenseExposure.empty]

theorem stopped (a : Checked m q) (p : DenseMix.Policy m) (n : Nat)
    (S : Source) (cut : DenseCausalSchedule.Halt) (H : Oracle) :
    let x := continueWith q p n
    let y := continueWith q (DenseCausalSchedule.cutPolicy S cut p) n
    Checked m y ∧ ∃ rest, (x H).log = (y H).log ++ rest ∧
      (seen (x H).log).card = (seen (y H).log).card + fee rest (y H).log := by
  intro x y
  obtain ⟨rest,eq⟩ := DenseCausalSchedule.cut_log S cut p n (q H).value H
  have logEq : (x H).log = (y H).log ++ rest := by
    change (q H).log ++ (DenseMix.run p n (q H).value H).log =
      ((q H).log ++ (DenseMix.run (DenseCausalSchedule.cutPolicy S cut p) n (q H).value H).log)
        ++ rest
    rw [eq,List.append_assoc]
  exact ⟨continue_checked a _ n,rest,logEq,by rw [logEq,extend]⟩

end

/-! ## Partial physical files

A successful chunk may end with pending probes or an incomplete job.
No completion, report count, comparison result or matched suffix is
needed. The unconsumed verification queue is explicit.
-/

theorem unfinished {js : List Job} {os : List Observation} {s u : State}
    (held : DenseWorkers.Holds js s)
    (ok : os.foldlM DenseWorkers.advance s = some u) :
    s.issued + ((workers js os).filterMap DenseCharges.shortKey).length = u.issued ∧
    DenseCharges.queue s =
      (workers js os).filterMap DenseCharges.longKey ++ DenseCharges.queue u := by
  induction os generalizing s with
  | nil =>
    have eq : s = u := Option.some.inj (show some s = some u from ok)
    subst s
    exact ⟨Nat.add_zero _,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,tail⟩ := ok
    obtain ⟨a,b⟩ := DenseCharges.step held h
    have step := DenseWorkers.advances h
    obtain ⟨c,d⟩ := ih (step.jobs js held) tail
    unfold workers at c d ⊢
    rw [List.flatMap_cons,List.filterMap_append,List.filterMap_append,List.length_append,a,
      ← Nat.add_assoc,← step.issued,c,b,d,List.append_assoc]
    exact ⟨rfl,rfl⟩

theorem read_bound (xs : Log) :
    (seen xs).card ≤ (xs.filterMap DenseCharges.shortKey).length +
      (xs.filterMap DenseCharges.longKey).length * 8 := by
  induction xs with
  | nil => simp [DenseExposure.empty]
  | cons x xs ih =>
    rw [DenseExposure.cons]
    refine (Finset.card_union_le ..).trans ?_
    cases x with
    | partialWord k w =>
      have one : (slots (.partialWord k w)).card = 1 := Finset.card_singleton _
      rw [one]
      simp only [List.filterMap_cons,DenseCharges.shortKey,DenseCharges.longKey,List.length_cons]
      omega
    | full k d =>
      have le : (slots (.full k d)).card ≤ 8 := by
        rw [slots]
        refine Finset.card_image_le.trans_eq ?_
        rw [Finset.card_univ,Fintype.card_fin]
      simp only [List.filterMap_cons,DenseCharges.shortKey,DenseCharges.longKey,List.length_cons]
      omega

theorem scan_bound {js : List Job} {os : List Observation} {stop : State}
    (ok : os.foldlM DenseWorkers.advance (DensePhysicalStream.boot js) = some stop)
    (prior : Log) :
    fee (workers js os) prior ≤ stop.issued +
      (js.length - (DenseCharges.queue stop).length) * 8 := by
  obtain ⟨num,keys⟩ := unfinished (js := js) (by rfl) ok
  change 0 + _ = _ at num
  rw [Nat.zero_add] at num
  change js.map DenseCharges.chosen = _ at keys
  have len := congrArg List.length keys
  rw [List.length_map,List.length_append] at len
  have size := (fee_le (workers js os) prior).trans (read_bound _)
  rw [num] at size
  omega

/-- Charge every ordinary read that was interleaved with this worker
prefix. Validity of the answers is not needed for a size bound. -/
theorem weave_bound {js : List Job} {rows : List DenseMixTrace.Row} {stop : State}
    (ok : (rows.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance
      (DensePhysicalStream.boot js) = some stop) (prior : Log) :
    fee (stream js rows) prior ≤ stop.issued +
      (js.length - (DenseCharges.queue stop).length) * 8 +
      (rows.flatMap DenseMixTrace.nonwork).length * 8 := by
  rw [fee_eq,weave,← DenseExposure.append,← fee_eq,add_fee]
  exact Nat.add_le_add (scan_bound ok prior) ((fee_le ..).trans (log_limit _))

theorem chunk_charge {arb : DensePhysicalPrefix.Arbiter} {js : List Job}
    {bs : List NC4.Sparse.Byte} {r : ObservationWire.Stream} {a : DensePhysicalStream.Audit}
    (trace : DensePhysicalStream.Trace arb js bs r a) (prior : Log) :
    ∃ os, ObservationWire.Reached bs os r ∧
      a.agreed = (DensePhysicalStream.decisions (DensePhysicalStream.boot js) os).all
        (DensePhysicalStream.agrees arb) ∧
      ((workers js os).filterMap DenseCharges.shortKey).length = a.worker.issued ∧
      js.map DenseCharges.chosen =
        (workers js os).filterMap DenseCharges.longKey ++ DenseCharges.queue a.worker ∧
      fee (workers js os) prior ≤ a.worker.issued +
        (js.length - (DenseCharges.queue a.worker).length) * 8 ∧
      ∀ later, fee (workers js os ++ later) prior =
        fee (workers js os) prior + fee later (prior ++ workers js os) := by
  obtain ⟨os,rows,ok,verdict,_⟩ := DensePhysicalStream.prefix_data trace
  obtain ⟨num,keys⟩ := unfinished (js := js) (by rfl) ok
  change 0 + _ = _ at num
  rw [Nat.zero_add] at num
  change js.map DenseCharges.chosen = _ at keys
  exact ⟨os,rows,verdict,num,keys,scan_bound ok prior,fun later => add_fee _ later _⟩

/-! ## One ledger for the entire preflight menu

The baseline below is the journal of the actual declared offer, which
ends at the join. The two fixed priority programs only compute a covering
set. The extra mixed program is fixed before H, runs on the registered
frame, and may stop. None of these calls resamples a table.
-/

namespace Admission

open DenseFirstCoverage (Recipe History anyClear anyMiss anyOther assigned
  listed dispatch_mem mem_unassigned)
open DenseFirstJoint (Population chance sample)
open DenseCausalSchedule.Budget (Registry compile)
open DenseLaneBounds (Increasing Possible)
open GuestPublication (Command)

variable {U A α β : Type} {m : Nat}

def collect (make : α → Call β) : List α → Call Unit
  | [] => DenseJournal.fixed ()
  | r :: rs => nextCall (make r) (fun _ => collect make rs)

theorem collected {make : α → Call β} (ok : ∀ r, Checked m (make r)) (rs : List α) :
    Checked m (collect make rs) := by
  induction rs with
  | nil => exact DenseJournal.constant _ _
  | cons r rs ih =>
    rw [collect]
    exact DenseJournal.compose (ok r) fun _ => ih

theorem flat (make : α → Call β) (rs : List α) (H : Oracle) :
    (collect make rs H).log = (rs.map fun r => (make r H).log).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rewrite [List.map_cons,List.flatten_cons,← ih]
    rfl

theorem included (make : α → Call β) {rs : List α} {r : α} (mem : r ∈ rs) (H : Oracle) :
    seen (make r H).log ⊆ seen (collect make rs H).log := by
  induction rs with
  | nil => cases mem
  | cons x xs ih =>
    change seen (make r H).log ⊆ seen ((make x H).log ++ (collect make xs H).log)
    rw [DenseExposure.append]
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      exact Finset.subset_union_left
    · exact fun _ hx => Finset.mem_union.mpr (.inr (ih tail hx))

def menu (book : DenseFirstCoverage.Plan U) := (DenseFirstCoverage.entries book).map Prod.snd

def offer (g : Registry) (m : Nat) (r : Recipe) :=
  (DenseFirstCoverage.execute (compile g) r).caller m

def registered (g : Registry) (m : Nat) (r : Recipe) :=
  DenseCausalSchedule.run (g.source r.fields.scheduler) m r.fields.jobs r.fields.base
    r.fields.extra

def cover (m : Nat) (r : Recipe) :=
  DenseLaneBounds.envelope m r.fields.jobs r.fields.base r.fields.extra

def expanded (g : Registry) (p : DenseMix.Policy m) (n : Nat) (r : Recipe) :=
  joint (cover m r) (continueWith (registered g m r) p n)

def base (g : Registry) (m : Nat) (book : DenseFirstCoverage.Plan U) := collect (offer g m) (menu book)

def outer (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U) :=
  collect (expanded g p n) (menu book)

/-- Expand projections at variables before instantiating a registered
run. In particular, the kernel never has to inspect a run for its log. -/
theorem joint_log (x : Call α) (y : Call β) (H : Oracle) :
    (joint x y H).log = (x H).log ++ (y H).log := rfl

theorem continue_log (q : Call Frame) (p : DenseMix.Policy m) (n : Nat) (H : Oracle) :
    (continueWith q p n H).log = (q H).log ++ (DenseMix.run p n (q H).value H).log := rfl

theorem joint_parts (x : Call α) (y : Call β) (H : Oracle) :
    seen (x H).log ⊆ seen (joint x y H).log ∧
    seen (y H).log ⊆ seen (joint x y H).log := by
  rw [joint_log,DenseExposure.append]
  exact ⟨Finset.subset_union_left,Finset.subset_union_right⟩

theorem expanded_parts (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (r : Recipe) (H : Oracle) :
    seen (cover m r H).log ⊆ seen (expanded g p n r H).log ∧
    seen (continueWith (registered g m r) p n H).log ⊆ seen (expanded g p n r H).log := by
  unfold expanded
  exact joint_parts (cover m r) (continueWith (registered g m r) p n) H

theorem expanded_log (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (r : Recipe) (H : Oracle) :
    (expanded g p n r H).log = (cover m r H).log ++
      ((registered g m r H).log ++ (DenseMix.run p n (registered g m r H).value H).log) := by
  unfold expanded
  rw [joint_log,continue_log]

theorem cover_log (m : Nat) (r : Recipe) (H : Oracle) :
    (cover m r H).log =
      (DenseCausalSchedule.run (priority 0) m r.fields.jobs r.fields.base r.fields.extra H).log ++
      (DenseCausalSchedule.run (priority 1) m r.fields.jobs r.fields.base r.fields.extra H).log := by
  unfold cover DenseLaneBounds.envelope
  exact joint_log _ _ H

theorem room (r : Recipe) (space : 192 ≤ m+10) :
    r.fields.base.tops.length + r.fields.extra.length + 128 ≤ m+10 := by
  rw [r.top,r.width]
  omega

theorem journals (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (space : 192 ≤ m+10) :
    Checked m (base g m book) ∧ Checked m (outer g p n book) := by
  constructor
  · unfold base
    apply collected
    intro r
    exact (DenseFirstChronology.publicSpec r.fields.jobs r.fields.base r.fields.extra
      (DenseCausalSchedule.selector (g.source r.fields.scheduler))
      (DenseFirstCoverage.execute (compile g) r).choose r.width (room r space)).1
  · unfold outer
    apply collected
    intro r
    exact DenseLaneBounds.joint_checked
      (DenseLaneBounds.all_paths (jobs := r.fields.jobs) (room r space)).1
      (continue_checked (DenseCausalSchedule.checked (g.source r.fields.scheduler) m
        r.fields.jobs r.fields.base r.fields.extra (room r space)) p n)

/-- The suffix is billed even though the later launch instruction itself
has no read. A stopped public run has an empty residual. -/
theorem offer_extension (g : Registry) (m : Nat) (r : Recipe) (H : Oracle) :
    let y := DenseBatchPosting.publicRun m r.fields.jobs r.fields.base r.fields.extra
      (DenseCausalSchedule.selector (g.source r.fields.scheduler)) H
    let old := (offer g m r H).log
    let add := (DenseFifthDelivery.resume m 31 y.value H).log
    let full := (registered g m r H).log
    old = y.log ∧ full = old ++ add ∧
    (seen full).card = (seen old).card + fee add old ∧
    (DenseFifthDelivery.joined y.value = false → full = old) := by
  intro y old add full
  have prefixEq : old = y.log :=
    DenseFirstChronology.publicLog m r.fields.jobs r.fields.base r.fields.extra
      (DenseCausalSchedule.selector (g.source r.fields.scheduler))
      (DenseFirstCoverage.execute (compile g) r).choose H
  have eq : full = old ++ add := by
    rw [prefixEq]
    exact DenseCausalSchedule.ledger (g.source r.fields.scheduler) m r.fields.jobs
      r.fields.base r.fields.extra H
  refine ⟨prefixEq,eq,by rw [eq,extend],?_⟩
  intro no
  have nil : add = [] := by
    unfold add
    simp [DenseFifthDelivery.resume,no,DenseJournal.fixed]
  rw [eq,nil,List.append_nil]

/-- Every occurrence is preserved, including zero-cost duplicates,
aborted attempts and failed fifth jobs. The exact factor is per joint
path, and the sum has the original denominator. -/
theorem ledger (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (space : 192 ≤ m+10) (H : Oracle) :
    let q := base g m book
    let y := outer g p n book
    let z := joint q y
    let bills := (menu book).map fun r => (expanded g p n r H).log
    let costs := charges (q H).log bills
    Checked m z ∧ costs.length = (DenseFirstCoverage.declared (compile g) book).length ∧
    costs.sum = (seen (y H).log \ seen (q H).log).card ∧
    (seen (z H).log).card = (seen (q H).log).card + costs.sum ∧
    DenseJournal.weight m (q H) = DenseJournal.weight m (z H) * (2^32)^costs.sum ∧
    (∑ x ∈ DenseJournal.paths m z, DenseJournal.weight m x) = Fintype.card (Blocks.Table m) := by
  intro q y z bills costs
  obtain ⟨a,b⟩ := journals g p n book space
  have good : Checked m z := DenseLaneBounds.joint_checked a b
  have len : costs.length = (DenseFirstCoverage.declared (compile g) book).length := by
    unfold costs
    rw [(conservation bills (q H).log).1]
    simp only [bills,menu,DenseFirstCoverage.declared,List.length_map]
  have eq : costs.sum = fee (y H).log (q H).log := by
    unfold costs y outer
    rw [(conservation bills (q H).log).2,flat]
  refine ⟨good,len,eq.trans (fee_eq ..),?_,?_,DenseJournal.conservation good⟩
  · unfold z
    rewrite [joint_log,eq]
    exact extend (q H).log (y H).log
  · rewrite [eq,fee_eq]
    exact (DenseLaneBounds.joint_factor a b H).1

/-- The integer threshold concerns *additional distinct words* on one
table. It is a different quantity from the number of tables below. -/
def overflow (limit : Nat) (cells : Finset Cell) := limit < cells.card

theorem monotone (limit : Nat) : Increasing (overflow limit) :=
  fun _ _ sub big => Nat.lt_of_lt_of_le big (Finset.card_le_card sub)

def spill (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (test : Finset Cell → Prop) :=
  DenseLaneBounds.bucket fun t : Blocks.Table m =>
    let H := DenseDomain.oracle t
    test (seen (outer g p n book H).log \ seen (base g m book H).log)

theorem counted (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (space : 192 ≤ m+10) (test : Finset Cell → Prop) :
    (spill g p n book test).card =
      DenseLaneBounds.price (joint (base g m book) (outer g p n book)) m
        (fun path => test (seen path.value.2.log \ seen path.value.1.log)) := by
  obtain ⟨a,b⟩ := journals g p n book space
  exact DenseLaneBounds.charge (DenseLaneBounds.joint_checked a b)
    (fun path => test (seen path.value.2.log \ seen path.value.1.log))

theorem subtract_mono {test : Finset Cell → Prop} (inc : Increasing test) (paid : Finset Cell) :
    Increasing (fun s => test (s \ paid)) := by
  intro x y sub h
  refine inc _ _ ?_ h
  intro c mem
  obtain ⟨l,r⟩ := Finset.mem_sdiff.mp mem
  exact Finset.mem_sdiff.mpr ⟨sub l,r⟩

/-- A complete launched physical segment does not need an arbiter
witness. The subtraction is relative to the entire registered menu. -/
theorem segment (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    {r : Recipe} (mem : r ∈ menu book) (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) {test : Finset Cell → Prop} (inc : Increasing test)
    (t : Blocks.Table m) :
    let H := DenseDomain.oracle t
    let paid := seen (base g m book H).log
    Possible r.fields.jobs r.fields.base r.fields.extra H (fun s => test (s \ paid)) →
      t ∈ spill g p n book test := by
  intro H paid hit
  have small := (expanded_parts g p n r H).1
  have large := included (expanded g p n) mem H
  refine DenseLaneBounds.mem_bucket.mpr ⟨Finset.mem_univ _,?_⟩
  exact subtract_mono inc paid _ _ (fun _ hx => large (small hx))
    (DenseLaneBounds.possible_bound r.top top space (subtract_mono inc paid) hit)

/-! ## Absolute bounds from the launch rules -/

theorem report_empty (m : Nat) (f : Frame) (H : Oracle) :
    (DenseMix.advance f (.worker .report : DenseMix.Instruction m) H).log = [] := by
  obtain ⟨⟨t,i,mode⟩,hs,os,other,live⟩ := f
  cases mode <;> rfl

theorem resume_length (m : Nat) (f : Frame) (H : Oracle) :
    (DenseFifthDelivery.resume m 31 f H).log.length ≤ 32 := by
  have finish (x : Frame) : (DenseFifthDelivery.finish m 31 x H).log.length ≤ 31 := by
    rw [DenseFifthDelivery.finish]
    split
    · let cmd := (DenseMix.Instruction.worker .report : DenseMix.Instruction m)
      change ((DenseMix.advance x cmd H).log ++
        (DenseMix.run (DenseFifthDelivery.draw m) 31 (DenseMix.advance x cmd H).value H).log).length
        ≤ 31
      rw [report_empty,List.nil_append]
      exact mix_length ..
    · exact Nat.zero_le _
  rw [DenseFifthDelivery.resume]
  split
  · let cmd := (DenseMix.Instruction.worker .digest : DenseMix.Instruction m)
    change ((DenseMix.advance f cmd H).log ++
      (DenseFifthDelivery.finish m 31 (DenseMix.advance f cmd H).value H).log).length ≤ 32
    rw [List.length_append]
    exact Nat.add_le_add (step_length f cmd H) (finish (DenseMix.advance f cmd H).value)
  · exact Nat.zero_le _

/-- Compare *any* recorded or hypothetical log to the actual declared
offer. No assumption that the later journal, or its order, matches it. -/
theorem to_offer (g : Registry) (m : Nat) (r : Recipe) (H : Oracle) (xs : Log) :
    let before := (offer g m r H).log
    let after := (registered g m r H).log
    fee xs before ≤ 256 + fee xs after ∧
    (DenseFifthDelivery.joined (DenseBatchPosting.publicRun m r.fields.jobs
      r.fields.base r.fields.extra (DenseCausalSchedule.selector
        (g.source r.fields.scheduler)) H).value = false → fee xs before = fee xs after) := by
  intro before after
  let y := DenseBatchPosting.publicRun m r.fields.jobs r.fields.base r.fields.extra
    (DenseCausalSchedule.selector (g.source r.fields.scheduler)) H
  let rest := (DenseFifthDelivery.resume m 31 y.value H).log
  have eq : after = before ++ rest := (offer_extension g m r H).2.1
  have size : fee rest before ≤ 256 :=
    (fee_le rest before).trans ((log_limit _).trans
      (Nat.mul_le_mul_right 8 (resume_length m y.value H)))
  have inc : seen xs ⊆ seen (rest ++ xs) := by
    rw [DenseExposure.append]
    exact Finset.subset_union_right
  constructor
  · rw [eq]
    exact (reduce_fee inc before).trans ((add_fee rest xs before).le.trans
      (Nat.add_le_add_right size _))
  · intro stop
    have same : after = before := (offer_extension g m r H).2.2.2 stop
    rw [same]

/-- Keep the induction on the public fuel symbolic. The fixed budget
is substituted only after this lemma has been checked. -/
theorem delivery_length (p : DenseMix.Policy m) (fuel : Nat) (H : Oracle) :
    (DenseFifthDelivery.run p fuel 31 H).log.length ≤ fuel + 32 := by
  unfold DenseFifthDelivery.run
  let x := DenseMix.run p fuel DenseMix.boot H
  change (x.log ++ (DenseFifthDelivery.resume m 31 x.value H).log).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (mix_length p fuel DenseMix.boot H) (resume_length m x.value H)

theorem header_difference (head xs ys : Log) (op : Exposure) :
    fee (head ++ (op :: xs)) (head ++ (op :: ys)) ≤ xs.length * 8 := by
  rw [fee_eq,DenseExposure.append head (op :: xs),DenseExposure.append head (op :: ys),
    DenseExposure.cons op xs,DenseExposure.cons op ys]
  refine Nat.le_trans (Finset.card_le_card ?_) (log_limit xs)
  intro z hz
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hz
  rcases Finset.mem_union.mp mem with shared | other
  · exact False.elim (off (Finset.mem_union.mpr (Or.inl shared)))
  · rcases Finset.mem_union.mp other with same | tail
    · exact False.elim (off (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl same)))))
    · exact tail

theorem header_bound (left right : Log) (u v x y : DenseJournal.Entry Frame)
    (head : Log) (op : Exposure) (fuel : Nat)
    (a : left = u.log) (b : right = v.log)
    (c : u = ⟨x.value,head ++ (op :: x.log)⟩)
    (d : v = ⟨y.value,head ++ (op :: y.log)⟩)
    (small : x.log.length ≤ fuel + 32) :
    fee left right ≤ (fuel + 32) * 8 := by
  rewrite [a,b,c,d]
  exact (header_difference head x.log y.log op).trans (Nat.mul_le_mul_right 8 small)

/-- A uniform (very loose) fallback which also applies when no launch
exists. The depot and ordinary header are present in the offer for all
selectors, so only the routed steps and the resume can add cells. -/
theorem all_steps (g : Registry) (m : Nat) (r : Recipe) (S : Source) (H : Oracle) :
    fee (DenseCausalSchedule.run S m r.fields.jobs r.fields.base r.fields.extra H).log
      (offer g m r H).log ≤ (DenseBatchPosting.budget + 32) * 8 := by
  let jobs := r.fields.jobs
  let v := r.fields.base
  let e := r.fields.extra
  let b := DenseBatchPosting.config jobs v e false H
  let pre := DenseLookup.header b.v e
  let sel := DenseCausalSchedule.selector (g.source r.fields.scheduler)
  let pol := (DenseBatchPosting.route m b (DenseCausalSchedule.selector S)).policy
  exact header_bound
    (DenseCausalSchedule.run S m jobs v e H).log (offer g m r H).log
    (DenseCausalSchedule.resumed S m 31 jobs v e H)
    (DenseBatchPosting.publicRun m jobs v e sel H)
    (DenseFifthDelivery.run pol DenseBatchPosting.budget 31 H)
    (DenseMix.run (DenseBatchPosting.route m b sel).policy DenseBatchPosting.budget DenseMix.boot H)
    (DenseDepot.build (DenseAffineBase.leaves jobs) H).log (.full pre (H pre))
    DenseBatchPosting.budget (DenseCausalSchedule.ledger S m jobs v e H)
    (offer_extension g m r H).1 (DenseCausalSchedule.public_trace S m 31 jobs v e H)
    (DenseBatchPosting.ordered DenseBatchPosting.budget m jobs v e sel H)
    (delivery_length pol DenseBatchPosting.budget H)

def ceiling (n : Nat) := 2 * ((DenseBatchPosting.budget + 32) * 8) + 256 + n * 8

theorem append_bound (xs ys paid : Log) :
    fee (xs ++ ys) paid ≤ fee xs paid + fee ys paid := by
  rw [add_fee]
  apply Nat.add_le_add_left
  rw [fee_eq,fee_eq,DenseExposure.append]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨mem,fun h => off (Finset.mem_union.mpr (.inl h))⟩

theorem entry_sum (x y q more old : Log) (bound n : Nat)
    (a : fee x old ≤ bound) (b : fee y old ≤ bound)
    (saved : fee q old ≤ 256 + fee q q) (tail : fee more old ≤ n * 8) :
    fee ((x ++ y) ++ (q ++ more)) old ≤ 2 * bound + 256 + n * 8 := by
  have zero : fee q q = 0 := by simp [fee_eq]
  rw [zero,Nat.add_zero] at saved
  rw [two_mul,Nat.add_assoc _ 256 (n * 8)]
  exact (append_bound (x ++ y) (q ++ more) old).trans (Nat.add_le_add
    ((append_bound x y old).trans (Nat.add_le_add a b))
    ((append_bound q more old).trans (Nat.add_le_add saved tail)))

theorem per_entry (g : Registry) (p : DenseMix.Policy m) (n : Nat) (r : Recipe) (H : Oracle) :
    fee (expanded g p n r H).log (offer g m r H).log ≤ ceiling n := by
  let old := (offer g m r H).log
  let x := (DenseCausalSchedule.run (priority 0) m r.fields.jobs r.fields.base r.fields.extra H).log
  let y := (DenseCausalSchedule.run (priority 1) m r.fields.jobs r.fields.base r.fields.extra H).log
  let q := registered g m r H
  let more := (DenseMix.run p n q.value H).log
  rewrite [expanded_log,cover_log]
  unfold ceiling
  exact entry_sum x y q.log more old ((DenseBatchPosting.budget + 32) * 8) n
    (all_steps g m r (priority 0) H) (all_steps g m r (priority 1) H)
    (to_offer g m r H q.log).1 (after_limit p n q.value H old)

theorem larger_prior (xs old paid : Log) (prior : seen old ⊆ seen paid) :
    fee xs paid ≤ fee xs old := by
  rw [fee_eq,fee_eq]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨mem,fun h => off (prior h)⟩

theorem collect_limit (make : α → Call β) (rs : List α) (H : Oracle)
    (paid : Log) (cap : Nat) (per : ∀ r ∈ rs, fee (make r H).log paid ≤ cap) :
    fee (collect make rs H).log paid ≤ rs.length * cap := by
  induction rs with
  | nil =>
    change fee [] paid ≤ 0 * cap
    simp [fee_eq,DenseExposure.empty]
  | cons r rs ih =>
    have head := per r List.mem_cons_self
    have tail := ih (fun a ha => per a (List.mem_cons_of_mem _ ha))
    change fee ((make r H).log ++ (collect make rs H).log) paid ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (rs.length * cap)]
    exact (append_bound _ _ paid).trans (Nat.add_le_add head tail)

theorem all_entries (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (H : Oracle) :
    fee (outer g p n book H).log (base g m book H).log ≤
      (DenseFirstCoverage.entries book).length * ceiling n := by
  let paid := (base g m book H).log
  have len : (menu book).length = (DenseFirstCoverage.entries book).length := by rw [menu,List.length_map]
  rewrite [← len]
  unfold outer
  refine collect_limit (expanded g p n) (menu book) H paid (ceiling n) ?_
  intro r mem
  exact (larger_prior (expanded g p n r H).log (offer g m r H).log paid
    (included (offer g m) mem H)).trans (per_entry g p n r H)

/-- An unconditional control at the derived instruction ceiling.
This says nothing about a tighter exposure threshold. -/
theorem at_ceiling (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U) :
    spill g p n book (overflow ((DenseFirstCoverage.entries book).length * ceiling n)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro t hit
  have le := all_entries g p n book (DenseDomain.oracle t)
  rw [fee_eq] at le
  exact Nat.not_lt_of_ge le (DenseLaneBounds.mem_bucket.mp hit).2

/-- Concrete instance against the offer that was actually budgeted.
The source link and predeclared menu membership are separate checks.
The stream need never have followed the registered priority. -/
theorem saved {a : Capture} {u : DenseWhir.Fold}
    {js : List Job} {os : List Observation} {stop : State} {j : Job}
    {pol : DenseContest.Policy} {ws : Words} {ds : Advances}
    (g : Registry) (book : DenseFirstCoverage.Plan U) (r : Recipe) (mem : r ∈ menu book)
    (space : 192 ≤ m+10) (ok : a.inspect = some (u,js,os,stop))
    (file : DenseJobClock.check u a.tape a.st a.ev ws = some (js,ds))
    (link : a.sourceOK r.fields.jobs pol r.fields.base = true)
    (extras : r.fields.extra = a.e) (pos : js[4]? = some j)
    (fields : DenseLaneBounds.Dense67a.fieldsOK j = true) (issued : stop.issued = 13628421) :
    ∃ rows, LedgerFacts js os stop ds rows ∧
      (∀ b, DenseCausalSchedule.verdict (priority 0) m b js os = false) ∧
      let xs := stream js rows
      let old := (offer g m r concrete).log
      let paid := (base g m book concrete).log
      let more := fee xs paid
      more ≤ fee xs old ∧ fee xs old ≤ 11668448 ∧
      (seen (paid ++ xs)).card = (seen paid).card + more ∧
      ∀ later, fee (xs ++ later) paid = more + fee later (paid ++ xs) := by
  obtain ⟨rows,facts,no,_,all⟩ := Dense67a.complete space ok file link pos fields
  refine ⟨rows,facts,no,?_⟩
  intro xs old paid more
  have part : seen old ⊆ seen paid := included (offer g m) mem concrete
  have le : more ≤ fee xs old := larger_prior xs old paid part
  have full : fee xs (registered g m r concrete).log ≤ 11668192 := by
    unfold registered
    rewrite [extras]
    exact ((all (g.source r.fields.scheduler)).2.2.1 issued).1
  have add := (to_offer g m r concrete xs).1
  exact ⟨le,add.trans (Nat.add_le_add_left full 256),extend paid xs,
    fun later => add_fee xs later paid⟩

/-- Only one of two lanes can contribute an excess. The winner lane
has a forced final index, and exhaustion fixes both. -/
theorem single_lane {H : Oracle} {c : Input} {w : Nat} {ns ms : List Nat}
    {xs ys : Log} (a : Slice H c w ns xs) (b : Slice H c w ms ys) :
    DenseLaneBounds.excess ns ms ≤ DenseRank.cap := by
  have hi0 := (a.lanes 0 (by decide)).choose_spec.1
  have hi1 := (a.lanes 1 (by decide)).choose_spec.1
  unfold DenseLaneBounds.excess
  rcases a.best.best_ok with last | ⟨small,_,_⟩
  · subst w
    rw [DenseLaneBounds.exhausted b (by decide : 0 < 2),
      DenseLaneBounds.exhausted b (by decide : 1 < 2)]
    omega
  · obtain ⟨i,lane,k,room,found⟩ := DenseMinimum.coordinates small
    have same := (DenseLaneBounds.winner_exact a lane room found).trans
      (DenseLaneBounds.winner_exact b lane room found).symm
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega

theorem paired_limit {H : Oracle} {c : Input} {w : Nat} {head tail : Log}
    {left right old : Log} {ns ms ks : List Nat}
    (first : DenseLaneBounds.WithBill H c w head tail ns left)
    (second : DenseLaneBounds.WithBill H c w head tail ms right)
    (saved : DenseLaneBounds.WithBill H c w head tail ks old) :
    fee (left ++ right) old ≤ DenseRank.cap := by
  obtain ⟨xs,a,rfl⟩ := first
  obtain ⟨ys,b,rfl⟩ := second
  obtain ⟨zs,d,rfl⟩ := saved
  rw [fee_eq,DenseExposure.append (head ++ (xs ++ tail)) (head ++ (ys ++ tail))]
  rcases DenseLaneBounds.comparable a b with ab | ba
  · have sub := DenseLaneBounds.lift_sub head tail
      (DenseLaneBounds.sub_of_counts a.wide a.account b.account ab)
    rw [Finset.union_eq_right.mpr sub]
    exact (DenseLaneBounds.lift_charge head tail b d).trans (single_lane b d)
  · have sub := DenseLaneBounds.lift_sub head tail
      (DenseLaneBounds.sub_of_counts b.wide b.account a.account ba)
    rw [Finset.union_eq_left.mpr sub]
    exact (DenseLaneBounds.lift_charge head tail a d).trans (single_lane a d)

/-- A fixed pair of extremal programs is enough to bill the union.
Comparability is used to bound its size, never to select a program. -/
theorem cover_limit {H : Oracle} {c : Input} {w : Nat} {jobs : Masks.Jobs}
    {v : View} {e : Words} (S : Source)
    (all : ∀ T, Modeled H m jobs v e c w T) :
    fee (DenseLaneBounds.envelope m jobs v e H).log (DenseCausalSchedule.run S m jobs v e H).log
      ≤ DenseRank.cap := by
  unfold DenseLaneBounds.envelope
  rewrite [joint_log]
  exact paired_limit (all (priority 0)).1 (all (priority 1)).1 (all S).1

theorem nested_limit (family actual more old : Log) (a b : Nat)
    (nested : seen actual ⊆ seen family) (paid : fee family old ≤ a)
    (tail : fee more old ≤ b) :
    fee (family ++ (actual ++ more)) old ≤ a + b := by
  have eq : seen (family ++ actual) = seen family :=
    (DenseExposure.append family actual).trans (Finset.union_eq_left.mpr nested)
  have same : fee (family ++ actual) old = fee family old := by
    rw [fee_eq,fee_eq,eq]
  rw [← List.append_assoc]
  exact (append_bound (family ++ actual) more old).trans
    (Nat.add_le_add (same.le.trans paid) tail)

/-- Bound for one launched recipe including *arbitrary* later mixed
instructions on their own frame. They are not supplied as evidence of
precommitment. The first term on the right can also be used table by
table instead of the coarse hardware cap. -/
theorem launched (g : Registry) (r : Recipe) (H : Oracle)
    (top : Masks.TopOK r.fields.base.tops = true) (space : 192 ≤ m+10)
    {seed : Seed}
    (hit : DenseQueryCall.launch (r.fields.jobs 6)
      (DenseOutside.run (r.fields.jobs 6) (DenseSavedCall.source r.fields.jobs r.fields.base H)
        r.fields.extra H).value = some seed)
    (p : DenseMix.Policy m) (n : Nat) (f : Frame) :
    let old := (offer g m r H).log
    let family := (cover m r H).log
    let later := (DenseMix.run p n f H).log
    fee family old ≤ 256 + DenseRank.cap ∧
    fee (family ++ later) old ≤ fee family old + n * 8 ∧
    fee (expanded g p n r H).log old ≤ 256 + DenseRank.cap + n * 8 ∧
    ∀ S cut, seen (DenseCausalSchedule.interrupted S cut m r.fields.jobs
      r.fields.base r.fields.extra H).log ⊆ seen family := by
  intro old family later
  let actual := (registered g m r H).log
  obtain ⟨w,all⟩ := DenseLaneBounds.modeled r.top top space H hit
  have cap : fee family actual ≤ DenseRank.cap := cover_limit (g.source r.fields.scheduler) all
  have paid : fee family old ≤ 256 + DenseRank.cap :=
    (to_offer g m r H family).1.trans (Nat.add_le_add_left cap _)
  have sub (S : Source) : seen (DenseCausalSchedule.run S m r.fields.jobs
      r.fields.base r.fields.extra H).log ⊆ seen family :=
    (DenseLaneBounds.envelope_covers all (all S).1).2.2
  refine ⟨paid,?_,?_,?_⟩
  · rw [add_fee]
    exact Nat.add_le_add_left (after_limit p n f H _) _
  · let more := (DenseMix.run p n (registered g m r H).value H).log
    have nested : seen actual ⊆ seen family := sub (g.source r.fields.scheduler)
    rewrite [expanded_log]
    exact nested_limit family actual more old (256 + DenseRank.cap) (n * 8)
      nested paid (after_limit p n (registered g m r H).value H old)
  · intro S cut
    obtain ⟨rest,eq⟩ := (DenseCausalSchedule.interruption S cut m r.fields.jobs
      r.fields.base r.fields.extra (room r space)).2.2 H
    have s := sub S
    rw [eq,DenseExposure.append] at s
    exact fun _ hx => s (Finset.mem_union.mpr (.inl hx))

/-! ## Combining attempts without selecting a scheduler

The second index is a conservative allowance for work outside the
fixed menu, in words. The exact counter still deduplicates all of it.
The raw scan rule charges the entire prefix at its observed addresses.
It does not assert compatibility of its answer fields with H. The mixed
rule is uniform in its starting frame. Neither derives reachability.
-/

open DenseParallelFifth (spec)

inductive Batch (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (H : Oracle) : Log → Nat → Prop where
  | listedRun (r : Recipe) (mem : r ∈ menu book) :
      Batch g p n book H (continueWith (registered g m r) p n H).log 0
  | physical (r : Recipe) (mem : r ∈ menu book)
      (top : Masks.TopOK r.fields.base.tops = true) (seed : Seed)
      (launch : DenseQueryCall.launch (r.fields.jobs 6)
        (DenseOutside.run (r.fields.jobs 6) (DenseSavedCall.source r.fields.jobs r.fields.base H)
          r.fields.extra H).value = some seed)
      {start last : Nat} {signals : List DenseDriver.Signal} {records : List Observation}
      {reads : Log} {z : DenseWorkers.Pool}
      (path : DenseCaller.Segment H (spec seed) 4 start (spec seed).initial
        signals records reads last z) :
      Batch g p n book H (initialLog r.fields.jobs r.fields.base r.fields.extra H ++
        (reads ++ suffix H (key (spec seed) z.best))) 0
  | later (policy : DenseMix.Policy m) (steps : Nat) (f : Frame) :
      Batch g p n book H (DenseMix.run policy steps f H).log (steps * 8)
  | scan {js : List Job} {os : List Observation} {stop : State}
      (ok : os.foldlM DenseWorkers.advance (DensePhysicalStream.boot js) = some stop) :
      Batch g p n book H (workers js os)
        (stop.issued + (js.length - (DenseCharges.queue stop).length) * 8)
  | woven {js : List Job} {rows : List DenseMixTrace.Row} {stop : State}
      (ok : (rows.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance
        (DensePhysicalStream.boot js) = some stop) :
      Batch g p n book H (stream js rows) (stop.issued +
        (js.length - (DenseCharges.queue stop).length) * 8 +
        (rows.flatMap DenseMixTrace.nonwork).length * 8)
  | take {xs : Log} {c : Nat} (k : Nat) (prev : Batch g p n book H xs c) :
      Batch g p n book H (xs.take k) c
  | append {xs ys : Log} {c d : Nat}
      (a : Batch g p n book H xs c) (b : Batch g p n book H ys d) :
      Batch g p n book H (xs ++ ys) (c + d)

theorem no_debit {xs ys : Log} (sub : seen xs ⊆ seen ys) : fee xs ys ≤ 0 := by
  have empty : seen xs \ seen ys = ∅ := by
    ext x
    constructor
    · intro h
      obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp h
      exact False.elim (no (sub mem))
    · simp
  rw [fee_eq,empty,Finset.card_empty]

theorem after_menu {g : Registry} {p : DenseMix.Policy m} {n : Nat} {book : DenseFirstCoverage.Plan U}
    {H : Oracle} {xs : Log} {c : Nat} (space : 192 ≤ m+10) (batch : Batch g p n book H xs c) :
    ∀ prior, seen (outer g p n book H).log ⊆ seen prior → fee xs prior ≤ c := by
  induction batch with
  | listedRun r mem =>
    intro prior sub
    have incl := included (expanded g p n) mem H
    have right := (expanded_parts g p n r H).2
    exact no_debit (xs := (continueWith (registered g m r) p n H).log) (ys := prior)
      (fun _ hx => sub (incl (right hx)))
  | @physical r mem top seed launch start last signals records reads z path =>
    intro prior sub
    let log := initialLog r.fields.jobs r.fields.base r.fields.extra H ++
      (reads ++ suffix H (key (spec seed) z.best))
    have fits : seen log ⊆ seen (cover m r H).log := by
      have inc : Increasing (fun s => seen log ⊆ s) :=
        fun _ _ le old _ hx => le (old hx)
      exact DenseLaneBounds.possible_bound (jobs := r.fields.jobs) (e := r.fields.extra)
        (H := H) r.top top space inc
        ⟨seed,start,signals,records,reads,last,z,launch,path,fun _ hx => hx⟩
    have incl := included (expanded g p n) mem H
    have left := (expanded_parts g p n r H).1
    exact no_debit (xs := log) (ys := prior) (fun _ hx => sub (incl (left (fits hx))))
  | later policy steps f =>
    intro prior _
    exact after_limit policy steps f H prior
  | @scan js os stop ok =>
    intro prior _
    exact scan_bound ok prior
  | @woven js rows stop ok =>
    intro prior _
    exact weave_bound ok prior
  | @take ys d k _ ih =>
    intro prior sub
    have small : seen (ys.take k) ⊆ seen ys := by
      have eq := DenseExposure.append (ys.take k) (ys.drop k)
      rw [List.take_append_drop] at eq
      rw [eq]
      exact Finset.subset_union_left
    exact (reduce_fee small prior).trans (ih prior sub)
  | @append ys zs d e _ _ ih jh =>
    intro prior sub
    rw [add_fee]
    refine Nat.add_le_add (ih prior sub) (jh _ ?_)
    rw [DenseExposure.append]
    exact fun _ hx => Finset.mem_union.mpr (.inl (sub hx))

/-- Any number of visits and repeated pieces share the same envelope.
The test is increasing in the set of new cells with the baseline fixed.
No scheduler enters the table population or the denominator. -/
def overrun (g : Registry) (p : DenseMix.Policy m) (n : Nat) (book : DenseFirstCoverage.Plan U)
    (limit : Nat) (t : Blocks.Table m) :=
  let H := DenseDomain.oracle t
  ∃ xs c, Batch g p n book H xs c ∧ limit + c < fee xs (base g m book H).log

theorem overrun_bound (xs prior family : Log) (c limit : Nat)
    (left : fee xs (prior ++ family) ≤ c)
    (big : limit + c < fee xs prior) :
    limit < (seen family \ seen prior).card := by
  have right : seen xs ⊆ seen (family ++ xs) := by
    rw [DenseExposure.append]
    exact Finset.subset_union_right
  have le := reduce_fee right prior
  rw [add_fee] at le
  rw [← fee_eq]
  omega

theorem overrun_paid {g : Registry} {p : DenseMix.Policy m} {n limit : Nat}
    {book : DenseFirstCoverage.Plan U} {t : Blocks.Table m} (space : 192 ≤ m+10)
    (hit : overrun g p n book limit t) :
    t ∈ spill g p n book (overflow limit) := by
  obtain ⟨xs,c,batch,big⟩ := hit
  let H := DenseDomain.oracle t
  let prior := (base g m book H).log
  let family := (outer g p n book H).log
  have sub : seen family ⊆ seen (prior ++ family) := by
    rw [DenseExposure.append]
    exact Finset.subset_union_right
  have left := after_menu space batch (prior ++ family) sub
  exact DenseLaneBounds.mem_bucket.mpr ⟨Finset.mem_univ t,overrun_bound xs prior family c limit left big⟩
/-! ## One original-population price

Count only the added tables outside the old union. Keep observed
clears not covered by either table event on the original pair,
with the original missed-source and off-label distinctions.
-/

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite
open Blocks.WorkQuantum.Bounded.Poly (avg)
open DenseFirstAdmission (JobTable)

theorem integer_margin (n : Nat) (small : n ≤ 2916) :
    140737484025066 ≤ 2^47 - (1485 * n + 2) ∧
    n * (729 * 2^64 + 1485) + (2^47 - (1485 * n + 2)) + 2 =
      DenseFirstJoint.units n * 2^47 ∧
    DenseFirstJoint.units n ≤ 278628139009 := by
  unfold DenseFirstJoint.units
  omega

theorem sufficient {n bound pop : Nat} (small : n ≤ 2916)
    (cert : bound * 2^256 ≤ 140737484025066 * pop) :
    fits209 n bound pop = true := by
  rw [fits209,decide_eq_true_eq]
  exact cert.trans (Nat.mul_le_mul_right pop (integer_margin n small).1)

theorem union_price (xs : List DenseFirstChronology.Source) (space : 192 ≤ m+10)
    (small : xs.length ≤ 2916) (extra : Finset (Blocks.Table m)) {bound : Nat}
    (count : (extra \ DenseFirstChronology.combined m xs).card ≤ bound)
    (pass : fits209 xs.length bound (Fintype.card (Blocks.Table m)) = true) :
    let paid := DenseFirstChronology.combined m xs ∪ extra
    paid.card = (DenseFirstChronology.combined m xs).card + (extra \ DenseFirstChronology.combined m xs).card ∧
    chance (fun x : Population m => sample x ∈ paid) ≤
      (DenseFirstJoint.units xs.length : ℚ) / 2^209 := by
  intro paid
  have eq : paid.card = (DenseFirstChronology.combined m xs).card + (extra \ DenseFirstChronology.combined m xs).card :=
    union_count _ _
  let c := xs.length * (729 * 2^64 + 1485) + (2^47 - (1485 * xs.length + 2))
  have price : paid.card * 2^256 ≤ c * Fintype.card (Blocks.Table m) := by
    rw [fits209,decide_eq_true_eq] at pass
    unfold c
    rw [eq,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (DenseFirstChronology.combinedBound xs space)
      ((Nat.mul_le_mul_right _ count).trans pass)
  refine ⟨eq,?_⟩
  have cmp := DenseFirstJoint.transfer paid (fun x => sample x ∈ paid)
    (fun _ h => h) c price
  have le : c + 2 ≤ DenseFirstJoint.units xs.length * 2^47 :=
    le_of_eq (integer_margin xs.length small).2.1
  have h : (c : ℚ) + 2 ≤ (DenseFirstJoint.units xs.length : ℚ) * 2^47 := by
    exact_mod_cast le
  apply cmp.trans
  rw [show (256 : Nat) = 47 + 209 by rfl,pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) (by positivity)

theorem subadd (E X Y : Population m → Prop) (inc : ∀ x, E x → X x ∨ Y x) :
    chance E ≤ chance X + chance Y := by
  unfold chance avg
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  by_cases h : E x
  · rcases inc x h with a | b
    · by_cases b : Y x <;> norm_num [h,a,b]
    · by_cases a : X x <;> norm_num [h,a,b]
  · by_cases a : X x <;> by_cases b : Y x <;> norm_num [h,a,b]

/-- This is the actual preflight menu, with all attempts and both
unresolved terms. The only price test is an integer comparison on
the added part of the one prespecified event. For an exact certificate
take bound equal to that difference cardinality and use le_rfl.
The physical overrun includes arbitrary compositions and stops. -/
theorem preflight_price {qs : List (Command U)} {scope : Nat} {table : JobTable}
    (ok : DenseFirstAdmission.preflight qs scope table = true) (space : 192 ≤ m+10)
    (g : Registry) (p : DenseMix.Policy m) (n : Nat) (h : History m A)
    (limit bound : Nat) :
    let prog := compile g
    let book := DenseFirstAdmission.plan qs scope (DenseFirstAdmission.register table)
    let xs := DenseFirstCoverage.declared prog book
    let more := spill g p n book (overflow limit)
    let paid := DenseFirstChronology.combined m xs ∪ more
    let left := fun x => sample x ∉ paid ∧ anyMiss prog book h x
    let other := fun x => sample x ∉ paid ∧ ¬anyMiss prog book h x ∧ anyOther prog book h x
    (more \ DenseFirstChronology.combined m xs).card ≤ bound →
    fits209 (DenseFirstAdmission.volume qs scope (DenseFirstAdmission.register table)) bound (Fintype.card (Blocks.Table m)) = true →
    chance (fun x => DenseCausalSchedule.Budget.anywhere h x ∨
      overrun g p n book limit (sample x)) ≤
      chance left + chance other +
        (DenseFirstJoint.units (DenseFirstAdmission.volume qs scope (DenseFirstAdmission.register table)) : ℚ) / 2^209 := by
  intro prog book xs more paid left other count pass
  have len : xs.length = DenseFirstAdmission.volume qs scope (DenseFirstAdmission.register table) :=
    DenseFirstAdmission.declared_count prog qs scope (DenseFirstAdmission.register table)
  have small : xs.length ≤ 2916 := by
    rw [len,← DenseFirstAdmission.entry_count]
    exact DenseFirstAdmission.preflight_bound ok
  rw [← len] at pass ⊢
  have price := (union_price xs space small more count pass).2
  rw [DenseCausalSchedule.Budget.anywhere_eq prog h]
  let event := fun x => anyClear prog h x ∨ overrun g p n book limit (sample x)
  have coverAll (x : Population m) (e : event x) :
      (left x ∨ other x) ∨ sample x ∈ paid := by
    by_cases inside : sample x ∈ paid
    · exact .inr inside
    rcases e with ⟨a,ha,i,r,w,t,clear,_⟩ | hit
    · by_cases miss : anyMiss prog book h x
      · exact .inl (.inl ⟨inside,miss⟩)
      by_cases wrong : anyOther prog book h x
      · exact .inl (.inr ⟨inside,miss,wrong⟩)
      have rep : DenseFirstCoverage.seen xs x (DenseFirstCoverage.actual prog i) := by
        by_contra off
        have no : assigned book a = false := by
          cases eq : assigned book a with
          | false => rfl
          | true => exact (off (listed (dispatch_mem prog book w eq) m
              (DenseDomain.oracle (sample x)))).elim
        exact miss ⟨a,(mem_unassigned ..).mpr ⟨ha,no⟩,i,r,w,t,clear,off⟩
      refine .inr (Finset.mem_union.mpr (.inl ?_))
      apply DenseFirstCoverage.charge xs x (a := DenseFirstCoverage.actual prog i) (r := r) clear rep
      by_contra tag
      exact wrong ⟨a,ha,i,r,w,t,clear,rep,tag⟩
    · exact .inr (Finset.mem_union.mpr (.inr (overrun_paid space hit)))
  exact (subadd event (fun x => left x ∨ other x) (fun x => sample x ∈ paid) coverAll).trans
    (add_le_add (subadd _ left other (fun _ e => e)) price)

end Admission

end

#print axioms insertRead
#print axioms inventory
#print axioms fee
#print axioms withinWords
#print axioms fits209
#print axioms fold_inventory
#print axioms inventory_eq
#print axioms fee_eq
#print axioms within_iff
#print axioms common
#print axioms union_count
#print axioms extend
#print axioms add_fee
#print axioms reduce_fee
#print axioms fee_le
#print axioms charges
#print axioms conservation
#print axioms word_zero
#print axioms no_root
#print axioms rooted_keys
#print axioms suffix_pass
#print axioms suffix_cells
#print axioms suffix_key
#print axioms untouched
#print axioms billed
#print axioms remaining
#print axioms exact_charge
#print axioms eight_unchanged
#print axioms workers
#print axioms draws
#print axioms stream
#print axioms weave_regular
#print axioms weave_worker
#print axioms weave
#print axioms draw_cells
#print axioms draw_count
#print axioms draw_bound
#print axioms draw_split
#print axioms independent_fee
#print axioms recorded_clock
#print axioms LedgerFacts
#print axioms separated_sum
#print axioms recorded
#print axioms middle_cells
#print axioms import_rows
#print axioms fifth_in
#print axioms first_children
#print axioms window_length
#print axioms draw_pass
#print axioms draw_window
#print axioms erase_window
#print axioms draw_remainder
#print axioms credit
#print axioms verification_credit
#print axioms paid_job
#print axioms billed_tail
#print axioms file_arithmetic
#print axioms file_estimate
#print axioms file_charge
#print axioms Dense67a.cap_transfer
#print axioms Dense67a.measured_cap
#print axioms Dense67a.stream_weight
#print axioms Dense67a.complete
#print axioms continueWith
#print axioms continue_checked
#print axioms driver_one
#print axioms step_length
#print axioms mix_length
#print axioms log_limit
#print axioms after_limit
#print axioms continued
#print axioms stopped
#print axioms unfinished
#print axioms read_bound
#print axioms scan_bound
#print axioms weave_bound
#print axioms chunk_charge
#print axioms Admission.collect
#print axioms Admission.collected
#print axioms Admission.flat
#print axioms Admission.included
#print axioms Admission.menu
#print axioms Admission.offer
#print axioms Admission.registered
#print axioms Admission.cover
#print axioms Admission.expanded
#print axioms Admission.base
#print axioms Admission.outer
#print axioms Admission.joint_log
#print axioms Admission.continue_log
#print axioms Admission.joint_parts
#print axioms Admission.expanded_parts
#print axioms Admission.expanded_log
#print axioms Admission.cover_log
#print axioms Admission.room
#print axioms Admission.journals
#print axioms Admission.offer_extension
#print axioms Admission.ledger
#print axioms Admission.overflow
#print axioms Admission.monotone
#print axioms Admission.spill
#print axioms Admission.counted
#print axioms Admission.subtract_mono
#print axioms Admission.segment
#print axioms Admission.report_empty
#print axioms Admission.resume_length
#print axioms Admission.to_offer
#print axioms Admission.delivery_length
#print axioms Admission.header_difference
#print axioms Admission.header_bound
#print axioms Admission.all_steps
#print axioms Admission.ceiling
#print axioms Admission.append_bound
#print axioms Admission.entry_sum
#print axioms Admission.per_entry
#print axioms Admission.larger_prior
#print axioms Admission.collect_limit
#print axioms Admission.all_entries
#print axioms Admission.at_ceiling
#print axioms Admission.saved
#print axioms Admission.single_lane
#print axioms Admission.paired_limit
#print axioms Admission.cover_limit
#print axioms Admission.nested_limit
#print axioms Admission.launched
#print axioms Admission.Batch
#print axioms Admission.no_debit
#print axioms Admission.after_menu
#print axioms Admission.overrun
#print axioms Admission.overrun_bound
#print axioms Admission.overrun_paid
#print axioms Admission.integer_margin
#print axioms Admission.sufficient
#print axioms Admission.union_price
#print axioms Admission.subadd
#print axioms Admission.preflight_price

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCallerCharge
