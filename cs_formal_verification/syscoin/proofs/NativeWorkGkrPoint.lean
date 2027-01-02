import MLECollision
import NativeWorkGkrReceived
import NativeWorkAppDenseCountReply
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDomain
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseDriver
import NativeWorkAppDenseExposure
import NativeWorkAppDenseCascade
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseGkr
import NativeWorkAppDenseStandard
import NativeWorkAppCommitment
import NativeWorkAppReduction
import NativeWorkAppWeighted
import NativeWorkAppDenseFoldResidual

/-!
FF09, 4461103b5b799cf6a41533d315f070e03de73e2e. Initial standalone
slot-6 point on the original ordinary table. The fixed custom-IV operation
is evaluated as it stands. No law is imposed on its output. The population
includes all stops. Later decisions can restrict only the numerator.

The two cuts are immediately before the lookup continuation and
immediately after it. At the latter, two ordinary replies remain.
At the former, a new lookup supplies the input of the seeded operation.
The change of variables to its output counts multiplicities.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrPoint

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open DenseGkrReceived
open DenseDispatch (Oracle)
open DenseDomain (oracle)
open DenseJournal (Call Checked Entry nextCall)
open DenseEightKeys (keys)
open Finset
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card
attribute [local irreducible] DenseDomain.domain DenseExposure.seen NativeSampler.support
attribute [local irreducible] DenseDispatch.concrete Host.Tower.decode
attribute [local irreducible] DenseGkr.begin? DenseGkr.consume DenseGkr.runLayer

abbrev Block := Fin 8 → Word
def wordEquiv : Fin (2^32) ≃ Word :=
  ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩
local instance pointWordFinite : Fintype Word :=
  Fintype.ofEquiv (Fin (2^32)) wordEquiv

def volume : Nat := (2^32)^8

theorem volume_pos : 0 < volume := by
  unfold volume
  positivity

theorem volume_sq : volume ^ 2 = (2^32)^16 := by
  rw [volume,← pow_mul]

theorem block_card : (univ : Finset Block).card = volume := by
  have width : Fintype.card Word = 2^32 :=
    (Fintype.card_congr wordEquiv.symm).trans (Fintype.card_fin _)
  rewrite [card_univ,Fintype.card_fun,width,Fintype.card_fin]
  rfl

theorem two_card : (univ : Finset (Block × Block)).card = volume ^ 2 := by
  rw [← univ_product_univ,card_product,block_card,pow_two]

attribute [local irreducible] volume Finset.univ Finset.image Finset.filter Finset.product

#print axioms volume_pos
#print axioms volume_sq
#print axioms block_card
#print axioms two_card

/-! Split three digests at the actual six-limb boundaries. Holding the
first digest fixed leaves 4 new words of Y, then all of Z and W. The
injections concern raw words before field reduction. -/

private abbrev FourWords := Fin 4 → Fin NativeSampler.limit
private abbrev TwoWords := Fin 2 → Fin NativeSampler.limit

private def laneX (b : Block) : NativeSampler.Memory.Lane :=
  fun i => (b ⟨i.val,by omega⟩).toFin

private def endX (b : Block) : TwoWords :=
  fun i => (b ⟨6+i.val,by omega⟩).toFin

private def startU (u : Block) : FourWords :=
  fun i => (u ⟨i.val,by omega⟩).toFin

private def laneY (s : TwoWords) (t : FourWords) : NativeSampler.Memory.Lane :=
  fun i => if h : i.val < 2 then s ⟨i.val,h⟩ else t ⟨i.val-2,by omega⟩

private def laneZ (u v : Block) : NativeSampler.Memory.Lane :=
  fun i => if h : i.val < 4 then (u ⟨4+i.val,by omega⟩).toFin
    else (v ⟨i.val-4,by omega⟩).toFin

private def laneW (v : Block) : NativeSampler.Memory.Lane :=
  fun i => (v ⟨2+i.val,by omega⟩).toFin

def firstX (b : Block) : List Nat := NativeSampler.words (laneX b)

def possibleY (b : Block) : Finset (List Nat) :=
  univ.image fun t : FourWords => NativeSampler.words (laneY (endX b) t)

def trip (b : Block) (p : Block × Block) : List Nat × List Nat × List Nat :=
  (NativeSampler.words (laneY (endX b) (startU p.1)),
    NativeSampler.words (laneZ p.1 p.2),NativeSampler.words (laneW p.2))

private theorem lane_mem (x : NativeSampler.Memory.Lane) :
    NativeSampler.words x ∈ NativeSampler.support NativeSampler.limit := by
  rw [NativeSampler.support]
  exact mem_image_of_mem NativeSampler.words (mem_univ x)

theorem firstX_mem (b : Block) :
    firstX b ∈ NativeSampler.support NativeSampler.limit := lane_mem (laneX b)

theorem possibleY_sub (b : Block) :
    possibleY b ⊆ NativeSampler.support NativeSampler.limit := by
  intro y hy
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  exact lane_mem (laneY (endX b) t)

private theorem laneY_inj (s : TwoWords) :
    Function.Injective (fun t => NativeSampler.words (laneY s t)) := by
  intro a b h
  have both := NativeSampler.words_injective NativeSampler.limit h
  funext i
  fin_cases i
  · exact congrFun both 2
  · exact congrFun both 3
  · exact congrFun both 4
  · exact congrFun both 5

theorem possibleY_card (b : Block) : (possibleY b).card = (2^32)^4 := by
  rw [possibleY,card_image_of_injective _ (laneY_inj (endX b)),card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NativeSampler.limit]

theorem trip_mem (b : Block) (p : Block × Block) :
    trip b p ∈ possibleY b ×ˢ (NativeSampler.support NativeSampler.limit ×ˢ
      NativeSampler.support NativeSampler.limit) := by
  refine mem_product.mpr ⟨?_,mem_product.mpr ⟨lane_mem (laneZ p.1 p.2),lane_mem (laneW p.2)⟩⟩
  exact mem_image.mpr ⟨startU p.1,mem_univ _,rfl⟩

theorem all_mem (z : Block × Block × Block) :
    (firstX z.1,trip z.1 z.2) ∈ NativeSampler.support NativeSampler.limit ×ˢ
      (NativeSampler.support NativeSampler.limit ×ˢ (NativeSampler.support NativeSampler.limit ×ˢ
        NativeSampler.support NativeSampler.limit)) := by
  obtain ⟨y,zw⟩ := mem_product.mp (trip_mem z.1 z.2)
  exact mem_product.mpr ⟨firstX_mem z.1,mem_product.mpr ⟨possibleY_sub z.1 y,zw⟩⟩

private def rejoin (x y z w : NativeSampler.Memory.Lane) : Block × Block × Block :=
  (fun i => if h : i.val < 6 then @BitVec.ofFin 32 (x ⟨i.val,h⟩)
    else @BitVec.ofFin 32 (y ⟨i.val-6,by omega⟩),
   fun i => if h : i.val < 4 then @BitVec.ofFin 32 (y ⟨2+i.val,by omega⟩)
    else @BitVec.ofFin 32 (z ⟨i.val-4,by omega⟩),
   fun i => if h : i.val < 2 then @BitVec.ofFin 32 (z ⟨4+i.val,by omega⟩)
    else @BitVec.ofFin 32 (w ⟨i.val-2,by omega⟩))

private theorem rejoin_eq (b : Block) (p : Block × Block) :
    rejoin (laneX b) (laneY (endX b) (startU p.1)) (laneZ p.1 p.2) (laneW p.2) = (b,p) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;> rfl

theorem all_injective :
    Function.Injective (fun z : Block × Block × Block => (firstX z.1,trip z.1 z.2)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  simp only [firstX,trip,Prod.mk.injEq] at h
  obtain ⟨hx,hy,hz,hw⟩ := h
  have inj := NativeSampler.words_injective NativeSampler.limit
  rw [← rejoin_eq a p,← rejoin_eq b q,inj hx,inj hy,inj hz,inj hw]

theorem trip_injective (b : Block) : Function.Injective (trip b) := by
  intro p q h
  have eq : (b,p) = (b,q) := by
    apply all_injective
    exact Prod.ext rfl h
  exact congrArg Prod.snd eq

theorem firstX_count (x : List Nat) :
    (univ.filter fun b : Block => firstX b = x).card ≤ (2^32)^2 := by
  have size : (univ : Finset TwoWords).card = (2^32)^2 := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NativeSampler.limit]
  rw [← size]
  apply card_le_card_of_injOn endX
  · intro a _
    exact mem_univ _
  intro a ha b hb e
  have ex : firstX a = firstX b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have et : trip a (a,b) = trip b (a,b) := by
    unfold trip
    rw [e]
  have eq : (a,a,b) = (b,a,b) := by
    apply all_injective
    exact Prod.ext ex et
  exact congrArg Prod.fst eq

private theorem lane_offsets (b u v : Block) :
    let xs := (List.ofFn b ++ List.ofFn u) ++ List.ofFn v
    coord xs 0 = laneX b ∧ coord xs 1 = laneY (endX b) (startU u) ∧
    coord xs 2 = laneZ u v ∧ coord xs 3 = laneW v := by
  intro xs
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem raw_lanes (c : DenseGkrReceived.Cut) :
    rawPoint c =
      [firstX c.firstBlock.get,(trip c.firstBlock.get (c.second.get,c.third.get)).1,
       (trip c.firstBlock.get (c.second.get,c.third.get)).2.1,
       (trip c.firstBlock.get (c.second.get,c.third.get)).2.2] := by
  obtain ⟨hx,hy,hz,hw⟩ := lane_offsets c.firstBlock.get c.second.get c.third.get
  change [NativeSampler.words (coord c.words 0),NativeSampler.words (coord c.words 1),
    NativeSampler.words (coord c.words 2),NativeSampler.words (coord c.words 3)] = _
  rewrite [DenseGkrReceived.Cut.words,hx,hy,hz,hw]
  rfl

#print axioms lane_mem
#print axioms firstX_mem
#print axioms possibleY_sub
#print axioms laneY_inj
#print axioms possibleY_card
#print axioms trip_mem
#print axioms all_mem
#print axioms rejoin_eq
#print axioms all_injective
#print axioms trip_injective
#print axioms firstX_count
#print axioms lane_offsets
#print axioms raw_lanes

/-! Keep the first digest fixed. The first coordinate consumes six
of its words. The next coordinate has two prescribed words and ranges
over a subset of the raw native domain. The last two coordinates
are still fully variable in this count. -/

abbrev D := NativeSampler.support NativeSampler.limit

def collapse (a : Head) (x : List Nat) : Prop :=
  ∀ bs : List Bool, bs.length = 3 →
    pointHit a.ctx a.frame (Native.point x :: NativeSampler.Layer.MLE.vertex bs)

def sliceCount (a : Head) (x : List Nat) (Y : Finset (List Nat)) : Nat :=
  ∑ y ∈ Y, ∑ z ∈ D, ∑ w ∈ D,
    if pointHit a.ctx a.frame [Native.point x,Native.point y,Native.point z,Native.point w]
      then 1 else 0

theorem slices_total (a : Head) :
    (∑ x ∈ D, sliceCount a x D) = pointCount a.ctx a.frame :=
  (point_sum a.ctx a.frame).symm

section
open NativeSampler.Layer
open NativeSampler.Layer.MLE (vertex at_vertex one_step along_count ceiling)

private def polySent (a : Head) :=
  pointSent a.frame (pointChoice a.ctx a.frame).1

private def polyReal (a : Head) :=
  pointReal a.ctx (pointChoice a.ctx a.frame).1

/-- Eight Boolean vertices test the entire residual trilinear function. -/
private theorem slice_linear (s t : List Bool → L) (u v : L) (ys : List L) :
    interp (fun bs => u * s bs + v * t bs) ys = u * interp s ys + v * interp t ys := by
  induction ys generalizing s t with
  | nil => rfl
  | cons y ys ih =>
    simp only [interp]
    rw [ih (fun bs => s (false :: bs)) (fun bs => t (false :: bs)),
        ih (fun bs => s (true :: bs)) (fun bs => t (true :: bs))]
    ring

private theorem slice_equal (s t : List Bool → L) (ys : List L)
    (same : ∀ bs : List Bool, bs.length = ys.length → s bs = t bs) :
    interp s ys = interp t ys := by
  induction ys generalizing s t with
  | nil => exact same [] rfl
  | cons y ys ih =>
    have e (b : Bool) :
        interp (fun bs => s (b::bs)) ys = interp (fun bs => t (b::bs)) ys := by
      apply ih
      intro bs len
      exact same (b::bs) (by rw [List.length_cons,List.length_cons,len])
    rw [interp,interp,e false,e true]

private def afterX (s : List Bool → L) (r : L) (bs : List Bool) :=
  (1-r) * s (false::bs) + r * s (true::bs)

private theorem slice_after (s : List Bool → L) (r : L) (ys : List L) :
    interp s (r::ys) = interp (afterX s r) ys := by
  rw [interp]
  exact (slice_linear (fun bs => s (false::bs)) (fun bs => s (true::bs)) (1-r) r ys).symm

theorem collapse_iff (a : Head) (x : List Nat) :
    collapse a x ↔ ∀ ys : List L, ys.length = 3 →
      pointHit a.ctx a.frame (Native.point x :: ys) := by
  constructor
  · intro all ys len
    change interp (polySent a) (Native.point x :: ys) =
      interp (polyReal a) (Native.point x :: ys)
    rw [slice_after,slice_after]
    apply slice_equal
    intro bs hb
    have eq : interp (polySent a) (Native.point x :: vertex bs) =
        interp (polyReal a) (Native.point x :: vertex bs) := all bs (hb.trans len)
    rw [slice_after,slice_after,at_vertex,at_vertex] at eq
    exact eq
  · intro all bs len
    exact all (vertex bs) (by rw [vertex,List.length_map,len])

private theorem collapse_line (a : Head) (bs : List Bool) (len : bs.length = 4)
    (diff : polySent a bs ≠ polyReal a bs) :
    (D.filter (collapse a)).card ≤ 729 := by
  cases bs with
  | nil => simp at len
  | cons b bs =>
    have short : bs.length = 3 := Nat.succ.inj len
    have ne : interp (polySent a) (vertex (b::bs)) ≠ interp (polyReal a) (vertex (b::bs)) := by
      rw [at_vertex,at_vertex]
      exact diff
    have root := one_step D Native.encoding (fun _ h => h)
      (interp_degree (polySent a)) (interp_degree (polyReal a))
      (if b then 1 else 0) (vertex bs) ne
    refine (card_le_card ?_).trans root
    intro x hx
    obtain ⟨mem,all⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,all bs short⟩

/-- This bounds a set of raw first coordinates. It does not assert
that the custom-IV operation distributes its output over that set. -/
theorem collapse_card (a : Head) (wrong : wrongFrame a) :
    (D.filter (collapse a)).card ≤ 729 := by
  let i := (pointChoice a.ctx a.frame).2
  have len : (Weighted.bits i).length = 4 := by
    rw [Weighted.bits,List.length_map,List.length_range]
  exact collapse_line a (Weighted.bits i) len (point_separated a.ctx a.frame wrong)

/-- A count over the actual subset in the second coordinate. -/
private def lastTwo (S : Finset (List Nat)) (f g : List L → L) (y : List Nat) :=
  MLE.count S Native.encoding 2 (fixHead f (Native.point y)) (fixHead g (Native.point y))

private theorem slice_sum (a : Head) (x : List Nat) (Y : Finset (List Nat)) :
    sliceCount a x Y =
      ∑ y ∈ Y, lastTwo D (fixHead (interp (polySent a)) (Native.point x))
        (fixHead (interp (polyReal a)) (Native.point x)) y := by
  unfold sliceCount
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold lastTwo
  rewrite [MLE.count]
  refine Finset.sum_congr rfl fun z _ => ?_
  rewrite [MLE.count]
  refine Finset.sum_congr rfl fun w _ => ?_
  rewrite [MLE.count]
  have indicator (A B : Prop) [Decidable A] [Decidable B] (equiv : A ↔ B) :
      (if A then 1 else 0 : Nat) = (if B then 1 else 0) := by
    by_cases h : A
    · rw [ite_eq_left h,ite_eq_left (equiv.mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt equiv.mpr h)]
  apply @indicator
  exact Iff.rfl

private theorem last_two_ceiling (S : Finset (List Nat)) (f g : List L → L) (y : List Nat) :
    lastTwo S f g y ≤ S.card ^ 2 :=
  ceiling S Native.encoding 2 (fixHead f (Native.point y)) (fixHead g (Native.point y))

theorem slice_ceiling (a : Head) (x : List Nat) (Y : Finset (List Nat)) :
    sliceCount a x Y ≤ Y.card * D.card ^ 2 := by
  rw [slice_sum]
  calc
    _ ≤ ∑ _ ∈ Y, D.card ^ 2 := sum_le_sum fun y _ => last_two_ceiling D _ _ y
    _ = _ := by rw [sum_const,smul_eq_mul]

private theorem last_two_bound (S : Finset (List Nat)) (inside : S ⊆ D)
    (pos : 0 < S.card) {f g : List L → L} (hf : Along 1 f) (hg : Along 1 g)
    (y : List Nat) (tail : List L) (len : tail.length = 2)
    (diff : f (Native.point y :: tail) ≠ g (Native.point y :: tail)) :
    lastTwo S f g y ≤ 2 * 729 * S.card := by
  have h := along_count S Native.encoding inside tail
    (hf.restrict (Native.point y)) (hg.restrict (Native.point y)) diff
  rw [len,pow_succ S.card 1,pow_one,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h pos

private theorem mixed_bound (S : Finset (List Nat)) (inside : S ⊆ D)
    (pos : 0 < S.card) (Y : Finset (List Nat)) (sub : Y ⊆ S)
    {f g : List L → L} (hf : Along 1 f) (hg : Along 1 g)
    (b : L) (tail : List L) (len : tail.length = 2)
    (diff : f (b::tail) ≠ g (b::tail)) :
    (∑ y ∈ Y, lastTwo S f g y) ≤ 729 * S.card^2 + Y.card * (2*729*S.card) := by
  let bad := fun y => f (Native.point y :: tail) = g (Native.point y :: tail)
  have root : (Y.filter bad).card ≤ 729 := one_step Y Native.encoding (sub.trans inside) hf hg b tail diff
  calc
    _ ≤ ∑ y ∈ Y, ((if bad y then S.card^2 else 0) + 2*729*S.card) := by
      refine sum_le_sum fun y _ => ?_
      by_cases hit : bad y
      · rw [ite_eq_left hit]
        exact (last_two_ceiling S f g y).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right hit,zero_add]
        exact last_two_bound S inside pos hf hg y tail len hit
    _ = (Y.filter bad).card * S.card^2 + Y.card * (2*729*S.card) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
      simp only [smul_eq_mul]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ root) (Nat.le_refl _)

/-- With x fixed and the residual nonzero, even a prescribed two-word
prefix of y requires no randomness assumption for those two words. -/
theorem slice_le (a : Head) (x : List Nat) (Y : Finset (List Nat)) (sub : Y ⊆ D)
    (live : ¬ collapse a x) :
    sliceCount a x Y ≤ 729 * D.card^2 + Y.card * (2*729*D.card) := by
  have witness : ∃ bs : List Bool, bs.length = 3 ∧
      ¬ pointHit a.ctx a.frame (Native.point x :: vertex bs) := by
    by_contra absent
    apply live
    intro bs len
    by_contra hit
    exact absent ⟨bs,len,hit⟩
  obtain ⟨bs,len,ne⟩ := witness
  cases bs with
  | nil => simp at len
  | cons b bs =>
    have short : (vertex (K := L) bs).length = 2 := by
      rw [vertex,List.length_map]
      exact Nat.succ.inj len
    rw [slice_sum]
    have pos : 0 < D.card := by
      rw [D,NativeSampler.size,NativeSampler.ext6_scale]
      exact Nat.pow_pos (by decide)
    exact mixed_bound D (fun _ h => h) pos Y sub
      ((interp_degree (polySent a)).restrict (Native.point x))
      ((interp_degree (polyReal a)).restrict (Native.point x))
      (if b then 1 else 0) (vertex bs) short ne

#print axioms slice_linear
#print axioms slice_equal
#print axioms slice_after
#print axioms collapse_line
#print axioms slice_sum
#print axioms last_two_ceiling
#print axioms last_two_bound
#print axioms mixed_bound
#print axioms slices_total
#print axioms collapse_iff
#print axioms collapse_card
#print axioms slice_ceiling
#print axioms slice_le
end

/-! Keep the earlier journal fixed. A second digest is read at the
eight raw output words of the first. Its key is fixed on each
first-answer fiber, including when that key returns to the journal
or is the first address itself. -/
section
open DenseJournal (Call Checked)
open DenseEightKeys (keys)

variable {α : Type} {m : Nat} {q : Call α} {k : Words}

theorem single_price (ok : Checked m q) (H : Oracle) (len : k.length = 8)
    (fresh : k ∉ keys (q H).log) (B : Finset Block) :
    ((DenseJournal.tables m q H).filter fun t => oracle t k ∈ B).card * (2^32)^8 ≤
      B.card * (DenseJournal.tables m q H).card := by
  let C := B.image (fun d : Block => List.ofFn d)
  have incl : ((DenseJournal.tables m q H).filter fun t => oracle t k ∈ B) ⊆
      (DenseJournal.tables m q H).filter fun t => List.ofFn (oracle t k) ∈ C := by
    intro t ht
    obtain ⟨mem,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,mem_image_of_mem (fun d : Block => List.ofFn d) h⟩
  have cap : C.card ≤ B.card := card_image_le
  exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans
    ((DenseCountReply.multiple ok H len fresh C).trans (Nat.mul_le_mul_right _ cap))

theorem jump_price (ok : Checked m q) (H : Oracle) (len : k.length = 8)
    (fresh : k ∉ keys (q H).log) :
    ((DenseJournal.tables m q H).filter fun t =>
      List.ofFn (oracle t k) ∈ keys (q H).log ++ [k]).card * (2^32)^8 ≤
      (keys (q H).log ++ [k]).toFinset.card * (DenseJournal.tables m q H).card := by
  let B := (keys (q H).log ++ [k]).toFinset
  have incl : ((DenseJournal.tables m q H).filter fun t =>
      List.ofFn (oracle t k) ∈ keys (q H).log ++ [k]) ⊆
      (DenseJournal.tables m q H).filter fun t => List.ofFn (oracle t k) ∈ B := by
    intro t ht
    obtain ⟨mem,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,List.mem_toFinset.mpr h⟩
  exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans
    (DenseCountReply.multiple ok H len fresh B)

def pairRead (G : Oracle) (k : Words) : Block × Block := (G k,G (List.ofFn (G k)))

namespace PairMass

theorem checked (ok : Checked m q) (len : k.length = 8) : Checked m (DenseCountReply.ask q k) :=
  DenseJournal.compose ok fun _ => DenseJournal.compose
    (DenseJournal.ordinary (by omega)) (fun _ => DenseJournal.constant ..)

theorem prior (q : Call α) (H : Oracle) (len : k.length = 8) :
    keys (DenseCountReply.ask q k H).log = keys (q H).log ++ [k] := by
  rw [DenseCountReply.shape]
  change keys ((q H).log ++ [.full k (H k)]) = _
  simp [DenseEightKeys.keys,DenseEightLog.keep,List.filter_append,DenseDriver.partialKey,len]

theorem mass (ok : Checked m q) (H : Oracle) (len : k.length = 8)
    (fresh : k ∉ keys (q H).log)
    (next : List.ofFn (H k) ∉ keys (q H).log ++ [k]) :
    (DenseJournal.tables m (DenseCountReply.ask (DenseCountReply.ask q k) (List.ofFn (H k))) H).card * (2^32)^16 =
      (DenseJournal.tables m q H).card := by
  have later : List.ofFn (H k) ∉ keys (DenseCountReply.ask q k H).log := by
    rw [prior q H len]
    exact next
  have first := DenseCountReply.price ok H (k := k) (by omega)
    (DenseCountReply.disjoint len fresh)
  have second := DenseCountReply.price (checked ok len) H (k := List.ofFn (H k)) (by simp)
    (DenseCountReply.disjoint List.length_ofFn later)
  rw [show 16 = 8+8 by rfl,pow_add,← Nat.mul_assoc,second,first]

theorem preserve {H G : Oracle} (same : q G = q H) (pair : pairRead G k = pairRead H k) :
    DenseCountReply.ask (DenseCountReply.ask q k) (List.ofFn (H k)) G = DenseCountReply.ask (DenseCountReply.ask q k) (List.ofFn (H k)) H := by
  unfold pairRead at pair
  obtain ⟨one,two⟩ := Prod.mk.inj pair
  rw [one] at two
  rw [DenseCountReply.classify,DenseCountReply.classify]
  exact ⟨⟨same,congrArg (fun b : Block => List.ofFn b) one⟩,
    congrArg (fun b : Block => List.ofFn b) two⟩

def eligible (m : Nat) (q : Call α) (H : Oracle) (k : Words) :=
  (DenseJournal.tables m q H).filter fun t =>
    List.ofFn (oracle t k) ∉ keys (q H).log ++ [k]

theorem one_pair (ok : Checked m q) (H : Oracle) (len : k.length = 8)
    (fresh : k ∉ keys (q H).log) (d : Block × Block) :
    ((eligible m q H k).filter fun t => pairRead (oracle t) k = d).card * (2^32)^16 ≤
      (DenseJournal.tables m q H).card := by
  let bucket := (eligible m q H k).filter fun t => pairRead (oracle t) k = d
  change bucket.card * _ ≤ _
  by_cases occurs : bucket.Nonempty
  · obtain ⟨u,hu⟩ := occurs
    obtain ⟨mem,val⟩ := mem_filter.mp hu
    obtain ⟨old,new⟩ := mem_filter.mp mem
    rw [DenseJournal.tables] at old
    have same := (mem_filter.mp old).2
    have incl : bucket ⊆ DenseJournal.tables m
        (DenseCountReply.ask (DenseCountReply.ask q k) (List.ofFn (oracle u k))) (oracle u) := by
      intro t ht
      obtain ⟨ht',vt⟩ := mem_filter.mp ht
      have enter := (mem_filter.mp ht').1
      rw [DenseJournal.tables] at enter ⊢
      exact mem_filter.mpr ⟨mem_univ _,preserve ((mem_filter.mp enter).2.trans same.symm)
        (vt.trans val.symm)⟩
    have pre : DenseJournal.tables m q (oracle u) = DenseJournal.tables m q H := by
      unfold DenseJournal.tables
      rw [same]
    have pay := mass ok (oracle u) len (by rw [same]; exact fresh) (by rw [same]; exact new)
    rw [pre] at pay
    exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans pay.le
  · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

end PairMass

theorem pair_price (ok : Checked m q) (H : Oracle) (len : k.length = 8)
    (fresh : k ∉ keys (q H).log) (B : Finset (Block × Block)) :
    ((DenseJournal.tables m q H).filter fun t =>
      List.ofFn (oracle t k) ∉ keys (q H).log ++ [k] ∧ pairRead (oracle t) k ∈ B).card *
        (2^32)^16 ≤ B.card * (DenseJournal.tables m q H).card := by
  have split : ((DenseJournal.tables m q H).filter fun t =>
      List.ofFn (oracle t k) ∉ keys (q H).log ++ [k] ∧ pairRead (oracle t) k ∈ B) =
      (PairMass.eligible m q H k).filter fun t => pairRead (oracle t) k ∈ B := by
    ext t
    simp only [PairMass.eligible,mem_filter,and_assoc]
  rw [split,← sum_card_fiberwise_eq_card_filter,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ B, (DenseJournal.tables m q H).card := by
      exact sum_le_sum fun d _ => PairMass.one_pair ok H len fresh d
    _ = _ := by simp

#print axioms single_price
#print axioms jump_price
#print axioms PairMass.checked
#print axioms PairMass.prior
#print axioms PairMass.mass
#print axioms PairMass.preserve
#print axioms PairMass.one_pair
#print axioms pair_price
end

/-! The two free digests can be counted in the reduced domain.
Counting over three arbitrary raw digests instead gives the original
four-coordinate product count. Later we transfer it with exact weights. -/

abbrev Triple := List Nat × List Nat × List Nat

def wins (a : Head) (x : List Nat) (t : Triple) : Prop :=
  pointHit a.ctx a.frame [Native.point x,Native.point t.1,Native.point t.2.1,Native.point t.2.2]

def favorable (a : Head) (b : Block) : Finset (Block × Block) :=
  univ.filter fun p => wins a (firstX b) (trip b p)

theorem favorable_iff (a : Head) (b : Block) (p : Block × Block) :
    p ∈ favorable a b ↔ wins a (firstX b) (trip b p) := by
  rw [favorable,mem_filter,and_iff_right (mem_univ _)]

theorem pair_ceiling (a : Head) (b : Block) : (favorable a b).card ≤ volume^2 :=
  (card_filter_le _ _).trans two_card.le

theorem restricted_count (a : Head) (b : Block) :
    (favorable a b).card ≤ sliceCount a (firstX b) (possibleY b) := by
  let T := (possibleY b ×ˢ (D ×ˢ D)).filter (wins a (firstX b))
  have eq : T.card = sliceCount a (firstX b) (possibleY b) := by
    simp only [T,Finset.card_filter,Finset.sum_product,wins,sliceCount]
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun z _ => ?_
    refine sum_congr rfl fun w _ => ?_
    exact congrArg (fun d : Decidable (pointHit a.ctx a.frame [Native.point (firstX b), Native.point y, Native.point z, Native.point w]) => @ite Nat _ d 1 0) (Subsingleton.elim _ _)
  rw [← eq]
  exact card_le_card_of_injOn (trip b) (fun p hp =>
    mem_filter.mpr ⟨trip_mem b p,(favorable_iff a b p).mp hp⟩) (trip_injective b).injOn


theorem noncollapsed (a : Head) (b : Block) (live : ¬ collapse a (firstX b)) :
    (favorable a b).card ≤ 729 * D.card^2 + (2^32)^4 * (2*729*D.card) := by
  have useCard (k z y u : Nat) (eq : y = (2^32)^4)
      (inc : k ≤ z) (bd : z ≤ 729 * u^2 + y * (2*729*u)) :
      k ≤ 729 * u^2 + (2^32)^4 * (2*729*u) := by
    subst y
    exact inc.trans bd
  exact useCard (favorable a b).card (sliceCount a (firstX b) (possibleY b))
    (possibleY b).card D.card (possibleY_card b) (restricted_count a b)
      (slice_le a (firstX b) (possibleY b) (possibleY_sub b) live)

theorem collapse_full (a : Head) (b : Block) (dead : collapse a (firstX b)) :
    (favorable a b).card = volume^2 := by
  have all : favorable a b = univ := by
    ext p
    simp only [favorable_iff,mem_univ,iff_true]
    exact (collapse_iff a (firstX b)).mp dead
      [Native.point (trip b p).1,Native.point (trip b p).2.1,Native.point (trip b p).2.2] rfl
  rw [all,two_card]

theorem collapse_blocks (a : Head) (wrong : wrongFrame a) :
    (univ.filter fun b : Block => collapse a (firstX b)).card ≤ 729 * (2^32)^2 := by
  let X := D.filter (collapse a)
  have eq : (univ.filter fun b : Block => collapse a (firstX b)) =
      univ.filter fun b : Block => firstX b ∈ X := by
    ext b
    simp only [X,mem_filter,and_iff_right (firstX_mem b)]
  rw [eq,← sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _ ∈ X, (2^32)^2 := sum_le_sum fun x _ => firstX_count x
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (collapse_card a wrong)

def fullSet (a : Head) :=
  (D ×ˢ (D ×ˢ (D ×ˢ D))).filter fun z => wins a z.1 z.2

theorem full_count (a : Head) : (fullSet a).card = pointCount a.ctx a.frame := by
  rw [← slices_total]
  unfold fullSet
  rw [Finset.card_filter,Finset.sum_product]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_product,wins,sliceCount]
  refine sum_congr rfl fun y _ => ?_
  refine sum_congr rfl fun z _ => ?_
  refine sum_congr rfl fun w _ => ?_
  exact congrArg (fun d : Decidable (pointHit a.ctx a.frame [Native.point x, Native.point y, Native.point z, Native.point w]) => @ite Nat _ d 1 0) (Subsingleton.elim _ _)

theorem transfer_count (a : Head) :
    (∑ b : Block, (favorable a b).card) ≤ pointCount a.ctx a.frame := by
  let A := ((univ : Finset Block) ×ˢ (univ : Finset (Block × Block))).filter
    fun p => p.2 ∈ favorable a p.1
  have left : A.card = ∑ b : Block, (favorable a b).card := by
    unfold A
    rw [card_filter,sum_product]
    refine sum_congr rfl fun b _ => ?_
    change (∑ p : Block × Block, if p ∈ favorable a b then 1 else 0) = _
    rw [← card_filter]
    have eq : (univ.filter fun p => p ∈ favorable a b) = favorable a b := by
      ext p
      rw [mem_filter,and_iff_right (mem_univ _)]
    rw [eq]
  rw [← left,← full_count]
  refine card_le_card_of_injOn (fun z : Block × Block × Block => (firstX z.1,trip z.1 z.2))
    ?_ all_injective.injOn
  intro z hz
  exact mem_filter.mpr ⟨all_mem z,(favorable_iff a z.1 z.2).mp (mem_filter.mp hz).2⟩

theorem product_limit (a : Head) (wrong : wrongFrame a) :
    pointCount a.ctx a.frame ≤ 4 * 729 * (2^192)^3 := by
  have h := point_count a.ctx a.frame wrong
  rw [pow_succ (2^192 : Nat) 3,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))


theorem scales : D.card = 2^192 ∧ volume^3 = (2^192)^4 ∧
    volume^2 = (2^32)^4 * D.card^2 := by
  have six : D.card = 2^192 := (NativeSampler.size _).trans NativeSampler.ext6_scale
  refine ⟨six,?_,?_⟩
  · rw [volume,← pow_mul,← pow_mul,← pow_mul]
  · have width : D.card = (2^32)^6 := by
      rw [D,NativeSampler.size,NativeSampler.limit]
    rw [width,volume_sq,← pow_mul (2^32 : Nat) 6 2,← pow_add]

theorem raw_rate (a : Head) (wrong : wrongFrame a) :
    (∑ b : Block, (favorable a b).card) * 2^192 ≤ 4 * 729 * volume^3 := by
  rw [scales.2.1]
  exact (Nat.mul_le_mul_right _ (transfer_count a)).trans (point_count a.ctx a.frame wrong)

attribute [local irreducible] favorable

#print axioms favorable_iff
#print axioms pair_ceiling
#print axioms restricted_count
#print axioms noncollapsed
#print axioms collapse_full
#print axioms collapse_blocks
#print axioms full_count
#print axioms transfer_count
#print axioms product_limit
#print axioms scales
#print axioms raw_rate

/-! Make two cuts in the earlier checked computation. Both include
the caller's entire initial log, including failed or abandoned attempts.
The header and nonce addresses may have been probed already. -/

structure Gate where
  src : Head
  work : Seed

def Gate.key (g : Gate) : Words := List.ofFn g.work

theorem gate_width (g : Gate) : g.key.length = 8 := List.length_ofFn

def nonceKey (a : Head) (H : Oracle) : Words :=
  List.ofFn (DenseJournal.read a.initial H).value ++ [a.lo,a.hi]

def sourceGate (a : Head) (H : Oracle) : Gate :=
  ⟨a,(DenseJournal.read (nonceKey a H) H).value⟩

def startGate (a : Head) : Call (Option Gate) :=
  nextCall (DenseJournal.read a.initial) fun seed =>
  nextCall (DenseJournal.read (List.ofFn seed ++ [a.lo,a.hi])) fun d =>
  DenseJournal.fixed (some (Gate.mk a d))

def startIf (m : Nat) : Option Head → Call (Option Gate)
  | none => DenseJournal.fixed none
  | some a => if a.initial.length ≤ m+10 then startGate a else DenseJournal.fixed none

def before (m : Nat) (p : Call (Option Head)) := nextCall p (startIf m)

structure Fixed where
  src : Head
  cv : Block

def mix (a : Head) (d : Block) : Block :=
  (DenseGkrPosted.introSeed ⟨Array.ofFn d⟩ a.frame).get

def getLookup : Option Gate → Call (Option Fixed)
  | none => DenseJournal.fixed none
  | some g =>
    nextCall (DenseJournal.read g.key) fun d =>
      DenseJournal.fixed (some (Fixed.mk g.src (DenseGkrPosted.introSeed d g.src.frame).get))

def known (q : Call (Option Gate)) := nextCall q getLookup

variable {m : Nat} {p : Call (Option Head)} {q : Call (Option Gate)}

theorem start_checked (a : Head) (room : a.initial.length ≤ m+10) :
    Checked m (startGate a) := by
  unfold startGate
  apply DenseJournal.compose (DenseJournal.ordinary room)
  intro seed
  have ten : (List.ofFn seed ++ [a.lo,a.hi]).length ≤ m+10 := by
    rw [List.length_append,List.length_ofFn]
    change 8 + 2 ≤ m+10
    omega
  exact DenseJournal.compose (DenseJournal.ordinary ten)
    (fun d => DenseJournal.constant m (some (Gate.mk a d)))

theorem before_checked (ok : Checked m p) : Checked m (before m p) := by
  unfold before
  apply DenseJournal.compose ok
  intro x
  cases x with
  | none => exact DenseJournal.constant m none
  | some a =>
    rw [startIf]
    split
    · exact start_checked a (by assumption)
    · exact DenseJournal.constant m none

theorem known_checked (ok : Checked m q) : Checked m (known q) := by
  unfold known
  apply DenseJournal.compose ok
  intro x
  cases x with
  | none => exact DenseJournal.constant m none
  | some g =>
    rw [getLookup]
    apply DenseJournal.compose (DenseJournal.ordinary (by rw [gate_width]; omega))
    intro d
    exact DenseJournal.constant ..

theorem gate_at {H : Oracle} {a : Head} (issued : (p H).value = some a)
    (room : a.initial.length ≤ m+10) :
    before m p H = ⟨some (sourceGate a H),(p H).log ++
      [.full a.initial (H a.initial),.full (nonceKey a H) (H (nonceKey a H))]⟩ := by
  simp only [before,nextCall,issued,startIf,ite_eq_left room]
  all_goals rfl

theorem gate_stop {H : Oracle}
    (stop : (p H).value = none ∨ ∃ a, (p H).value = some a ∧ ¬ a.initial.length ≤ m+10) :
    before m p H = ⟨none,(p H).log⟩ := by
  rcases stop with stop | ⟨a,issued,wide⟩
  · simp only [before,nextCall,stop,startIf,DenseJournal.fixed,List.append_nil]
  · simp only [before,nextCall,issued,startIf,ite_eq_right wide,DenseJournal.fixed,List.append_nil]

theorem known_at {H : Oracle} {g : Gate} (atG : (q H).value = some g) :
    known q H = ⟨some (Fixed.mk g.src (mix g.src (H g.key))),
      (q H).log ++ [.full g.key (H g.key)]⟩ := by
  simp only [known,nextCall,atG,getLookup]
  all_goals rfl

theorem known_stop {H : Oracle} (atG : (q H).value = none) :
    known q H = ⟨none,(q H).log⟩ := by
  simp only [known,nextCall,atG,getLookup,DenseJournal.fixed,List.append_nil]

theorem known_keys {H : Oracle} {g : Gate} (atG : (q H).value = some g) :
    keys (known q H).log = keys (q H).log ++ [g.key] := by
  rw [known_at atG]
  change keys ((q H).log ++ [.full g.key (H g.key)]) = _
  rw [DenseFirstPopulation.keys_append]
  have single : keys [.full g.key (H g.key)] = [g.key] := by
    simp [DenseEightKeys.keys,DenseEightLog.keep,DenseDriver.partialKey,gate_width]
  rw [single]

/-- For the actual header, neither input before the lookup has width
eight. The earlier address pool therefore comes entirely from p. -/
theorem gate_keys {H : Oracle} {a : Head} (issued : (p H).value = some a)
    (room : a.initial.length ≤ m+10) (width : a.initial.length = 178) :
    keys (before m p H).log = keys (p H).log := by
  have ten : (nonceKey a H).length = 10 := by
    rewrite [nonceKey,List.length_append,List.length_ofFn]
    rfl
  rw [gate_at issued room]
  change keys ((p H).log ++ [.full a.initial (H a.initial),
    .full (nonceKey a H) (H (nonceKey a H))]) = _
  rw [DenseFirstPopulation.keys_append]
  have drop : keys [.full a.initial (H a.initial),
      .full (nonceKey a H) (H (nonceKey a H))] = [] := by
    simp [DenseEightKeys.keys,DenseEightLog.keep,DenseDriver.partialKey,width,ten]
  rw [drop,List.append_nil]

theorem before_stable (ok : Checked m p) (H G : Oracle)
    (fit : DenseDriver.Fits G (before m p H).log) :
    before m p G = before m p H := ((before_checked ok).replay H G fit).symm

theorem known_stable (ok : Checked m p) (H G : Oracle)
    (fit : DenseDriver.Fits G (known (before m p) H).log) :
    known (before m p) G = known (before m p) H :=
  ((known_checked (before_checked ok)).replay H G fit).symm

theorem gate_value {H : Oracle} {a : Head} (issued : (p H).value = some a)
    (room : a.initial.length ≤ m+10) :
    (before m p H).value = some (sourceGate a H) := by rw [gate_at issued room]

theorem fixed_value {H : Oracle} {a : Head} (issued : (p H).value = some a)
    (room : a.initial.length ≤ m+10) :
    (known (before m p) H).value = some (Fixed.mk a (pre a H).value.firstBlock.get) := by
  rewrite [known_at (gate_value issued room)]
  rfl

/-- The two final addresses are the eight words of the current chaining
value and the eight words actually returned at that address. -/
theorem history {H : Oracle} {a : Head} (issued : (p H).value = some a)
    (room : a.initial.length ≤ m+10) :
    let c := (pre a H).value
    let k := List.ofFn c.firstBlock
    let j := List.ofFn c.second
    (pause m p H).log = (known (before m p) H).log ++ [.full k (H k),.full j (H j)] := by
  intro c k j
  rw [pause_at m p H a issued room,pre_log,known_at (gate_value issued room),gate_at issued room]
  simp only [List.append_assoc]
  all_goals rfl

theorem pair_identity (a : Head) (H : Oracle) :
    let c := (pre a H).value
    pairRead H (List.ofFn c.firstBlock) = (c.second.get,c.third.get) := by
  intro c
  have u : c.second.get = H (List.ofFn c.firstBlock) := DenseCascade.lanes H (List.ofFn c.firstBlock)
  have v : c.third.get = H (List.ofFn c.second) := DenseCascade.lanes H (List.ofFn c.second)
  rewrite [pairRead,← u,← v]
  rfl

theorem decoded (a : Head) (H : Oracle) :
    let c := (pre a H).value
    pairRead H (List.ofFn c.firstBlock) ∈ favorable a c.firstBlock.get ↔
      pointHit a.ctx a.frame ((rawPoint c).map Native.point) := by
  intro c
  rewrite [pair_identity a H,favorable_iff,raw_lanes c]
  rfl

def occurs (x : DenseJournal.Entry (Option Fixed)) (H : Oracle) : Prop :=
  match x.value with
  | none => False
  | some s => wrongFrame s.src ∧ pairRead H (List.ofFn s.cv) ∈ favorable s.src s.cv

theorem point_iff (m : Nat) (p : Call (Option Head)) (H : Oracle) :
    pointAt m p H ↔ occurs (known (before m p) H) H := by
  constructor
  · rintro ⟨a,issued,room,wrong,hit⟩
    rw [occurs,fixed_value issued room]
    exact ⟨wrong,(decoded a H).mpr hit⟩
  · intro ev
    have live : (before m p H).value ≠ none := by
      intro empty
      rw [known_stop empty] at ev
      exact ev
    cases mark : (p H).value with
    | none =>
      exact False.elim (live (congrArg DenseJournal.Entry.value (gate_stop (m := m) (p := p) (H := H) (.inl mark))))
    | some a =>
      have room : a.initial.length ≤ m+10 := by
        by_contra wide
        exact live (congrArg DenseJournal.Entry.value
          (gate_stop (m := m) (p := p) (H := H) (.inr ⟨a,mark,wide⟩)))
      rw [occurs,fixed_value mark room] at ev
      exact ⟨a,mark,room,ev.1,(decoded a H).mp ev.2⟩

attribute [local irreducible] mix

#print axioms gate_width
#print axioms start_checked
#print axioms before_checked
#print axioms known_checked
#print axioms gate_at
#print axioms gate_stop
#print axioms known_at
#print axioms known_stop
#print axioms known_keys
#print axioms gate_keys
#print axioms before_stable
#print axioms known_stable
#print axioms gate_value
#print axioms fixed_value
#print axioms history
#print axioms pair_identity
#print axioms decoded
#print axioms point_iff

/-! A second price treats overlapping, reused and identical addresses
directly. Disallow raw replies incompatible with any earlier exposure
or with each other. Count the union of new cells exactly once.
Only the two proposed blocks and the prefix are used by this sum. -/

abbrev Journal := List DenseDriver.Exposure

def consistent (xs : Journal) (k : Words) (b : Block) :=
  (∀ d, DenseDriver.Exposure.full k d ∈ xs → b = d) ∧
  (∀ w, DenseDriver.Exposure.partialWord k w ∈ xs → b 0 = w)

def compatible (xs : Journal) (k : Words) (z : Block × Block) :=
  consistent xs k z.1 ∧ consistent xs (List.ofFn z.1) z.2 ∧
    (List.ofFn z.1 = k → z.2 = z.1)

theorem compatible_read {xs : Journal} {G : Oracle} (fit : DenseDriver.Fits G xs) (k : Words) :
    compatible xs k (pairRead G k) := by
  have agrees (j : Words) : consistent xs j (G j) :=
    ⟨fun d hd => fit (.full j d) hd,fun w hw => fit (.partialWord j w) hw⟩
  exact ⟨agrees k,agrees (List.ofFn (G k)),fun e => congrArg G e⟩

def widened (xs : Journal) (k j : Words) :=
  (DenseExposure.seen xs ∪ DenseCountReply.visit k) ∪ DenseCountReply.visit j

def added (xs : Journal) (k j : Words) :=
  (widened xs k j).card - (DenseExposure.seen xs).card

theorem added_le (xs : Journal) (k j : Words) : added xs k j ≤ 16 := by
  have h := card_union_le (DenseExposure.seen xs ∪ DenseCountReply.visit k)
    (DenseCountReply.visit j)
  have g := card_union_le (DenseExposure.seen xs) (DenseCountReply.visit k)
  rw [DenseCountReply.size j] at h
  rw [DenseCountReply.size k] at g
  unfold added widened
  omega

theorem added_eq (xs : Journal) (k j : Words) :
    added xs k j + (DenseExposure.seen xs).card = (widened xs k j).card := by
  apply Nat.sub_add_cancel
  apply card_le_card
  exact fun _ hx => mem_union.mpr (.inl (mem_union.mpr (.inl hx)))

def factorAt (xs : Journal) (k : Words) (z : Block × Block) :=
  if compatible xs k z then (2^32)^(16 - added xs k (List.ofFn z.1)) else 0

def pairSum (xs : Journal) (k : Words) (B : Finset (Block × Block)) :=
  ∑ z ∈ B, factorAt xs k z

section
open DenseCountReply (ask)
open DenseExposure (seen)
variable {α : Type} {c : Call α} {k j : Words}

theorem visits (c : Call α) (H : Oracle) (k j : Words) :
    seen (ask (ask c k) j H).log = widened (c H).log k j := by
  rw [DenseCountReply.shape,DenseCountReply.shape]
  simp only [DenseExposure.append,DenseExposure.cons,DenseExposure.empty,union_empty]
  all_goals rfl

theorem actual_mass (ok : Checked m c) (H : Oracle) (lk : k.length = 8) (lj : j.length = 8) :
    (DenseJournal.tables m (ask (ask c k) j) H).card *
      (2^32)^(added (c H).log k j) = (DenseJournal.tables m c H).card := by
  have deep := DenseJournal.mass (PairMass.checked (PairMass.checked ok lk) lj) H
  rw [visits,← added_eq,pow_add,← Nat.mul_assoc] at deep
  exact Nat.eq_of_mul_eq_mul_right (show 0 < (2^32 : Nat)^(seen (c H).log).card by positivity)
    (deep.trans (DenseJournal.mass ok H).symm)

private theorem scale_mass (n h u d : Nat) (size : n ≤ h)
    (mass : h * (2^32)^d = u) (le : d ≤ 16) :
    n * volume^2 ≤ (2^32)^(16-d) * u := by
  rw [volume_sq]
  refine (Nat.mul_le_mul_right _ size).trans (le_of_eq ?_)
  rw [← mass,Nat.mul_comm ((2^32)^(16-d)),Nat.mul_assoc,← pow_add,Nat.add_sub_of_le le]

theorem compatible_mass (ok : Checked m c) (H : Oracle) (lk : k.length = 8)
    (z : Block × Block) :
    ((DenseJournal.tables m c H).filter fun t => pairRead (oracle t) k = z).card * volume^2 ≤
      factorAt (c H).log k z * (DenseJournal.tables m c H).card := by
  let S := (DenseJournal.tables m c H).filter fun t => pairRead (oracle t) k = z
  change S.card * _ ≤ _
  by_cases live : S.Nonempty
  · obtain ⟨t,ht⟩ := live
    obtain ⟨mem,ans⟩ := mem_filter.mp ht
    have same : c (oracle t) = c H := (mem_filter.mp mem).2
    have fit : DenseDriver.Fits (oracle t) (c H).log := by
      rw [← same]
      exact ok.fits _
    have good : compatible (c H).log k z := by
      rw [← ans]
      exact compatible_read fit k
    let addr := List.ofFn (oracle t k)
    have sub : S ⊆ DenseJournal.tables m (ask (ask c k) addr) (oracle t) := by
      intro u hu
      obtain ⟨mu,au⟩ := mem_filter.mp hu
      have su : c (oracle u) = c H := (mem_filter.mp mu).2
      exact mem_filter.mpr ⟨mem_univ _,PairMass.preserve (su.trans same.symm) (au.trans ans.symm)⟩
    have mass := actual_mass ok (oracle t) lk (j := addr) List.length_ofFn
    have prev : DenseJournal.tables m c (oracle t) = DenseJournal.tables m c H := by
      unfold DenseJournal.tables
      rw [same]
    rw [same,prev] at mass
    have jumpEq : List.ofFn z.1 = addr := by rewrite [← ans]; rfl
    rw [factorAt,ite_eq_left good,jumpEq]
    exact scale_mass _ _ _ _ (card_le_card sub) mass (added_le _ _ _)
  · rw [not_nonempty_iff_eq_empty.mp live,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

theorem weighted_pairs (ok : Checked m c) (H : Oracle) (lk : k.length = 8)
    (B : Finset (Block × Block)) :
    ((DenseJournal.tables m c H).filter fun t => pairRead (oracle t) k ∈ B).card * volume^2 ≤
      pairSum (c H).log k B * (DenseJournal.tables m c H).card := by
  rw [← sum_card_fiberwise_eq_card_filter,pairSum,sum_mul,sum_mul]
  exact sum_le_sum fun z _ => compatible_mass ok H lk z

end

#print axioms compatible_read
#print axioms added_le
#print axioms added_eq
#print axioms visits
#print axioms actual_mass
#print axioms scale_mass
#print axioms compatible_mass
#print axioms weighted_pairs

/-! Price the last two reads. Reentry at the first key is charged in
full. For a fresh first key only the distinct earlier addresses and
the first key itself can cause a return at the second request. -/

def charge (a : Head) (b : Block) (ks : List Words) : Nat :=
  if List.ofFn b ∈ ks then volume^2 else
    min (volume^2) ((favorable a b).card + (ks ++ [List.ofFn b]).toFinset.card * volume)

def afterCost (x : DenseJournal.Entry (Option Fixed)) : Nat :=
  match x.value with
  | none => 0
  | some s =>
    if wrongFrame s.src then
      min (charge s.src s.cv (keys x.log))
        (pairSum x.log (List.ofFn s.cv) (favorable s.src s.cv))
    else 0

theorem charge_le (a : Head) (b : Block) (ks : List Words) : charge a b ks ≤ volume^2 := by
  unfold charge
  split
  · exact Nat.le_refl _
  · exact min_le_left _ _

theorem charge_live (a : Head) (b : Block) (ks : List Words)
    (new : List.ofFn b ∉ ks) (live : ¬ collapse a (firstX b)) :
    charge a b ks ≤ (729 * D.card^2 + (2^32)^4 * (2*729*D.card)) + (ks ++ [List.ofFn b]).toFinset.card * volume := by
  rw [charge,ite_eq_right new]
  exact (min_le_right _ _).trans (Nat.add_le_add (noncollapsed a b live) (Nat.le_refl _))

theorem charge_dead (a : Head) (b : Block) (ks : List Words)
    (dead : collapse a (firstX b)) : charge a b ks = volume^2 := by
  unfold charge
  split
  · rfl
  · rw [collapse_full a b dead,Nat.min_eq_left (Nat.le_add_right _ _)]

private theorem joined (n h u v s d : Nat)
    (sub : n ≤ u+v) (left : u * volume^2 ≤ s * h) (right : v * volume ≤ d * h) :
    n * volume^2 ≤ (s + d * volume) * h := by
  have r : v * volume^2 ≤ d * volume * h := by
    rw [pow_two,← Nat.mul_assoc,Nat.mul_right_comm d volume h]
    exact Nat.mul_le_mul_right _ right
  exact (Nat.mul_le_mul_right _ sub).trans (by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add left r)

private theorem clamp (e t x y : Nat) (hx : e ≤ x * t) (hy : e ≤ y * t) :
    e ≤ min x y * t := by
  rcases le_total x y with le | le
  · rw [min_eq_left le]
    exact hx
  · rw [min_eq_right le]
    exact hy

theorem paid_pair {α : Type} {c : Call α} (ok : Checked m c) (H : Oracle)
    (a : Head) (b : Block) :
    ((DenseJournal.tables m c H).filter fun t =>
      pairRead (oracle t) (List.ofFn b) ∈ favorable a b).card * volume^2 ≤
      charge a b (keys (c H).log) * (DenseJournal.tables m c H).card := by
  let k := List.ofFn b
  let T := DenseJournal.tables m c H
  let B := favorable a b
  let ks := keys (c H).log
  let E := T.filter fun t => pairRead (oracle t) k ∈ B
  have full : E.card * volume^2 ≤ volume^2 * T.card := by
    rw [Nat.mul_comm (volume^2) T.card]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  by_cases old : k ∈ ks
  · rw [charge,ite_eq_left old]
    exact full
  let A := T.filter fun t => List.ofFn (oracle t k) ∉ ks ++ [k] ∧ pairRead (oracle t) k ∈ B
  let R := T.filter fun t => List.ofFn (oracle t k) ∈ ks ++ [k]
  have sub : E ⊆ A ∪ R := by
    intro t ht
    obtain ⟨mem,hit⟩ := mem_filter.mp ht
    by_cases prev : List.ofFn (oracle t k) ∈ ks ++ [k]
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem,prev⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,prev,hit⟩))
  have len : k.length = 8 := List.length_ofFn
  have free : A.card * volume^2 ≤ B.card * T.card := by
    rw [volume_sq]
    exact pair_price ok H len old B
  have back : R.card * volume ≤ (ks ++ [k]).toFinset.card * T.card := by
    rw [volume]
    exact jump_price ok H len old
  rw [charge,ite_eq_right old]
  have other := joined _ _ _ _ _ _ ((card_le_card sub).trans (card_union_le A R)) free back
  exact clamp _ _ _ _ full other

theorem paid_fixed {c : Call (Option Fixed)} (ok : Checked m c) (H : Oracle) :
    ((DenseJournal.tables m c H).filter fun t => occurs (c (oracle t)) (oracle t)).card *
      volume^2 ≤ afterCost (c H) * (DenseJournal.tables m c H).card := by
  have same (t : Blocks.Table m) (mem : t ∈ DenseJournal.tables m c H) :
      c (oracle t) = c H := (mem_filter.mp mem).2
  let S := (DenseJournal.tables m c H).filter fun t => occurs (c (oracle t)) (oracle t)
  have vac (off : ∀ G, ¬ occurs (c H) G) : S.card * volume^2 ≤
      afterCost (c H) * (DenseJournal.tables m c H).card := by
    have empty : S = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro t ht
      rw [same t ht]
      exact off (oracle t)
    rw [empty,card_empty,Nat.zero_mul]
    exact Nat.zero_le _
  cases state : (c H).value with
  | none =>
    apply vac
    intro G
    rw [occurs,state]
    exact id
  | some s =>
    by_cases wrong : wrongFrame s.src
    · have sub : S ⊆ (DenseJournal.tables m c H).filter fun t =>
          pairRead (oracle t) (List.ofFn s.cv) ∈ favorable s.src s.cv := by
        intro t ht
        obtain ⟨mem,hit⟩ := mem_filter.mp ht
        rw [same t mem,occurs,state] at hit
        exact mem_filter.mpr ⟨mem,hit.2⟩
      simp only [afterCost,state,ite_eq_left wrong]
      refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
      exact clamp _ _ _ _ (paid_pair ok H s.src s.cv)
        (weighted_pairs ok H (k := List.ofFn s.cv) List.length_ofFn (favorable s.src s.cv))
    · apply vac
      intro G ev
      rw [occurs,state] at ev
      exact wrong ev.1

#print axioms charge_le
#print axioms charge_live
#print axioms charge_dead
#print axioms joined
#print axioms clamp
#print axioms paid_pair
#print axioms paid_fixed

/-! A finite partition lemma with weights on both sides. In particular
the second pass below sums the first pass's charges, not a conditional
probability on the successful executions. -/

theorem by_history {α : Type} (c : Call α) (F G : Oracle → Nat)
    (bound : ∀ H, (∑ t ∈ DenseJournal.tables m c H, F (oracle t)) ≤
        ∑ t ∈ DenseJournal.tables m c H, G (oracle t)) :
    (∑ t : Blocks.Table m, F (oracle t)) ≤ ∑ t : Blocks.Table m, G (oracle t) := by
  let r := fun t : Blocks.Table m => c (oracle t)
  have maps : ∀ t ∈ univ, r t ∈ DenseJournal.paths m c :=
    fun t _ => mem_image_of_mem r (mem_univ t)
  rw [← sum_fiberwise_of_maps_to maps (fun t => F (oracle t)),
      ← sum_fiberwise_of_maps_to maps (fun t => G (oracle t))]
  apply sum_le_sum
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact bound (oracle u)

theorem charge_sum {c : Call (Option Fixed)} (ok : Checked m c) :
    (univ.filter fun t : Blocks.Table m => occurs (c (oracle t)) (oracle t)).card *
        volume^2 ≤ ∑ t : Blocks.Table m, afterCost (c (oracle t)) := by
  let fee := fun H => if occurs (c H) H then volume^2 else 0
  have localBound (H : Oracle) :
      (∑ t ∈ DenseJournal.tables m c H, fee (oracle t)) ≤
      ∑ t ∈ DenseJournal.tables m c H, afterCost (c (oracle t)) := by
    unfold fee
    rw [← sum_filter,sum_const,smul_eq_mul]
    refine (paid_fixed ok H).trans ?_
    rw [Nat.mul_comm]
    apply le_of_eq
    symm
    apply sum_const_nat
    intro t ht
    exact congrArg afterCost (mem_filter.mp ht).2
  have all := by_history (m := m) c fee (fun H => afterCost (c H)) localBound
  unfold fee at all
  rw [← sum_filter,sum_const,smul_eq_mul] at all
  exact all

theorem point_after (ok : Checked m p) :
    (univ.filter fun t : Blocks.Table m => pointAt m p (oracle t)).card * volume^2 ≤
      ∑ t : Blocks.Table m, afterCost (known (before m p) (oracle t)) := by
  have eq : (univ.filter fun t : Blocks.Table m => pointAt m p (oracle t)) =
      univ.filter fun t : Blocks.Table m =>
        occurs (known (before m p) (oracle t)) (oracle t) := by
    ext t
    rw [mem_filter,mem_filter,point_iff]
  rw [eq]
  exact charge_sum (known_checked (before_checked ok))

theorem one_weight {α : Type} {c : Call α} (ok : Checked m c) (H : Oracle)
    {k : Words} (len : k.length = 8) (fresh : k ∉ keys (c H).log) (fee : Block → Nat) :
    (∑ t ∈ DenseJournal.tables m c H, fee (oracle t k)) * volume ≤
    (∑ d : Block, fee d) * (DenseJournal.tables m c H).card := by
  let r := fun t : Blocks.Table m => oracle t k
  have all : ∀ t ∈ DenseJournal.tables m c H, r t ∈ (univ : Finset Block) :=
    fun t _ => mem_univ _
  change (∑ t ∈ DenseJournal.tables m c H, fee (r t)) * _ ≤ _
  rw [← sum_fiberwise_of_maps_to' all fee,sum_mul,sum_mul]
  apply sum_le_sum
  intro d _
  have one := single_price ok H len fresh {d}
  simp only [mem_singleton,card_singleton,one_mul] at one
  rw [sum_const,smul_eq_mul,Nat.mul_comm _ (fee d),Nat.mul_assoc,volume]
  exact Nat.mul_le_mul_left _ one

/-- ks already contains the lookup address in these two definitions. -/
def amount (a : Head) (ks : List Words) (d : Block) :=
  if wrongFrame a then charge a (mix a d) ks else 0

def freshCost (a : Head) (ks : List Words) := ∑ d : Block, amount a ks d

def fromDigest (xs : Journal) (g : Gate) (d : Block) :=
  afterCost ⟨some (Fixed.mk g.src (mix g.src d)),xs ++ [.full g.key d]⟩

theorem digest_bound (xs : Journal) (g : Gate) (d : Block) :
    fromDigest xs g d ≤ amount g.src (keys xs ++ [g.key]) d := by
  have add : keys (xs ++ [.full g.key d]) = keys xs ++ [g.key] := by
    rw [DenseFirstPopulation.keys_append]
    simp [DenseEightKeys.keys,DenseEightLog.keep,DenseDriver.partialKey,gate_width]
  simp only [fromDigest,afterCost,amount,add]
  split
  · exact min_le_left _ _
  · exact Nat.le_refl _

theorem lookup_bound (xs : Journal) (g : Gate) :
    (∑ d : Block, fromDigest xs g d) ≤ freshCost g.src (keys xs ++ [g.key]) :=
  sum_le_sum fun d _ => digest_bound xs g d

def beforeCost (q : Call (Option Gate)) (H : Oracle) : Nat :=
  match (q H).value with
  | none => 0
  | some g =>
    if g.key ∈ keys (q H).log then afterCost (known q H) * volume
    else ∑ d : Block, fromDigest (q H).log g d

theorem amount_at {H : Oracle} {g : Gate} (atG : (q H).value = some g) :
    afterCost (known q H) = fromDigest (q H).log g (H g.key) := by
  rewrite [known_at atG]
  rfl

theorem move_cut (ok : Checked m q) (H : Oracle) :
    (∑ t ∈ DenseJournal.tables m q H, afterCost (known q (oracle t)) * volume) ≤
      ∑ t ∈ DenseJournal.tables m q H, beforeCost q (oracle t) := by
  let T := DenseJournal.tables m q H
  have same (t : Blocks.Table m) (ht : t ∈ T) : q (oracle t) = q H := (mem_filter.mp ht).2
  cases state : (q H).value with
  | none =>
    apply sum_le_sum
    intro t ht
    have stop : (q (oracle t)).value = none := by rw [same t ht,state]
    simp only [known_stop stop,afterCost,Nat.zero_mul,beforeCost,stop,le_refl]
  | some g =>
    by_cases old : g.key ∈ keys (q H).log
    · apply sum_le_sum
      intro t ht
      simp only [beforeCost,same t ht,state,ite_eq_left old,le_refl]
    let fee := fromDigest (q H).log g
    have left : (∑ t ∈ T, afterCost (known q (oracle t)) * volume) =
        (∑ t ∈ T, fee (oracle t g.key)) * volume := by
      rw [sum_mul]
      refine sum_congr rfl fun t ht => ?_
      have atG : (q (oracle t)).value = some g := by rw [same t ht,state]
      rw [amount_at atG,same t ht]
    have right : (∑ t ∈ T, beforeCost q (oracle t)) = (∑ d, fee d) * T.card := by
      rw [Nat.mul_comm]
      apply sum_const_nat
      intro t ht
      simp only [beforeCost,same t ht,state,ite_eq_right old]
      all_goals rfl
    rw [left,right]
    exact one_weight ok H (gate_width g) old fee

/-- All quantities on the right are evaluated over the same original
table population. For an already exposed lookup keep the realized
post-lookup charge instead of resampling the input of the chain. -/
theorem point_price (ok : Checked m p) :
    (univ.filter fun t : Blocks.Table m => pointAt m p (oracle t)).card * volume^3 ≤
    ∑ t : Blocks.Table m, beforeCost (before m p) (oracle t) := by
  let q := before m p
  have totals := by_history (m := m) q (fun H => afterCost (known q H) * volume)
    (beforeCost q) (move_cut (before_checked ok))
  rw [pow_succ volume 2,← Nat.mul_assoc]
  have h := Nat.mul_le_mul_right volume (point_after ok)
  rw [sum_mul] at h
  exact h.trans totals

theorem entry_price (ok : Checked m p) (later : Blocks.Table m → Prop) :
    (univ.filter fun t : Blocks.Table m => erased m p (oracle t) ∧ later t).card *
        2^209 * volume^3 ≤
      (∑ t : Blocks.Table m, beforeCost (before m p) (oracle t)) * 2^209 +
      ((∑ t : Blocks.Table m, bill (pause m p (oracle t))) * 2^17) * volume^3 := by
  have h := Nat.mul_le_mul_right (volume^3) (erased_price ok later)
  rw [Nat.add_mul,Nat.mul_right_comm (univ.filter fun t : Blocks.Table m =>
    pointAt m p (oracle t)).card (2^209) (volume^3)] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (point_price ok)) (Nat.le_refl _))

#print axioms by_history
#print axioms charge_sum
#print axioms point_after
#print axioms one_weight
#print axioms digest_bound
#print axioms lookup_bound
#print axioms amount_at
#print axioms move_cut
#print axioms point_price
#print axioms entry_price

/-! Transfer to the lookup input. The following are counts of finite
sets for the specified frame. The parameter r truncates multiplicities
for an inequality, not the experiment. Every input above the truncation
is still paid for. No injectivity of the seeded operation is assumed. -/

def multiplicity (a : Head) (b : Block) :=
  (univ.filter fun d : Block => mix a d = b).card

def excess (a : Head) (r : Nat) := ∑ b : Block, (multiplicity a b - r)

def pool (ks : List Words) := ks.toFinset.card
def jump (ks : List Words) := (pool ks + 1) * volume

theorem extend_pool (ks : List Words) (k : Words) :
    (ks ++ [k]).toFinset.card ≤ pool ks + 1 := by
  rw [List.toFinset_append]
  exact (card_union_le _ _).trans (by simp [pool])

theorem address_count (ks : List Words) :
    (univ.filter fun b : Block => List.ofFn b ∈ ks).card ≤ pool ks := by
  unfold pool
  exact card_le_card_of_injOn (fun b : Block => List.ofFn b)
    (fun _ h => List.mem_toFinset.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ eq => List.ofFn_injective eq)

theorem raw_charge (a : Head) (b : Block) (ks : List Words) :
    charge a b ks ≤ (if List.ofFn b ∈ ks then volume^2 else 0) +
      (favorable a b).card + jump ks := by
  by_cases old : List.ofFn b ∈ ks
  · rw [ite_eq_left old]
    exact ((charge_le a b ks).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · rw [ite_eq_right old,zero_add,charge,ite_eq_right old]
    exact (min_le_right _ _).trans
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (extend_pool ks _)))

theorem raw_total (a : Head) (ks : List Words) :
    (∑ b : Block, charge a b ks) ≤
      pool ks * volume^2 + pointCount a.ctx a.frame + volume * jump ks := by
  calc
    _ ≤ ∑ b : Block, ((if List.ofFn b ∈ ks then volume^2 else 0) +
        (favorable a b).card + jump ks) := sum_le_sum fun b _ => raw_charge a b ks
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,block_card]
      simp only [smul_eq_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (address_count ks))
        (transfer_count a)) (Nat.le_refl _)

theorem weight_identity (a : Head) (fee : Block → Nat) :
    (∑ d : Block, fee (mix a d)) = ∑ b : Block, multiplicity a b * fee b := by
  have maps : ∀ d ∈ univ, mix a d ∈ (univ : Finset Block) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to' maps fee]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_const,smul_eq_mul,multiplicity]

theorem fresh_identity (a : Head) (ks : List Words) (wrong : wrongFrame a) :
    freshCost a ks = ∑ b : Block, multiplicity a b * charge a b ks := by
  simp only [freshCost,amount,ite_eq_left wrong]
  exact weight_identity a (fun b => charge a b ks)

theorem weight_total (a : Head) : (∑ b : Block, multiplicity a b) = volume := by
  have h := weight_identity a (fun _ => 1)
  rw [sum_const,block_card,smul_eq_mul,mul_one] at h
  simp only [mul_one] at h
  exact h.symm

/-- At truncation one the excess is exactly the count of additional
inputs beyond one representative of each attained output. -/
theorem excess_one (a : Head) :
    excess a 1 + (univ.image (mix a)).card = volume := by
  have eq : univ.image (mix a) = univ.filter (fun b => 0 < multiplicity a b) := by
    ext b
    rw [mem_image,mem_filter,and_iff_right (mem_univ b),multiplicity,card_pos]
    constructor
    · rintro ⟨d,mem,val⟩
      exact ⟨d,mem_filter.mpr ⟨mem,val⟩⟩
    · rintro ⟨d,hd⟩
      exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  rw [excess,eq,card_filter,← sum_add_distrib,← weight_total a]
  refine sum_congr rfl fun b _ => ?_
  split <;> omega

private theorem truncate_weight (w r n cap : Nat) (hn : n ≤ cap) :
    w * n ≤ r * n + (w-r) * cap := by
  by_cases low : w ≤ r
  · exact (Nat.mul_le_mul_right _ low).trans (Nat.le_add_right _ _)
  have le : r ≤ w := by omega
  calc
    w * n = r * n + (w-r)*n := by rw [← Nat.add_mul,Nat.add_sub_of_le le]
    _ ≤ _ := Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hn)

def productCost (a : Head) (ks : List Words) (r : Nat) :=
  r * (pool ks * volume^2 + 4 * 729 * (2^192)^3 + volume * jump ks) +
    excess a r * volume^2

theorem product_price (a : Head) (ks : List Words) (r : Nat) :
    freshCost a ks ≤ productCost a ks r := by
  by_cases wrong : wrongFrame a
  · rw [fresh_identity a ks wrong]
    calc
      _ ≤ ∑ b : Block, (r * charge a b ks + (multiplicity a b - r) * volume^2) :=
        sum_le_sum fun b _ => truncate_weight _ _ _ _ (charge_le a b ks)
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← sum_mul,productCost,excess]
        refine Nat.add_le_add (Nat.mul_le_mul_left r ?_) (Nat.le_refl _)
        exact (raw_total a ks).trans (Nat.add_le_add
          (Nat.add_le_add (Nat.le_refl _) (product_limit a wrong)) (Nat.le_refl _))
  · simp [freshCost,amount,wrong]

def obstruction (a : Head) (ks : List Words) (d : Block) :=
  List.ofFn (mix a d) ∈ ks ∨ collapse a (firstX (mix a d))

def blocked (a : Head) (ks : List Words) := univ.filter (obstruction a ks)

def sliceCost (a : Head) (ks : List Words) :=
  (blocked a ks).card * volume^2 + volume * ((729 * D.card^2 + (2^32)^4 * (2*729*D.card)) + jump ks)

theorem slice_price (a : Head) (ks : List Words) : freshCost a ks ≤ sliceCost a ks := by
  have each (d : Block) : amount a ks d ≤
      (if obstruction a ks d then volume^2 else 0) + ((729 * D.card^2 + (2^32)^4 * (2*729*D.card)) + jump ks) := by
    unfold amount
    split
    · by_cases fail : obstruction a ks d
      · rw [ite_eq_left fail]
        exact (charge_le _ _ _).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right fail,zero_add]
        have live := not_or.mp fail
        exact (charge_live a (mix a d) ks live.1 live.2).trans
          (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (extend_pool ks _)))
    · exact Nat.zero_le _
  unfold freshCost
  refine (sum_le_sum (s := (univ : Finset Block)) (fun d _ => each d)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,block_card]
  simp only [smul_eq_mul,sliceCost,blocked,le_refl]

theorem bounded_price (a : Head) (ks : List Words) : freshCost a ks ≤ volume^3 := by
  have each (d : Block) : amount a ks d ≤ volume^2 := by
    unfold amount
    split
    · exact charge_le _ _ _
    · exact Nat.zero_le _
  have total {α : Type} (xs : Finset α) (v : Nat) (f : α → Nat)
      (size : xs.card = v) (h : ∀ x, f x ≤ v ^ 2) : (∑ x ∈ xs, f x) ≤ v ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ xs, v^2 := sum_le_sum fun d _ => h d
      _ = _ := by rw [sum_const,smul_eq_mul,size,Nat.mul_comm,pow_succ v 2]
  exact total univ volume (amount a ks) block_card each

def estimate (a : Head) (ks : List Words) (r : Nat) :=
  if wrongFrame a then min (volume^3) (min (sliceCost a ks) (productCost a ks r)) else 0

theorem estimate_price (a : Head) (ks : List Words) (r : Nat) :
    freshCost a ks ≤ estimate a ks r := by
  unfold estimate
  split
  · exact le_min (bounded_price a ks) (le_min (slice_price a ks) (product_price a ks r))
  · rename_i same
    simp [freshCost,amount,same]

#print axioms extend_pool
#print axioms address_count
#print axioms raw_charge
#print axioms raw_total
#print axioms weight_identity
#print axioms fresh_identity
#print axioms weight_total
#print axioms excess_one
#print axioms truncate_weight
#print axioms product_price
#print axioms slice_price
#print axioms bounded_price
#print axioms estimate_price

/-! Omitted reads. The parameter n limits this five-read reconstruction.
A stop never appends a synthetic continuation to the physical journal.
There is no need to read the following batching digest to test the point. -/

def consult : Nat → Words → (Nat → Seed → Call (Option Cut)) → Call (Option Cut)
  | 0,_,_ => DenseJournal.fixed none
  | n+1,k,f => nextCall (DenseJournal.read k) (f n)

theorem consult_checked (n : Nat) {k : Words} {f : Nat → Seed → Call (Option Cut)}
    (room : k.length ≤ m+10) (cont : ∀ i d, Checked m (f i d)) :
    Checked m (consult n k f) := by
  cases n with
  | zero => exact DenseJournal.constant m none
  | succ n => exact DenseJournal.compose (DenseJournal.ordinary room) (cont n)

def limited (a : Head) (n : Nat) : Call (Option Cut) :=
  consult n a.initial fun n₁ seed =>
  consult n₁ (List.ofFn seed ++ [a.lo,a.hi]) fun n₂ work =>
  consult n₂ (List.ofFn work) fun n₃ look =>
  consult n₃ (List.ofFn (DenseGkrPosted.introSeed look a.frame)) fun n₄ u =>
  consult n₄ (List.ofFn u) fun _ v => DenseJournal.fixed (some (Cut.mk a look u v))

theorem limited_checked (a : Head) (room : a.initial.length ≤ m+10) (n : Nat) :
    Checked m (limited a n) := by
  unfold limited
  apply consult_checked n room
  intro i seed
  have len : (List.ofFn seed ++ [a.lo,a.hi]).length ≤ m+10 := by
    rw [List.length_append,List.length_ofFn]
    change 8+2 ≤ m+10
    omega
  apply consult_checked i len
  intro j work
  apply consult_checked j (by simp)
  intro k look
  apply consult_checked k (by simp)
  intro l u
  apply consult_checked l (by simp)
  intro v d
  exact DenseJournal.constant ..

theorem limited_log (a : Head) (n : Nat) (H : Oracle) :
    (limited a n H).log = (pre a H).log.take n := by
  by_cases enough : 5 ≤ n
  · have len : (pre a H).log.length = 5 := by
      rewrite [pre_log]
      rfl
    rw [List.take_of_length_le (len.le.trans enough)]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le enough
    rewrite [Nat.add_comm 5 i]
    rfl
  · have short := Nat.lt_of_not_ge enough
    interval_cases n <;> rfl

theorem limited_stop (a : Head) (n : Nat) (H : Oracle) (early : n < 5) :
    (limited a n H).value = none := by
  interval_cases n <;> rfl

theorem limited_done (a : Head) (n : Nat) (H : Oracle) (enough : 5 ≤ n) :
    (limited a n H).value = some (pre a H).value := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le enough
  rewrite [Nat.add_comm 5 i]
  rfl

def tested (m : Nat) (p : Call (Option Head)) (n : Nat) (H : Oracle) :=
  ∃ a c, (p H).value = some a ∧ a.initial.length ≤ m+10 ∧
    (limited a n H).value = some c ∧ wrongFrame a ∧
    pointHit a.ctx a.frame ((rawPoint c).map Native.point)

theorem tested_iff (m : Nat) (p : Call (Option Head)) (n : Nat) (H : Oracle) :
    tested m p n H ↔ 5 ≤ n ∧ pointAt m p H := by
  constructor
  · rintro ⟨a,c,issued,room,run,wrong,hit⟩
    have enough : 5 ≤ n := by
      by_contra short
      rw [limited_stop a n H (Nat.lt_of_not_ge short)] at run
      contradiction
    rw [limited_done a n H enough,Option.some.injEq] at run
    subst c
    exact ⟨enough,a,issued,room,wrong,hit⟩
  · rintro ⟨enough,a,issued,room,wrong,hit⟩
    exact ⟨a,_,issued,room,limited_done a n H enough,wrong,hit⟩

/-- Even a later, table-dependent choice of where to stop can only
shrink this numerator. Such a choice is not certified as a causal policy. -/
theorem tested_price (ok : Checked m p) (steps : Blocks.Table m → Nat)
    (later : Blocks.Table m → Prop) :
    (univ.filter fun t : Blocks.Table m =>
      tested m p (steps t) (oracle t) ∧ later t).card * volume^3 ≤
    ∑ t : Blocks.Table m, beforeCost (before m p) (oracle t) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (point_price ok)
  intro t ht
  obtain ⟨mem,hit,_⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem,((tested_iff m p (steps t) (oracle t)).mp hit).2⟩

#print axioms consult_checked
#print axioms limited_checked
#print axioms limited_log
#print axioms limited_stop
#print axioms limited_done
#print axioms tested_iff
#print axioms tested_price

/-! A concrete consumer of the causal prefix. The optional sender
can stop. The static checks use only the owner view, the external
words and the first 330 words. No answers or later transcript fields
are inputs to the predicate. -/

structure Frame330 where
  jobs : Masks.Jobs
  view : View
  external : Words
  words : Words

def wellSized (x : Frame330) : Prop :=
  x.external.length = 42 ∧ x.view.tops.length = 8 ∧ x.view.init.length = 128 ∧
  x.words.length = 330 ∧ x.words.take 136 = x.view.tops ++ x.view.init ∧
  Reduction.frame ((x.words.drop 138).take 192) 6 = true

def receive : Option Frame330 → Option Head
  | none => none
  | some x => if wellSized x then fromTape x.jobs x.view x.external x.words else none

def sender (c : Call (Option Frame330)) : Call (Option Head) :=
  nextCall c fun x => DenseJournal.fixed (receive x)

theorem sender_checked {c : Call (Option Frame330)} (ok : Checked m c) :
    Checked m (sender c) :=
  DenseJournal.compose ok (fun x => DenseJournal.constant m (receive x))

theorem sender_at (c : Call (Option Frame330)) (H : Oracle) :
    sender c H = ⟨receive (c H).value,(c H).log⟩ := by
  simp only [sender,nextCall,DenseJournal.fixed,List.append_nil]

open DenseFoldResidual (Submission)

/-- An observation used for comparison. This is never substituted for
the earlier checked sender in the rate theorem. -/
def snapshot (d : Submission) : Frame330 := ⟨d.jobs,d.view,d.e,d.tape.take 330⟩

def begins (d : Submission) (u : DenseGkr.State) :=
  DenseGkr.begin? d.view d.e d.ref ⟨0,d.tape,d.calls,0,d.reads,d.actions⟩ = some u

theorem prefix_sizes {d : Submission} {u : DenseGkr.State} (run : begins d u) :
    d.e.length = 42 ∧ d.view.tops.length = 8 ∧ d.view.init.length = 128 := by
  simp only [begins,DenseGkr.begin?,Bind.bind,Option.bind_eq_some_iff,guard] at run
  obtain ⟨_,shape,_⟩ := run
  split at shape
  · rename_i sizes
    simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at sizes
    exact ⟨sizes.1,sizes.2.1,sizes.2.2.1⟩
  · contradiction

theorem prefix_frame {d : Submission} {u : DenseGkr.State} (run : begins d u) :
    wellSized (snapshot d) := by
  obtain ⟨extLen,topLen,initLen⟩ := prefix_sizes run
  unfold begins at run
  obtain ⟨_,_,head,_,_,part,frame,_⟩ := DenseGkr.checked_front run
  have w : d.ref.length = 192 := by
    have h := frame
    rw [Reduction.frame,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1
  have enough : 330 ≤ d.tape.length := by
    have h := congrArg List.length part
    rw [List.length_take,List.length_drop,w] at h
    omega
  refine ⟨extLen,topLen,initLen,?_,?_,?_⟩
  · change (d.tape.take 330).length = _
    rw [List.length_take,Nat.min_eq_left enough]
  · change (d.tape.take 330).take 136 = _
    rw [List.take_take,Nat.min_eq_left (by decide : 136 ≤ 330)]
    exact head
  · change Reduction.frame (((d.tape.take 330).drop 138).take 192) 6 = true
    rw [List.drop_take,List.take_take,show min 192 (330-138) = 192 by decide,part]
    exact frame

theorem recovered {d : Submission} {u : DenseGkr.State} (run : begins d u) :
    ∃ lo hi,
      let a := header d.jobs d.view d.e lo hi d.ref
      receive (some (snapshot d)) = some a ∧ a.initial.length = 178 ∧
      (pre a DenseDispatch.concrete).value.layer DenseDispatch.concrete = u.layer := by
  obtain ⟨extLen,topLen,initLen⟩ := prefix_sizes run
  unfold begins at run
  obtain ⟨lo,hi,_,left,right,part,_,layer,_⟩ := DenseGkr.checked_front run
  refine ⟨lo,hi,?_,?_,(start_eq d.jobs d.view d.e lo hi d.ref).trans layer.symm⟩
  · rw [receive,ite_eq_left (prefix_frame run)]
    exact opened (jobs := d.jobs) (v := d.view) (e := d.e) left right part
  · change (d.view.tops ++ d.e ++ d.view.init).length = 178
    rw [List.length_append,List.length_append,extLen,topLen,initLen]

theorem compare_prefix {d : Submission} {u : DenseGkr.State} (run : begins d u)
    (m : Nat) (c : Call (Option Frame330)) (H : Oracle) :
    ∃ a, receive (some (snapshot d)) = some a ∧
      (pre a DenseDispatch.concrete).value.layer DenseDispatch.concrete = u.layer ∧
      ((c H).value ≠ some (snapshot d) ∨ m+10 < 178 ∨
        (pointAt m (sender c) H ↔ wrongFrame a ∧
          pointHit a.ctx a.frame ((rawPoint (pre a H).value).map Native.point))) := by
  obtain ⟨lo,hi,read,len,layer⟩ := recovered run
  let a := header d.jobs d.view d.e lo hi d.ref
  refine ⟨a,read,layer,?_⟩
  by_cases matchInput : (c H).value = some (snapshot d)
  · right
    by_cases room : 178 ≤ m+10
    · right
      have issued : (sender c H).value = some a := by
        rw [sender_at,matchInput]
        exact read
      constructor
      · rintro ⟨b,got,_,wrong,hit⟩
        have eq : b = a := Option.some.inj (got.symm.trans issued)
        subst b
        exact ⟨wrong,hit⟩
      · rintro ⟨wrong,hit⟩
        exact ⟨a,issued,len.le.trans room,wrong,hit⟩
    · exact .inl (Nat.lt_of_not_ge room)
  · exact .inl matchInput

def upper (r : Nat) (q : Call (Option Gate)) (H : Oracle) : Nat :=
  match (q H).value with
  | none => 0
  | some g =>
    if g.key ∈ keys (q H).log then afterCost (known q H) * volume
    else estimate g.src (keys (q H).log ++ [g.key]) r

theorem before_bound (r : Nat) (q : Call (Option Gate)) (H : Oracle) :
    beforeCost q H ≤ upper r q H := by
  unfold beforeCost upper
  cases (q H).value with
  | none => exact Nat.le_refl _
  | some g =>
    by_cases old : g.key ∈ keys (q H).log
    · simp only [ite_eq_left old,le_refl]
    · simp only [ite_eq_right old]
      exact (lookup_bound (q H).log g).trans (estimate_price _ _ r)

/-- Explicit ordinary-table bound. The two right-hand terms pay for
the entry point and the following batching digest respectively. The
exponent 209 is unchanged. No step invokes a seeded-vector estimate. -/
theorem from_330 {c : Call (Option Frame330)} (ok : Checked m c)
    (r : Nat) (later : Blocks.Table m → Prop) :
    (univ.filter fun t : Blocks.Table m =>
        erased m (sender c) (oracle t) ∧ later t).card * 2^209 * volume^3 ≤
      (∑ t : Blocks.Table m, upper r (before m (sender c)) (oracle t)) * 2^209 +
      ((∑ t : Blocks.Table m, bill (pause m (sender c) (oracle t))) * 2^17) * volume^3 := by
  refine (entry_price (sender_checked ok) later).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _
    (sum_le_sum fun t _ => before_bound r (before m (sender c)) (oracle t))) (Nat.le_refl _)

#print axioms sender_checked
#print axioms sender_at
#print axioms prefix_sizes
#print axioms prefix_frame
#print axioms recovered
#print axioms compare_prefix
#print axioms before_bound
#print axioms from_330

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrPoint
end
