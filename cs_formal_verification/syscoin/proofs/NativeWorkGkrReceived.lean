import MLECollision
import NativePolynomialMass
import NativeWorkAppReduction
import NativeWorkAppWeighted
import NativeWorkAppDenseOrigin
import NativeWorkAppDenseWhir
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseDriver
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseSixCells
import NativeWorkAppDensePrefixEvents
import NativeWorkAppDenseBaseError
import NativeWorkAppDenseReceived
import NativeWorkAppDenseStandard
import NativeWorkAppDenseProduct
import NativeWorkAppDenseGkr
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseBatch
import NativeWorkAppDenseJournal
import NativeWorkAppDenseCascade
import NativeWorkAppDenseAnswerCut
import NativeWorkAppDenseFreshMass
import NativeWorkAppDensePrefixSets
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseVisitSplit
import NativeWorkGkrLocal
import NativeWorkGkrPorts
import NativeWorkGkrReads
import NativeWorkGkrDigestSteps
import NativeWorkVerifierReads
import NativeWorkView
import NativeWorkGkrVisit
import NativeWorkGkrVisible
import NativeWorkFirstVisit
import NativeWorkConcrete

/-!
Received standalone slot 6, pin 7051d5d1567035cbf4e3880b0fe091664a27adcb.
The input to the entry calculation ends with the submitted reduction frame.
The next cubic uses a separate 24-word commitment. No producer, winning
schedule, accepted suffix or later opening selects a challenge test.

There are two distinct finite experiments here. In the dense ordinary
table the custom-IV operation is fixed. The seeded round has a separate
first-visit result in the existing vector experiment. Neither bound gives
a distribution for the deployed hash or licenses combining the experiments.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrReceived

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseJournal (Call nextCall)
open DenseExposure (seen)
open DenseDomain (oracle)
open Finset Polynomial
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseGkr.begin? DenseGkr.consume DenseGkr.runLayer
attribute [local irreducible] DenseWhir.front DenseWhir.replay DenseWhir.registered
attribute [local irreducible] DenseDispatch.concrete Host.Tower.decode Fintype.card
attribute [local irreducible] DenseSixCells.value DenseSixCells.extra DenseExposure.seen
attribute [local irreducible] DenseDomain.domain DenseEightKeys.keys NativeSampler.support
local notation "dec6" => Host.Tower.decode

/-! The support in this section is the ordered product of four six-word
draws. The differing column and its differing vertex depend on the two
tables alone. The count does not ascribe this distribution to a repeated
request, a seeded compression, or a draw selected by a later check. -/

def pointMismatch (c : DenseStandard.Context) (frame : Words) (a : Bool × Fin 16) : Prop :=
  dec6 (Reduction.element frame a.1 a.2) ≠ Reduction.table16 c.d c.tops c.e a.1 6 a.2

def pointChoice (c : DenseStandard.Context) (frame : Words) : Bool × Fin 16 :=
  if h : ∃ a, pointMismatch c frame a then Classical.choose h else (false,0)

theorem point_choice (c : DenseStandard.Context) (frame : Words)
    (diff : ¬ Weighted.Matches c.d c.tops c.e 6 frame) :
    pointMismatch c frame (pointChoice c frame) := by
  have bad : ∃ a, pointMismatch c frame a := by
    by_contra absent
    apply diff
    intro wr j
    by_contra ne
    exact absent ⟨(wr,j),ne⟩
  rw [pointChoice,dite_eq_left bad]
  exact Classical.choose_spec bad

def pointCell (frame : Words) (wr : Bool) (i : Nat) : L :=
  if h : i < 16 then dec6 (Reduction.element frame wr ⟨i,h⟩) else 0

def pointSent (frame : Words) (wr : Bool) (bs : List Bool) : L :=
  pointCell frame wr (Weighted.index bs)

def pointReal (c : DenseStandard.Context) (wr : Bool) (bs : List Bool) : L :=
  Reduction.foldRows (Weighted.leaf c.d c.tops c.e 6 wr) (Reduction.depth 6) (Weighted.index bs)

theorem point_sent (frame : Words) (wr : Bool) (p : List Ext.Elem) (len : p.length = 4) :
    dec6 (Reduction.claim frame wr p) =
      NativeSampler.Layer.interp (pointSent frame wr) (p.map dec6) := by
  obtain ⟨sz,eq⟩ := Reduction.initial_claim frame wr p len
  have h := Weighted.coefficients (pointCell frame wr) (p.map dec6)
  rw [Weighted.finite] at h
  refine eq.trans (Eq.trans ?_ h)
  apply congrArg (fun xs => Reduction.dot xs (Reduction.weights (p.map dec6)))
  apply List.ext_getElem
  · simp only [List.length_ofFn,sz]
  intro i left right
  have lt : i < 16 := by simpa only [List.length_ofFn] using left
  rewrite [List.getElem_ofFn,List.getElem_ofFn,pointCell,dite_eq_left lt]
  rfl

theorem point_real (c : DenseStandard.Context) (wr : Bool) (p : List Ext.Elem) :
    DenseStandard.referenceClaim c wr p =
      NativeSampler.Layer.interp (pointReal c wr) (p.map dec6) := by
  rewrite [DenseStandard.referenceClaim,Weighted.memoryTerms,← Weighted.weighted_step,
    ← Weighted.depths 6,Weighted.coefficients]
  rfl

theorem point_separated (c : DenseStandard.Context) (frame : Words)
    (diff : ¬ Weighted.Matches c.d c.tops c.e 6 frame) :
    let a := pointChoice c frame
    pointSent frame a.1 (Weighted.bits a.2) ≠ pointReal c a.1 (Weighted.bits a.2) := by
  intro a
  rw [pointSent,pointReal,(Weighted.positions a.2).1,pointCell,dite_eq_left a.2.isLt]
  have bad : pointMismatch c frame a := point_choice c frame diff
  unfold pointMismatch Reduction.table16 Reduction.reduced at bad
  unfold Weighted.leaf
  exact bad

def pointHit (c : DenseStandard.Context) (frame : Words) (q : List L) : Prop :=
  let wr := (pointChoice c frame).1
  NativeSampler.Layer.interp (pointSent frame wr) q =
    NativeSampler.Layer.interp (pointReal c wr) q

theorem point_hit (c : DenseStandard.Context) (frame : Words) (p : List Ext.Elem)
    (len : p.length = 4)
    (equal : (DenseStandard.vectors c frame p).1 = (DenseStandard.vectors c frame p).2) :
    pointHit c frame (p.map dec6) := by
  have both (wr : Bool) :
      dec6 (Reduction.claim frame wr p) = DenseStandard.referenceClaim c wr p := by
    cases wr with
    | false => exact congrArg Prod.fst equal
    | true => exact congrArg Prod.snd equal
  let wr := (pointChoice c frame).1
  exact (point_sent frame wr p len).symm.trans ((both wr).trans (point_real c wr p))

def pointCount (c : DenseStandard.Context) (frame : Words) : Nat :=
  let wr := (pointChoice c frame).1
  NativeSampler.Layer.MLE.count (NativeSampler.support NativeSampler.limit) Native.encoding 4
    (NativeSampler.Layer.interp (pointSent frame wr)) (NativeSampler.Layer.interp (pointReal c wr))

theorem point_count (c : DenseStandard.Context) (frame : Words)
    (diff : ¬ Weighted.Matches c.d c.tops c.e 6 frame) :
    pointCount c frame * 2^192 ≤ 4 * 729 * (2^192)^4 := by
  let a := pointChoice c frame
  have h := NativeSampler.Layer.MLE.native_count Native.encoding (Weighted.bits a.2)
    (s := pointSent frame a.1) (t := pointReal c a.1) (point_separated c frame diff)
  have len : (Weighted.bits a.2).length = 4 := by
    rw [Weighted.bits,List.length_map,List.length_range]
  rw [len] at h
  exact h

theorem point_sum (c : DenseStandard.Context) (frame : Words) :
    let D := NativeSampler.support NativeSampler.limit
    pointCount c frame =
      ∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ D, ∑ w ∈ D,
        if pointHit c frame [Native.point x,Native.point y,Native.point z,Native.point w]
          then 1 else 0 := by
  intro D
  dsimp only [pointCount]
  rw [NativeSampler.Layer.MLE.four_draws]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  have indicator (A B : Prop) [Decidable A] [Decidable B] (equiv : A ↔ B) :
      (if A then 1 else 0 : Nat) = (if B then 1 else 0) := by
    by_cases h : A
    · rw [ite_eq_left h,ite_eq_left (equiv.mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt equiv.mpr h)]
  apply @indicator
  exact Iff.rfl

#print axioms point_choice
#print axioms point_sent
#print axioms point_real
#print axioms point_separated
#print axioms point_hit
#print axioms point_count
#print axioms point_sum

/-! The prefix through word 329. Both nonce limbs are received words.
The three ordinary reads after the frame absorption have no nonce or
ordinal in their keys. Stop immediately before the third such read. -/

structure Head where
  ctx : DenseStandard.Context
  init : Words
  lo : Word
  hi : Word
  frame : Words

def header (jobs : Masks.Jobs) (v : View) (e : Words) (lo hi : Word) (frame : Words) : Head :=
  ⟨⟨jobs,v.tops,e⟩,v.init,lo,hi,frame⟩

def Head.initial (a : Head) : Words := a.ctx.tops ++ a.ctx.e ++ a.init

/-- The initial 330 tape words are enough. The reference copy and all
later action, read and request fields are absent from this consumer. -/
def fromTape (jobs : Masks.Jobs) (v : View) (e tape : Words) : Option Head :=
  match tape[136]?,tape[137]? with
  | some lo,some hi => some (header jobs v e lo hi ((tape.drop 138).take 192))
  | _,_ => none

theorem from_prefix (jobs : Masks.Jobs) (v : View) (e tape : Words) :
    fromTape jobs v e (tape.take 330) = fromTape jobs v e tape := by
  unfold fromTape
  rw [List.getElem?_take_of_lt (by decide : 136 < 330),
    List.getElem?_take_of_lt (by decide : 137 < 330),List.drop_take,List.take_take,
    show min 192 (330-138) = 192 by decide]

theorem opened {jobs : Masks.Jobs} {v : View} {e tape frame : Words} {lo hi : Word}
    (left : tape[136]? = some lo) (right : tape[137]? = some hi)
    (part : (tape.drop 138).take 192 = frame) :
    fromTape jobs v e (tape.take 330) = some (header jobs v e lo hi frame) := by
  rw [from_prefix,fromTape,left,right,part]

structure Cut where
  src : Head
  lookupSeed : Seed
  second : Seed
  third : Seed

def Cut.firstBlock (c : Cut) := DenseGkrPosted.introSeed c.lookupSeed c.src.frame

def Cut.words (c : Cut) : Words :=
  (List.ofFn c.firstBlock ++ List.ofFn c.second) ++ List.ofFn c.third

def Cut.key (c : Cut) : Words := List.ofFn c.third

def Cut.point (c : Cut) := Ext.group 4 (c.words.map reduceRaw)

def Cut.layer (c : Cut) (H : Oracle) :=
  DenseGkrPosted.enter c.src.frame c.lookupSeed c.second c.third
    (DenseJournal.read c.key H).value

def pre (a : Head) : Call Cut :=
  nextCall (DenseJournal.read a.initial) fun seed =>
  nextCall (DenseJournal.read (List.ofFn seed ++ [a.lo,a.hi])) fun work =>
  nextCall (DenseJournal.read (List.ofFn work)) fun look =>
  nextCall (DenseJournal.read (List.ofFn (DenseGkrPosted.introSeed look a.frame))) fun u =>
  nextCall (DenseJournal.read (List.ofFn u)) fun v =>
  DenseJournal.fixed ⟨a,look,u,v⟩

theorem pre_checked (a : Head) {m : Nat} (room : a.initial.length ≤ m+10) :
    DenseJournal.Checked m (pre a) := by
  unfold pre
  apply DenseJournal.compose (DenseJournal.ordinary room)
  intro seed
  have ten : (List.ofFn seed ++ [a.lo,a.hi]).length ≤ m+10 := by
    rw [List.length_append,List.length_ofFn]
    change 8 + 2 ≤ m+10
    omega
  apply DenseJournal.compose (DenseJournal.ordinary ten)
  intro work
  apply DenseJournal.compose (DenseJournal.ordinary (by simp))
  intro look
  apply DenseJournal.compose (DenseJournal.ordinary (by simp))
  intro u
  apply DenseJournal.compose (DenseJournal.ordinary (by simp))
  intro v
  exact DenseJournal.constant m (Cut.mk a look u v)

theorem pre_source (a : Head) (H : Oracle) : (pre a H).value.src = a := rfl

theorem pre_log (a : Head) (H : Oracle) :
    let k := a.initial
    let b := List.ofFn (DenseJournal.read k H).value ++ [a.lo,a.hi]
    let work := List.ofFn (DenseJournal.read b H).value
    let c := (pre a H).value
    (pre a H).log = [.full k (H k),.full b (H b),.full work (H work),
      .full (List.ofFn c.firstBlock) (H (List.ofFn c.firstBlock)),
      .full (List.ofFn c.second) (H (List.ofFn c.second))] := rfl

theorem draw_four (look : Seed) (ws : Words) (H : Oracle) :
    let x := DenseGkrPosted.introSeed look ws
    let y := (DenseJournal.read (List.ofFn x) H).value
    let z := (DenseJournal.read (List.ofFn y) H).value
    let t := (DenseJournal.read (List.ofFn z) H).value
    DenseGkrPosted.enter ws look y z t =
      DenseOrigin.first ws (Gkr.draw (DenseCascade.hashes H) x 4) := by
  intro x y z t
  rewrite [← (DenseCascade.drawn_value x 4 H).1,DenseGkrPosted.four]
  rfl

theorem pre_layer (a : Head) (H : Oracle) :
    let h := DenseCascade.hashes H
    let work := h.hash (List.ofFn (h.hash a.initial) ++ [a.lo,a.hi])
    let look := (Gkr.draw h work 2).2
    (pre a H).value.layer H =
      DenseOrigin.first a.frame (Gkr.draw h (DenseGkrPosted.introSeed look a.frame) 4) := by
  intro h work look
  have two : look = (DenseJournal.read (List.ofFn work) H).value := by
    unfold look h
    rewrite [← (DenseCascade.drawn_value work 2 H).1,DenseGkrPosted.two]
    rfl
  rw [two]
  exact draw_four (DenseJournal.read (List.ofFn work) H).value a.frame H

theorem start_eq (jobs : Masks.Jobs) (v : View) (e : Words) (lo hi : Word) (frame : Words) :
    (pre (header jobs v e lo hi frame) concrete).value.layer concrete =
      DenseGkr.start v e lo hi frame := by
  rw [pre_layer,DenseCascade.honest]
  unfold DenseGkr.start DenseGkr.incoming Statement.workSeed
  rfl

theorem cut_length (c : Cut) : c.words.length = 24 := by
  simp [Cut.words]

theorem dimension (c : Cut) : c.point.length = 4 := by
  simp [Cut.point,Ext.group]

theorem group_before (xs ys : Words) (len : xs.length = 24) :
    Ext.group 4 (((xs ++ ys).take 30).map reduceRaw) = Ext.group 4 (xs.map reduceRaw) := by
  unfold Ext.group
  apply List.map_congr_left
  intro j mem
  have hj := List.mem_range.mp mem
  unfold Ext.get
  apply congrArg Ext.packed
  funext i
  have small : 6*j+i.val < xs.length := by omega
  unfold RetainedEpilogue.atWord
  rw [List.getElem?_map,List.getElem?_take_of_lt (by omega),
    List.getElem?_append_left small,List.getElem?_map]

theorem last_six (xs ys : Words) (len : xs.length = 24) :
    Ext.get (((xs ++ ys).take 30).map reduceRaw) 4 = Ext.get (ys.map reduceRaw) 0 := by
  unfold Ext.get
  apply congrArg Ext.packed
  funext i
  have high : xs.length ≤ 6*4+i.val := by omega
  unfold RetainedEpilogue.atWord
  rw [List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_append_right high,
    show 6*4+i.val-xs.length = 6*0+i.val by omega,List.getElem?_map]

theorem unpack (c : Cut) (H : Oracle) :
    (c.layer H).point = c.point ∧
    dec6 (c.layer H).base = Native.point (DenseSixCells.value H c.key) ∧
    (c.layer H).seed = (DenseJournal.read c.key H).value := by
  let ys := List.ofFn (DenseJournal.read c.key H).value
  have wordsEq : List.ofFn c.firstBlock ++ (List.ofFn c.second ++ (List.ofFn c.third ++ ys)) =
      c.words ++ ys := by simp only [Cut.words,List.append_assoc]
  change (DenseOrigin.first c.src.frame
    (List.ofFn c.firstBlock ++ (List.ofFn c.second ++ (List.ofFn c.third ++ ys)),
      (DenseJournal.read c.key H).value)).point = c.point ∧ _
  refine ⟨?_,?_,rfl⟩
  · rw [wordsEq]
    exact group_before c.words ys (cut_length c)
  · change dec6 (Ext.get (((List.ofFn c.firstBlock ++
        (List.ofFn c.second ++ (List.ofFn c.third ++ ys))).take 30).map reduceRaw) 4) = _
    rw [wordsEq,last_six c.words ys (cut_length c)]
    exact DenseAnswerCut.draw H 0 [] c.third

/-! The first four lanes cross digest boundaries. Use absolute offsets,
including the two straddling groups, and retain the raw 32-bit limbs. -/

def coord (xs : Words) (j : Nat) : NativeSampler.Memory.Lane :=
  fun i => (RetainedEpilogue.atWord xs (6*j+i.val)).toFin

def rawPoint (c : Cut) : List (List Nat) :=
  (List.range 4).map fun j => NativeSampler.words (coord c.words j)

theorem coord_decode (xs : Words) (j : Nat) :
    dec6 (Ext.get (xs.map reduceRaw) j) = Native.point (NativeSampler.words (coord xs j)) := by
  have pt : Ext.get (xs.map reduceRaw) j = GkrVisit.pointOf (coord xs j) := by
    unfold Ext.get GkrVisit.pointOf
    apply congrArg Ext.packed
    funext i
    unfold coord RetainedEpilogue.atWord
    rw [List.getElem?_map]
    cases xs[6*j+i.val]? <;> rfl
  let d : Seed := ⟨Array.ofFn (fun i : Fin 8 => RetainedEpilogue.atWord xs (6*j+i.val))⟩
  have eq : Local.firstSix d = coord xs j := by
    funext i
    unfold Local.firstSix Seed.get d coord
    rw [Array.getElem?_eq_getElem (by simp; omega),Array.getElem_ofFn,Option.getD_some]
  rewrite [pt,← eq,GkrVisit.raw_point,Local.decode_draw]
  rfl

attribute [local irreducible] NativeSampler.limit

theorem raw_decode (c : Cut) :
    c.point.map dec6 = (rawPoint c).map Native.point ∧ (rawPoint c).length = 4 ∧
      ∀ r ∈ rawPoint c, r ∈ NativeSampler.support NativeSampler.limit := by
  refine ⟨?_,by simp [rawPoint],?_⟩
  · simp only [Cut.point,Ext.group,rawPoint,List.map_map,Function.comp_def,coord_decode]
  · intro r mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    rw [NativeSampler.support]
    exact mem_image_of_mem NativeSampler.words (mem_univ (coord c.words j))

/-! A different pair folding to the same value is one affine root.
Both coefficients are taken from the cut, including for losing calls. -/

def Cut.pairs (c : Cut) := DenseStandard.vectors c.src.ctx c.src.frame c.point

def affine (a b : L × L) : L[X] := C (a.1 - b.1) + C (a.2 - b.2) * X

theorem affine_degree (a b : L × L) : (affine a b).natDegree ≤ 1 := by
  unfold affine
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

theorem affine_eval (a b : L × L) (x : L) :
    (affine a b).eval x = DenseGkr.combine x a - DenseGkr.combine x b := by
  simp only [affine,eval_add,eval_mul,eval_C,eval_X,DenseGkr.combine]
  ring

theorem affine_ne {a b : L × L} (diff : a ≠ b) : affine a b ≠ 0 := by
  intro eq
  have same (x : L) : DenseGkr.combine x a = DenseGkr.combine x b :=
    sub_eq_zero.mp ((affine_eval a b x).symm.trans (by rw [eq,eval_zero]))
  have h0 := same 0
  have h1 := same 1
  simp only [DenseGkr.combine,mul_zero,add_zero] at h0
  simp only [DenseGkr.combine,mul_one,h0] at h1
  exact diff (Prod.ext h0 (add_left_cancel h1))

def roots (c : Cut) := DensePrefixSets.exceptional 1 (affine c.pairs.1 c.pairs.2)

theorem roots_card (c : Cut) : (roots c).card ≤ 729 :=
  (DensePrefixSets.card 1 (affine c.pairs.1 c.pairs.2)).trans (by decide)

def BatchLoss (c : Cut) (H : Oracle) :=
  c.pairs.1 ≠ c.pairs.2 ∧
    DenseGkr.combine (dec6 (c.layer H).base) c.pairs.1 =
      DenseGkr.combine (dec6 (c.layer H).base) c.pairs.2

theorem batch_iff (c : Cut) (H : Oracle) :
    BatchLoss c H ↔ DenseSixCells.value H c.key ∈ roots c := by
  rw [BatchLoss,(unpack c H).2.1,roots,DensePrefixSets.exceptional]
  by_cases ne : c.pairs.1 ≠ c.pairs.2
  · have live : affine c.pairs.1 c.pairs.2 ≠ 0 ∧
        (affine c.pairs.1 c.pairs.2).natDegree ≤ 1 := ⟨affine_ne ne,affine_degree _ _⟩
    rw [ite_eq_left live,
      NativeSampler.Residue.PolynomialMass.hits,mem_filter,affine_eval,sub_eq_zero,
      and_iff_right (DenseFreshMass.in_support H c.key),and_iff_right ne]
  · have zero : affine c.pairs.1 c.pairs.2 = 0 := by
      rw [not_not.mp ne]
      simp [affine]
    have off : ¬ (affine c.pairs.1 c.pairs.2 ≠ 0 ∧
        (affine c.pairs.1 c.pairs.2).natDegree ≤ 1) := fun h => h.1 zero
    rw [ite_eq_right off]
    exact iff_of_false (fun h => ne h.1) (by simp)

theorem entry_cases (c : Cut) (H : Oracle)
    (hit : DenseStandard.EntryEvent c.src.ctx c.src.frame (c.layer H)) :
    pointHit c.src.ctx c.src.frame ((rawPoint c).map Native.point) ∨ BatchLoss c H := by
  unfold DenseStandard.EntryEvent at hit
  rw [(unpack c H).1] at hit
  rcases hit with ⟨eq,_⟩ | batch
  · left
    rw [← (raw_decode c).1]
    exact point_hit c.src.ctx c.src.frame c.point (dimension c) eq
  · exact Or.inr batch

/-! An earlier checked caller may choose the entire cut input from its
past. The prefix need not come from an honest generator. Replays of
earlier reads are deliberately *additional* occurrences. A malformed
or abandoned prefix never selects a later test. -/

def prepare (m : Nat) : Option Head → Call (Option Cut)
  | none => DenseJournal.fixed none
  | some a =>
    if a.initial.length ≤ m+10 then
      nextCall (pre a) fun c => DenseJournal.fixed (some c)
    else DenseJournal.fixed none

def pause (m : Nat) (p : Call (Option Head)) : Call (Option Cut) :=
  nextCall p (prepare m)

theorem pause_checked {m : Nat} {p : Call (Option Head)} (ok : DenseJournal.Checked m p) :
    DenseJournal.Checked m (pause m p) := by
  unfold pause
  apply DenseJournal.compose ok
  intro a
  cases a with
  | none => exact DenseJournal.constant m none
  | some a =>
    rw [prepare]
    split
    · rename_i len
      exact DenseJournal.compose (pre_checked a len) (fun c => DenseJournal.constant m (some c))
    · exact DenseJournal.constant m none

theorem pause_at (m : Nat) (p : Call (Option Head)) (H : Oracle) (a : Head)
    (issued : (p H).value = some a) (room : a.initial.length ≤ m+10) :
    pause m p H = ⟨some (pre a H).value,(p H).log ++ (pre a H).log⟩ := by
  simp only [pause,nextCall,issued,prepare,ite_eq_left room,DenseJournal.fixed,List.append_nil]

theorem pause_stop (m : Nat) (p : Call (Option Head)) (H : Oracle)
    (stop : (p H).value = none) :
    pause m p H = ⟨none,(p H).log⟩ := by
  simp only [pause,nextCall,stop,prepare,DenseJournal.fixed,List.append_nil]

theorem pause_outside (m : Nat) (p : Call (Option Head)) (H : Oracle) (a : Head)
    (issued : (p H).value = some a) (wide : ¬ a.initial.length ≤ m+10) :
    pause m p H = ⟨none,(p H).log⟩ := by
  simp only [pause,nextCall,issued,prepare,ite_eq_right wide,DenseJournal.fixed,List.append_nil]

abbrev LogCut := DenseJournal.Entry (Option Cut)

theorem committed {m : Nat} {p : Call (Option Head)} (ok : DenseJournal.Checked m p)
    (H G : Oracle) (fit : DenseDriver.Fits G (pause m p H).log) :
    pause m p H = pause m p G :=
  (pause_checked ok).replay H G fit

def fires (x : LogCut) (H : Oracle) : Prop :=
  ∃ c, x.value = some c ∧ BatchLoss c H

theorem reached (m : Nat) (p : Call (Option Head)) (H : Oracle) (a : Head)
    (issued : (p H).value = some a) (room : a.initial.length ≤ m+10) :
    fires (pause m p H) H ↔
      DenseSixCells.value H (pre a H).value.key ∈ roots (pre a H).value := by
  rw [pause_at m p H a issued room,← batch_iff]
  change (∃ c, some (pre a H).value = some c ∧ BatchLoss c H) ↔ _
  constructor
  · rintro ⟨c,eq,hit⟩
    rw [Option.some.inj eq]
    exact hit
  · exact fun hit => ⟨_,rfl,hit⟩

/-- The entry disjunction itself is proved for the arbitrary ordinary
table. No assumption that the received claims were generated honestly. -/
theorem ideal_entry (m : Nat) (p : Call (Option Head)) (H : Oracle) (a : Head)
    (entry : DenseStandard.EntryEvent a.ctx a.frame ((pre a H).value.layer H)) :
    (p H).value ≠ some a ∨ ¬ a.initial.length ≤ m+10 ∨
    pointHit a.ctx a.frame ((rawPoint (pre a H).value).map Native.point) ∨
    fires (pause m p H) H := by
  by_cases issued : (p H).value = some a
  · by_cases room : a.initial.length ≤ m+10
    · rcases entry_cases (pre a H).value H entry with point | batch
      · exact .inr (.inr (.inl point))
      · exact .inr (.inr (.inr ((reached m p H a issued room).mpr
          ((batch_iff (pre a H).value H).mp batch))))
    · exact .inr (.inl room)
  · exact .inl issued

def bill (x : LogCut) : Nat :=
  match x.value with
  | none => 0
  | some c => if c.key ∈ DenseEightKeys.keys x.log then 2^192 else (roots c).card

theorem key_len (c : Cut) : c.key.length = 8 := List.length_ofFn

theorem earlier (x : LogCut) (c : Cut) (old : c.key ∈ DenseEightKeys.keys x.log) :
    ∃ a ∈ x.log, DenseDriver.partialKey a = c.key := by
  rw [DenseEightKeys.keys,DenseEightLog.keep] at old
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp old
  exact ⟨a,(List.mem_filter.mp mem).1,eq⟩

variable {m : Nat} {q : Call (Option Cut)}

theorem cut_bound (ok : DenseJournal.Checked m q) (H : Oracle) {c : Cut}
    (atCut : (q H).value = some c) :
    ((DenseJournal.tables m q H).filter fun t => fires (q (oracle t)) (oracle t)).card *
        (2^32)^(DenseSixCells.extra c.key (seen (q H).log)) ≤
      (roots c).card * (DenseJournal.tables m q H).card := by
  have eq : ((DenseJournal.tables m q H).filter fun t => fires (q (oracle t)) (oracle t)) =
      (DenseJournal.tables m q H).filter fun t => DenseSixCells.value (oracle t) c.key ∈ roots c := by
    ext t
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro mem
    rw [DenseJournal.tables] at mem
    have same : q (oracle t) = q H := (mem_filter.mp mem).2
    rw [same,fires,atCut]
    constructor
    · rintro ⟨z,h,b⟩
      have eqz := Option.some.inj h
      subst z
      exact (batch_iff c (oracle t)).mp b
    · intro hit
      exact ⟨c,rfl,(batch_iff c (oracle t)).mpr hit⟩
  rw [eq]
  exact DenseSixCells.multiple ok H (k := c.key) (by rw [key_len]; omega) (roots c)

theorem cut_price (ok : DenseJournal.Checked m q) (H : Oracle) :
    ((DenseJournal.tables m q H).filter fun t => fires (q (oracle t)) (oracle t)).card *
        2^192 ≤ bill (q H) * (DenseJournal.tables m q H).card := by
  cases state : (q H).value with
  | none =>
    have empty : ((DenseJournal.tables m q H).filter fun t => fires (q (oracle t)) (oracle t)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro t mem ev
      rw [DenseJournal.tables] at mem
      have same : q (oracle t) = q H := (mem_filter.mp mem).2
      obtain ⟨c,atC,_⟩ := ev
      rw [same,state] at atC
      contradiction
    rw [empty,card_empty,Nat.zero_mul]
    exact Nat.zero_le _
  | some c =>
    simp only [bill,state]
    by_cases old : c.key ∈ DenseEightKeys.keys (q H).log
    · rw [ite_eq_left old,Nat.mul_comm (2^192) (DenseJournal.tables m q H).card]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    · rw [ite_eq_right old]
      have h := cut_bound ok H state
      rw [DenseEightKeys.new_key (key_len c) old,show (2^32 : Nat)^6 = 2^192 by decide] at h
      exact h

/-- Any later decision can restrict the numerator. The sum and denominator
still range over every original ordinary table, including stopped tables. -/
theorem ordinary_price {p : Call (Option Head)} (ok : DenseJournal.Checked m p)
    (later : Blocks.Table m → Prop) :
    (univ.filter fun t : Blocks.Table m =>
      fires (pause m p (oracle t)) (oracle t) ∧ later t).card * 2^209 ≤
    (∑ t : Blocks.Table m, bill (pause m p (oracle t))) * 2^17 := by
  have price := DenseVisitSplit.partition (m := m) (pause m p) bill
    (fun H => fires (pause m p H) H) (cut_price (pause_checked ok))
  rw [show 209 = 192 + 17 by rfl,pow_add,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) price
  intro t ht
  exact mem_filter.mpr ⟨mem_univ t,(mem_filter.mp ht).2.1⟩

#print axioms from_prefix
#print axioms opened
#print axioms pre_checked
#print axioms pre_source
#print axioms pre_log
#print axioms draw_four
#print axioms pre_layer
#print axioms start_eq
#print axioms cut_length
#print axioms dimension
#print axioms group_before
#print axioms last_six
#print axioms unpack
#print axioms coord_decode
#print axioms raw_decode
#print axioms affine_degree
#print axioms affine_eval
#print axioms affine_ne
#print axioms roots_card
#print axioms batch_iff
#print axioms entry_cases
#print axioms pause_checked
#print axioms pause_at
#print axioms pause_stop
#print axioms pause_outside
#print axioms committed
#print axioms reached
#print axioms ideal_entry
#print axioms key_len
#print axioms earlier
#print axioms cut_bound
#print axioms cut_price
#print axioms ordinary_price

/-! Count actual recovery of the weighted request, allowing arbitrary
input generation by the earlier checked caller. The first term on the
right remains a table count. Its raw product bound alone cannot be
substituted for that count. -/
def wrongFrame (a : Head) := ¬ Weighted.Matches a.ctx.d a.ctx.tops a.ctx.e 6 a.frame

/-- This cut is earlier than the batch cut. The witness column and
vertex, both multilinear functions and their entire equality test
are determined before any continuation read of pre. An exposure
already in p's log is retained. -/
def pointTest (p : Call (Option Head)) (H : Oracle) :=
  (p H).value.map fun a =>
    (pointChoice a.ctx a.frame,pointHit a.ctx a.frame,pointCount a.ctx a.frame)

theorem fixed_point {p : Call (Option Head)} (ok : DenseJournal.Checked m p)
    {H G : Oracle} (fit : DenseDriver.Fits G (p H).log) :
    pointTest p H = pointTest p G := by
  unfold pointTest
  rw [ok.replay H G fit]

def rightRequest (a : Head) (H : Oracle) :=
  let l := (pre a H).value.layer H
  Local.correct (Weighted.batch a.ctx.d a.ctx.tops a.ctx.e 6 l.base) [] l.point l.request

theorem request_event (a : Head) (H : Oracle)
    (wrong : wrongFrame a) (right : rightRequest a H) :
    DenseStandard.EntryEvent a.ctx a.frame ((pre a H).value.layer H) := by
  let l := (pre a H).value.layer H
  have link : l.request = Weighted.request a.frame l.point l.base := rfl
  exact DenseStandard.entry_event link wrong right

def erased (m : Nat) (p : Call (Option Head)) (H : Oracle) :=
  ∃ a, (p H).value = some a ∧ a.initial.length ≤ m+10 ∧ wrongFrame a ∧ rightRequest a H

def pointAt (m : Nat) (p : Call (Option Head)) (H : Oracle) :=
  ∃ a, (p H).value = some a ∧ a.initial.length ≤ m+10 ∧ wrongFrame a ∧
    pointHit a.ctx a.frame ((rawPoint (pre a H).value).map Native.point)

theorem erased_cases {p : Call (Option Head)} {H : Oracle} (ev : erased m p H) :
    pointAt m p H ∨ fires (pause m p H) H := by
  obtain ⟨a,issued,room,wrong,right⟩ := ev
  rcases ideal_entry m p H a (request_event a H wrong right) with miss | wide | hit | loss
  · exact False.elim (miss issued)
  · exact False.elim (wide room)
  · exact .inl ⟨a,issued,room,wrong,hit⟩
  · exact .inr loss

theorem erased_price {p : Call (Option Head)} (ok : DenseJournal.Checked m p)
    (later : Blocks.Table m → Prop) :
    (univ.filter fun t : Blocks.Table m =>
      erased m p (oracle t) ∧ later t).card * 2^209 ≤
    (univ.filter fun t : Blocks.Table m => pointAt m p (oracle t)).card * 2^209 +
      (∑ t : Blocks.Table m, bill (pause m p (oracle t))) * 2^17 := by
  let pts := univ.filter fun t : Blocks.Table m => pointAt m p (oracle t)
  let bat := univ.filter fun t : Blocks.Table m =>
    fires (pause m p (oracle t)) (oracle t) ∧ later t
  have sub : (univ.filter fun t : Blocks.Table m =>
      erased m p (oracle t) ∧ later t) ⊆ pts ∪ bat := by
    intro t ht
    obtain ⟨mem,hit,yes⟩ := mem_filter.mp ht
    rcases erased_cases hit with pt | loss
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,pt⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem,loss,yes⟩))
  have bound := Nat.mul_le_mul_right (2^209) ((card_le_card sub).trans (card_union_le pts bat))
  rw [Nat.add_mul] at bound
  exact bound.trans (Nat.add_le_add (Nat.le_refl _) (ordinary_price ok later))

#print axioms fixed_point
#print axioms request_event
#print axioms erased_cases
#print axioms erased_price

/-! A real sumcheck round. Keep failed validation separate from an
algebraic loss. In particular the action comparison itself can fail
after the compression, so the test below does not require that comparison
in order to reserve a charge. -/

def cubicSet (b : Local.Frame) := univ.filter (Local.loss b)

attribute [local irreducible] cubicSet

theorem cubic_card (b : Local.Frame) : (cubicSet b).card ≤ 729 * 4 :=
  by unfold cubicSet; exact Local.round_count b

def healed (b : Local.Frame) (h : Hashes) :=
  let u := Gkr.step h b.seed b.p b.msg
  Local.correct b.terms (b.prior ++ [dec6 u.2.1]) b.tail u.2.2 ∨ dec6 u.2.2.weight = 0

theorem cubic_iff (b : Local.Frame) (h : Hashes) :
    b.draw h ∈ cubicSet b ↔ b.ready ∧ healed b h := by
  rw [cubicSet,mem_filter,and_iff_right (mem_univ _)]
  exact Local.step_loss b h

theorem cubic_roots (b : Local.Frame) (live : b.ready) :
    dec6 b.req.weight ≠ 0 ∧
      ∃ P : L[X], P ≠ 0 ∧ P.natDegree ≤ 4 ∧
        ∀ x : NativeSampler.Memory.Lane, x ∈ cubicSet b ↔
          P.eval (Native.point (NativeSampler.words x)) = 0 := by
  obtain ⟨nz,d,_,_,_,nonzero,degree,hit⟩ := Local.discrepancy b live
  refine ⟨nz,(d.proposed - d.actual) * NativeSampler.eqLine d.coordinate,nonzero,degree,?_⟩
  intro x
  rewrite [cubicSet,mem_filter,and_iff_right (mem_univ _),hit x,eval_mul,eval_sub,
    NativeSampler.eq_eval,mul_eq_zero,sub_eq_zero]
  rfl

theorem reject (h : Hashes) (p : Elem) (ps : List Elem) (s : Seed) (r : Gkr.Request)
    (c : DenseGkr.Cursor) (failed : DenseGkr.validRound h s c r = false) :
    DenseGkr.consume h (p::ps) s r c = none := by
  rw [DenseGkr.consume,failed,ite_eq_right (by decide : ¬ false = true)]

/-- At a checked round with a false incoming claim, either the challenge
is in the reserved set or the successor still has a false claim and
a nonzero weight. No nonzero incoming weight is assumed. -/
theorem round_step {h : Hashes} {s : Seed} {r : Gkr.Request} {c : DenseGkr.Cursor}
    (ts : Local.Terms) (prior : List L) (p : Elem) (ps : List Elem)
    (valid : DenseGkr.validRound h s c r = true)
    (wrong : ¬ Local.correct ts prior (p::ps) r) :
    let b : Local.Frame := ⟨ts,prior,r,s,p,ps,c.tape.take 24⟩
    let u := Gkr.step h s p b.msg
    b.ready ∧ dec6 r.weight ≠ 0 ∧
      (b.draw h ∈ cubicSet b ∨
        (¬ Local.correct ts (prior ++ [dec6 u.2.1]) ps u.2.2 ∧ dec6 u.2.2.weight ≠ 0)) := by
  intro b u
  obtain ⟨_,_,len,_,ends,_⟩ := DenseGkr.checked_round valid
  have live : b.ready := ⟨len,ends,wrong⟩
  refine ⟨live,(cubic_roots b live).1,?_⟩
  by_cases yes : healed b h
  · exact .inl ((cubic_iff b h).mpr ⟨live,yes⟩)
  · exact .inr ⟨fun e => yes (.inl e),fun e => yes (.inr e)⟩

def Rows (h : Hashes) (c : DenseGkr.Cursor) (i : Nat) (b : Local.Frame) :=
  b.msg = (c.tape.drop (24*i)).take 24 ∧ b.msg.length = 24 ∧
  b.msg.all canonical = true ∧ roundOK b.req b.msg = true ∧
  c.pos + 24*i < 2^32 ∧
  (c.calls.drop (14*i)).take 14 = DenseGkr.record (c.pos + 24*i) b.req ∧
  (c.actions.drop (46*i)).take 46 =
    GkrDigestSteps.commit c.prior (b.seed.get,b.msg) ++
    GkrDigestSteps.digest c.prior (h.chain b.seed b.msg).get

theorem rows_next {h : Hashes} {c : DenseGkr.Cursor} {i : Nat} {b : Local.Frame}
    (ok : Rows h c.next i b) : Rows h c (i+1) b := by
  have a : 24*(i+1) = 24+24*i := by omega
  have d : 14*(i+1) = 14+14*i := by omega
  have e : 46*(i+1) = 46+46*i := by omega
  unfold Rows at ok ⊢
  simp only [DenseGkr.Cursor.next,DenseGkr.Cursor.skip,List.drop_drop,Nat.add_assoc] at ok
  rw [a,d,e]
  exact ok

theorem scan_rows {h : Hashes} {ps : List Elem} {s : Seed} {q : Gkr.Request}
    {c : DenseGkr.Cursor} {out : DenseGkr.End} {i : Nat} {z : Local.Sample}
    (ts : Local.Terms) (prior : List L) (run : DenseGkr.consume h ps s q c = some out)
    (pos : (Local.scan h ts ps s q prior c.tape)[i]? = some z) :
    Rows h c i z.1 ∧ z.2 = z.1.draw h := by
  induction ps generalizing s q c out prior i with
  | nil => simp [Local.scan] at pos
  | cons p ps ih =>
    rw [DenseGkr.consume] at run
    split at run
    · rename_i valid
      obtain ⟨last,more,_⟩ := Option.map_eq_some_iff.mp run
      rw [Local.scan] at pos
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq] at pos
        subst z
        obtain ⟨lt,req,len,canon,ends,acts⟩ := DenseGkr.checked_round valid
        exact ⟨⟨rfl,len,canon,ends,lt,req,acts⟩,rfl⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at pos
        let u := Gkr.step h s p (c.tape.take 24)
        have rest := ih (i := i) (s := u.1) (q := u.2.2) (c := c.next) (out := last)
          (prior := prior ++ [dec6 u.2.1]) more pos
        exact ⟨rows_next rest.1,rest.2⟩
    · contradiction

/-- Recover the actual sumcheck invocation from a successful product
descent. This lemma does not require an honestly generated transcript. -/
theorem first_consume {a b : DenseGkr.State} {h : Hashes}
    (prod : DenseProduct.products.foldlM (DenseGkr.runLayer h) a = some b) :
    ∃ m, DenseGkr.consume h a.layer.point a.layer.seed a.layer.request a.rest = some m := by
  have shape : DenseProduct.products = DenseGkr.Kind.product 4 :: DenseProduct.products.tail := rfl
  rw [shape] at prod
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at prod
  obtain ⟨_,step,_⟩ := prod
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,m,run,_⟩ := step
  exact ⟨m,run⟩

def relationAt (ctx : DenseStandard.Context) (a : Layer) :=
  DenseGkr.terms (DenseProduct.reads ctx.d ctx.tops ctx.e)
    (DenseProduct.writes ctx.d ctx.tops ctx.e) 19 (dec6 a.base)

def rebuildFrame (x : Head) (i : Fin 4) (older msg : Words) : Option Local.Frame :=
  let a := (pre x concrete).value.layer concrete
  Local.preFrame Blake.hashes (relationAt x.ctx a) i.val a.point a.seed a.request [] older msg

def Posted (x : Head) (i : Fin 4) (c : DenseGkr.Cursor) (b : Local.Frame) :=
  rebuildFrame x i (c.tape.take (24*i.val)) ((c.tape.drop (24*i.val)).take 24) = some b ∧
  Rows Blake.hashes c i.val b ∧ b.draw Blake.hashes ∈ cubicSet b

theorem posted {a b : DenseGkr.State} (x : Head) (i : Fin 4)
    (start : (pre x concrete).value.layer concrete = a.layer)
    (prod : DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b)
    (loss : DenseProduct.RoundLoss Blake.hashes (relationAt x.ctx a.layer) a i.val) :
    ∃ r, Posted x i a.rest r := by
  obtain ⟨m,run⟩ := first_consume prod
  obtain ⟨z,atZ,bad⟩ := loss
  obtain ⟨row,draw⟩ := scan_rows (relationAt x.ctx a.layer) [] run atZ
  rw [draw] at bad
  refine ⟨z.1,?_,row,by unfold cubicSet; exact mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  dsimp only [rebuildFrame]
  rw [start,Local.preFrame_spec,List.getElem?_map,atZ,Option.map_some]

#print axioms cubic_card
#print axioms cubic_iff
#print axioms cubic_roots
#print axioms reject
#print axioms round_step
#print axioms rows_next
#print axioms scan_rows
#print axioms first_consume
#print axioms posted

/-! Refine the original residual ledger, retaining the same session,
failed comparisons, occurrence indices and subsequent alternatives. -/

def OtherProduct (x : Head) (a b : DenseGkr.State) :=
  let f := DenseProduct.reads x.ctx.d x.ctx.tops x.ctx.e
  let g := DenseProduct.writes x.ctx.d x.ctx.tops x.ctx.e
  DenseProduct.First f g Blake.hashes a b DenseProduct.products ∧
    ∃ j i s, j < 20 ∧ i < 4+j+2 ∧ (j ≠ 0 ∨ 4 ≤ i) ∧
      (DenseProduct.products.take j).foldlM (DenseGkr.runLayer Blake.hashes) a = some s ∧
      s.layer.point.length = 4+j ∧ DenseProduct.Event f g (19-j) Blake.hashes s i ∧
      ∀ n, DenseProduct.Event f g (19-j) Blake.hashes s n → i ≤ n

def RoundHit (x : Head) (a : DenseGkr.State) :=
  ∃ (i : Fin 4) (b : Local.Frame), Posted x i a.rest b ∧
    ∀ j, DenseProduct.Event (DenseProduct.reads x.ctx.d x.ctx.tops x.ctx.e)
      (DenseProduct.writes x.ctx.d x.ctx.tops x.ctx.e) 19 Blake.hashes a j → i.val ≤ j

theorem product_split (x : Head) {a b : DenseGkr.State}
    (start : (pre x concrete).value.layer concrete = a.layer)
    (prod : DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b)
    (hit : DenseProduct.First (DenseProduct.reads x.ctx.d x.ctx.tops x.ctx.e)
      (DenseProduct.writes x.ctx.d x.ctx.tops x.ctx.e) Blake.hashes a b DenseProduct.products) :
    RoundHit x a ∨ OtherProduct x a b := by
  obtain ⟨j,i,s,lt,small,run,dim,event,least⟩ := DenseProduct.first_position hit
  by_cases late : j ≠ 0 ∨ 4 ≤ i
  · exact .inr ⟨hit,j,i,s,lt,small,late,run,dim,event,least⟩
  have zero : j = 0 := by omega
  have early : i < 4 := by omega
  subst j
  have same : a = s := Option.some.inj (show some a = some s from run)
  subst s
  rcases event with round | ⟨_,k,_,idx,_⟩
  · obtain ⟨r,found⟩ := posted x ⟨i,early⟩ start prod round
    exact .inl ⟨⟨i,early⟩,r,found,least⟩
  · omega

def FrontEvent (x : Head) (a b t : DenseGkr.State) :=
  let c := (pre x concrete).value
  pointHit x.ctx x.frame ((rawPoint c).map Native.point) ∨
    DenseSixCells.value concrete c.key ∈ roots c ∨
    RoundHit x a ∨ OtherProduct x a b ∨ DenseBatch.Early x.ctx b t

theorem front_event (x : Head) {a b t : DenseGkr.State}
    (start : (pre x concrete).value.layer concrete = a.layer)
    (prod : DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b)
    (early : DenseBatch.Earlier x.ctx x.frame a b t) : FrontEvent x a b t := by
  rcases early with entry | first | std
  · rw [← start] at entry
    let c := (pre x concrete).value
    have hit : DenseStandard.EntryEvent c.src.ctx c.src.frame (c.layer concrete) := entry
    rcases entry_cases c concrete hit with point | batch
    · exact .inl point
    · exact .inr (.inl ((batch_iff c concrete).mp batch))
  · rcases product_split x start prod first with yes | later
    · exact .inr (.inr (.inl yes))
    · exact .inr (.inr (.inr (.inl later)))
  · exact .inr (.inr (.inr (.inr std)))

open DenseFoldResidual (Submission Site)
open DenseReceived (Session)

def Located (d : Submission) (s : Session) (u : DenseWhir.Fold) (xs : List Site) :=
  ∃ (lo hi : Word) (a b : DenseGkr.State),
    let x := header d.jobs d.view d.e lo hi d.ref
    DenseGkr.begin? d.view d.e d.ref ⟨0,d.tape,d.calls,0,d.reads,d.actions⟩ = some a ∧
    d.tape.take 136 = d.view.tops ++ d.view.init ∧
    d.tape[136]? = some lo ∧ d.tape[137]? = some hi ∧
    (d.tape.drop 138).take 192 = x.frame ∧ Reduction.frame x.frame 6 = true ∧
    fromTape d.jobs d.view d.e (d.tape.take 330) = some x ∧
    (pre x concrete).value.layer concrete = a.layer ∧
    a.rest.pos = 330 ∧ a.rest.tape = d.tape.drop 330 ∧
    a.rest.calls = d.calls ∧ a.rest.prior = 7 ∧
    DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
    DenseProduct.standards.foldlM (DenseWhir.checkedLayer d.view.tops d.e) b = some s.gkr ∧
    (DensePrefixEvents.selected d.jobs d.view d.e d.tape ∨
      FrontEvent x a b s.gkr ∨
      d.view.init ≠ DenseBaseError.capOf d.jobs ∨
      DenseBaseError.conflict d.jobs s.next (DenseBatch.gamma s.foldSeed) s.opening ∨
      DenseFoldResidual.SixthLoss s u d.jobs xs)

theorem refine_ledger {d : Submission} {s : Session} {u : DenseWhir.Fold} {xs : List Site}
    (event : DenseFoldResidual.LedgerEvent d.view d.e d.ref d.tape d.calls d.reads d.actions
      s u d.jobs xs) : Located d s u xs := by
  obtain ⟨a,b,beginRun,prod,std,rest⟩ := event
  obtain ⟨lo,hi,head,left,right,frame,size,layer,pos,tape,calls,prior⟩ :=
    DenseGkr.checked_front beginRun
  let x := header d.jobs d.view d.e lo hi d.ref
  have start : (pre x concrete).value.layer concrete = a.layer :=
    (start_eq d.jobs d.view d.e lo hi d.ref).trans layer.symm
  refine ⟨lo,hi,a,b,beginRun,head,left,right,frame,size,
    opened left right frame,start,pos,tape,calls,prior,prod,std,?_⟩
  rcases rest with selected | early | other
  · exact .inl selected
  · exact .inr (.inl (front_event x start prod early))
  · exact .inr (.inr other)

/-- Registration is checked on the actual arbitrary submission. A false
check stays false. The original checked record and its classification are
kept even on the agreement branch. -/
theorem registered (d : Submission) :
    d.ok = false ∨
    ∃ s u xs, DenseFoldResidual.Checked d s u xs ∧
      (Weighted.Matches d.jobs d.view.tops d.e 6 d.ref ∨
        (pointCount ⟨d.jobs,d.view.tops,d.e⟩ d.ref * 2^192 ≤ 4 * 729 * (2^192)^4 ∧
          Located d s u xs)) := by
  cases result : d.ok with
  | false => exact .inl rfl
  | true =>
    obtain ⟨s,u,xs,checked⟩ := DenseFoldResidual.registered (d := d) result
    refine .inr ⟨s,u,xs,checked,?_⟩
    by_cases equal : Weighted.Matches d.jobs d.view.tops d.e 6 d.ref
    · exact .inl equal
    · exact .inr ⟨point_count ⟨d.jobs,d.view.tops,d.e⟩ d.ref equal,
        refine_ledger (d := d) (checked.cover equal)⟩

#print axioms product_split
#print axioms front_event
#print axioms refine_ledger
#print axioms registered

/-! One predeclared selection in the vector experiment. This is a
different experiment from the ordinary-table count. A route supplies
only a visible prefix and a raw key classification. It cannot select
a polynomial or a reply. No call is skipped on account of a later
rejection. A selected repeat terminates the search too. -/

open NativeMemoryTrials (space)
attribute [local irreducible] space

def port (b : Local.Frame) : GkrReads.Key := (b.seed.get,b.msg)

structure Before where
  src : Head
  i : Fin 4
  older : Words

def checkKey (u : Before) (k : GkrReads.Key) : Option Local.Frame :=
  match rebuildFrame u.src u.i u.older k.2 with
  | none => none
  | some b =>
    if u.older.length = 24*u.i.val ∧ b.msg.length = 24 ∧ port b = k then some b else none

def priorTo (x : Head) (i : Fin 4) (c : DenseGkr.Cursor) : Before :=
  ⟨x,i,c.tape.take (24*i.val)⟩

theorem check_posted {x : Head} {i : Fin 4} {c : DenseGkr.Cursor} {b : Local.Frame}
    (ok : Posted x i c b) : checkKey (priorTo x i c) (port b) = some b := by
  have msg := ok.2.1.1
  have len := ok.2.1.2.1
  have slice := len
  rw [msg,List.length_take,List.length_drop] at slice
  have prior : (priorTo x i c).older.length = 24*i.val := by
    change (c.tape.take (24*i.val)).length = _
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have built : rebuildFrame (priorTo x i c).src (priorTo x i c).i
      (priorTo x i c).older (port b).2 = some b := by
    change rebuildFrame x i (c.tape.take (24*i.val)) b.msg = _
    rw [msg]
    exact ok.1
  rewrite [checkKey,built]
  exact ite_eq_left ⟨prior,len,rfl⟩

/-- Only used for the current step. The decoder consumes words 0..5.
The last two words have no effect on that step's discrepancy. -/
def oneReply (v : NativeSampler.Memory.Lane) : Hashes :=
  ⟨Blake.hashes.hash,fun s msg => VerifierReads.seedOf (GkrVisible.restore (s.get,msg) v)⟩

theorem draw_reply (b : Local.Frame) (v : NativeSampler.Memory.Lane) :
    b.draw (oneReply v) = v := by
  change GkrReads.rawLane (VerifierReads.seedOf (GkrVisible.restore (port b) v)).get = _
  rw [GkrReads.seed_get,GkrVisible.first_six]

theorem reply_loss (b : Local.Frame) (v : NativeSampler.Memory.Lane) :
    v ∈ cubicSet b ↔ b.ready ∧ healed b (oneReply v) := by
  have eq := cubic_iff b (oneReply v)
  rw [draw_reply] at eq
  exact eq

variable {J K : Type}

structure Route (J : Type) where
  raw : GkrVisible.Source J
  before : Blocks.WorkView.Seen J → J → Option Before

def pick (s : Scenario J K) (r : Route J) : FirstVisit.Pick J := fun h k =>
  if s.next (visible s h) = some (k,.full) ∧ mode s k = true then
    match r.before (visible s h) k, r.raw k with
    | some u,some key => checkKey u key
    | _,_ => none
  else none

theorem precommit (s : Scenario J K) (r : Route J) {h h' : Blocks.Log J} (k : J)
    (same : visible s h = visible s h') : pick s r h k = pick s r h' k := by
  unfold pick
  rw [same]

theorem routed {s : Scenario J K} {r : Route J} {h : Blocks.Log J} {k : J}
    {x : Head} {i : Fin 4} {c : DenseGkr.Cursor} {b : Local.Frame}
    (ok : Posted x i c b) (next : s.next (visible s h) = some (k,.full))
    (active : mode s k = true) (prior : r.before (visible s h) k = some (priorTo x i c))
    (key : r.raw k = some (port b)) : pick s r h k = some b := by
  have full : s.next (visible s h) = some (k,.full) ∧ mode s k = true := ⟨next,active⟩
  rewrite [pick,ite_eq_left full,prior,key]
  exact check_posted ok

theorem visible_lane {s : Scenario J K} {h : Blocks.Log J} {k : J}
    (next : s.next (visible s h) = some (k,.full)) (active : mode s k = true)
    (f : Local.Tables J) :
    (visible s ((k,(f k).val)::h)).head? =
      some (k,Blocks.WorkView.Visible.memory (f k).val.2) ∧
    GkrVisible.lane (Blocks.WorkView.Visible.memory (f k).val.2) =
      some (FirstVisit.lane (f k)) := by
  refine ⟨?_,rfl⟩
  change some (k,Blocks.WorkView.reveal (mode s k)
    (((s.next (visible s h)).map Prod.snd).getD .probe) (f k).val) = _
  rewrite [next,active]
  rfl

def seek (s : Scenario J K) (r : Route J) (f : Local.Tables J) :
    Nat → Blocks.Log J → Option (Blocks.Log J × J × Local.Frame)
  | 0,_ => none
  | n+1,h =>
    match ask s h with
    | none => none
    | some k =>
      match pick s r h k with
      | some b => some (h,k,b)
      | none => seek s r f n ((k,(f k).val)::h)

variable {s : Scenario J K} {r : Route J} {f : Local.Tables J}
  {h : Blocks.Log J} {k : J} {b : Local.Frame}

theorem selected_fresh {n : Nat} {start : Blocks.Log J}
    (stop : seek s r f n start = some (h,k,b)) (fresh : k ∉ h.map Prod.fst) :
    FirstVisit.select (ask s) (pick s r) f n start = some (k,b) := by
  induction n generalizing start with
  | zero => simp [seek] at stop
  | succ n ih =>
    cases asked : ask s start with
    | none => simp [seek,asked] at stop
    | some j =>
      cases mark : pick s r start j with
      | none =>
        simp only [seek,asked,mark] at stop
        have miss : (if j ∈ start.map Prod.fst then none else pick s r start j) = none := by
          split
          · rfl
          · exact mark
        simp only [FirstVisit.select,asked,miss]
        exact ih stop
      | some a =>
        simp only [seek,asked,mark,Option.some.injEq,Prod.mk.injEq] at stop
        obtain ⟨rfl,rfl,rfl⟩ := stop
        simp only [FirstVisit.select,asked,ite_eq_right fresh,mark]

def reused (r : Route J) (h : Blocks.Log J) (k : J) : Prop :=
  k ∈ h.map Prod.fst ∨ ∃ j ∈ h.map Prod.fst, r.raw j = r.raw k

def oldVisit (s : Scenario J K) (r : Route J) (f : Local.Tables J) :=
  ∃ h k b, seek s r f s.fuel [] = some (h,k,b) ∧ reused r h k

def repaired (s : Scenario J K) (r : Route J) (f : Local.Tables J) :=
  ∃ h k b, seek s r f s.fuel [] = some (h,k,b) ∧
    b.ready ∧ healed b (oneReply (FirstVisit.lane (f k)))

theorem no_selection (stop : seek s r f s.fuel [] = none) :
    ¬ repaired s r f ∧ ¬ oldVisit s r f := by
  constructor <;> rintro ⟨a,j,z,hit,_⟩ <;> rw [stop] at hit <;> contradiction

theorem vector_inclusion (hit : repaired s r f) :
    Local.lost (FirstVisit.view (ask s) (pick s r) s.fuel f) ∨ oldVisit s r f := by
  obtain ⟨a,j,z,sel,live,loss⟩ := hit
  by_cases old : reused r a j
  · exact .inr ⟨a,j,z,sel,old⟩
  left
  have first := selected_fresh sel (fun mem => old (.inl mem))
  rw [FirstVisit.view,first,Option.map_some]
  have mem : FirstVisit.lane (f j) ∈ cubicSet z :=
    (reply_loss z (FirstVisit.lane (f j))).mpr ⟨live,loss⟩
  rw [cubicSet,mem_filter] at mem
  exact mem.2

theorem vector_price [Fintype J] (s : Scenario J K) (r : Route J)
    (later : Local.Tables J → Prop) :
    ((tables J space).filter fun f => repaired s r f ∧ later f).card * 2^209 ≤
      Local.units * (tables J space).card +
      ((tables J space).filter (oldVisit s r)).card * 2^209 := by
  let good := (tables J space).filter fun f =>
    Local.lost (FirstVisit.view (ask s) (pick s r) s.fuel f)
  let old := (tables J space).filter (oldVisit s r)
  have sub : ((tables J space).filter fun f => repaired s r f ∧ later f) ⊆ good ∪ old := by
    intro t ht
    obtain ⟨mem,hit,_⟩ := mem_filter.mp ht
    rcases vector_inclusion hit with fresh | prior
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,fresh⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem,prior⟩))
  have bound := Nat.mul_le_mul_right (2^209) ((card_le_card sub).trans (card_union_le good old))
  rw [Nat.add_mul] at bound
  exact bound.trans (Nat.add_le_add (FirstVisit.round_bound s (pick s r)) (Nat.le_refl _))

#print axioms check_posted
#print axioms draw_reply
#print axioms reply_loss
#print axioms precommit
#print axioms routed
#print axioms visible_lane
#print axioms selected_fresh
#print axioms no_selection
#print axioms vector_inclusion
#print axioms vector_price

/-! Apply the bound at the verifier step itself. The remaining two
digest words, cursor, action rows and downstream decisions can be
chosen arbitrarily. Only the six raw words used in this step are
compared against the selected response. No successful suffix is
needed, even for a partially received layer. -/

def recoveredStep (s : Scenario J K) (r : Route J) (f : Local.Tables J) :=
  ∃ (a : Blocks.Log J) (j : J) (z : Local.Frame) (H : Hashes) (c : DenseGkr.Cursor),
    seek s r f s.fuel [] = some (a,j,z) ∧
    c.tape.take 24 = z.msg ∧ z.draw H = FirstVisit.lane (f j) ∧
    DenseGkr.validRound H z.seed c z.req = true ∧
    ¬ Local.correct z.terms z.prior (z.p :: z.tail) z.req ∧ healed z H

theorem recovered_loss (ev : recoveredStep s r f) : repaired s r f := by
  obtain ⟨a,j,z,H,c,sel,msg,lane,valid,wrong,yes⟩ := ev
  obtain ⟨_,_,len,_,ends,_⟩ := DenseGkr.checked_round valid
  rw [msg] at len ends
  have live : z.ready := ⟨len,ends,wrong⟩
  refine ⟨a,j,z,sel,(reply_loss z _).mp ?_⟩
  rw [← lane]
  exact (cubic_iff z H).mpr ⟨live,yes⟩

theorem step_cases (s : Scenario J K) (r : Route J) (f : Local.Tables J)
    (H : Hashes) (c : DenseGkr.Cursor) :
    seek s r f s.fuel [] = none ∨
    ∃ a j z, seek s r f s.fuel [] = some (a,j,z) ∧
      (c.tape.take 24 ≠ z.msg ∨
       (DenseGkr.validRound H z.seed c z.req = false ∧
        DenseGkr.consume H (z.p :: z.tail) z.seed z.req c = none) ∨
       z.draw H ≠ FirstVisit.lane (f j) ∨
       Local.correct z.terms z.prior (z.p :: z.tail) z.req ∨
       recoveredStep s r f ∨
       (let u := Gkr.step H z.seed z.p z.msg
        ¬ Local.correct z.terms (z.prior ++ [dec6 u.2.1]) z.tail u.2.2 ∧
          dec6 u.2.2.weight ≠ 0)) := by
  cases sel : seek s r f s.fuel [] with
  | none => exact .inl rfl
  | some row =>
    obtain ⟨a,j,z⟩ := row
    refine .inr ⟨a,j,z,rfl,?_⟩
    by_cases msg : c.tape.take 24 = z.msg
    · right
      cases valid : DenseGkr.validRound H z.seed c z.req with
      | false => exact .inl ⟨rfl,reject H z.p z.tail z.seed z.req c valid⟩
      | true =>
        right
        by_cases lane : z.draw H = FirstVisit.lane (f j)
        · right
          by_cases correct : Local.correct z.terms z.prior (z.p :: z.tail) z.req
          · exact .inl correct
          · right
            by_cases good : healed z H
            · exact .inl ⟨a,j,z,H,c,sel,msg,lane,valid,correct,good⟩
            · exact .inr ⟨fun eq => good (.inl eq),fun eq => good (.inr eq)⟩
        · exact .inl lane
    · exact .inl msg

theorem step_price [Fintype J] (s : Scenario J K) (r : Route J)
    (later : Local.Tables J → Prop) :
    ((tables J space).filter fun f => recoveredStep s r f ∧ later f).card * 2^209 ≤
      Local.units * (tables J space).card +
      ((tables J space).filter (oldVisit s r)).card * 2^209 := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (vector_price s r later)
  intro t ht
  obtain ⟨mem,ev,yes⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem,recovered_loss ev,yes⟩

#print axioms recovered_loss
#print axioms step_cases
#print axioms step_price

/-- Compare the selected occurrence using the raw prefix and physical
port. Neither the selected frame nor the loss is supplied as a match.
These checks test correspondence with one experiment. -/
def aligned (s : Scenario J K) (r : Route J) (f : Local.Tables J)
    (x : Head) (i : Fin 4) (c : DenseGkr.Cursor) (b : Local.Frame) :=
  ∃ a j z, seek s r f s.fuel [] = some (a,j,z) ∧
    s.next (visible s a) = some (j,.full) ∧ mode s j = true ∧
    r.before (visible s a) j = some (priorTo x i c) ∧
    r.raw j = some (port b) ∧ FirstVisit.lane (f j) = b.draw Blake.hashes

theorem seek_pick {n : Nat} {start : Blocks.Log J}
    (stop : seek s r f n start = some (h,k,b)) :
    pick s r h k = some b := by
  induction n generalizing start with
  | zero => simp [seek] at stop
  | succ n ih =>
    cases asked : ask s start with
    | none => simp [seek,asked] at stop
    | some j =>
      cases mark : pick s r start j with
      | none =>
        simp only [seek,asked,mark] at stop
        exact ih stop
      | some a =>
        simp only [seek,asked,mark,Option.some.injEq,Prod.mk.injEq] at stop
        obtain ⟨rfl,rfl,rfl⟩ := stop
        exact mark

theorem aligned_loss {x : Head} {i : Fin 4} {c : DenseGkr.Cursor}
    (ok : Posted x i c b) (matchPort : aligned s r f x i c b) : repaired s r f := by
  obtain ⟨a,j,z,sel,next,active,prior,key,answer⟩ := matchPort
  have same : z = b :=
    Option.some.inj ((seek_pick sel).symm.trans (routed ok next active prior key))
  subst z
  refine ⟨a,j,b,sel,(reply_loss b _).mp ?_⟩
  rw [answer]
  exact ok.2.2

def unbound (s : Scenario J K) (r : Route J) (f : Local.Tables J)
    (x : Head) (c : DenseGkr.Cursor) :=
  ∃ i b, Posted x i c b ∧ ¬ aligned s r f x i c b

theorem received_visit (s : Scenario J K) (r : Route J) (f : Local.Tables J)
    {x : Head} {a : DenseGkr.State} (hit : RoundHit x a) :
    unbound s r f x a.rest ∨ oldVisit s r f ∨
    Local.lost (FirstVisit.view (ask s) (pick s r) s.fuel f) := by
  obtain ⟨i,z,postedHere,_⟩ := hit
  by_cases yes : aligned s r f x i a.rest z
  · exact .inr (vector_inclusion (aligned_loss postedHere yes)).symm
  · exact .inl ⟨i,z,postedHere,yes⟩

/-- Even when the alleged received transcript varies with the entire
table, the comparison is against a single pre-answer selection. The
occurrence and response comparisons are part of the event being counted.
Unmatched occurrences are left outstanding by received_visit. -/
def compared (s : Scenario J K) (r : Route J) (f : Local.Tables J) :=
  ∃ x i c b, Posted x i c b ∧ aligned s r f x i c b

theorem received_price [Fintype J] (s : Scenario J K) (r : Route J)
    (later : Local.Tables J → Prop) :
    ((tables J space).filter fun f => compared s r f ∧ later f).card * 2^209 ≤
      Local.units * (tables J space).card +
      ((tables J space).filter (oldVisit s r)).card * 2^209 := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (vector_price s r later)
  intro t ht
  obtain ⟨mem,⟨x,i,c,z,postedHere,matchPort⟩,yes⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem,aligned_loss postedHere matchPort,yes⟩

#print axioms seek_pick
#print axioms aligned_loss
#print axioms received_visit
#print axioms received_price

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrReceived
end
