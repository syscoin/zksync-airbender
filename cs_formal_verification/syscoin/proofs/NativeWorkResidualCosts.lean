import NativeWorkLocalPrices
import NativeWorkVisibleRecording

/-!
Price two *ideal stopped-journal* events. Neither event is a statement
about the frequency of a physical recording. A checked recording gives
pointwise implications when the corresponding journal comparison holds.
All other histories remain in the projection, including failed attempts.

For GKR the fixed source on a key predicts a single six-limb answer.
Price two distinct successful predictions, allowing the caller to choose
keys adaptively. For WHIR count the entire image of the physical draw map
on all requests, keeping the unused dimensions of the table free.
-/
set_option autoImplicit false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualCosts
open QueryOracle FreshTrials Finset WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space Draw)
open NativeSampler.Memory (Lane)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open MeasuredBudget (Positions residual)
open WhirLocal
open WhirLocal.Packing (Slots)
open LocalPrices (Sheet Assignment Tag gap debit)
open GkrVisible (Source response)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit NativeSampler.support Fintype.card
  ReleaseReadback.model GkrVisible.response WhirLocal.Visible.emit

variable {J K S W α : Type} {s : Scenario J K} {plan : Plan J} {f g : VectorTable J}
  {n d u : Nat} {v : Release} {h : Log J}

section Predictions
local notation "D" => (2^192 : Nat)
local notation "A" => Answer space

def predicted (src : Source J) (j : J) (x : Lane) : Prop :=
  ∃ k, src j = some k ∧ x = GkrReads.rawLane (response k)

theorem prediction_rate (src : Source J) (j : J) :
    ResidualBudget.Rate (fun x => predicted src j x.2.2.2) D 1 := by
  apply ResidualPrices.lane_rate
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨_,k,hk,rfl⟩ := mem_filter.mp ha
  obtain ⟨_,l,hl,rfl⟩ := mem_filter.mp hb
  cases Option.some.inj (hk.symm.trans hl)
  rfl

/-- Distinct matching keys anywhere in the full log. Even a probe
which did not expose the lane can contribute to this upper bound. -/
def matched (src : Source J) (log : Log J) : Finset J :=
  ((log.filter fun p => decide (predicted src p.1 p.2.2.2.2)).map Prod.fst).toFinset

theorem mem_matched (src : Source J) (j : J) (log : Log J) :
    j ∈ matched src log ↔ ∃ x, (j,x) ∈ log ∧ predicted src j x.2.2.2 := by
  simp only [matched,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,x⟩,⟨mem,yes⟩,rfl⟩
    exact ⟨x,mem,yes⟩
  · rintro ⟨x,mem,yes⟩
    exact ⟨(j,x),⟨mem,yes⟩,rfl⟩

private theorem extend (src : Source J) (j : J) (x : Reply Draw) (log : Log J) :
    matched src ((j,x)::log) =
      if predicted src j x.2.2.2 then insert j (matched src log) else matched src log := by
  by_cases yes : predicted src j x.2.2.2 <;>
    simp only [matched,List.filter_cons,yes,decide_true,decide_false,↓reduceIte,
      Bool.false_eq_true,List.map_cons,List.toFinset_cons]

private theorem prior {cs : List (Cursor J)} {j : J}
    (run : Prefix s workers g plan h cs) (old : j ∈ keys h) : (j,(g j).val) ∈ h := by
  induction run with
  | nil => simp [keys] at old
  | reply _ _ _ ih =>
    simp only [keys,List.mem_toFinset,List.map_cons,List.mem_cons] at old
    rcases old with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (List.mem_toFinset.mpr h))

private def bank (B m r : Nat) := if r = 0 then m*m else if r = 1 then m*B else B*B

private theorem fresh_step {B : Nat} {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P]
    (one : (univ.filter P).card * B ≤ 1 * Fintype.card X) (m r : Nat) :
    (∑ x, bank B m (if P x then r+1 else r)) ≤ bank B (m+1) r * Fintype.card X := by
  rw [Nat.one_mul] at one
  by_cases done : 2 ≤ r
  · have fixed (k t : Nat) (ht : 2 ≤ t) : bank B k t = B*B := by
      rw [bank,ite_eq_right (show t ≠ 0 by omega),ite_eq_right (show t ≠ 1 by omega)]
    have same (x : X) : bank B m (if P x then r+1 else r) = B*B :=
      fixed _ _ (by split <;> omega)
    simp only [same,sum_const,card_univ,smul_eq_mul,fixed (m+1) r done]
    exact (Nat.mul_comm ..).le
  let w := if r = 0 then m else B
  have step (x : X) : bank B m (if P x then r+1 else r) ≤
      (if P x then B else 0) * w + bank B m r := by
    by_cases yes : P x
    · rw [ite_eq_left yes,ite_eq_left yes]
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · change m*B ≤ B*m + m*m
        rw [Nat.mul_comm m B]
        exact Nat.le_add_right _ _
      · change B*B ≤ B*B + m*B
        exact Nat.le_add_right _ _
    · rw [ite_eq_right yes,ite_eq_right yes,Nat.zero_mul,Nat.zero_add]
  have inc : w + bank B m r ≤ bank B (m+1) r := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · change m + m*m ≤ (m+1)*(m+1)
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    · change B + m*B ≤ (m+1)*B
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  refine (sum_le_sum (fun x _ => step x)).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right w one) _).trans
    ((Nat.mul_add ..).symm.le.trans ((Nat.mul_le_mul_left _ inc).trans (Nat.mul_comm ..).le))

private def balance (src : Source J) (fuel : Nat) (log : Log J) :=
  bank D (fuel-log.length) (matched src log).card

private theorem flow (src : Source J) :
    ResidualBudget.Flow s workers plan (balance src s.fuel) where
  reread := by
    intro g log cs j run _ _ old
    have eq : matched src ((j,(g j).val)::log) = matched src log := by
      rw [extend]
      split
      · rename_i yes
        exact insert_eq_of_mem ((mem_matched ..).mpr ⟨_,prior run old,yes⟩)
      · rfl
    rw [balance,eq,balance,List.length_cons]
    have le := Nat.sub_le_sub_left (Nat.le_succ log.length) s.fuel
    unfold bank
    split_ifs
    · exact Nat.mul_le_mul le le
    · exact Nat.mul_le_mul_right _ le
    · exact le_rfl
  fresh := by
    intro g log cs j _ _ fuel new
    have miss : j ∉ matched src log := by
      intro yes
      obtain ⟨x,hx,_⟩ := (mem_matched ..).mp yes
      exact new (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hx,rfl⟩))
    let m := s.fuel - (log.length+1)
    have card (a : A) : (matched src ((j,a.val)::log)).card =
        if predicted src j a.val.2.2.2 then (matched src log).card+1 else (matched src log).card := by
      rw [extend]
      split
      · exact card_insert_of_notMem miss
      · rfl
    simp only [balance,List.length_cons,card,show s.fuel-log.length = m+1 by unfold m; omega]
    exact fresh_step (fun a : A => predicted src j a.val.2.2.2) (prediction_rate src j) m _


def twice (src : Source J) (log : Log J) := 2 ≤ (matched src log).card

/-- Unrounded count over the original table space, with two different
first reads anywhere in the stopped procedure. -/
theorem two_predictions [Fintype J] (t : TreeReceipt.Full s plan f) (src : Source J) :
    ((tables J space).filter fun r => twice src (trace s r)).card * (D*D) ≤
      s.fuel * s.fuel * (tables J space).card := by
  have pay : ResidualBudget.Pays s workers plan (balance src s.fuel) (D*D)
      (twice src) := by
    intro _ log _ _ _ _ yes
    unfold twice at yes
    rw [balance,bank,ite_eq_right (show (matched src log).card ≠ 0 by omega),
      ite_eq_right (show (matched src log).card ≠ 1 by omega)]
  have bill := (flow src).tally_le pay t .nil (Nat.zero_le _)
  rw [← t.mass .nil (Nat.zero_le _),t.full,← Tree.observed_count] at bill
  have start : balance src s.fuel [] = s.fuel * s.fuel := by
    simp only [balance,matched,List.filter_nil,List.map_nil,List.toFinset_nil,card_empty,
      List.length_nil,Nat.sub_zero,bank,↓reduceIte]
  rw [start] at bill
  exact bill

end Predictions

section Physical
open V33.Guest (Buf)
open ArchiveReader (bytes)
open CursorEvidence (Recording)
open ReleaseStream (Files)
open GkrVisible (routing comparePorts window ports selected)
open GkrDigestSteps (keyAt outAt)
attribute [local irreducible] CursorEvidence.validate VisibleRecording.check
  GkrVisible.replay GkrDigestSteps.run TranscriptSteps.check keyAt outAt

variable {release : Bool} {wire : Buf} {files : Files} {rs ss starts suffix : ByteArray}
  {x : Recording} {q : Request} {src : Source J} {off : Nat}

/-- A routed occurrence in the full log, before deduplication. -/
private theorem occurrence {c : GkrReads.Call}
    (mem : c ∈ GkrReads.project ((routing src off).route s) h) :
    ∃ j z, (j,z) ∈ h ∧ src j = some c.1 ∧ z.2.2.2 = GkrReads.rawLane c.2 := by
  induction h with
  | nil => simp [GkrReads.project] at mem
  | cons p log ih =>
    obtain ⟨j,z⟩ := p
    rw [GkrReads.project,GkrVisible.physical_select,GkrVisible.choose] at mem
    have keep (old : c ∈ GkrReads.project ((routing src off).route s) log) :
        ∃ k y, (k,y) ∈ (j,z)::log ∧ src k = some c.1 ∧ y.2.2.2 = GkrReads.rawLane c.2 := by
      obtain ⟨k,y,yes,rest⟩ := ih old
      exact ⟨k,y,List.mem_cons_of_mem _ yes,rest⟩
    split at mem
    · exact keep mem
    · rename_i k tag
      split at tag <;> [skip; contradiction]
      rcases List.mem_cons.mp mem with rfl | old
      · refine ⟨j,z,List.mem_cons_self,tag,?_⟩
        funext i
        simp only [GkrReads.rawLane,GkrReads.block,dite_eq_left i.isLt]
      exact keep old

/-- The checked 24 physical addresses. Repeated addresses are a
single target even if the journal contains many reads of each one. -/
def addresses (ss : ByteArray) := (univ : Finset (Fin 24)).image fun i => keyAt (bytes ss) i.val

theorem gkr_projection
    (ok : CursorEvidence.validate release wire files rs ss starts suffix = some x)
    (ck : VisibleRecording.check x rs ss suffix = some q)
    (aligned : comparePorts (window off (ports src (visible s h)))
      (selected x.terminal.cert.actions) = true) :
    (addresses ss).card ≤ (matched src h).card := by
  obtain ⟨replay,_,_⟩ := VisibleRecording.parts ok ck
  have comp := ((GkrVisible.checked replay).2.2.2 src off _).mpr aligned
  have proj := BudgetProjection.collect_sound (routing src off) s h _ comp
  obtain ⟨run,trans,pos⟩ := GkrVisible.replay_iff.mp replay
  obtain ⟨_,b,_⟩ := GkrVisible.physical run trans pos
  have sub : (addresses ss).image some ⊆ (matched src h).image src := by
    intro u hu
    obtain ⟨_,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨atI,resp⟩ := GkrVisible.direct_at b i
    have mem : (keyAt (bytes ss) i.val,outAt (bytes ss) i.val) ∈
        GkrReads.project ((routing src off).route s) h := by
      rw [proj]
      exact List.mem_reverse.mpr (List.mem_of_getElem? atI)
    obtain ⟨j,z,row,tag,raw⟩ := occurrence mem
    refine mem_image.mpr ⟨j,(mem_matched ..).mpr ⟨z,row,_,tag,?_⟩,tag⟩
    exact raw.trans (congrArg GkrReads.rawLane resp.symm)
  have le := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ (Option.some_injective _)] at le

end Physical


/-- An executable lower bound on the number of distinct routed GKR
keys. Equal first limbs give no distinctness credit. -/
def distinctHeads (ss : ByteArray) : Nat :=
  ((List.ofFn fun i : Fin 24 => (GkrDigestSteps.keyAt (ArchiveReader.bytes ss) i.val).1 0).dedup).length

theorem heads_le (ss : ByteArray) : distinctHeads ss ≤ (addresses ss).card := by
  let l := List.ofFn fun i : Fin 24 => (GkrDigestSteps.keyAt (ArchiveReader.bytes ss) i.val).1 0
  have sub : l.dedup.toFinset ⊆ (addresses ss).image (fun k => k.1 0) := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_dedup.mp (List.mem_toFinset.mp ha))
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩
  exact (List.toFinset_card_of_nodup (List.nodup_dedup l)).symm.le.trans
    ((card_le_card sub).trans card_image_le)

section PhysicalDraw
open WhirLocal.Visible (cell input index)
open WhirLocal.Draws (wordPorts lanePorts compareLog recordedWord)
open WhirLocal.Transcript (Port)
open NC4.Sidecar (Words Word)

abbrev Frame := Packing.Word × Packing.Input × Lane

/-- All 160 words and exactly the first six limbs of digest 20. -/
def frame (q : Request) : Frame :=
  ((WhirLocal.Visible.emit (cell q 0)).toFin,fun i => (WhirLocal.Visible.emit (cell q (i.val+1))).toFin,
    fun i => ⟨(WhirLocal.Visible.emit (input q 20,⟨i.val,by omega⟩)).toNat,by
      rw [NativeSampler.limit]; exact BitVec.isLt _⟩)

variable [DecidableEq J]

private theorem selected_value {ports : List (Port J)} {ws : Words} {k : Nat}
    {p : Port J} {w : Word}
    (eq : ports.map (recordedWord (trace s g)) = ws.map fun u => some u.toNat)
    (port : ports[k]? = some p) (word : ws[k]? = some w) :
    p.select (g p.key).val = w.toNat := by
  have atK := congrArg (fun l => l[k]?) eq
  simp only [List.getElem?_map,port,word,Option.map_some,Option.some.injEq] at atK
  obtain ⟨⟨j,z⟩,mem,value⟩ := Option.map_eq_some_iff.mp atK
  have found := List.find?_some mem
  have same : j = p.key := of_decide_eq_true found
  subst j
  have records : Procedure.records (fun t => (g t).val) (trace s g) :=
    Procedure.recorded (ask s) (fun t => (g t).val) s.fuel [] (by simp [Procedure.records])
  have stored : (g p.key).val = z := records _ (List.mem_of_find?_eq_some mem)
  rw [stored]
  exact value

/-- Exact coordinate projection for the same stopped caller. There
is no requirement that delta be distinct from any of the 160 keys. -/
theorem whir_projection {sl : Slots J} {q : Request}
    (ok : compareLog sl (trace s g) (WhirLocal.Visible.projected q) = true) :
    (Packing.productTable sl g).2 = frame q := by
  simp only [compareLog,Bool.and_eq_true,decide_eq_true_eq] at ok
  have words (i : Option (Fin 159)) :
      (g (sl.key i)).val.2.1 = (WhirLocal.Visible.emit (cell q (index i))).toNat := by
    have raw : (WhirLocal.Visible.projected q).raw[index i]? = some (WhirLocal.Visible.emit (cell q (index i))) := by
      rw [WhirLocal.Visible.projected,List.getElem?_map,List.getElem?_range (Visible.index_lt i)]; rfl
    exact selected_value ok.1 (Visible.key_order sl i).2 raw
  refine Prod.ext (Fin.ext (words none)) (Prod.ext ?_ ?_)
  · funext i
    exact Fin.ext (words (some i))
  · funext i
    apply Fin.ext
    have atPort : (lanePorts sl)[i.val]? = some (.limb sl.delta i) := by
      rw [lanePorts,List.getElem?_ofFn,dite_eq_left i.isLt]
    have atWord : ((WhirLocal.Visible.projected q).delta.take 6)[i.val]? =
        some (WhirLocal.Visible.emit (input q 20,⟨i.val,by omega⟩)) := by
      rw [List.getElem?_take,ite_eq_left i.isLt,WhirLocal.Visible.projected,List.getElem?_ofFn,
        dite_eq_left (show i.val < 8 by omega)]
    have hv := selected_value (s := s) (g := g)
      (w := WhirLocal.Visible.emit (input q 20,⟨i.val,by omega⟩))
      ok.2 atPort atWord
    exact hv

end PhysicalDraw

section Cylinders

private theorem cylinder {T B C : Type} [Fintype T] [Fintype B] [Fintype C]
    (e : T ≃ B × C) (z : Finset C) (P : T → Prop) (eq : ∀ t, P t ↔ (e t).2 ∈ z) :
    (univ.filter P).card * Fintype.card C = z.card * (univ : Finset T).card := by
  have count : (univ.filter P).card = ((univ : Finset B) ×ˢ z).card := by
    apply card_equiv e
    intro t
    simpa only [mem_filter,mem_univ,mem_product,true_and] using eq t
  rw [count,card_product,card_univ,card_univ,Fintype.card_congr e,Fintype.card_prod B C]
  ac_rfl

private theorem word_size (n m : Nat) : Fintype.card (Fin n → Fin m) = m^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

private theorem sizes {X Y : Type} [Fintype X] [Fintype Y] {a b : Nat}
    (x : Fintype.card X = a) (y : Fintype.card Y = b) :
    Fintype.card (X × Y) = a*b := by
  rw [Fintype.card_prod,x,y]

theorem request_size : Fintype.card Request = 2^320 := by
  refine (sizes (word_size 8 NativeSampler.limit)
    (Fintype.card_fin (NativeSampler.limit * NativeSampler.limit))).trans ?_
  rw [NativeSampler.limit]
  decide

theorem frame_size : Fintype.card Frame = 2^5312 := by
  refine (sizes (Fintype.card_fin (2^32))
    (sizes (word_size 159 (2^32)) NativeSampler.Memory.lane_size)).trans ?_
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]

/-- Equal frames of different requests are deliberately deduplicated. -/
def frames : Finset Frame := univ.image frame

def inFrame (sl : Slots J) (r : VectorTable J) := (Packing.productTable sl r).2 ∈ frames

theorem cylinder_count [Fintype J] (sl : Slots J) :
    ((tables J space).filter (inFrame sl)).card * 2^5312 =
      frames.card * (tables J space).card := by
  rw [← frame_size]
  exact cylinder (Packing.productTable sl) frames (inFrame sl) (fun _ => Iff.rfl)

end Cylinders

section Joint

/-- Sources are fixed before sampling. If the numerical test fails,
retain their events in the ordinary residual projection. -/
def routes (s : Scenario J K) (R : Finset (Source J)) :=
  if R.card * (s.fuel * s.fuel) ≤ 2^159 then R else ∅

def gHit (s : Scenario J K) (R : Finset (Source J))
    (r : VectorTable J) :=
  ∃ src ∈ routes s R, twice src (trace s r)

def wHit (p : Positions J n) (r : VectorTable J) :=
  ∃ i : Fin n, inFrame (p.slots i) r

def joint (s : Scenario J K) (p : Positions J n)
    (R : Finset (Source J)) (r : VectorTable J) :=
  gHit s R r ∨ wHit p r

/-- Either physical comparison suffices. The same source need not
be injective. The WHIR request may vary with the recording. -/
theorem checked_cover [DecidableEq J]
    {release : Bool} {wire : V33.Guest.Buf}
    {files : ReleaseStream.Files}
    {rs ss starts suffix : ByteArray}
    {x : CursorEvidence.Recording} {q : Request}
    (ok : CursorEvidence.validate release wire files rs ss starts suffix = some x)
    (ck : VisibleRecording.check x rs ss suffix = some q)
    (p : Positions J n) (R : Finset (Source J))
    (hit :
      (2 ≤ distinctHeads ss ∧
        ∃ src ∈ routes s R, ∃ off : Nat,
          GkrVisible.comparePorts
            (GkrVisible.window off
              (GkrVisible.ports src (visible s (trace s g))))
            (GkrVisible.selected x.terminal.cert.actions) = true) ∨
      (∃ i : Fin n, WhirLocal.Draws.compareLog
        (p.slots i) (trace s g) x.terminal.cert.draws = true)) :
    joint s p R g := by
  rcases hit with ⟨two,src,hs,off,comp⟩ | ⟨i,comp⟩
  · have count := gkr_projection (s := s) (h := trace s g)
      (src := src) (off := off) ok ck comp
    exact Or.inl ⟨src,hs,two.trans ((heads_le ss).trans count)⟩
  · rw [(VisibleRecording.physical ok ck).2.1] at comp
    have eq := whir_projection (s := s) (g := g)
      (sl := p.slots i) (q := q) comp
    refine Or.inr ⟨i,?_⟩
    unfold inFrame frames
    exact mem_image.mpr ⟨q,mem_univ _,eq.symm⟩

private theorem many {Ω I : Type} (A : Finset Ω)
    (ids : Finset I) (P : Ω → Prop) (E : I → Ω → Prop)
    (scale cost : Nat)
    (sub : ∀ r, P r → ∃ i ∈ ids, E i r)
    (each : ∀ i ∈ ids,
      (A.filter (E i)).card * scale ≤ cost * A.card) :
    (A.filter P).card * scale ≤ ids.card * cost * A.card := by
  have incl : A.filter P ⊆ ids.biUnion (fun i => A.filter (E i)) := by
    intro r hr
    obtain ⟨mem,yes⟩ := mem_filter.mp hr
    obtain ⟨i,hi,hit⟩ := sub r yes
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem,hit⟩⟩
  refine (Nat.mul_le_mul_right _
    ((card_le_card incl).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _i ∈ ids, cost * A.card := sum_le_sum each
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_assoc]

private theorem pair_count {Ω : Type} (A : Finset Ω)
    (P L R : Ω → Prop) (sub : ∀ r, P r → L r ∨ R r) :
    (A.filter P).card ≤ (A.filter L).card + (A.filter R).card := by
  have incl : A.filter P ⊆ A.filter L ∪ A.filter R := by
    intro r hr
    obtain ⟨mem,yes⟩ := mem_filter.mp hr
    exact mem_union.mpr ((sub r yes).imp
      (fun h => mem_filter.mpr ⟨mem,h⟩)
      (fun h => mem_filter.mpr ⟨mem,h⟩))
  exact (card_le_card incl).trans (card_union_le _ _)

private theorem compress {a b k N : Nat}
    (h : a * b ≤ k * N) (pos : 0 < b)
    (room : k * 2^225 ≤ b) :
    a * 2^225 ≤ N := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ h).trans
    ((Nat.mul_right_comm k N (2^225)).le.trans
      ((Nat.mul_le_mul_right N room).trans (Nat.mul_comm b N).le))

/-- One tag for the union. No conditioning on success, the observed
return, or a particular trace fiber. -/
theorem joint_count [Fintype J] (t : TreeReceipt.Full s plan f)
    (p : Positions J n) (slots : n ≤ 54) (R : Finset (Source J)) :
    ((tables J space).filter (joint s p R)).card * 2^224 ≤
      (tables J space).card := by
  let A := tables J space
  have bg := many A (routes s R) (gHit s R)
    (fun src r => twice src (trace s r))
    (2^192 * 2^192) (s.fuel * s.fuel)
    (fun _ yes => yes) (fun src _ => two_predictions t src)
  have ng : (routes s R).card * (s.fuel * s.fuel) ≤ 2^159 := by
    unfold routes
    split
    · assumption
    · simp
  have cg := compress bg (by decide)
    ((Nat.mul_le_mul_right (2^225) ng).trans (by decide))
  have bw := many A (univ : Finset (Fin n)) (wHit p)
    (fun i => inFrame (p.slots i)) (2^5312) frames.card
    (by
      rintro r ⟨i,hi⟩
      exact ⟨i,mem_univ _,hi⟩)
    (fun i _ => (cylinder_count (p.slots i)).le)
  have nf : frames.card ≤ 2^320 := by
    calc
      frames.card ≤ (univ : Finset Request).card := card_image_le
      _ = 2^320 := card_univ.trans request_size
  have nw : (univ : Finset (Fin n)).card * frames.card ≤
      54 * 2^320 := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul slots nf
  have cw := compress bw (by decide)
    ((Nat.mul_le_mul_right (2^225) nw).trans (by decide))
  have both := pair_count A (joint s p R) (gHit s R) (wHit p)
    (fun _ yes => yes)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [Nat.mul_assoc,show (2:Nat)^224 * 2 = 2^225 by decide,
    Nat.mul_two]
  refine (Nat.mul_le_mul_right _ both).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add cg cw

end Joint

section Remainder

/-- Exact complement inside the event being priced. -/
def tailEvent (s : Scenario J K) (p : Positions J n)
    (R : Finset (Source J)) (P : Log J → Prop)
    (r : VectorTable J) :=
  P (trace s r) ∧ ¬ joint s p R r

/-- Only surviving tables contribute tag witnesses. A key selected
outside the log still includes all its relevant completions. -/
def tailTags [Fintype J] (s : Scenario J K) (p : Positions J n)
    (R : Finset (Source J)) (pick : Log J → J)
    (P : Log J → Prop) :=
  ((tables J space).filter (tailEvent s p R P)).image fun r =>
    LocalPrices.tagAt s r (pick (trace s r))

/-- Sum the combined visible debit and remaining distinct tags before
converting from 2^-224 to the original 2^-209 ledger. -/
theorem pay [Fintype J] (t : TreeReceipt.Full s plan f)
    (p : Positions J n) (slots : n ≤ 54)
    (R : Finset (Source J)) (pick : Log J → J)
    (P : Log J → Prop)
    (room : 1 + (tailTags s p R pick P).card ≤ u * 32768) :
    Composition.Bound (tables J space)
      (fun r => P (trace s r)) u := by
  let A := tables J space
  let z := tailTags s p R pick P
  have inc : ∀ r, tailEvent s p R P r →
      ∃ tag ∈ z, LocalPrices.matchesTag r tag := by
    intro r hr
    refine ⟨LocalPrices.tagAt s r (pick (trace s r)),?_,?_⟩
    · exact mem_image.mpr
        ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩
    · unfold LocalPrices.tagAt
      split <;> rfl
  have extra := many A z (tailEvent s p R P)
    (fun tag r => LocalPrices.matchesTag r tag)
    (2^224) 1 inc (by
      intro tag _
      rw [Nat.one_mul]
      exact (LocalPrices.tag_count tag).le)
  rw [Nat.mul_one] at extra
  have cover := pair_count A (fun r => P (trace s r))
    (joint s p R) (tailEvent s p R P)
    (fun _ yes => or_iff_not_imp_left.mpr fun no => ⟨yes,no⟩)
  have total :
      (A.filter (fun r => P (trace s r))).card * 2^224 ≤
        (1 + z.card) * A.card := by
    refine (Nat.mul_le_mul_right _ cover).trans ?_
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (joint_count t p slots R) extra
  unfold Composition.Bound
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 32768)
  rw [Nat.mul_assoc,show (2:Nat)^209 * 32768 = 2^224 by decide,
    Nat.mul_right_comm u]
  exact total.trans (Nat.mul_le_mul_right _ room)

/-- Replacement for the R8 local rest field. All earlier slot,
automatic-reset and generated debits retain their original prices. -/
theorem rest [Fintype J] (p : Positions J n) (slots : n ≤ 54)
    (t : TreeReceipt.Full s plan f) (v : Release)
    (bucket : Log J → MeasuredBudget.Bucket)
    (a : Sheet J n) (R : Finset (Source J)) (pick : Log J → J)
    (room : 1 + (tailTags s p R pick (gap p t v a)).card ≤
      (MeasuredBudget.remaining n - debit a) * 32768) :
    (MeasuredBudget.classify t (residual p t v) bucket).fits
      (tables J space).card n := by
  have user := LocalPrices.slots_price t a
  have auto := LocalPrices.automatic_price t p
  rw [TreeReceipt.fits,← Tree.observed_count] at user auto
  have paid : Composition.Bound (tables J space)
      (fun r => a.paid (trace s r) ∨ LocalPrices.automatic p (trace s r))
      (debit a) :=
    Composition.count_pair (fun _ _ yes => yes) user auto
  rw [MeasuredBudget.Counts.fits,MeasuredBudget.classified,
    Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),
    ← Tree.observed_count]
  have extra := pay t p slots R pick (gap p t v a) room
  have bill := Composition.count_pair (samples := tables J space)
    (bad := fun r => residual p t v (trace s r))
    (fun _ _ yes => or_iff_not_imp_left.mpr fun no => ⟨yes,no⟩)
    paid extra
  have afford : debit a ≤ MeasuredBudget.remaining n := by omega
  rwa [Nat.add_sub_of_le afford] at bill

end Remainder

#print axioms predicted
#print axioms prediction_rate
#print axioms matched
#print axioms mem_matched
#print axioms twice
#print axioms two_predictions
#print axioms addresses
#print axioms gkr_projection
#print axioms distinctHeads
#print axioms heads_le
#print axioms Frame
#print axioms frame
#print axioms whir_projection
#print axioms request_size
#print axioms frame_size
#print axioms frames
#print axioms inFrame
#print axioms cylinder_count
#print axioms routes
#print axioms gHit
#print axioms wHit
#print axioms joint
#print axioms checked_cover
#print axioms joint_count
#print axioms tailEvent
#print axioms tailTags
#print axioms pay
#print axioms rest

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualCosts
end
