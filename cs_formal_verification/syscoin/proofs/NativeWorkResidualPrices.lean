import NativeWorkResidualBudget
import NativeWorkStageBinding
import NativeWorkWhirLists
import NativeWorkReleaseStream
import NativeWorkOptimalSwitch

/-!
FF09 residual prices on the original ideal vector experiment. A repeated
key can use a prediction made at its first read. A prediction made after
that read earns no credit. The packed WHIR rule below is a separate
count on a fixed product layout, including work failures.

All ledger prices use 2⁻²⁰⁹. We keep the local room and the public
comparison and return allowance in separate inequalities.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualPrices
open QueryOracle FreshTrials Finset WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space Draw)
open NativeSampler.Memory (Lane)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open ResidualBudget (Rate Marked Spending)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit NativeSampler.support Fintype.card

local notation "A" => Answer space

variable {J K I B ι : Type} {s : Scenario J K} {plan : Plan J} {width n : Nat}
  {f : VectorTable J} {v : Release} {h : Log J} {q : Nat}

/-- Count one raw Ext6 lane, leaving all other coordinates free. -/
theorem lane_rate (P : Lane → Prop) (small : (univ.filter P).card ≤ q) :
    Rate (fun x => P x.2.2.2) (2^192) q := by
  open WhirLocal.Packing in
    have eq : ResidualBudget.count (fun x => P x.2.2.2) =
        ((univ : Finset Rest) ×ˢ ((univ : Finset Word) ×ˢ univ.filter P)).card := by
      unfold ResidualBudget.count
      apply card_equiv cell
      intro a
      simp only [mem_filter,mem_product,mem_univ,true_and]
      rfl
    unfold Rate
    rw [eq,Fintype.card_congr cell,card_product,card_product,card_univ,card_univ,
      Fintype.card_prod Rest (Word × Lane),Fintype.card_prod Word Lane,
      NativeSampler.Memory.lane_size]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small))).trans_eq
      (by ac_rfl)

/-- A selector can use the whole older log, but gets at most one
opportunity. It selects before seeing the new answer. -/
abbrev Pick (J B : Type) := Log J → J → Option B

def spent (p : Pick J B) := Marked (fun log j _ => (p log j).isSome = true)

def fire (p : Pick J B) (P : B → Lane → Prop) (log : Log J) (j : J) (x : Reply Draw) :=
  ¬ spent p log ∧ ∃ b, p log j = some b ∧ P b x.2.2.2

def reserve (p : Pick J B) (q : Nat) (log : Log J) := if spent p log then 0 else q

def selected (p : Pick J B) (log : Log J) (j : J) (b : B) : Prop :=
  ∃ later older x, log = later ++ (j,x) :: older ∧ j ∉ keys older ∧
    ¬ spent p older ∧ p older j = some b

def occurs (p : Pick J B) (P : B → Lane → Prop) := Marked (fire p P)

private theorem empty_rate {E : Reply Draw → Prop} (no : ∀ x, ¬ E x) :
    Rate E (2^192) 0 := by
  have zero : ResidualBudget.count E = 0 := by
    unfold ResidualBudget.count
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ => no _)
  rw [Rate,zero,Nat.zero_mul,Nat.zero_mul]

theorem spending (p : Pick J B) (P : B → Lane → Prop)
    (small : ∀ b, (univ.filter (P b)).card ≤ q) :
    Spending s width plan (fire p P) (2^192) (reserve p q) where
  reread := by
    intro g log cs j run read fuel old clear
    have eq : spent p ((j,(g j).val) :: log) ↔ spent p log := by simp [spent,Marked,old]
    simp only [reserve,eq,le_refl]
  fresh := by
    intro g log cs j run read fuel new clear
    by_cases taken : spent p log
    · exact ⟨0,empty_rate (fun _ h => h.1 taken),Nat.zero_le _,fun a _ => by
        rw [reserve,ite_eq_left (show spent p ((j,a.val) :: log) from Or.inl taken)]
        exact Nat.zero_le _⟩
    cases atKey : p log j with
    | none =>
      refine ⟨0,empty_rate ?_,Nat.zero_le _,?_⟩
      · rintro _ ⟨_,b,eq,_⟩
        rw [atKey] at eq
        contradiction
      · intro a _
        rw [reserve,reserve,ite_eq_right taken,Nat.sub_zero]
        split <;> omega
    | some b =>
      have eq : fire p P log j = fun x => P b x.2.2.2 := by
        funext x
        simp [fire,taken,atKey]
      refine ⟨q,by rw [eq]; exact lane_rate _ (small b),by rw [reserve,ite_eq_right taken],?_⟩
      intro a _
      have paid : spent p ((j,a.val) :: log) := Or.inr ⟨new,by simp [atKey]⟩
      rw [reserve,ite_eq_left paid]
      exact Nat.zero_le _

private theorem keep {bad : Log J → J → Reply Draw → Prop} (later : Log J)
    (yes : Marked bad h) : Marked bad (later ++ h) := by
  induction later with
  | nil => exact yes
  | cons x _ ih => exact Or.inl ih

/-- Pay a later use of the same key from the first read, with no new
sample and no inference from the multiplicity of rereads. -/
theorem selected.hit {p : Pick J B} {j : J} {b : B} {P : B → Lane → Prop}
    (sel : selected p (trace s f) j b) (hit : P b (FirstVisit.lane (f j))) :
    occurs p P (trace s f) := by
  obtain ⟨later,older,x,eq,new,free,atKey⟩ := sel
  have valid : Procedure.records (fun i => (f i).val) (trace s f) :=
    Procedure.recorded (ask s) (fun i => (f i).val) s.fuel [] (by simp [Procedure.records])
  have same : (f j).val = x := valid (j,x) (eq.symm ▸ List.mem_append_right later List.mem_cons_self)
  rw [eq]
  exact keep later (Or.inr ⟨new,free,b,atKey,by rw [← same]; exact hit⟩)

theorem indexed [Fintype J] (t : TreeReceipt.Full s plan f) (ids : Finset I)
    (p : I → Pick J B) (P : B → Lane → Prop) (small : ∀ b, (univ.filter (P b)).card ≤ q) :
    TreeReceipt.fits t (fun log => ∃ i ∈ ids, occurs (p i) P log) (ids.card * q * 2^17) := by
  let value := fun i => ResidualBudget.potential (fire (p i) P) (2^192) (reserve (p i) q)
  have budget : ResidualBudget.Budget s plan (fun log => ∃ i ∈ ids, occurs (p i) P log)
      (ids.card * q * 2^17) := by
    refine ResidualBudget.grouped ids _ value
      (fun i _ => (spending _ P small).flow) (D := 2^192) (by decide) ?_ ?_
    · intro i hi g log cs run short stop yes
      exact (ite_eq_left (show Marked (fire (p i) P) log from yes)).ge
    · simp only [value,ResidualBudget.potential,Marked,reserve,spent,↓reduceIte,
        sum_const,smul_eq_mul,Nat.mul_assoc]
      exact le_rfl
  exact budget.fits t

section Main
open Gkr.Local
open GkrVisit (rows)
open NC4.Sidecar (Words stream)
open Syscoin.BabyBear6.E39610A6 (L)
open Ext (Elem)

abbrev Readers (J : Type) (n : Nat) := Fin n × Fin 4 → StageBinding.Reader J

/-- Reconstruct the input to a round even at a hole in the fresh replay.
This operation by itself gives no sampling credit. -/
def atFrame (rs : List (GkrVisit.Row J)) (j : Nat) (r : GkrVisit.Row J) :=
  GkrVisit.prepare ((rs.take j).foldl GkrVisit.advance (rs.head?.map fun a => a.packet.start.initial))
    r.packet

private theorem scan_loss {g : Hashes} {ps : List Elem} {d : RetainedEpilogue.Unified.Seed} {xs : Words}
    {rs : List (GkrVisit.Row J)} (m : GkrVisit.Matches g ps d xs rs) (ts : Terms) (req : Gkr.Request)
    (z : List L) (j : Nat) {r : GkrVisit.Row J} (pos : rs[j]? = some r)
    (bad : lost (scan g ts ps d req z xs)[j]?) :
    ∃ b, GkrVisit.prepare ((rs.take j).foldl GkrVisit.advance (some ⟨⟨ts,ps,d,req⟩,z⟩)) r.packet =
      some b ∧ loss b r.raw := by
  induction m generalizing req z j with
  | stop => simp at pos
  | @call p ps d xs a as chunk reply _ ih =>
    obtain ⟨raw,_,next⟩ := GkrVisit.update g ts p ps d req z a reply
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst r
      refine ⟨⟨ts,z,req,d,p,ps,a.packet.msg⟩,rfl,?_⟩
      simpa only [scan,List.getElem?_cons_zero,lost,← chunk,Frame.draw,raw] using bad
    | succ j =>
      rw [scan,List.getElem?_cons_succ,← chunk] at bad
      rw [List.take_succ_cons,List.foldl_cons,GkrVisit.advance,Option.getD_some,next]
      rw [show (Gkr.step g d p a.packet.msg).1 = a.digest from reply.symm] at bad ⊢
      exact ih _ _ j (by rwa [List.getElem?_cons_succ] at pos) bad

/-- A blocked stage may lose at a fresh position even if some other
position used a repeated key. The original position is retained. -/
def replayHit (src : GkrVisit.Sources J n) (log : Log J) : Prop :=
  ∃ i : MainIndex n, lost (((GkrVisit.replay none (rows (src i.1) log))[i.2.val]?).join.map
    Prod.snd)

/-- A genuine loss on a previously seen key, with the actual row and
frame. Key equality alone is not a failure event. -/
def repeatedLoss (src : GkrVisit.Sources J n) (log : Log J) (i : MainIndex n)
    (r : GkrVisit.Row J) (b : Frame) : Prop :=
  let rs := rows (src i.1) log
  rs[i.2.val]? = some r ∧ r.seen ∧ atFrame rs i.2.val r = some b ∧ loss b r.raw

theorem stage_split {src : GkrVisit.Sources J n} {i : Fin n × Fin 4}
    (stage : GkrVisit.Stage s v src (trace s f) i) :
    replayHit src (trace s f) ∨
      ∃ j : Fin 24, ∃ r b, repeatedLoss src (trace s f) (i,j) r b := by
  obtain ⟨g,ctx,c,start,front,last,xs,ys,post,ts,pre,after,_,_,gate,wrong,opened,obs⟩ := stage
  obtain ⟨len,align⟩ := GkrVisit.checked_occurrences gate obs
  obtain ⟨j,bad⟩ := main_loss gate ts wrong opened
  have present : j.val < (rows (src i) (trace s f)).length := by rw [len]; exact j.isLt
  by_cases old : GkrVisit.repeatedAt (rows (src i) (trace s f)) j.val
  · obtain ⟨r,pos,seen⟩ := old
    obtain ⟨b,state,lossAt⟩ := scan_loss align.calls ts (Gkr.select c start).request [] j.val pos bad
    refine .inr ⟨j,r,b,pos,seen,?_,lossAt⟩
    have head : (rows (src i) (trace s f)).head?.map (fun a => a.packet.start.initial) =
        some (GkrVisit.Start.initial ⟨ts,start.point,start.seed,(Gkr.select c start).request⟩) := by
      cases eq : (rows (src i) (trace s f)).head? with
      | none => simp [List.head?_eq_none_iff.mp eq] at len
      | some a => rw [Option.map_some,align.first a eq]
    unfold atFrame
    dsimp only
    rw [head]
    exact state
  · refine .inl ⟨(i,j),?_⟩
    rw [← GkrVisit.view_replay,GkrVisit.view_scan s (src i) f align j.val present old]
    exact bad

theorem reused {readers : Readers J n} {i : MainIndex n} {r : GkrVisit.Row J} {b : Frame}
    (caseAt : repeatedLoss (StageBinding.sources readers) h i r b) :
    StageBinding.Reused (readers i.1) h :=
  (StageBinding.repeated_iff _ (StageBinding.config i.1.2) _).mp
    ⟨i.2,r,caseAt.1,caseAt.2.1⟩

private theorem row_reply (u : GkrVisit.Source J) (log : Log J) (r : GkrVisit.Row J)
    (mem : r ∈ rows u log) : ∃ x, (r.key,x) ∈ log ∧ r.raw = x.2.2.2 := by
  induction log with
  | nil => simp [rows] at mem
  | cons e log ih =>
    obtain ⟨j,x⟩ := e
    rw [rows] at mem
    cases atKey : u.mark log j with
    | none =>
      rw [atKey] at mem
      obtain ⟨a,ha,eq⟩ := ih mem
      exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩
    | some packet =>
      rw [atKey] at mem
      rcases List.mem_append.mp mem with prev | last
      · obtain ⟨a,ha,eq⟩ := ih prev
        exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩
      · simp only [List.mem_singleton] at last
        subst r
        exact ⟨x,List.mem_cons_self,rfl⟩

private theorem repeatedLoss.lane {src : GkrVisit.Sources J n} {i : MainIndex n}
    {r : GkrVisit.Row J} {b : Frame} (bad : repeatedLoss src (trace s f) i r b) :
    FirstVisit.lane (f r.key) = r.raw := by
  obtain ⟨x,hx,raw⟩ := row_reply (src i.1) (trace s f) r (List.mem_of_getElem? bad.1)
  have valid : Procedure.records (fun j => (f j).val) (trace s f) :=
    Procedure.recorded (ask s) (fun j => (f j).val) s.fuel [] (by simp [Procedure.records])
  have same : (f r.key).val = x := valid _ hx
  rw [FirstVisit.lane,same,← raw]

theorem repeatedLoss.hit {src : GkrVisit.Sources J n} {i : MainIndex n} {r : GkrVisit.Row J}
    {b : Frame} {p : Pick J Frame} (bad : repeatedLoss src (trace s f) i r b)
    (prior : selected p (trace s f) r.key b) : occurs p loss (trace s f) := by
  apply prior.hit
  rw [bad.lane]
  exact bad.2.2.2

theorem replay_price [Fintype J] (t : TreeReceipt.Full s plan f) (src : GkrVisit.Sources J n) :
    TreeReceipt.fits t (replayHit src) (n * 96 * Gkr.Local.units) := by
  have size : Fintype.card (MainIndex n) = n * 96 := by
    simp only [MainIndex,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc]
  rw [TreeReceipt.fits,← Tree.observed_count,← size]
  refine indexed_count (fun i => FirstVisit.view (ask s) (GkrVisit.picks src i) s.fuel)
    (fun _ => FirstVisit.fresh _ _ _) _ ?_
  rintro g ⟨i,hit⟩
  refine ⟨i,?_⟩
  rw [GkrVisit.picks,GkrVisit.view_replay]
  exact hit

theorem repeat_price [Fintype J] (t : TreeReceipt.Full s plan f)
    (ids : Finset I) (p : I → Pick J Frame) :
    TreeReceipt.fits t (fun log => ∃ i ∈ ids, occurs (p i) loss log)
      (ids.card * 382205952) := by
  rw [show (382205952:Nat) = (729 * 4) * 2^17 by decide,← Nat.mul_assoc]
  exact indexed t ids p loss round_count

end Main

section Field
open Syscoin.BabyBear6.E39610A6
open Polynomial WhirLocal
open NativeSampler.Memory (value)
open RetainedEpilogue.Unified.Whir (cfg)
attribute [local instance] pPrime quadFact cubicFact

/-- With only a coordinate fixed in time we can still pay a zero
equality factor. This is a subcase of the full GKR loss. -/
def reset (c : L) (x : Lane) := NativeSampler.Layer.factor c (value Native.encoding x) = 0

theorem repeatedLoss.reset_hit {src : GkrVisit.Sources J n} {i : Gkr.Local.MainIndex n}
    {r : GkrVisit.Row J} {b : Gkr.Local.Frame} {p : Pick J L}
    (bad : repeatedLoss src (trace s f) i r b)
    (zero : reset (Host.Tower.decode b.p) r.raw)
    (prior : selected p (trace s f) r.key (Host.Tower.decode b.p)) :
    occurs p reset (trace s f) := by
  apply prior.hit
  rwa [bad.lane]

theorem reset_price [Fintype J] (t : TreeReceipt.Full s plan f)
    (ids : Finset I) (p : I → Pick J L) :
    TreeReceipt.fits t (fun log => ∃ i ∈ ids, occurs (p i) reset log)
      (ids.card * 95551488) := by
  rw [show (95551488:Nat) = 729 * 2^17 by decide,← Nat.mul_assoc]
  apply indexed
  intro c
  have count := NativeSampler.Memory.vanishing Native.encoding
    (NativeSampler.eqLine c) (NativeSampler.eq_ne_zero c)
  refine Nat.le_trans (card_le_card ?_) (count.trans
    ((Nat.mul_le_mul_left 729 (NativeSampler.eq_degree c)).trans (Nat.mul_one _).le))
  intro x hx
  rw [mem_filter,NativeSampler.eq_eval]
  exact mem_filter.mp hx

private theorem degree (z : Nat → L) : (poly z).natDegree ≤ 202 := by
  change (poly z).natDegree ≤ cfg.count + 1
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem root {z : Nat → L} {d : L}
    (nz : ∃ k < cfg.count + 2, z k ≠ 0) (eq : correction z d = 0) :
    poly z ≠ 0 ∧ (poly z).eval d = 0 := by
  obtain ⟨k,hk,nonzero⟩ := nz
  constructor
  · have coeff : (poly z).coeff k = z k := by
      rw [poly,finsetSum_coeff]
      simp only [coeff_C_mul_X_pow, sum_ite_eq, ite_eq_left (mem_range.mpr hk)]
    intro zero
    exact nonzero (by rw [← coeff,zero,coeff_zero])
  · simpa only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,correction] using eq

private theorem roots_count (z : Nat → L) :
    (rootsFor z).card ≤ 729 * 202 := by
  by_cases nz : poly z = 0
  · simp [rootsFor,nz]
  refine Nat.le_trans (card_le_card ?_)
    ((NativeSampler.vanishing_words Native.encoding (poly z) nz).trans
      (Nat.mul_le_mul_left _ (degree z)))
  intro w hw
  obtain ⟨m,_,eq⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨m,eq⟩

def vectors (a : ShiftLists.Frame) (raw : Nat → Nat) :=
  a.src.oracle.list.image (ShiftLists.vector a raw)

private theorem vector_count (a : ShiftLists.Frame) (raw : Nat → Nat) :
    (vectors a raw).card ≤ 24 :=
  card_image_le.trans (ShiftLists.card_limit _)

theorem roots_limit (vs : Finset (Nat → L)) (size : vs.card ≤ 24) :
    (vs.biUnion rootsFor).card ≤ 3534192 := by
  refine card_biUnion_le.trans ((sum_le_sum fun z _ => roots_count z).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

/-- A fallback list selected before the first use of the delta key.
The raw address function retains query positions, including repeats. -/
abbrev Forecast := ShiftLists.Frame × (Nat → Nat)

def cancels (a : Forecast) (x : Lane) :=
  NativeSampler.words x ∈ (vectors a.1 a.2).biUnion rootsFor

theorem delta_price [Fintype J] (t : TreeReceipt.Full s plan f)
    (ids : Finset I) (p : I → Pick J Forecast) :
    TreeReceipt.fits t (fun log => ∃ i ∈ ids, occurs (p i) cancels log)
      (ids.card * 463233613824) := by
  rw [show (463233613824:Nat) = 3534192 * 2^17 by decide,← Nat.mul_assoc]
  apply indexed
  intro a
  refine Nat.le_trans ?_ (roots_limit _ (vector_count a.1 a.2))
  apply card_le_card_of_injOn NativeSampler.words _ (NativeSampler.words_injective _).injOn
  exact fun _ h => (mem_filter.mp h).2

end Field

section Shift
open Syscoin.BabyBear6.E39610A6
open Polynomial WhirLocal
open WhirLocal.Packing (Slots sample productTable)
open WhirLocal.ShiftLists (Support lists vector)
open RetainedEpilogue.Unified.Whir (cfg bitsAt queryWords setupRound Evidence)
open RetainedEpilogue.Unified.Blake (hashes)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] hashes bitsAt Whir.drawWords Whir.Input.querySeed

/-- The carried claim, OOD value, or one of the 201 indexed values
disagrees. Equal query addresses keep their original exponents. -/
def differs (a : ShiftLists.Frame) (raw : Nat → Nat) (P : L[X]) : Prop :=
  a.msg.claim ≠ a.msg.factor * ShiftLists.remaining a.coords P ∨
  a.msg.ood ≠ P.eval a.msg.point ∨
  ∃ i < cfg.count, a.msg.value (raw i) ≠ P.eval (ShiftLists.node (raw i))

private theorem nonzero {a : ShiftLists.Frame} {raw : Nat → Nat} {P : L[X]}
    (diff : differs a raw P) : ∃ k < cfg.count + 2, vector a raw P k ≠ 0 := by
  rcases diff with carried | ood | ⟨i,hi,miss⟩
  · exact ⟨0,by omega,sub_ne_zero.mpr carried⟩
  · exact ⟨1,by omega,sub_ne_zero.mpr ood⟩
  · exact ⟨i+2,Nat.add_lt_add_right hi 2,sub_ne_zero.mpr miss⟩

/-- This subcase needs no separation of the base frame and no scope
membership. The next candidate must still be close and consistent.
The parameter prior distinguishes the two ways of fixing a list. -/
def cancellation (sl : Slots J) (prior : Log J → Forecast → Prop) (log : Log J) : Prop :=
  ∃ t u o es r x xs b, ∃ (S : ShiftLists.Source) (P : L[X]),
    Evidence t u o es r x xs b ∧ Transcript.Recorded sl log o x ∧
    (∀ y ∈ xs, y.proof.words = S.leaf y.query.raw) ∧
    S.oracle.Close P ∧ Host.Tower.decode r.claim = ShiftLists.accumulator o r P ∧
    differs (ShiftLists.frame S o x) (bitsAt (queryWords hashes o x)) P ∧
    prior log (ShiftLists.frame S o x,bitsAt (queryWords hashes o x))

private theorem cancellation.witness {sl : Slots J} {prior : Log J → Forecast → Prop}
    (caseAt : cancellation sl prior (trace s f)) :
    ∃ (a : Forecast) (o : Gkr.Output) (x : Whir.Input),
      prior (trace s f) a ∧ Transcript.Recorded sl (trace s f) o x ∧
      a.2 = bitsAt (queryWords hashes o x) ∧
      (x.querySeed hashes o 0).toNat ≤ (2^32 - 1) >>> cfg.queryBits ∧
      cancels a (FirstVisit.lane (f sl.delta)) := by
  obtain ⟨t,u,o,es,r,x,xs,b,S,P,ev,seen,bind,close,ok,diff,earlier⟩ := caseAt
  let a := ShiftLists.frame S o x
  let raw := bitsAt (queryWords hashes o x)
  refine ⟨(a,raw),o,x,earlier,seen,rfl,of_decide_eq_true ev.work.query,?_⟩
  have eq := ShiftLists.corrected ev bind
    (ok.trans (ShiftLists.accumulator_eq r o P (ShiftLists.close_degree close)))
  have dec := seen.emission.decoded (lists (fun _ _ => a))
  rw [Packing.delta_coordinate] at dec
  have zero : correction (vector a raw P)
      (Native.point (NativeSampler.words (FirstVisit.lane (f sl.delta)))) = 0 :=
    (congrArg (correction (vector a raw P)) dec).trans eq
  refine mem_biUnion.mpr ⟨vector a raw P,mem_image_of_mem _ (ShiftLists.mem_list.mpr close),?_⟩
  exact mem_filter.mpr ⟨by rw [NativeSampler.support]; exact mem_image_of_mem _ (mem_univ _),
    root (nonzero diff) zero⟩

/-- Even on a reread, a list selected at the original fresh request
can pay for this cancellation at the uncredited price. -/
theorem cancellation.hit {sl : Slots J} {p : Pick J Forecast}
    (caseAt : cancellation sl (fun log => selected p log sl.delta) (trace s f)) :
    occurs p cancels (trace s f) := by
  obtain ⟨_,_,_,prior,_,_,_,bad⟩ := caseAt.witness
  exact prior.hit bad

/-- In the packed case all 159 tail words are fixed at the original
positions. The candidate list is constructed independently of delta. -/
def packed {sl : Slots J} (sup : Support sl) :=
  cancellation sl (fun log a => sup.Observed log a.1)

private theorem repack (ws : NC4.Sidecar.Words) (len : ws.length = 159) :
    Packing.words (Transcript.inputWords ws) = ws := by
  apply List.ext_getElem ((Packing.length _).trans len.symm)
  intro i _ hr
  simp only [Packing.words,List.getElem_ofFn,Transcript.inputWords,List.getElem?_eq_getElem hr,
    Option.getD_some,BitVec.ofFin_toFin]

theorem packed_member [Fintype J] {sl : Slots J} {sup : Support sl}
    (hit : packed sup (trace s f)) :
    f ∈ cancel (tables J space) (sample sl (lists sup.before)) := by
  obtain ⟨a,o,x,prior,seen,raw,work,bad⟩ := cancellation.witness hit
  have frame := prior.bound.2
  have word := (seen.emission.projections (lists sup.before)).1
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [passes,word]
    exact work
  · have eq : (sample sl (lists sup.before) f).vectors = vectors a.1 a.2 := by
      change (sup.before (productTable sl f).1 (productTable sl f).2.1).vectors
        (productTable sl f).2.2.1 = _
      rw [frame,seen.emission.tail,ShiftLists.Frame.vectors,
        repack (queryWords hashes o x) (Whir.words_available hashes (x.querySeed hashes o)),raw]
      rfl
    rw [eq,Packing.delta_coordinate]
    exact bad

/-- Count the union of the candidate roots after grouping the work-paid
population by its entire vector set, so no list depends on delta. -/
private theorem conditional_count {Ω X Y : Type} [DecidableEq X] [DecidableEq Y]
    {pool : Finset Ω} {label : Ω → X} {draw : Ω → Y} {d m : Nat}
    (law : PointCap pool label draw d) (sets : X → Finset Y)
    (size : ∀ w ∈ pool, (sets (label w)).card ≤ m) :
    (pool.filter fun w => draw w ∈ sets (label w)).card * d ≤ m * pool.card := by
  let hit := pool.filter fun w => draw w ∈ sets (label w)
  have sub : hit ⊆ pool := filter_subset _ _
  have mh : Set.MapsTo label ↑hit ↑(pool.image label) :=
    fun _ hw => mem_image_of_mem _ (sub hw)
  have mp : Set.MapsTo label ↑pool ↑(pool.image label) :=
    fun _ hw => mem_image_of_mem _ hw
  rw [card_eq_sum_card_fiberwise mh,card_eq_sum_card_fiberwise mp,sum_mul,mul_sum]
  refine sum_le_sum fun b hb => ?_
  let dst := hit.filter fun w => label w = b
  let src := pool.filter fun w => label w = b
  have md : Set.MapsTo draw ↑dst ↑(sets b) := by
    intro w hw
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    exact eq ▸ (mem_filter.mp mem).2
  rw [card_eq_sum_card_fiberwise md,sum_mul]
  refine le_trans (b := ∑ _ ∈ sets b, src.card) (sum_le_sum fun z _ => ?_) ?_
  · have le : (dst.filter fun w => draw w = z) ⊆ (src.filter fun w => draw w = z) :=
      filter_subset_filter _ (filter_subset_filter _ sub)
    exact (Nat.mul_le_mul_right _ (card_le_card le)).trans (law b hb z)
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (size w hw)

private theorem work_credit {m t p : Nat} (roots : m * 2^192 ≤ 3534192 * p)
    (work : p * 2^19 ≤ t) : m * 2^209 ≤ 883548 * t := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 4)
  calc
    _ = m * 2^192 * 2^19 := by rw [Nat.mul_assoc,Nat.mul_assoc]; rfl
    _ ≤ 3534192 * p * 2^19 := Nat.mul_le_mul_right _ roots
    _ = 3534192 * (p * 2^19) := Nat.mul_assoc ..
    _ ≤ 3534192 * t := Nat.mul_le_mul_left _ work
    _ = _ := by rw [Nat.mul_right_comm 883548]

/-- Only a fixed packed opportunity receives the 19-bit work factor.
The price covers a nonzero correction even without base separation.
One may not subsequently multiply by a pass-conditioned sample size. -/
theorem packed_price [Fintype J] (t : TreeReceipt.Full s plan f)
    {sl : Slots J} (sup : Support sl) : TreeReceipt.fits t (packed sup) 883548 := by
  let T := tables J space
  let a := sample sl (lists sup.before)
  have law : Laws T a := Packing.table_laws _ _ (ShiftLists.sizes sl sup.before)
  have count : (cancel T a).card * 2^192 ≤ 3534192 * (paid T a).card := by
    apply conditional_count law.fresh (fun vs => vs.biUnion rootsFor)
    intro g _
    exact roots_limit _ (vector_count _ _)
  rw [TreeReceipt.fits,← Tree.observed_count]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (work_credit count law.work)
  intro g hg
  exact packed_member (mem_filter.mp hg).2

/-! A second WHIR price can be obtained even without a final lane
or any claims from a later round. Count the actual packed query prefix,
conditioning at each position on all prior matches. -/

theorem streak_count {Ω : Type} {pool : Finset Ω} {a : Ω → WhirLocal.Trial}
    (law : Laws pool a) (k : Nat) (hk : k ≤ cfg.count) :
    (streak pool a k).card * (8^k * 2^19) ≤ 5^k * pool.card := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    have sub : streak pool a 0 ⊆ paid pool a := fun _ hw =>
      mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans law.work
  | succ i ih =>
    let test := fun w => (a w).raw i ∈ (a w).agree
    have sub : streak pool a (i+1) ⊆ (streak pool a i).filter test := by
      intro w hw
      obtain ⟨mem,work,all⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,work,fun j hj => all j (Nat.lt_succ_of_lt hj)⟩,
        all i (Nat.lt_succ_self _)⟩
    have step := conditional_count (law.queries i hk) id
      (fun w hw => law.proximity w (mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩))
    have next : (streak pool a (i+1)).card * 8 ≤ 5 * (streak pool a i).card := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^22 by decide)
      rw [Nat.mul_assoc,Nat.mul_right_comm 5]
      exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans step
    rw [pow_succ' 8 i,pow_succ' 5 i,Nat.mul_assoc 8,← Nat.mul_assoc, Nat.mul_assoc 5]
    refine (Nat.mul_le_mul_right _ next).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hk))

/-- Fixed-layout prefix agreement uses only the 160 word replies,
including work. Repeated indices still contribute in position order. -/
def agreement {sl : Slots J} (sup : Support sl) (k : Nat) (log : Log J) : Prop :=
  ∃ (a : ShiftLists.Frame) (w : Option (Fin 159) → A), sup.Observed log a ∧
    (∀ i, (sl.key i,(w i).val) ∈ log) ∧
    (w none).val.2.1 ≤ (2^32 - 1) >>> cfg.queryBits ∧
    ∀ i < k, bitsAt (Packing.words (fun j => (Packing.cell (w (some j))).2.1)) i ∈ a.agree

theorem agreement_iff {sl : Slots J} {sup : Support sl} {k : Nat} :
    agreement sup k (trace s f) ↔
      (∃ a, sup.Observed (trace s f) a) ∧ (∀ i, sl.key i ∈ Bridge.used s f) ∧
      matchesThrough (sample sl (lists sup.before) f) k := by
  have valid : Procedure.records (fun j => (f j).val) (trace s f) :=
    Procedure.recorded (ask s) (fun j => (f j).val) s.fuel [] (by simp [Procedure.records])
  constructor
  · rintro ⟨a,w,obs,mem,pass,all⟩
    have eq : w = fun i => f (sl.key i) := funext fun i => Subtype.ext (valid _ (mem i)).symm
    subst w
    refine ⟨⟨a,obs⟩,fun i => List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,mem i,rfl⟩),pass,?_⟩
    unfold sample Packing.trial lists
    dsimp only
    rw [obs.bound.2]
    exact all
  · rintro ⟨⟨a,obs⟩,used,pass,all⟩
    refine ⟨a,fun i => f (sl.key i),obs,?_,pass,?_⟩
    · intro i
      obtain ⟨⟨j,x⟩,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (used i))
      change j = sl.key i at eq
      subst j
      have same : (f (sl.key i)).val = x := valid _ mem
      change (sl.key i,(f (sl.key i)).val) ∈ trace s f
      rwa [same]
    · unfold sample Packing.trial lists at all
      dsimp only at all
      rw [obs.bound.2] at all
      exact all

def queryCost (k : Nat) := ReleaseCertificate.cost (5^k) (8^k * 2^19)

theorem agreement_price [Fintype J] (t : TreeReceipt.Full s plan f)
    {sl : Slots J} (sup : Support sl) (k : Nat) (hk : k ≤ cfg.count) :
    TreeReceipt.fits t (agreement sup k) (queryCost k) := by
  let T := tables J space
  let a := sample sl (lists sup.before)
  have law : Laws T a := Packing.table_laws _ _ (ShiftLists.sizes sl sup.before)
  have pos : 0 < 8^k * 2^19 := by positivity
  have ok := (ReleaseCertificate.cost_iff (5^k) _ (queryCost k) pos).mp le_rfl
  rw [TreeReceipt.fits,← Tree.observed_count]
  have sub : (T.filter fun g => agreement sup k (trace s g)) ⊆ streak T a k := by
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1,(agreement_iff.mp (mem_filter.mp hg).2).2.2⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm, Nat.mul_right_comm (queryCost k)]
  refine (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (card_le_card sub)).trans
    (streak_count law k hk))).trans ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ ok

/-- Either the candidate differs on a coefficient, or its agreement
can be priced from the query words alone. The second branch needs base
separation and scope. Neither branch assumes a log-to-verifier link. -/
theorem shift_split {sl : Slots J} {sup : Support sl}
    {t : NC4.Sidecar.Setup.Cache} {u : Initial} {o : Gkr.Output} {es : List NC4.Sidecar.Event}
    {r : Whir.Result} {x : Whir.Input} {xs : List Whir.Opening} {b : Whir.Pending}
    {S : ShiftLists.Source} {P : L[X]}
    (obs : sup.Observed (trace s f) (ShiftLists.frame S o x))
    (ev : Evidence t u o es r x xs b) (seen : Transcript.Recorded sl (trace s f) o x)
    (bind : ∀ y ∈ xs, y.proof.words = S.leaf y.query.raw)
    (close : S.oracle.Close P)
    (ok : Host.Tower.decode r.claim = ShiftLists.accumulator o r P)
    (base : ¬ differs (ShiftLists.frame S o x) (bitsAt (queryWords hashes o x)) P →
      (ShiftLists.frame S o x).Separated ∧ S.scope P) :
    packed sup (trace s f) ∨ agreement sup cfg.count (trace s f) := by
  let a := ShiftLists.frame S o x
  let raw := bitsAt (queryWords hashes o x)
  by_cases diff : differs a raw P
  · exact .inl ⟨t,u,o,es,r,x,xs,b,S,P,ev,seen,bind,close,ok,diff,obs⟩
  obtain ⟨sep,sel⟩ := base diff
  obtain ⟨word,queries,_⟩ := seen.emission.projections (lists sup.before)
  refine .inr (agreement_iff.mpr ⟨⟨_,obs⟩,(RoundCases.used_slots seen).1,?_,?_⟩)
  · rw [passes,word]
    exact of_decide_eq_true ev.work.query
  · intro i hi
    rw [queries i hi]
    change raw i ∈ (sup.before (productTable sl f).1 (productTable sl f).2.1).agree
    rw [obs.bound.2]
    by_contra miss
    have nz := ShiftLists.nonzero a raw P sep close sel i (Whir.address _ i).1 miss
    apply diff
    exact .inr (.inr ⟨i,hi,fun eq => nz (sub_eq_zero.mpr eq)⟩)

end Shift

section Local
open Gkr.Local (Frame MainIndex loss)
open WhirLocal.ShiftLists (Support)
open TraceEvents (Schedule room)
open Syscoin.BabyBear6.E39610A6 (L)

variable {m z w : Nat}

/-- The three index spaces are fixed before play. Each selector may be
absent, or choose one fresh occurrence adaptively. -/
structure Book (J : Type) (m z w : Nat) where
  main : Fin m → Pick J Frame
  coordinate : Fin z → Pick J L
  shift : Fin w → Pick J Forecast
  /-- Optional separate debit for agreement even without a delta read.
  With none, those cases remain in the unpriced population unless covered elsewhere. -/
  queryLength : Option (Fin 202)

abbrev Supports (p : Schedule J ι n) := ∀ i : ↥p.ids, Support (p.slots i.val)

def fixedSlot {sl : WhirLocal.Packing.Slots J} (sup : Support sl)
    (len : Option (Fin 202)) (log : Log J) : Prop :=
  match len with
  | none => packed sup log
  | some k => packed sup log ∨ agreement sup k.val log

def slotCost : Option (Fin 202) → Nat
  | none => 883548
  | some k => 883548 + queryCost k.val

/-- A conservative separate debit within room. The first term pays
replay-visible losses on stages blocked elsewhere. It reuses no main
credit. The last term likewise pays packed residuals separately. -/
def debit (components packedSlots m z w : Nat) (len : Option (Fin 202)) :=
  components * 96 * Gkr.Local.units + (m * 382205952 + (z * 95551488 +
    (w * 463233613824 + packedSlots * slotCost len)))

def priced (src : GkrVisit.Sources J n) (p : Schedule J ι n) (sup : Supports p)
    (book : Book J m z w) (log : Log J) : Prop :=
  replayHit src log ∨
  (∃ i ∈ (univ : Finset (Fin m)), occurs (book.main i) loss log) ∨
  (∃ i ∈ (univ : Finset (Fin z)), occurs (book.coordinate i) reset log) ∨
  (∃ i ∈ (univ : Finset (Fin w)), occurs (book.shift i) cancels log) ∨
  ∃ i ∈ (univ : Finset ↥p.ids), fixedSlot (sup i) book.queryLength log

variable [Fintype J] {p : Schedule J ι n} {src : GkrVisit.Sources J n}
  {sup : Supports p} {book : Book J m z w}

private theorem union_price (t : TreeReceipt.Full s plan f) {P Q : Log J → Prop} {a b : Nat}
    (left : TreeReceipt.fits t P a) (right : TreeReceipt.fits t Q b) :
    TreeReceipt.fits t (fun log => P log ∨ Q log) (a + b) := by
  rw [TreeReceipt.fits,← Tree.observed_count] at left right ⊢
  exact Composition.count_pair (fun _ _ h => h) left right

theorem fixed_price (t : TreeReceipt.Full s plan f) {sl : WhirLocal.Packing.Slots J}
    (sup : Support sl) (len : Option (Fin 202)) :
    TreeReceipt.fits t (fixedSlot sup len) (slotCost len) := by
  cases len with
  | none => exact packed_price t sup
  | some k =>
    exact union_price t (packed_price t sup) (agreement_price t sup k.val (Nat.le_of_lt_succ k.isLt))

private theorem packed_all (t : TreeReceipt.Full s plan f) (sup : Supports p)
    (len : Option (Fin 202)) :
    TreeReceipt.fits t (fun log => ∃ i ∈ (univ : Finset ↥p.ids), fixedSlot (sup i) len log)
      (p.ids.card * slotCost len) := by
  have eq : (∑ _i : ↥p.ids, slotCost len) = p.ids.card * slotCost len := by
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe]
  rw [TreeReceipt.fits,← Tree.observed_count,← eq]
  refine Composition.count_cover univ (fun i g => fixedSlot (sup i) len (trace s g))
    (fun _ => slotCost len) (fun _ _ h => h) ?_
  intro i _
  have ok := fixed_price t (sup i) len
  rwa [TreeReceipt.fits,← Tree.observed_count] at ok

theorem price (t : TreeReceipt.Full s plan f) (src : GkrVisit.Sources J n)
    (p : Schedule J ι n) (sup : Supports p) (book : Book J m z w) :
    TreeReceipt.fits t (priced src p sup book) (debit n p.ids.card m z w book.queryLength) := by
  have ok := union_price t (replay_price t src) (union_price t (repeat_price t univ book.main)
    (union_price t (reset_price t univ book.coordinate)
      (union_price t (delta_price t univ book.shift) (packed_all t sup book.queryLength))))
  simp only [card_univ,Fintype.card_fin] at ok
  exact ok

/-- The residual target excludes every first shift justified on its
own representative. Its trace is the full stopped log. -/
def needed (t : TreeReceipt.Full s plan f) (v : Release) (src : GkrVisit.Sources J n)
    (p : Schedule J ι n) (link : ι → Log J → WhirLocal.Transcript.Link) (log : Log J) : Prop :=
  ∃ r ∈ t.leaves, trace s r = log ∧ ResidualRows.pending s v r ∧
    GkrVisit.Outstanding s v src log ∧ ¬ ∃ i ∈ p.ids, RoundCases.FirstShift s p i (link i) r

/-- No uncovered table is dropped. In particular this still includes
missing stage bindings and unsupported WHIR lists and openings. -/
def leftover (t : TreeReceipt.Full s plan f) (v : Release) (src : GkrVisit.Sources J n)
    (p : Schedule J ι n) (link : ι → Log J → WhirLocal.Transcript.Link)
    (sup : Supports p) (book : Book J m z w) (log : Log J) :=
  needed t v src p link log ∧ ¬ priced src p sup book log

omit [Fintype J] in
/-- A bound stage in the leftover must have a loss at a specific
repeated position which no full-frame prediction covered. -/
theorem leftover_stage {t : TreeReceipt.Full s plan f} {r : VectorTable J}
    {link : ι → Log J → WhirLocal.Transcript.Link} {readers : Readers J n} {i : Fin n × Fin 4}
    (left : leftover t v (StageBinding.sources readers) p link sup book (trace s r))
    (stage : GkrVisit.Stage s v (StageBinding.sources readers) (trace s r) i) :
    StageBinding.Reused (readers i) (trace s r) ∧
    ∃ j : Fin 24, ∃ a b, repeatedLoss (StageBinding.sources readers) (trace s r) (i,j) a b ∧
      (∀ k, ¬ selected (book.main k) (trace s r) a.key b) ∧
      (reset (Host.Tower.decode b.p) a.raw →
        ∀ k, ¬ selected (book.coordinate k) (trace s r) a.key (Host.Tower.decode b.p)) := by
  rcases stage_split stage with hit | ⟨j,a,b,bad⟩
  · exact (left.2 (.inl hit)).elim
  refine ⟨reused bad,j,a,b,bad,?_,?_⟩
  · intro k prior
    exact left.2 (.inr (.inl ⟨k,mem_univ _,bad.hit prior⟩))
  · intro zero k prior
    exact left.2 (.inr (.inr (.inl ⟨k,mem_univ _,bad.reset_hit zero prior⟩)))

omit [Fintype J] in
theorem leftover_shift {t : TreeReceipt.Full s plan f} {r : VectorTable J}
    {link : ι → Log J → WhirLocal.Transcript.Link}
    (left : leftover t v src p link sup book (trace s r)) :
    (∀ i, ¬ packed (sup i) (trace s r) ∧
      ∀ k, book.queryLength = some k → ¬ agreement (sup i) k.val (trace s r)) ∧
    ∀ (sl : WhirLocal.Packing.Slots J) i,
      ¬ cancellation sl (fun log => selected (book.shift i) log sl.delta) (trace s r) := by
  constructor
  · intro i
    have out : ¬ fixedSlot (sup i) book.queryLength (trace s r) :=
      fun hit => left.2 (.inr (.inr (.inr (.inr ⟨i,mem_univ _,hit⟩))))
    generalize book.queryLength = len at out ⊢
    cases len with
    | none => exact ⟨out,fun _ h => by contradiction⟩
    | some k =>
      refine ⟨fun h => out (.inl h),?_⟩
      intro j eq
      cases eq
      exact fun h => out (.inr h)
  · intro sl i hit
    exact left.2 (.inr (.inr (.inr (.inl ⟨i,mem_univ _,hit.hit⟩))))

/-- Maximum raw exceptions after a fixed debit in ledger units. The
guard below remains necessary when subtraction truncates. -/
def ceiling (N allowance spent : Nat) := (allowance - spent) * N / 2^209

theorem ceiling_iff (N allowance spent E : Nat) (live : 0 < N) :
    spent * N + E * 2^209 ≤ allowance * N ↔
      spent ≤ allowance ∧ E ≤ ceiling N allowance spent := by
  rw [ceiling,Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),Nat.sub_mul]
  constructor
  · intro ok
    exact ⟨Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans ok) live,by omega⟩
  · rintro ⟨small,ok⟩
    have := Nat.mul_le_mul_right N small
    omega

private theorem partition {tail : Log J → List Start} {cs : List (Cursor J)}
    (t : Tree s width plan tail f h cs) (P Q : Log J → Prop) :
    t.tally P = t.tally (fun x => P x ∧ Q x) + t.tally (fun x => P x ∧ ¬ Q x) := by
  induction t with
  | @halt g log xs ys stop last =>
    by_cases a : P log <;> by_cases b : Q log <;> simp [Tree.tally,a,b]
  | reread _ _ _ _ _ ih => exact ih
  | fresh _ _ _ _ next ih =>
    rw [Tree.tally,Tree.tally,Tree.tally,← sum_add_distrib]
    exact sum_congr rfl fun a _ => ih a

variable {link : ι → Log J → WhirLocal.Transcript.Link}

/-- With exact class counts we can use the full raw numerator. This is
an equivalence for the original fits test, without a per-class ceiling. -/
theorem exact_iff (t : TreeReceipt.Full s plan f) (v : Release) (src : GkrVisit.Sources J n)
    (p : Schedule J ι n) (link : ι → Log J → WhirLocal.Transcript.Link)
    (sup : Supports p) (book : Book J m z w) :
    let N := (tables J space).card
    let actual := t.tally (fun x => needed t v src p link x ∧ priced src p sup book x)
    TreeReceipt.fits t (needed t v src p link) (room p) ↔
      actual ≤ room p * N / 2^209 ∧
      t.tally (leftover t v src p link sup book) ≤ room p * N / 2^209 - actual := by
  intro N actual
  rw [TreeReceipt.fits,partition t _ (priced src p sup book),
    ← Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209)]
  change actual + t.tally (leftover t v src p link sup book) ≤ room p * N / 2^209 ↔ _
  omega

private theorem subset_tally (t : TreeReceipt.Full s plan f) {P Q : Log J → Prop}
    (sub : ∀ log, P log → Q log) : t.tally P ≤ t.tally Q := by
  rw [← Tree.observed_count,← Tree.observed_count]
  apply card_le_card
  intro g hg
  exact mem_filter.mpr ⟨(mem_filter.mp hg).1,sub _ (mem_filter.mp hg).2⟩

theorem local_fits (t : TreeReceipt.Full s plan f) (v : Release) (src : GkrVisit.Sources J n)
    (p : Schedule J ι n) (link : ι → Log J → WhirLocal.Transcript.Link)
    (sup : Supports p) (book : Book J m z w)
    (base : debit n p.ids.card m z w book.queryLength ≤ room p)
    (rest : t.tally (leftover t v src p link sup book) ≤
      ceiling (tables J space).card (room p) (debit n p.ids.card m z w book.queryLength)) :
    TreeReceipt.fits t (needed t v src p link) (room p) := by
  have live : 0 < (tables J space).card := card_pos.mpr ⟨f,mem_univ _⟩
  have budget := (ceiling_iff _ _ _ _ live).mpr ⟨base,rest⟩
  rw [TreeReceipt.fits,partition t _ (priced src p sup book),Nat.add_mul]
  refine Nat.le_trans (Nat.add_le_add_right ?_ _) budget
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (price t src p sup book)
  exact subset_tally t (fun _ yes => yes.2)

open RetainedEpilogue.Unified.Statement (iterations)
open V33.Guest (key)
open ReleaseReadback (model)
variable {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader} {valid : Digest → Prop}

/-- The supported list sizes, classification and local union price are
derived. Only the explicitly unpriced part is charged to the raw limit. -/
theorem prepare (inv : Invariant s workers plan (fun _ => [])) (g : VectorTable J)
    (p : Schedule J ι n) (readers : Readers J n)
    (schedule : p.pick = GkrVisit.picks (StageBinding.sources readers))
    (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sup : Supports p)
    (layout : ∀ i : ↥p.ids, p.lists i.val = WhirLocal.ShiftLists.lists (sup i).before)
    (link : ι → Log J → WhirLocal.Transcript.Link) (book : Book J m z w)
    (base : debit n p.ids.card m z w book.queryLength ≤ room p)
    (rest : (inv.tree g).tally (leftover (inv.tree g) (model valid)
        (StageBinding.sources readers) p link sup book) ≤
      ceiling (tables J space).card (room p) (debit n p.ids.card m z w book.queryLength))
    (est : TreeReceipt.Estimates iterations (inv.tree g) (model valid) key bits fallback r₁ r₂ d) :
    ReleaseCertificate.Prepared s plan valid bits fallback r₁ r₂ d := by
  let src := StageBinding.sources readers
  let charge := needed (inv.tree g) (model valid) src p link
  have sizes := WhirLocal.ShiftLists.schedule_sizes p
    (fun i hi => ⟨sup ⟨i,hi⟩,layout ⟨i,hi⟩⟩)
  refine JointBound.prepare inv g p src schedule slots paired sizes link
    ({()} : Finset Unit) (fun _ => charge) ?_ ?_ est
  · intro r hr pending outstanding
    by_cases yes : ∃ i ∈ p.ids, RoundCases.FirstShift s p i (link i) r
    · exact .inl yes
    · exact .inr ⟨(),mem_singleton_self _,r,hr,rfl,pending,outstanding,yes⟩
  · have eq : (fun h => ∃ _i ∈ ({()} : Finset Unit), charge h) = charge := by
      funext h
      simp
    rw [eq]
    exact local_fits _ _ _ _ _ sup book base rest

/-- Numerical allocation example. One adaptive frame selector per GKR
position plus one fallback delta selector and one fixed packed layout
per component. This allocation does not buy any coordinate-only resets.
The numbers describe selector capacity. Occurrence counts remain open. -/
theorem schedule54 :
    54 * LocalComposition.otherUnified = 3632249594681229312 ∧
    debit 54 54 (54*96) 0 54 none = 28977374168424 ∧
    54 * LocalComposition.otherUnified - debit 54 54 (54*96) 0 54 none =
      3632220617307060888 ∧
    queryCost 201 = 14708983551653346 ∧
    debit 54 54 (54*96) 0 54 (some 201) = 794314089163449108 ∧
    54 * LocalComposition.otherUnified - debit 54 54 (54*96) 0 54 (some 201) =
      2837935505517780204 ∧
    debit 54 54 (54*96) 0 54 (some 198) ≤ 54 * LocalComposition.otherUnified ∧
    54 * LocalComposition.otherUnified < debit 54 54 (54*96) 0 54 (some 197) := by
  decide +kernel

private theorem slot_bound {len : Option (Fin 202)}
    (long : ∀ k, len = some k → 198 ≤ k.val) : slotCost len ≤ slotCost (some 198) := by
  cases len with
  | none => decide +kernel
  | some k =>
    have lo := long k rfl
    have four : k = 198 ∨ k = 199 ∨ k = 200 ∨ k = 201 := by omega
    rcases four with rfl | rfl | rfl | rfl <;> decide +kernel

omit [Fintype J] in
/-- Derive the base guard in prepare uniformly, even if a separate
reset selector is reserved for every possible GKR round. The prefix
length concerns what can be counted from the log. The verifier still
uses all 201 query positions. -/
theorem schedule_guard (p : Schedule J ι n) (book : Book J m z w)
    (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (frames : m ≤ 54*96) (coords : z ≤ 54*96) (shifts : w ≤ 54)
    (long : ∀ k, book.queryLength = some k → 198 ≤ k.val) :
    debit n p.ids.card m z w book.queryLength ≤ room p ∧
    378828304079253534 ≤ room p - debit n p.ids.card m z w book.queryLength := by
  have debit_le : debit n p.ids.card m z w book.queryLength ≤
      debit 54 54 (54*96) (54*96) 54 (some 198) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ slots))
      (Nat.add_le_add (Nat.mul_le_mul_right _ frames)
        (Nat.add_le_add (Nat.mul_le_mul_right _ coords)
          (Nat.add_le_add (Nat.mul_le_mul_right _ shifts)
            (Nat.mul_le_mul (paired.trans slots) (slot_bound long)))))
  have slot : LocalComposition.otherUnified ≤ localPrice :=
    (Nat.le_add_left _ (2^54)).trans ((Nat.le_add_left _ (96 * Gkr.Local.units)).trans
      (LocalComposition.unified_row.le.trans (serial_lookups .unified_reduced_machine).2.2))
  have floor : 54 * LocalComposition.otherUnified ≤ room p := by
    have eq : n * LocalComposition.otherUnified + (54-n) * LocalComposition.otherUnified =
        54 * LocalComposition.otherUnified := by
      rw [← Nat.add_mul,Nat.add_sub_of_le slots]
    rw [← eq]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ slot)
  have paid : debit n p.ids.card m z w book.queryLength + 378828304079253534 ≤ room p :=
    (Nat.add_le_add_right debit_le _).trans
      ((show debit 54 54 (54*96) (54*96) 54 (some 198) + 378828304079253534 ≤
        54 * LocalComposition.otherUnified by decide +kernel).trans floor)
  omega

end Local

section Public
open OptimalSwitch (Histogram population deficit Represents)
open Integrated (quota)
open V33.Guest (key)
open GuestInput (Data gatedGame)
open SwitchCoupling (fixedTicket tableTicket)
open ReleaseCertificate (Prepared Capture observation)
open ReleaseReadback (model)
attribute [local irreducible] model

/-- The public comparison has its own denominator and is rounded once. -/
def comparisonCost {X : Type} [DecidableEq X] (a b : Histogram X) :=
  ReleaseCertificate.cost (deficit a b) (population a * population b)

/-- Invert the executable test in the direction needed for certificate
exceptions. The populations can differ and both include rejections. -/
theorem exception_iff {X : Type} [DecidableEq X] (a b : Histogram X) (N E base : Nat)
    (live : 0 < N) (l : 0 < population a) (r : 0 < population b) :
    OptimalSwitch.check a b N E base = true ↔
      base + comparisonCost a b ≤ 30084127145704030207 ∧
      E ≤ ceiling N 30084127145704030207 (base + comparisonCost a b) := by
  simp only [OptimalSwitch.check,decide_eq_true_eq,live,l,r,true_and]
  exact (JointBound.fits_iff N E base (deficit a b) _ live (Nat.mul_pos l r)).symm.trans
    (CertificateChecks.exception_limit _ _ _ live)

/-- One exceptional return already exceeds the full remaining public
allowance on every coin population of size at most 2^144. -/
theorem small_population {N : Nat} (small : N ≤ 2^144) (spent : Nat) :
    ceiling N 30084127145704030207 spent = 0 := by
  apply Nat.div_eq_of_lt
  exact (Nat.mul_le_mul (Nat.sub_le _ spent) small).trans_lt (by decide +kernel)

theorem exception_edges :
    ceiling (2^145) 30084127145704030207 11637383071994478591 = 1 ∧
    ceiling (2^145) 30084127145704030207 11637383071994478592 = 0 := by
  decide +kernel

/-- Per-coin evidence supplied for the terminal stream and reservation. -/
structure ReturnData (α : Type) where
  files : ReleaseStream.Files
  history : ReleaseStream.History
  used : Bool
  attempts : List (Reservation.Attempt α)
  ticket : Reservation.Output α
  report : ReleaseStream.Report

variable [DecidableEq J] {α C L : Type} {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}

def boundReturn (s : Scenario J K) (plan : Plan J) (rs : List (Chronology.Record J))
    (packet : ReturnData α) (result : Option (Digest × Digest)) : Prop :=
  let y := s.finish (Chronology.seen rs)
  ReadCheck.audit s plan rs = true ∧
  Chronology.events rs = Reservation.observed packet.attempts ∧
  Reservation.replay quota packet.used packet.attempts = true ∧
  packet.ticket ∈ Reservation.returned packet.attempts ∧
  ReleaseStream.cpu y.wire packet.files y.batch packet.history packet.ticket.final =
    some packet.report ∧
  y.ctx.active = true ∧
  V33.NativeRoute.readAt y.db (V33.NativeRoute.prior y.ctx) packet.files.carrier = some true ∧
  result = some packet.report.pair

/-- Missing evidence, multiple failed checks or a pair mismatch on one
return all incur just one exception. The filter below excludes rejects. -/
def missing (s : Scenario J K) (plan : Plan J) (rs : List (Chronology.Record J))
    (packet : Option (ReturnData α)) (result : Option (Digest × Digest)) : Prop :=
  ¬ ∃ data, packet = some data ∧ boundReturn s plan rs data result

theorem covered {rs : List (Chronology.Record J)} {packet : Option (ReturnData α)}
    {result : Option (Digest × Digest)} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : ¬ missing s plan rs packet result) : Capture s plan bits fallback rs result := by
  obtain ⟨u,_,audit,events,scope,hit,cpu,active,entry,pair⟩ := not_not.mp ok
  exact ReleaseStream.capture width fallback audit events scope hit cpu active entry pair

def exceptions (coins : Finset C) (game : C → Scenario J K) (plans : C → Plan J)
    (logs : C → List (Chronology.Record J)) (packet : C → Option (ReturnData α))
    (result : C → Option (Digest × Digest)) :=
  (coins.filter fun c => result c ≠ none ∧
    missing (game c) (plans c) (logs c) (packet c) (result c)).card

/-- On small populations the exception limit is equivalent to actual
per-return evidence. No assumption about rejected coins is needed. -/
theorem all_returns (coins : Finset C) (game : C → Scenario J K) (plans : C → Plan J)
    (logs : C → List (Chronology.Record J)) (packet : C → Option (ReturnData α))
    (result : C → Option (Digest × Digest)) (spent : Nat) (small : coins.card ≤ 2^144) :
    exceptions coins game plans logs packet result ≤
        ceiling coins.card 30084127145704030207 spent ↔
      ∀ c ∈ coins, result c ≠ none →
        ∃ data, packet c = some data ∧ boundReturn (game c) (plans c) (logs c) data (result c) := by
  rw [small_population small,exceptions,Nat.le_zero,card_eq_zero,filter_eq_empty_iff]
  exact ⟨fun no c hc ret => not_not.mp (fun miss => no hc ⟨ret,miss⟩),
    fun yes {_} hc bad => bad.2 (yes _ hc bad.1)⟩

/-- Combine the guarded exception ceiling with the actual release stream
checks and the two normalized ticket histograms. The ideal premise can
be supplied coin by coin by `prepare` above. -/
theorem receipt_140 [Fintype J] [DecidableEq L] (valid : Digest → Prop) (width : 32 ≤ bits)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J))
    (packet : C → Option (ReturnData α)) (result : C → Option (Digest × Digest))
    (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Prepared (gatedGame game tag input quota plans c)
      (plans c) valid bits fallback r₁ r₂ d)
    (a b : Histogram (L × Digest × Digest))
    (hx : Represents a (fixedTicket coins e (model valid) key game plans tag))
    (hy : Represents b (tableTicket coins e (model valid) key game plans tag))
    (base : r₁ + r₂ + d + comparisonCost a b ≤ 30084127145704030207)
    (under : exceptions coins game plans logs packet result ≤
      ceiling coins.card 30084127145704030207 (r₁ + r₂ + d + comparisonCost a b)) :
    0 < coins.card ∧ (coins.filter fun c => wrong (model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ coins.card := by
  exact OptimalSwitch.receipt_140 valid width coins live game plans logs result
    (fun c => missing (game c) (plans c) (logs c) (packet c) (result c))
    e tag input unique ideal (fun _ _ ok _ => covered width fallback ok) a b hx hy
    ((exception_iff a b _ _ _ (card_pos.mpr live) hx.live hy.live).mpr ⟨base,under⟩)

end Public

#print axioms lane_rate
#print axioms spending
#print axioms selected.hit
#print axioms indexed
#print axioms stage_split
#print axioms reused
#print axioms repeatedLoss.hit
#print axioms replay_price
#print axioms repeat_price
#print axioms repeatedLoss.reset_hit
#print axioms reset_price
#print axioms roots_limit
#print axioms delta_price
#print axioms cancellation.hit
#print axioms packed_member
#print axioms packed_price
#print axioms streak_count
#print axioms agreement_iff
#print axioms agreement_price
#print axioms shift_split
#print axioms fixed_price
#print axioms price
#print axioms leftover_stage
#print axioms leftover_shift
#print axioms ceiling_iff
#print axioms exact_iff
#print axioms local_fits
#print axioms prepare
#print axioms schedule54
#print axioms schedule_guard
#print axioms exception_iff
#print axioms small_population
#print axioms exception_edges
#print axioms covered
#print axioms all_returns
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualPrices
end
