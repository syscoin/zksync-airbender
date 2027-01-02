import NativeWorkResidualPrices
import NativeWorkPublicMass
import NativeWorkLaunchSequence
import NativeWorkRecordedChecks
import NativeWorkVerifierReads

/-!
FF09 accounting for a bounded caller on the full population. A certified
word split supplies public reports. Inside its unreported branches we
can still use disjoint stopped cylinders, including partial intersections
with those branches. We pool by the entire tagged ticket before taking
positive differences. The fixed endpoint is evaluated deterministically.

The local ledger counts Unified positions only for the Unified rules.
Other components, missing bindings and all unpriced histories remain
in the residual. Archive controls are separate from release evidence.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.MeasuredBudget
open Finset WorkView DecisionTransfer NativeSampler.DrawLayout NativeSampler.DrawLayout.Paired
open WorkStops.CPU Bridge
open TableMass (Stamp Patch stamp touched cylinder bins)
open PublicMass (Cell Box Split Reports Certified Ticket den)
open OptimalSwitch (fixedAt publicAt)
open SwitchCoupling (fixedTicket tableTicket)
open NativeReceiptBudget (Release)
open ResidualPrices (ceiling)
attribute [local irreducible] Fintype.card NativeSampler.limit NativeMemoryTrials.space
  ReleaseReadback.model

variable {J K A C L : Type} {e : Nat}

/-- A stamp is a graph. Taking a supremum makes the coordinates computable
without ordering the graph or assuming any enumeration of the table. -/
def coordinate (u : Stamp e) (i : Cell e) : Nat :=
  u.sup fun p => if p.1 = i.1 then (p.2 i.2).val else 0

def lock (u : Stamp e) : Box e where
  cells := (u.image Prod.fst) ×ˢ univ
  band i := if i.1 ∈ u.image Prod.fst then ⟨coordinate u i,coordinate u i + 1⟩ else .all
  free i hi := by
    simp only [mem_product,mem_univ,and_true] at hi
    exact ite_eq_right hi

theorem locked_value (s : Scenario J K) (f : Table e) (i : Cell e) (used : i.1 ∈ touched s f) :
    coordinate (stamp s f) i = (PublicMass.read f i).val := by
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    dsimp only
    split
    · next eq => subst j; exact le_rfl
    · exact Nat.zero_le _
  · have mem : (i.1,f i.1) ∈ stamp s f := mem_image_of_mem (fun j => (j,f j)) used
    unfold coordinate
    exact le_trans (by simp only [ite_true,PublicMass.read,le_refl]) (Finset.le_sup
      (f := fun p : Key e × Digest => if p.1 = i.1 then (p.2 i.2).val else 0) mem)

private theorem domain (s : Scenario J K) (f : Table e) :
    (stamp s f).image Prod.fst = touched s f := by
  simp [stamp,image_image,Function.comp_def]

theorem locked_iff (s : Scenario J K) (f g : Table e) :
    (lock (stamp s f)).Holds g ↔ stamp s g = stamp s f := by
  rw [TableMass.stamp_iff]
  constructor
  · intro held j used
    funext k
    have h := held (j,k)
    simp only [lock,domain,ite_eq_left used,PublicMass.Band.has,
      locked_value s f (j,k) used,PublicMass.read] at h
    exact Fin.ext (by omega)
  · intro same i
    simp only [lock,domain,PublicMass.Band.has]
    by_cases he : i.1 ∈ touched s f
    · rw [ite_eq_left he,locked_value s f i he]
      simp only [PublicMass.read,same i.1 he,le_refl,lt_add_one,and_self]
    · rw [ite_eq_right he]
      exact ⟨Nat.zero_le _,(PublicMass.read g i).isLt⟩

theorem locked_size (s : Scenario J K) (f : Table e) :
    (lock (stamp s f)).cells.card = (stamp s f).card * 8 := by
  simp only [lock,domain,card_product,card_univ,Fintype.card_fin,TableMass.stamp_card]

section Mixed
variable [DecidableEq A]

/-- A deep witness earns no patch credit at this common denominator.
Only the unreported part of each cylinder is added. -/
def supplement (t : Split e (Option A)) (d : Nat) (u : Stamp e) :=
  if (lock u).cells.card + t.depth ≤ d then t.tally none d (lock u) else 0

def mass (s : Scenario J K) (out : Seen J → Option A) (ps : List (Patch e))
    (t : Split e (Option A)) (a : Option A) (d : Nat) :=
  t.count a d + ∑ u ∈ bins s out ps a, supplement t d u

noncomputable section
open scoped Classical

theorem locked_rows (s : Scenario J K) (f : Table e) :
    (lock (stamp s f)).rows = cylinder s (stamp s f) := by
  ext g
  simp only [Box.rows,cylinder,mem_filter,locked_iff]

variable (s : Scenario J K) (out : Seen J → Option A) (ps : List (Patch e))
    (t : Split e (Option A)) (a : Option A) (d : Nat)

theorem supplement_exact (f : Table e) (hd : (stamp s f).card * 8 + t.depth ≤ d) :
    supplement t d (stamp s f) * Fintype.card (Table e) =
      ((cylinder s (stamp s f)).filter fun g => t.eval g = none).card * den d := by
  rw [← locked_size] at hd
  rw [supplement,ite_eq_left hd,Split.tally_eq _ _ _ _ hd,locked_rows]

/-- Each distinct stopped graph is used once, even if multiple patches
give that graph. Aliased keys and repeated split cells are retained. -/
theorem mass_le (ok : Certified s out Reports t) (depth : t.depth ≤ d) (ret : a ≠ none) :
    mass s out ps t a d * Fintype.card (Table e) ≤
      (univ.filter fun f => out (tablePlay e s f) = a).card * den d := by
  let main := univ.filter fun f => t.eval f = a
  let piece := fun u : Stamp e => (cylinder s u).filter fun f => t.eval f = none
  let us := bins s out ps a
  have parts : (us.biUnion piece).card = ∑ u ∈ us, (piece u).card := by
    apply card_biUnion
    intro u _ v _ ne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (TableMass.disjoint s u v ne)
  have separate : Disjoint main (us.biUnion piece) := by
    apply disjoint_left.mpr
    intro f hf h
    obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    exact ret ((mem_filter.mp hf).2.symm.trans (mem_filter.mp h).2)
  have sub : main ∪ us.biUnion piece ⊆ univ.filter fun f => out (tablePlay e s f) = a := by
    intro g hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hg with h | h
    · have eq := (mem_filter.mp h).2
      exact ((ok.table g) (fun bad => ret (eq.symm.trans bad))).symm.trans eq
    · obtain ⟨u,hu,hg⟩ := mem_biUnion.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      have same := (mem_filter.mp (mem_filter.mp hg).1).2
      exact (congrArg out (TableMass.play_stable _ _ _ same)).trans (mem_filter.mp hp).2
  refine le_trans ?_ (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [card_union_of_disjoint separate,parts,mass,Nat.add_mul,Nat.add_mul,
    Split.count_eq t a d depth,sum_mul,sum_mul]
  refine Nat.add_le_add le_rfl (sum_le_sum ?_)
  intro u hu
  obtain ⟨p,_,rfl⟩ := mem_image.mp hu
  unfold supplement
  split
  · next hd => rw [Split.tally_eq _ _ _ _ hd,locked_rows]
  · rw [Nat.zero_mul]; exact Nat.zero_le _

end
end Mixed

/-- The directional gap uses all coins. The rejection bin contributes
to the denominator but cannot create a returned ticket. -/
def gap [DecidableEq A] (cs : Finset C) (s : C → Scenario J K)
    (out : C → Seen J → Option A) (ps : C → List (Patch e))
    (trees : C → Split e (Option A)) (x : C → Option A) (d : Nat) :=
  ∑ a ∈ (cs.image x).erase none,
    ((cs.filter fun c => x c = a).card * den d -
      ∑ c ∈ cs, mass (s c) (out c) (ps c) (trees c) a d)

/-- With no patch evidence this specializes to the original split test. -/
theorem no_patches [DecidableEq A] (cs : Finset C) (s : C → Scenario J K)
    (out : C → Seen J → Option A) (trees : C → Split e (Option A)) (x : C → Option A)
    (d : Nat) :
    gap cs s out (fun _ => []) trees x d = PublicMass.upper cs x trees d := by
  simp [gap,PublicMass.upper,mass,bins]

noncomputable section
open scoped Classical

section Comparison
variable [DecidableEq L] (cs : Finset C) (v : Release) (addr : NativeChain.Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L)
    (ps : C → List (Patch e)) (trees : C → Split e (Option (Ticket L))) (d : Nat)

/-- Neither population needs a histogram. Fixed outputs use exactly
the pinned caller. Unreported and unpatched mass gets no credit. -/
def uncovered :=
  gap cs (TableMass.stopped game plans) (publicAt v addr game plans tag) ps trees
    (fixedAt v addr game plans tag) d

private theorem sum_support {B : Type} {u w : Finset B} {f g : B → Nat}
    (sub : u ⊆ w) (small : ∀ a ∈ u, f a ≤ g a) :
    ∑ a ∈ u, f a ≤ ∑ a ∈ w, g a :=
  (sum_le_sum small).trans (sum_le_sum_of_subset sub)

theorem gap_bound
    (ok : ∀ c ∈ cs, Certified (TableMass.stopped game plans c)
      (publicAt v addr game plans tag c) Reports (trees c))
    (depth : ∀ c ∈ cs, (trees c).depth ≤ d) :
    shortfall (fixedTicket cs e v addr game plans tag) (tableTicket cs e v addr game plans tag)
      * den d ≤ uncovered cs v addr game plans tag ps trees d * Fintype.card (Table e) := by
  let x := fixedAt v addr game plans tag
  let st := TableMass.stopped game plans
  let out := publicAt v addr game plans tag
  have lower (a : Option (Ticket L)) (ret : a ≠ none) :
      (∑ c ∈ cs, mass (st c) (out c) (ps c) (trees c) a d) * Fintype.card (Table e) ≤
        countAt (tableTicket cs e v addr game plans tag) a * den d := by
    rw [OptimalSwitch.table_count,sum_mul,sum_mul]
    apply sum_le_sum
    intro c hc
    refine (mass_le (st c) (out c) (ps c) (trees c) a d (ok c hc) (depth c hc) ret).trans
      (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro f hf
    simp only [mem_filter] at hf ⊢
    exact hf
  rw [shortfall,uncovered,gap,sum_mul,sum_mul]
  apply sum_support
  · intro a ha
    simp only [mem_erase,mem_image] at ha
    obtain ⟨ne,w,_,rfl⟩ := ha
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨w.1.val,w.1.property,rfl⟩⟩
  intro a ha
  have eq : countAt (fixedTicket cs e v addr game plans tag) a =
      (cs.filter fun c => x c = a).card * Fintype.card (Table e) := by
    rw [OptimalSwitch.fixed_count]
    congr 3
  rw [Nat.sub_mul,Nat.sub_mul,eq,Nat.mul_right_comm _ _ (den d)]
  simp only [mem_erase] at ha
  exact Nat.sub_le_sub_left (lower a ha.1) _

end Comparison

/-- The existing remaining public allowance, in 2⁻²⁰⁹ units. -/
def publicRoom := 30084127145704030207

def charge (N d U : Nat) := ReleaseCertificate.cost U (N * den d)

def fits (N d U E base : Nat) : Prop :=
  base + charge N d U ≤ publicRoom ∧ E ≤ ceiling N publicRoom (base + charge N d U)

theorem fits_iff (N d U E base : Nat) (live : 0 < N) :
    fits N d U E base ↔
      base + ReleaseCertificate.cost E N ≤ publicRoom ∧ U ≤ JointBound.limit N E base (N * den d) := by
  have positive : 0 < den d := Nat.pow_pos (by unfold NativeSampler.limit; decide)
  exact (CertificateChecks.exception_limit N E (base + charge N d U) live).symm.trans
    (JointBound.fits_iff N E base U (N * den d) live (Nat.mul_pos live positive))

theorem public_iff (N d U E base : Nat) (live : 0 < N) :
    fits N d U E base ↔
      E * 2^209 + (base + charge N d U) * N ≤ publicRoom * N :=
  (CertificateChecks.exception_limit N E (base + charge N d U) live).symm

/-- Exact remaining allowance for the sum of extra, boundary and
transfer estimates. Keep both roundings and the guard. -/
theorem estimate_iff (N d U E base : Nat) (live : 0 < N) :
    fits N d U E base ↔
      charge N d U + ReleaseCertificate.cost E N ≤ publicRoom ∧
      base ≤ publicRoom - (charge N d U + ReleaseCertificate.cost E N) := by
  rw [public_iff _ _ _ _ _ live]
  have h := ReleaseCertificate.cost_iff E N (publicRoom - (base + charge N d U)) live
  rw [Nat.sub_mul] at h
  have paid : (base + charge N d U) * N ≤ publicRoom * N ↔ base + charge N d U ≤ publicRoom :=
    Nat.mul_le_mul_right_iff live
  omega

open GuestInput (Data gatedGame)
open ReleaseCertificate (Prepared observation)
open ResidualPrices (ReturnData exceptions missing)
open V33.Guest (key)
open Integrated (quota)
open ReleaseReadback (model)
open NativeReceiptBudget (wrong)
variable {bits r₁ r₂ transport : Nat} {fallback : Adapter.Reader} {α : Type}

/-- The same exceptional returns as in ResidualPrices. The only
comparison inputs are partial certified split trees and sparse patches. -/
theorem combined [Fintype J] [DecidableEq J] [DecidableEq L]
    (valid : NativeChain.Digest → Prop) (width : 32 ≤ bits)
    (cs : Finset C) (live : cs.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J))
    (packet : C → Option (ReturnData α))
    (result : C → Option (NativeChain.Digest × NativeChain.Digest))
    (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ cs, Function.Injective (game c).req)
    (ideal : ∀ c ∈ cs, Prepared (gatedGame game tag input quota plans c)
      (plans c) valid bits fallback r₁ r₂ transport)
    (ps : C → List (Patch e)) (trees : C → Split e (Option (Ticket L))) (d : Nat)
    (ok : ∀ c ∈ cs, Certified (TableMass.stopped game plans c)
      (publicAt (model valid) key game plans tag c) Reports (trees c))
    (depth : ∀ c ∈ cs, (trees c).depth ≤ d)
    (paid : fits cs.card d (uncovered cs (model valid) key game plans tag ps trees d)
      (exceptions cs game plans logs packet result) (r₁ + r₂ + transport)) :
    0 < cs.card ∧ (cs.filter fun c => wrong (model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ cs.card := by
  obtain ⟨guard,under⟩ := (fits_iff _ _ _ _ _ (card_pos.mpr live)).mp paid
  refine JointBound.receipt_140 (bits := bits) (fallback := fallback) (r₁ := r₁) (r₂ := r₂)
    (d := transport) valid width cs live game plans logs result
    (fun c => missing (game c) (plans c) (logs c) (packet c) (result c)) e tag input
    unique ideal (OptimalSwitch.walk _ _) (fun c _ h _ => ResidualPrices.covered (s := game c)
      (plan := plans c) (rs := logs c) (packet := packet c) (result := result c) width fallback h)
    guard ?_
  rw [(OptimalSwitch.attained _ _).2.2,(OptimalSwitch.attained _ _).2.1,Nat.mul_one]
  exact PublicMass.rescale (P := den d) (Nat.pow_pos (by unfold NativeSampler.limit; decide))
    (gap_bound cs (model valid) key game plans tag ps trees d ok depth) under


section Local
open ResidualPrices (debit Book Supports Readers leftover)
open LocalComposition (otherUnified)
open TraceEvents (Schedule room)
open RetainedEpilogue.Unified.Statement (iterations)
open NativeMemoryTrials (space)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open Bridge.Adaptive (Tree Invariant)
variable {n : Nat} {s : Scenario J K} {plan : Plan J} {g : VectorTable J}

/-- Each assigned Unified position has four main stages of 24 rounds,
a fixed packed slot, a separate fallback forecast, and both kinds of
first-read selectors. Assign no such rules to BLAKE2s positions. -/
structure Positions (J : Type) (n : Nat) where
  readers : Readers J n
  slots : Fin n → WhirLocal.Packing.Slots J
  support : ∀ i, WhirLocal.ShiftLists.Support (slots i)
  link : Fin n → Log J → WhirLocal.Transcript.Link
  selectors : Book J (n*96) (n*96) n

def Positions.schedule (p : Positions J n) : Schedule J (Fin n) n where
  pick := GkrVisit.picks (StageBinding.sources p.readers)
  ids := univ
  slots := p.slots
  lists i := WhirLocal.ShiftLists.lists (p.support i).before

def Positions.sup (p : Positions J n) : Supports p.schedule := fun i => p.support i.val

/-- Fix the agreement option to all 201 query positions. -/
def Positions.book (p : Positions J n) := {p.selectors with queryLength := some 201}

def reserved (n : Nat) := debit n n (n*96) (n*96) n (some 201)
def available (n : Nat) := n * otherUnified + (54-n) * localPrice
def remaining (n : Nat) := available n - reserved n

theorem positions_room (p : Positions J n) :
    p.schedule.ids.card = n ∧ room p.schedule = available n := by
  have slots : p.schedule.ids.card = n := by simp only [Positions.schedule,card_univ,Fintype.card_fin]
  exact ⟨slots,by rw [room,slots,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; rfl⟩

theorem reserved_linear (n : Nat) : reserved n = n * 14709529342636350 := by
  have one : reserved 1 = 14709529342636350 := by decide +kernel
  rw [← one]
  simp only [reserved,debit,Nat.one_mul,Nat.mul_add,Nat.mul_assoc]

theorem scheduled (p : Positions J n) (slots : n ≤ 54) :
    reserved n ≤ available n ∧ 378828304079253534 ≤ remaining n := by
  obtain ⟨ids,price⟩ := positions_room p
  have le := Nat.mul_le_mul_right 96 slots
  have h := ResidualPrices.schedule_guard p.schedule p.book slots ids.le le le slots
    (by intro k eq; change some (201 : Fin 202) = some k at eq; cases eq; decide)
  rw [ids,price] at h
  exact h

/-- Mixed terminal pricing in the 54-component plan. The positions
beside the single Unified occurrence retain all their uncovered costs.
The all-Unified calculation is a separate schedule control. -/
theorem mixed :
    localPrice = 86610991180939264 ∧ otherUnified = 67263881382985728 ∧
    available 1 = 4657646413972766720 ∧ reserved 1 = 14709529342636350 ∧
    remaining 1 = 4642936884630130370 ∧
    remaining 1 = 52554352040349378 + localPrice + 52 * localPrice ∧
    reserved 54 = 794314584502362900 ∧ remaining 54 = 2837935010178866412 := by
  decide +kernel

/-- Per-component detail. The first two terms are the ordinary main
and first-shift allocation. The ledger withholds the price margin
between Unified and the maximum component. Within the Unified
remainder, reserve replay, full-frame, coordinate, shift, packing and
agreement charges in that order. -/
theorem mixed_debits :
    96 * RetainedEpilogue.Unified.Gkr.Local.units = 36691771392 ∧
    (2:Nat)^54 = 18014398509481984 ∧
    localPrice = 96 * RetainedEpilogue.Unified.Gkr.Local.units + 2^54 + otherUnified + 1332674596700160 ∧
    96 * 382205952 = (36691771392 : Nat) ∧
    96 * 95551488 = (9172942848 : Nat) ∧
    ResidualPrices.queryCost 201 = 14708983551653346 ∧
    reserved 1 = 36691771392 + 36691771392 + 9172942848 + 463233613824 +
      883548 + 14708983551653346 ∧
    54 * localPrice = 36691771392 + 18014398509481984 + 1332674596700160 +
      reserved 1 + remaining 1 := by
  decide +kernel

theorem full_ledger :
    WorkStops.CPU.allowance workers 54 54 5 = 555431909403850702848 ∧
    54 * localPrice = 4676993523770720256 ∧
    cpuOverlap workers 54 5 = 102780285380198401 ∧
    WorkStops.CPU.allowance workers 54 54 5 + 54 * localPrice +
      cpuOverlap workers 54 5 + publicRoom = 2^69 := by
  decide +kernel

/-- Disjoint accounting for the remaining labels. An unknown label can
always be assigned to other. The classification cannot reduce their sum. -/
inductive Bucket where
  | unified
  | delegation
  | other

structure Counts where
  unified : Nat
  delegation : Nat
  other : Nat

def Counts.total (z : Counts) := z.unified + z.delegation + z.other

def Counts.fits (z : Counts) (N n : Nat) :=
  z.total ≤ remaining n * N / 2^209

theorem other_iff (z : Counts) (N n : Nat) :
    z.fits N n ↔ z.unified + z.delegation ≤ remaining n * N / 2^209 ∧
      z.other ≤ remaining n * N / 2^209 - (z.unified + z.delegation) := by
  unfold Counts.fits Counts.total
  omega

/-- Alternative sufficient allocation for a mixed terminal component
pair with 52 other positions. These three bounds are obligations. -/
theorem mixed_split (z : Counts) (N : Nat)
    (u : z.unified * 2^209 ≤ 52554352040349378 * N)
    (b : z.delegation * 2^209 ≤ localPrice * N)
    (x : z.other * 2^209 ≤ 52 * localPrice * N) :
    z.fits N 1 := by
  rw [Counts.fits,Counts.total,Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),
    mixed.2.2.2.2.2.1,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add u b) x

variable [Fintype J]

def classify (t : TreeReceipt.Full s plan g) (P : Log J → Prop) (bucket : Log J → Bucket) :
    Counts :=
  ⟨t.tally (fun h => P h ∧ bucket h = .unified),
   t.tally (fun h => P h ∧ bucket h = .delegation),
   t.tally (fun h => P h ∧ bucket h = .other)⟩

theorem classified (t : TreeReceipt.Full s plan g) (P : Log J → Prop) (bucket : Log J → Bucket) :
    (classify t P bucket).total = t.tally P := by
  simp only [classify,Counts.total,← Tree.observed_count,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P (trace s a) <;> cases bucket (trace s a) <;> simp [h]

def residual (p : Positions J n) (t : TreeReceipt.Full s plan g) (v : Release) :=
  leftover t v (StageBinding.sources p.readers) p.schedule p.link p.sup p.book

theorem residual_iff (p : Positions J n) (t : TreeReceipt.Full s plan g)
    (v : Release) (bucket : Log J → Bucket) :
    (classify t (residual p t v) bucket).fits (tables J space).card n ↔
      t.tally (residual p t v) ≤ ceiling (tables J space).card (room p.schedule)
        (debit n p.schedule.ids.card (n*96) (n*96) n p.book.queryLength) := by
  rw [Counts.fits,classified,(positions_room p).1,(positions_room p).2]
  rfl

theorem prepare (inv : Invariant s workers plan (fun _ => [])) (f : VectorTable J)
    (valid : NativeChain.Digest → Prop) (p : Positions J n) (slots : n ≤ 54)
    (bucket : Log J → Bucket)
    (rest : (classify (inv.tree f) (residual p (inv.tree f) (model valid)) bucket).fits
      (tables J space).card n)
    (est : TreeReceipt.Estimates iterations (inv.tree f) (model valid) key bits fallback
      r₁ r₂ transport) :
    Prepared s plan valid bits fallback r₁ r₂ transport := by
  refine ResidualPrices.prepare inv f p.schedule p.readers rfl slots (positions_room p).1.le
    p.sup (fun _ => rfl) p.link p.book ?_ ((residual_iff p _ _ bucket).mp rest) est
  rw [(positions_room p).1,(positions_room p).2]
  exact (scheduled p slots).1

end Local


section Launch
open Bridge.Sequence
open RetainedEpilogue.Unified.Statement (iterations)
open NativeMemoryTrials (space)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
variable {β : Type}

/-- A policy can depend on all previous observations. The catalog and
selector are fixed per external coin. Joined accounts for the terminal
batch required by the empty-tail input of TreeReceipt. -/
structure Run (K β : Type) where
  base : Scenario Request K
  catalog : Bridge.Seed → Physical.Work β
  choose : Physical.Select
  count : Nat
  joined : Sequence.Joined (Physical.policy catalog choose) count []

def Run.game (x : Run K β) :=
  Sequence.scenario (Physical.model x.base x.catalog) (Physical.policy x.catalog x.choose) x.count

def Run.plan (x : Run K β) := Sequence.plan (Physical.policy x.catalog x.choose) x.count

theorem Run.injective (x : Run K β) : Function.Injective x.game.req :=
  Sequence.requests _ _ _ (Physical.injective x.base x.catalog)

def Run.inv (x : Run K β) (input : Data) :
    Adaptive.Invariant (gated quota x.plan (GuestInput.fixedInput x.game input))
      workers x.plan (fun _ => []) :=
  Physical.prepareInput x.base x.catalog x.choose x.count x.joined input

/-- Inputs to the per-coin local calculation. The three outside prices
remain explicit. The initial completion supplies no restriction on the
table population. -/
structure LocalEvidence (x : Run K β) (input : Data) (valid : NativeChain.Digest → Prop)
    (bits : Nat) (fallback : Adapter.Reader) (r₁ r₂ transport : Nat) where
  n : Nat
  slots : n ≤ 54
  position : Positions Request n
  initial : VectorTable Request
  bucket : Log Request → Bucket
  rest : let t := (x.inv input).tree initial
         (classify t (residual position t (model valid)) bucket).fits
           (tables Request space).card n
  estimates : TreeReceipt.Estimates iterations ((x.inv input).tree initial)
    (model valid) key bits fallback r₁ r₂ transport

theorem LocalEvidence.prepared {x : Run K β} {input : Data} {valid : NativeChain.Digest → Prop}
    (h : LocalEvidence x input valid bits fallback r₁ r₂ transport) :
    Prepared (gated quota x.plan (GuestInput.fixedInput x.game input)) x.plan valid bits
      fallback r₁ r₂ transport :=
  prepare (x.inv input) h.initial valid h.position h.slots h.bucket h.rest h.estimates

/-- On the fixed side the prefix-by-prefix timing evidence supplies
the audit field of boundReturn. Keep the same reservation and report. -/
theorem recorded_return (x : Run K β) (rs : List (Chronology.Record Request))
    (p : ReturnData α) (result : Option (NativeChain.Digest × NativeChain.Digest))
    (record : Sequence.Recorded (Physical.model x.base x.catalog)
      (Physical.policy x.catalog x.choose) x.count [] (Chronology.seen rs)
        (Reservation.launches p.attempts))
    (reads : ∀ r ∈ rs, HashRead.Matches (Physical.model x.base x.catalog) r.read)
    (timing : ∀ (pre : List (Chronology.Record Request)) r post, rs = pre ++ r :: post →
      r.starts.filterMap Matches.charge = x.plan (Chronology.seen pre))
    (events : Chronology.events rs = Reservation.observed p.attempts)
    (scope : Reservation.replay quota p.used p.attempts = true)
    (hit : p.ticket ∈ Reservation.returned p.attempts)
    (ok : let y := x.game.finish (Chronology.seen rs)
          ReleaseStream.cpu y.wire p.files y.batch p.history p.ticket.final = some p.report)
    (active : (x.game.finish (Chronology.seen rs)).ctx.active = true)
    (entry : let y := x.game.finish (Chronology.seen rs)
             V33.NativeRoute.readAt y.db (V33.NativeRoute.prior y.ctx) p.files.carrier = some true)
    (pair : result = some p.report.pair) :
    ¬ missing x.game x.plan rs (some p) result :=
  fun bad => bad ⟨p,rfl,record.audit reads timing,events,scope,hit,ok,active,entry,pair⟩

/-- The full conditional result. The physical selector supplies the
fixed request map, its injectivity and the all-table caller invariant.
All certified public evidence is read against the very same games. -/
theorem receipt_140 [DecidableEq L] (valid : NativeChain.Digest → Prop) (width : 32 ≤ bits)
    (cs : Finset C) (live : cs.Nonempty) (run : C → Run K β)
    (logs : C → List (Chronology.Record Request)) (packet : C → Option (ReturnData α))
    (result : C → Option (NativeChain.Digest × NativeChain.Digest))
    (e : Nat) (tag : C → L) (input : L → Data)
    (localData : ∀ c ∈ cs, LocalEvidence (run c) (input (tag c)) valid bits fallback
      r₁ r₂ transport)
    (ps : C → List (Patch e)) (trees : C → Split e (Option (Ticket L))) (d : Nat)
    (ok : ∀ c ∈ cs, Certified (TableMass.stopped (Run.game ∘ run) (Run.plan ∘ run) c)
      (publicAt (model valid) key (Run.game ∘ run) (Run.plan ∘ run) tag c) Reports (trees c))
    (depth : ∀ c ∈ cs, (trees c).depth ≤ d)
    (paid : fits cs.card d (uncovered cs (model valid) key (Run.game ∘ run)
        (Run.plan ∘ run) tag ps trees d)
      (exceptions cs (Run.game ∘ run) (Run.plan ∘ run) logs packet result)
      (r₁ + r₂ + transport)) :
    0 < cs.card ∧ (cs.filter fun c => wrong (model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ cs.card :=
  combined (fallback := fallback) (r₁ := r₁) (r₂ := r₂) (transport := transport)
    valid width cs live (Run.game ∘ run) (Run.plan ∘ run) logs packet result e tag input
    (fun c _ => (run c).injective) (fun c hc => (localData c hc).prepared) ps trees d ok depth paid

end Launch

/-- At 2^145 coins and two u32 words of precision the gap numerator
is already in ledger units. One exception is a nonzero debit of 2^64. -/
theorem one_exception (U base : Nat) :
    fits (2^145) 2 U 1 base ↔ base + U ≤ 11637383071994478591 := by
  rw [fits_iff _ _ _ _ _ (by decide)]
  have unit : ReleaseCertificate.cost 1 (2^145) = 2^64 := by decide +kernel
  have scale : (2:Nat)^145 * den 2 = 2^209 := by unfold den NativeSampler.limit; decide +kernel
  rw [unit,scale,JointBound.limit,Nat.mul_div_cancel _ (by decide : 0 < (2:Nat)^209)]
  unfold publicRoom
  omega

section Archive
open RetainedEpilogue.Unified
open Bridge.Worker (encode)

private def depth : Visible → Read
  | .word _ => .probe
  | _ => .full

private def raw (s : Scenario J K) (f : Table e) : Seen J → Finset (Key e)
  | [] => ∅
  | (j,x) :: h => TableMass.keys (mode s j) (s.req j) f (depth x) ∪ raw s f h

private theorem reads (s : Scenario J K) (f : Table e) (n : Nat) (h : Seen J) :
    raw s f (play s.next (PublicMass.replyAt s f) n h) =
      TableMass.visitsRaw s f n h ∪ raw s f h := by
  induction n generalizing h with
  | zero => rw [play,TableMass.visitsRaw,empty_union]
  | succ n ih =>
    rw [play,TableMass.visitsRaw]
    cases step : s.next h with
    | none => exact (empty_union _).symm
    | some a =>
      obtain ⟨j,k⟩ := a
      have read : depth (PublicMass.replyAt s f j k) = k := by
        unfold PublicMass.replyAt atHash
        cases k <;> cases mode s j <;> rfl
      simp only [ih,raw,read]
      unfold PublicMass.replyAt
      ac_rfl

private theorem log_keys (s : Scenario J K) (f : Table e) :
    touched s f = raw s f (tablePlay e s f) := by
  exact ((reads s f s.fuel []).trans (union_empty _)).symm

private theorem probe_keys [DecidableEq J] (s : Scenario J K) (f : Table e) (h : Seen J)
    (only : ∀ a ∈ h, depth a.2 = .probe) :
    raw s f h = (h.map Prod.fst).toFinset.image
      (fun j => root e (s.req j).1 (s.req j).2) := by
  induction h with
  | nil => simp [raw]
  | cons a h ih =>
    obtain ⟨j,x⟩ := a
    have d : depth x = .probe := only _ List.mem_cons_self
    rw [raw,d,TableMass.keys,ih (fun a ha => only a (List.mem_cons_of_mem _ ha)),
      List.map_cons,List.toFinset_cons,image_insert,singleton_union]

private theorem two (r : Request) (f : Table e) :
    TableMass.keys false r f .full = {root e r.1 r.2,link e (TableMass.batch r f 0)} := by
  have pair : (univ.filter fun i : Fin 6 => false = true ∨ i.val < 2) = {0,1} := by decide +kernel
  rw [TableMass.keys,pair,image_insert,image_singleton]
  rfl

open RecordedChecks (Client probes history k call)
attribute [local irreducible] Statement.hash RecordedChecks.cfg RecordedChecks.sched

private theorem probe_profile :
    (∀ a ∈ probes, depth a.2 = .probe) ∧ (probes.map Prod.fst).toFinset.card = 16 ∧
    k ∈ (probes.map Prod.fst).toFinset := by
  unfold probes RecordedChecks.inputs RecordedChecks.body
  decide +kernel

private theorem repeated_card {X : Type} [DecidableEq X] {u : Finset X}
    {r a : X} (m : r ∈ u) (n : a ∉ u) (len : u.card = 16) :
    (({r,a} : Finset X) ∪ ({r} ∪ u)).card = 17 := by
  have eq : ({r,a} : Finset X) ∪ ({r} ∪ u) = insert a u := by
    ext y
    simp only [mem_union,mem_insert,mem_singleton]
    by_cases h : y = r
    · subst y; simp [m]
    · simp [h]
  rw [eq,card_insert_of_notMem n,len]

/-- Exactly 16 nonce roots and one linked digest on the observed
18-read primary play. The two final reads reuse nonce 15. -/
theorem primary_keys (d : Client K) (e : Nat) :
    (stamp (call d) (pin e Statement.hash)).card = 17 := by
  let f := pin e Statement.hash
  let rootsUsed := (probes.map Prod.fst).toFinset.image
    (fun j => root e ((call d).req j).1 ((call d).req j).2)
  let r := (call d).req k
  let tailKey := link e (TableMass.batch r f 0)
  have inj : Function.Injective (fun j => root e ((call d).req j).1 ((call d).req j).2) := by
    intro a b eq
    exact RecordedChecks.distinct d (Prod.ext (root_eq _ _ _ _ _ |>.mp eq).1
      (root_eq _ _ _ _ _ |>.mp eq).2)
  have size : rootsUsed.card = 16 := (card_image_of_injective _ inj).trans probe_profile.2.1
  have mem : root e r.1 r.2 ∈ rootsUsed :=
    mem_image_of_mem (fun j => root e ((call d).req j).1 ((call d).req j).2) probe_profile.2.2
  have new : tailKey ∉ rootsUsed := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact separate e _ (eq ▸ in_roots e _ _)
  rw [TableMass.stamp_card,log_keys,PublicMass.pin_play,← (RecordedChecks.recorded_call d).2.1]
  have first : depth (RecordedChecks.row.project RecordedChecks.launch).view = .full := rfl
  have modeK : mode (call d) k = false := rfl
  rw [history,raw,first,modeK,two,RecordedChecks.checkedHistory,raw,
    show depth (.word 23029400) = .probe from rfl,TableMass.keys,
    probe_keys _ _ _ probe_profile.1]
  exact repeated_card mem new size

end Archive

section Controls
/-- Retain just the graph used by a play. A later duplicate patch
cannot increase its mass. -/
def patch (s : Scenario J K) (f : Table e) : Patch e := (stamp s f).toList

theorem patch_stamp (s : Scenario J K) (f : Table e) :
    stamp s (TableMass.fill (patch s f)) = stamp s f := by
  apply (TableMass.stamp_iff _ _ _).mpr
  intro j hj
  have mem : (j,f j) ∈ patch s f := mem_toList.mpr (mem_image_of_mem (fun a => (a,f a)) hj)
  unfold TableMass.fill
  cases eq : (patch s f).lookup j with
  | none =>
    have bad := List.lookup_eq_none_iff.mp eq (j,f j) mem
    simp at bad
  | some b =>
    obtain ⟨xs,ys,all,_⟩ := List.lookup_eq_some_iff.mp eq
    have found : (j,b) ∈ patch s f := all.symm ▸ List.mem_append_right xs List.mem_cons_self
    obtain ⟨a,_,pair⟩ := mem_image.mp (mem_toList.mp found)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    rfl

private theorem volume_lock (s : Scenario J K) (f : Table e) (d : Nat) :
    (lock (stamp s f)).volume d = den (d - (stamp s f).card * 8) := by
  have unit : ∀ i ∈ (lock (stamp s f)).cells, ((lock (stamp s f)).band i).size = 1 := by
    intro i hi
    simp only [lock,domain,mem_product,mem_univ,and_true] at hi
    simp only [lock,domain,ite_eq_left hi,PublicMass.Band.size,locked_value s f i hi]
    rw [min_eq_left (PublicMass.read f i).isLt]
    omega
  rw [Box.volume,prod_eq_one unit,Nat.one_mul,locked_size]

/-- Once the graph of a returned ticket is among the witnesses, the
combined test retains at least its whole cylinder, even if the split
reports only part of it. No condition on other selected witnesses. -/
theorem mass_floor [DecidableEq A] (s : Scenario J K) (out : Seen J → Option A)
    (ps : List (Patch e)) (t : Split e (Option A)) (a : Option A) (f : Table e) (d : Nat)
    (ok : Certified s out Reports t) (value : out (tablePlay e s f) = a)
    (included : patch s f ∈ ps) (room : (stamp s f).card * 8 + t.depth ≤ d) :
    den (d - (stamp s f).card * 8) ≤ mass s out ps t a d := by
  have rep := (congrArg out (TableMass.play_stable _ _ _ (patch_stamp s f))).trans value
  have mem : stamp s f ∈ bins s out ps a :=
    mem_image.mpr ⟨patch s f,mem_filter.mpr ⟨List.mem_toFinset.mpr included,rep⟩,patch_stamp _ _⟩
  have piece := single_le_sum (f := supplement t d) (fun u _ => Nat.zero_le _) mem
  refine le_trans ?_ (Nat.add_le_add_left piece _)
  have one : 0 < Fintype.card (Table e) := Fintype.card_pos_iff.mpr ⟨f⟩
  apply (Nat.mul_le_mul_right_iff one).mp
  rw [← volume_lock,Box.volume_eq _ _ (by rw [locked_size]; omega),locked_rows,
    Nat.add_mul,Split.count_eq t a d (by omega),supplement_exact s t d f room,← Nat.add_mul]
  refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (card_union_le _ _))
  intro g hg
  by_cases miss : t.eval g = none
  · exact mem_union_right _ (mem_filter.mpr ⟨hg,miss⟩)
  · have same := (mem_filter.mp hg).2
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(ok.table g miss).trans
      ((congrArg out (TableMass.play_stable _ _ _ same)).trans value)⟩)

theorem patch_mass [DecidableEq A] (s : Scenario J K) (out : Seen J → Option A)
    (t : Split e (Option A)) (a : Option A) (f : Table e) (d : Nat)
    (value : out (tablePlay e s f) = a)
    (skipped : ∀ g ∈ cylinder s (stamp s f), t.eval g = none)
    (room : (stamp s f).card * 8 + t.depth ≤ d) :
    mass s out [patch s f,patch s f] t a d = t.count a d + den (d - (stamp s f).card * 8) := by
  have rep := (congrArg out (TableMass.play_stable _ _ _ (patch_stamp s f))).trans value
  have eq : bins s out [patch s f,patch s f] a = {stamp s f} := by
    simp [bins]
    rw [filter_true_of_mem (fun p hp => (mem_singleton.mp hp).symm ▸ rep),
      image_singleton,patch_stamp]
  rw [mass,eq,sum_singleton]
  congr 1
  have one : 0 < Fintype.card (Table e) := Fintype.card_pos_iff.mpr ⟨f⟩
  apply Nat.eq_of_mul_eq_mul_right one
  rw [supplement_exact s t d f room,filter_true_of_mem skipped,← locked_rows,
    ← Box.volume_eq _ _ (by rw [locked_size]; omega)]
  rw [volume_lock]

open RetainedEpilogue.Unified
open Bridge.Worker (encode)
open Bridge.Worker.Events
open RecordedChecks (Client probes history k call cfg sched)
attribute [local irreducible] Statement.hash

/-- At nonce zero the recorded order would schedule another worker
turn after an immediate win. This prefix stops without a full read.
Only a passed work probe is being classified. -/
private theorem early (d : Client K) (w : Nat) (hit : w < 2^27) :
    (call d).next [(encode 0,.word w)] = none := by
  have pass : cfg.pass w = true := by
    change decide (w ≤ (2^32 - 1) >>> 5) = true
    rw [decide_eq_true_eq]
    exact Nat.le_trans (Nat.le_sub_one_of_lt hit) (by decide)
  have beginEq : boundary cfg sched [] = some (initial cfg) := by
    rw [boundary,settle,show quiet cfg sched (initial cfg) = none from rfl]
  have turn : quiet cfg sched (issue cfg (initial cfg) 0 0 w) = some (PublicMass.Serial.win w) := by
    change (localStep cfg none 0 1 (.busy 1 w)).bind _ = _
    simp only [localStep,pass,ite_true]
    rfl
  change Worker.Events.next cfg sched [(encode 0,.word w)] = none
  rw [Worker.Events.next,boundary,beginEq]
  have stop : settle cfg sched (issue cfg (initial cfg) 0 0 w) = PublicMass.Serial.win w := by
    rw [settle,turn]
    change settle cfg sched (PublicMass.Serial.win w) = _
    rw [settle,show quiet cfg sched (PublicMass.Serial.win w) = none from rfl]
  change request cfg (demand cfg sched (settle cfg sched (issue cfg (initial cfg) 0 0 w))) = _
  rw [stop]
  rfl

def passedProbe (h : Seen Worker.Key) : Option Bool :=
  if h.any (fun a => match a.2 with
    | .word w => decide (w < 2^27)
    | _ => false) then some true else none

def firstCell (e : Nat) : Cell e := (root e RecordedChecks.pool.seed (encode 0),0)

def firstTree (e : Nat) : Split e (Option Bool) :=
  .test (firstCell e) (2^27) (.leaf (some true)) (.leaf none)

theorem primary_branch (d : Client K) (e : Nat) :
    Certified (call d) passedProbe Reports (firstTree e) := by
  unfold Certified
  rw [show (call d).fuel = cfg.fuel + 1 by rfl]
  refine .branch (.step (encode 0) .probe (fun _ _ => RecordedChecks.first_request.1) ?_)
    (.omitBranch (fun _ h => (h rfl).elim))
  have word (f : Table e) : PublicMass.replyAt (call d) f (encode 0) .probe =
      .word (PublicMass.read f (firstCell e)).val := by
    change Visible.word (stream (tableHash f) RecordedChecks.pool.seed (encode 0) 0 0).val = _
    rw [(lookup_prefix _ _ _).1]
    rfl
  have pass (f : Table e) (h : ((Box.start e).cut (firstCell e) (2^27) true).Holds f) :
      (PublicMass.read f (firstCell e)).val < 2^27 :=
    of_decide_eq_true (((Box.start e).split _ _ _ f).mp h).2
  refine .stop (fun f h => .inr ?_) ?_
  · rw [word]
    exact early d _ (pass f h)
  · intro f h _
    rw [word]
    simp [passedProbe]
    exact pass f h

/-- The sparse witness is the actual 16-probe play, whose first
word failed. Its entire cylinder lies in the unreported branch. -/
theorem first_word (e : Nat) :
    (PublicMass.read (pin e Statement.hash) (firstCell e)).val = 2181590025 := by
  unfold PublicMass.read firstCell
  dsimp only
  rw [pin,root,recover]
  set_option maxHeartbeats 3500000 in
    unfold Statement.hash
    decide +kernel

theorem primary_skipped (d : Client K) (e : Nat) (g : Table e)
    (mem : g ∈ cylinder (call d) (stamp (call d) (pin e Statement.hash))) :
    (firstTree e).eval g = none := by
  have used : (firstCell e).1 ∈ touched (call d) (pin e Statement.hash) := by
    rw [touched,show (call d).fuel = cfg.fuel + 1 by rfl,TableMass.visitsRaw,
      show (call d).next [] = some (encode 0,.probe) from RecordedChecks.first_request.1]
    exact mem_union_left _ (mem_singleton_self _)
  have same := (TableMass.cylinder_iff _ _ _).mp mem _ used
  have word : PublicMass.read g (firstCell e) = PublicMass.read (pin e Statement.hash)
      (firstCell e) := congrFun same _
  rw [firstTree,Split.eval,word,first_word,ite_eq_right (by decide : ¬2181590025 < 2^27)]
  rfl

/-- Conditional public credit for the actual client. If this exact
stopped history yields a tagged ticket, a single recorded patch ensures
a floor of 2^(-4352) for that ticket under any certified split with
enough precision. This does not assert a return on the archive. -/
theorem primary_ticket [DecidableEq L] (c : Client K) (v : Release) (tag : L)
    (ps : List (Patch e)) (t : Split e (Option (Ticket L))) (d : Nat) (ticket : Ticket L) :
    let s := gated quota RecordedChecks.plan (call c)
    let out := publicAt v key (fun _ : Unit => call c) (fun _ => RecordedChecks.plan)
      (fun _ => tag) ()
    Certified s out Reports t → out history = some ticket →
    patch s (pin e Statement.hash) ∈ ps → 136 + t.depth ≤ d →
    den (d - 136) ≤ mass s out ps t (some ticket) d ∧
    mass s out ps t (some ticket) d * Fintype.card (Table e) ≤
      (univ.filter fun f => out (tablePlay e s f) = some ticket).card * den d := by
  intro s out ok value included room
  have hit : out (tablePlay e s (pin e Statement.hash)) = some ticket := by
    rw [PublicMass.pin_play]
    have eq : fixed s = history := by
      rw [show s = call c from RecordedChecks.gate c]
      exact (RecordedChecks.recorded_call c).2.1.symm
    exact (congrArg out eq).trans value
  have size : (stamp s (pin e Statement.hash)).card * 8 = 136 := by
    rw [show s = call c from RecordedChecks.gate c,primary_keys]
  refine ⟨?_,mass_le s out ps t _ d ok (by omega) (by simp)⟩
  rw [← size] at room ⊢
  exact mass_floor s out ps t _ _ d ok hit included room

theorem split_price (e : Nat) :
    (firstTree e).count (some true) 137 = 2^27 * den 136 := by
  simp [firstTree,Split.count,Split.tally,Box.volume,Box.start,Box.cut,PublicMass.Band.size,
    PublicMass.Band.keep,PublicMass.Band.all,NativeSampler.limit]

/-- Demonstrate both sources of credit simultaneously. Two copies of
the observed witness add exactly one 17-digest cylinder, on top of the
1/32 first-pass branch. This label counts passed work, including an
early stop. It is not a statement about a public ticket. -/
theorem primary_mixed (d : Client K) (e : Nat) :
    let s := gated quota RecordedChecks.plan (call d)
    let p := patch s (pin e Statement.hash)
    mass s passedProbe [p,p] (firstTree e) (some true) 137 =
        2^27 * den 136 + den 1 ∧
      (2^27 * den 136 + den 1) * Fintype.card (Table e) ≤
        (univ.filter fun f => passedProbe (tablePlay e s f) = some true).card * den 137 := by
  rw [RecordedChecks.gate]
  intro s p
  have fixed_pass : passedProbe history = some true := by decide +kernel
  have hit : passedProbe (tablePlay e s (pin e Statement.hash)) = some true := by
    rw [PublicMass.pin_play,← (RecordedChecks.recorded_call d).2.1]
    exact fixed_pass
  have a := primary_keys d e
  have ok : (stamp s (pin e Statement.hash)).card * 8 + (firstTree e).depth ≤ 137 := by
    change (stamp (call d) _).card * 8 + _ ≤ _
    rw [a]
    change 17 * 8 + 1 ≤ 137
    decide +kernel
  have eq := patch_mass s passedProbe (firstTree e) (some true) (pin e Statement.hash) 137
    hit (primary_skipped d e) ok
  change (stamp s (pin e Statement.hash)).card = 17 at a
  rw [split_price,a] at eq
  refine ⟨eq,?_⟩
  rw [← show mass s passedProbe [p,p] (firstTree e) (some true) 137 =
    2^27 * den 136 + den 1 from eq]
  exact mass_le s passedProbe [p,p] _ _ _ (primary_branch d e) (show 1 ≤ 137 by decide) (by decide)

/-- Full denominator after cancellation of powers of two. A sparse
witness does not by itself justify the full public matching allowance. -/
theorem primary_fraction :
    (2^27 * den 136 + den 1) * 2^4352 = (2^4347 + 1) * den 137 ∧
    charge 1 137 (den 137 - (2^27 * den 136 + den 1)) = 31 * 2^204 ∧
    publicRoom < 31 * 2^204 := by
  unfold charge ReleaseCertificate.cost den NativeSampler.limit publicRoom
  decide +kernel

theorem precision (N d U E base : Nat) (live : 0 < N) (small : N * den d ≤ 2^144)
    (ok : fits N d U E base) : U = 0 ∧ E = 0 := by
  have pos : 0 < den d := Nat.pow_pos (by unfold NativeSampler.limit; decide)
  have cap : N ≤ 2^144 := (Nat.le_mul_of_pos_right _ pos).trans small
  have first := (fits_iff _ _ _ _ _ live).mp ok
  have zero : JointBound.limit N E base (N * den d) = 0 :=
    ResidualPrices.small_population small _
  rw [zero] at first
  exact ⟨Nat.eq_zero_of_le_zero first.2,
    Nat.eq_zero_of_le_zero (ok.2.trans_eq (ResidualPrices.small_population cap _))⟩

theorem five_words (U : Nat) :
    fits 1 5 U 0 0 ↔ U ≤ 53440 := by
  rw [fits_iff _ _ _ _ _ (by decide)]
  have eq : JointBound.limit 1 0 0 (1 * den 5) = 53440 := by
    unfold JointBound.limit den NativeSampler.limit ReleaseCertificate.cost
    decide +kernel
  rw [eq,and_iff_right (by decide +kernel)]

end Controls


section Reader
open VerifierReads (Entry Extra)
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
attribute [local irreducible] Blake.hashes Gkr.draw

private theorem range_length {T : Type} (f : Nat → List T) (n k : Nat)
    (size : ∀ i < n, (f i).length = k) :
    ((List.range n).flatMap f).length = n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,
      ih (fun i hi => size i (Nat.lt_succ_of_lt hi))]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,size n (Nat.lt_succ_self _),
      Nat.succ_mul]

private theorem raw_length (n : Nat) (ws : Words) (size : ws.length = 8*n) :
    (VerifierReads.raw n ws).length = n * 11 := by
  apply range_length
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_take,
    List.length_drop,size]
  omega

private theorem next_length (ws : Words) (size : ws.length = 48) :
    (VerifierReads.nextWords ws).length = 43 * 10 := by
  apply range_length
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_take,
    List.length_drop,size]
  omega

private theorem extras (xs : List Extra) :
    (xs.flatMap Extra.words).length = (xs.map Extra.count).sum * 11 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,Extra.words,raw_length _ _ (Whir.drawn ..),
      List.map_cons,List.sum_cons,Nat.add_mul]

private theorem entries (xs : List Entry) :
    (xs.flatMap (fun x => x.words false)).length =
      xs.length * 20 + (xs.flatMap Entry.chunks).sum * 11 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have len : (x.words false).length = 20 + x.chunks.sum * 11 := by
      simp only [Entry.words,Entry.body,Bool.false_eq_true,↓reduceIte,List.length_append,
        List.length_cons,(FinalizeRead.size x.row).1,extras,Entry.chunks,List.sum_cons,
        Entry.padded,raw_length _ _ (Whir.drawn ..)]
      omega
    rw [List.flatMap_cons,List.length_append,ih,len,List.length_cons,List.flatMap_cons,
      List.sum_append]
    omega

private theorem le_size (ws : Words) : (NC4.Sparse.bytesOf ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ NC4.Sparse.bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- Recover the number of raw transcript blocks from the audited wire
length. The final iterator retains its unused padding. Neither a raw
block nor an iterator read is another search opportunity. -/
theorem reader_totals {xs : List Entry} {last : Entry} {bs : List NC4.Sparse.Byte}
    (audit : VerifierReads.audit xs last bs = true) (size : bs.length = 17676) :
    (xs ++ [last]).length = 68 ∧ (xs.flatMap Entry.chunks).sum = 239 ∧
    (VerifierReads.nextWords last.padded).length = 43 * 10 ∧
    (xs ++ [last]).map Entry.bits =
      (5 :: Widths.ff09 .unified_reduced_machine) ++
      (3 :: Widths.ff09 .blake2_with_extended_control) ++ [19] := by
  obtain ⟨n,widths,six,_,_,_⟩ := VerifierReads.accounted audit
  have padded : last.padded.length = 48 := by rw [Entry.padded,Whir.drawn,six]
  have next := next_length _ padded
  have mem : (last.body true).length = 20 + 43 * 10 := by
    simp only [Entry.body,ite_true,List.length_cons,List.length_append,
      (FinalizeRead.size last.row).1,next]
  rw [VerifierReads.complete audit,le_size,List.length_append,entries,mem,n] at size
  exact ⟨by rw [List.length_append,n]; rfl,by omega,next,widths⟩

/-- Actual work widths, including the two lookup roots and memory.
The locally supported GKR and WHIR positions are Unified only. -/
theorem width_counts :
    (List.range 20).map (fun w => VerifierReads.schedule.count w) =
      [0,0,0,2,2,1,3,2,0,2,3,0,0,4,4,12,4,14,12,3] ∧
    (Widths.ff09 .unified_reduced_machine).length = 33 ∧
    (Widths.ff09 .blake2_with_extended_control).length = 32 ∧
    VerifierReads.schedule.length = 68 := by decide +kernel

/-- Threshold for a mixed terminal pair in the original plan. U is the
unmatched public numerator over N * den d. M counts ideal vector tables.
No exchange is made between those two populations. -/
theorem mixed_iff (z : Counts) (M N d U E base : Nat) (live : 0 < N) :
    z.fits M 1 ∧ fits N d U E base ↔
      z.total * 2^209 ≤ 4642936884630130370 * M ∧
      base + ReleaseCertificate.cost E N ≤ publicRoom ∧
      U ≤ JointBound.limit N E base (N * den d) := by
  rw [Counts.fits,mixed.2.2.2.2.1,Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),
    fits_iff _ _ _ _ _ live]

end Reader


section PrimaryRun
open RecordedChecks (Client history cfg sched)

/-- Feed the serial event scheduler to the same policy interface as the
multi-launch ledger. This client only covers the one measured lookup. -/
def primaryPolicy : Sequence.Policy Worker.Key
  | [] => some (.search cfg sched)
  | _ => none

theorem primary_bound (d : Client K) :
    Sequence.Bound (RecordedChecks.base d) workers primaryPolicy := by
  intro pre stage h
  cases pre with
  | nil =>
    rw [primaryPolicy,Option.some.injEq] at h
    subst stage
    exact RecordedChecks.bound d
  | cons => simp [primaryPolicy] at h

theorem primary_joined : Sequence.Joined primaryPolicy 1 [] := by
  rw [Sequence.Joined,primaryPolicy]
  refine ⟨fun h => ?_,fun _ => trivial⟩
  change Worker.Events.next cfg sched [] = none at h
  rw [RecordedChecks.first_request.1] at h
  contradiction

theorem primary_sequence (d : Client K) :
    let t := Sequence.scenario (RecordedChecks.base d) primaryPolicy 1
    complete t history ∧ history = fixed t ∧
      Sequence.inventory (Sequence.chain primaryPolicy 1 []) history = [.lookup] := by
  intro t
  have inv : Sequence.inventory (Sequence.launch cfg sched) history = [.lookup] := by
    have perm := Sequence.chronological_perm RecordedChecks.plan history
    rw [RecordedChecks.count_reads.2.2.2,List.perm_singleton] at perm
    change Sequence.chronological RecordedChecks.plan history ++ [] = _
    rw [List.append_nil,perm]
  have recd : Sequence.Recorded (RecordedChecks.base d) primaryPolicy 1 [] history [.lookup] := by
    have h := Sequence.Recorded.step (s := RecordedChecks.base d) (choose := primaryPolicy)
      (pre := []) (d := .search cfg sched) (n := 0) (u := history) (v := []) (starts := []) rfl
      (Sequence.recorded_job (RecordedChecks.recorded_call d).1) (.done _)
    simpa only [List.nil_append,List.append_nil,Sequence.Stage.part,inv] using h
  exact ⟨recd.compose.1,full_play t history recd.compose.1,recd.compose.2⟩

/-- All-table invariant for the gated one-launch control, independent
of the observed branch. -/
def primaryInvariant (d : Client K) (input : Data) : Adaptive.Invariant
    (gated quota (Sequence.plan primaryPolicy 1) (GuestInput.fixedInput
      (Sequence.scenario (RecordedChecks.base d) primaryPolicy 1) input))
    workers (Sequence.plan primaryPolicy 1) (fun _ => []) :=
  Sequence.releaseInvariant (primary_bound d) 1 primary_joined input

end PrimaryRun

#print axioms coordinate
#print axioms lock
#print axioms locked_value
#print axioms locked_iff
#print axioms locked_size
#print axioms supplement
#print axioms mass
#print axioms locked_rows
#print axioms supplement_exact
#print axioms mass_le
#print axioms gap
#print axioms no_patches
#print axioms uncovered
#print axioms gap_bound
#print axioms publicRoom
#print axioms charge
#print axioms fits
#print axioms fits_iff
#print axioms public_iff
#print axioms estimate_iff
#print axioms combined
#print axioms Positions
#print axioms Positions.schedule
#print axioms Positions.sup
#print axioms Positions.book
#print axioms reserved
#print axioms available
#print axioms remaining
#print axioms positions_room
#print axioms reserved_linear
#print axioms scheduled
#print axioms mixed
#print axioms mixed_debits
#print axioms full_ledger
#print axioms Bucket
#print axioms Counts
#print axioms Counts.total
#print axioms Counts.fits
#print axioms other_iff
#print axioms mixed_split
#print axioms classify
#print axioms classified
#print axioms residual
#print axioms residual_iff
#print axioms prepare
#print axioms Run
#print axioms Run.game
#print axioms Run.plan
#print axioms Run.injective
#print axioms Run.inv
#print axioms LocalEvidence
#print axioms LocalEvidence.prepared
#print axioms recorded_return
#print axioms receipt_140
#print axioms one_exception
#print axioms primary_keys
#print axioms patch
#print axioms patch_stamp
#print axioms mass_floor
#print axioms patch_mass
#print axioms passedProbe
#print axioms firstCell
#print axioms firstTree
#print axioms primary_branch
#print axioms first_word
#print axioms primary_skipped
#print axioms primary_ticket
#print axioms split_price
#print axioms primary_mixed
#print axioms primary_fraction
#print axioms precision
#print axioms five_words
#print axioms reader_totals
#print axioms width_counts
#print axioms mixed_iff
#print axioms primaryPolicy
#print axioms primary_bound
#print axioms primary_joined
#print axioms primary_sequence
#print axioms primaryInvariant
end
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.MeasuredBudget
