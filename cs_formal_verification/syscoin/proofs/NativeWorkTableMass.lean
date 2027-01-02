import NativeWorkOptimalSwitch
import NativeWorkTraceCover

/-!
SYSCOIN. Lower bounds from sparse observations of the original word-list
table. Each stopped play records the graph of its actual raw reads. Equal
graphs give one cylinder, even for different sample patches. Unequal graphs
of the same caller give disjoint cylinders. No completeness is required.

Count on the full population, then cancel the unused table coordinates
by exact multiplication. All external coins, stops and rejects stay in the
denominator. The public comparison never tests the wrong-receipt predicate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TableMass
open Finset WorkView DecisionTransfer
open NativeSampler.DrawLayout NativeSampler.DrawLayout.Paired
open NativeSampler.Memory (Batch)
attribute [local irreducible] Fintype.card NativeSampler.limit NativeMemoryTrials.space

variable {e : Nat} {J K A : Type}

section ReadKeys

def batch (r : Request) (f : Table e) : Batch :=
  fun i => stream (tableHash f) r.1 r.2 i.val

/-- The probe never follows a link. The full stream uses positions
0 and 1 for lookup or all six positions for memory. -/
def keys (m : Bool) (r : Request) (f : Table e) : Read → Finset (Key e)
  | .probe => {root e r.1 r.2}
  | .full => (univ.filter fun i : Fin 6 => m = true ∨ i.val < 2).image
      (address e r (batch r f))

private theorem raw (r : Request) (f : Table e) (i : Fin 6) :
    f (address e r (batch r f) i) = batch r f i := by
  cases i using Fin.cases with
  | zero => exact (lookup_prefix f r.1 r.2).1.symm
  | succ i =>
    simp only [address,Fin.cases_succ,batch,Fin.val_castSucc,Fin.val_succ]
    rw [(recurrence _ _ _ _).2,tableHash,dite_eq_left (by simp)]
    rfl

private theorem earlier {m : Bool} {i : Fin 5} (h : used m i.succ) :
    used m i.castSucc :=
  h.imp_right fun p => Nat.lt_of_succ_lt p

theorem read_stable (m : Bool) (r : Request) (f g : Table e) (k : Read)
    (agree : ∀ a ∈ keys m r f k, g a = f a) :
    keys m r g k = keys m r f k ∧
    active m k (stream (tableHash g) r.1 r.2) = active m k (stream (tableHash f) r.1 r.2) := by
  cases k with
  | probe =>
    refine ⟨rfl,?_⟩
    change Visible.word (stream (tableHash g) r.1 r.2 0 0).val =
      Visible.word (stream (tableHash f) r.1 r.2 0 0).val
    rw [(lookup_prefix g r.1 r.2).1,(lookup_prefix f r.1 r.2).1,agree _ (by simp [keys])]
  | full =>
    have eq (i : Fin 6) (hi : used m i) : batch r g i = batch r f i := by
      apply follows_stream m r g (batch r f) _ i hi
      intro j hj
      exact (agree _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)).trans (raw r f j)
    constructor
    · simp only [keys]
      apply image_congr
      intro i hi
      have use : used m i := (mem_filter.mp hi).2
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [address,Fin.cases_succ,eq _ (earlier use)]
    · cases m with
      | false =>
        have a := eq 0 (Or.inr (by decide))
        have b := eq 1 (Or.inr (by decide))
        simp only [batch,Fin.val_zero,Fin.val_one] at a b
        simp only [active,work,lookup_words,a,b]
      | true =>
        have same : batch r g = batch r f := funext fun i => eq i (Or.inl rfl)
        exact congrArg (fun b => Visible.memory (NativeSampler.Memory.view b).1) same

end ReadKeys

section Paths
variable (s : Scenario J K)

/-- Reuse the same table for every step, including retries. The union
identifies aliases of any origin without assuming request injectivity. -/
def visitsRaw (f : Table e) : Nat → Seen J → Finset (Key e)
  | 0, _ => ∅
  | n+1, h =>
    match s.next h with
    | none => ∅
    | some (j,k) => keys (mode s j) (s.req j) f k ∪
        visitsRaw f n ((j,atHash s.req (mode s) (tableHash f) j k) :: h)

def touched (f : Table e) := visitsRaw s f s.fuel []

theorem stable (f g : Table e) (n : Nat) (h : Seen J)
    (agree : ∀ a ∈ visitsRaw s f n h, g a = f a) :
    visitsRaw s g n h = visitsRaw s f n h ∧
    play s.next (atHash s.req (mode s) (tableHash g)) n h =
      play s.next (atHash s.req (mode s) (tableHash f)) n h := by
  induction n generalizing h with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases step : s.next h with
    | none => simp only [visitsRaw,play,step,and_self]
    | some p =>
      obtain ⟨j,k⟩ := p
      simp only [visitsRaw,play,step] at agree ⊢
      obtain ⟨ks,vis⟩ := read_stable (mode s j) (s.req j) f g k
        (fun a ha => agree a (mem_union_left _ ha))
      have read : atHash s.req (mode s) (tableHash g) j k =
          atHash s.req (mode s) (tableHash f) j k := vis
      obtain ⟨tail,run⟩ := ih ((j,atHash s.req (mode s) (tableHash f) j k) :: h)
        (fun a ha => agree a (mem_union_right _ ha))
      rw [read,ks,tail,run]
      exact ⟨rfl,rfl⟩

abbrev Stamp (e : Nat) := Finset (Key e × Digest)

def stamp (f : Table e) : Stamp e := (touched s f).image fun a => (a,f a)

theorem stamp_card (f : Table e) : (stamp s f).card = (touched s f).card :=
  card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)

theorem stamp_iff (f g : Table e) :
    stamp s g = stamp s f ↔ ∀ a ∈ touched s f, g a = f a := by
  constructor
  · intro eq a ha
    have h : (a,f a) ∈ stamp s g := eq.symm ▸ mem_image_of_mem (fun k => (k,f k)) ha
    obtain ⟨b,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,hb⟩ := Prod.mk.inj he
    exact hb
  · intro agree
    have same : touched s g = touched s f := (stable s f g s.fuel [] agree).1
    rw [stamp,stamp,same]
    exact image_congr fun a ha => Prod.ext rfl (agree a ha)

theorem play_stable (f g : Table e) (same : stamp s g = stamp s f) :
    tablePlay e s g = tablePlay e s f :=
  (stable s f g s.fuel [] ((stamp_iff s f g).mp same)).2

end Paths

/-- A sparse table representative. First binding wins. The fallback
defines an ordinary table value, so a missing read is still charged
if visited. Patches need no consistency or coverage certificate. -/
abbrev Patch (e : Nat) := List (Key e × Digest)

def fill (p : Patch e) : Table e := fun a =>
  (p.lookup a).getD (fun _ => ⟨0,by unfold NativeSampler.limit; decide⟩)

def scale (d : Nat) := (2^256 : Nat)^d

/-- In units of 1 / scale d. Ignore any deeper witnesses instead of
rounding their weights up. Use the largest observed size for exact credit. -/
def credit (d n : Nat) := if n ≤ d then scale (d-n) else 0

section Cylinders
variable (s : Scenario J K) (out : Seen J → A) (ps : List (Patch e))

/-- Only finite graph equality is tested. Distinct completions of
the same observation never earn a second copy of its mass. -/
def bins [DecidableEq A] (a : A) : Finset (Stamp e) :=
  (ps.toFinset.filter fun p => out (tablePlay e s (fill p)) = a).image
    (fun p => stamp s (fill p))

def units [DecidableEq A] (a : A) (d : Nat) :=
  ∑ u ∈ bins s out ps a, credit d u.card

noncomputable section
open scoped Classical

def cylinder (u : Stamp e) := univ.filter fun g : Table e => stamp s g = u

theorem cylinder_iff (f g : Table e) :
    g ∈ cylinder s (stamp s f) ↔ ∀ a ∈ touched s f, g a = f a := by
  simp only [cylinder,mem_filter,mem_univ,true_and,stamp_iff]

theorem cylinder_card (f : Table e) :
    (cylinder s (stamp s f)).card = scale (Fintype.card (Key e) - (stamp s f).card) := by
  have eq : cylinder s (stamp s f) = univ.filter fun g => ∀ a ∈ touched s f, g a = f a := by
    ext g
    rw [cylinder_iff,mem_filter]
    simp only [mem_univ,true_and]
  rw [eq,← Fintype.card_subtype,
    Fintype.card_congr (WorkStops.CPU.Bridge.completions f (touched s f)),
    Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_coe (touched s f),
    digest_size,stamp_card]
  rfl

theorem disjoint (u v : Stamp e) (ne : u ≠ v) : Disjoint (cylinder s u) (cylinder s v) := by
  apply disjoint_left.mpr
  intro g hu hv
  exact ne (((mem_filter.mp hu).2).symm.trans (mem_filter.mp hv).2)

theorem tables (e : Nat) : Fintype.card (Table e) = scale (Fintype.card (Key e)) := by
  rw [Fintype.card_fun,digest_size]
  rfl

private theorem scale_add (d n : Nat) : scale (d+n) = scale d * scale n :=
  Nat.pow_add _ _ _

theorem credit_exact (f : Table e) (d : Nat) (le : (stamp s f).card ≤ d) :
    credit d (stamp s f).card * Fintype.card (Table e) =
      (cylinder s (stamp s f)).card * scale d := by
  have small : (stamp s f).card ≤ Fintype.card (Key e) := by
    rw [stamp_card]
    exact card_le_univ _
  rw [credit,ite_eq_left le,cylinder_card,tables,← scale_add,← scale_add]
  congr 1
  omega

variable [DecidableEq A] (a : A)

private theorem represented {u : Stamp e} (hu : u ∈ bins s out ps a) :
    ∃ f : Table e, stamp s f = u ∧ out (tablePlay e s f) = a := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp hu
  exact ⟨fill p,eq,(mem_filter.mp hp).2⟩

/-- Exact size of the union for one outcome, with no condition
on the sample list. Disjointness follows from determinism. -/
theorem union_card :
    ((bins s out ps a).biUnion (cylinder s)).card =
      ∑ u ∈ bins s out ps a, scale (Fintype.card (Key e) - u.card) := by
  rw [card_biUnion (fun u _ v _ ne => disjoint s u v ne)]
  apply sum_congr rfl
  intro u hu
  obtain ⟨f,rfl,_⟩ := represented s out ps a hu
  exact cylinder_card s f

theorem mass_le :
    (∑ u ∈ bins s out ps a, scale (Fintype.card (Key e) - u.card)) ≤
      (univ.filter fun f => out (tablePlay e s f) = a).card := by
  rw [← union_card]
  apply card_le_card
  intro g hg
  obtain ⟨u,hu,hg⟩ := mem_biUnion.mp hg
  obtain ⟨f,rfl,value⟩ := represented s out ps a hu
  exact mem_filter.mpr ⟨mem_univ _,(congrArg out
    (play_stable s f g (mem_filter.mp hg).2)).trans value⟩

theorem units_le (d : Nat) :
    units s out ps a d * Fintype.card (Table e) ≤
      (univ.filter fun f => out (tablePlay e s f) = a).card * scale d := by
  apply le_trans _ (Nat.mul_le_mul_right _ (mass_le s out ps a))
  rw [units,sum_mul,sum_mul]
  apply sum_le_sum
  intro u hu
  obtain ⟨f,rfl,_⟩ := represented s out ps a hu
  by_cases le : (stamp s f).card ≤ d
  · rw [credit_exact s f d le,cylinder_card]
  · rw [credit,ite_eq_right le,zero_mul]
    exact Nat.zero_le _

end
end Cylinders

section Accounting

variable {C : Type} [DecidableEq A] (coins : Finset C)
    (s : C → Scenario J K) (ps : C → List (Patch e))

/-- Pool all witnesses of the same ticket across external coin
occurrences before taking a positive part. -/
def lower (out : C → Seen J → Option A) (d : Nat) (a : Option A) :=
  ∑ c ∈ coins, units (s c) (out c) (ps c) a d

def upper (x : C → Option A) (out : C → Seen J → Option A) (d : Nat) :=
  ∑ a ∈ (coins.image x).erase none,
    ((coins.filter fun c => x c = a).card * scale d - lower coins s ps out d a)

/-- Executable for supplied callers and ticket readers. Never enumerate
all raw keys or tables. Missing mass earns no credit. -/
def check (x : C → Option A) (out : C → Seen J → Option A) (d E base : Nat) : Bool :=
  decide (base + ReleaseCertificate.cost E coins.card ≤ 30084127145704030207 ∧
    upper coins s ps x out d ≤ JointBound.limit coins.card E base (coins.card * scale d))

/-- To run the test with a partial reader, confirm only the non-rejected
reports on the patches used. The fixed reader is checked on all coins.
The conclusion uses the actual readers, which may be noncomputable. -/
theorem check_of_local {x x' : C → Option A} {out out' : C → Seen J → Option A}
    (fixedOK : ∀ c ∈ coins, x c = x' c)
    (reported : ∀ c ∈ coins, ∀ p ∈ ps c,
      let h := tablePlay e (s c) (fill p)
      out c h ≠ none → out c h = out' c h)
    (d E base : Nat) (paid : check coins s ps x out d E base = true) :
    check coins s ps x' out' d E base = true := by
  rw [check,decide_eq_true_eq] at paid ⊢
  refine ⟨paid.1,le_trans ?_ paid.2⟩
  have eq : coins.image x' = coins.image x := image_congr fun c hc => (fixedOK c hc).symm
  rw [upper,upper,eq]
  apply sum_le_sum
  intro a ha
  have same : (coins.filter fun c => x' c = a) = coins.filter fun c => x c = a :=
    filter_congr fun c hc => by rw [fixedOK c hc]
  rw [same]
  apply Nat.sub_le_sub_left
  apply sum_le_sum
  intro c hc
  apply sum_le_sum_of_subset
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨mem,value⟩ := mem_filter.mp hp
  have ok := reported c hc p (List.mem_toFinset.mp mem)
    (fun no => (mem_erase.mp ha).1 (value.symm.trans no))
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem,ok.symm.trans value⟩,rfl⟩

end Accounting

open Integrated (quota)
open SwitchCoupling (fixedTicket tableTicket)
open OptimalSwitch (fixedAt publicAt)
open NativeReceiptBudget (Release)

variable {C L : Type}

def stopped (game : C → Scenario J K) (plans : C → Plan J) (c : C) :=
  gated quota (plans c) (game c)

noncomputable section
open scoped Classical
attribute [local irreducible] ReleaseReadback.model

section Public
variable [DecidableEq L] (coins : Finset C) (v : Release) (addr : NativeChain.Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L)
    (ps : C → List (Patch e)) (d : Nat)

/-- Includes the rejection bin. The denominator of the local sum is
coins.card * scale d, even for empty lists or a gate that stops early. -/
theorem table_lower (a : Option (L × NativeChain.Digest × NativeChain.Digest)) :
    lower coins (stopped game plans) ps (publicAt v addr game plans tag) d a *
        Fintype.card (Table e) ≤
      countAt (tableTicket coins e v addr game plans tag) a * scale d := by
  rw [OptimalSwitch.table_count,lower,sum_mul,sum_mul]
  apply sum_le_sum
  intro c _
  refine (units_le (stopped game plans c) (publicAt v addr game plans tag c) (ps c) a d).trans
    (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro f hf
  simp only [mem_filter] at hf ⊢
  exact hf

private theorem sum_support {B : Type} {u w : Finset B} {f g : B → Nat}
    (sub : u ⊆ w) (small : ∀ a ∈ u, f a ≤ g a) :
    ∑ a ∈ u, f a ≤ ∑ a ∈ w, g a :=
  (sum_le_sum small).trans (sum_le_sum_of_subset sub)

theorem shortfall_le :
    shortfall (fixedTicket coins e v addr game plans tag)
        (tableTicket coins e v addr game plans tag) * scale d ≤
      upper coins (stopped game plans) ps (fixedAt v addr game plans tag)
        (publicAt v addr game plans tag) d * Fintype.card (Table e) := by
  rw [shortfall,upper,sum_mul,sum_mul]
  apply sum_support
  · intro a ha
    simp only [mem_erase,mem_image] at ha
    obtain ⟨ne,w,_,rfl⟩ := ha
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨w.1.val,w.1.property,rfl⟩⟩
  intro a _
  have eq : countAt (fixedTicket coins e v addr game plans tag) a =
      (coins.filter fun c => fixedAt v addr game plans tag c = a).card * Fintype.card (Table e) := by
    rw [OptimalSwitch.fixed_count]
    congr 3
  rw [Nat.sub_mul,Nat.sub_mul,eq,Nat.mul_right_comm _ _ (scale d)]
  exact Nat.sub_le_sub_left (table_lower coins v addr game plans tag ps d a) _

theorem budget (E base : Nat)
    (paid : check coins (stopped game plans) ps (fixedAt v addr game plans tag)
      (publicAt v addr game plans tag) d E base = true) :
    base + ReleaseCertificate.cost E coins.card ≤ 30084127145704030207 ∧
    shortfall (fixedTicket coins e v addr game plans tag)
        (tableTicket coins e v addr game plans tag) ≤
      JointBound.limit coins.card E base (coins.card * Fintype.card (Table e)) := by
  rw [check,decide_eq_true_eq] at paid
  obtain ⟨ok,cap⟩ := paid
  refine ⟨ok,?_⟩
  unfold JointBound.limit at cap ⊢
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209)] at cap ⊢
  have pos : 0 < scale d := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ (shortfall_le coins v addr game plans tag ps d)).trans ?_
  rw [Nat.mul_right_comm _ _ (2^209),Nat.mul_assoc _ (coins.card * _),
    Nat.mul_right_comm coins.card,← Nat.mul_assoc _ (coins.card * scale d)]
  exact Nat.mul_le_mul_right _ cap

end Public

section Receipt
open NativeChain NativeReceiptBudget
open GuestInput (Data gatedGame)
open ReleaseCertificate (Prepared Capture observation)
open V33.Guest (key)

variable [Fintype J] [DecidableEq J] [DecidableEq L]
    {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}

/-- Neither side needs a histogram premise. The fixed endpoint is evaluated
per external coin. On the table side any finite set of sparse samples
can be used. The same joint test still has to pass. -/
theorem receipt_140 (valid : NativeChain.Digest → Prop) (width : 32 ≤ bits)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J))
    (result : C → Option (NativeChain.Digest × NativeChain.Digest)) (exception : C → Prop)
    (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Prepared (gatedGame game tag input quota plans c)
      (plans c) valid bits fallback r₁ r₂ d)
    (covered : ∀ c ∈ coins, ¬ exception c → result c ≠ none →
      Capture (game c) (plans c) bits fallback (logs c) (result c))
    (ps : C → List (Patch e)) (depth : Nat)
    (paid : check coins (stopped game plans) ps
      (fixedAt (ReleaseReadback.model valid) key game plans tag)
      (publicAt (ReleaseReadback.model valid) key game plans tag) depth
      (coins.filter fun c => result c ≠ none ∧ exception c).card (r₁ + r₂ + d) = true) :
    0 < coins.card ∧ (coins.filter fun c => wrong (ReleaseReadback.model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ coins.card := by
  obtain ⟨base,count⟩ := budget coins (ReleaseReadback.model valid) key game plans tag ps depth _ _ paid
  refine JointBound.receipt_140 valid width coins live game plans logs result exception e tag input
    unique ideal (OptimalSwitch.walk _ _) covered base ?_
  rw [(OptimalSwitch.attained _ _).2.2,(OptimalSwitch.attained _ _).2.1,Nat.mul_one]
  exact count

end Receipt
end

section Examples
open CertificateChecks.Example

/-- Exercise the pinned adaptive probe and same-request lookup caller.
The first two failures differ only at an unused key. The third has
the same visible word but a different raw root. Count two cylinders.
The gate can also stop the successful probe before a full read.
The zero stream visits just two keys even for a six-digest read. -/
theorem examples :
    let r := demo.req false
    let a := root 0 r.1 r.2
    let fail : Digest := fun _ => ⟨2^27,by unfold NativeSampler.limit; decide⟩
    let other : Digest := fun i => if i = 0 then fail i else seed i
    let ps : List (Patch 0) :=
      [[(a,fail)],[(a,fail),(link 0 fail,fail)],[(a,other)],[],[]]
    let out := fun h : Seen Bool => if h.length = 1 then none else some h.length
    let forced := gated Integrated.quota
      (fun h => if h.isEmpty then List.replicate 54 .lookup else [.lookup]) demo
    (bins demo out ps none).card = 2 ∧
    units demo out ps none 2 = 2 * 2^256 ∧
    units demo out ps (some 2) 2 = 1 ∧
    units demo out ps (some 2) 1 = 0 ∧
    units {demo with fuel := 0} out ps (some 0) 0 = 1 ∧
    units forced out ps none 1 = 3 ∧
    units forced out ps (some 2) 2 = 0 ∧
    (keys true r (fill (e := 0) []) .full).card = 2 := by
  decide +kernel

/-- Four distinct links after the first one. Exactly the chosen
prefix matters, even when the rest of the chain is available. -/
theorem prefixes :
    let r := demo.req false
    let b := fun n : Nat => fun _ : Fin 8 =>
      (⟨n % NativeSampler.limit,Nat.mod_lt _ (by unfold NativeSampler.limit; decide)⟩ : Word)
    let f := fill (e := 0) [(link 0 (b 0),b 1),(link 0 (b 1),b 2),
      (link 0 (b 2),b 3),(link 0 (b 3),b 4)]
    (keys true r f .probe).card = 1 ∧
    (keys false r f .full).card = 2 ∧
    (keys true r f .full).card = 6 := by
  decide +kernel

/-- One coin supplies a complete zero-read cylinder. The other has no
samples. A single matching return fits at exhaustion, while two fixed
copies of that ticket leave a deficit of one. -/
theorem pooling :
    let cs := (univ : Finset Bool)
    let s := fun _ : Bool => {demo with fuel := 0}
    let ps : Bool → List (Patch 0) := fun c => if c then [[],[]] else []
    let x := fun c : Bool => if c then none else some 0
    let y := fun c : Bool => fun _ : Seen Bool => if c then some 0 else none
    upper cs s ps x y 0 = 0 ∧
    upper cs s ps (fun _ => some 0) y 0 = 1 ∧
    check cs s ps x y 0 0 30084127145704030207 = true ∧
    check cs s ps (fun _ => some 0) y 0 0 30084127145704030207 = false := by
  decide +kernel

end Examples

#print axioms batch
#print axioms keys
#print axioms read_stable
#print axioms visitsRaw
#print axioms touched
#print axioms stable
#print axioms stamp
#print axioms stamp_card
#print axioms stamp_iff
#print axioms play_stable
#print axioms fill
#print axioms scale
#print axioms credit
#print axioms bins
#print axioms units
#print axioms cylinder
#print axioms cylinder_iff
#print axioms cylinder_card
#print axioms disjoint
#print axioms tables
#print axioms credit_exact
#print axioms union_card
#print axioms mass_le
#print axioms units_le
#print axioms lower
#print axioms upper
#print axioms check
#print axioms check_of_local
#print axioms stopped
#print axioms table_lower
#print axioms shortfall_le
#print axioms budget
#print axioms receipt_140
#print axioms examples
#print axioms prefixes
#print axioms pooling
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TableMass
