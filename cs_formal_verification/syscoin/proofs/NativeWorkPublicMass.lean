import NativeWorkTableMass
import NativeWorkCompleteLaunch
import NativeWorkReleaseChecks

/-!
Count branches of the word-list oracle by intersecting intervals on raw
u32 coordinates. A repeated test, including one reached by an alias, narrows
the old interval. The product uses each coordinate once. A finite tree may
leave branches uncredited. Its public claims are proved by local steps of
the actual stopped caller, separately from the counting argument.

The fixed hash is used only for deterministic replay. The worked serial
example concerns a work gate and the supplied secondary seed. It makes
no claim about publication or the release identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.PublicMass
open Finset WorkView DecisionTransfer NativeSampler.DrawLayout NativeSampler.DrawLayout.Paired
open WorkStops.CPU.Bridge
open NativeSampler (limit)
attribute [local irreducible] Fintype.card NativeSampler.limit NativeMemoryTrials.space

variable {e : Nat} {J K A B : Type}

abbrev Cell (e : Nat) := Key e × Fin 8
def read (f : Table e) (i : Cell e) : Word := f i.1 i.2
def den (d : Nat) := limit ^ d

structure Band where
  lo : Nat
  hi : Nat

def Band.all : Band := ⟨0,limit⟩
def Band.size (b : Band) := min b.hi limit - b.lo
def Band.has (b : Band) (x : Word) := b.lo ≤ x.val ∧ x.val < b.hi
def Band.keep (b : Band) (n : Nat) (yes : Bool) : Band :=
  if yes then ⟨b.lo,min b.hi n⟩ else ⟨max b.lo n,b.hi⟩

def Band.words (b : Band) : Finset Word :=
  univ.filter fun x => b.lo ≤ x.val ∧ x.val < b.hi

theorem Band.card (b : Band) : b.words.card = b.size := by
  rw [Band.size,← Nat.card_Ico]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    obtain ⟨lo,hi⟩ := (mem_filter.mp hx).2
    exact mem_Ico.mpr ⟨lo,lt_min hi x.isLt⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro v hv
    obtain ⟨lo,hi⟩ := mem_Ico.mp hv
    obtain ⟨a,h⟩ := lt_min_iff.mp hi
    exact ⟨⟨v,h⟩,mem_filter.mpr ⟨mem_univ _,lo,a⟩,rfl⟩

/-- Only touched coordinates participate in the executable product. -/
structure Box (e : Nat) where
  cells : Finset (Cell e)
  band : Cell e → Band
  free : ∀ i ∉ cells, band i = Band.all

namespace Box

def start (e : Nat) : Box e := ⟨∅,fun _ => .all,fun _ _ => rfl⟩

def cut (b : Box e) (i : Cell e) (n : Nat) (yes : Bool) : Box e where
  cells := insert i b.cells
  band := Function.update b.band i ((b.band i).keep n yes)
  free j h := by
    have ne : j ≠ i := fun eq => h (eq.symm ▸ mem_insert_self _ _)
    rw [Function.update_of_ne ne,b.free _ (fun m => h (mem_insert_of_mem m))]

def Holds (b : Box e) (f : Table e) := ∀ i, (b.band i).has (read f i)

theorem split (b : Box e) (i : Cell e) (n : Nat) (yes : Bool) (f : Table e) :
    (b.cut i n yes).Holds f ↔
      b.Holds f ∧ (decide ((read f i).val < n) = yes) := by
  have one : ((b.cut i n yes).band i).has (read f i) ↔
      (b.band i).has (read f i) ∧ decide ((read f i).val < n) = yes := by
    cases yes <;> simp [cut,Band.keep,Band.has] <;> omega
  constructor
  · intro h
    refine ⟨fun j => ?_,(one.mp (h i)).2⟩
    by_cases eq : j = i
    · subst j; exact (one.mp (h i)).1
    · simpa only [cut,Function.update_of_ne eq] using h j
  · rintro ⟨h,y⟩ j
    by_cases eq : j = i
    · subst j; exact one.mpr ⟨h i,y⟩
    · simpa only [cut,Function.update_of_ne eq] using h j

def volume (b : Box e) (d : Nat) :=
  (∏ i ∈ b.cells, (b.band i).size) * den (d - b.cells.card)

noncomputable section
open scoped Classical
def rows (b : Box e) := univ.filter b.Holds

theorem start_rows (e : Nat) : (start e).rows = univ := by
  apply filter_eq_self.mpr
  intro f _ i
  exact ⟨Nat.zero_le _,(read f i).isLt⟩

theorem rows_card (b : Box e) :
    b.rows.card = (∏ i ∈ b.cells, (b.band i).size) *
      den (Fintype.card (Cell e) - b.cells.card) := by
  have flat : b.rows.card =
      (Fintype.piFinset (fun i => (b.band i).words)).card := by
    apply card_bij (fun f _ => read f)
    · intro f hf
      apply Fintype.mem_piFinset.mpr
      exact fun i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2 i⟩
    · intro f _ g _ eq
      exact funext fun k => funext fun j => congrFun eq (k,j)
    · intro u hu
      refine ⟨fun k j => u (k,j),mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,rfl⟩
      exact (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2
  rw [flat,Fintype.card_piFinset]
  simp only [Band.card]
  rw [← prod_mul_prod_compl b.cells]
  congr 1
  rw [den,← card_compl,← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [b.free i (mem_compl.mp hi)]
  simp [Band.all,Band.size]

theorem table_card (e : Nat) : Fintype.card (Table e) = den (Fintype.card (Cell e)) := by
  rw [← Fintype.card_congr (Equiv.curry (Key e) (Fin 8) Word),Fintype.card_fun,
    Fintype.card_fin]
  rfl

theorem volume_eq (b : Box e) (d : Nat) (ok : b.cells.card ≤ d) :
    b.volume d * Fintype.card (Table e) = b.rows.card * den d := by
  have sub := card_le_univ b.cells
  rw [volume,table_card,rows_card,Nat.mul_assoc,Nat.mul_assoc]
  unfold den
  rw [← Nat.pow_add,← Nat.pow_add]
  congr 2
  omega

end
end Box

/-- A finite partition for a proof. The caller itself still reads
only through WorkView. Cuts may depend on earlier branches. -/
inductive Split (e : Nat) (A : Type) where
  | leaf (a : A)
  | test (i : Cell e) (cut : Nat) (lo hi : Split e A)

namespace Split

def depth : Split e A → Nat
  | .leaf _ => 0
  | .test _ _ l r => max l.depth r.depth + 1

def eval (f : Table e) : Split e A → A
  | .leaf a => a
  | .test i n l r => if (read f i).val < n then l.eval f else r.eval f

def tally [DecidableEq A] (a : A) (d : Nat) : Split e A → Box e → Nat
  | .leaf x, b => if x = a then b.volume d else 0
  | .test i n l r, b => tally a d l (b.cut i n true) + tally a d r (b.cut i n false)

def count [DecidableEq A] (t : Split e A) (a : A) (d : Nat) :=
  t.tally a d (Box.start e)

noncomputable section
open scoped Classical
variable [DecidableEq A]

theorem tally_eq (a : A) (d : Nat) (t : Split e A) (b : Box e)
    (room : b.cells.card + t.depth ≤ d) :
    t.tally a d b * Fintype.card (Table e) =
      (b.rows.filter fun f => t.eval f = a).card * den d := by
  induction t generalizing b with
  | leaf x =>
    by_cases eq : x = a
    · simp only [tally,eval,eq,ite_true,filter_true]
      exact b.volume_eq d room
    · simp [tally,eval,eq]
  | test i n l r il ir =>
    have small (y : Bool) : (b.cut i n y).cells.card ≤ b.cells.card + 1 :=
      card_insert_le _ _
    simp only [depth] at room
    have parts : (b.rows.filter fun f => (test i n l r).eval f = a).card =
        ((b.cut i n true).rows.filter fun f => l.eval f = a).card +
        ((b.cut i n false).rows.filter fun f => r.eval f = a).card := by
      let s := b.rows.filter fun f => (test i n l r).eval f = a
      rw [← card_filter_add_card_filter_not (s := s) (fun f => (read f i).val < n)]
      congr 2 <;> ext f <;> simp only [s,Box.rows,mem_filter,mem_univ,true_and,Box.split]
        <;> by_cases h : (read f i).val < n <;> simp [eval,h]
    have left := small true
    have right := small false
    rw [tally,Nat.add_mul,il _ (by omega),ir _ (by omega),parts,Nat.add_mul]

/-- Exact at one common denominator for every label, including rejection. -/
theorem count_eq (t : Split e A) (a : A) (d : Nat) (room : t.depth ≤ d) :
    t.count a d * Fintype.card (Table e) =
      (univ.filter fun f => t.eval f = a).card * den d := by
  have h := tally_eq a d t (Box.start e) (by simpa [Box.start] using room)
  rw [Box.start_rows] at h
  exact h

end
end Split

def replyAt (s : Scenario J K) (f : Table e) :=
  atHash s.req (mode s) (tableHash f)

/-- A local public-output invariant. An advance keeps the *same* table.
Splitting costs no caller fuel. A terminal may stop by exhaustion, gate
or caller decision. The relation R selects exact reports or partial credit. -/
inductive Tracks (s : Scenario J K) (out : Seen J → B) (R : A → B → Prop) :
    Box e → Nat → (Table e → Seen J) → Split e A → Prop where
  | stop {b n h a}
      (halt : ∀ f, b.Holds f → n = 0 ∨ s.next (h f) = none)
      (label : ∀ f, b.Holds f → R a (out (h f))) :
      Tracks s out R b n h (.leaf a)
  | omitBranch {b n h a} (ignore : ∀ x, R a x) :
      Tracks s out R b n h (.leaf a)
  | step {b n h t} (j : J) (k : Read)
      (ask : ∀ f, b.Holds f → s.next (h f) = some (j,k))
      (rest : Tracks s out R b n (fun f => (j,replyAt s f j k) :: h f) t) :
      Tracks s out R b (n+1) h t
  | branch {b n h i z l r}
      (left : Tracks s out R (b.cut i z true) n h l)
      (right : Tracks s out R (b.cut i z false) n h r) :
      Tracks s out R b n h (.test i z l r)

variable {s : Scenario J K} {out : Seen J → B} {R : A → B → Prop}
    {t : Split e A}

theorem Tracks.sound {b : Box e} {n : Nat} {h : Table e → Seen J}
    (ok : Tracks s out R b n h t) (f : Table e) (inside : b.Holds f) :
    R (t.eval f) (out (play s.next (replyAt s f) n (h f))) := by
  induction ok with
  | stop halt label =>
    have done := label f inside
    rcases halt f inside with rfl | no
    · exact done
    · cases ‹Nat› with
      | zero => exact done
      | succ n => rw [play,no]; exact done
  | omitBranch ignore => exact ignore _
  | step j k ask _ ih =>
    rw [play,ask f inside]
    exact ih inside
  | @branch b n h i z l r _ _ il ir =>
    rw [Split.eval]
    split
    · next y => exact il ((b.split i z true f).mpr ⟨inside,decide_eq_true y⟩)
    · next y => exact ir ((b.split i z false f).mpr ⟨inside,decide_eq_false y⟩)

def Certified (s : Scenario J K) (out : Seen J → B) (R : A → B → Prop)
    (t : Split e A) := Tracks s out R (Box.start e) s.fuel (fun _ => []) t

theorem Certified.table (ok : Certified s out R t) (f : Table e) :
    R (t.eval f) (out (tablePlay e s f)) :=
  Tracks.sound ok f (fun i => ⟨Nat.zero_le _,(read f i).isLt⟩)

theorem pin_play (e : Nat) (s : Scenario J K) :
    tablePlay e s (pin e RetainedEpilogue.Unified.Statement.hash) = fixed s := by
  have eq : atHash s.req (mode s) (tableHash (pin e RetainedEpilogue.Unified.Statement.hash)) =
      atHash s.req (mode s) RetainedEpilogue.Unified.Statement.hash := by
    funext j k
    rw [atHash,atHash,pinned]
  rw [tablePlay,eq]
  rfl

theorem Certified.fixedResult (ok : Certified s out R t) :
    R (t.eval (pin e RetainedEpilogue.Unified.Statement.hash)) (out (fixed s)) := by
  rw [← pin_play e s]
  exact ok.table _

/-- An exact classifier is a complete histogram certificate, including
rejected executions. Its fixed-side prediction is pointwise as well. -/
theorem Certified.exact [DecidableEq A] {label : Seen J → A}
    (ok : Certified s label Eq t) (a : A) (d : Nat) (room : t.depth ≤ d) :
    t.count a d * Fintype.card (Table e) =
      (univ.filter fun f => label (tablePlay e s f) = a).card * den d := by
  rw [Split.count_eq t a d room]
  have same : (fun f => t.eval f) = fun f => label (tablePlay e s f) :=
    funext fun f => ok.table f
  simp only [show ∀ f, t.eval f = label (tablePlay e s f) from congrFun same]

/-- A missing report earns no public matching credit. -/
def Reports (x y : Option A) := x ≠ none → x = y

theorem Certified.reports {label : Seen J → Option A} {u : Split e (Option A)}
    (ok : Certified s label Eq u) : Certified s label Reports u := by
  unfold Certified at *
  generalize Box.start e = b at *
  generalize s.fuel = n at *
  generalize (fun _ : Table e => ([] : Seen J)) = h at *
  induction ok with
  | stop halt value => exact .stop halt fun f h _ => value f h
  | omitBranch ignore => exact .omitBranch fun x _ => ignore x
  | step j k ask _ ih => exact .step j k ask ih
  | branch _ _ il ir => exact .branch il ir

section Numeric
variable {C : Type} [DecidableEq A] (cs : Finset C)
    (x : C → Option A) (trees : C → Split e (Option A))

/-- Aggregate across external occurrences before subtracting. -/
def upper (d : Nat) :=
  ∑ a ∈ (cs.image x).erase none,
    ((cs.filter fun c => x c = a).card * den d - ∑ c ∈ cs, (trees c).count a d)

def check (d E base : Nat) :=
  decide ((∀ c ∈ cs, (trees c).depth ≤ d) ∧
    base + ReleaseCertificate.cost E cs.card ≤ 30084127145704030207 ∧
    upper cs x trees d ≤ JointBound.limit cs.card E base (cs.card * den d))

end Numeric

noncomputable section
open scoped Classical
open NativeReceiptBudget (Release)
open SwitchCoupling (fixedTicket tableTicket)
open OptimalSwitch (fixedAt publicAt)
attribute [local irreducible] ReleaseReadback.model

abbrev Ticket (L : Type) := L × NativeChain.Digest × NativeChain.Digest
variable {C L : Type}

section Public
variable [DecidableEq L] (cs : Finset C) (v : Release) (addr : NativeChain.Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L)
    (trees : C → Split e (Option (Ticket L))) (d : Nat)
    (ok : ∀ c ∈ cs, Certified (TableMass.stopped game plans c)
      (publicAt v addr game plans tag c) Reports (trees c))

include ok in
theorem ticket_lower (depth : ∀ c ∈ cs, (trees c).depth ≤ d)
    (a : Option (Ticket L)) (ret : a ≠ none) :
    (∑ c ∈ cs, (trees c).count a d) * Fintype.card (Table e) ≤
      countAt (tableTicket cs e v addr game plans tag) a * den d := by
  rw [OptimalSwitch.table_count,sum_mul,sum_mul]
  apply sum_le_sum
  intro c hc
  rw [Split.count_eq _ _ _ (depth c hc)]
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro f hf
  simp only [mem_filter,mem_univ,true_and] at hf ⊢
  exact ((ok c hc).table f (fun bad => ret (hf.symm.trans bad))).symm.trans hf

private theorem sum_support {D : Type} {u w : Finset D} {f g : D → Nat}
    (sub : u ⊆ w) (small : ∀ a ∈ u, f a ≤ g a) :
    ∑ a ∈ u, f a ≤ ∑ a ∈ w, g a :=
  (sum_le_sum small).trans (sum_le_sum_of_subset sub)

include ok in
theorem shortfall_le (depth : ∀ c ∈ cs, (trees c).depth ≤ d) :
    shortfall (fixedTicket cs e v addr game plans tag)
        (tableTicket cs e v addr game plans tag) * den d ≤
      upper cs (fixedAt v addr game plans tag) trees d * Fintype.card (Table e) := by
  rw [shortfall,upper,sum_mul,sum_mul]
  apply sum_support
  · intro a ha
    simp only [mem_erase,mem_image] at ha
    obtain ⟨ne,w,_,rfl⟩ := ha
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨w.1.val,w.1.property,rfl⟩⟩
  intro a ha
  have eq : countAt (fixedTicket cs e v addr game plans tag) a =
      (cs.filter fun c => fixedAt v addr game plans tag c = a).card * Fintype.card (Table e) := by
    rw [OptimalSwitch.fixed_count]
    congr 3
  simp only [mem_erase] at ha
  rw [Nat.sub_mul,Nat.sub_mul,eq,Nat.mul_right_comm _ _ (den d)]
  exact Nat.sub_le_sub_left (ticket_lower cs v addr game plans tag trees d ok depth a ha.1) _

/-- Change denominators without ceiling each branch. -/
theorem rescale {T X P Q N E base : Nat} (pos : 0 < P)
    (le : T * P ≤ X * Q) (fit : X ≤ JointBound.limit N E base (N * P)) :
    T ≤ JointBound.limit N E base (N * Q) := by
  unfold JointBound.limit at fit ⊢
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209)] at fit ⊢
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ le).trans ?_
  rw [Nat.mul_right_comm _ _ (2^209),Nat.mul_assoc _ (N * _),
    Nat.mul_right_comm N,← Nat.mul_assoc _ (N * P)]
  exact Nat.mul_le_mul_right _ fit

include ok in
theorem budget (x : C → Option (Ticket L))
    (hx : ∀ c ∈ cs, x c = fixedAt v addr game plans tag c)
    (E base : Nat) (paid : check cs x trees d E base = true) :
    base + ReleaseCertificate.cost E cs.card ≤ 30084127145704030207 ∧
    shortfall (fixedTicket cs e v addr game plans tag)
        (tableTicket cs e v addr game plans tag) ≤
      JointBound.limit cs.card E base (cs.card * Fintype.card (Table e)) := by
  rw [check,decide_eq_true_eq] at paid
  obtain ⟨depth,first,cap⟩ := paid
  have same : upper cs x trees d = upper cs (fixedAt v addr game plans tag) trees d := by
    have eq : cs.image x = cs.image (fixedAt v addr game plans tag) :=
      image_congr fun c hc => hx c hc
    rw [upper,upper,eq]
    apply sum_congr rfl
    intro a _
    rw [show (cs.filter fun c => x c = a) =
      cs.filter fun c => fixedAt v addr game plans tag c = a from
        filter_congr fun c hc => by rw [hx c hc]]
  rw [same] at cap
  exact ⟨first,rescale (Nat.pow_pos (by unfold NativeSampler.limit; decide))
    (shortfall_le cs v addr game plans tag trees d ok depth) cap⟩
end Public

section Receipt
open GuestInput (Data gatedGame)
open ReleaseCertificate (Prepared Capture observation)
open V33.Guest (key)
open Integrated (quota)
open NativeReceiptBudget

variable [Fintype J] [DecidableEq J] [DecidableEq L]
    {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}

theorem receipt_140 (valid : NativeChain.Digest → Prop) (width : 32 ≤ bits)
    (cs : Finset C) (live : cs.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J))
    (result : C → Option (NativeChain.Digest × NativeChain.Digest)) (exception : C → Prop)
    (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ cs, Function.Injective (game c).req)
    (ideal : ∀ c ∈ cs, Prepared (gatedGame game tag input quota plans c)
      (plans c) valid bits fallback r₁ r₂ d)
    (covered : ∀ c ∈ cs, ¬ exception c → result c ≠ none →
      Capture (game c) (plans c) bits fallback (logs c) (result c))
    (x : C → Option (Ticket L)) (trees : C → Split e (Option (Ticket L))) (depth : Nat)
    (hx : ∀ c ∈ cs, x c = fixedAt (ReleaseReadback.model valid) key game plans tag c)
    (ok : ∀ c ∈ cs, Certified (TableMass.stopped game plans c)
      (publicAt (ReleaseReadback.model valid) key game plans tag c) Reports (trees c))
    (paid : check cs x trees depth
      (cs.filter fun c => result c ≠ none ∧ exception c).card (r₁ + r₂ + d) = true) :
    0 < cs.card ∧ (cs.filter fun c => wrong (ReleaseReadback.model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ cs.card := by
  obtain ⟨base,count⟩ := budget cs (ReleaseReadback.model valid) key game plans tag trees depth
    ok x hx _ _ paid
  refine JointBound.receipt_140 valid width cs live game plans logs result exception e tag input
    unique ideal (OptimalSwitch.walk _ _) covered base ?_
  rw [(OptimalSwitch.attained _ _).2.2,(OptimalSwitch.attained _ _).2.1,Nat.mul_one]
  exact count
end Receipt
end

/-- These are exactly the three input projections used by the modeled
public decision. The replay wire, private execution predicate and raw
work log may differ. The database includes the index used by hit. -/
def SamePublic {M : Type} (x y : NativeReceiptBudget.Machine.Input M) : Prop :=
  x.db = y.db ∧ x.ctx = y.ctx ∧ x.batch = y.batch

section Frozen
open NativeReceiptBudget (Release)
open NativeReceiptBudget.Machine (outcome hit trial)
open SwitchCoupling (fixedTicket tableTicket)
open OptimalSwitch (publicAt fixedAt)

variable {C L : Type} (v : Release) (addr : NativeChain.Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L)

theorem public_congr (c : C) (h g : Seen J)
    (same : SamePublic ((game c).finish h) ((game c).finish g)) :
    publicAt v addr game plans tag c h = publicAt v addr game plans tag c g := by
  have result {x y : NativeReceiptBudget.Machine.Input K} (h : SamePublic x y)
      (p q : NativeChain.Digest → Prop) :
      (outcome v addr x p).result = (outcome v addr y q).result := by
    cases x
    cases y
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  exact congrArg (Option.map (fun r => (tag c,r)))
    (result same ((game c).executes h) ((game c).executes g))

/-- A sufficient fixed-input case. This requires the same parent view,
index and guest batch even on aborts. It cannot be inferred from a
successful capture. No assumption about hash output frequencies. -/
theorem frozen (cs : Finset C) (e : Nat)
    (stable : ∀ c ∈ cs, ∀ h, SamePublic ((game c).finish h) ((game c).finish [])) :
    shortfall (fixedTicket cs e v addr game plans tag)
      (tableTicket cs e v addr game plans tag) = 0 := by
  have eq : fixedTicket cs e v addr game plans tag = tableTicket cs e v addr game plans tag := by
    funext w
    let c := w.1.val
    let t := TableMass.stopped game plans c
    have all := fun h => public_congr v addr game plans tag c h [] (stable c w.1.property h)
    exact (all (fixed t)).trans (all (tablePlay e t w.2)).symm
  rw [eq,shortfall]
  simp

end Frozen

/-! A compressed specialization for repeated threshold tests. Only the
distinct coordinates of an all-miss path enter its numerical price. -/
namespace Retry

def search (bits : Nat) (x : Option A) : List (Cell e) → Split e (Option A)
  | [] => .leaf none
  | a :: as => .test a (2^(32-bits)) (.leaf x) (search bits x as)

def failed (bits : Nat) (cells : Finset (Cell e)) : Box e where
  cells := cells
  band i := if i ∈ cells then ⟨2^(32-bits),limit⟩ else .all
  free _ h := ite_eq_right h

theorem miss (bits : Nat) (x : Option A) (f : Table e) (xs : List (Cell e))
    (ne : (search bits x xs).eval f ≠ x) : (failed bits xs.toFinset).Holds f := by
  have all : ∀ i ∈ xs, 2^(32-bits) ≤ (read f i).val := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      rw [search,Split.eval] at ne
      split at ne
      · exact (ne rfl).elim
      next h =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | rest
        · exact Nat.le_of_not_gt h
        · exact ih ne i rest
  intro i
  by_cases hi : i ∈ xs
  · simp only [failed,List.mem_toFinset,hi,ite_true]
    exact ⟨all i hi,(read f i).isLt⟩
  · simp only [failed,List.mem_toFinset,hi,↓reduceIte]
    exact ⟨Nat.zero_le _,(read f i).isLt⟩

/-- Exact all-miss mass. Number of cells, never number of calls. -/
theorem failed_eq (bits : Nat) (width : bits ≤ 32) (cells : Finset (Cell e)) :
    (failed bits cells).rows.card * (2^bits)^cells.card =
      (2^bits - 1)^cells.card * Fintype.card (Table e) := by
  have eq := (failed bits cells).volume_eq cells.card le_rfl
  have small : (failed bits cells).volume cells.card = (limit - 2^(32-bits))^cells.card := by
    have all : ∀ i ∈ cells, ((failed bits cells).band i).size = limit - 2^(32-bits) := by
      intro i hi
      simp [failed,hi,Band.size]
    rw [Box.volume,show (failed bits cells).cells = cells from rfl,
      prod_congr rfl all,prod_const,Nat.sub_self,den,pow_zero,Nat.mul_one]
  have denom : limit = 2^(32-bits) * 2^bits := by
    rw [← Nat.pow_add,Nat.sub_add_cancel width]
    unfold limit; rfl
  have diff : (limit - 2^(32-bits)) * 2^bits = (2^bits - 1) * limit := by
    rw [Nat.sub_mul,Nat.sub_mul,← denom,Nat.one_mul,Nat.mul_comm]
  rw [small] at eq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < den cells.card from
    Nat.pow_pos (by unfold limit; decide))
  rw [Nat.mul_right_comm,← eq,Nat.mul_right_comm _ (Fintype.card (Table e)),
    Nat.mul_right_comm ((2^bits-1)^cells.card),den,← Nat.mul_pow,diff,Nat.mul_pow]

noncomputable section
open scoped Classical
open SwitchCoupling (fixedTicket tableTicket)
open OptimalSwitch (fixedAt publicAt idealAt)
open NativeReceiptBudget (Release)
variable {C L : Type} (cs : Finset C) (v : Release) (addr : NativeChain.Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L)
    (xs : C → List (Cell e)) (bits n : Nat)
    (width : bits ≤ 32)
    (distinct : ∀ c ∈ cs, fixedAt v addr game plans tag c ≠ none → (xs c).toFinset.card = n)
    (routes : ∀ c ∈ cs, fixedAt v addr game plans tag c ≠ none →
      Certified (TableMass.stopped game plans c) (publicAt v addr game plans tag c) Reports
        (search bits (fixedAt v addr game plans tag c) (xs c)))

include width distinct routes in
/-- For a fixed return, a certified branch must preserve the whole
tagged ticket. Success of a work check alone does not supply this rule.
The positive tail is charged only to returning external occurrences. -/
theorem shortfall :
    DecisionTransfer.shortfall (fixedTicket cs e v addr game plans tag)
      (tableTicket cs e v addr game plans tag) * (2^bits)^n ≤
    ((cs.filter fun c => fixedAt v addr game plans tag c ≠ none).card * (2^bits-1)^n) *
      Fintype.card (Table e) := by
  let x := fixedTicket cs e v addr game plans tag
  let y := tableTicket cs e v addr game plans tag
  let z := fixedAt v addr game plans tag
  let P := fun c f => z c ≠ none ∧ idealAt e v addr game plans tag c f ≠ z c
  have paid : DecisionTransfer.shortfall x y ≤ (OptimalSwitch.marked x y (Equiv.refl _)).card := by
    have h := (OptimalSwitch.coupled x y (Equiv.refl _)).bound
    rwa [Nat.mul_one] at h
  have size : (OptimalSwitch.marked x y (Equiv.refl _)).card =
      ∑ c ∈ cs, (univ.filter (P c)).card := by
    convert right_marginal cs e (Equiv.refl _) P using 1
    · congr 1
      ext w
      simp only [OptimalSwitch.marked,mem_filter]
      rfl
    · apply sum_congr rfl
      intro c _
      congr 2
  refine (Nat.mul_le_mul_right _ paid).trans ?_
  rw [size,sum_mul,card_filter,sum_mul,sum_mul]
  apply sum_le_sum
  intro c hc
  by_cases live : z c ≠ none
  · rw [ite_eq_left live,Nat.one_mul]
    have sub : univ.filter (P c) ⊆ (failed bits (xs c).toFinset).rows := by
      intro f hf
      refine mem_filter.mpr ⟨mem_univ _,miss bits (z c) _ _ ?_⟩
      intro same
      have ok := (routes c hc live).table f
      exact (mem_filter.mp hf).2.2 ((ok (same.symm ▸ live)).symm.trans same)
    apply (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    rw [← distinct c hc live,failed_eq bits width]
  · have emp : univ.filter (P c) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ h => live h.1
    rw [emp,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

include width distinct routes in
theorem budget (E base : Nat)
    (fit : (cs.filter fun c => fixedAt v addr game plans tag c ≠ none).card * (2^bits-1)^n ≤
      JointBound.limit cs.card E base (cs.card * (2^bits)^n)) :
    DecisionTransfer.shortfall (fixedTicket cs e v addr game plans tag)
        (tableTicket cs e v addr game plans tag) ≤
      JointBound.limit cs.card E base (cs.card * Fintype.card (Table e)) :=
  rescale (Nat.pow_pos (Nat.pow_pos (by decide)))
    (shortfall cs v addr game plans tag xs bits n width distinct routes) fit

include width distinct routes in
/-- A sufficient price using every external occurrence. The preceding
budget theorem can exploit a smaller number of fixed returns. -/
theorem priced (E base : Nat)
    (fit : base + ReleaseCertificate.cost E cs.card +
      ReleaseCertificate.cost ((2^bits-1)^n) ((2^bits)^n) ≤ 30084127145704030207) :
    base + ReleaseCertificate.cost E cs.card ≤ 30084127145704030207 ∧
    DecisionTransfer.shortfall (fixedTicket cs e v addr game plans tag)
        (tableTicket cs e v addr game plans tag) ≤
      JointBound.limit cs.card E base (cs.card * Fintype.card (Table e)) := by
  refine ⟨(Nat.le_add_right _ _).trans fit,
    budget cs v addr game plans tag xs bits n width distinct routes E base ?_⟩
  have cost := (ReleaseCertificate.cost_iff ((2^bits-1)^n) ((2^bits)^n)
    (30084127145704030207 - (base + ReleaseCertificate.cost E cs.card))
    (Nat.pow_pos (Nat.pow_pos (by decide)))).mp (by omega)
  apply le_trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  rw [JointBound.limit,Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),
    Nat.mul_assoc,Nat.mul_left_comm _ cs.card]
  exact Nat.mul_le_mul_left _ cost

end

/-- Pure arithmetic regressions for two existing FF09 widths. These
are prices of all-miss paths, not counts of production opportunities. -/
theorem prices :
    ReleaseCertificate.cost (7^750) (8^750) = 26382069525026074167 ∧
    ReleaseCertificate.cost (31^3151) (32^3151) = 29402528495451500337 ∧
    30084127145704030207 < ReleaseCertificate.cost (7^749) (8^749) ∧
    30084127145704030207 < ReleaseCertificate.cost (31^3150) (32^3150) := by
  decide +kernel

end Retry

namespace Serial
open Worker Worker.Events
open Integrated (quota)
open RetainedEpilogue.Unified

def pool (u : Digest) : Pool := ⟨u,1,false,fun _ => 0⟩
def cfg (u : Digest) := (pool u).search (.lookup .blake2_with_extended_control) 0
def k := Worker.encode 0

/-- The two scheduled turns are issue and completion, then join.
The recorded private word is never used to choose a turn. -/
def events (w : Nat) : List RecordedRun.Input :=
  [.issue 0 0 w,.quiet 0 (.complete 1 w (decide (w < 2^29)))]
def turns := RecordedRun.scheduler (events 0)

def game (u : Digest) (base : Scenario Worker.Key K) :=
  job (cfg u) turns ((pool u).lookup base .blake2_with_extended_control
    (fun _ => []) (fun _ => Nat.zero_le _))

def caller (u : Digest) (base : Scenario Worker.Key K) :=
  gated quota (Events.plan (cfg u) turns) (game u base)

def hist (w : Nat) : Seen Worker.Key := [(k,.word w)]
def pair (w : Nat) : Seen Worker.Key := (k,.word w) :: hist w

variable (u : Digest) (base : Scenario Worker.Key K)

theorem pass_iff (w : Nat) : (cfg u).pass w = true ↔ w < 2^29 := by
  change decide (w ≤ (2^32 - 1) >>> 3) = true ↔ _
  rw [decide_eq_true_eq,Nat.shiftRight_eq_div_pow]
  simpa only [NativeSampler.limit] using NativeSampler.LookupWork.threshold (w := 3) (by decide) w

theorem begin_run : boundary (cfg u) turns [] = some (initial (cfg u)) := by
  rw [boundary,settle,show quiet (cfg u) turns (initial (cfg u)) = none from rfl]

def win (w : Nat) : Machine :=
  ⟨[⟨1,.done⟩],some 0,[.complete 1 w true,.issue 0 0,.start]⟩
def miss (w : Nat) : Machine :=
  ⟨[⟨1,.ready⟩],none,[.complete 1 w false,.issue 0 0,.start]⟩

theorem boundary_word (w : Nat) :
    boundary (cfg u) turns (hist w) = some (if (cfg u).pass w then win w else miss w) := by
  have q : quiet (cfg u) turns (issue (cfg u) (initial (cfg u)) 0 0 w) =
      some (if (cfg u).pass w then win w else miss w) := by
    change (localStep (cfg u) none 0 1 (.busy 1 w)).bind _ = _
    simp only [localStep]
    cases eq : (cfg u).pass w <;> simp only [Bool.false_eq_true,↓reduceIte,Option.bind_some]
    · rw [show resume (cfg u) 1 = .ready by
            simp only [resume,show 1 < (cfg u).cap by change 1 < 2^64 - 2; decide,ite_true]
            rfl]
      simp only [issue,show (cfg u).size = 1 from rfl,Worker.serial_index]
      rfl
    · rw [show serial (cfg u).header.slot = true from rfl,ite_eq_left rfl]
      simp only [issue,show (cfg u).size = 1 from rfl,Worker.serial_index]
      rfl
  rw [hist,boundary,begin_run]
  change some (settle (cfg u) turns (issue (cfg u) (initial (cfg u)) 0 0 w)) = _
  rw [settle,q]
  change some (settle (cfg u) turns _) = _
  cases eq : (cfg u).pass w <;> rw [settle] <;> rfl

theorem start : (caller u base).next [] = some (k,.probe) := by
  simp only [caller,gated,Events.plan,begin_run,game,job,Events.next]
  rw [show demand (cfg u) turns (initial (cfg u)) = .issue 0 0 from rfl,request,
    show (cfg u).size = 1 from rfl,Worker.serial_index]
  rfl

theorem next_word (w : Nat) : (caller u base).next (hist w) =
    if w < 2^29 then some (k,.probe) else none := by
  have z : issued (Events.plan (cfg u) turns) (hist w) =
      Events.plan (cfg u) turns [] := by simp [hist,issued]
  simp only [caller,gated,z,Events.plan,begin_run,boundary_word,game,job,Events.next,
    ← pass_iff u w]
  cases eq : (cfg u).pass w <;> rfl

theorem next_pair (w : Nat) (pass : w < 2^29) :
    (caller u base).next (pair w) = some (k,.full) := by
  have z : issued (Events.plan (cfg u) turns) (hist w) =
      Events.plan (cfg u) turns [] := by simp [hist,issued]
  have y : (cfg u).pass w = true := (pass_iff u w).mpr pass
  have bd : boundary (cfg u) turns (pair w) = none := by
    rw [pair,boundary,boundary_word,ite_eq_left y]
    rfl
  have ver : verified (cfg u) turns (pair w) = some ⟨0,w,(win w).history⟩ := by
    rw [pair,verified,boundary_word,ite_eq_left y]
    rfl
  have zz : issued (Events.plan (cfg u) turns) (pair w) =
      Events.plan (cfg u) turns (hist w) ++ Events.plan (cfg u) turns [] := by
    rw [pair,issued,z]
  simp only [caller,gated,zz,Events.plan,begin_run,boundary_word,game,job,Events.next,
    bd,ver,unlock,y,↓reduceIte,Option.bind_eq_bind,Option.bind]
  rfl

theorem halt (w : Nat) (q : Nat × NativeSampler.LookupWork.Pair) :
    (caller u base).next ((k,.lookup q)::pair w) = none := by
  simp only [caller,gated,game,job,Events.next,boundary,verified,Option.bind_eq_bind,
    Option.bind,ite_self]

def address0 (e : Nat) : Cell e := (root e u k,0)

def fork (e : Nat) (hit reject : A) : Split e A :=
  .test (address0 u e) (2^29) (.leaf hit) (.leaf reject)

private theorem reveal_probe (f : Table e) :
    replyAt (caller u base) f k .probe = .word (read f (address0 u e)).val := by
  change Visible.word (stream (tableHash f) u k 0 0).val = _
  rw [(lookup_prefix f u k).1]
  rfl

private theorem reveal_lookup (f : Table e) :
    replyAt (caller u base) f k .full =
      .lookup ((read f (address0 u e)).val,lookup (stream (tableHash f) u k)) := by
  change Visible.lookup ((stream (tableHash f) u k 0 0).val,lookup (stream (tableHash f) u k)) = _
  rw [(lookup_prefix f u k).1]
  rfl

def finalLog (w : Nat) (q : NativeSampler.LookupWork.Pair) : Seen Worker.Key :=
  (k,.lookup (w,q)) :: pair w

/-- The same root supplies search, finalizer and full read. No assumption
about either six-word sample is needed if the label ignores them. The
two-turn schedule joins early on a miss, which produces no full read. -/
theorem classify (e : Nat) (label : Seen Worker.Key → B) (rel : A → B → Prop)
    (hit reject : A)
    (won : ∀ w, w < 2^29 → ∀ q, rel hit (label (finalLog w q)))
    (lost : ∀ w, 2^29 ≤ w → w < limit → rel reject (label (hist w))) :
    Certified (caller u base) label rel (fork u e hit reject) := by
  unfold Certified
  have fuel : (caller u base).fuel = (2^64 - 3) + 1 + 1 + 1 := by
    change (cfg u).fuel + 1 = _
    rw [Config.fuel,show (cfg u).size = 1 from rfl,Nat.one_mul,
      show (cfg u).cap = NativeWorkSchedule.limit from rfl]
    decide +kernel
  rw [fuel]
  refine .step k .probe (fun _ _ => start u base) ?_
  simp only [reveal_probe]
  apply Tracks.branch
  · have good (f : Table e) (hf : ((Box.start e).cut (address0 u e) (2^29) true).Holds f) :
        (read f (address0 u e)).val < 2^29 :=
      of_decide_eq_true (((Box.start e).split _ _ _ f).mp hf).2
    refine .step k .probe (fun f hf => (next_word u base _).trans (ite_eq_left (good f hf))) ?_
    simp only [reveal_probe]
    refine .step k .full (fun f hf => next_pair u base _ (good f hf)) ?_
    simp only [reveal_lookup]
    exact .stop (fun f _ => Or.inr (halt u base _ _)) (fun f hf => won _ (good f hf) _)
  · have bad (f : Table e) (hf : ((Box.start e).cut (address0 u e) (2^29) false).Holds f) :
        ¬ (read f (address0 u e)).val < 2^29 :=
      of_decide_eq_false (((Box.start e).split _ _ _ f).mp hf).2
    exact .stop (fun f hf => Or.inr ((next_word u base _).trans (ite_eq_right (bad f hf))))
      (fun f hf => lost _ (Nat.le_of_not_gt (bad f hf)) (read f (address0 u e)).isLt)

def completeGate : Seen Worker.Key → Bool
  | [(_, .lookup (w,_)),(_, .word v),(_, .word z)] =>
      w == v && v == z && (cfg u).pass z
  | _ => false

theorem gate (e : Nat) : Certified (caller u base) (completeGate u) Eq (fork u e true false) :=
  classify u base e _ _ _ _ (fun w h q => by
    simp [completeGate,finalLog,pair,hist,(pass_iff u w).mpr h]) (fun _ _ _ => rfl)

theorem count_gate (e : Nat) :
    (fork u e true false).count true 1 = 2^29 ∧
    (fork u e true false).count false 1 = 7 * 2^29 := by
  simp [fork,Split.count,Split.tally,Box.volume,Box.start,Box.cut,Band.size,Band.keep,
    Band.all,den,NativeSampler.limit]

theorem gate_mass (e : Nat) :
    (univ.filter fun f => completeGate u (tablePlay e (caller u base) f) = true).card * 8 =
      Fintype.card (Table e) := by
  have h := (gate u base e).exact true 1 (by simp [fork,Split.depth])
  rw [(count_gate u e).1,show den 1 = 8 * 2^29 by unfold den NativeSampler.limit; decide,
    ← Nat.mul_assoc,Nat.mul_comm (2^29)] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2:Nat)^29) h.symm

/-- LE32 seed in the secondary verification row, nonce zero. -/
def secondary : RetainedEpilogue.Unified.Seed :=
  ⟨#[133657121,3476106188,2628808686,3830323911,698503956,1429218590,1324945272,2641529084]⟩

/-- The eight output words from secondary/verification.bin, followed
by controls for the issued word and the strict endpoint. -/
theorem secondary_record :
    List.ofFn (Statement.workSeed secondary 0 0) =
      [382661363,359883470,779102628,4281266752,1799910185,3593984607,3256765839,3892992878] ∧
    RecordedRun.accept (cfg (Statement.digest secondary)) (events 382661363) 0 = true ∧
    RecordedRun.accept (cfg (Statement.digest secondary)) (events 536870912) 0 = false := by
  decide +kernel

theorem secondary_word : work (Statement.result secondary 0 0) = 382661363 := by
  have hash : (Statement.workSeed secondary 0 0 0).toNat = 382661363 := by decide +kernel
  rw [work,Statement.concrete]
  exact hash

attribute [local irreducible] Statement.hash Blake.hashes secondary
theorem secondary_fixed :
    completeGate (Statement.digest secondary) (fixed (caller (Statement.digest secondary) base)) =
      true := by
  have hh := (gate (Statement.digest secondary) base 0).fixedResult
  have raw : (read (pin 0 Statement.hash) (address0 (Statement.digest secondary) 0)).val =
      382661363 := by
    rw [← secondary_word]
    have nonce : k = Statement.nonce 0 0 := by apply Fin.ext; decide +kernel
    unfold read address0
    dsimp only
    rw [nonce]
    unfold Statement.result
    rw [← (lookup_prefix (pin 0 Statement.hash) (Statement.digest secondary) (Statement.nonce 0 0)).1,pinned]
    rfl
  rw [← hh,fork,Split.eval,raw,ite_eq_left (by decide : 382661363 < 2^29)]
  rfl

/-- Local use of the gate for the actual public comparison. The success
condition asks for preservation of three input fields over all successful
continuations. A miss is left uncredited. No published result is presumed. -/
theorem public_branch {C L : Type} (e : Nat) (v : NativeReceiptBudget.Release)
    (addr : NativeChain.Boundary.Hash) (seed : C → Digest)
    (bases : C → Scenario Worker.Key K) (tag : C → L) (c : C)
    (stable : ∀ w, w < 2^29 → ∀ q, SamePublic
      ((bases c).finish (fixed (caller (seed c) (bases c))))
      ((bases c).finish (finalLog w q))) :
    let g := fun z => game (seed z) (bases z)
    let p := fun z => Events.plan (cfg (seed z)) turns
    Certified (TableMass.stopped g p c) (OptimalSwitch.publicAt v addr g p tag c) Reports
      (Retry.search 3 (OptimalSwitch.fixedAt v addr g p tag c) [address0 (seed c) e]) := by
  intro g p
  refine classify (seed c) (bases c) e (OptimalSwitch.publicAt v addr g p tag c)
    Reports (OptimalSwitch.fixedAt v addr g p tag c) none ?_ ?_
  · intro w pass q _
    exact public_congr v addr g p tag c (fixed (caller (seed c) (bases c))) (finalLog w q)
      (stable w pass q)
  · intro _ _ _ no
    exact (no rfl).elim

/-- Arithmetic checks of raw-key aliasing, strict endpoints, distinct
nonces, and the independent base guard. Repeated probes do not square
the acceptance fraction. -/
theorem controls :
    let u := Statement.digest secondary
    let a := address0 u 0
    let b := (root 0 u (Worker.encode 1), (0 : Fin 8))
    let probe := fun i => Split.test i (2^29) (.leaf true) (.leaf false)
    let repeatKey := Split.test a (2^29) (probe a) (.leaf false)
    let freshKey := Split.test a (2^29) (probe b) (.leaf false)
    let narrow := Split.test a (2^29) (Split.test a (2^27) (.leaf false) (.leaf true))
      (.leaf false)
    repeatKey.count true 2 = 2^61 ∧ freshKey.count true 2 = 2^58 ∧
    narrow.count true 2 = 3 * 2^59 ∧
    (fork u 0 true false).count false 1 = 3758096384 ∧
    check {()} (fun _ => some 0) (fun _ => fork u 0 (some 0) (some 0)) 1 0
      30084127145704030207 = true ∧
    check {()} (fun _ => some 0) (fun _ => fork u 0 (some 0) none) 1 0 0 = false := by
  decide +kernel

end Serial

/-- The existing nonpublishing two-coin client fixes the three fields.
This works for every raw key bound, independently of its observed words. -/
theorem frozen_example (e : Nat) (valid : NativeChain.Digest → Prop) :
    let v := ReleaseReadback.model valid
    DecisionTransfer.shortfall
      (SwitchCoupling.fixedTicket ReleaseChecks.coins e v V33.Guest.key ReleaseChecks.game
        ReleaseChecks.plans ReleaseChecks.tag)
      (SwitchCoupling.tableTicket ReleaseChecks.coins e v V33.Guest.key ReleaseChecks.game
        ReleaseChecks.plans ReleaseChecks.tag) = 0 :=
  frozen _ _ _ _ _ _ e (fun _ _ _ => ⟨rfl,rfl,rfl⟩)

#print axioms Cell
#print axioms read
#print axioms den
#print axioms Band
#print axioms Band.all
#print axioms Band.size
#print axioms Band.has
#print axioms Band.keep
#print axioms Band.words
#print axioms Band.card
#print axioms Box
#print axioms Box.start
#print axioms Box.cut
#print axioms Box.Holds
#print axioms Box.split
#print axioms Box.volume
#print axioms Box.rows
#print axioms Box.start_rows
#print axioms Box.rows_card
#print axioms Box.table_card
#print axioms Box.volume_eq
#print axioms Split
#print axioms Split.depth
#print axioms Split.eval
#print axioms Split.tally
#print axioms Split.count
#print axioms Split.tally_eq
#print axioms Split.count_eq
#print axioms replyAt
#print axioms Tracks
#print axioms Tracks.sound
#print axioms Certified
#print axioms Certified.table
#print axioms pin_play
#print axioms Certified.fixedResult
#print axioms Certified.exact
#print axioms Reports
#print axioms Certified.reports
#print axioms upper
#print axioms check
#print axioms Ticket
#print axioms ticket_lower
#print axioms shortfall_le
#print axioms rescale
#print axioms budget
#print axioms receipt_140
#print axioms SamePublic
#print axioms public_congr
#print axioms frozen
#print axioms Retry.search
#print axioms Retry.failed
#print axioms Retry.miss
#print axioms Retry.failed_eq
#print axioms Retry.shortfall
#print axioms Retry.budget
#print axioms Retry.priced
#print axioms Retry.prices
#print axioms Serial.pool
#print axioms Serial.cfg
#print axioms Serial.k
#print axioms Serial.events
#print axioms Serial.turns
#print axioms Serial.game
#print axioms Serial.caller
#print axioms Serial.hist
#print axioms Serial.pair
#print axioms Serial.pass_iff
#print axioms Serial.begin_run
#print axioms Serial.win
#print axioms Serial.miss
#print axioms Serial.boundary_word
#print axioms Serial.start
#print axioms Serial.next_word
#print axioms Serial.next_pair
#print axioms Serial.halt
#print axioms Serial.address0
#print axioms Serial.fork
#print axioms Serial.finalLog
#print axioms Serial.classify
#print axioms Serial.completeGate
#print axioms Serial.gate
#print axioms Serial.count_gate
#print axioms Serial.gate_mass
#print axioms Serial.secondary
#print axioms Serial.secondary_record
#print axioms Serial.secondary_word
#print axioms Serial.secondary_fixed
#print axioms Serial.public_branch
#print axioms Serial.controls
#print axioms frozen_example

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.PublicMass
