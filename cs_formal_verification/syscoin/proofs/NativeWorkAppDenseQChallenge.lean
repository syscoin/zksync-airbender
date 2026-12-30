import NativeUnwind
import NativeWorkAppDenseVisitReceipt

/-!
Two deterministic interfaces for an analysis with classical outputs.

* A false outer return with a supplied projection has a unique accounting
  label. A missing opening is indexed by its actual depth, even when
  the same image or public receipt recurs.
* The standalone first WHIR correction gives a predicate on one physical
  ordinary key and its full reply. The catalogue for each key is fixed
  outside the oracle experiment. A selected prefix outside the catalogue
  is visible as a separate case.

The quantum measure-and-reprogram theorem is external. No quantum state,
measurement, or real-to-ideal comparison is postulated here.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

namespace NativeChain.FF09Charge

variable {K : Type} {c : Checks} {p : Projection K} {root node : K}

/-- A certified route has an opening at every strictly earlier depth. -/
theorem earlier {d : Nat} (path : Below c p root d node) :
    ∀ {i : Nat} {v : K}, i < d → atDepth p i root = some v → Opens c p v := by
  induction path with
  | top _ =>
    intro i v lt _
    exact (Nat.not_lt_zero _ lt).elim
  | @step parent child s l im n total k prior read link inner ih =>
    intro i v lt atV
    by_cases eq : i = k
    · subst i
      have same : parent = v := Option.some.inj (prior.current.symm.trans atV)
      subst v
      exact .parent read link inner
    · exact ih (by omega : i < k) atV

def Gap (c : Checks) (p : Projection K) (root : K) (d : Fin 10) : Prop :=
  ∃ v, Below c p root d.val v ∧
    (p.receipt root).statement = (p.receipt v).statement ∧
    p.admitted v ∧ ¬ Opens c p v

theorem gap_unique {i j : Fin 10} (a : Gap c p root i) (b : Gap c p root j) : i = j := by
  obtain ⟨u,hu,_,_,noU⟩ := a
  obtain ⟨v,hv,_,_,noV⟩ := b
  exact Fin.ext (Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => noV (earlier hu lt hv.current))
    (Nat.le_of_not_lt fun lt => noU (earlier hv lt hu.current)))

theorem missing_iff : Missing c p root ↔ ∃! d : Fin 10, Gap c p root d := by
  constructor
  · rintro ⟨d,v,path,lt,_,eq,adm,no⟩
    have h : Gap c p root ⟨d,lt⟩ := ⟨v,path,eq,adm,no⟩
    exact ⟨_,h,fun _ g => gap_unique g h⟩
  · rintro ⟨d,⟨v,path,eq,adm,no⟩,_⟩
    exact ⟨d.val,v,path,d.isLt,path.current,eq,adm,no⟩

inductive Label where
  | opening (depth : Fin 10)
  | image
  | application

/-- Opening takes precedence over image binding, then application validity. -/
def Charge (c : Checks) (p : Projection K) (root : K)
    (app unrolled bridge unified : Digest) (artifact : NC1.Regs) (count : Nat)
    (valid : Digest → Prop) : Label → Prop
  | .opening d => Gap c p root d
  | .image => ¬ Missing c p root ∧
      Collision c (trusted app unrolled bridge unified) p root
  | .application => ¬ Missing c p root ∧
      ¬ Collision c (trusted app unrolled bridge unified) p root ∧
      BaseChecked c app (p.receipt root).statement ∧
      ¬ valid (p.receipt root).statement ∧
      Complete c (trusted app unrolled bridge unified) p root artifact count

theorem charge_unique {app unrolled bridge unified claim : Digest}
    {artifact r : NC1.Regs} {count : Nat} {valid : Digest → Prop}
    (adm : p.admitted root)
    (expected : (p.receipt root).digest = c.hash (trusted app unrolled bridge unified))
    (statement : (p.receipt root).statement = claim)
    (counter : NC1.decode (p.receipt root).wire = some (r,count))
    (profile : matchesProfile artifact r) (wrong : ¬ valid claim) :
    ∃! a, Charge c p root app unrolled bridge unified artifact count valid a := by
  by_cases miss : Missing c p root
  · obtain ⟨d,h,uniq⟩ := missing_iff.mp miss
    refine ⟨.opening d,h,?_⟩
    intro a ha
    cases a with
    | opening i => exact congrArg Label.opening (uniq i ha)
    | image => exact (ha.1 miss).elim
    | application => exact (ha.1 miss).elim
  have clean : ∀ d, ¬ Gap c p root d := fun d h =>
    miss (missing_iff.mpr ⟨d,h,fun _ g => gap_unique g h⟩)
  by_cases clash : Collision c (trusted app unrolled bridge unified) p root
  · refine ⟨.image,⟨miss,clash⟩,?_⟩
    intro a ha
    cases a with
    | opening i => exact (clean i ha).elim
    | image => rfl
    | application => exact (ha.2.1 clash).elim
  have good := ((outer_alternatives adm expected statement counter profile).resolve_left
    miss).resolve_left clash
  have base : BaseChecked c app (p.receipt root).statement := statement.symm ▸ good.1
  have bad : ¬ valid (p.receipt root).statement := statement.symm ▸ wrong
  refine ⟨.application,⟨miss,clash,base,bad,good.2⟩,?_⟩
  intro a ha
  cases a with
  | opening i => exact (clean i ha).elim
  | image => exact (clash ha.2).elim
  | application => rfl

#print axioms earlier
#print axioms Gap
#print axioms gap_unique
#print axioms missing_iff
#print axioms Label
#print axioms Charge
#print axioms charge_unique

end NativeChain.FF09Charge

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQChallenge

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact
open Polynomial
open NativeSampler.DrawLayout (Digest)
open NativeSampler.DrawLayout.Paired (Key link digest_size)
open DenseDispatch (Oracle concrete)
open DenseDomain (oracle)
open DenseVisitLabels (Offer combine values)
open DenseVisitChain (root)
open DenseVisitReceipt (compatible)
open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseBaseError (capOf conflict)
open DenseBatch (gamma)
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Fintype.card
attribute [local irreducible] DensePrefixForms.affine NativeSampler.support
attribute [local irreducible] DenseFramePath.request DenseVisitChain.root
attribute [local irreducible] DenseLinks.path DenseLinks.block
attribute [local irreducible] DenseVisitLabels.combine DenseDomain.restrict
attribute [local irreducible] DenseWhir.replay DenseBaseError.capOf DenseBaseError.conflict

noncomputable section

variable {m : Nat}

/-- K_0 is the ten-word request of the selected offer.
    K_31 is the eight-word output of block 30, before the correction reply. -/
def terminal (m : Nat) (H : Oracle) (o : Offer) : Key m :=
  link m (fun i => (DenseLinks.block H (root o) 30 i).toFin)

theorem terminal_address (m : Nat) (H : Oracle) (o : Offer) :
    DenseDomain.address (terminal m H o) = DenseLinks.path H (root o) 31 := by
  rw [show 31 = 30 + 1 by rfl,DenseLinks.path,terminal,DenseLinks.block]
  exact DenseLinks.child m (fun i => (H (DenseLinks.path H (root o) 30) i).toFin)

/-- A reply is a whole digest even though the correction reads six lanes. -/
def raw (d : Digest) : List Nat :=
  List.ofFn fun i : Fin 6 => (d (DenseSixCells.lane i)).val

theorem read_raw (t : Blocks.Table m) (o : Offer) :
    raw (t (terminal m (oracle t) o)) =
      DenseSixCells.value (oracle t) (DenseLinks.path (oracle t) (root o) 31) := by
  rw [← terminal_address m]
  exact congrArg (fun f : Fin 6 → Nat => List.ofFn f) (funext fun i =>
    congrArg (fun w : NC4.Sidecar.Word => w.toNat)
      (DenseDomain.read t (terminal m (oracle t) o) (DenseSixCells.lane i)).symm)

attribute [local irreducible] NativeSampler.limit
abbrev Tail := NativeSampler.DrawLayout.Word × NativeSampler.DrawLayout.Word

def splitReply (d : Digest) : List Nat × Tail := (raw d,d 6,d 7)

theorem split_injective : Function.Injective splitReply := by
  intro d e eq
  unfold splitReply at eq
  obtain ⟨six,tail⟩ := Prod.mk.inj eq
  unfold raw at six
  obtain ⟨sixth,seventh⟩ := Prod.mk.inj tail
  have lanes := List.ofFn_injective six
  funext j
  by_cases lt : j.val < 6
  · exact Fin.ext (congrFun lanes ⟨j.val,lt⟩)
  · have cases78 : j = 6 ∨ j = 7 := by
      have h : j.val = 6 ∨ j.val = 7 := by omega
      exact h.imp (fun h6 => Fin.ext h6) (fun h7 => Fin.ext h7)
    rcases cases78 with rfl | rfl
    · exact sixth
    · exact seventh

def replies (B : Finset (List Nat)) : Finset Digest :=
  univ.filter fun d => raw d ∈ B

theorem raw_supported (d : Digest) : raw d ∈ NativeSampler.support NativeSampler.limit := by
  let a : NativeSampler.Draw NativeSampler.limit := fun i => d (DenseSixCells.lane i)
  change NativeSampler.words a ∈ NativeSampler.support NativeSampler.limit
  rw [NativeSampler.support]
  exact mem_image_of_mem _ (mem_univ a)

private theorem tail_generic (n : Nat) : Nat.card (Fin n × Fin n) = n*n := by
  simp only [Nat.card_prod,Nat.card_fin]

theorem tail_size : Fintype.card Tail = 2^64 := by
  rw [← Nat.card_eq_fintype_card,tail_generic]
  decide +kernel

/-- Every legal six-word string has all two-word completions. -/
theorem reply_exact (B : Finset (List Nat))
    (valid : B ⊆ NativeSampler.support NativeSampler.limit) :
    (replies B).card * 2^192 = B.card * Fintype.card Digest := by
  have full : (replies B).image splitReply = B ×ˢ (univ : Finset Tail) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨d,mem,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨(mem_filter.mp mem).2,mem_univ _⟩
    · intro hz
      obtain ⟨xs,l,r⟩ := z
      have mem : xs ∈ B := (mem_product.mp hz).1
      have legal := valid mem
      rw [NativeSampler.support] at legal
      obtain ⟨a,_,ha⟩ := mem_image.mp legal
      let d : Digest := fun i =>
        if h : i.val < 6 then a ⟨i.val,h⟩ else if i.val = 6 then l else r
      have proj : raw d = xs := by
        refine Eq.trans ?_ ha
        unfold raw NativeSampler.words
        apply congrArg (fun f : Fin 6 → Nat => List.ofFn f)
        funext i
        simp only [d,DenseSixCells.lane,dite_eq_left i.isLt]
      have eq : splitReply d = (xs,l,r) := by
        exact Prod.ext proj (Prod.ext rfl rfl)
      have hd : raw d ∈ B := by rw [proj]; exact mem
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,eq⟩
  have cards := congrArg Finset.card full
  rw [card_image_of_injective _ split_injective,card_product,card_univ,tail_size] at cards
  rw [cards,Nat.mul_assoc,digest_size,← Nat.pow_add]

/-- Algebraic interpretation of the predicate on the ideal digest.
    No concrete verifier recording occurs in this equivalence. -/
def line (o : Offer) :=
  DensePrefixForms.affine o.jobs o.view o.external (o.words.take 9452)

theorem affine_degree (o : Offer) : (line o).natDegree ≤ 1 := by
  rw [line,DensePrefixForms.affine]
  apply Polynomial.natDegree_add_le_of_degree_le
  · rw [Polynomial.natDegree_C]
    decide
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

theorem root_iff (o : Offer) (d : Digest) :
    raw d ∈ values o ↔
      line o ≠ 0 ∧ (line o).eval (Native.point (raw d)) = 0 := by
  change raw d ∈ DensePrefixSets.exceptional 1 (line o) ↔ _
  rw [DensePrefixSets.exceptional]
  split
  · rename_i ok
    rw [NativeSampler.Residue.PolynomialMass.hits,mem_filter]
    exact ⟨fun h => ⟨ok.1,h.2⟩,fun h => ⟨raw_supported d,h.2⟩⟩
  · rename_i no
    constructor
    · intro h
      simp at h
    · intro h
      exact (no ⟨h.1,affine_degree o⟩).elim

theorem legal_values (o : Offer) : values o ⊆ NativeSampler.support NativeSampler.limit := by
  change DensePrefixSets.exceptional 1 (line o) ⊆ _
  rw [DensePrefixSets.exceptional]
  split
  · rw [NativeSampler.Residue.PolynomialMass.hits]
    exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- The finite predicate for a challenge supplied after the simulator
    has output k. The catalogue has no table, history or reply argument. -/
def target (book : Key m → List Offer) (k : Key m) := replies (combine (book k))

theorem target_iff (book : Key m → List Offer) (k : Key m) (d : Digest) :
    d ∈ target book k ↔ ∃ o ∈ book k,
      line o ≠ 0 ∧ (line o).eval (Native.point (raw d)) = 0 := by
  simp only [target,replies,mem_filter,mem_univ,true_and,DenseVisitLabels.members,root_iff]

theorem target_exact (book : Key m → List Offer) (k : Key m) :
    (target book k).card * 2^192 = (combine (book k)).card * Fintype.card Digest := by
  apply reply_exact
  intro xs mem
  obtain ⟨o,_,ho⟩ := DenseVisitLabels.members.mp mem
  exact legal_values o ho

theorem target_count (book : Key m → List Offer) (k : Key m) :
    (target book k).card * 2^192 ≤
      729 * (book k).length * Fintype.card Digest :=
  (target_exact book k).le.trans (Nat.mul_le_mul_right _ (DenseVisitLabels.size (book k)))

/-- Neither nonce limb nor any later byte needs to agree. -/
def agrees (a o : Offer) : Prop :=
  a.jobs = o.jobs ∧ a.view = o.view ∧ a.external = o.external ∧
    a.words.take 9452 = o.words.take 9452

theorem equal_values {a o : Offer} (ok : agrees a o) : values a = values o := by
  rcases a with ⟨j,v,e,x⟩
  rcases o with ⟨j',v',e',y⟩
  change j = j' ∧ v = v' ∧ e = e' ∧ x.take 9452 = y.take 9452 at ok
  obtain ⟨rfl,rfl,rfl,cut⟩ := ok
  exact DenseVisitLabels.same_prefix cut

/-- Direct algebraic specialization for an ordinary table. No assumption
    about the order of oracle queries made by the selecting algorithm. -/
theorem cancellation (book : Key m → List Offer) (t : Blocks.Table m) (o : Offer)
    (listed : ∃ a ∈ book (terminal m (oracle t) o), agrees a o)
    (nz : line o ≠ 0)
    (zero : (line o).eval (Native.point (DenseSixCells.value (oracle t)
      (DenseLinks.path (oracle t) (root o) 31))) = 0) :
    t (terminal m (oracle t) o) ∈ target book (terminal m (oracle t) o) := by
  obtain ⟨a,mem,eq⟩ := listed
  refine mem_filter.mpr ⟨mem_univ _,DenseVisitLabels.members.mpr ⟨a,mem,?_⟩⟩
  rw [equal_values eq,root_iff,read_raw]
  exact ⟨nz,zero⟩

/-- The final classical output may be chosen adaptively. This statement
    only uses compatibility of that output with the particular table. -/
theorem selected (t : Blocks.Table m) (o : Offer)
    (hit : compatible (DenseJournal.fixed o) (oracle t)) :
    raw (t (terminal m (oracle t) o)) ∈ values o := by
  rw [read_raw]
  exact DenseVisitReceipt.loss hit

theorem covered (book : Key m → List Offer) (t : Blocks.Table m) (o : Offer)
    (hit : compatible (DenseJournal.fixed o) (oracle t))
    (listed : ∃ a ∈ book (terminal m (oracle t) o), agrees a o) :
    t (terminal m (oracle t) o) ∈ target book (terminal m (oracle t) o) := by
  obtain ⟨a,mem,eq⟩ := listed
  refine mem_filter.mpr ⟨mem_univ _,DenseVisitLabels.members.mpr ⟨a,mem,?_⟩⟩
  rw [equal_values eq]
  exact selected t o hit

/-- Pointwise event inclusion with the exact omitted part. A catalogue
    may also cover an unlisted offer by containing its actual raw sample. -/
theorem omitted (book : Key m → List Offer) (t : Blocks.Table m) (o : Offer)
    (hit : compatible (DenseJournal.fixed o) (oracle t)) :
    let k := terminal m (oracle t) o
    t k ∈ target book k ∨
      ((∀ a ∈ book k, ¬ agrees a o) ∧ raw (t k) ∈ values o \ combine (book k)) := by
  let k := terminal m (oracle t) o
  by_cases h : t k ∈ target book k
  · exact .inl h
  refine .inr ⟨fun a mem eq => h (covered book t o hit ⟨a,mem,eq⟩),
    mem_sdiff.mpr ⟨selected t o hit,?_⟩⟩
  exact fun mem => h (mem_filter.mpr ⟨mem_univ _,mem⟩)

theorem single (t : Blocks.Table m) (a o : Offer) (eq : agrees a o)
    (hit : compatible (DenseJournal.fixed o) (oracle t)) :
    t (terminal m (oracle t) o) ∈ replies (values a) ∧
    (replies (values a)).card * 2^192 ≤ 729 * Fintype.card Digest := by
  constructor
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [equal_values eq]
    exact selected t o hit
  · exact (reply_exact _ (legal_values a)).le.trans (Nat.mul_le_mul_right _
      (DensePrefixSets.sizes a.jobs a.view a.external a.words).2.2)

/-- Specialization to the deterministic verifier. Restriction of the
    concrete function supplies one table only. -/
theorem received (m : Nat) {v : View} {e ref tape calls reads actions : Words}
    {u : Fold} {s : Session} (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (clear : DenseKeptTransfer.clears s jobs) :
    v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    (let t := DenseDomain.restrict m concrete
     let o : Offer := ⟨jobs,v,e,tape⟩
     raw (t (terminal m (oracle t) o)) ∈ values o) := by
  by_cases cap : v.init = capOf jobs
  · by_cases clash : conflict jobs s.next (gamma s.foldSeed) s.opening
    · exact .inr (.inl clash)
    · refine .inr (.inr (selected (DenseDomain.restrict m concrete) ⟨jobs,v,e,tape⟩ ?_))
      exact ⟨jobs,v,e,ref,tape,calls,reads,actions,u,s,h,⟨rfl,rfl,rfl,rfl⟩,
        DenseVisitReceipt.concrete_chain h m,cap,clash,clear⟩
  · exact .inl cap

#print axioms terminal
#print axioms terminal_address
#print axioms raw
#print axioms read_raw
#print axioms Tail
#print axioms splitReply
#print axioms split_injective
#print axioms replies
#print axioms raw_supported
#print axioms tail_size
#print axioms reply_exact
#print axioms line
#print axioms affine_degree
#print axioms root_iff
#print axioms legal_values
#print axioms target
#print axioms target_iff
#print axioms target_exact
#print axioms target_count
#print axioms agrees
#print axioms equal_values
#print axioms cancellation
#print axioms selected
#print axioms covered
#print axioms omitted
#print axioms single
#print axioms received

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQChallenge
