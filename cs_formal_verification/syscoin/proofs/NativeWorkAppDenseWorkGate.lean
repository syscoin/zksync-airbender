import NativeWorkQuantumConcreteGate
import NativeWorkAppDenseMix
import NativeWorkAppDenseFrameJournal

/-!
The worker, its verifier and ordinary calls can all read the same words.
Use one replacement on the original bounded table, keyed by its precise
word sequence. The permutation experiment in this file uses independent
uniform answers elsewhere. No such independence is asserted of the
concrete hash. The concrete run identity below is deterministic.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16384
noncomputable section

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkGate
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NativeSampler.DrawLayout (Digest Nonce)
open NativeSampler.DrawLayout.Paired (Key unpack)
open Blocks (pin)
open Blocks.WorkQuantum.BlockStar (Query slot)
open DenseDispatch (Oracle concrete)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card Blake.hashes Statement.hash
attribute [local irreducible] DenseMix.run DenseExposure.seen DenseDomain.domain
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance DenseWorkers.move

variable {e : Nat}

def site (e : Nat) : Query → Key e
  | .inl d => NativeSampler.DrawLayout.Paired.link e d
  | .inr p => NativeSampler.DrawLayout.Paired.root e p.1 p.2

theorem same_words (e : Nat) (j : Query) :
    unpack (site e j) = unpack (slot j) := by
  cases j <;> simp only [site,slot,NativeSampler.DrawLayout.Paired.link,
    NativeSampler.DrawLayout.Paired.root,NativeSampler.DrawLayout.Paired.recover]

theorem unique (e : Nat) : Function.Injective (site e) := by
  intro j k h
  apply Blocks.WorkQuantum.BlockStar.slot_inj
  apply Blocks.WorkQuantum.unpack_injective
  rw [← same_words e,← same_words e k,h]

def candidate (seed : Seed) (lo hi : Word) : Query :=
  .inr (Statement.digest seed,Statement.nonce lo hi)

def digestLink (seed : Seed) : Query := .inl (Statement.digest seed)

theorem candidate_input (seed : Seed) (lo hi : Word) :
    DenseDomain.address (site e (candidate seed lo hi)) = List.ofFn seed ++ [lo,hi] := by
  rw [DenseDomain.address,candidate,site,NativeSampler.DrawLayout.Paired.root,
    NativeSampler.DrawLayout.Paired.recover,Statement.input]

theorem link_input (seed : Seed) :
    DenseDomain.address (site e (digestLink seed)) = List.ofFn seed := by
  rw [DenseDomain.address,digestLink,site,NativeSampler.DrawLayout.Paired.link,
    NativeSampler.DrawLayout.Paired.recover,List.map_ofFn]
  rfl

theorem dispatch_input (c : DenseDispatch.Input) (n : Nat) :
    DenseDispatch.key c n =
      DenseDomain.address (site e (candidate c.seed (DenseDispatch.low n) (DenseDispatch.high n))) :=
  (candidate_input ..).symm

/-- The physical seed value and the address are linked even for a probe
that will be discarded. No successful search is required. -/
def actual (j : Query) := Blocks.WorkQuantum.ConcreteGate.response j

theorem pinned (e : Nat) (j : Query) : pin e Statement.hash (site e j) = actual j := by
  rw [actual,Blocks.WorkQuantum.ConcreteGate.response_eq,pin,pin,same_words]

theorem candidate_value (s : Seed) (lo hi : Word) :
    actual (candidate s lo hi) = Statement.digest (Statement.workSeed s lo hi) := by
  rw [← pinned 0,pin,Statement.hash]
  change Statement.digest (Blake.hashes.hash (DenseDomain.address
    (site 0 (candidate s lo hi)))) = _
  rw [candidate_input,Statement.workSeed]

theorem link_value (s : Seed) :
    actual (digestLink s) = Statement.digest (Blake.hashes.hash (List.ofFn s)) := by
  rw [← pinned 0,pin,Statement.hash]
  change Statement.digest (Blake.hashes.hash (DenseDomain.address (site 0 (digestLink s)))) = _
  rw [link_input]

/-- The choice in this finite description recovers a unique typed input.
It cannot be influenced by a previously returned value. -/
def replace (f : Blocks.Table e) (t : Query → Digest) : Blocks.Table e := fun k =>
  if h : ∃ j, site e j = k then t (Classical.choose h) else f k

theorem at_site (f : Blocks.Table e) (t : Query → Digest) (j : Query) :
    replace f t (site e j) = t j := by
  have h : ∃ i, site e i = site e j := ⟨j,rfl⟩
  rw [replace,dite_eq_left h,unique e (Classical.choose_spec h)]

theorem other (f : Blocks.Table e) (t : Query → Digest) (k : Key e)
    (outside : ∀ j, site e j ≠ k) : replace f t k = f k := by
  rw [replace,dite_eq_right (not_exists.mpr outside)]

theorem restore (f : Blocks.Table e) : replace f (fun j => f (site e j)) = f := by
  funext k
  unfold replace
  split
  · rename_i h
    exact congrArg f (Classical.choose_spec h)
  · rfl

theorem concrete_table (e : Nat) :
    replace (pin e Statement.hash) actual = pin e Statement.hash := by
  rw [← (show (fun j => pin e Statement.hash (site e j)) = actual from funext (pinned e))]
  exact restore _

theorem at_candidate (f : Blocks.Table e) (t : Query → Digest) (s : Seed) (lo hi : Word) (i : Fin 8) :
    DenseDomain.oracle (replace f t) (List.ofFn s ++ [lo,hi]) i =
      Statement.asWord (t (candidate s lo hi) i) := by
  rw [← candidate_input (e := e),DenseDomain.read,at_site]

theorem at_link (f : Blocks.Table e) (t : Query → Digest) (s : Seed) (i : Fin 8) :
    DenseDomain.oracle (replace f t) (List.ofFn s) i = Statement.asWord (t (digestLink s) i) := by
  rw [← link_input (e := e),DenseDomain.read,at_site]

theorem all_calls {A : Type} {p : DenseJournal.Call A} (ok : DenseJournal.Checked e p) :
    p (DenseDomain.oracle (replace (pin e Statement.hash) actual)) = p concrete := by
  rw [concrete_table,DenseJournal.agrees ok]
  intro x m
  have mem := ok.bound _ m
  unfold DenseDomain.domain at mem
  obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp mem
  rw [DenseDomain.read,pin,Statement.hash]
  rfl

theorem mixed (p : DenseMix.Policy e) (n : Nat) :
    DenseMix.run p n DenseMix.boot (DenseDomain.oracle (replace (pin e Statement.hash) actual)) =
      DenseMix.run p n DenseMix.boot concrete :=
  all_calls (DenseMix.checked _ _ _)

open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job State)

def replyWords (d : Digest) : Words := List.ofFn fun i => Statement.asWord (d i)

theorem current (s : Seed) (lo hi : Word) :
    replyWords (actual (candidate s lo hi)) = List.ofFn (Statement.workSeed s lo hi) := by
  rw [candidate_value]
  rfl

variable {f : DenseWhir.State} {st ev bs : List NC4.Sparse.Byte}
    {r : ObservationWire.Stream} {u : State} {js : List Job}
    {os : List Observation} {i k : Nat}

/-- Coverage is by issue index, including every losing and discarded candidate.
Only lane zero is exposed by an issue. -/
theorem probe {p : ProbePacket.Packet}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u)
    (eof : ObservationWire.finish r = true) (done : DenseWorkers.done u r.count = true)
    (decoded : ObservationWire.decode bs = some os)
    (atPos : os[i]? = some (.work (.probe k p))) :
    ∃ w : DenseWhir.Work, f.history.reverse[k]? = some w ∧
      let s : Seed := ⟨w.pre.toArray⟩
      let j := candidate s p.lo p.hi
      p.raw = Statement.asWord (actual j 0) ∧
      p.passed = HashRead.passes (Statement.asWord (actual j 0)) w.bits ∧
      DenseDomain.address (site e j) = DenseDispatch.key ⟨s,w.bits⟩ p.value := by
  obtain ⟨w,pos,first,passed,_⟩ :=
    DenseWorkers.stream_candidate plan ok eof done decoded atPos
  refine ⟨w,pos,?_⟩
  intro s j
  unfold j
  rw [candidate_value,candidate_input,ProbePacket.Packet.value,DenseDispatch.key_eq]
  exact ⟨first,passed.trans (congrArg (fun a => HashRead.passes a w.bits) first),rfl⟩

/-- The verifier observes the full reply at exactly the same address.
No second independent answer is sampled at verification. -/
theorem winner {j : Job}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u)
    (eof : ObservationWire.finish r = true) (done : DenseWorkers.done u r.count = true)
    (decoded : ObservationWire.decode bs = some os)
    (atJob : js[k]? = some j) :
    ∃ i p, os[i]? = some (.work (.probe k p)) ∧ p.passed = true ∧
      p.lo = j.key.lo ∧ p.hi = j.key.hi ∧
      (os.flatMap DenseWinners.digestOf)[k]? =
        some (replyWords (actual (candidate j.seed p.lo p.hi))) ∧
      j.digest[0]? = some p.raw ∧
      (∀ m, DenseWinners.Occurs os k j m → m = i) := by
  obtain ⟨ys,h,run,_⟩ := DenseWorkers.exact_stream ok eof done
  cases Option.some.inj (h.symm.trans decoded)
  obtain ⟨i,p,hit,lo,hi,pass,read,head,only⟩ :=
    DenseWinners.same_answer plan run done atJob
  exact ⟨i,p,hit,pass,lo,hi,by rw [current]; exact read,head,only⟩


/-- The executable path starts at a ten-word key and every subsequent
link is a single digest. Both shapes exhaust their respective work
domains, even at nonce zero. -/
theorem seed_of_eight {xs : Words} (h : xs.length = 8) :
    List.ofFn (⟨xs.toArray⟩ : Seed) = xs := by
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
  intro i _ hi
  rw [List.getElem_ofFn,Seed.get,List.getElem?_toArray,List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem covered (e : Nat) (x : Words) (width : x.length = 10 ∨ x.length = 8) :
    ∃ q : Query, DenseDomain.address (site e q) = x := by
  rcases width with h|h
  · have f : (x.take 8).length = 8 := by simp [h]
    have d : (x.drop 8).length = 2 := by simp [h]
    obtain ⟨a,b,tail⟩ := List.length_eq_two.mp d
    refine ⟨candidate ⟨(x.take 8).toArray⟩ a b,?_⟩
    rw [candidate_input,seed_of_eight f,← tail,List.take_append_drop]
  · exact ⟨digestLink ⟨x.toArray⟩,(link_input ..).trans (seed_of_eight h)⟩

theorem frame_sites (jobs : List Job) (obs : List Observation) (root : Words)
    (len : root.length = 10) (n : Nat) (H : Oracle)
    (c : DenseExposure.Cell)
    (m : c ∈ DenseExposure.seen (DenseFrameJournal.run jobs obs root n H).log) :
    c.1.length = 10 ∨ c.1.length = 8 := by
  simp only [DenseFrameJournal.run,DenseExposure.append,mem_union] at m
  rcases m with issued | branch
  · unfold DenseControl.expose at issued
    exact Or.inl (DenseDomain.bounded _ _ _ c issued)
  rw [DenseExposure.seen] at branch
  obtain ⟨r,mem,hit⟩ := mem_biUnion.mp branch
  rw [List.mem_toFinset,DenseLinks.reads,List.mem_map] at mem
  obtain ⟨i,_,rfl⟩ := mem
  rw [DenseExposure.slots] at hit
  obtain ⟨j,_,rfl⟩ := mem_image.mp hit
  cases i with
  | zero => exact Or.inl len
  | succ i => exact Or.inr List.length_ofFn

/-- Even side answers chosen as a function of the entire permutation
family cannot affect this run. This covers every worker read as well
as every link in the requested path. -/
theorem frame_same (jobs : List Job) (obs : List Observation) {root : Words}
    (len : root.length = 10) (n : Nat) (t : Query → Digest) (f g : Blocks.Table e) :
    DenseFrameJournal.run jobs obs root n (DenseDomain.oracle (replace f t)) =
    DenseFrameJournal.run jobs obs root n (DenseDomain.oracle (replace g t)) := by
  rw [DenseJournal.agrees (DenseFrameJournal.checked jobs obs len e n)]
  rintro ⟨x,i⟩ m
  obtain ⟨j,eq⟩ := covered e x (frame_sites jobs obs root len n _ _ m)
  change DenseDomain.oracle (replace g t) x i = DenseDomain.oracle (replace f t) x i
  rw [← eq,DenseDomain.read,DenseDomain.read,at_site,at_site]

open Blocks.WorkQuantum.Bounded.Poly (avg)
open Blocks.ReceiptPort (allowed excluded Tape)

section Means
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem product_mean {A B : Type} [Fintype A] [Fintype B] (g : A × B → R) :
    avg g = avg (fun a => avg (fun b => g (a,b))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    ← sum_mul,mul_inv_rev,mul_assoc]

theorem score_bounds {A : Type} [Fintype A] (f : A → R)
    (bounded : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  let n := (Fintype.card A : R)
  have small : (∑ x, f x) ≤ n := by
    have s := sum_le_sum (s := (univ : Finset A)) (fun i _ => (bounded i).2)
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using s
  refine ⟨div_nonneg (sum_nonneg fun x _ => (bounded x).1) (Nat.cast_nonneg _),?_⟩
  have nz : 0 ≤ n := Nat.cast_nonneg _
  rcases nz.eq_or_lt with h|h
  · change (∑ x, f x) / n ≤ 1
    rw [← h,div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr small

/-- On uniformly sampled tables the replacement preserves the law. The
side table is sampled once and keeps all off-image answers, even when a
computation stops before ever reaching the replacement. -/
theorem independent (score : Blocks.Table e → R) :
    avg (fun t => avg (fun f => score (replace f t))) = avg score := by
  let _ : NeZero NativeSampler.limit := ⟨by unfold NativeSampler.limit; decide⟩
  let g : (Query → Digest) × Blocks.Table e → Blocks.Table e := fun x => replace x.2 x.1
  have add : ∀ x y, g (x+y) = g x + g y := by
    intro x y
    funext k
    change replace (x.2+y.2) (x.1+y.1) k = replace x.2 x.1 k + replace y.2 y.1 k
    unfold replace
    split <;> rfl
  have surj : Function.Surjective g := fun f => ⟨(fun j => f (site e j),f),restore f⟩
  exact (product_mean (fun x => score (g x))).symm.trans
    (Blocks.WorkQuantum.Bounded.Poly.onto g add surj score)

attribute [local irreducible] NativeSampler.limit
-- Retain the product and subtype enumerations used by the cipher law.
-- The application also imports a state transition instance on pairs.
attribute [local instance 2000] instFintypeProd
open Blocks.WorkQuantum.BlockStar (Family AtKey Message)
local instance atKeyFinite (m : Message) : Fintype (AtKey m) :=
  @Subtype.fintype (Blocks.ReceiptPort.Cell → Blocks.ReceiptPort.Cell)
    (fun p => Function.Bijective p ∧ (Blocks.WorkQuantum.BlockStar.Repeated m →
      ∀ x, Blocks.WorkQuantum.BlockStar.InRows (p x) ↔ Blocks.WorkQuantum.BlockStar.InRows x))
    (fun _ => Classical.propDecidable _) inferInstance

local instance familyFinite : Fintype Family := @Pi.instFintype Message AtKey _ _ atKeyFinite

/-- Compare complete answer functions. The caller, including later
choices and the final decision, may be any fixed statistic of the table. -/
theorem work_mean (score : (Query → Digest) → R)
    (bounded : ∀ t, 0 ≤ score t ∧ score t ≤ 1) :
    |avg (fun E : Family => score (Blocks.WorkQuantum.BlockStar.answer E)) - avg score| ≤
      2 / (2 : R)^256 := by
  let f : Tape 0 → R := fun w => score (fun j => w.1 (slot j))
  have good : 0 < (univ \ excluded 0).card := Blocks.ReceiptPort.allowed_pos 0
  have h := Blocks.WorkQuantum.Restricted.conditioning (excluded 0) f good
    (fun w => bounded _)
  have prod : (∑ w, f w) / (Fintype.card (Tape 0) : R) = avg score := by
    let _ : Nonempty (Blocks.Table 0) := ⟨fun _ => Blocks.ReceiptPort.zd⟩
    have nt : (Fintype.card (Blocks.Table 0) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
    simp only [f,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    rw [mul_div_mul_left _ _ nt]
    exact Blocks.WorkQuantum.BlockStar.ideal_mean score
  rw [prod] at h
  have eq : avg (fun E => score (Blocks.WorkQuantum.BlockStar.answer E)) =
      (∑ w ∈ allowed 0, f w) / ((allowed 0).card : R) :=
    Blocks.WorkQuantum.BlockStar.work_mean score
  rw [eq]
  refine h.trans ?_
  have pos : 0 < (Fintype.card (Tape 0) : R) :=
    Nat.cast_pos.mpr (Blocks.ReceiptPort.tape_pos 0)
  rw [div_le_div_iff₀ pos (by positivity)]
  exact_mod_cast Blocks.ReceiptPort.excluded_units 0

theorem experiment (score : Blocks.Table e → R)
    (bounded : ∀ t, 0 ≤ score t ∧ score t ≤ 1) :
    |avg (fun x : Family × Blocks.Table e =>
       score (replace x.2 (Blocks.WorkQuantum.BlockStar.answer x.1))) -
      avg score| ≤ 2 / (2 : R)^256 := by
  let f := fun t => avg (fun u => score (replace u t))
  have h : ∀ t, 0 ≤ f t ∧ f t ≤ 1 :=
    fun t => score_bounds _ (fun _ => bounded _)
  rw [product_mean]
  have result := work_mean f h
  have ideal : avg f = avg score := independent score
  rw [ideal] at result
  exact result


/-- The same ordered path includes early termination and repeated reads.
On the uniform side each path is counted using its distinct raw lanes. -/
theorem weighted {A : Type} {p : DenseJournal.Call A} (ok : DenseJournal.Checked e p)
    (keep : DenseJournal.Entry A → Prop) :
    |avg (fun x : Blocks.WorkQuantum.BlockStar.Family × Blocks.Table e =>
        if keep (p (DenseDomain.oracle (replace x.2 (Blocks.WorkQuantum.BlockStar.answer x.1))))
          then (1 : ℚ) else 0) -
      (↑(∑ a ∈ (DenseJournal.paths e p).filter keep, DenseJournal.weight e a) : ℚ) /
        Fintype.card (Blocks.Table e)| ≤ 2 / (2:ℚ)^256 := by
  let score := fun t : Blocks.Table e =>
    if keep (p (DenseDomain.oracle t)) then (1 : ℚ) else 0
  have h := experiment score (by intro t; unfold score; split <;> norm_num)
  have count : avg score =
      (↑(∑ a ∈ (DenseJournal.paths e p).filter keep, DenseJournal.weight e a) : ℚ) /
        Fintype.card (Blocks.Table e) := by
    rw [← DenseJournal.group ok keep]
    unfold avg score
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [count] at h
  exact h

/-- The side table can depend arbitrarily on the sampled family. For
this controller and path the law needs only the two work ports. The
submitted root, jobs and worker controls are fixed before sampling. -/
theorem worker_and_links (jobs : List Job) (obs : List Observation)
    {root : Words} (len : root.length = 10) (n : Nat)
    (side : Family → Blocks.Table e) (keep : DenseJournal.Entry DenseDriver.Result → Prop) :
    let p := DenseFrameJournal.run jobs obs root n
    |avg (fun E : Family =>
       if keep (p (DenseDomain.oracle (replace (side E) (Blocks.WorkQuantum.BlockStar.answer E))))
          then (1 : ℚ) else 0) -
      (↑(∑ a ∈ (DenseJournal.paths e p).filter keep, DenseJournal.weight e a) : ℚ) /
        Fintype.card (Blocks.Table e)| ≤ 2 / (2:ℚ)^256 := by
  intro p
  let score := fun (E : Family) (g : Blocks.Table e) =>
    if keep (p (DenseDomain.oracle (replace g (Blocks.WorkQuantum.BlockStar.answer E))))
      then (1 : ℚ) else 0
  have h := weighted (DenseFrameJournal.checked jobs obs len e n) keep
  rw [product_mean] at h
  have fix (E : Family) : avg (score E) = score E (side E) := by
    have c : score E = fun _ => score E (side E) := by
      funext g
      unfold score p
      rw [frame_same jobs obs len n _ g (side E)]
    let _ : Nonempty (Blocks.Table e) := ⟨side E⟩
    have nz : (Fintype.card (Blocks.Table e) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    conv => lhs; rw [c]
    rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ nz]
  have funs : (fun E => avg (score E)) = (fun E => score E (side E)) := funext fix
  change |avg (fun E => score E (side E)) - _| ≤ _
  rw [← funs]
  exact h

end Means

#print axioms same_words
#print axioms unique
#print axioms candidate_input
#print axioms link_input
#print axioms dispatch_input
#print axioms pinned
#print axioms candidate_value
#print axioms link_value
#print axioms at_site
#print axioms other
#print axioms restore
#print axioms concrete_table
#print axioms at_candidate
#print axioms at_link
#print axioms all_calls
#print axioms mixed
#print axioms current
#print axioms probe
#print axioms winner
#print axioms seed_of_eight
#print axioms covered
#print axioms frame_sites
#print axioms frame_same
#print axioms product_mean
#print axioms score_bounds
#print axioms independent
#print axioms work_mean
#print axioms experiment
#print axioms weighted
#print axioms worker_and_links

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkGate
end
