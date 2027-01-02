import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDensePreRace

/-!
First visits on the generated classical journal. Every eight-word input
is announced at a checked cut, including when control will later stop.
A path of 31 already exposed inputs in a journal of length at most 24
forces a first visit whose response names itself or an earlier input.
The calculation counts all such responses together, across every choice
of starting point. A separate backwards calculation accounts for paths
that leave the cache and re-enter it. All counts use Blocks.Table m.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstCached

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
attribute [local instance] pPrime quadFact cubicFact
open Blocks.Concrete
open DenseDispatch (Oracle)
open DenseDomain (oracle)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseEightLog (Bound)
open DenseVisitLabels (Offer)
open DenseVisitChain (pause root)
open DenseWorkerCharge (losses residual)
open DenseLinks (path)
open DenseHop (Path more repeatAt)
open DenseChainPrice (extend)
open DenseFirstPopulation (keys_append)
open DensePaths (Leaves)
open DenseContest (Policy)
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Fintype.card
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.foldOne
attribute [local irreducible] DenseBaseCall.run DenseQueryCall.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseProposal.produce DenseMixing.mix DenseBranches.make
attribute [local irreducible] DenseDepot.build DenseStages.stage DenseContest.search
attribute [local irreducible] DenseSerialFFT.columns DenseWhir.update Gkr.draw
attribute [local irreducible] DenseVisitReceipt.compatible DenseKeptTransfer.clears
attribute [local irreducible] DenseVisitChain.root DenseLinks.path
attribute [local irreducible] DenseLinks.reads DenseLinks.block DenseEightKeys.keys
attribute [local irreducible] DenseVisitFresh.key DenseDomain.domain DenseExposure.seen
attribute [local irreducible] DenseFramePath.request DenseDriver.drive

noncomputable section
variable {α β : Type} {m n : Nat}

/- The right summand carries the real return and unused index, so even
an aborted inner call can be followed by an arbitrary dependent caller. -/
def mark (x : α) : List Words → Nat → Words ⊕ (α × Nat)
  | [], i => .inr (x,i)
  | k :: _, 0 => .inl k
  | _ :: ks, i+1 => mark x ks i

def Cuts (m : Nat) (p : Call α) : Prop :=
  ∀ i : Nat, ∃ c : Call (Words ⊕ (α × Nat)), Checked m c ∧
    ∀ H, keys (c H).log = (keys (p H).log).take i ∧
      (c H).value = mark (p H).value (keys (p H).log) i

def followCut (d : α → Nat → Call (Words ⊕ (β × Nat))) :
    Words ⊕ (α × Nat) → Call (Words ⊕ (β × Nat))
  | .inl k => DenseJournal.fixed (.inl k)
  | .inr (x,i) => d x i

theorem splice (x : α) (y : β) (xs ys : List Words) (i : Nat) (H : Oracle)
    (d : α → Nat → Call (Words ⊕ (β × Nat)))
    (hd : ∀ j, keys (d x j H).log = ys.take j ∧ (d x j H).value = mark y ys j) :
    xs.take i ++ keys (followCut d (mark x xs i) H).log = (xs ++ ys).take i ∧
    (followCut d (mark x xs i) H).value = mark y (xs ++ ys) i := by
  induction xs generalizing i with
  | nil => simpa [mark,followCut] using hd i
  | cons k ks ih =>
    cases i with
    | zero => simp [mark,followCut,DenseJournal.fixed,keys,DenseEightLog.keep]
    | succ i => exact ⟨congrArg (List.cons k) (ih i).1,(ih i).2⟩

theorem bindCuts {p : Call α} {q : α → Call β} (hp : Cuts m p)
    (hq : ∀ x, Cuts m (q x)) : Cuts m (nextCall p q) := by
  intro i
  obtain ⟨c,ok,pre⟩ := hp i
  let d := fun (x : α) (j : Nat) => Classical.choose (hq x j)
  refine ⟨nextCall c (followCut d),DenseJournal.compose ok ?_,?_⟩
  · rintro (k | ⟨x,j⟩)
    · exact DenseJournal.constant ..
    · exact (Classical.choose_spec (hq x j)).1
  · intro H
    simp only [nextCall,keys_append,(pre H).1,(pre H).2]
    exact splice (p H).value (q (p H).value H).value (keys (p H).log)
      (keys (q (p H).value H).log) i H d
      (fun j => (Classical.choose_spec (hq (p H).value j)).2 H)

theorem noEight {p : Call α} (ok : Checked m p) (empty : ∀ H, keys (p H).log = []) :
    Cuts m p := by
  intro i
  refine ⟨nextCall p (fun x => DenseJournal.fixed (.inr (x,i))),
    DenseJournal.compose ok (fun _ => DenseJournal.constant ..),?_⟩
  intro H
  simp [nextCall,DenseJournal.fixed,empty,mark]

theorem silent {p : Call α} (ok : Checked m p) (h : Bound 0 p) : Cuts m p :=
  noEight ok fun H => List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_le_zero (DenseEightKeys.length (h H)))

theorem pureCuts (m : Nat) (x : α) : Cuts m (DenseJournal.fixed x) :=
  silent (DenseJournal.constant ..) (DenseEightLog.fixed 0 x)

theorem readCuts {k : Words} (room : k.length ≤ m+10) : Cuts m (DenseJournal.read k) := by
  by_cases width : k.length = 8
  · have one (H : Oracle) : keys (DenseJournal.read k H).log = [k] := by
      simp [keys,DenseEightLog.keep,DenseDriver.partialKey,DenseJournal.read,width]
    intro i
    cases i with
    | zero =>
      refine ⟨DenseJournal.fixed (.inl k),DenseJournal.constant ..,?_⟩
      intro H
      rw [one]
      simp [DenseJournal.fixed,keys,DenseEightLog.keep,mark]
    | succ i =>
      refine ⟨nextCall (DenseJournal.read k) (fun x => DenseJournal.fixed (.inr (x,i))),
        DenseJournal.compose (DenseJournal.ordinary room) (fun _ => DenseJournal.constant ..),?_⟩
      intro H
      simp only [nextCall,DenseJournal.fixed,List.append_nil,one]
      exact ⟨by simp,rfl⟩
  · exact silent (DenseJournal.ordinary room) (DenseEightLog.other k width)

theorem workerCuts (m : Nat) (s : DenseDriver.Spec) : Cuts m (DenseJournal.search s) :=
  silent (DenseJournal.worker m s) (DenseEightLog.worker s)

theorem drawCuts (m : Nat) (s : Seed) (n : Nat) : Cuts m (DenseCascade.draw s n) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [DenseCascade.draw]; exact pureCuts _ _
  | one => rw [DenseCascade.draw]; exact pureCuts _ _
  | more n _ ih =>
    rw [DenseCascade.draw]
    exact bindCuts (readCuts (by simp)) (fun d => bindCuts (ih d) (fun _ => pureCuts _ _))

theorem stageCuts (m : Nat) (x y : Nat → Elem) (n : Nat) (l : Layer) :
    Cuts m (DenseStages.produce x y n l) := by
  induction n generalizing l with
  | zero => rw [DenseStages.produce]; exact pureCuts _ _
  | succ n ih =>
    rw [DenseStages.produce]
    dsimp only
    split
    · exact pureCuts _ _
    · exact bindCuts (drawCuts m _ 2) fun _ =>
        bindCuts (ih _) fun _ => pureCuts _ _

variable {v : View} {e : Words} {f : Leaves}

theorem gkrCuts (room : (DenseLookup.header v e).length ≤ m+10) (j : Masks.Job) :
    Cuts m (DenseLaunch.gkr j v e) := by
  unfold DenseLaunch.gkr DenseWindow.registered DenseCausal.run
  refine bindCuts (bindCuts (readCuts room) ?_) (fun _ => pureCuts _ _)
  intro s
  unfold DenseCausal.body
  have z : Bound 0 (DenseLookup.zero s) := DenseEightLog.worker (DenseLookup.initial s)
  exact bindCuts (silent (DenseLookup.lookup m s) z) fun _ =>
    bindCuts (drawCuts m _ 2) fun _ =>
    bindCuts (drawCuts m _ 4) fun _ =>
    bindCuts (stageCuts m _ _ 20 _) fun _ => pureCuts _ _

theorem batchCuts (room : (DenseLookup.header v e).length ≤ m+10) (j : Masks.Job) :
    Cuts m (DenseProposal.produce j v e) := by
  unfold DenseProposal.produce DenseLaunch.launch
  refine bindCuts (bindCuts (gkrCuts room j) ?_) ?_
  · intro r
    unfold DenseLaunch.after
    split
    · exact pureCuts _ _
    · exact bindCuts (workerCuts _ _) (fun _ => pureCuts _ _)
  · intro y
    unfold DenseProposal.proceed
    split
    · split
      · unfold DenseProposal.issue
        exact bindCuts (workerCuts _ _) (fun _ => pureCuts _ _)
      · exact pureCuts _ _
    · exact pureCuts _ _

theorem outsideCuts (room : (DenseLookup.header v e).length ≤ m+10)
    (space : 192 ≤ m+10) (j : Masks.Job) : Cuts m (DenseOutside.run j v e) := by
  unfold DenseOutside.run
  refine bindCuts (batchCuts room j) ?_
  intro p
  unfold DenseOutside.after
  split
  · unfold DenseOutside.send
    exact bindCuts (silent (DenseBranches.checked _ _ space) (DenseEightTrees.branches _ _))
      fun _ => bindCuts (workerCuts _ _) fun _ => pureCuts _ _
  · exact pureCuts _ _

theorem beforeCuts (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) :
    Cuts m (DenseBeforeChain.before f a j v e) := by
  rw [DensePreRace.split_call]
  apply bindCuts
  · apply bindCuts (silent (DenseDepot.checked (m := m) width (by omega)) (DenseEightTrees.depot width))
    intro img
    refine bindCuts (outsideCuts ?_ space j) (fun _ => pureCuts _ _)
    simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  · intro opt
    cases opt with
    | none => exact pureCuts _ _
    | some s =>
      exact bindCuts (silent (DenseContest.checked ..) (DenseEightLog.contest _ _))
        (fun _ => pureCuts _ _)

/- Only the first occurrence can introduce a new independent full reply.
The target list includes the current address to cover a self return. -/
def stamp (k : Words) : List Words → Nat
  | [] => 0
  | a :: xs => if k = a then 0 else stamp k xs + 1

theorem firstTime {k : Words} {xs : List Words} (hit : k ∈ xs) (x : α) :
    stamp k xs < xs.length ∧ mark x xs (stamp k xs) = .inl k ∧
    ∀ i, k ∈ xs.take i ↔ stamp k xs < i := by
  induction xs with
  | nil => cases hit
  | cons a xs ih =>
    by_cases h : k = a
    · subst a
      rw [stamp,ite_eq_left rfl]
      refine ⟨Nat.zero_lt_succ _,rfl,?_⟩
      intro i
      cases i <;> simp
    · obtain ⟨lt,eq,prev⟩ := ih ((List.mem_cons.mp hit).resolve_left h)
      rw [stamp,ite_eq_right h]
      refine ⟨Nat.succ_lt_succ lt,eq,?_⟩
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [List.take_succ_cons,List.mem_cons,or_iff_right h,prev,Nat.succ_lt_succ_iff]

def targets (k : Words) (xs : List Words) := (xs ++ [k]).toFinset

def turn (H : Oracle) (xs : List Words) (i : Nat) : Prop :=
  ∃ k ∈ xs, stamp k xs = i ∧ List.ofFn (H k) ∈ targets k (xs.take i)

def turns (m : Nat) (p : Call α) (i : Nat) :=
  univ.filter fun t : Blocks.Table m => turn (oracle t) (keys (p (oracle t)).log) i

def returnsToPrefix (m : Nat) (p : Call α) (n : Nat) :=
  (range n).biUnion (turns m p)

theorem announced {p : Call α} {c : Call (Words ⊕ (α × Nat))} {i : Nat}
    (spec : ∀ H, keys (c H).log = (keys (p H).log).take i ∧
      (c H).value = mark (p H).value (keys (p H).log) i)
    {H : Oracle} {t : Blocks.Table m}
    (hit : t ∈ turns m p i) (eq : c (oracle t) = c H) :
    ∃ k, (c H).value = .inl k ∧ k.length = 8 ∧ k ∉ keys (c H).log ∧
      (keys (c H).log).length ≤ i ∧ List.ofFn (oracle t k) ∈ targets k (keys (c H).log) := by
  obtain ⟨k,mem,time,back⟩ := (mem_filter.mp hit).2
  obtain ⟨_,pos,earlier⟩ := firstTime mem (p (oracle t)).value
  rw [time] at pos earlier
  rw [← eq,(spec (oracle t)).1,(spec (oracle t)).2]
  refine ⟨k,pos,?_,fun h => (Nat.lt_irrefl i) ((earlier i).mp h),?_,back⟩
  · rw [keys,DenseEightLog.keep] at mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact beq_iff_eq.mp (List.mem_filter.mp ha).2
  · rw [List.length_take]
    exact min_le_left ..

theorem atCut {p : Call α} {c : Call (Words ⊕ (α × Nat))} {i : Nat}
    (ok : Checked m c)
    (spec : ∀ H, keys (c H).log = (keys (p H).log).take i ∧
      (c H).value = mark (p H).value (keys (p H).log) i) (H : Oracle) :
    ((turns m p i).filter fun t => c (oracle t) = c H).card * (2^32)^8 ≤
      (i+1) * DenseJournal.weight m (c H) := by
  let A := (turns m p i).filter fun t => c (oracle t) = c H
  change A.card * _ ≤ _
  by_cases used : A.Nonempty
  · obtain ⟨u,hu⟩ := used
    obtain ⟨hit,eq⟩ := mem_filter.mp hu
    obtain ⟨k,state,len,miss,short,_⟩ := announced spec hit eq
    let B := targets k (keys (c H).log)
    have cap : B.card ≤ i+1 := by
      apply (List.toFinset_card_le _).trans
      rw [List.length_append,List.length_singleton]
      exact Nat.add_le_add_right short _
    have sub : A ⊆ (DenseJournal.tables m c H).filter
        fun t => List.ofFn (oracle t k) ∈ B := by
      intro t ht
      obtain ⟨mem,h⟩ := mem_filter.mp ht
      obtain ⟨a,e,_,_,_,back⟩ := announced spec mem h
      have same := Sum.inl.inj (e.symm.trans state)
      subst a
      exact mem_filter.mpr ⟨by unfold DenseJournal.tables; exact mem_filter.mpr ⟨mem_univ _,h⟩,
        back⟩
    rw [← DenseJournal.free ok H]
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
      ((DenseCountReply.multiple ok H len miss B).trans (Nat.mul_le_mul_right _ cap))
  · rw [not_nonempty_iff_eq_empty.mp used,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

theorem singleTurn {p : Call α} (cuts : Cuts m p) (i : Nat) :
    (turns m p i).card * (2^32)^8 ≤ (i+1) * Fintype.card (Blocks.Table m) := by
  obtain ⟨c,ok,spec⟩ := cuts i
  have keep : (turns m p i).filter (fun t => c (oracle t) ∈ DenseJournal.paths m c) =
      turns m p i := by
    ext t
    exact mem_filter.trans ⟨And.left,fun h => ⟨h,mem_image_of_mem _ (mem_univ t)⟩⟩
  rw [← keep,← DenseJournal.conservation ok,← sum_card_fiberwise_eq_card_filter,
    Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  exact atCut ok spec (oracle t)

theorem allTurns {p : Call α} (cuts : Cuts m p) (n : Nat) :
    (returnsToPrefix m p n).card * (2^32)^8 ≤
      (∑ i ∈ range n, (i+1)) * Fintype.card (Blocks.Table m) := by
  refine (Nat.mul_le_mul_right _ (card_biUnion_le (s := range n) (t := turns m p))).trans ?_
  rw [sum_mul,sum_mul]
  exact sum_le_sum fun i _ => singleTurn cuts i

/- A fully cached path with no such return has strictly increasing
first-visit times. The starting key can be chosen after the entire run. -/
def inside (H : Oracle) (xs : List Words) (k : Words) (n : Nat) :=
  ∀ j ≤ n, path H k j ∈ xs

theorem rising {H : Oracle} {xs : List Words} {k : Words}
    (avoid : ∀ i < xs.length, ¬ turn H xs i)
    (a : k ∈ xs) (b : List.ofFn (H k) ∈ xs) :
    stamp k xs < stamp (List.ofFn (H k)) xs := by
  obtain ⟨lt,pos,_⟩ := firstTime a ()
  obtain ⟨_,next,prior⟩ := firstTime b ()
  by_contra h
  apply avoid _ lt
  refine ⟨k,a,rfl,List.mem_toFinset.mpr (List.mem_append.mpr ?_)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt h) with earlier | same
  · exact Or.inl ((prior _).mpr earlier)
  · rw [same] at next
    exact Or.inr (List.mem_singleton.mpr (Sum.inl.inj (next.symm.trans pos)))

theorem rank {H : Oracle} {xs : List Words} {k : Words}
    (avoid : ∀ i < xs.length, ¬ turn H xs i) (full : inside H xs k n) :
    n ≤ stamp (path H k n) xs := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have lt := rising avoid (full j (by omega)) (by
      have hit := full (j+1) le_rfl
      rw [path] at hit
      exact hit)
    rw [path]
    exact Nat.lt_of_le_of_lt (ih fun i hi => full i (by omega)) lt

theorem forces {H : Oracle} {xs : List Words} {k : Words}
    (short : xs.length ≤ n) (full : inside H xs k n) :
    ∃ i < xs.length, turn H xs i := by
  by_contra none
  have le := rank (fun i hi h => none ⟨i,hi,h⟩) full
  exact (Nat.not_lt_of_ge short) (Nat.lt_of_le_of_lt le (firstTime (full n le_rfl) ()).1)

theorem contained {p : Call α} {t : Blocks.Table m} {k : Words}
    (short : (keys (p (oracle t)).log).length ≤ n)
    (full : inside (oracle t) (keys (p (oracle t)).log) k n) :
    t ∈ returnsToPrefix m p n := by
  obtain ⟨i,lt,back⟩ := forces short full
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (lt.trans_le short),mem_filter.mpr ⟨mem_univ _,back⟩⟩

theorem twentyFour {p : Call α} (cuts : Cuts m p) :
    (returnsToPrefix m p 24).card * (2^32)^8 ≤ 300 * Fintype.card (Blocks.Table m) := by
  have total : (∑ i ∈ range 24, (i+1)) = 300 := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have h := DenseFirstPopulation.triangular 24
    omega
  rw [← total]
  exact allTurns cuts 24

theorem shift (H : Oracle) (k : Words) (i : Nat) :
    path H (List.ofFn (H k)) i = path H k (i+1) := by
  induction i with
  | zero => rw [path,path,path]
  | succ i ih =>
    rw [path]
    conv_rhs => rw [path]
    rw [ih]

theorem fullyCached {p : Call Offer} {t : Blocks.Table m} (mem : t ∈ residual m p) :
    inside (oracle t) (keys (p (oracle t)).log)
      (List.ofFn (oracle t (root (p (oracle t)).value))) 30 := by
  obtain ⟨_,old,last⟩ := mem_filter.mp mem
  intro i hi
  rw [shift]
  by_cases lt : i+1 < 31
  · exact DenseWorkerReturn.full8
      (DenseVisitChain.key_size (oracle t) (root (p (oracle t)).value) i) (old (i+1) lt)
  · rw [show i+1 = 31 by omega]
    rw [DenseVisitFresh.key] at last
    exact last

theorem cachePrice {p : Call Offer} (cuts : Cuts m p) (b : Bound 24 p) :
    (residual m p).card * 2^256 ≤ 300 * Fintype.card (Blocks.Table m) := by
  have sub : residual m p ⊆ returnsToPrefix m p 24 := by
    intro t ht
    have h := fullyCached ht
    exact contained (k := List.ofFn (oracle t (root (p (oracle t)).value)))
      (DenseEightKeys.length (b (oracle t))) (fun i hi => h i (by omega))
  rw [show (2:Nat)^256 = (2^32)^8 by decide]
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (twentyFour cuts)

/- Trace a repeat back from the actual final input. A new input leading
into the current cache is billed at that hop. While the current input is
old, the step adds no address and the entire remaining path pulls back. -/
def held (p : Path) (H : Oracle) (n : Nat) :=
  ∃ s, (p H).value = some s ∧ inside H (keys (p H).log) (List.ofFn s) n

def stored (m : Nat) (p : Path) (n : Nat) :=
  univ.filter fun t : Blocks.Table m => held p (oracle t) n

theorem headHeld {p : Path} {H : Oracle} (h : held p H n) : repeatAt p H := by
  obtain ⟨s,hit,all⟩ := h
  have mem := all 0 (Nat.zero_le _)
  rw [path] at mem
  exact ⟨s,hit,mem⟩

theorem hopShape {p : Path} {H : Oracle} {s : Seed} (hit : (p H).value = some s) :
    (more p H).value = some (DenseJournal.read (List.ofFn s) H).value ∧
    (more p H).log = (p H).log ++
      [.full (List.ofFn s) (H (List.ofFn s))] := by
  simp [more,nextCall,hit,DenseHop.step,DenseJournal.fixed,DenseJournal.read]

theorem pull {p : Path} {H : Oracle} (h : held (more p) H n) (old : repeatAt p H) :
    held p H (n+1) := by
  obtain ⟨s,hit,prior⟩ := old
  obtain ⟨d,next,all⟩ := h
  obtain ⟨value,log⟩ := hopShape hit
  have eq := Option.some.inj (next.symm.trans value)
  subst d
  have lane : (DenseJournal.read (List.ofFn s) H).value.get = H (List.ofFn s) :=
    DenseCascade.lanes ..
  have ks : keys (more p H).log = keys (p H).log ++ [List.ofFn s] := by
    rw [log,keys_append]
    simp [keys,DenseEightLog.keep,DenseDriver.partialKey]
  refine ⟨s,hit,?_⟩
  intro i hi
  cases i with
  | zero => rw [path]; exact prior
  | succ i =>
    have mem := all i (by omega)
    rw [ks,lane,shift] at mem
    rcases List.mem_append.mp mem with before | self
    · exact before
    · rw [List.mem_singleton.mp self]
      exact prior

theorem pullSet (m : Nat) (p : Path) (n : Nat) :
    stored m (more p) n ⊆ stored m p (n+1) ∪ DenseHopMass.crossed m p := by
  intro t ht
  have h := (mem_filter.mp ht).2
  by_cases old : repeatAt p (oracle t)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,pull h old⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,headHeld h,old⟩)

theorem backwards {p : Path} (ok : Checked m p) (bound : Bound n p) (k : Nat) :
    DenseHop.cost m (extend p k) * (2^32)^8 ≤
      (stored m p k).card * (2^32)^8 + DenseChainPrice.visits n k * Fintype.card (Blocks.Table m) := by
  induction k generalizing n p with
  | zero =>
    rw [extend,DenseChainPrice.visits,Nat.zero_mul,Nat.add_zero]
    apply Nat.mul_le_mul_right
    unfold DenseHop.cost
    apply card_le_card
    intro t ht
    obtain ⟨s,hit,mem⟩ := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨mem_univ _,s,hit,?_⟩
    intro i hi
    rw [show i = 0 by omega,path]
    exact mem
  | succ k ih =>
    rw [extend,DenseChainPrice.visits,Nat.add_mul,← Nat.add_assoc]
    refine (ih (DenseHop.checked ok) (DenseHop.bounded bound)).trans ?_
    apply Nat.add_le_add_right
    have sub := (card_le_card (pullSet m p k)).trans (card_union_le ..)
    refine (Nat.mul_le_mul_right _ sub).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (DenseHopMass.total ok bound) _

theorem oldPath {p : Path} (cuts : Cuts m p) (bound : Bound 24 p) :
    (stored m p 30).card * (2^32)^8 ≤ 300 * Fintype.card (Blocks.Table m) := by
  have sub : stored m p 30 ⊆ returnsToPrefix m p 24 := by
    intro t ht
    obtain ⟨s,_,all⟩ := (mem_filter.mp ht).2
    exact contained (k := List.ofFn s) (DenseEightKeys.length (bound (oracle t)))
      (fun i hi => all i (by omega))
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (twentyFour cuts)

theorem terminalPrice {p : Path} (ok : Checked m p) (cuts : Cuts m p) (bound : Bound 24 p) :
    DenseHop.cost m (extend p 30) * 2^256 ≤ 1485 * Fintype.card (Blocks.Table m) := by
  have count : DenseChainPrice.visits 24 30 = 1185 := by decide
  rw [show (2:Nat)^256 = (2^32)^8 by decide]
  refine (backwards ok bound 30).trans ?_
  rw [count,show 1485 = 300 + 1185 by rfl,Nat.add_mul]
  exact Nat.add_le_add_right (oldPath cuts bound) _

/-- The actual generated path from the physical columns through the
two-worker contest and all 30 continuations. This replaces the entire
initial repeat term in DenseBeforeChain.price for the terminal test. -/
theorem generatedTerminal (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    DenseHop.cost m (extend (DenseBeforeChain.start jobs v e a) 30) * 2^256 ≤
      1485 * Fintype.card (Blocks.Table m) := by
  apply terminalPrice
  · apply DenseBeforeChain.checked _ _ room
    · exact DenseGather.width _
    · change v.tops.length + e.length + 128 ≤ _
      omega
  · apply beforeCuts _ _ room
    · exact DenseGather.width _
    · change v.tops.length + e.length + 128 ≤ _
      omega
  · exact DenseBeforeChain.bounded (DenseGather.width _) length _ _ _

theorem generatedRepeats (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    (DenseReplaySet.repeats m jobs a v e).card * 2^256 ≤
      1485 * Fintype.card (Blocks.Table m) := by
  apply le_trans _ (generatedTerminal jobs v e a eight length room)
  apply Nat.mul_le_mul_right
  unfold DenseHop.cost
  apply card_le_card
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,
    DenseReturnRate.starts jobs a v e (oracle t) (mem_filter.mp ht).2⟩

/-- Retain the original reached stratum and the full degree-329 price
of the generated correction. The repeat term has no winner assumption. -/
theorem generated (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    let q := DenseJobCut.prior jobs a v e
    let p := DenseEarlyPoly.select jobs v e
    (DenseOrdinaryEvent.events m jobs a v e).card * 2^256 ≤
      729 * 329 * (DenseAcrossTables.reached m q 329 6 p).card * 2^64 +
        1485 * Fintype.card (Blocks.Table m) := by
  have h := Nat.mul_le_mul_right (2^64) (DenseReplaySet.total jobs a v e eight length room)
  rw [Nat.add_mul,Nat.mul_assoc _ ((2^32)^6),Nat.mul_assoc _ ((2^32)^6),
    show ((2:Nat)^32)^6 * 2^64 = 2^256 by decide] at h
  exact h.trans (Nat.add_le_add_left (generatedRepeats jobs v e a eight length room) _)

/- Apply the same argument to the request of DenseFirstPopulation.
Even a complete prior exposure of its ten-word root is allowed. The
read at that address is retained in the log and adds no eight-word key. -/
def initial (p : Call Offer) : Path :=
  nextCall p fun o => nextCall (DenseJournal.read (root o)) fun d =>
    DenseJournal.fixed (some d)

theorem initialChecked {p : Call Offer} (ok : Checked m p) : Checked m (initial p) := by
  apply DenseJournal.compose ok
  intro o
  refine DenseJournal.compose (DenseJournal.ordinary ?_) (fun _ => DenseJournal.constant ..)
  rw [DenseVisitChain.width]
  omega

theorem initialCuts {p : Call Offer} (cuts : Cuts m p) : Cuts m (initial p) := by
  apply bindCuts cuts
  intro o
  refine bindCuts (readCuts ?_) (fun _ => pureCuts _ _)
  rw [DenseVisitChain.width]
  omega

theorem initialBound {p : Call Offer} (b : Bound n p) : Bound n (initial p) := by
  refine DenseEightLog.bind (n := 0) b ?_
  intro o
  exact DenseEightLog.bind (DenseEightLog.other _ (by rw [DenseVisitChain.width]; decide))
    (fun _ => DenseEightLog.fixed 0 _)

def follows (p : Call Offer) (H : Oracle) (q : Path) (i : Nat) : Prop :=
  ∃ d, (q H).value = some d ∧ List.ofFn d = (pause p i H).value.2 ∧
    (q H).log = (pause p i H).log

theorem firstLink (p : Call Offer) (H : Oracle) : follows p H (initial p) 1 := by
  let k := root (p H).value
  have lane : (DenseJournal.read k H).value.get = H k := DenseCascade.lanes ..
  refine ⟨(DenseJournal.read k H).value,rfl,?_,?_⟩
  · change List.ofFn (DenseJournal.read k H).value.get = path H k 1
    rw [lane,path,path]
  · simp only [initial,nextCall,DenseJournal.fixed,DenseJournal.read,pause,DenseLinks.reads,
      show List.range 1 = [0] by rfl,List.map_cons,List.map_nil,DenseLinks.block,path,
      List.append_nil]

theorem nextLink {p : Call Offer} {q : Path} {H : Oracle} {i : Nat}
    (h : follows p H q i) : follows p H (more q) (i+1) := by
  obtain ⟨s,hit,addr,prev⟩ := h
  obtain ⟨value,log⟩ := hopShape hit
  have lane : (DenseJournal.read (List.ofFn s) H).value.get = H (List.ofFn s) :=
    DenseCascade.lanes ..
  refine ⟨_,value,?_,?_⟩
  · rw [lane,addr]
    simp only [pause,path]
  · rw [log,prev,addr]
    simp only [pause,DenseLinks.reads,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.append_assoc,DenseLinks.block]

theorem linked {p : Call Offer} {q : Path} {H : Oracle} {i : Nat}
    (h : follows p H q i) (k : Nat) : follows p H (extend q k) (i+k) := by
  induction k generalizing i q with
  | zero => exact h
  | succ k ih =>
    rw [extend,show i+k.succ = i+1+k by omega]
    exact ih (nextLink h)

theorem finalOld (p : Call Offer) (H : Oracle) :
    repeatAt (extend (initial p) 30) H ↔
      (pause p 31 H).value.2 ∈ keys (pause p 31 H).log := by
  obtain ⟨s,hit,key,log⟩ := linked (firstLink p H) 30
  constructor
  · rintro ⟨d,value,mem⟩
    have eq := Option.some.inj (value.symm.trans hit)
    subst d
    rw [key,log] at mem
    exact mem
  · intro mem
    exact ⟨s,hit,by rw [key,log]; exact mem⟩

def terminalOld (m : Nat) (p : Call Offer) :=
  univ.filter fun t : Blocks.Table m => repeatAt (extend (initial p) 30) (oracle t)

/-- The two cases are separated at the actual last address, after all
30 continuations. Only the first case uses the six-word sampler. -/
theorem splitLoss (m : Nat) (p : Call Offer) :
    losses m p ⊆ DenseVisitFresh.group m p 30 ∪ terminalOld m p ∧
    Disjoint (DenseVisitFresh.group m p 30) (terminalOld m p) := by
  constructor
  · intro t ht
    by_cases old : (pause p 31 (oracle t)).value.2 ∈ keys (pause p 31 (oracle t)).log
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(finalOld p _).mpr old⟩)
    · have good := DenseVisitReceipt.loss (p := p) (H := oracle t) (mem_filter.mp ht).2
      rw [DenseVisitFresh.success,DenseVisitFresh.key] at good
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,old,good⟩)
  · apply Finset.disjoint_left.mpr
    intro t fresh old
    exact (mem_filter.mp fresh).2.1 ((finalOld p (oracle t)).mp (mem_filter.mp old).2)

theorem price {p : Call Offer} (ok : Checked m p) (cuts : Cuts m p) (bound : Bound 24 p) :
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  have sub := (card_le_card (splitLoss m p).1).trans (card_union_le ..)
  refine (Nat.mul_le_mul_right _ sub).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  have fresh := Nat.mul_le_mul_right (2^64) (DenseVisitFresh.price ok 30)
  rw [Nat.mul_assoc _ (2^192),← pow_add,Nat.mul_right_comm 729] at fresh
  exact Nat.add_le_add fresh
    (terminalPrice (initialChecked ok) (initialCuts cuts) (initialBound bound))

theorem population {p : Call Offer} (ok : Checked m p) (cuts : Cuts m p) (bound : Bound 24 p)
    (jobs : Masks.Jobs) (out : DenseFirstPopulation.Output m) :
    (DenseFirstPopulation.event jobs out).card * 2^256 ≤
      DenseFirstPopulation.otherCount jobs p out * 2^256 +
        (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  rw [DenseFirstPopulation.exact_split jobs p out,
    DenseFirstPopulation.cold,DenseFirstPopulation.warm,card_sdiff_add_card_inter,Nat.add_mul]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _
    (card_le_card (DenseFirstPopulation.sample_sub jobs p out))).trans (price ok cuts bound)) _

/- Build the public prefix using the actual report. There is no
comparison with a separately chosen or sampled nonce. -/
def report (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (o : DenseOutside.Output) : Call Offer :=
  match DenseQueryCall.launch (jobs 6) o with
  | none => DenseJournal.fixed ⟨jobs,v,e,o.words⟩
  | some s => nextCall (DenseContest.search (DenseRace.spec s) a) fun r =>
      DenseJournal.fixed ⟨jobs,v,e,o.words ++
        ((DenseHarvest.answer r).map fun z => DenseQuerySender.nonce z.1).getD []⟩

def offer (f : Leaves) (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy) : Call Offer :=
  nextCall (DenseDepot.build f) fun img =>
  let w := DenseBaseCall.input v img
  nextCall (DenseOutside.run (jobs 6) w e) (report jobs w e a)

theorem reportLog (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (o : DenseOutside.Output) (H : Oracle) :
    (report jobs v e a o H).log = (DenseBeforeChain.launch a (jobs 6) o H).log := by
  unfold report DenseBeforeChain.launch
  cases DenseQueryCall.launch (jobs 6) o <;> rfl

theorem reportWords (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy) (H : Oracle) :
    let x := DenseOutside.run (jobs 6) v e H
    let y := report jobs v e a x.value H
    let q := DenseQueryCall.run a (jobs 6) v e H
    y.value = ⟨jobs,v,e,q.value.words⟩ ∧
      ∃ tail, q.log = x.log ++ (y.log ++ tail) ∧ (tail = [] ∨ tail.length = 31) := by
  dsimp only
  cases launch : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) v e H).value with
  | none =>
    rw [DenseQueryCall.halted a launch]
    refine ⟨?_,[],?_,Or.inl rfl⟩ <;> simp [report,launch,DenseJournal.fixed]
  | some s =>
    cases win : DenseHarvest.answer (DenseContest.search (DenseRace.spec s) a H).value with
    | none =>
      obtain ⟨words,log⟩ := DenseQueryCall.stopped launch win
      rw [words,log]
      refine ⟨?_,[],?_,Or.inl rfl⟩
      · simp [report,launch,nextCall,DenseJournal.fixed,win]
      · simp [report,launch,nextCall,DenseJournal.fixed]
    | some pair =>
      obtain ⟨i,d⟩ := pair
      obtain ⟨words,_,log,_⟩ := DenseQueryCall.sent launch win
      rw [words,log]
      refine ⟨?_,(DenseSqueeze.expand i d H).log,?_,
        Or.inr (DenseSqueeze.exact_draw H i d).2.2.2.2⟩
      · simp [report,launch,nextCall,DenseJournal.fixed,win,DenseQuerySender.nonce,
          DenseSqueeze.Packet.words,DenseSqueeze.packet]
      · simp [report,launch,nextCall,DenseJournal.fixed]

theorem offerLog (f : Leaves) (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (H : Oracle) :
    (offer f jobs v e a H).log = (DenseBeforeChain.before f a (jobs 6) v e H).log := by
  simp only [offer,DenseBeforeChain.before,nextCall,reportLog]

theorem emitted (f : Leaves) (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (H : Oracle) :
    let x := offer f jobs v e a H
    let y := DenseBaseCall.run f a (jobs 6) v e H
    x.value = ⟨jobs,DenseBaseCall.input v (DenseDepot.build f H).value,e,y.value.prior.words⟩ ∧
      ∃ tail, y.log = x.log ++ tail ∧ (tail = [] ∨ tail.length = 31) := by
  obtain ⟨val,log,_⟩ := DenseBaseCall.chronology f a (jobs 6) v e H
  obtain ⟨words,tail,rest,size⟩ :=
    reportWords jobs (DenseBaseCall.input v (DenseDepot.build f H).value) e a H
  dsimp only
  rw [val,log,rest]
  refine ⟨words,tail,?_,size⟩
  simp only [offer,nextCall,List.append_assoc]

theorem offerSpec (jobs : Masks.Jobs) (a : Policy)
    (width : ∀ i, (f i).length = 64) (length : e.length = 42)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10) :
    let p := offer f jobs v e a
    Checked m p ∧ Cuts m p ∧ Bound 24 p := by
  have fits (img : DenseDepot.Image) :
      (DenseLookup.header (DenseBaseCall.input v img) e).length ≤ m+10 := by
    simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  refine ⟨?_,?_,?_⟩
  · apply DenseJournal.compose (DenseDepot.checked (m := m) width (by omega))
    intro img
    apply DenseJournal.compose (DenseOutside.checked _ (fits img) space)
    intro o
    unfold report
    split
    · exact DenseJournal.constant ..
    · exact DenseJournal.compose (DenseContest.checked ..) (fun _ => DenseJournal.constant ..)
  · apply bindCuts (silent (DenseDepot.checked (m := m) width (by omega)) (DenseEightTrees.depot width))
    intro img
    apply bindCuts (outsideCuts (fits img) space _)
    intro o
    unfold report
    split
    · exact pureCuts _ _
    · exact bindCuts (silent (DenseContest.checked ..) (DenseEightLog.contest _ _))
        (fun _ => pureCuts _ _)
  · intro H
    rw [offerLog]
    exact DenseBeforeChain.bounded width length v a (jobs 6) H

/-- The old residual in the first bound is already included in the
second. Agreement with a received wire is tested by the original
classification. A mismatch remains in otherCount. -/
theorem receipt (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (space : 192 ≤ m+10)
    (out : DenseFirstPopulation.Output m) :
    let p := offer (DenseAffineBase.leaves jobs) jobs
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e a
    (residual m p).card * 2^256 ≤ 300 * Fintype.card (Blocks.Table m) ∧
    (DenseFirstPopulation.event jobs out).card * 2^256 ≤
      DenseFirstPopulation.otherCount jobs p out * 2^256 +
        (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  have room : (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v).tops.length +
      e.length + 128 ≤ m+10 := by
    change v.tops.length + e.length + 128 ≤ _
    omega
  obtain ⟨ok,cuts,b⟩ := offerSpec (f := DenseAffineBase.leaves jobs) jobs a
    (DenseGather.width _) length room space
  exact ⟨cachePrice cuts b,population ok cuts b jobs out⟩

/- Longer, fully adaptive mixed callers need not obey the 24-read
bound. The remaining ordered case requires 31 distinct first visits
in the right order, even if the policy abandons previous contests. -/
theorem mixedStep (s : DenseMix.Frame) (a : DenseMix.Instruction m) :
    Cuts m (DenseMix.advance s a) := by
  cases a with
  | regular k len =>
    rw [DenseMix.advance]
    exact bindCuts (readCuts len) fun _ => pureCuts _ _
  | worker cmd =>
    apply noEight (DenseMix.admitted (.worker cmd : DenseMix.Instruction m) s)
    intro H
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,List.append_nil,keys,
      DenseSegment.project,List.map_nil]
  | stop => rw [DenseMix.advance]; exact pureCuts _ _

theorem mixedCuts (q : DenseMix.Policy m) (n : Nat) (s : DenseMix.Frame) :
    Cuts m (DenseMix.run q n s) := by
  induction n generalizing s with
  | zero => rw [DenseMix.run]; exact pureCuts _ _
  | succ n ih =>
    rw [DenseMix.run]
    split
    · exact bindCuts (mixedStep _ _) ih
    · exact pureCuts _ _

def ordered (H : Oracle) (xs : List Words) (k : Words) :=
  ∀ i j : Nat, i < j → j ≤ 30 → stamp (path H k i) xs < stamp (path H k j) xs

theorem forwardOnly {H : Oracle} {xs : List Words} {k : Words}
    (avoid : ∀ i < xs.length, ¬ turn H xs i) (full : inside H xs k 30) : ordered H xs k := by
  intro i j
  induction j with
  | zero => intro h; exact (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    intro lt small
    have step : stamp (path H k j) xs < stamp (path H k (j+1)) xs := by
      have last := full (j+1) small
      rw [path] at last ⊢
      exact rising avoid (full j (by omega)) last
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | eq
    · exact Nat.lt_trans (ih less (by omega)) step
    · rw [eq]
      exact step

def inOrder (m : Nat) (p : Call Offer) :=
  (residual m p).filter fun t =>
    let H := oracle t
    ordered H (keys (p H).log) (List.ofFn (H (root (p H).value)))

theorem distinctLinks {p : Call Offer} {t : Blocks.Table m} (hit : t ∈ inOrder m p)
    {i j : Nat} (lt : i < j) (small : j ≤ 30) :
    let H := oracle t
    let k := root (p H).value
    path H k (i+1) ≠ path H k (j+1) := by
  have h := (mem_filter.mp hit).2 i j lt small
  rw [shift,shift] at h
  dsimp only
  intro eq
  rw [eq] at h
  exact (Nat.lt_irrefl _ h)

theorem mixedSubset (q : DenseMix.Policy m) (b : DenseMixChoice.Select) (n : Nat) :
    let p := DenseMixChoice.submit q b n
    residual m p \ inOrder m p ⊆ returnsToPrefix m (DenseMix.run q n DenseMix.boot) n := by
  intro p t ht
  obtain ⟨old,unordered⟩ := mem_sdiff.mp ht
  let H := oracle t
  let xs := keys (p H).log
  have len : xs.length ≤ n := by
    change (keys (DenseMixChoice.submit q b n H).log).length ≤ _
    rw [DenseMixChoice.projection,keys,List.length_map,DenseEightLog.keep]
    refine (List.length_filter_le _ _).trans ?_
    rw [DenseMixChoice.others]
    have le := DenseMixBound.length q n DenseMix.boot H
    simpa only [show DenseMix.boot.other = [] by rw [DenseMix.boot],List.length_nil,Nat.zero_add]
      using le
  by_contra miss
  have avoid : ∀ i < xs.length, ¬ turn H xs i := by
    intro i hi back
    exact miss (mem_biUnion.mpr ⟨i,mem_range.mpr (hi.trans_le len),
      mem_filter.mpr ⟨mem_univ _,back⟩⟩)
  exact unordered (mem_filter.mpr ⟨old,forwardOnly avoid (fullyCached old)⟩)

theorem mixedPrice (q : DenseMix.Policy m) (b : DenseMixChoice.Select) (n : Nat) :
    let p := DenseMixChoice.submit q b n
    (residual m p).card * 2^256 ≤
      min (DenseFirstPopulation.cacheBill q p n * 2^64)
        ((∑ i ∈ range n, (i+1)) * Fintype.card (Blocks.Table m) +
          (inOrder m p).card * 2^256) := by
  intro p
  apply le_min
  · have h := Nat.mul_le_mul_right (2^64) (DenseFirstPopulation.mixed_cache q b n)
    rw [Nat.mul_assoc _ (2^192),← pow_add] at h
    exact h
  · have sub : inOrder m p ⊆ residual m p := filter_subset _ _
    have eq : (residual m p \ inOrder m p).card + (inOrder m p).card =
        (residual m p).card := card_sdiff_add_card_eq_card sub
    rw [← eq,Nat.add_mul]
    apply Nat.add_le_add_right
    rw [show (2:Nat)^256 = (2^32)^8 by decide]
    exact (Nat.mul_le_mul_right _ (card_le_card (mixedSubset q b n))).trans
      (allTurns (mixedCuts q n DenseMix.boot) n)

/-- Use the new alternative only when it improves the earlier bill.
The first two terms retain the previous address volume and sampler
charges. All quantities are lifted to 256-bit units before addition. -/
theorem mixed (q : DenseMix.Policy m) (b : DenseMixChoice.Select) (n : Nat) :
    let p := DenseMixChoice.submit q b n
    (losses m p).card * 2^256 ≤
      ((729 * 2^32 + 465) * Fintype.card (Blocks.Table m) +
        31 * DenseWorkerBucket.volume m p) * 2^32 +
      min (DenseFirstPopulation.cacheBill q p n * 2^64)
        ((∑ i ∈ range n, (i+1)) * Fintype.card (Blocks.Table m) +
          (inOrder m p).card * 2^256) := by
  have h := Nat.mul_le_mul_right (2^32)
    (DenseFirstPopulation.price (DenseMixChoice.checked q b n))
  rw [Nat.add_mul,Nat.mul_assoc _ (2^224),Nat.mul_assoc _ (2^224),← pow_add] at h
  exact h.trans (Nat.add_le_add_left (mixedPrice q b n) _)

#print axioms mark
#print axioms Cuts
#print axioms followCut
#print axioms splice
#print axioms bindCuts
#print axioms noEight
#print axioms silent
#print axioms pureCuts
#print axioms readCuts
#print axioms workerCuts
#print axioms drawCuts
#print axioms stageCuts
#print axioms gkrCuts
#print axioms batchCuts
#print axioms outsideCuts
#print axioms beforeCuts
#print axioms stamp
#print axioms firstTime
#print axioms targets
#print axioms turn
#print axioms turns
#print axioms returnsToPrefix
#print axioms announced
#print axioms atCut
#print axioms singleTurn
#print axioms allTurns
#print axioms inside
#print axioms rising
#print axioms rank
#print axioms forces
#print axioms contained
#print axioms twentyFour
#print axioms shift
#print axioms fullyCached
#print axioms cachePrice
#print axioms held
#print axioms stored
#print axioms headHeld
#print axioms hopShape
#print axioms pull
#print axioms pullSet
#print axioms backwards
#print axioms oldPath
#print axioms terminalPrice
#print axioms generatedTerminal
#print axioms generatedRepeats
#print axioms generated
#print axioms initial
#print axioms initialChecked
#print axioms initialCuts
#print axioms initialBound
#print axioms follows
#print axioms firstLink
#print axioms nextLink
#print axioms linked
#print axioms finalOld
#print axioms terminalOld
#print axioms splitLoss
#print axioms price
#print axioms population
#print axioms report
#print axioms offer
#print axioms reportLog
#print axioms reportWords
#print axioms offerLog
#print axioms emitted
#print axioms offerSpec
#print axioms receipt
#print axioms mixedStep
#print axioms mixedCuts
#print axioms ordered
#print axioms forwardOnly
#print axioms inOrder
#print axioms distinctLinks
#print axioms mixedSubset
#print axioms mixedPrice
#print axioms mixed

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstCached
