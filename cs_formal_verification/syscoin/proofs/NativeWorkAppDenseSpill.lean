import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseDepot
import NativeWorkAppDenseAffineBase
import NativeWorkAppDenseLookup
import NativeWorkAppDenseOutside
import NativeWorkAppDenseQueryCall
import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseRank
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseSerialMass
import NativeWorkAppDenseSerial
import NativeWorkAppDenseSegment
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseDriver
import NativeWorkAppDenseMix
import NativeWorkAppDenseMixedRetry
import NativeWorkAppDenseDrawBoot
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseJournal
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseEightKeys
import NativeWorkFirstChronology
import NativeWorkFirstCoverage
import NativeWorkFirstJoint
import NativeWorkFirstAdmission
import NativeWorkHashRead
import NativeWorkSchedule

/-!
FF09 v33, CPU lane, e416fe9846dccd29fdcb70408140a673332facfd.
All imports use this pin, including DenseCallerCharge, SHA-256
d898896e2daf08e57650b4de3699dce6ef04a5140d6a4186d847a75707fd7fdd.

Work in the restricted original table experiment. Count the event that
at least one of the 2^256 seed vectors has a lane whose initial window consists
entirely of misses. This one union suffices even if every recipe and
every attempt sees a different seed, possibly selected using earlier
answers. The projection counts only the low word of each probe. The
other cells of the table remain free. No sampling over dispatchers.

The threshold below is an analytic alarm. It never shortens a worker
run or changes acceptance. The two fixed priorities bound exposure,
including losers. They do not establish ordered execution. In particular
the original first-priority rejection at tick 7829 remains in force.
-/

set_option autoImplicit false
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSpill

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open DenseDispatch (Oracle Input key)
open DenseDriver (Exposure)
open DenseMix (Frame)
open DenseExposure (Cell seen)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseContest.search
attribute [local irreducible] DenseJournal.search DenseNextCommit.run Fintype.card

noncomputable section

/-! ## Exact finite counts for a prespecified set of probe cells -/

namespace Window

open Finset
open DenseExposure (Value)
open DenseDomain (domain oracle)
open DenseMinimum (addr)
open DenseLaneBounds (AllMiss)

/-- Binomial lower bound in integer form, without division or logarithms. -/
theorem linear (a d n : Nat) : a^n * (a + n*d) ≤ (a+d)^n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a * (a + (n+1)*d) ≤ (a + n*d) * (a+d) := by
      calc
        _ ≤ a * (a + (n+1)*d) + n*d*d := Nat.le_add_right _ _
        _ = _ := by ring
    calc
      _ = a^n * (a * (a + (n+1)*d)) := by rw [pow_succ,Nat.mul_assoc]
      _ ≤ a^n * ((a + n*d) * (a+d)) := Nat.mul_le_mul_left _ h
      _ = a^n * (a + n*d) * (a+d) := (Nat.mul_assoc ..).symm
      _ ≤ (a+d)^n * a * (a+d) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,Nat.mul_right_comm]

theorem chunk (a d n b : Nat) (pos : 0 < a) (room : 33*a ≤ (a+n*d)*32)
    (sum : b = a + d) : a^n * 33 ≤ b^n * 32 := by
  subst b
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc
    _ = a^n * (33*a) := Nat.mul_assoc ..
    _ ≤ a^n * ((a+n*d)*32) := Nat.mul_le_mul_left _ room
    _ = a^n * (a+n*d) * 32 := (Nat.mul_assoc ..).symm
    _ ≤ (a+d)^n * a * 32 := Nat.mul_le_mul_right 32 (linear a d n)
    _ = _ := Nat.mul_right_comm ..

theorem group (a b : Nat) (step : a * 33 ≤ b * 32) : a^23 * 2 ≤ b^23 := by
  have h := Nat.pow_le_pow_left step 23
  rw [Nat.mul_pow,Nat.mul_pow] at h
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < (32 : Nat)^23)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (by decide : 2 * (32 : Nat)^23 ≤ 33^23)).trans h

theorem amplify (a b n r : Nat) (step : a^n * 33 ≤ b^n * 32) :
    a^(n*23*r) * 2^r ≤ b^(n*23*r) := by
  have h := Nat.pow_le_pow_left (group _ _ step) r
  simpa only [Nat.mul_pow,Nat.pow_mul] using h

/-- 23 whole 65536-probe chunks cost at least one bit of survival.
467 bits pay for 256 seed bits, one lane bit and 210 remaining bits. -/
def laneWindow : Nat := 65536 * 23 * 467

theorem constants : laneWindow = 703922176 ∧ laneWindow ≤ DenseRank.cap ∧
    32^23 * 2 ≤ (33 : Nat)^23 ∧ 2^46 ≤ (140737484025066 : Nat) := by
  rewrite [DenseRank.constants.1]
  decide

/-- Transport the count in the exponent while all powers are open.
Only the small side conditions on the chunk are evaluated. -/
theorem decay_at (a d n b r w : Nat)
    (pos : 0 < a) (room : 33*a ≤ (a+n*d)*32) (sum : b = a+d)
    (width : w = n*23*r) :
    a^w * 2^r ≤ b^w := by
  subst w
  exact amplify a b n r (chunk a d n b pos room sum)

theorem decay : (2^32 - 2048 : Nat)^laneWindow * 2^467 ≤ (2^32 : Nat)^laneWindow :=
  decay_at (2^32 - 2048) 2048 65536 (2^32) 467 laneWindow
    (by decide) (by decide) (by decide) rfl

/-- Exactly the 2048 passing low words for 21 bits are excluded. -/
def low (i : Fin 2048) : Value :=
  ⟨i.val,Nat.lt_trans i.isLt (by decide : 2048 < (2 : Nat)^32)⟩

def rejected : Finset Value := univ \ (univ.image low)

theorem low_inj : Function.Injective low := by
  intro i j eq
  have vals := congrArg (fun x : Value => x.val) eq
  exact Fin.ext vals

theorem complement_card (n k : Nat) (f : Fin k → Fin n) (inj : Function.Injective f) :
    ((univ : Finset (Fin n)) \ (univ.image f)).card = n - k := by
  rw [card_sdiff_of_subset (subset_univ (univ.image f)),card_image_of_injective _ inj,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]

theorem rejected_card : rejected.card = 2^32 - 2048 :=
  complement_card (2^32) 2048 low low_inj

theorem miss_word (w : Word) (miss : HashRead.passes w 21 = false) :
    w.toFin ∈ rejected := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro bad
  obtain ⟨i,_,eq⟩ := mem_image.mp bad
  have val : i.val = w.toNat := congrArg Fin.val eq
  have win : HashRead.passes w 21 = true := by
    unfold HashRead.passes
    apply decide_eq_true
    rw [← val]
    exact Nat.le_of_lt_succ i.isLt
  have absurdEq := miss.symm.trans win
  cases absurdEq

def allowed (T : Finset Cell) (x : Cell) : Finset Value :=
  if x ∈ T then rejected else univ

theorem held_count {D T : Finset Cell} (sub : T ⊆ D) :
    (univ.filter (fun i : D => i.val ∈ T)).card = T.card := by
  apply card_bij (fun i _ => i.val)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · exact fun x hx => ⟨⟨x,sub hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem rectangle {D T : Finset Cell} (sub : T ⊆ D) :
    (Fintype.piFinset (fun i : D => allowed T i)).card =
      (2^32)^((D \ T).card) * (2^32 - 2048)^T.card := by
  rw [Fintype.card_piFinset,← DenseExposure.free_count,← held_count sub,
    ← prod_const,← prod_const,prod_filter,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i.val ∈ T
  · rw [allowed,ite_eq_left h,ite_eq_right (not_not.mpr h),ite_eq_left h,one_mul,rejected_card]
  · rw [allowed,ite_eq_right h,ite_eq_left h,ite_eq_right h,mul_one,card_univ,Fintype.card_fin]

theorem restrictive {m : Nat} {T : Finset Cell} (sub : T ⊆ domain m)
    (S : Finset (Blocks.Table m))
    (onlyMiss : ∀ t ∈ S, ∀ x ∈ T, (oracle t x.1 x.2).toFin ∈ rejected) :
    S.card ≤ (2^32)^((domain m \ T).card) * (2^32 - 2048)^T.card := by
  rw [← rectangle sub]
  apply card_le_card_of_injOn (DenseDomain.encode (e := m))
  · intro t ht
    apply Fintype.mem_piFinset.mpr
    intro i
    unfold allowed
    split
    · rename_i hi
      exact onlyMiss t ht i.val hi
    · exact mem_univ _
  · intro t _ u _ eq
    simpa only [DenseDomain.restore_encode] using congrArg DenseDomain.restore eq

theorem power_at_count (a b r w k : Nat) (size : k = w)
    (bound : a^w * 2^r ≤ b^w) : a^k * 2^r ≤ b^k := by
  subst k
  exact bound

theorem price_rectangle {m : Nat} {T : Finset Cell} (sub : T ⊆ domain m)
    (size : T.card = laneWindow) (S : Finset (Blocks.Table m))
    (onlyMiss : ∀ t ∈ S, ∀ x ∈ T, (oracle t x.1 x.2).toFin ∈ rejected) :
    S.card * 2^467 ≤ Fintype.card (Blocks.Table m) := by
  have count := restrictive sub S onlyMiss
  have tail := power_at_count (2^32 - 2048) (2^32) 467 laneWindow T.card size decay
  refine (Nat.mul_le_mul_right _ count).trans ?_
  rw [Nat.mul_assoc,DenseDomain.total,← card_sdiff_add_card_eq_card sub,Nat.pow_add]
  exact Nat.mul_le_mul_left _ tail

/-- Index the event of a long losing prefix. Array padding and any
other data in a Seed are immaterial to the canonical raw key. -/
abbrev Vector8 := Fin 8 → Value
abbrev Index := Vector8 × Fin 2

def code (a : Seed) : Vector8 := fun i => (a.get i).toFin

def cfg (v : Vector8) : Input :=
  ⟨⟨(List.ofFn fun i => BitVec.ofFin (v i)).toArray⟩,21⟩

theorem canonical (a : Seed) : cfg (code a) = DenseParallelFifth.spec a := by
  simp only [cfg,code,DenseParallelFifth.spec,BitVec.ofFin_toFin]

def atProbe (u : Index) (j : Fin laneWindow) : Cell :=
  (key (cfg u.1) (addr u.2.val j.val),0)

def cells (u : Index) := univ.image (atProbe u)

theorem distinct (u : Index) : Function.Injective (atProbe u) := by
  intro i j eq
  have hi : addr u.2.val i.val < NativeWorkSchedule.limit :=
    NativeWorkSchedule.nonce_bound u.2.isLt (Nat.lt_of_lt_of_le i.isLt constants.2.1)
  have hj : addr u.2.val j.val < NativeWorkSchedule.limit :=
    NativeWorkSchedule.nonce_bound u.2.isLt (Nat.lt_of_lt_of_le j.isLt constants.2.1)
  have raw : key (cfg u.1) (addr u.2.val i.val) = key (cfg u.1) (addr u.2.val j.val) :=
    congrArg Prod.fst eq
  have same := ((DenseSerial.Mass.key_iff hi hj).mp raw).2
  exact Fin.ext (NativeWorkSchedule.nonce_injective (i := i.val) (j := j.val)
    u.2.isLt u.2.isLt same).2

theorem size (u : Index) : (cells u).card = laneWindow := by
  rw [cells,card_image_of_injective _ (distinct u),card_univ,Fintype.card_fin]

theorem inside (m : Nat) (u : Index) : cells u ⊆ domain m := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  unfold atProbe
  apply DenseDomain.mem_iff.mpr
  rewrite [key,List.length_append,List.length_ofFn]
  exact Nat.le_add_left 10 m

def misses (m : Nat) (u : Index) : Finset (Blocks.Table m) :=
  DenseLaneBounds.bucket fun t => AllMiss (oracle t) (cfg u.1) u.2.val laneWindow

theorem single (m : Nat) (u : Index) :
    (misses m u).card * 2^467 ≤ Fintype.card (Blocks.Table m) := by
  refine price_rectangle (inside m u) (size u) _ ?_
  intro t ht x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact miss_word _ ((DenseLaneBounds.mem_bucket.mp ht).2 j.val j.isLt)

def rare (m : Nat) : Finset (Blocks.Table m) :=
  univ.biUnion (misses m)

/-- Count the vector and the extra binary coordinate symbolically.
In particular the index type is never enumerated. -/
theorem vector_card_at (n d bits : Nat) (width : bits = d*n) :
    Fintype.card (Fin n → Fin (2^d)) = 2^bits := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,width,Nat.pow_mul]

theorem index_card_at (n d bits : Nat) (width : bits = d*n+1) :
    Fintype.card ((Fin n → Fin (2^d)) × Fin 2) = 2^bits := by
  rw [Fintype.card_prod,vector_card_at n d (d*n) rfl,Fintype.card_fin,width,pow_succ]

theorem vectors : Fintype.card Index = 2^257 :=
  index_card_at 8 32 257 rfl

theorem cancel_power (a N r q k : Nat) (split : r = q+k)
    (h : a * 2^r ≤ 2^k * N) : a * 2^q ≤ N := by
  have pos : 0 < (2 : Nat)^k := Nat.pow_pos (by decide)
  refine Nat.le_of_mul_le_mul_right ?_ pos
  rw [Nat.mul_assoc,← Nat.pow_add,← split,Nat.mul_comm N]
  exact h

theorem combine {a N : Nat} (h : a * 2^467 ≤ 2^257 * N) :
    a * 2^210 ≤ N :=
  cancel_power a N 467 210 257 rfl h

/-- One union on the original table space. No factor for the number
of recipes, returns, scheduler branches, invocations or later visits. -/
theorem mass (m : Nat) : (rare m).card * 2^210 ≤ Fintype.card (Blocks.Table m) := by
  apply combine
  unfold rare
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := (univ : Finset Index)) (fun u _ => single m u)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,vectors]

theorem union_member {α β : Type} [Fintype α] [DecidableEq β]
    (family : α → Finset β) (i : α) (x : β) (hx : x ∈ family i) :
    x ∈ univ.biUnion family :=
  mem_biUnion.mpr ⟨i,mem_univ i,hx⟩

attribute [local irreducible] Finset.biUnion Finset.univ

theorem in_rare (m : Nat) (u : Index) (t : Blocks.Table m)
    (h : t ∈ misses m u) : t ∈ rare m :=
  union_member (misses m) u t h

/-- A first-hit bound for every counterfactual seed simultaneously.
The test is on a common table, with no condition on reaching the job. -/
def Short (H : Oracle) :=
  ∀ a : Seed, ∀ i < 2, ¬ AllMiss H (DenseParallelFifth.spec a) i laneWindow

theorem outside {m : Nat} {t : Blocks.Table m} (off : t ∉ rare m) : Short (oracle t) := by
  intro a i lane miss
  rw [← canonical] at miss
  let u : Index := (code a,⟨i,lane⟩)
  have h : t ∈ misses m u := by
    unfold misses
    exact DenseLaneBounds.mem_bucket.mpr ⟨mem_univ t,miss⟩
  exact off (in_rare m u t h)

end Window

attribute [local irreducible] Window.rare Finset.biUnion Finset.univ

/-! ## The public fork

Before four reports the selectors have no influence on the program.
The fourth report leaves the interpreter idle. Its clock is already
past the boot route, so a missing offer stops all selectors there.
The argument allows malformed inputs, no launch and any fuel. -/

namespace FirstFour

open DenseMix (Notice)
open DenseBatchPosting (Selector Setup)
open DenseParallelFifth (tick reports)

/-- A pending report has already consumed a digest tick. -/
def owed : DenseDriver.Mode → Nat
  | .publish .. => 1
  | _ => 0

theorem owed_le (q : DenseDriver.Mode) : owed q ≤ 1 := by
  cases q <;> simp [owed]

def aligned (c : DenseDriver.Cursor) (hs : List Notice) : Prop :=
  c.tick = tick hs ∧ c.sid = reports hs ∧ 2*c.sid + owed c.mode ≤ c.tick ∧
  (c.sid < 4 ∨ (c.sid = 4 ∧ c.mode = .idle ∧
    ∃ rep pre, hs = .worker (.report rep) :: pre))

def kept (f : Frame) : Prop := f.live = true → aligned f.cursor f.history

theorem workerTick (x : DenseDispatch.Public) (hs : List Notice) :
    tick (DenseParallelFifth.push x hs) = tick hs + 1 := by
  cases x <;> rfl

theorem sameSlot {c : DenseDriver.Cursor} {hs : List Notice} {i t : Nat}
    (lt : i < 4) (low : 2*i ≤ t)
    (time : c.tick = t+1) (same : c.sid = i)
    (clock : c.tick = tick hs) (num : c.sid = reports hs) : aligned c hs := by
  refine ⟨clock,num,?_,.inl (by rw [same]; exact lt)⟩
  rw [time,same]
  exact Nat.add_le_add low (owed_le c.mode)

theorem nextOK (H : Oracle) {c : DenseDriver.Cursor} {hs : List Notice}
    {cmd : DenseDriver.Choice} {node : DenseDriver.Node}
    (h : aligned c hs) (lt : c.sid < 4) (step : DenseDriver.next c cmd = some node) :
    aligned (node.run H).state (DenseMix.publicSignal (node.run H).notice :: hs) := by
  obtain ⟨t,i,phase⟩ := c
  have clock : t = tick hs := h.1
  have num : i = reports hs := h.2.1
  have credit : 2*i + owed phase ≤ t := h.2.2.1
  have low : 2*i ≤ t := Nat.le_trans (Nat.le_add_right _ _) credit
  change i < 4 at lt
  cases phase <;> cases cmd <;>
    simp only [DenseDriver.next,Bind.bind,pure,Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at step <;> try contradiction
  · obtain ⟨_,_,out⟩ := step
    cases out
    apply sameSlot lt low
    · rfl
    · rfl
    · exact congrArg Nat.succ clock
    · exact num
  · obtain ⟨p,_,rfl⟩ := step
    rw [DenseDriver.worker_step]
    apply sameSlot lt low
    · rfl
    · rfl
    · exact (congrArg Nat.succ clock).trans (workerTick p.visible hs).symm
    · exact num.trans (DenseParallelFifth.reports_push p.visible hs).symm
  · obtain ⟨_,_,out⟩ := step
    cases out
    apply sameSlot lt low
    · rfl
    · rfl
    · exact congrArg Nat.succ clock
    · exact num
  · cases step
    apply sameSlot lt low
    · rfl
    · rfl
    · exact congrArg Nat.succ clock
    · exact num
  · rename_i rep _
    cases step
    change 2*i + 1 ≤ t at credit
    refine ⟨congrArg Nat.succ clock,congrArg Nat.succ num,?_,?_⟩
    · change 2*(i+1) + 0 ≤ t+1
      omega
    · by_cases short : i+1 < 4
      · exact .inl short
      · have four : i+1 = 4 := by omega
        exact .inr ⟨four,rfl,rep,hs,rfl⟩

theorem deadEnd (H : Oracle) (c : DenseDriver.Cursor) (a : DenseDriver.Choice)
    (no : DenseDriver.next c a = none) :
    (DenseDriver.run H (fun _ => some a) 1 c []).reason ≠ .fuel := by
  rw [DenseDriver.run]
  split
  · intro eq
    contradiction
  · simp [no]

theorem motion {m : Nat} (H : Oracle) (f : Frame) (cmd : DenseMix.Instruction m)
    (h : aligned f.cursor f.history) (lt : f.cursor.sid < 4) :
    kept (DenseMix.advance f cmd H).value := by
  cases cmd with
  | stop =>
    intro live
    change false = true at live
    contradiction
  | regular k len =>
    intro _
    exact ⟨h.1,h.2.1,h.2.2.1,.inl lt⟩
  | worker a =>
    intro live
    let ctl : DenseDriver.Controller := fun _ => some a
    change decide ((DenseDriver.run H ctl 1 f.cursor []).reason = .fuel) = true at live
    cases step : DenseDriver.next f.cursor a with
    | none => exact False.elim (deadEnd H f.cursor a step (of_decide_eq_true live))
    | some node =>
      have once := DenseSerial.step H (ctl := ctl) (pre := []) (cmd := a) rfl step 0
      change aligned (DenseDriver.run H ctl 1 f.cursor []).state
        ((DenseDriver.run H ctl 1 f.cursor []).signals.map DenseMix.publicSignal ++ f.history)
      rw [once]
      exact nextOK H h lt step

theorem noOffer (m : Nat) (b : Setup) (f : Frame) (s : Selector)
    (four : reports f.history = 4)
    (late : 6 < tick f.history) (clear : DenseParallelFifth.view f.history = none)
    (posted : ∃ rep pre, f.history = .worker (.report rep) :: pre)
    (off : DenseBatchPosting.atFourth b f.history = none) :
    (DenseBatchPosting.route m b s).policy f.history = .stop := by
  have absent : (DenseBatchPosting.route m b s).offer f.history = none := by
    change (DenseBatchPosting.atFourth b f.history).map Prod.snd = none
    rewrite [off]
    rfl
  have after : DenseBatchPosting.respond m b f.history =
      DenseBatchPosting.afterJob m b f.history := by
    obtain ⟨rep,pre,eq⟩ := posted
    rewrite [eq]
    rfl
  have done : (DenseBatchPosting.route m b s).prior f.history = .stop := by
    change DenseBatchPosting.prior m b f.history = .stop
    rewrite [DenseBatchPosting.later b m late,after,DenseBatchPosting.afterJob,four]
    rfl
  simp only [DenseParallelFifth.Route.policy,four,↓reduceIte,clear,absent,done]

theorem silentStop {m : Nat} (H : Oracle) (p : DenseMix.Policy m) (n : Nat) (f : Frame)
    (go : DenseMix.proceed f = true) (halt : p f.history = .stop) :
    (DenseMix.run p (n+1) f H).log = [] := by
  rw [DenseMixedRetry.next_frame p f H n go,halt]
  exact DenseCausalSchedule.silent p n (DenseMix.advance f (.stop : DenseMix.Instruction m) H).value H rfl

theorem forkAt (m : Nat) (b : Setup) (H : Oracle) (n : Nat) (x : Frame) (ok : kept x) :
    (∀ s t : Selector, (DenseMix.run (DenseBatchPosting.route m b s).policy n x H).log =
      (DenseMix.run (DenseBatchPosting.route m b t).policy n x H).log) ∨
    ∃ (head : List Exposure) (f : Frame) (k : Nat) (a : Seed),
      ∀ s : Selector, DenseParallelFifth.Ready (DenseBatchPosting.route m b s) f a ∧
        (DenseMix.run (DenseBatchPosting.route m b s).policy n x H).log =
          head ++ (DenseMix.run (DenseBatchPosting.route m b s).policy k f H).log := by
  induction n generalizing x with
  | zero =>
    left
    intro s t
    rw [DenseMix.run,DenseMix.run]
  | succ n ih =>
    by_cases go : DenseMix.proceed x = true
    · have live : x.live = true := (Bool.and_eq_true_iff.mp go).1
      have h := ok live
      rcases h.2.2.2 with lt | ⟨sid,idle,posted⟩
      · have early : reports x.history ≠ 4 := by rw [← h.2.1]; exact Nat.ne_of_lt lt
        let cmd := DenseBatchPosting.prior m b x.history
        let y := DenseMix.advance x cmd H
        have common (s : Selector) :
            (DenseMix.run (DenseBatchPosting.route m b s).policy (n+1) x H).log =
              y.log ++ (DenseMix.run (DenseBatchPosting.route m b s).policy n y.value H).log := by
          have pick : (DenseBatchPosting.route m b s).policy x.history = cmd := by
            rewrite [DenseParallelFifth.Route.policy,ite_eq_right early]
            rfl
          rewrite [DenseMixedRetry.next_frame (DenseBatchPosting.route m b s).policy x H n go,pick]
          rfl
        rcases ih y.value (motion H x cmd h lt) with same | ⟨pre,f,k,a,shared⟩
        · left
          intro s t
          rw [common s,common t,same s t]
        · right
          refine ⟨y.log ++ pre,f,k,a,?_⟩
          intro s
          exact ⟨(shared s).1,by rw [common s,(shared s).2,List.append_assoc]⟩
      · have four : reports x.history = 4 := h.2.1.symm.trans sid
        have late : 6 < tick x.history := by
          have credit := h.2.2.1
          rw [sid,h.1] at credit
          omega
        have clear : DenseParallelFifth.view x.history = none := by
          obtain ⟨rep,pre,eq⟩ := posted
          rewrite [eq]
          rfl
        cases out : DenseBatchPosting.atFourth b x.history with
        | none =>
          have nil (s : Selector) := silentStop H (DenseBatchPosting.route m b s).policy n x go
            (noOffer m b x s four late clear posted out)
          exact .inl fun s t => (nil s).trans (nil t).symm
        | some pair =>
          obtain ⟨ws,a⟩ := pair
          have cur : x.cursor = ⟨tick x.history,4,.idle⟩ := by
            refine Eq.trans (show x.cursor = ⟨x.cursor.tick,x.cursor.sid,x.cursor.mode⟩ from rfl) ?_
            rw [h.1,sid,idle]
          have port : DenseBatchPosting.At x (tick x.history) 4 :=
            ⟨cur,live,rfl,four,late.le⟩
          exact .inr ⟨[],x,n+1,a,fun s =>
            ⟨DenseBatchPosting.fourth_ready port clear out m s,rfl⟩⟩
    · left
      intro s t
      rw [DenseMix.run,ite_eq_right go,DenseMix.run,ite_eq_right go]

end FirstFour

theorem fork (m : Nat) (b : DenseBatchPosting.Setup) (H : Oracle) (fuel : Nat) :
    (∀ s t : DenseBatchPosting.Selector,
      (DenseMix.run (DenseBatchPosting.route m b s).policy fuel DenseMix.boot H).log =
      (DenseMix.run (DenseBatchPosting.route m b t).policy fuel DenseMix.boot H).log) ∨
    ∃ (head : List DenseDriver.Exposure) (f : DenseMix.Frame) (k : Nat) (a : Seed),
      ∀ s : DenseBatchPosting.Selector,
        DenseParallelFifth.Ready (DenseBatchPosting.route m b s) f a ∧
        (DenseMix.run (DenseBatchPosting.route m b s).policy fuel DenseMix.boot H).log =
          head ++ (DenseMix.run (DenseBatchPosting.route m b s).policy k f H).log := by
  apply FirstFour.forkAt m b H fuel DenseMix.boot
  intro _
  exact ⟨rfl,rfl,le_rfl,.inl (by decide)⟩

/-! ## Prefixes of the public caller

A prefix is charged against the same lane windows as its completion.
No completion is required of production. -/

open DenseLaneBounds (Slice Log priority)
open DenseParallelFifth (spec)
open DenseBatchPosting (Selector)
open DenseCallerCharge (fee fee_eq log_limit after_limit)
open DenseCallerCharge.Admission (offer registered expanded base outer menu spill overflow)
open DenseCausalSchedule.Budget (Registry compile)
open DenseFirstCoverage (Recipe)
open Window (Short laneWindow)

variable {m : Nat} {H : Oracle} {U A : Type}

def probes (a : Seed) : Finset Cell :=
  (Finset.univ : Finset (Fin 2 × Fin laneWindow)).image fun z =>
    (key (spec a) (DenseMinimum.addr z.1.val z.2.val),0)

theorem probes_size (a : Seed) : (probes a).card ≤ 2 * laneWindow := by
  unfold probes
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem capped {a : Seed} {w i : Nat} {ns : List Nat} {xs : Log}
    (short : Short H) (slice : Slice H (spec a) w ns xs) (lane : i < 2) :
    DenseLaneBounds.atLane ns i ≤ laneWindow := by
  by_contra! long
  apply short a i lane
  obtain ⟨hit,h⟩ := slice.lanes i lane
  intro j lt
  exact h.2.1 j (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) long)

theorem probe_sub {a : Seed} {w : Nat} {ns : List Nat} {xs : Log}
    (short : Short H) (slice : Slice H (spec a) w ns xs) :
    seen xs ⊆ probes a := by
  intro x hx
  obtain ⟨i,lane,j,lt,eq⟩ := DenseLaneBounds.row_out slice.account hx
  have two : (spec a).width = 2 := rfl
  rw [two] at lane eq
  have small := Nat.lt_of_lt_of_le lt (capped short slice lane)
  exact Finset.mem_image.mpr ⟨(⟨i,lane⟩,⟨j,small⟩),Finset.mem_univ _,eq.symm⟩

theorem prefix_sub (p : DenseMix.Policy m) (H : Oracle) (f : Frame) (n k : Nat) :
    seen (DenseMix.run p n f H).log ⊆ seen (DenseMix.run p (n+k) f H).log := by
  induction n generalizing f with
  | zero =>
    rewrite [DenseMix.run,DenseJournal.fixed,DenseExposure.empty]
    exact Finset.empty_subset _
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases go : DenseMix.proceed f = true
    · rw [DenseMixedRetry.next_frame p f H n go,DenseMixedRetry.next_frame p f H (n+k) go]
      simp only [DenseMixedRetry.pay,DenseExposure.append]
      intro x hx
      rcases Finset.mem_union.mp hx with left | rest
      · exact Finset.mem_union.mpr (.inl left)
      · exact Finset.mem_union.mpr (.inr
          (ih (DenseMix.advance f (p f.history) H).value rest))
    · rewrite [DenseMix.run,ite_eq_right go,DenseMix.run,ite_eq_right go]
      exact fun _ h => h

theorem started_sub {r : DenseParallelFifth.Route m} {f : Frame} {a : Seed}
    (ready : DenseParallelFifth.Ready r f a) (short : Short H) (k : Nat) :
    seen (DenseMix.run r.policy k f H).log ⊆ probes a := by
  obtain ⟨ss,os,xs,last,z,path,full,_⟩ := DenseParallelFifth.all_tables ready H
  have inc := prefix_sub r.policy H f k DenseParallelFifth.fuel
  rewrite [full (k + DenseParallelFifth.fuel) (Nat.le_add_left _ _)] at inc
  have wide : 16 < (spec a).bits := (by decide : 16 < 21)
  exact Finset.Subset.trans inc (probe_sub short
    (DenseLaneBounds.from_segment wide (DenseParallelFifth.segment path)))

def mixLog (m : Nat) (b : DenseBatchPosting.Setup) (fuel : Nat)
    (H : Oracle) (s : Selector) : Log :=
  (DenseMix.run (DenseBatchPosting.route m b s).policy fuel DenseMix.boot H).log

theorem common (m : Nat) (b : DenseBatchPosting.Setup) (fuel : Nat) (s₀ : Selector)
    (short : Short H) :
    ∃ T : Finset Cell, T.card ≤ 2 * laneWindow ∧
      ∀ s, seen (mixLog m b fuel H s) ⊆ seen (mixLog m b fuel H s₀) ∪ T := by
  unfold mixLog
  rcases fork m b H fuel with same | ⟨head,f,k,a,shared⟩
  · refine ⟨∅,by simp,?_⟩
    intro s
    rewrite [same s s₀]
    exact Finset.subset_union_left
  · refine ⟨probes a,probes_size a,?_⟩
    intro s
    rw [(shared s).2,(shared s₀).2,DenseExposure.append,DenseExposure.append]
    intro x hx
    rcases Finset.mem_union.mp hx with old | later
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl old)))
    · exact Finset.mem_union.mpr (.inr (started_sub (shared s).1 short k later))

theorem fixed_header (head xs ys : Log) (op : Exposure) (T : Finset Cell)
    (sub : seen xs ⊆ seen ys ∪ T) :
    seen (head ++ (op :: xs)) ⊆ seen (head ++ (op :: ys)) ∪ T := by
  rw [DenseExposure.append head (op :: xs),DenseExposure.append head (op :: ys),
    DenseExposure.cons op xs,DenseExposure.cons op ys]
  intro x hx
  rcases Finset.mem_union.mp hx with h | mem
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))
  rcases Finset.mem_union.mp mem with h | tail
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
      (Finset.mem_union.mpr (.inl h)))))
  rcases Finset.mem_union.mp (sub tail) with h | e
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
      (Finset.mem_union.mpr (.inr h)))))
  · exact Finset.mem_union.mpr (.inr e)

def publicLog (m : Nat) (r : Recipe) (H : Oracle) (s : Selector) : Log :=
  (DenseBatchPosting.publicRun m r.fields.jobs r.fields.base r.fields.extra s H).log

/-- Peel the fixed public header at the entry level before projecting
logs. The runner and its fuel stay abstract during the set calculation. -/
theorem lift_common (u v : Selector → DenseJournal.Entry Frame)
    (logs : Selector → Log) (head : Log) (op : Exposure) (s₀ : Selector)
    (vis : ∀ s, logs s = (u s).log)
    (ord : ∀ s, u s = ⟨(v s).value,head ++ (op :: (v s).log)⟩)
    (h : ∃ T : Finset Cell, T.card ≤ 2 * laneWindow ∧
         ∀ s, seen (v s).log ⊆ seen (v s₀).log ∪ T) :
    ∃ T : Finset Cell, T.card ≤ 2 * laneWindow ∧
      ∀ s, seen (logs s) ⊆ seen (logs s₀) ∪ T := by
  obtain ⟨T,sz,inc⟩ := h
  refine ⟨T,sz,?_⟩
  intro s
  rewrite [vis s,vis s₀,ord s,ord s₀]
  exact fixed_header head (v s).log (v s₀).log op T (inc s)

theorem public_common_at (m : Nat) (r : Recipe) (fuel : Nat) (s₀ : Selector)
    (short : Short H) (u : Selector → DenseJournal.Entry Frame) (logs : Selector → Log)
    (vis : ∀ s, logs s = (u s).log)
    (pub : ∀ s, u s = DenseBatchPosting.publicWith fuel m r.fields.jobs
      r.fields.base r.fields.extra s H) :
    ∃ T : Finset Cell, T.card ≤ 2 * laneWindow ∧
      ∀ s, seen (logs s) ⊆ seen (logs s₀) ∪ T := by
  let b := DenseBatchPosting.config r.fields.jobs r.fields.base r.fields.extra false H
  let pre := DenseLookup.header b.v r.fields.extra
  let head := (DenseDepot.build (DenseAffineBase.leaves r.fields.jobs) H).log
  have h := common m b fuel s₀ short
  unfold mixLog at h
  exact lift_common u
    (fun s => DenseMix.run (DenseBatchPosting.route m b s).policy fuel DenseMix.boot H)
    logs head (.full pre (H pre)) s₀ vis
    (fun s => (pub s).trans (DenseBatchPosting.ordered fuel m r.fields.jobs
      r.fields.base r.fields.extra s H)) h

theorem public_common (m : Nat) (r : Recipe) (s₀ : Selector) (short : Short H) :
    ∃ T : Finset Cell, T.card ≤ 2 * laneWindow ∧
      ∀ s, seen (publicLog m r H s) ⊆ seen (publicLog m r H s₀) ∪ T := by
  exact public_common_at m r DenseBatchPosting.budget s₀ short
    (fun s => DenseBatchPosting.publicRun m r.fields.jobs r.fields.base r.fields.extra s H)
    (publicLog m r H) (fun _ => rfl) (fun _ => rfl)

def through (m : Nat) (r : Recipe) (H : Oracle) (S : DenseCausalSchedule.Source) : Log :=
  (DenseCausalSchedule.run S m r.fields.jobs r.fields.base r.fields.extra H).log

theorem through_split (m : Nat) (r : Recipe) (H : Oracle) (S : DenseCausalSchedule.Source) :
    ∃ rest : Log, through m r H S = publicLog m r H (DenseCausalSchedule.selector S) ++ rest ∧
      (seen rest).card ≤ 256 := by
  let y := DenseBatchPosting.publicRun m r.fields.jobs r.fields.base r.fields.extra
    (DenseCausalSchedule.selector S) H
  let rest := (DenseFifthDelivery.resume m 31 y.value H).log
  refine ⟨rest,DenseCausalSchedule.ledger S m r.fields.jobs r.fields.base r.fields.extra H,?_⟩
  exact (log_limit rest).trans
    (Nat.mul_le_mul_right 8 (DenseCallerCharge.Admission.resume_length m y.value H))

/-- Both extra worker histories draw from ONE set of low words. Each
of the three resumes is conservatively allowed its own 32 full reads.
The first offer already paid for its own worker history. -/
theorem pooled (x y z old : Log) (T : Finset Cell)
    (size : T.card ≤ 2 * laneWindow)
    (covers : ∀ v : Log, v = x ∨ v = y ∨ v = z →
      ∃ front rest : Log, v = front ++ rest ∧ seen front ⊆ seen old ∪ T ∧
        (seen rest).card ≤ 256) :
    fee ((x ++ y) ++ z) old ≤ 2 * laneWindow + 768 := by
  obtain ⟨a,i,ex,hx,li⟩ := covers x (.inl rfl)
  obtain ⟨b,j,ey,hy,lj⟩ := covers y (.inr (.inl rfl))
  obtain ⟨c,k,ez,hz,lk⟩ := covers z (.inr (.inr rfl))
  have part (front rest : Log) (sub : seen front ⊆ seen old ∪ T) (v : Cell)
      (mem : v ∈ seen (front ++ rest)) (off : v ∉ seen old) : v ∈ T ∨ v ∈ seen rest := by
    rw [DenseExposure.append] at mem
    rcases Finset.mem_union.mp mem with f | e
    · exact Or.inl ((Finset.mem_union.mp (sub f)).resolve_left off)
    · exact Or.inr e
  have sub : seen ((x ++ y) ++ z) \ seen old ⊆ ((T ∪ seen i) ∪ seen j) ∪ seen k := by
    intro v hv
    obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hv
    rw [DenseExposure.append (x ++ y),DenseExposure.append x y,ex,ey,ez] at mem
    simp only [Finset.mem_union] at mem ⊢
    rcases mem with (l | r) | u
    · exact .inl (.inl (part a i hx v l off))
    · rcases part b j hy v r off with p | p
      · exact .inl (.inl (.inl p))
      · exact .inl (.inr p)
    · rcases part c k hz v u off with p | p
      · exact .inl (.inl (.inl p))
      · exact .inr p
  rw [fee_eq]
  have u := Finset.card_union_le T (seen i)
  have v := Finset.card_union_le (T ∪ seen i) (seen j)
  have w := Finset.card_union_le ((T ∪ seen i) ∪ seen j) (seen k)
  have small := Finset.card_le_card sub
  omega

theorem three (g : Registry) (m : Nat) (r : Recipe) (short : Short H) :
    fee ((through m r H (priority 0) ++ through m r H (priority 1)) ++
      (registered g m r H).log) (offer g m r H).log ≤ 2 * laneWindow + 768 := by
  let S := g.source r.fields.scheduler
  let old := (offer g m r H).log
  have same : old = publicLog m r H (DenseCausalSchedule.selector S) :=
    (DenseCallerCharge.Admission.offer_extension g m r H).1
  obtain ⟨T,size,inc⟩ := public_common m r (DenseCausalSchedule.selector S) short
  refine pooled (through m r H (priority 0)) (through m r H (priority 1))
    (through m r H S) old T size ?_
  intro v hv
  have aux (q : DenseCausalSchedule.Source) (eq : v = through m r H q) :
      ∃ front rest : Log, v = front ++ rest ∧ seen front ⊆ seen old ∪ T ∧
        (seen rest).card ≤ 256 := by
    obtain ⟨rest,split,bound⟩ := through_split m r H q
    refine ⟨publicLog m r H (DenseCausalSchedule.selector q),rest,eq.trans split,?_,bound⟩
    rewrite [same]
    exact inc _
  rcases hv with x | y | z
  · exact aux (priority 0) x
  · exact aux (priority 1) y
  · exact aux S z

def allowance (n : Nat) := 2 * laneWindow + 768 + n * 8

theorem append_cost (x y z tail old : Log) (n : Nat)
    (front : fee ((x ++ y) ++ z) old ≤ 2 * laneWindow + 768) (extra : fee tail old ≤ n * 8) :
    fee ((x ++ y) ++ (z ++ tail)) old ≤ allowance n := by
  rw [← List.append_assoc]
  exact (DenseCallerCharge.Admission.append_bound _ _ old).trans (Nat.add_le_add front extra)

theorem per_recipe (g : Registry) (p : DenseMix.Policy m) (n : Nat) (r : Recipe)
    (short : Short H) :
    fee (expanded g p n r H).log (offer g m r H).log ≤ allowance n := by
  rewrite [DenseCallerCharge.Admission.expanded_log,DenseCallerCharge.Admission.cover_log]
  let q := registered g m r H
  exact append_cost (through m r H (priority 0)) (through m r H (priority 1)) q.log
    (DenseMix.run p n q.value H).log (offer g m r H).log n
    (three g m r short) (after_limit p n q.value H _)

/-- The counterfactual ledger retains duplicates, incomplete attempts
and nonlaunches. Only their additional distinct cells are counted. -/
def threshold (book : DenseFirstCoverage.Plan U) (n : Nat) :=
  (DenseFirstCoverage.entries book).length * allowance n

theorem aggregate (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (short : Short H) :
    fee (outer g p n book H).log (base g m book H).log ≤ threshold book n := by
  let paid := (base g m book H).log
  have len : (menu book).length = (DenseFirstCoverage.entries book).length := by
    rw [menu,List.length_map]
  unfold threshold outer
  rewrite [← len]
  refine DenseCallerCharge.Admission.collect_limit (expanded g p n) (menu book)
    H paid (allowance n) ?_
  intro r mem
  exact (DenseCallerCharge.Admission.larger_prior (expanded g p n r H).log
    (offer g m r H).log paid (DenseCallerCharge.Admission.included (offer g m) mem H)).trans
      (per_recipe g p n r short)

/-! ## Discharge both numerical premises on the original population -/

open DenseCallerCharge.Admission (overrun)
open DenseFirstJoint (Population chance sample)
open DenseFirstCoverage (History anyMiss anyOther)
open GuestPublication (Command)
open DenseFirstAdmission (JobTable)

theorem spill_sub (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) :
    spill g p n book (overflow (threshold book n)) ⊆ Window.rare m := by
  intro t hit
  by_contra off
  have le := aggregate g p n book (Window.outside off)
  rw [fee_eq] at le
  exact Nat.not_lt_of_ge le (DenseLaneBounds.mem_bucket.mp hit).2

/-- Removing any already paid event can only decrease the cardinality.
Use the very same population size for both estimates. -/
theorem leftover {α : Type} [DecidableEq α] (x y z : Finset α) (sub : x ⊆ z)
    (N : Nat) (mass : z.card * 2^210 ≤ N) : (x \ y).card ≤ N / 2^210 := by
  have le : x \ y ⊆ z := fun _ h => sub (Finset.mem_sdiff.mp h).1
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : Nat)^210)]
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card le)).trans mass

theorem outside_count (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (paid : Finset (Blocks.Table m)) :
    (spill g p n book (overflow (threshold book n)) \ paid).card ≤
      Fintype.card (Blocks.Table m) / 2^210 := by
  exact leftover (spill g p n book (overflow (threshold book n))) paid
    (Window.rare m) (spill_sub g p n book) _ (Window.mass m)

theorem fits (N v : Nat) (small : v ≤ 2916) :
    DenseCallerCharge.fits209 v (N / 2^210) N = true := by
  apply DenseCallerCharge.Admission.sufficient small
  rw [show (256 : Nat) = 210 + 46 by rfl,Nat.pow_add,← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.div_mul_le_self N (2^210))).trans ?_
  rw [Nat.mul_comm N]
  exact Nat.mul_le_mul_right _ Window.constants.2.2.2

theorem numeric (v : Nat) (small : v ≤ 2916) :
    allowance 0 = 1407845120 ∧ v * allowance 0 ≤ 4105276369920 ∧
    DenseFirstJoint.units v ≤ 278628139009 := by
  refine ⟨by decide,?_,(DenseCallerCharge.Admission.integer_margin v small).2.2⟩
  exact (Nat.mul_le_mul_right _ small).trans (by decide)

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

/-- No supplied table count, price certificate, return, launch or
scheduler agreement. The two original unclassified terms stay visible.
The first-work price and the spill share the single rounding unit. -/
theorem preflight {qs : List (Command U)} {scope : Nat} {table : JobTable}
    (ok : DenseFirstAdmission.preflight qs scope table = true) (space : 192 ≤ m+10)
    (g : Registry) (p : DenseMix.Policy m) (n : Nat) (h : History m A) :
    let prog := compile g
    let book := DenseFirstAdmission.plan qs scope (DenseFirstAdmission.register table)
    let xs := DenseFirstCoverage.declared prog book
    let alarm := threshold book n
    let paid := DenseFirstChronology.combined m xs ∪ spill g p n book (overflow alarm)
    let left := fun x => sample x ∉ paid ∧ anyMiss prog book h x
    let other := fun x => sample x ∉ paid ∧ ¬anyMiss prog book h x ∧ anyOther prog book h x
    chance (fun x => DenseCausalSchedule.Budget.anywhere h x ∨
      overrun g p n book alarm (sample x)) ≤
      chance left + chance other +
        (DenseFirstJoint.units (DenseFirstAdmission.volume qs scope
          (DenseFirstAdmission.register table)) : ℚ) / 2^209 := by
  intro prog book xs alarm paid left other
  have small := DenseFirstAdmission.preflight_bound ok
  rw [DenseFirstAdmission.entry_count] at small
  exact DenseCallerCharge.Admission.preflight_price ok space g p n h alarm
    (Fintype.card (Blocks.Table m) / 2^210)
    (outside_count g p n book (DenseFirstChronology.combined m xs)) (fits _ _ small)

/-! ## Which exposure is controlled?

The first-offer charge applies to the ordered projection to eight-word
inputs. Before the join every selector has exactly that projection on
every table, even in the rare set. A numerical bound on additional raw
cells alone cannot prove this. -/

theorem unchanged_visits (g : Registry) (r : Recipe) (m : Nat) (s : Selector) (H : Oracle)
    (space : 192 ≤ m+10) :
    DenseEightKeys.keys (publicLog m r H s) = DenseEightKeys.keys (offer g m r H).log ∧
    (DenseEightKeys.keys (publicLog m r H s)).length ≤ 24 ∧
    ∀ k : Words, k.length = 8 → ∀ i : Fin 8, (k,i) ∈ seen (publicLog m r H s) →
      (k,i) ∈ seen (offer g m r H).log := by
  let sel := DenseCausalSchedule.selector (g.source r.fields.scheduler)
  have eq : DenseEightKeys.keys (publicLog m r H s) =
      DenseEightKeys.keys (offer g m r H).log := by
    rewrite [(DenseCallerCharge.Admission.offer_extension g m r H).1]
    exact (DenseFirstChronology.publicKeys m r.fields.jobs r.fields.base r.fields.extra
      s H r.top r.width).trans (DenseFirstChronology.publicKeys m r.fields.jobs
        r.fields.base r.fields.extra sel H r.top r.width).symm
  have valid : DenseEightLog.Valid 24 (offer g m r H).log :=
    (DenseFirstChronology.publicSpec r.fields.jobs r.fields.base r.fields.extra sel
      (DenseFirstCoverage.execute (compile g) r).choose r.width
      (DenseCallerCharge.Admission.room r space)).2.2 H
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    exact DenseEightKeys.length valid
  · intro k len i mem
    have keyIn := DenseEightKeys.used len i mem
    rw [eq] at keyIn
    exact DenseEightKeys.all valid keyIn i

/-- The usable absolute implication for an individual batch. Its own
scan, woven and later-step debits must be included. The excess above
the alarm plus this debit has already been included in preflight. -/
theorem absolute {g : Registry} {p : DenseMix.Policy m} {n c limit : Nat}
    {book : DenseFirstCoverage.Plan U} {t : Blocks.Table m} {xs : Log}
    (space : 192 ≤ m+10) (batch : DenseCallerCharge.Admission.Batch g p n book (DenseDomain.oracle t) xs c)
    (big : limit < fee xs (base g m book (DenseDomain.oracle t)).log) :
    limit < threshold book n + c ∨
      (overrun g p n book (threshold book n) t ∧ t ∈ Window.rare m) := by
  by_cases enough : threshold book n + c ≤ limit
  · have e : overrun g p n book (threshold book n) t :=
      ⟨xs,c,batch,Nat.lt_of_le_of_lt enough big⟩
    have mem : t ∈ spill g p n book (overflow (threshold book n)) :=
      DenseCallerCharge.Admission.overrun_paid space e
    have rare : t ∈ Window.rare m := (spill_sub g p n book) mem
    exact Or.inr ⟨e,rare⟩
  · exact Or.inl (Nat.lt_of_not_ge enough)

/-! ## A single actual fifth segment

On a genuine launch the winning lane has the same endpoint under every
interleaving. Only one other lane can add probes. This yields a sharper
alarm for an actual segment, including failed verification. -/

theorem losing_lane {a : Seed} {w : Nat} {ns ms : List Nat} {xs ys : Log}
    (short : Short H) (x : Slice H (spec a) w ns xs) (y : Slice H (spec a) w ms ys) :
    DenseLaneBounds.excess ns ms ≤ laneWindow := by
  have h₀ := capped short x (by decide : 0 < 2)
  have h₁ := capped short x (by decide : 1 < 2)
  unfold DenseLaneBounds.excess
  rcases x.best.best_ok with last | ⟨small,_,_⟩
  · subst w
    rw [DenseLaneBounds.exhausted y (by decide : 0 < 2),
      DenseLaneBounds.exhausted y (by decide : 1 < 2)]
    have room := Window.constants.2.1
    omega
  · obtain ⟨i,lane,k,room,found⟩ := DenseMinimum.coordinates small
    have same := (DenseLaneBounds.winner_exact x lane room found).trans
      (DenseLaneBounds.winner_exact y lane room found).symm
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega

theorem compare_segment {a : Seed} {w v : Nat} {ns ms : List Nat} {xs ys : Log}
    (short : Short H) (x : Slice H (spec a) w ns xs) (head : Log)
    (saved : DenseLaneBounds.WithBill H (spec a) v head
      (DenseCausalSchedule.suffix H (key (spec a) v)) ms ys) :
    fee (head ++ (xs ++ DenseCausalSchedule.suffix H (key (spec a) w))) ys ≤
      laneWindow := by
  obtain ⟨zs,y,order⟩ := saved
  have same := DenseMinimum.unique x.best y.best
  subst v
  rewrite [order,fee_eq]
  exact (DenseLaneBounds.lift_charge head _ x y).trans (losing_lane short x y)

def physicalAlarm (g : Registry) (m : Nat) (H : Oracle) :=
  ∃ r : Recipe, Masks.TopOK r.fields.base.tops = true ∧
    DenseLaneBounds.Possible r.fields.jobs r.fields.base r.fields.extra H
      (fun T => 256 + laneWindow < (T \ seen (offer g m r H).log).card)

/-- The adversarial choice of recipe, seed, initial clock and physical
interleaving costs no second union. The pointwise premise is solely
the source semantics inside Possible. No success test is added. -/
theorem physical_sub (g : Registry) (space : 192 ≤ m+10) (t : Blocks.Table m)
    (alarm : physicalAlarm g m (DenseDomain.oracle t)) : t ∈ Window.rare m := by
  by_contra off
  obtain ⟨r,top,a,start,signals,records,reads,last,z,launch,path,big⟩ := alarm
  let H := DenseDomain.oracle t
  let head := DenseCausalSchedule.initialLog r.fields.jobs r.fields.base r.fields.extra H
  let xs := head ++ (reads ++ DenseCausalSchedule.suffix H (key (spec a) z.best))
  have wide : 16 < (spec a).bits := (by decide : 16 < 21)
  have slice := DenseLaneBounds.from_segment wide path
  obtain ⟨w,all⟩ := DenseLaneBounds.modeled r.top top space H launch
  have paid : fee xs (registered g m r H).log ≤ laneWindow :=
    compare_segment (Window.outside off) slice head (all (g.source r.fields.scheduler)).1
  have le := (DenseCallerCharge.Admission.to_offer g m r H xs).1.trans
    (Nat.add_le_add_left paid 256)
  rw [fee_eq] at le
  exact Nat.not_lt_of_ge le big

/-- Combine the two kinds of overruns without charging the rare set twice. -/
theorem paid_cases {α : Type} [DecidableEq α] (old extra rare : Finset α)
    (high actual : α → Prop) (sub : extra ⊆ rare)
    (charged : ∀ t, high t → t ∈ extra)
    (segment : ∀ t, actual t → t ∈ rare) :
    ∀ t, t ∈ old ∨ t ∈ extra ∨ high t ∨ actual t → t ∈ old ∪ rare := by
  intro t hit
  apply Finset.mem_union.mpr
  rcases hit with h | h | h | h
  · exact .inl h
  · exact .inr (sub h)
  · exact .inr (sub (charged t h))
  · exact .inr (segment t h)

/-- This single paid event covers the old classified first-work union,
the full menu spill and the tighter individual physical alarm together.
It may be used in place of the paid event in preflight. Do not add
the two probability bounds. -/
theorem simultaneous (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (space : 192 ≤ m+10)
    (small : (DenseFirstCoverage.entries book).length ≤ 2916) :
    let xs := DenseFirstCoverage.declared (compile g) book
    let paid := DenseFirstChronology.combined m xs ∪ Window.rare m
    (∀ t, t ∈ DenseFirstChronology.combined m xs ∨
        t ∈ spill g p n book (overflow (threshold book n)) ∨
        overrun g p n book (threshold book n) t ∨
        physicalAlarm g m (DenseDomain.oracle t) → t ∈ paid) ∧
    chance (fun x : Population m => sample x ∈ paid) ≤
      (DenseFirstJoint.units xs.length : ℚ) / 2^209 := by
  intro xs paid
  have len : xs.length ≤ 2916 := by
    unfold xs DenseFirstCoverage.declared
    rw [List.length_map]
    exact small
  have cap : (Window.rare m \ DenseFirstChronology.combined m xs).card ≤
      Fintype.card (Blocks.Table m) / 2^210 := by
    exact leftover (Window.rare m) (DenseFirstChronology.combined m xs) (Window.rare m)
      (fun _ h => h) _ (Window.mass m)
  refine ⟨?_,(DenseCallerCharge.Admission.union_price xs space len
    (Window.rare m) cap (fits _ _ len)).2⟩
  exact paid_cases (DenseFirstChronology.combined m xs)
    (spill g p n book (overflow (threshold book n))) (Window.rare m)
    (overrun g p n book (threshold book n)) (fun t => physicalAlarm g m (DenseDomain.oracle t))
    (spill_sub g p n book) (fun _ h => DenseCallerCharge.Admission.overrun_paid space h)
    (physical_sub g space)

/-! ## Why the separate caller debit cannot be dropped

The following is a counterexample in the checked Batch grammar. Even a
fixed sequence of legal regular instructions, identical on every table,
can exceed an absolute ceiling if its later-step debit is ignored.
This is not a claim that the native producer executes the sequence. -/

namespace Debit

open Finset
open DenseEightKeys (keys)

theorem baseline (g : Registry) (m : Nat) (space : 192 ≤ m+10) (H : Oracle)
    (rs : List Recipe) :
    (keys (DenseCallerCharge.Admission.collect (offer g m) rs H).log).length ≤
      rs.length * 24 := by
  induction rs with
  | nil =>
    change (keys []).length ≤ 0 * 24
    simp [keys,DenseEightLog.keep]
  | cons r rs ih =>
    change (keys ((offer g m r H).log ++
      (DenseCallerCharge.Admission.collect (offer g m) rs H).log)).length ≤ _
    have bound := unchanged_visits g r m (DenseCausalSchedule.selector
      (g.source r.fields.scheduler)) H space
    have len := bound.2.1
    rw [bound.1] at len
    rw [DenseFirstPopulation.keys_append,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (rs.length * 24)]
    exact Nat.add_le_add len ih

def raw (v : Window.Vector8) : Words := List.ofFn fun i => BitVec.ofFin (v i)

theorem from_vectors {α : Type} [Fintype α] (f : α → Words) (inj : Function.Injective f)
    (width : ∀ v, (f v).length = 8) (d : Nat) (room : d ≤ Fintype.card α) :
    ∃ T : Finset Words, T.card = d ∧ ∀ k ∈ T, k.length = 8 := by
  have size : (univ.image f).card = Fintype.card α := by
    rw [card_image_of_injective _ inj,card_univ]
  obtain ⟨T,sub,count⟩ := Finset.exists_subset_card_eq (room.trans_eq size.symm)
  refine ⟨T,count,?_⟩
  intro k hk
  obtain ⟨v,_,rfl⟩ := mem_image.mp (sub hk)
  exact width v

theorem pool (d : Nat) (room : d ≤ 2^256) :
    ∃ T : Finset Words, T.card = d ∧ ∀ k ∈ T, k.length = 8 := by
  have inj : Function.Injective raw := by
    intro v w eq
    have h : (fun i => (BitVec.ofFin (v i) : Word)) = (fun i => (BitVec.ofFin (w i) : Word)) :=
      List.ofFn_injective eq
    funext i
    simpa only [BitVec.toFin_ofFin] using congrArg BitVec.toFin (congrFun h i)
  exact from_vectors raw inj (fun _ => List.length_ofFn) d
    (room.trans_eq (Window.vector_card_at 8 32 256 rfl).symm)

def regularLog (H : Oracle) (ks : List Words) : Log :=
  ks.map fun k => .full k (H k)

theorem pieces (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (H : Oracle)
    (ks : List Words) (width : ∀ k ∈ ks, k.length = 8) :
    DenseCallerCharge.Admission.Batch g p n book H (regularLog H ks) (ks.length * 8) := by
  induction ks with
  | nil =>
    have b := DenseCallerCharge.Admission.Batch.later (g := g) (p := p) (n := n) (book := book) (H := H)
      p 0 DenseMix.boot
    rw [DenseMix.run] at b
    exact b
  | cons k ks ih =>
    have len := width k List.mem_cons_self
    let once : DenseMix.Policy m := fun _ => .regular k (by omega)
    have first : (DenseMix.run once 1 DenseMix.boot H).log = [.full k (H k)] := by
      rewrite [DenseMix.run,ite_eq_left (show DenseMix.proceed DenseMix.boot = true from rfl)]
      change (DenseMix.advance DenseMix.boot (once []) H).log ++
        (DenseMix.run once 0 (DenseMix.advance DenseMix.boot (once []) H).value H).log = _
      rewrite [DenseMix.run]
      rfl
    have b := DenseCallerCharge.Admission.Batch.later (g := g) (p := p) (n := n) (book := book) (H := H)
      once 1 DenseMix.boot
    rw [first] at b
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (ks.length * 8)]
    exact DenseCallerCharge.Admission.Batch.append b (ih (fun a ha => width a (List.mem_cons_of_mem _ ha)))

theorem uncovered (T : Finset Words) (width : ∀ k ∈ T, k.length = 8)
    (H : Oracle) (old : Log) :
    (T \ (keys old).toFinset).card * 8 ≤ fee (regularLog H T.toList) old := by
  have sub : (T \ (keys old).toFinset) ×ˢ (univ : Finset (Fin 8)) ⊆
      seen (regularLog H T.toList) \ seen old := by
    rintro ⟨k,i⟩ h
    obtain ⟨mem,off⟩ := mem_sdiff.mp (mem_product.mp h).1
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · have present : Exposure.full k (H k) ∈ regularLog H T.toList :=
        List.mem_map.mpr ⟨k,Finset.mem_toList.mpr mem,rfl⟩
      exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr present,
        mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    · exact fun paid => off (List.mem_toFinset.mpr (DenseEightKeys.used (width k mem) i paid))
  have bound := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin] at bound
  rw [fee_eq]
  exact bound

theorem deficit (T P : Finset Words) (limit budget : Nat)
    (size : T.card = limit / 8 + budget + 1) (paid : P.card ≤ budget) :
    limit < (T \ P).card * 8 := by
  have union := DenseCallerCharge.union_count P T
  have below := card_le_card (show T ⊆ P ∪ T from subset_union_right)
  omega

/-- The list is fixed before seeing even the first reply. Each later
instruction is debited eight words, even if some cells overlap. -/
theorem fixed_reads (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (space : 192 ≤ m+10) (limit : Nat)
    (room : limit / 8 + (menu book).length * 24 + 1 ≤ 2^256) :
    ∃ ks : List Words, ks.length = limit / 8 + (menu book).length * 24 + 1 ∧
      ∀ H, DenseCallerCharge.Admission.Batch g p n book H (regularLog H ks) (ks.length * 8) ∧
        limit < fee (regularLog H ks) (base g m book H).log := by
  obtain ⟨T,size,width⟩ := pool _ room
  refine ⟨T.toList,by rw [Finset.length_toList,size],?_⟩
  intro H
  refine ⟨pieces g p n book H T.toList (fun k h => width k (mem_toList.mp h)),?_⟩
  have paid : (keys (base g m book H).log).toFinset.card ≤ (menu book).length * 24 :=
    (List.toFinset_card_le _).trans (baseline g m space H (menu book))
  exact Nat.lt_of_lt_of_le (deficit T _ limit _ size paid) (uncovered T width H _)

def absoluteEvent (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (limit : Nat) : Finset (Blocks.Table m) :=
  DenseLaneBounds.bucket fun t =>
    let H := DenseDomain.oracle t
    ∃ xs c, DenseCallerCharge.Admission.Batch g p n book H xs c ∧ limit < fee xs (base g m book H).log

theorem full (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (space : 192 ≤ m+10) (limit : Nat)
    (room : limit / 8 + (menu book).length * 24 + 1 ≤ 2^256) :
    absoluteEvent g p n book limit = univ := by
  obtain ⟨ks,_,all⟩ := fixed_reads g p n book space limit room
  apply Finset.ext
  intro t
  constructor
  · exact fun _ => mem_univ _
  · intro _
    exact DenseLaneBounds.mem_bucket.mpr ⟨mem_univ t,regularLog (DenseDomain.oracle t) ks,
      ks.length * 8,all (DenseDomain.oracle t)⟩

theorem too_many {v N a b : Nat} (pos : 0 < N) (small : v ≤ 2916)
    (all : N ≤ a + b) (le : a * 2^256 ≤ v * (729 * 2^64 + 1485) * N) :
    DenseCallerCharge.fits209 v b N ≠ true := by
  intro pass
  rw [DenseCallerCharge.fits209,decide_eq_true_eq] at pass
  have left := le.trans
    (Nat.mul_le_mul_right N (Nat.mul_le_mul_right (729 * 2^64 + 1485) small))
  have right := pass.trans (Nat.mul_le_mul_right N (Nat.sub_le (2^47) (1485*v+2)))
  omega

/-- At the very same threshold for the through-sixth caller, replacing
the relative alarm by an unqualified absolute bound for ALL batches
would fail the actual integer test, even after removing the paid union. -/
theorem obstruction {qs : List (Command U)} {scope : Nat} {table : JobTable}
    (ok : DenseFirstAdmission.preflight qs scope table = true) (space : 192 ≤ m+10)
    (g : Registry) (p : DenseMix.Policy m) :
    let book := DenseFirstAdmission.plan qs scope (DenseFirstAdmission.register table)
    let xs := DenseFirstCoverage.declared (compile g) book
    let extra := absoluteEvent g p 0 book (threshold book 0)
    extra = univ ∧ ∀ b, (extra \ DenseFirstChronology.combined m xs).card ≤ b →
      DenseCallerCharge.fits209 xs.length b (Fintype.card (Blocks.Table m)) ≠ true := by
  intro book xs extra
  have size : (DenseFirstCoverage.entries book).length ≤ 2916 :=
    DenseFirstAdmission.preflight_bound ok
  have len : (menu book).length = (DenseFirstCoverage.entries book).length := by
    rw [menu,List.length_map]
  have small : xs.length ≤ 2916 := by
    unfold xs DenseFirstCoverage.declared
    rw [List.length_map]
    exact size
  have room : threshold book 0 / 8 + (menu book).length * 24 + 1 ≤ 2^256 := by
    rw [len]
    have cap : threshold book 0 ≤ 4105276369920 := (numeric _ size).2.1
    omega
  have eq : extra = univ := full g p 0 book space _ room
  refine ⟨eq,?_⟩
  intro b le
  let paid := DenseFirstChronology.combined m xs
  have all : Fintype.card (Blocks.Table m) ≤ paid.card + b := by
    have sub : extra ⊆ paid ∪ extra := Finset.subset_union_right
    have total := (Finset.card_le_card sub).trans_eq (DenseCallerCharge.union_count paid extra)
    rw [eq,Finset.card_univ] at total
    rw [eq] at le
    exact total.trans (Nat.add_le_add_left le _)
  let _ : Nonempty (Blocks.Table m) := ⟨Blocks.pin m Statement.hash⟩
  exact too_many Fintype.card_pos small all (DenseFirstChronology.combinedBound xs space)

end Debit

#print axioms Window.linear
#print axioms Window.chunk
#print axioms Window.group
#print axioms Window.amplify
#print axioms Window.laneWindow
#print axioms Window.constants
#print axioms Window.decay_at
#print axioms Window.decay
#print axioms Window.low
#print axioms Window.rejected
#print axioms Window.low_inj
#print axioms Window.complement_card
#print axioms Window.rejected_card
#print axioms Window.miss_word
#print axioms Window.allowed
#print axioms Window.held_count
#print axioms Window.rectangle
#print axioms Window.restrictive
#print axioms Window.power_at_count
#print axioms Window.price_rectangle
#print axioms Window.Vector8
#print axioms Window.Index
#print axioms Window.code
#print axioms Window.cfg
#print axioms Window.canonical
#print axioms Window.atProbe
#print axioms Window.cells
#print axioms Window.distinct
#print axioms Window.size
#print axioms Window.inside
#print axioms Window.misses
#print axioms Window.single
#print axioms Window.rare
#print axioms Window.vector_card_at
#print axioms Window.index_card_at
#print axioms Window.vectors
#print axioms Window.cancel_power
#print axioms Window.combine
#print axioms Window.mass
#print axioms Window.union_member
#print axioms Window.in_rare
#print axioms Window.Short
#print axioms Window.outside
#print axioms FirstFour.owed
#print axioms FirstFour.owed_le
#print axioms FirstFour.aligned
#print axioms FirstFour.kept
#print axioms FirstFour.workerTick
#print axioms FirstFour.sameSlot
#print axioms FirstFour.nextOK
#print axioms FirstFour.deadEnd
#print axioms FirstFour.motion
#print axioms FirstFour.noOffer
#print axioms FirstFour.silentStop
#print axioms FirstFour.forkAt
#print axioms fork
#print axioms probes
#print axioms probes_size
#print axioms capped
#print axioms probe_sub
#print axioms prefix_sub
#print axioms started_sub
#print axioms mixLog
#print axioms common
#print axioms fixed_header
#print axioms publicLog
#print axioms lift_common
#print axioms public_common_at
#print axioms public_common
#print axioms through
#print axioms through_split
#print axioms pooled
#print axioms three
#print axioms allowance
#print axioms append_cost
#print axioms per_recipe
#print axioms threshold
#print axioms aggregate
#print axioms spill_sub
#print axioms leftover
#print axioms outside_count
#print axioms fits
#print axioms numeric
#print axioms preflight
#print axioms unchanged_visits
#print axioms absolute
#print axioms losing_lane
#print axioms compare_segment
#print axioms physicalAlarm
#print axioms physical_sub
#print axioms paid_cases
#print axioms simultaneous
#print axioms Debit.baseline
#print axioms Debit.raw
#print axioms Debit.from_vectors
#print axioms Debit.pool
#print axioms Debit.regularLog
#print axioms Debit.pieces
#print axioms Debit.uncovered
#print axioms Debit.deficit
#print axioms Debit.fixed_reads
#print axioms Debit.absoluteEvent
#print axioms Debit.full
#print axioms Debit.too_many
#print axioms Debit.obstruction

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSpill
