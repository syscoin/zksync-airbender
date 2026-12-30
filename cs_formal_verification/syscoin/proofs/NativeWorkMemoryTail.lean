import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkAppDenseVisitLabels
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseDriver
import NativeWorkAppDenseSerial
import NativeWorkAppDenseLinks
import NativeWorkWorkerEvents
import NativeWorkWorkerProgress
import NativeWorkMemoryOccurrence
import NativeWorkObservedSequence
import NativeWorkObservationWire
import NativeWorkReducedCapture
import NativeWorkTranscriptSteps
import NativeWorkAppDenseWorkGate
import NativeWorkReducedLimits
import NativeWorkFirstSelection
import NativeWorkFirstExternal
import NativeWorkFirstAdaptive
import NativeWorkFirstJoint
import NativeWorkFirstAdmission
import NativeWorkFirstChronology
import NativeWorkAppDenseSpill
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseCaller
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseEnabled
import NativeWorkAppDenseRank
import NativeWorkAppDenseLocks
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseSerialMass
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseJournal
import NativeWorkHashRead
import NativeWorkProbePacket
import NativeWorkSchedule

/-!
FF09 v33, CPU lane. Lean 4.35.0, pin 849000e6aa2cfeea783efa1341db2192197ca420.

The coordinate exchange leaves the registered owner's answer fixed
while renaming ten-word rows, including all unvisited cells. No fresh
draw, conditioning on completion or distribution on schedulers is used.
The analytic alarm does not limit the worker, allocate storage or
authorize another attempt. The fifth-search rejection at tick 7829 stands.

Entry points
* tail_mass and Source.stopped cover all legal two-lane prefixes.
* Clocked.search_cost and route_length handle the registered interpreter.
* Recorded.file_bill and Recorded.observed retain charge and drift separately.
* registered prices both tails with the first-selection event in one transfer.
* menu_price is the alternative existing-menu calculation.
* Diagnostic.obstruction and diagnostic_fails concern the complete
  per-owner dispatch. They do not assume that every parent reaches it.
-/

set_option autoImplicit false
set_option maxRecDepth 24576

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.MemoryTail

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture.ReducedLimits
open DenseFirstExternal (Commitment)
open DenseFirstSelection (current)
open DenseDispatch (Oracle Input key)
open DenseDomain (oracle domain)
open DenseExposure (Cell Value)
open DenseLaneBounds (AllMiss Slice atLane bucket mem_bucket)
open DenseMinimum (addr)
open DenseCaller (Segment)
open DenseWorkers (Pool)
open DenseDriver (Signal Exposure)
open Observed (Observation)
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseCaller.execute DenseDispatch.concrete DenseMix.run
attribute [local irreducible] DenseDepot.build DenseSerialFFT.columns DenseWhir.replay

variable {m : Nat} {a : Commitment} {H : Oracle} {c : Input}

def cfg (u : Seed) : Input := ⟨u,19⟩
def active (a : Commitment) (H : Oracle) := cfg (current a H)

theorem input_width (a : Commitment) (H : Oracle) :
    (active a H).bits = 19 ∧ (active a H).width = 2 ∧
    (active a H).cap = DenseRank.cap := ⟨rfl,rfl,rfl⟩

theorem physical_input (a : Commitment) :
    active a DenseDispatch.concrete = firstInput a := by
  unfold active DenseFirstSelection.current
  rewrite [(DenseFirstAdaptive.ownerConcrete a 0).1]
  rfl

theorem ticket_key (u : Seed) (n : UInt64) :
    DenseFirstAdaptive.address ((App.config u).header.key n.toNat) = key (cfg u) n.toNat := by
  rewrite [DenseFirstAdaptive.ticket]
  rfl

theorem key_length (c : Input) (n : Nat) : (key c n).length = 10 := by
  rewrite [key,List.length_append,List.length_ofFn]
  rfl

/-! ## Exact 19-bit attempt predicate and product count -/

namespace Count

/-- Exactly the 8192 passing low words for 19 bits are excluded. -/
def low (i : Fin 8192) : Value :=
  ⟨i.val,Nat.lt_trans i.isLt (by decide : 8192 < (2 : Nat)^32)⟩

def rejected : Finset Value := univ \ (univ.image low)

theorem low_inj : Function.Injective low := by
  intro i j eq
  have vals := congrArg (fun x : Value => x.val) eq
  exact Fin.ext vals

theorem rejected_card : rejected.card = 2^32 - 8192 :=
  DenseSpill.Window.complement_card (2^32) 8192 low low_inj

theorem miss_word (w : Word) (miss : HashRead.passes w 19 = false) :
    w.toFin ∈ rejected := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro bad
  obtain ⟨i,_,eq⟩ := mem_image.mp bad
  have val : i.val = w.toNat := congrArg Fin.val eq
  have win : HashRead.passes w 19 = true := by
    unfold HashRead.passes
    apply decide_eq_true
    rw [← val]
    exact Nat.le_of_lt_succ i.isLt
  have absurdEq := miss.symm.trans win
  cases absurdEq

def allowed (T : Finset Cell) (x : Cell) : Finset Value :=
  if x ∈ T then rejected else univ

theorem word (w : Word) : w.toFin ∈ rejected ↔ HashRead.passes w 19 = false := by
  refine ⟨?_,miss_word w⟩
  intro mem
  cases e : HashRead.passes w 19 with
  | false => rfl
  | true =>
    unfold HashRead.passes at e
    have small : w.toNat ≤ 8191 := of_decide_eq_true e
    let i : Fin 8192 := ⟨w.toNat,Nat.lt_succ_of_le small⟩
    exact False.elim ((mem_sdiff.mp mem).2 (mem_image.mpr ⟨i,mem_univ _,Fin.ext rfl⟩))

def absent (T : Finset Cell) (H : Oracle) :=
  ∀ x ∈ T, HashRead.passes (H x.1 x.2) 19 = false

def box (m : Nat) (T : Finset Cell) := bucket fun t : Blocks.Table m => absent T (oracle t)

theorem rectangle {D T : Finset Cell} (sub : T ⊆ D) :
    (Fintype.piFinset (fun i : D => allowed T i)).card =
      (2^32)^((D \ T).card) * (2^32 - 8192)^T.card := by
  rw [Fintype.card_piFinset,← DenseExposure.free_count,← DenseSpill.Window.held_count sub,
    ← prod_const,← prod_const,prod_filter,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i.val ∈ T
  · rw [allowed,ite_eq_left h,ite_eq_right (not_not.mpr h),ite_eq_left h,one_mul,rejected_card]
  · rw [allowed,ite_eq_right h,ite_eq_left h,ite_eq_right h,mul_one,card_univ,Fintype.card_fin]

theorem exact_box {T : Finset Cell} (sub : T ⊆ domain m) :
    (box m T).card = (2^32)^((domain m \ T).card) * (2^32 - 8192)^T.card := by
  rw [← rectangle sub]
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (DenseDomain.encode (e := m))
    · intro t ht
      have test : absent T (oracle t) := (mem_bucket.mp ht).2
      apply Fintype.mem_piFinset.mpr
      intro i
      unfold allowed
      split
      · rename_i hi
        exact (word _).mpr (test i.val hi)
      · exact mem_univ _
    · intro t _ u _ eq
      simpa only [DenseDomain.restore_encode] using congrArg DenseDomain.restore eq
  · apply card_le_card_of_injOn (DenseDomain.restore (e := m))
    · intro v hv
      refine mem_bucket.mpr ⟨mem_univ _,?_⟩
      intro x hx
      let i : domain m := ⟨x,sub hx⟩
      have use : v i ∈ allowed T i := Fintype.mem_piFinset.mp hv i
      have h : i.val ∈ T := hx
      rw [allowed,ite_eq_left h] at use
      apply (word _).mp
      change DenseDomain.encode (DenseDomain.restore v) i ∈ rejected
      rw [DenseDomain.encode_restore]
      exact use
    · intro v _ w _ eq
      simpa only [DenseDomain.encode_restore] using congrArg DenseDomain.encode eq

theorem upper {T : Finset Cell} (sub : T ⊆ domain m) {r : Nat}
    (decay : (2^32 - 8192 : Nat)^T.card * 2^r ≤ (2^32 : Nat)^T.card) :
    (box m T).card * 2^r ≤ Fintype.card (Blocks.Table m) := by
  rw [exact_box sub,Nat.mul_assoc,DenseDomain.total,← card_sdiff_add_card_eq_card sub,Nat.pow_add]
  exact Nat.mul_le_mul_left _ decay

theorem lower {T : Finset Cell} (sub : T ⊆ domain m) {r : Nat}
    (stay : (2^32 : Nat)^T.card ≤ (2^32 - 8192 : Nat)^T.card * 2^r) :
    Fintype.card (Blocks.Table m) ≤ (box m T).card * 2^r := by
  rw [exact_box sub,Nat.mul_assoc,DenseDomain.total,← card_sdiff_add_card_eq_card sub,Nat.pow_add]
  exact Nat.mul_le_mul_left _ stay

end Count

/-! ## Owner-dependent relabelling on the original finite table -/

namespace Owner

def front (c : Input) : Words := List.ofFn c.seed
theorem eight (c : Input) : (front c).length = 8 := List.length_ofFn

def exchange (b d p : Words) : Words := if p = b then d else if p = d then b else p

theorem reverse_head (b d p : Words) : exchange b d (exchange b d p) = p := by
  by_cases x : p = b
  · subst p
    by_cases y : d = b
    · subst d
      simp [exchange]
    · simp [exchange,y]
  · by_cases y : p = d
    · subst p
      simp [exchange,x]
    · simp [exchange,x,y]

def perm (c d : Input) (k : Words) : Words :=
  if k.length = 10 then exchange (front c) (front d) (k.take 8) ++ k.drop 8 else k

theorem cut (p q : Words) (hp : p.length = 8) (hq : q.length = 2) (c d : Input) :
    perm c d (p ++ q) = exchange (front c) (front d) p ++ q := by
  have sz : (p ++ q).length = 10 := by rw [List.length_append,hp,hq]
  rw [perm,ite_eq_left sz,List.take_append_of_le_length hp.symm.le,
    List.drop_append_of_le_length hp.symm.le,List.take_of_length_le hp.le,
    List.drop_eq_nil_of_le hp.le,List.nil_append]

theorem ten (k : Words) (h : k.length = 10) (c d : Input) :
    (perm c d k).length = 10 ∧ perm c d (perm c d k) = k := by
  let p := k.take 8
  let q := k.drop 8
  have hp : p.length = 8 := by simp [p,h]
  have hq : q.length = 2 := by simp [q,h]
  have he : (exchange (front c) (front d) p).length = 8 := by
    unfold exchange
    split
    · exact eight d
    · split
      · exact eight c
      · exact hp
  have eq : perm c d k = exchange (front c) (front d) p ++ q := by
    rw [perm,ite_eq_left h]
  rw [eq,List.length_append,he,hq,cut _ _ he hq,reverse_head]
  exact ⟨rfl,List.take_append_drop 8 k⟩

theorem length_perm (k : Words) (c d : Input) : (perm c d k).length = k.length := by
  by_cases h : k.length = 10
  · exact (ten k h c d).1.trans h.symm
  · rw [perm,ite_eq_right h]

theorem twice (k : Words) (c d : Input) : perm c d (perm c d k) = k := by
  by_cases h : k.length = 10
  · exact (ten k h c d).2
  · have fixed : perm c d k = k := by rw [perm,ite_eq_right h]
    rw [fixed,fixed]

theorem map_key (c d : Input) (n : Nat) : perm c d (key c n) = key d n := by
  change perm c d (front c ++ [DenseDispatch.low n,DenseDispatch.high n]) = _
  rewrite [cut (front c) [DenseDispatch.low n,DenseDispatch.high n] (eight c) rfl c d,exchange,ite_eq_left rfl]
  rfl

/-- The fixed seed is only a coordinate name. No distribution is attributed to it. -/
def relabel (a : Commitment) (t : Blocks.Table m) : Blocks.Table m :=
  DenseDomain.restrict m fun k => oracle t (perm (firstInput a) (active a (oracle t)) k)

theorem read (a : Commitment) (t : Blocks.Table m) (k : Words) (len : k.length ≤ m+10) :
    oracle (relabel a t) k =
      oracle t (perm (firstInput a) (active a (oracle t)) k) :=
  DenseDomain.restrict_read (fun j => oracle t (perm (firstInput a) (active a (oracle t)) j)) len

theorem keep (a : Commitment) (t : Blocks.Table m) (len : a.msg.length = 1712)
    (room : 1712 ≤ m+10) : active a (oracle (relabel a t)) = active a (oracle t) := by
  have eq := read a t a.msg (len.le.trans room)
  rw [perm,ite_eq_right (show a.msg.length ≠ 10 by omega)] at eq
  unfold active current DenseJournal.read
  rw [eq]

theorem cancel (a : Commitment) (len : a.msg.length = 1712) (room : 1712 ≤ m+10)
    (t : Blocks.Table m) : relabel a (relabel a t) = t := by
  funext k i
  have fit : (DenseDomain.address k).length ≤ m+10 :=
    (DenseDomain.mem_iff (i := 0)).mp (DenseDomain.inside k 0)
  have fit' : (perm (firstInput a) (active a (oracle t)) (DenseDomain.address k)).length ≤ m+10 :=
    by rw [length_perm]; exact fit
  change Statement.encode (oracle (relabel a t)
    (perm (firstInput a) (active a (oracle (relabel a t))) (DenseDomain.address k)) i) = t k i
  rewrite [keep a t len room,read a t _ fit',twice,DenseDomain.read]
  rfl

theorem inj (ok : a.valid = true) (room : 1712 ≤ m+10) :
    Function.Injective (relabel (m := m) a) := by
  intro t u h
  have rev := cancel a (DenseFirstExternal.committed ok).2.2.2.2.1 room
  exact (rev t).symm.trans ((congrArg (relabel a) h).trans (rev u))

theorem attempt (a : Commitment) (t : Blocks.Table m) (n : Nat) :
    DenseSerial.passes (oracle (relabel a t)) (firstInput a) n =
      DenseSerial.passes (oracle t) (active a (oracle t)) n := by
  have sz : (key (firstInput a) n).length ≤ m+10 := by rw [key_length]; omega
  unfold DenseSerial.passes
  rewrite [read a t _ sz,map_key]
  rfl

end Owner

/-! ## A joint window for the two prefixes

One block of 16384 * 23 misses pays one bit. At most 232 possible
splits cost eight bits. We reserve another twelve bits for up to 4096
declared owners. Neither factor counts schedules or retries.
-/

def budget : Nat := 376832 * 232 + 1
def Long (H : Oracle) (c : Input) :=
  ∃ x y : Nat, AllMiss H c 0 x ∧ AllMiss H c 1 y ∧ budget < x+y+2

def tailEvent (m : Nat) (a : Commitment) :=
  bucket fun t : Blocks.Table m => a.valid = true ∧ Long (oracle t) (active a (oracle t))

namespace Grid

def left (i : Fin 232) := 376832 * i.val
def right (i : Fin 232) := 376832 * (231-i.val)
def width : Nat := 16384 * 23 * 231

theorem dimensions (i : Fin 232) :
    left i + right i = width ∧ width ≤ DenseRank.cap := by
  have bound := i.isLt
  unfold left right width
  rw [DenseRank.constants.1]
  omega

theorem split_counts (x y : Nat) (big : budget < x+y+2) :
    ∃ i : Fin 232, left i ≤ x ∧ right i ≤ y := by
  unfold budget at big
  refine ⟨⟨min 231 (x/376832),by omega⟩,?_⟩
  change 376832 * min 231 (x/376832) ≤ x ∧ 376832 * (231-min 231 (x/376832)) ≤ y
  omega

def index (i : Fin 232) (j : Fin width) : Nat :=
  if j.val < left i then addr 0 j.val else addr 1 (j.val - left i)

theorem in_range (i : Fin 232) (j : Fin width) : index i j < NativeWorkSchedule.limit := by
  have small := j.isLt.trans_le (dimensions i).2
  unfold index
  split
  · exact NativeWorkSchedule.nonce_bound (by decide : 0 < 2) small
  · exact NativeWorkSchedule.nonce_bound (by decide : 1 < 2)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)

theorem unique (i : Fin 232) : Function.Injective (index i) := by
  intro j k eq
  have z : 0 < 2 := by decide
  have o : 1 < 2 := by decide
  unfold index at eq
  split at eq <;> split at eq
  · exact Fin.ext (NativeWorkSchedule.nonce_injective z z eq).2
  · exact False.elim ((by decide : (0 : Nat) ≠ 1) (NativeWorkSchedule.nonce_injective z o eq).1)
  · exact False.elim ((by decide : (0 : Nat) ≠ 1) (NativeWorkSchedule.nonce_injective o z eq).1.symm)
  · have same := (NativeWorkSchedule.nonce_injective o o eq).2
    apply Fin.ext
    omega

def point {n : Nat} (c : Input) (p : Fin n → Nat) (j : Fin n) : Cell := (key c (p j),0)
def cells {n : Nat} (c : Input) (p : Fin n → Nat) := univ.image (point c p)

theorem count {n : Nat} (c : Input) (p : Fin n → Nat)
    (inj : Function.Injective p) (fit : ∀ j, p j < NativeWorkSchedule.limit) :
    (cells c p).card = n := by
  have one : Function.Injective (point c p) := by
    intro j k h
    have eq : key c (p j) = key c (p k) := congrArg Prod.fst h
    exact inj ((DenseSerial.Mass.key_iff (fit j) (fit k)).mp eq).2
  rw [cells,card_image_of_injective _ one,card_univ,Fintype.card_fin]

theorem inside {n : Nat} (m : Nat) (c : Input) (p : Fin n → Nat) : cells c p ⊆ domain m := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  unfold point
  apply DenseDomain.mem_iff.mpr
  rw [key_length]
  exact Nat.le_add_left 10 m

theorem decay : (2^32 - 8192 : Nat)^width * 2^231 ≤ (2^32 : Nat)^width :=
  DenseSpill.Window.decay_at (2^32 - 8192) 8192 16384 (2^32) 231 width
    (by decide) (by decide) (by decide) rfl

def part (m : Nat) (c : Input) (i : Fin 232) := Count.box m (cells c (index i))

theorem single (m : Nat) (c : Input) (i : Fin 232) :
    (part m c i).card * 2^231 ≤ Fintype.card (Blocks.Table m) := by
  have sz := count c (index i) (unique i) (in_range i)
  exact Count.upper (inside m c (index i))
    (DenseSpill.Window.power_at_count (2^32 - 8192) (2^32) 231 width _ sz decay)

def envelope (m : Nat) (c : Input) := univ.biUnion (part m c)

theorem mass (m : Nat) (c : Input) :
    (envelope m c).card * 2^223 ≤ Fintype.card (Blocks.Table m) := by
  refine DenseSpill.Window.cancel_power _ _ 231 223 8 rfl ?_
  unfold envelope
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := (univ : Finset (Fin 232))) (fun i _ => single m c i)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (by decide : 232 ≤ 2^8)

attribute [local irreducible] Finset.biUnion Finset.univ

theorem cover {t : Blocks.Table m} (bits : c.bits = 19) (long : Long (oracle t) c) :
    t ∈ envelope m c := by
  obtain ⟨x,y,hx,hy,big⟩ := long
  obtain ⟨i,l,r⟩ := split_counts x y big
  apply DenseSpill.Window.union_member (part m c) i t
  unfold part Count.box
  refine mem_bucket.mpr ⟨mem_univ _,?_⟩
  intro v hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  change HashRead.passes (oracle t (key c (index i j)) 0) 19 = false
  rw [← bits]
  change DenseSerial.passes (oracle t) c (index i j) = false
  unfold index
  split
  · rename_i h
    exact hx _ (h.trans_le l)
  · have dim := (dimensions i).1
    have small := j.isLt
    exact hy _ (by omega)

end Grid

attribute [local irreducible] Finset.biUnion Finset.univ Grid.envelope

theorem tail_mass (m : Nat) (a : Commitment) (room : 1712 ≤ m+10) :
    (tailEvent m a).card * 2^223 ≤ Fintype.card (Blocks.Table m) := by
  have sub : (tailEvent m a).card ≤ (Grid.envelope m (firstInput a)).card := by
    apply card_le_card_of_injOn (Owner.relabel (m := m) a)
    · intro t ht
      obtain ⟨_,_,x,y,hx,hy,big⟩ := mem_bucket.mp ht
      refine Grid.cover (c := firstInput a) rfl ⟨x,y,?_,?_,big⟩
      · intro j hj
        rw [Owner.attempt]
        exact hx j hj
      · intro j hj
        rw [Owner.attempt]
        exact hy j hj
    · intro t ht u _ eq
      exact Owner.inj (a := a) (mem_bucket.mp ht).2.1 room eq
  exact (Nat.mul_le_mul_right _ sub).trans (Grid.mass m (firstInput a))

theorem short {t : Blocks.Table m} (valid : a.valid = true) (off : t ∉ tailEvent m a) :
    ¬ Long (oracle t) (active a (oracle t)) :=
  fun h => off (mem_bucket.mpr ⟨mem_univ _,valid,h⟩)

theorem prefixes {x y : Nat} (good : ¬ Long H c)
    (l : ∀ j, j+1 < x → DenseSerial.passes H c (addr 0 j) = false)
    (r : ∀ j, j+1 < y → DenseSerial.passes H c (addr 1 j) = false) :
    x + y ≤ budget := by
  by_contra! big
  exact good ⟨x-1,y-1,fun j h => l j (by omega),fun j h => r j (by omega),by omega⟩

theorem capped {w : Nat} {ns : List Nat} {es : List Exposure}
    (good : ¬ Long H c) (bill : Slice H c w ns es) : ns.sum ≤ budget := by
  rw [DenseLaneBounds.total_two bill.len]
  obtain ⟨_,l⟩ := bill.lanes 0 (by decide)
  obtain ⟨_,r⟩ := bill.lanes 1 (by decide)
  exact prefixes good l.2.1 r.2.1

/-! ## Source transitions, including stops in the middle of an issue

Only successful transitions consume a row. The empty cut is legal in
every state. An algebraic extension to a join below uses rank alone,
without a prescribed successful suffix, winner or matching policy.
-/

namespace Source

variable {sid tick last : Nat} {s u : Pool} {ns : List Signal}
  {os : List Observation} {es : List Exposure}

inductive Cut (H : Oracle) (c : Input) (sid : Nat) :
    Nat → Pool → List Observation → Prop where
  | stop {t : Nat} {s : Pool} : Cut H c sid t s []
  | more {t : Nat} {s : Pool} {cmd : DenseDispatch.Command} {v : DenseDispatch.Plan}
      {os : List Observation} (step : DenseDispatch.dispatch c sid t s cmd = some v)
      (tail : Cut H c sid (t+1) (v.action.run H).pool os) :
      Cut H c sid t s (.work (v.action.run H).op :: os)

theorem physical_step {j : DenseWorkers.Job} {o : Observed.Op}
    (step : DenseWorkers.move j sid tick s o = some u)
    (tail : Cut DenseDispatch.concrete (DenseDispatch.input j) sid (tick+1) u os) :
    Cut DenseDispatch.concrete (DenseDispatch.input j) sid tick s (.work o :: os) := by
  obtain ⟨v,act,out⟩ := DenseDispatch.reconstruct step
  have next : Cut DenseDispatch.concrete (DenseDispatch.input j) sid (tick+1)
      (v.action.run DenseDispatch.concrete).pool os := by rw [out]; exact tail
  have path := Cut.more act next
  rw [out] at path
  exact path

theorem finish (H : Oracle) (sid : Nat) (wide : 16 < c.bits)
    (fuel : Nat) (safe : DenseLocks.Safe c tick s) (enough : DenseRank.rank c s < fuel) :
    ∃ ns os es last u, Segment H c sid tick s ns os es last u := by
  induction fuel generalizing tick s with
  | zero => omega
  | succ fuel ih =>
    by_cases empty : DenseEnabled.choices s.lanes = []
    · exact ⟨[],[],[],tick,s,.done ((DenseEnabled.join safe wide).mpr empty)⟩
    obtain ⟨cmd,mem,_⟩ := DenseCaller.chooses 0 empty
    obtain ⟨v,step⟩ := DenseEnabled.legal safe sid mem
    have dec := DenseRank.decreases H wide safe step
    obtain ⟨_,_,_,last,u,path⟩ := ih (DenseLocks.advance H safe step) (by omega)
    exact ⟨_,_,_,last,u,.more step path⟩

theorem extend_cut (wide : 16 < c.bits) (path : Cut H c sid tick s os)
    (safe : DenseLocks.Safe c tick s) :
    ∃ rest ns es last u, Segment H c sid tick s ns (os ++ rest) es last u := by
  induction path with
  | stop =>
    obtain ⟨ns,rs,es,last,u,h⟩ := finish H sid wide _ safe (Nat.lt_succ_self _)
    exact ⟨rs,ns,es,last,u,h⟩
  | more step _ ih =>
    obtain ⟨rs,_,_,last,u,h⟩ := ih (DenseLocks.advance H safe step)
    exact ⟨rs,_,_,last,u,.more step h⟩

theorem counts (path : Cut H c sid tick s os) :
    os.length = total issue os + total complete os + total control os ∧
      total marker os = 0 ∧ total digest os = 0 := by
  induction path with
  | stop => simp [total]
  | @more t q cmd v xs step tail ih =>
    cases e : (v.action.run H).op <;>
      simp only [List.length_cons,total_cons,issue,ReducedReader.BankReadback.ParentCapture.ReducedLimits.complete,
        ReducedReader.BankReadback.ParentCapture.ReducedLimits.control,marker,digest] <;> omega

theorem cut_control (wide : 16 < c.bits) (path : Cut H c sid tick c.initial os) :
    total complete os ≤ total issue os ∧ total control os ≤ total issue os/65536 + 4 ∧
      ∃ w parts log, Slice H c w parts log ∧ total issue os ≤ parts.sum := by
  obtain ⟨rest,_,_,_,_,whole⟩ := extend_cut wide path (DenseLocks.start c tick)
  have h := control_cut wide whole os.length
  rw [List.take_left] at h
  have bill := DenseLaneBounds.from_segment wide whole
  have eq := (segment_counts whole).1
  rw [total_append,bill.account.count] at eq
  exact ⟨h.1,h.2,_,_,_,bill,by omega⟩

def FitsBody (os : List Observation) :=
  total issue os ≤ budget ∧ total complete os ≤ total issue os ∧
  total control os ≤ total issue os/65536 + 4 ∧
  os.length ≤ 2*budget + budget/65536 + 4 ∧
  obsBytes os ≤ 40*budget + 28*(budget/65536 + 4)

theorem stopped (wide : 16 < c.bits) (good : ¬ Long H c)
    (path : Cut H c sid tick c.initial os) : FitsBody os := by
  obtain ⟨done,controls,_,_,_,bill,le⟩ := cut_control wide path
  have small := le.trans (capped good bill)
  obtain ⟨size,marks,dig⟩ := counts path
  refine ⟨small,done,controls,?_,?_⟩
  · omega
  · unfold obsBytes
    omega

theorem as_cut (path : Segment H c sid tick s ns os es last u) :
    Cut H c sid tick s os := by
  induction path with
  | done => exact .stop
  | more step _ ih => exact .more step ih

theorem terminal_size (H : Oracle) (c : Input) (sid t : Nat) (s : Pool) :
    let r := DenseCaller.terminal H c sid t s
    r.records.length ≤ 3 ∧ obsBytes r.records ≤ 56 := by
  cases h : HashRead.passes (H (key c s.best) 0) c.bits <;>
    simp [DenseCaller.terminal,h,obsBytes,total,issue,ReducedReader.BankReadback.ParentCapture.ReducedLimits.complete,
        ReducedReader.BankReadback.ParentCapture.ReducedLimits.control,marker,digest]

theorem bytes_append (xs ys : List Observation) :
    obsBytes (xs ++ ys) = obsBytes xs + obsBytes ys := by
  simp only [obsBytes,total_append]
  omega

theorem recorder (wide : 16 < c.bits) (bits : c.bits ≤ 32)
    (good : ¬ Long H c) (p : DenseCaller.Policy) (start id : Nat) :
    let z := DenseCaller.execute H c start id p
    z.records.length ≤ 2*budget + budget/65536 + 8 ∧
      obsBytes z.records ≤ 40*budget + 28*(budget/65536+4) + 64 := by
  intro z
  obtain ⟨_,rs,_,t,q,path,out⟩ := DenseCaller.all_tables H p wide bits start id
  obtain ⟨_,_,_,sz,cost⟩ := stopped wide good (as_cut path)
  obtain ⟨lastSize,lastCost⟩ := terminal_size H c id t q
  have eq : z.records = (.start id :: rs) ++ (DenseCaller.terminal H c id t q).records := by
    unfold z
    rewrite [out]
    rfl
  have first : obsBytes (.start id :: rs) = 8 + obsBytes rs := by
    simp only [obsBytes,total_cons,issue,ReducedReader.BankReadback.ParentCapture.ReducedLimits.complete,
        ReducedReader.BankReadback.ParentCapture.ReducedLimits.control,marker,digest]
    omega
  rw [eq,List.length_append,List.length_cons,bytes_append,first]
  omega

/-- The counter includes every issue, including discarded attempts. The final full read is separate. -/
theorem launch (a : Commitment) (H : Oracle) (p : DenseCaller.Policy) (start id : Nat) :
    let c := active a H
    let z := DenseCaller.execute H c start id p
    (∃ w ns es, Slice H c w ns es ∧ z.reads = es ++ [.full (key c w) (H (key c w))] ∧
        total issue z.records = ns.sum ∧ total complete z.records = ns.sum ∧
        z.reason = if DenseSerial.passes H c w then .stopped else .rejected) ∧
    (¬ Long H c → total issue z.records ≤ budget ∧ z.reads.length ≤ budget+1 ∧
      z.records.length ≤ 2*budget + budget/65536 + 8 ∧
      obsBytes z.records ≤ 40*budget + 28*(budget/65536+4) + 64) := by
  intro c z
  have wide : 16 < c.bits := (by decide : 16 < 19)
  have bits : c.bits ≤ 32 := (by decide : 19 ≤ 32)
  obtain ⟨ns,es,w,bill,reads,issues,done,_,stop⟩ := caller_exact (c := c) H p wide bits start id
  refine ⟨⟨w,ns,es,bill,reads,issues,done,stop⟩,?_⟩
  intro good
  have cap := capped good bill
  refine ⟨issues.le.trans cap,?_,recorder wide bits good p start id⟩
  unfold z
  rw [reads,List.length_append,List.length_singleton,bill.account.count]
  omega

theorem balance (k : Nat) (os : List Observation) :
    let n := total issue os
    ticketed k n + (n-k) = n ∧ (ticketed k n < n ↔ k < n) :=
  (tickets k (total issue os)).2

end Source

/-! ## Lower bound for the diagnostic cutoff

An initial interval of 2^25 consecutive failed low-word tests forces
both workers to spend at least 2^24 tickets each. All remaining cells
are free, including the eventual winner and all subsequent jobs.
-/

namespace Diagnostic

theorem loss (a d b n : Nat) (sum : b = a+d) :
    b^n*b ≤ a^n*b + n*d*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le := Nat.pow_le_pow_left (show a ≤ b by omega) n
    calc
      b^(n+1)*b = b^n*b*b := by rw [pow_succ]
      _ ≤ (a^n*b + n*d*b^n)*b := Nat.mul_le_mul_right _ ih
      _ = (a^(n+1)*b + n*d*b^(n+1)) + a^n*d*b := by
        rw [pow_succ a,pow_succ b,sum]
        ring
      _ ≤ (a^(n+1)*b + n*d*b^(n+1)) + b^n*d*b :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)) _
      _ = _ := by rw [pow_succ b]; ring

theorem half (a d b n : Nat) (pos : 0 < b) (sum : b = a+d) (halfway : 2*(n*d) = b) :
    b^n ≤ a^n*2 := by
  have eq : 2*(n*d*b^n) = b^n*b := by rw [← Nat.mul_assoc,halfway,Nat.mul_comm]
  have h := loss a d b n sum
  refine Nat.le_of_mul_le_mul_right ?_ pos
  rw [Nat.mul_right_comm (a^n) 2 b]
  omega

theorem survival (a d b n r w : Nat) (pos : 0 < b) (sum : b = a+d)
    (halfway : 2*(n*d) = b) (size : w = n*r) : b^w ≤ a^w*2^r := by
  subst w
  have h := Nat.pow_le_pow_left (half a d b n pos sum halfway) r
  simpa only [Nat.mul_pow,Nat.pow_mul] using h

def span : Nat := 33554432
def allKeys (c : Input) := Grid.cells c (fun i : Fin span => i.val)

theorem card (c : Input) : (allKeys c).card = span := by
  have bound : span < NativeWorkSchedule.limit := by decide
  exact Grid.count c (fun i : Fin span => i.val) (fun _ _ h => Fin.ext h)
    (fun i => i.isLt.trans bound)

theorem lower_box (m : Nat) (c : Input) :
    Fintype.card (Blocks.Table m) ≤ (Count.box m (allKeys c)).card * 2^128 := by
  have sz : (allKeys c).card = 262144*128 := card c
  have sub : allKeys c ⊆ domain m := Grid.inside m c (fun i : Fin span => i.val)
  exact Count.lower sub (survival (2^32 - 8192) 8192 (2^32) 262144 128 (allKeys c).card
    (by decide) (by decide) (by decide) sz)

theorem force {w : Nat} {ns : List Nat} {es : List Exposure}
    (bill : Slice H c w ns es) (miss : ∀ n < span, DenseSerial.passes H c n = false) :
    span ≤ ns.sum := by
  have le : span ≤ w := by
    by_contra! lt
    rcases bill.best.best_ok with eq | ⟨_,_,hit⟩
    · have large : span ≤ DenseMinimum.sentinel := by decide
      omega
    · rw [miss w lt] at hit
      contradiction
  have room : 16777215 < DenseRank.cap := by rw [DenseRank.constants.1]; decide
  have x := DenseLaneBounds.lower bill.wide bill.account bill.best
    (by decide : 0 < 2) room ((by decide : addr 0 16777215 ≤ span).trans le)
  have y := DenseLaneBounds.lower bill.wide bill.account bill.best
    (by decide : 1 < 2) room ((by decide : addr 1 16777215 ≤ span).trans le)
  rw [DenseLaneBounds.total_two bill.len]
  unfold span
  omega

theorem reindexed (ok : a.valid = true) (room : 1712 ≤ m+10)
    {t : Blocks.Table m} (hit : t ∈ Count.box m (allKeys (firstInput a))) :
    let G := oracle (Owner.relabel a t)
    ∀ n < span, DenseSerial.passes G (active a G) n = false := by
  intro G n lt
  have all : Count.absent (allKeys (firstInput a)) (oracle t) := (mem_bucket.mp hit).2
  have raw : DenseSerial.passes (oracle t) (firstInput a) n = false := by
    have mem : (key (firstInput a) n,0) ∈ allKeys (firstInput a) :=
      mem_image.mpr ⟨(⟨n,lt⟩ : Fin span),mem_univ _,rfl⟩
    exact all _ mem
  unfold G
  rw [← Owner.attempt,Owner.cancel a (DenseFirstExternal.committed ok).2.2.2.2.1 room]
  exact raw

/-- Every full dispatch from the first slot, with either final reason.
Only the recorder's probe debit is tested. -/
def omitted (m : Nat) (a : Commitment) :=
  bucket fun t : Blocks.Table m =>
    let H := oracle t
    ∀ p : DenseCaller.Policy,
      let z := DenseCaller.execute H (active a H) 0 0 p
      diagnostic.probes < total issue z.records ∧
      slotCapacity < z.records.length ∧
      229630 ≤ total issue z.records - diagnostic.probes

theorem missing {t : Blocks.Table m}
    (early : ∀ n < span, DenseSerial.passes (oracle t) (active a (oracle t)) n = false) :
    t ∈ omitted m a := by
  unfold omitted
  refine mem_bucket.mpr ⟨mem_univ _,?_⟩
  intro H p z
  obtain ⟨ns,es,w,bill,_,issues,_,len,_⟩ := caller_exact (c := active a H) H p
    (by decide : 16 < 19) (by decide : 19 ≤ 32) 0 0
  have lower := force bill early
  unfold span at lower
  have k : diagnostic.probes = 33324802 := rfl
  have slots : slotCapacity = 67108864 := rfl
  unfold z
  omega

theorem lower_bound (ok : a.valid = true) (room : 1712 ≤ m+10) :
    Fintype.card (Blocks.Table m) ≤ (omitted m a).card * 2^128 := by
  refine (lower_box m (firstInput a)).trans (Nat.mul_le_mul_right _ ?_)
  apply card_le_card_of_injOn (Owner.relabel (m := m) a)
  · intro t ht
    exact missing (reindexed ok room ht)
  · exact fun _ _ _ _ h => Owner.inj ok room h

theorem too_large (N x : Nat) (pos : 0 < N) (lower : N ≤ x * 2^128) :
    278628139009 * 2^47 * N < x * 2^256 := by
  calc
    _ < 2^128 * N := Nat.mul_lt_mul_of_pos_right (by decide) pos
    _ ≤ 2^128 * (x * 2^128) := Nat.mul_le_mul_left _ lower
    _ = x * 2^256 := by rw [Nat.mul_left_comm,← Nat.pow_add]

/-- Even the entire assigned numerator at the largest admitted volume
is too small. Overlap with any existing paid event cannot fix this. -/
theorem obstruction (ok : a.valid = true) (room : 1712 ≤ m+10)
    (paid : Finset (Blocks.Table m)) {v : Nat} (small : v ≤ 2916) :
    DenseFirstJoint.units v * 2^47 * Fintype.card (Blocks.Table m) <
      (paid.card + (omitted m a \ paid).card) * 2^256 := by
  let _ : Nonempty (Blocks.Table m) := ⟨Blocks.pin m Statement.hash⟩
  have cap := (DenseCallerCharge.Admission.integer_margin v small).2.2
  have le := Nat.mul_le_mul_right (Fintype.card (Blocks.Table m)) (Nat.mul_le_mul_right (2^47) cap)
  have lt := too_large _ _ Fintype.card_pos (lower_bound ok room)
  have sub : omitted m a ⊆ paid ∪ omitted m a := Finset.subset_union_right
  rw [← DenseCallerCharge.union_count]
  exact lt_of_le_of_lt le (lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (card_le_card sub)))

end Diagnostic

/-! ## The distinct request interpreter used by FirstSelection

A hit locks its own lane even while the word is private. Its ordinal
is used in the invariant only, never as input to the scheduler.
-/
namespace Clocked

open Blocks (Request)
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Machine Schedule Phase Change Event quiet localStep settle demand
  initial boundary verified unlock request settle_counts)
open DenseFirstAdaptive (History address collect)

def locked (d : Config Request) : Phase → Prop
  | .busy _ v => d.pass v = true
  | .done | .offer => True
  | .ready | .poll => False

def rowOK (d : Config Request) (k : Nat → Nat) (i n : Nat) (p : Phase) : Prop :=
  n ≤ k i + 1 ∧ (n = k i + 1 → locked d p)

def safe (d : Config Request) (k : Nat → Nat) (q : Machine) : Prop :=
  q.rows.length = 2 ∧ ∀ i x, q.rows[i]? = some x → rowOK d k i x.count x.phase

variable {d : Config Request} {k : Nat → Nat} {s : Schedule} {q r : Machine}
  {i n : Nat} {p : Phase}

theorem putSafe (h : safe d k q) {x : CPU.Bridge.Worker.Events.Row}
    (row : q.rows[i]? = some x) (ok : rowOK d k i n p) (w : Option Nat) (e : Event) :
    safe d k (q.put i n p w e) := by
  refine ⟨by rw [Machine.put,List.length_set,h.1],?_⟩
  intro j y hy
  change (q.rows.set i ⟨n,p⟩)[j]? = some y at hy
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp row).choose] at hy
    cases Option.some.inj hy
    exact ok
  · rw [List.getElem?_set_ne eq] at hy
    exact h.2 j y hy

theorem lockStep {old : Option Nat} {a : Change} (h : locked d p)
    (step : localStep d old i n p = some a) : locked d a.phase := by
  cases p with
  | ready | poll => exact False.elim h
  | done => contradiction
  | offer => cases Option.some.inj step; trivial
  | busy id v =>
    change d.pass v = true at h
    simp only [localStep,h,↓reduceIte] at step
    split at step <;> cases Option.some.inj step <;> trivial

theorem quietSafe (h : safe d k q) (eq : quiet d s q = some r) : safe d k r := by
  have step : ∃ w x a, q.rows[w]? = some x ∧ localStep d q.winner w x.count x.phase = some a ∧
      r = q.put w x.count a.phase a.winner a.event := by
    unfold quiet at eq
    cases turn : s q.history <;> rw [turn] at eq
    · rename_i w
      dsimp only at eq
      cases row : q.rows[w]? with
      | none => rw [row] at eq; contradiction
      | some x =>
        simp only [row,Option.bind_eq_bind,Option.bind] at eq
        cases act : localStep d q.winner w x.count x.phase with
        | none => rw [act] at eq; contradiction
        | some a =>
          rw [act] at eq
          exact ⟨w,x,a,row,act,(Option.some.inj eq).symm⟩
    · contradiction
    · contradiction
  obtain ⟨w,x,a,row,act,rfl⟩ := step
  have z := h.2 w x row
  exact putSafe h row ⟨z.1,fun same => lockStep (z.2 same) act⟩ a.winner a.event

theorem settleSafe (s : Schedule) (h : safe d k q) : safe d k (settle d s q) := by
  induction q using settle.induct d s with
  | case1 q eq => rw [settle,eq]; exact h
  | case2 q r eq ih => rw [settle,eq]; exact ih (quietSafe h eq)

def Hits (d : Config Request) (H : Oracle) (k : Nat → Nat) :=
  ∀ i < 2, d.pass (H (address (d.header.key (NativeWorkSchedule.nonce d.size i (k i)))) 0).toNat = true

theorem first {i : Nat} (lane : i < 2) (good : ¬ Long H c) :
    ∃ j < budget, DenseSerial.passes H c (addr i j) = true ∧ AllMiss H c i j := by
  have hit : ∃ j, j < budget ∧ DenseSerial.passes H c (addr i j) = true := by
    by_contra no
    have miss : AllMiss H c i budget := by
      intro j hj
      exact Bool.eq_false_iff.mpr (fun e => no ⟨j,hj,e⟩)
    have nil (w : Nat) : AllMiss H c w 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact good ⟨budget,0,miss,nil 1,by omega⟩
    · exact good ⟨0,budget,nil 0,miss,by omega⟩
  obtain ⟨lt,win⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit,lt,win,?_⟩
  intro j before
  exact Bool.eq_false_iff.mpr (fun h => Nat.find_min hit before ⟨before.trans lt,h⟩)

theorem endpoints (u : Seed) (good : ¬ Long H (cfg u)) :
    ∃ k, Hits (App.config u) H k ∧ k 0 + k 1 + 2 ≤ budget := by
  obtain ⟨x,lx,px,mx⟩ := first (by decide : 0 < 2) good
  obtain ⟨y,ly,py,my⟩ := first (by decide : 1 < 2) good
  have transfer (i j : Nat) (lane : i < 2) (lim : j < budget)
      (pass : DenseSerial.passes H (cfg u) (addr i j) = true) :
      (App.config u).pass (H (address ((App.config u).header.key (addr i j))) 0).toNat = true := by
    have room : budget ≤ DenseRank.cap := by rw [DenseRank.constants.1]; decide
    have fit := (DenseMinimum.bound lane (lim.trans_le room)).trans parallel_space.2.2.1
    have small := fit.trans (by decide : NativeWorkSchedule.limit < (2 : Nat)^64)
    have raw : address ((App.config u).header.key (addr i j)) = key (cfg u) (addr i j) :=
      ticket_key u (UInt64.ofNatLT _ small)
    rw [raw]
    exact pass
  refine ⟨fun i => if i = 0 then x else y,?_,?_⟩
  · intro i lane
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact transfer 0 x (by decide) lx px
    · exact transfer 1 y (by decide) ly py
  · exact Nat.le_of_not_gt fun h => good ⟨x,y,mx,my,h⟩

theorem readyRow (turn : demand d s q = .issue i n) : q.rows[i]? = some ⟨n,.ready⟩ := by
  unfold CPU.Bridge.Worker.Events.demand at turn
  split at turn
  · contradiction
  · split at turn
    · split at turn
      · contradiction
      · split at turn <;> contradiction
    · contradiction
  · split at turn
    · next j b eq =>
      obtain ⟨rfl,rfl⟩ := CPU.Bridge.Worker.Events.Demand.issue.inj turn
      exact eq
    · contradiction

theorem issueSafe (h : safe d k q) (hits : Hits d H k)
    (turn : demand d s q = .issue i n) :
    safe d k (CPU.Bridge.Worker.Events.issue d q i n
      (H (address (d.header.key (NativeWorkSchedule.nonce d.size i n))) 0).toNat) := by
  have row := readyRow turn
  have lane := (List.getElem?_eq_some_iff.mp row).choose
  rw [h.1] at lane
  have z : rowOK d k i n .ready := h.2 i _ row
  have diff : n ≠ k i + 1 := fun eq => z.2 eq
  have le : n ≤ k i + 1 := z.1
  unfold CPU.Bridge.Worker.Events.issue
  refine putSafe h row ⟨by omega,?_⟩ _ _
  intro endAt
  have eq : n = k i := by omega
  rw [eq]
  exact hits i lane

theorem charge (turn : demand d s q = .issue i n) (v : Nat) :
    (CPU.Bridge.Worker.Events.issue d q i n v).counts.sum = q.counts.sum + 1 := by
  have pos : q.counts[i]? = some n := by
    rewrite [Machine.counts,List.getElem?_map,readyRow turn]
    rfl
  have step {ns : List Nat} (atN : ns[i]? = some n) : (ns.set i (n+1)).sum = ns.sum + 1 := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atN
    have parts : ns = ns.take i ++ ns[i] :: ns.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
    rw [List.set_eq_take_append_cons_drop,ite_eq_left lt]
    conv => rhs; lhs; rw [parts]
    simp only [List.sum_append,List.sum_cons]
    omega
  simp only [CPU.Bridge.Worker.Events.issue,Machine.put,Machine.counts,List.map_set]
  exact step pos

theorem spent (h : safe d k q) : q.counts.sum ≤ k 0 + k 1 + 2 := by
  have len : q.counts.length = 2 := by rw [Machine.counts,List.length_map,h.1]
  have lane (j : Nat) (lt : j < 2) : atLane q.counts j ≤ k j + 1 := by
    have inRows : j < q.rows.length := by rw [h.1]; exact lt
    have z := h.2 j _ (List.getElem?_eq_getElem inRows)
    rw [DenseLaneBounds.atLane,Machine.counts,List.getElem?_map,List.getElem?_eq_getElem inRows]
    exact z.1
  rw [DenseLaneBounds.total_two len]
  have x := lane 0 (by decide)
  have y := lane 1 (by decide)
  omega

theorem afterStop (H : Oracle) (t : Nat) {v : History} (off : boundary d s v = none) :
    (DenseFirstAdaptive.run d s t v H).log.length ≤ 6 := by
  cases t with
  | zero => rw [DenseFirstAdaptive.run]; exact Nat.zero_le _
  | succ t =>
    have form : CPU.Bridge.Worker.Events.next d s v = none ∨
        ∃ j, CPU.Bridge.Worker.Events.next d s v = some (j,.full) := by
      cases ev : verified d s v with
      | none =>
        left
        simp only [CPU.Bridge.Worker.Events.next,off,ev,Option.bind_eq_bind,Option.bind]
      | some x =>
        by_cases go : unlock d s x = true
        · right
          refine ⟨d.header.key x.nonce,?_⟩
          simp only [CPU.Bridge.Worker.Events.next,off,ev,Option.bind_eq_bind,Option.bind,go,↓reduceIte]
        · left
          simp [CPU.Bridge.Worker.Events.next,off,ev,go]
    rcases form with stop | ⟨j,full⟩
    · rw [DenseFirstAdaptive.run,stop]
      exact Nat.zero_le _
    · rw [DenseFirstAdaptive.run,full]
      change ((collect j H).log ++ []).length ≤ 6
      rw [List.append_nil,DenseFirstAdaptive.collectLog,DenseLinks.read_size]

theorem final_read (H : Oracle) (t : Nat) {v : History} (state : boundary d s v = some q)
    (done : ∀ i n, demand d s q ≠ .issue i n) :
    (DenseFirstAdaptive.run d s (t+1) v H).log.length ≤ 7 := by
  have off (j : Request) (z : Nat) : boundary d s ((j,.word z) :: v) = none := by
    rw [boundary,state]
    cases turn : demand d s q with
    | issue i n => exact False.elim (done i n turn)
    | _ => simp only [Option.bind_eq_bind,Option.bind,turn]
  have form : CPU.Bridge.Worker.Events.next d s v = none ∨
      ∃ j, CPU.Bridge.Worker.Events.next d s v = some (j,.probe) := by
    simp only [CPU.Bridge.Worker.Events.next,state]
    cases demand d s q <;> simp [CPU.Bridge.Worker.Events.request]
  rcases form with stop | ⟨j,ask⟩
  · rw [DenseFirstAdaptive.run,stop]
    exact Nat.zero_le _
  · rw [DenseFirstAdaptive.issued d s ask t H,List.length_cons]
    exact Nat.succ_le_succ (afterStop H t (off j _))

theorem run_cost (hits : Hits d H k) (t : Nat) {v : History}
    (state : boundary d s v = some q) (ok : safe d k q) :
    (DenseFirstAdaptive.run d s t v H).log.length + q.counts.sum ≤ k 0 + k 1 + 2 + 7 := by
  induction t generalizing v q with
  | zero =>
    change 0 + q.counts.sum ≤ _
    have le := spent ok
    omega
  | succ t ih =>
    by_cases more : ∃ i n, demand d s q = .issue i n
    · obtain ⟨i,n,turn⟩ := more
      let j := d.header.key (NativeWorkSchedule.nonce d.size i n)
      let w := (H (address j) 0).toNat
      let u := CPU.Bridge.Worker.Events.issue d q i n w
      have ask : CPU.Bridge.Worker.Events.next d s v = some (j,.probe) := by
        simp only [CPU.Bridge.Worker.Events.next,state,turn,CPU.Bridge.Worker.Events.request,j]
      have st : boundary d s ((j,.word w) :: v) = some (settle d s u) := by
        simp only [boundary,state,Option.bind_eq_bind,Option.bind,turn,u]
      have recCost := ih st (settleSafe s (issueSafe ok hits turn))
      have paid : u.counts.sum = q.counts.sum + 1 := charge turn w
      rw [settle_counts,paid] at recCost
      rw [DenseFirstAdaptive.issued d s ask t H,List.length_cons]
      change (DenseFirstAdaptive.run d s t ((j,.word w) :: v) H).log.length + 1 + q.counts.sum ≤ _
      omega
    · have le := final_read H t state (fun i n eq => more ⟨i,n,eq⟩)
      have bound := spent ok
      omega

theorem search_cost (u : Seed) (g : DenseFirstAdaptive.Policy) (good : ¬ Long H (cfg u)) :
    (DenseFirstAdaptive.search g u H).log.length ≤ budget + 7 := by
  obtain ⟨k,hits,small⟩ := endpoints u good
  let d := App.config u
  have width : d.size = 2 := rfl
  have init : safe d k (initial d) := by
    refine ⟨by rw [initial,List.length_replicate,width],?_⟩
    intro i x row
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? row)
    refine ⟨Nat.zero_le _,?_⟩
    intro no
    change 0 = k i + 1 at no
    omega
  have st : boundary d (g.clock u) [] = some (settle d (g.clock u) (initial d)) := rfl
  have h := run_cost hits (d.fuel+1) st (settleSafe _ init)
  unfold DenseFirstAdaptive.search
  exact (Nat.le_add_right _ _).trans (h.trans (Nat.add_le_add_right small 7))

theorem owner_cost (a : Commitment) (g : DenseFirstAdaptive.Policy) (H : Oracle)
    (good : ¬ Long H (active a H)) :
    (DenseFirstAdaptive.ownerRoute g a H).log.length ≤ budget + 8 := by
  rw [DenseFirstAdaptive.ownerLog,List.length_cons]
  exact Nat.succ_le_succ (search_cost (current a H) g good)

end Clocked

/-! ## The actual packet projection and capture debit -/
namespace Recorded

open ProbePacket (Packet Launch)
open MemoryOccurrence (Block)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback.ParentCapture (File)

theorem issues (ops : List Observed.Op) :
    total issue (ops.map Observation.work) = (Observed.packets ops).length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [Observed.packets,total_cons,issue,ih,Nat.add_comm]

theorem local_bill (z : Block) : total issue z.chunk.obs = z.ps.length := by
  change total issue (.start z.sid :: (z.ops.map Observation.work ++
    [.event (2*z.sid),.digest (2*z.sid) (List.ofFn z.job.final.output),.event (2*z.sid+1)])) =
      (Observed.packets z.ops).length
  rw [total_cons,total_append,issues]
  simp [total,issue]

/-- This is the debit in the observed slice, at its actual absolute offset.
The pre-existing and subsequent probes remain charged to the same file. -/
theorem file_bill {z : Block} {t : Observed.Capture} {det : Bool}
    (pass : z.accept t det = true) (f : File) (as : List TranscriptSteps.Action) :
    (usage f t as).probes = total issue (t.obs.take z.base) + z.ps.length +
      total issue ((t.obs.drop z.base).drop z.chunk.obs.length) := by
  have row := (MemoryOccurrence.worker pass).1
  have add (xs : List Observation) (n : Nat) :
      total issue xs = total issue (xs.take n) + total issue (xs.drop n) := by
    rw [← total_append,List.take_append_drop]
  change total issue t.obs = _
  rw [add t.obs z.base,add (t.obs.drop z.base) z.chunk.obs.length,row,local_bill,Nat.add_assoc]

theorem earlier {l : Launch} {ns : List Nat} {ps : List Packet}
    (ok : ProbePacket.Checked l ns ps) (w : l.workers = 2)
    (reads : ∀ p ∈ ps, DenseSerial.passes H c p.value = p.passed)
    {i j : Nat} (lane : i < 2) (more : j+1 < atLane ns i) :
    DenseSerial.passes H c (addr i j) = false := by
  have len := ok.width.trans w
  have hi : i < ns.length := by omega
  rw [DenseLaneBounds.atLane,List.getElem?_eq_getElem hi] at more
  change j+1 < ns[i] at more
  have hit : NativeWorkSchedule.nonce ns.length i j ∈ NativeWorkSchedule.candidates ns :=
    NativeWorkSchedule.mem_candidates.mpr ⟨i,hi,j,by omega,rfl⟩
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (ok.order.mem_iff.mpr hit)
  obtain ⟨pre,post,cut⟩ := List.mem_iff_append.mp hp
  obtain ⟨v,last⟩ := ok.packets pre p post cut
  rw [len] at eq
  have bound := v.bound
  have sched : p.value = NativeWorkSchedule.nonce l.workers p.index
      (ProbePacket.ordinal p.index pre) := v.scheduled
  rw [w] at bound sched
  obtain ⟨which,idx⟩ := NativeWorkSchedule.nonce_injective bound lane (sched.symm.trans eq)
  unfold DenseMinimum.addr
  rw [← eq,reads p hp]
  cases pass : p.passed with
  | false => rfl
  | true =>
    have pos := last pass
    rw [idx,which,List.getElem?_eq_getElem hi] at pos
    have count := Option.some.inj pos
    omega

theorem packets {l : Launch} {ns : List Nat} {ps : List Packet}
    (ok : ProbePacket.Checked l ns ps) (w : l.workers = 2)
    (reads : ∀ p ∈ ps, DenseSerial.passes H c p.value = p.passed)
    (good : ¬ Long H c) : ps.length ≤ budget := by
  have len : ps.length = ns.sum := by
    simpa only [List.length_map,NativeWorkSchedule.length_candidates] using ok.order.length_eq
  rw [len,DenseLaneBounds.total_two (ok.width.trans w)]
  exact prefixes good (fun _ h => earlier ok w reads (by decide : 0 < 2) h)
    (fun _ h => earlier ok w reads (by decide : 1 < 2) h)

/-- Do not substitute a concrete packet for an ideal answer. If an
oversized accepted block is presented, either a stored raw word differs
or the corresponding table lies in the charged tail. -/
theorem observed {z : Block} {t : Observed.Capture} {det : Bool}
    (pass : z.accept t det = true) (cores : z.job.l.cores = 2) (u : Seed)
    (good : ¬ Long H (cfg u)) :
    total issue z.chunk.obs ≤ budget ∨ DenseFirstSelection.Drift (App.config u) H z := by
  by_cases drift : DenseFirstSelection.Drift (App.config u) H z
  · exact .inr drift
  left
  rw [local_bill]
  have pkt := (MemoryOccurrence.search pass).1
  have bits := (DenseFirstExternal.block_words pass).1
  have w : z.job.l.workers = 2 := by
    rw [ProbePacket.Launch.workers,bits,ite_eq_right (by decide : ¬ (19 ≤ 16)),cores]
  refine packets pkt w ?_ good
  intro p mem
  obtain ⟨pre,post,hp⟩ := List.mem_iff_append.mp mem
  have v := (pkt.packets pre p post hp).1
  have pair : p.raw = (p.args z.job.l).root 0 ∧
      p.passed = HashRead.passes p.raw z.job.l.bits := v.probe
  let n := (p.args z.job.l).nonce
  have word : H (DenseFirstAdaptive.address ((App.config u).header.key n.toNat)) 0 = p.raw :=
    Classical.byContradiction fun ne => drift ⟨p,mem,ne⟩
  rw [ticket_key] at word
  change H (key (cfg u) p.value) 0 = p.raw at word
  rewrite [DenseSerial.passes,word,pair.2,bits]
  rfl

def over (a : Commitment) (H : Oracle) :=
  a.valid = true ∧ ∃ (z : Block) (t : Observed.Capture) (det : Bool),
    z.accept t det = true ∧ z.message = a.msg ∧ z.job.l.cores = 2 ∧
    ¬ DenseFirstSelection.Drift (App.config (current a H)) H z ∧
    budget < total issue z.chunk.obs

theorem charged {t : Blocks.Table m} (bad : over a (oracle t)) : t ∈ tailEvent m a := by
  obtain ⟨valid,z,obs,det,pass,_,cores,agree,big⟩ := bad
  by_contra off
  have le := observed pass cores (current a (oracle t)) (short valid off)
  exact Nat.not_lt_of_ge (le.resolve_right agree) big

theorem physical_case {s : CPU.Bridge.Worker.Events.Schedule} {z : Block}
    (cert : DenseFirstSelection.Certified a s z) :
    total issue z.chunk.obs ≤ budget ∨ Long DenseDispatch.concrete (firstInput a) := by
  by_cases bad : Long DenseDispatch.concrete (firstInput a)
  · exact .inr bad
  rw [← physical_input] at bad
  obtain ⟨_,pass⟩ := cert.passed
  exact .inl ((observed pass cert.cores (current a DenseDispatch.concrete) bad).resolve_right
    (DenseFirstSelection.physicalReads cert))

theorem numbers :
    budget = 87425025 ∧ diagnostic.probes = 33324802 ∧
    slots budget = 175310136 ∧ obsCeiling budget = 3508048400 ∧
    slots budget ≤ 2^28 ∧ movingPeak 48 (2^28) = 18*GiB ∧
    obsCeiling budget + parentLimit < disk ∧
    budget < DenseMinimum.endIndex ∧ slotCapacity < slots budget := by
  decide

theorem at_limit (os : List Observation) (fit : os.all ObservationWire.fits = true)
    (h : Source.FitsBody os) :
    (ObservationWire.wire os).length ≤ 40*budget + 28*(budget/65536+4) ∧
      ticketed budget (total issue os) = total issue os ∧
      total issue os - diagnostic.probes ≤ 54100223 := by
  have le := h.1
  rw [(physical fit).1,(tickets budget _).1,Nat.min_eq_right le]
  refine ⟨h.2.2.2.2,rfl,?_⟩
  have k := numbers.1
  have l := numbers.2.1
  omega

end Recorded

/-! ## One paid union on the same original population -/

open DenseFirstJoint (Population chance sample)
open DenseFirstChronology (Selection clearing)
open DenseFirstAdaptive (Route Spec whole)
open DenseVisitLabels (Offer)
open DenseFirstSelection (event)
open DenseFirstAdmission (JobTable)

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite
attribute [local irreducible] DenseSpill.Window.rare DenseFirstSelection.paid
attribute [local irreducible] DenseFirstAdaptive.run DenseFirstAdaptive.search DenseFirstAdaptive.ownerRoute
attribute [local irreducible] DenseFirstChronology.combined DenseExposure.seen

open Blocks.WorkQuantum.Bounded.Poly (avg)

/-- Transfer the *lower* estimate to the original pair. The subtraction
is the existing restricted work-gate comparison error. -/
theorem diagnostic_pair (ok : a.valid = true) (room : 1712 ≤ m+10) :
    (1 : ℚ)/2^128 - 2/2^256 ≤
      chance (fun x : Population m => sample x ∈ Diagnostic.omitted m a) := by
  let b := Diagnostic.omitted m a
  let f : Blocks.Table m → ℚ := fun t => if t ∈ b then 1 else 0
  have price := DenseWorkGate.experiment f (by intro t; unfold f; split <;> norm_num)
  have pos : (0 : ℚ) < Fintype.card (Blocks.Table m) := by
    let _ : Nonempty (Blocks.Table m) := ⟨Blocks.pin m Statement.hash⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have mean : avg f = (b.card : ℚ) / Fintype.card (Blocks.Table m) := by simp [avg,f]
  have direct : (1 : ℚ) / 2^128 ≤ avg f := by
    rw [mean,div_le_div_iff₀ (by positivity) pos,one_mul]
    have count : Fintype.card (Blocks.Table m) ≤ b.card * 2^128 :=
      Diagnostic.lower_bound ok room
    exact_mod_cast count
  have compare : -(2 / (2:ℚ)^256) ≤ avg (fun x : Population m => f (sample x)) - avg f :=
    (abs_le.mp price).1
  have same : chance (fun x : Population m => sample x ∈ b) =
      avg (fun x : Population m => f (sample x)) := by
    unfold chance
    refine congrArg (fun score : Population m → ℚ => avg score) ?_
    funext x
    by_cases hit : sample x ∈ b <;> simp [f,hit]
  change _ ≤ chance (fun x : Population m => sample x ∈ b)
  rw [same]
  refine (sub_le_sub direct (le_refl (2 / (2:ℚ)^256))).trans ?_
  rw [sub_eq_add_neg,add_comm]
  exact le_sub_iff_add_le.mp compare

theorem diagnostic_fails (ok : a.valid = true) (room : 1712 ≤ m+10) :
    (278628139009 : ℚ)/2^209 <
      chance (fun x : Population m => sample x ∈ Diagnostic.omitted m a) :=
  lt_of_lt_of_le (by norm_num : (278628139009 : ℚ)/2^209 < 1/2^128 - 2/2^256)
    (diagnostic_pair ok room)

def many (m : Nat) : List Commitment → Finset (Blocks.Table m)
  | [] => ∅
  | a :: xs => tailEvent m a ∪ many m xs

theorem covered {xs : List Commitment} (mem : a ∈ xs) : tailEvent m a ⊆ many m xs := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [many]
    rcases List.mem_cons.mp mem with eq | later
    · subst b
      exact subset_union_left
    · exact (ih later).trans subset_union_right

theorem many_cost (room : 1712 ≤ m+10) (xs : List Commitment) :
    (many m xs).card * 2^223 ≤ xs.length * Fintype.card (Blocks.Table m) := by
  induction xs with
  | nil => simp [many]
  | cons b xs ih =>
    rw [many]
    refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
    rw [Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (tail_mass m b room) ih

def extra (m : Nat) (xs : List Commitment) := DenseSpill.Window.rare m ∪ many m xs

theorem scale (x N q r : Nat) (sum : 256 = q+r) (price : x*2^q ≤ N) :
    x*2^256 ≤ 2^r*N := by
  rw [sum,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (2^r)]
  exact Nat.mul_le_mul_right _ price

theorem extra_cost (room : 1712 ≤ m+10) (xs : List Commitment) (small : xs.length ≤ 4096) :
    (extra m xs).card * 2^256 ≤ (2^46+2^45) * Fintype.card (Blocks.Table m) := by
  have all := (many_cost room xs).trans (Nat.mul_le_mul_right _ small)
  have mem := DenseSpill.Window.cancel_power _ _ 223 211 12 rfl all
  unfold extra
  refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (scale _ _ 210 46 rfl (DenseSpill.Window.mass m)) (scale _ _ 211 45 rfl mem)

/-- The original menu version. This spends the same margin as the
single-owner version below. These are alternative applications. -/
theorem menu_price (ys : List DenseFirstChronology.Source) (xs : List Commitment)
    (room : 1712 ≤ m+10) (volume : ys.length ≤ 2916) (small : xs.length ≤ 4096) :
    let old := DenseFirstChronology.combined m ys
    let more := extra m xs
    (old ∪ more).card = old.card + (more \ old).card ∧
    chance (fun x : Population m => sample x ∈ old ∪ more) ≤
      (DenseFirstJoint.units ys.length : ℚ) / 2^209 := by
  intro old more
  have sub : more \ old ⊆ more := fun _ h => (mem_sdiff.mp h).1
  have price := (extra_cost room xs small).trans
    (Nat.mul_le_mul_right _ (by decide : (2:Nat)^46 + 2^45 ≤ 140737484025066))
  exact DenseCallerCharge.Admission.union_price ys (by omega) volume more
    (card_le_card sub) (DenseCallerCharge.Admission.sufficient volume price)

def together (m : Nat) (idle : Offer) (r : Route) (xs : List Commitment) :=
  DenseFirstSelection.paid m (whole m idle r) ∪ extra m xs

def charge : Nat := 729 * 2^64 + 1770 + (2^46+2^45)

theorem single_cost {r : Route} (spec : Spec m 5 r) (idle : Offer)
    (xs : List Commitment) (room : 1712 ≤ m+10) (small : xs.length ≤ 4096) :
    (together m idle r xs).card * 2^256 ≤ charge * Fintype.card (Blocks.Table m) := by
  have space : 192 ≤ m+10 := by omega
  have base := DenseFirstSelection.paidPrice (DenseFirstAdaptive.combinedSpec spec idle space)
  unfold together charge
  refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add base (extra_cost room xs small)

theorem one_round :
    ((charge : ℚ) + 2) / 2^256 ≤ (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  have n : charge + 2 ≤ DenseFirstJoint.units 1 * 2^47 := by decide
  have h : (charge : ℚ) + 2 ≤ (DenseFirstJoint.units 1 : ℚ) * 2^47 := by exact_mod_cast n
  rw [show (256 : Nat) = 47 + 209 by rfl,pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) (by positivity)

theorem joined {r : Route} (spec : Spec m 5 r) (idle : Offer) (xs : List Commitment)
    (room : 1712 ≤ m+10) (small : xs.length ≤ 4096) :
    chance (fun x : Population m => sample x ∈ together m idle r xs) ≤
      (DenseFirstJoint.units 1 : ℚ) / 2^209 :=
  (DenseFirstJoint.transfer (together m idle r xs)
    (fun x : Population m => sample x ∈ together m idle r xs) (fun _ h => h) charge
    (single_cost spec idle xs room small)).trans one_round

variable {U B K : Type}

def owners : Option DenseFirstSelection.Plan → List Commitment
  | none => []
  | some p => [p.input]

theorem one (p : Option DenseFirstSelection.Plan) : (owners p).length ≤ 4096 := by
  cases p <;> simp [owners]

/-- A missing registration and an invalid opening keep the actual empty
log. Neither case pays for a fabricated successful caller. -/
theorem route_length (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : DenseFirstSelection.Calendars) (t : Blocks.Table m)
    (off : t ∉ many m (owners (DenseFirstSelection.register qs b.app.scope table))) :
    (DenseFirstSelection.execute qs table b eng cal (oracle t)).log.length ≤ budget + 8 := by
  unfold DenseFirstSelection.execute
  cases reg : DenseFirstSelection.register qs b.app.scope table with
  | none => exact Nat.zero_le _
  | some p =>
    rw [reg] at off
    change (DenseFirstAdaptive.admitted (DenseFirstSelection.policy (DenseFirstSelection.clock b eng)
      (cal p.code) p.jobs) p.input (oracle t)).log.length ≤ _
    unfold DenseFirstAdaptive.admitted
    split
    · rename_i valid
      have miss : t ∉ tailEvent m p.input := fun hit =>
        off (covered (xs := owners (some p)) List.mem_cons_self hit)
      exact Clocked.owner_cost p.input _ _ (short valid miss)
    · exact Nat.zero_le _

/-- Any legal stopped prefix of a registered launch. No endpoint
predicate, stored policy or agreement with a completed log is required. -/
def excess (a : Commitment) (H : Oracle) :=
  let c := active a H
  a.valid = true ∧ ∃ sid tick os, Source.Cut H c sid tick c.initial os ∧ ¬ Source.FitsBody os

theorem excess_paid {t : Blocks.Table m} (bad : excess a (oracle t)) : t ∈ tailEvent m a := by
  obtain ⟨valid,_,_,_,path,no⟩ := bad
  by_contra off
  exact no (Source.stopped (by decide : 16 < 19) (short valid off) path)

def risk (idle : Offer) (r : Route) (xs : List Commitment) (x : Population m) :=
  sample x ∈ DenseSpill.Window.rare m ∨
  (∃ a ∈ xs, excess a (oracle (sample x)) ∨ Recorded.over a (oracle (sample x))) ∨
  budget + 8 < (r (oracle (sample x))).log.length ∨
  sample x ∈ DenseFirstSelection.paid m (whole m idle r)

theorem registered_risk (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : DenseFirstSelection.Calendars) (idle : Offer) (x : Population m) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := owners (DenseFirstSelection.register qs b.app.scope table)
    risk idle r xs x → sample x ∈ together m idle r xs := by
  intro r xs hit
  apply mem_union.mpr
  rcases hit with fifth | ⟨a,mem,over⟩ | big | old
  · exact .inr (mem_union.mpr (.inl fifth))
  · have charged : sample x ∈ tailEvent m a :=
      over.elim (fun h => excess_paid h) (fun h => Recorded.charged h)
    exact .inr (mem_union.mpr (.inr (covered mem charged)))
  · have take : sample x ∈ many m xs := by
      by_contra off
      exact Nat.not_lt_of_ge (route_length qs table b eng cal (sample x) off) big
    exact .inr (mem_union.mpr (.inr take))
  · exact .inl old

/-- A single transfer includes the selection event, both tails and
capture overruns, even when no receipt clears. Keep the two original
residuals, charging each only outside the paid union. -/
theorem registered (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : DenseFirstSelection.Calendars) (room : 1712 ≤ m+10)
    (idle : Offer) (pick : Selection m) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let xs := owners (DenseFirstSelection.register qs b.app.scope table)
    let outside := fun x : Population m => sample x ∉ together m idle r xs
    chance (fun x => clearing pick x ∨ risk idle r xs x) ≤
      chance (fun x => outside x ∧ event idle r pick .missed x) +
      chance (fun x => outside x ∧ event idle r pick .remainder x) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  intro r xs outside
  have spec := DenseFirstSelection.executionSpec qs table b eng cal room
  have price := joined spec idle xs room (one (DenseFirstSelection.register qs b.app.scope table))
  let left := fun x => outside x ∧ event idle r pick .missed x
  let right := fun x => outside x ∧ event idle r pick .remainder x
  have cover (x : Population m) (h : clearing pick x ∨ risk idle r xs x) :
      (left x ∨ right x) ∨ sample x ∈ together m idle r xs := by
    by_cases inside : sample x ∈ together m idle r xs
    · exact .inr inside
    rcases h with clear | hit
    · by_cases fail : (r (oracle (sample x))).value = none
      · exact .inl (.inl ⟨inside,DenseFirstSelection.missed_iff.mpr ⟨clear,fail⟩⟩)
      · have off : sample x ∉ DenseFirstSelection.paid m (whole m idle r) :=
          fun paid => inside (mem_union.mpr (.inl paid))
        exact .inl (.inr ⟨inside,DenseFirstSelection.remainder_iff.mpr ⟨clear,fail,off⟩⟩)
    · exact .inr (registered_risk qs table b eng cal idle x hit)
  exact (DenseCallerCharge.Admission.subadd _ _ _ cover).trans
    (add_le_add (DenseCallerCharge.Admission.subadd (fun x => left x ∨ right x)
      left right (fun _ h => h)) price)

#print axioms cfg
#print axioms active
#print axioms input_width
#print axioms physical_input
#print axioms ticket_key
#print axioms key_length
#print axioms Count.low
#print axioms Count.rejected
#print axioms Count.low_inj
#print axioms Count.rejected_card
#print axioms Count.miss_word
#print axioms Count.allowed
#print axioms Count.word
#print axioms Count.absent
#print axioms Count.box
#print axioms Count.rectangle
#print axioms Count.exact_box
#print axioms Count.upper
#print axioms Count.lower
#print axioms Owner.front
#print axioms Owner.eight
#print axioms Owner.exchange
#print axioms Owner.reverse_head
#print axioms Owner.perm
#print axioms Owner.cut
#print axioms Owner.ten
#print axioms Owner.length_perm
#print axioms Owner.twice
#print axioms Owner.map_key
#print axioms Owner.relabel
#print axioms Owner.read
#print axioms Owner.keep
#print axioms Owner.cancel
#print axioms Owner.inj
#print axioms Owner.attempt
#print axioms budget
#print axioms Long
#print axioms tailEvent
#print axioms Grid.left
#print axioms Grid.right
#print axioms Grid.width
#print axioms Grid.dimensions
#print axioms Grid.split_counts
#print axioms Grid.index
#print axioms Grid.in_range
#print axioms Grid.unique
#print axioms Grid.point
#print axioms Grid.cells
#print axioms Grid.count
#print axioms Grid.inside
#print axioms Grid.decay
#print axioms Grid.part
#print axioms Grid.single
#print axioms Grid.envelope
#print axioms Grid.mass
#print axioms Grid.cover
#print axioms tail_mass
#print axioms short
#print axioms prefixes
#print axioms capped
#print axioms Source.Cut
#print axioms Source.physical_step
#print axioms Source.finish
#print axioms Source.extend_cut
#print axioms Source.counts
#print axioms Source.cut_control
#print axioms Source.FitsBody
#print axioms Source.stopped
#print axioms Source.as_cut
#print axioms Source.terminal_size
#print axioms Source.bytes_append
#print axioms Source.recorder
#print axioms Source.launch
#print axioms Source.balance
#print axioms Diagnostic.loss
#print axioms Diagnostic.half
#print axioms Diagnostic.survival
#print axioms Diagnostic.span
#print axioms Diagnostic.allKeys
#print axioms Diagnostic.card
#print axioms Diagnostic.lower_box
#print axioms Diagnostic.force
#print axioms Diagnostic.reindexed
#print axioms Diagnostic.omitted
#print axioms Diagnostic.missing
#print axioms Diagnostic.lower_bound
#print axioms Diagnostic.too_large
#print axioms Diagnostic.obstruction
#print axioms Clocked.locked
#print axioms Clocked.rowOK
#print axioms Clocked.safe
#print axioms Clocked.putSafe
#print axioms Clocked.lockStep
#print axioms Clocked.quietSafe
#print axioms Clocked.settleSafe
#print axioms Clocked.Hits
#print axioms Clocked.first
#print axioms Clocked.endpoints
#print axioms Clocked.readyRow
#print axioms Clocked.issueSafe
#print axioms Clocked.charge
#print axioms Clocked.spent
#print axioms Clocked.afterStop
#print axioms Clocked.final_read
#print axioms Clocked.run_cost
#print axioms Clocked.search_cost
#print axioms Clocked.owner_cost
#print axioms Recorded.issues
#print axioms Recorded.local_bill
#print axioms Recorded.file_bill
#print axioms Recorded.earlier
#print axioms Recorded.packets
#print axioms Recorded.observed
#print axioms Recorded.over
#print axioms Recorded.charged
#print axioms Recorded.physical_case
#print axioms Recorded.numbers
#print axioms Recorded.at_limit
#print axioms diagnostic_pair
#print axioms diagnostic_fails
#print axioms many
#print axioms covered
#print axioms many_cost
#print axioms extra
#print axioms scale
#print axioms extra_cost
#print axioms menu_price
#print axioms together
#print axioms charge
#print axioms single_cost
#print axioms one_round
#print axioms joined
#print axioms owners
#print axioms one
#print axioms route_length
#print axioms excess
#print axioms excess_paid
#print axioms risk
#print axioms registered_risk
#print axioms registered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.MemoryTail
end
