import NativeWorkAppCells

/-!
Registered Unrolled CPU memory inputs. Each selector is read from the same
column coordinates as the other field elements. The expected used length
comes separately from the pre-padding memory job. These are checks on data
from an isolated replay. They do not authenticate the producer or the files.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Masks
open NC4.Sidecar (Word Words)
open ChunkEvidence (word)
open Cells (Slot)
open MemoryCells (every)

def selector : Slot → Nat := ![17,17,21,17,20,20,4294967295,222,69,72,63]

theorem geometry : ∀ i : Slot, Cells.rows i % 4096 = 0 ∧
    (i ≠ 6 → selector i < Witness.width i) ∧
    arity (App.layout i).kind 3 = (Positions.factors (App.layout i).kind).2 := by
  decide +kernel

private theorem each (f : Nat → Bool) (n : Nat) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every]
    cases h : f n with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact iff_of_false id fun a => by simpa [h] using a n (Nat.lt_succ_self _)
    | true =>
      rw [ite_eq_left rfl,ih]
      exact ⟨fun a i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
        (a i) (fun e => e.symm ▸ h),fun a i hi => a i (Nat.lt_succ_of_lt hi)⟩

inductive Stripe
  | fill (x : Word)
  | literal (data : Array Word)

def Stripe.get (s : Stripe) (i : Nat) : Word :=
  match s with
  | .fill x => x
  | .literal a => a[i]?.getD 0

def Stripe.valid : Stripe → Bool
  | .fill x => decide (x.toNat < 2013265921)
  | .literal a => a.size == 4096 && a.all (fun x => decide (x.toNat < 2013265921)) &&
      a.any (fun x => x != a[0]?.getD 0)

def one : Word := 268435454

theorem montgomery : one.toNat = (MemoryCells.num 1).val := by decide +kernel

def Stripe.mask (s : Stripe) (base n : Nat) : Bool :=
  match s with
  | .fill x => decide ((x = one ∧ base + 4096 ≤ n) ∨ (x = 0 ∧ n ≤ base))
  | .literal a => every (fun j => a[j]?.getD 0 == if base+j < n then one else 0) 4096

theorem Stripe.exact {s : Stripe} {b n : Nat} (h : s.mask b n = true)
    (j : Nat) (lt : j < 4096) : s.get j = if b+j < n then one else 0 := by
  cases s with
  | fill x =>
    simp only [mask,decide_eq_true_eq] at h
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega)]; rfl
  | literal a =>
    simp only [mask,each,beq_iff_eq] at h
    exact h j lt

structure Job where
  header : Words
  used : Nat
  cols : Array (Array Stripe)

def header (ws tops : Words) (i : Slot) (n : Nat) : Words :=
  [0x31433946,0x50607080,0x10203040] ++ Witness.header i ++
  [word (selector i),word n] ++ Witness.flat ws i ++ if i = 6 then tops else []

def Job.col (a : Job) (c : Nat) := a.cols[c]?.getD #[]
def Job.chunk (a : Job) (c b : Nat) := (a.col c)[b]?.getD (.fill 0)
def Job.read (a : Job) (c r : Nat) := (a.chunk c (r / 4096)).get (r % 4096)

def Job.shape (a : Job) (ws tops : Words) (i : Slot) : Bool :=
  decide (a.used ≤ Cells.rows i ∧ (i = 6 → a.used = 0) ∧
    a.header = Masks.header ws tops i a.used ∧ a.cols.size = Witness.width i) &&
  every (fun c => (a.col c).size == Cells.rows i / 4096 &&
     (if c = selector i then every (fun b => (a.chunk c b).mask (4096*b) a.used)
       (Cells.rows i / 4096) else true)) (Witness.width i)

def Job.check (a : Job) (ws tops : Words) (i : Slot) : Bool :=
  a.shape ws tops i && a.cols.all (fun xs => xs.all Stripe.valid)

def Job.enabled (a : Job) (i : Slot) (r : Nat) :=
  if i = 6 then false else a.read (selector i) r == one

variable {a : Job} {ws tops : Words} {i : Slot}

theorem metadata (h : a.check ws tops i = true) :
    a.used ≤ Cells.rows i ∧ (i = 6 → a.used = 0) ∧
    a.header = Masks.header ws tops i a.used ∧ a.cols.size = Witness.width i := by
  simp only [Job.check,Job.shape,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem executed (h : a.check ws tops i = true) (r : Fin (Cells.rows i)) :
    a.enabled i r.val = true ↔ r.val < a.used := by
  by_cases e : i = 6
  · rw [Job.enabled,ite_eq_left e,(metadata h).2.1 e]; simp
  simp only [Job.check,Job.shape,Bool.and_eq_true,each,beq_iff_eq] at h
  have mask := (h.1.2 (selector i) ((geometry i).2.1 e)).2
  rw [ite_eq_left rfl,each] at mask
  have div := (geometry i).1
  have localMask := Stripe.exact (mask (r.val / 4096) (by omega))
    (r.val % 4096) (by omega)
  rw [Nat.div_add_mod] at localMask
  rw [Job.enabled,ite_eq_right e,Job.read,localMask,beq_iff_eq]
  have nz : (0 : Word) ≠ one := by decide +kernel
  split
  · next h => exact iff_of_true rfl h
  · next h => exact iff_of_false nz h

theorem Stripe.canonical {s : Stripe} (h : s.valid = true) (j : Nat) (lt : j < 4096) :
    (s.get j).toNat < 2013265921 := by
  cases s with
  | fill x => exact of_decide_eq_true h
  | literal a =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true,decide_eq_true_eq] at h
    have k : j < a.size := by rw [h.1.1]; exact lt
    rw [get,Array.getElem?_eq_getElem k,Option.getD_some]
    exact h.1.2 j k

/-- On every physical coordinate, both array lookups succeed. In
particular, silent defaults in the total reader cannot replace padding. -/
theorem source (h : a.check ws tops i = true)
    (c : Fin (Witness.width i)) (r : Fin (Cells.rows i)) :
    ∃ col s, a.cols[c.val]? = some col ∧ col[r.val/4096]? = some s ∧
      a.read c.val r.val = s.get (r.val%4096) ∧ (a.read c.val r.val).toNat < 2013265921 := by
  have lt : c.val < a.cols.size := by rw [(metadata h).2.2.2]; exact c.isLt
  simp only [Job.check,Job.shape,Bool.and_eq_true,each,beq_iff_eq,Array.all_eq_true] at h
  have n := (h.1.2 c.val c.isLt).1
  rw [Job.col,Array.getElem?_eq_getElem lt,Option.getD_some] at n
  have k : r.val / 4096 < a.cols[c.val].size := by
    rw [n]
    have := (geometry i).1
    omega
  refine ⟨_,_,Array.getElem?_eq_getElem lt,Array.getElem?_eq_getElem k,?_⟩
  rw [Job.read,Job.chunk,Job.col,Array.getElem?_eq_getElem lt,Option.getD_some,
    Array.getElem?_eq_getElem k,Option.getD_some]
  exact ⟨rfl,Stripe.canonical (h.2 c.val lt _ k) _ (by omega)⟩

abbrev Jobs := Slot → Job
def columns (d : Jobs) : Cells.Columns := fun i p => (d i).read p.1.val p.2.val
def physical (d : Jobs) (i : Slot) (r : Fin (Cells.rows i)) : MemoryCells.Flat :=
  Array.ofFn fun c : Fin (Witness.width i) => columns d i (c,r)

open MemoryCells (num raw)
open Blocks.Concrete.RegisterTrace (observed)

/-- The standalone layout starts at physical column zero. It has no
ordinary leaf. Even an untouched zero-valued location occupies its index. -/
def window (d : Jobs) (tops : Words) (k x : Nat) : LayoutRead.Entry :=
  let lo := num (4*x % 65536)
  let hi := num (x / 16384 + ((tops[k]?.getD 0) <<< 10).toNat)
  let f := fun j => raw ((d 6).read (4*k+j) x).toNat
  (⟨num 1,lo,hi,f 2,f 3,f 0,f 1⟩,⟨num 1,lo,hi,num 0,num 0,num 0,num 0⟩)

abbrev Values := Slot → MemoryCells.Flat → Nat → LayoutRead.Entry

/-- Vary the ordinary leaf decoder without varying the position domain.
The PC or virtual port is at the final leaf, after all physical accesses. -/
noncomputable def table (d : Jobs) (tops : Words) (f : Values) : Emission.Table App.layout where
  machineRAM _ := 3
  cycle i r := ⟨(d i).enabled i r.val,
    fun j => LayoutRead.decode (f i (physical d i r) j.val),
    fun _ => LayoutRead.decode (f i (physical d i r) (arity (App.layout i).kind 3 - 1))⟩
  word _ w x := LayoutRead.decode (window d tops w.val x.val)
  reg j := LayoutRead.decode (MemoryCells.reg observed j.val)
  pc := LayoutRead.decode (MemoryCells.pc observed)

variable (d : Jobs) (f : Values)

theorem at_lane (tops : Words) (i : Slot) (r : Fin (Cells.rows i))
    (j : Fin (arity (App.layout i).kind 3)) :
    ((table d tops f).cycle i r).atLane j =
      LayoutRead.decode (f i (physical d i r) j.val) := by
  have lane {n : Nat} (on : Bool) (g : Nat → Emission.Pair) (l : Fin n) :
      (Cycle.mk (width := n) on (fun k => g k.val) (fun _ => g (n-1))).atLane l =
        g l.val := by
    rw [Cycle.atLane]
    split
    · rfl
    · have eq : l.val = n - 1 := by omega
      rw [eq]
  exact lane ((d i).enabled i r.val)
    (fun l => LayoutRead.decode (f i (physical d i r) l)) j

theorem windows : ∀ i : Slot, Positions.windows (App.layout i) = if i = 6 then 8 else 0 := by
  decide +kernel

def TopOK (tops : Words) := tops.length == 8 && tops.all (fun x => decide (x.toNat < 32))

theorem address (h : TopOK tops = true) (k : Fin 8) (x : Fin (2^24)) :
    let t := tops[k.val]?.getD 0
    let hi := x.val / 16384 + (t <<< 10).toNat
    hi < 65536 ∧ 4*x.val % 65536 + 65536*hi = 4*x.val + 2^26*t.toNat := by
  simp only [TopOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  have lt : k.val < tops.length := h.1.symm ▸ k.isLt
  refine (MemoryCells.address_exact x (tops[k.val]?.getD 0) ?_).2
  rw [MemoryCells.window_layout.2.2.2.2.2,List.getElem?_eq_getElem lt,Option.getD_some]
  exact h.2 _ (List.getElem_mem lt)

def topAt (tops : Words) (k : Fin 8) := tops[k.val]?.getD 0

def distinct (tops : Words) : Bool :=
  (List.finRange 8).all fun k => (List.finRange 8).all fun l =>
    decide (topAt tops k = topAt tops l → k = l)

def offset (tops : Words) (k : Fin 8) (x : Fin (2^24)) :=
  4*x.val % 65536 + 65536*(x.val / 16384 + (topAt tops k <<< 10).toNat)

/-- This uses the eight actual top words. An address is counted even
when both the timestamp and the value at the address are zero. -/
theorem unique_address (h : TopOK tops = true) (keys : distinct tops = true) :
    Function.Injective (fun p : Fin 8 × Fin (2^24) => offset tops p.1 p.2) := by
  simp only [distinct,List.all_eq_true,decide_eq_true_eq] at keys
  rintro ⟨k,x⟩ ⟨l,y⟩ eq
  change offset tops k x = offset tops l y at eq
  have bound (k : Fin 8) (x : Fin (2^24)) :
      offset tops k x = 4*x.val + 2^26*(topAt tops k).toNat := (address h k x).2
  rw [bound,bound] at eq
  have a : (topAt tops k).toNat = (topAt tops l).toNat := by omega
  have b := keys k (List.mem_finRange _) l (List.mem_finRange _) (BitVec.eq_of_toNat_eq a)
  exact Prod.ext b (Fin.ext (by dsimp; omega))

theorem window_entry (tops : Words) (k : Fin 8) (x : Fin (2^24)) :
    (table d tops f).leaf (.inl (.inr ⟨6,k,x⟩)) =
      LayoutRead.decode (window d tops k.val x.val) ∧
    4*k.val+3 < Witness.width 6 := by
  refine ⟨rfl,?_⟩
  change 4*k.val+3 < 32
  omega

def Checked (ws tops : Words) := ∀ i, (d i).check ws tops i = true

variable (h : Checked d ws tops)
include h

def activeEquiv (h : Checked d ws tops) (i : Slot) :
    (table d tops f).Active i ≃ Fin (d i).used where
  toFun p := ⟨p.1.val,(executed (h i) p.1).mp p.2⟩
  invFun j :=
    ⟨⟨j.val,lt_of_lt_of_le j.isLt (metadata (h i)).1⟩,(executed (h i) _).mpr j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def count (n : Slot → Nat) : Nat :=
  (∑ i, (n i * (Positions.factors (App.layout i).kind).2 +
    Positions.windows (App.layout i) * 2^24)) + 33

theorem side_count {α : Type} (pick : Emission.Pair → α) :
    ((table d tops f).side pick).card = count (fun i => (d i).used) := by
  rw [Table.side_card,count]
  refine congrArg (· + 33) (Finset.sum_congr rfl fun i _ => ?_)
  change Fintype.card ((table d tops f).Active i) * arity (App.layout i).kind 3 + _ = _
  rw [Fintype.card_congr (activeEquiv d f h i),Fintype.card_fin,(geometry i).2.2]

theorem projections :
    let t := trace11 (table d tops f)
    let n := count (fun i => (d i).used)
    t.reads.card = n ∧ t.writes.card = n ∧ rows t = n := by
  have eq := Rows.decodes (table d tops f) (by decide)
  change (trace11 (table d tops f)).reads = _ ∧ (trace11 (table d tops f)).writes = _ at eq
  dsimp only
  rw [rows,eq.1,eq.2,side_count d f h,side_count d f h,max_self]
  exact ⟨rfl,rfl,rfl⟩

omit h in
theorem mask_domain (n : Slot → Nat) :
    count n = 134217761 + 4*(n 0 + n 1 + n 2 + n 3 + n 4 + n 5) + 44*n 7 +
      17*n 8 + 15*n 9 + 13*n 10 := by
  simp only [count,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change n 0 * 4 + 0 + (n 1 * 4 + 0 + (n 2 * 4 + 0 + (n 3 * 4 + 0 +
    (n 4 * 4 + 0 + (n 5 * 4 + 0 + (n 6 * 0 + 134217728 + (n 7 * 44 + 0 +
    (n 8 * 17 + 0 + (n 9 * 15 + 0 + (n 10 * 13 + 0 + 0)))))))))) + 33 = _
  omega

/-- Counts from the unpadded trace arguments of the registered run.
The standalone sentinel zero has no effect on its eight dense windows. -/
def lengths : Slot → Nat := ![110064,49146,60795,346,448431,8349,0,4090,2040,2057,2040]

omit h in
theorem total : count lengths = 137198300 := by
  rw [mask_domain]
  decide +kernel

def checkSlot (ws tops : Words) (i : Slot) (j : Job) :=
  j.check ws tops i && j.used == lengths i

def capture (ws tops : Words) (d : Jobs) :=
  TopOK tops && distinct tops && (List.finRange 11).all (fun i => checkSlot ws tops i (d i))

omit h in
theorem fixture (ok : capture ws tops d = true) :
    let t := trace11 (table d tops f)
    t.reads.card = 137198300 ∧ t.writes.card = 137198300 ∧ rows t = 137198300 ∧
    Function.Injective (fun p : Fin 8 × Fin (2^24) => offset tops p.1 p.2) ∧
    (∀ i (r : Fin (Cells.rows i)), ((table d tops f).cycle i r).execute = true ↔
      r.val < lengths i) := by
  simp only [capture,checkSlot,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  have pass : Checked d ws tops := fun i => (ok.2 i (List.mem_finRange _)).1
  have used : (fun i => (d i).used) = lengths :=
    funext fun i => (ok.2 i (List.mem_finRange _)).2
  have eq := projections d f pass
  dsimp only at eq
  rw [used,total] at eq
  refine ⟨eq.1,eq.2.1,eq.2.2,unique_address ok.1.1 ok.1.2,fun i r => ?_⟩
  rw [← used]
  exact executed (pass i) r

open RetainedEpilogue.Unified
open CPU.Bridge.Sequence.Observed (Observation)
open CPU.Bridge.Worker.RecordedRun (scheduler)
open CPU.Bridge.Worker.Events (plan)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

omit h in
/-- Bind the position count to the worker replay for these commitments.
Simulation uses the extracted turn list held fixed across all tables. -/
theorem registered {K : Type} (b : Blocks.Concrete.Scenario Blocks.Request K)
    {owner out : Words} {v : View} {r : Run} {st ev : List NC4.Sparse.Byte}
    {obs : List Observation} (ok : Witness.check owner ws = true)
    (dec : App.decode owner = some v) (work : replay (seed v) r st ev out obs = true)
    (data : capture ws v.tops d = true) :
    let s := Blake.hashes.hash (Witness.fresh (Witness.flat ws) v.tops)
    let t := table d v.tops f
    rows (trace11 t) = 137198300 ∧
    out = Statement.challenges (Statement.workSeed s r.lo r.hi) ∧
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      CPU.Bridge.Sequence.Observed.scan 0 0 1 [] os = some xs ∧
      history s r xs = Blocks.Concrete.fixed (application (forTable b t) s xs) ∧
      ∀ g, CPU.Bridge.Simulates (application (forTable b t) s xs)
        CPU.workers g (plan (config s) (scheduler xs)) := by
  obtain ⟨os,xs,observations,sc,_,fixed,_,draw,all⟩ :=
    Witness.caller b (table d v.tops f) ok dec work
  exact ⟨(fixture d f data).2.2.1,draw,os,xs,observations,sc,fixed,all⟩

#print axioms registered
#print axioms fixture
#print axioms total
#print axioms mask_domain
#print axioms projections
#print axioms side_count
#print axioms activeEquiv
#print axioms window_entry
#print axioms unique_address
#print axioms address
#print axioms windows
#print axioms at_lane
#print axioms source
#print axioms Stripe.canonical
#print axioms executed
#print axioms metadata
#print axioms Stripe.exact
#print axioms montgomery
#print axioms geometry
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Masks
