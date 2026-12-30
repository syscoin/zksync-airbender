import NativeWorkQuantumConcreteGate
import NativeProgramTrace
import NativeWorkAppDenseCascade

/-!
FF09 d83a84b. An ordered, evaluated compression transcript.

Each row has an absolute index within one absorb, the number of live
words, the full cumulative byte count, the compression address and the
actual states. Only the low counter word occurs in the address. First
is derived metadata. Only last is a compression flag. Equal addresses
are evaluated alike and remain separate occurrences.

The address evaluator uses the pinned ten-round computation. No
table sampling or independence hypothesis occurs here.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteBlocks
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open V33.Pinned (Block chunks forward)
open ReceiptPort (D)
open ConcreteGate (State Reader at32 encode32 decode32 prepare ten emit messageReader)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App

/-! Exact block schedule. All position and length arithmetic here is Nat. -/

def count (xs : Words) : Nat := max 1 ((xs.length + 15) / 16)
def stop (xs : Words) (j : Nat) : Nat := min (16 * (j+1)) xs.length
def width (xs : Words) (j : Nat) : Nat := stop xs j - 16*j
def as32 (w : Word) : UInt32 := w.toNat.toUInt32

def piece (xs : Words) (j : Nat) : Block :=
  ⟨(xs.map as32).toArray.extract (16*j) (stop xs j),4 * stop xs j,j+1 == count xs⟩

theorem schedule (xs : Words) :
    chunks xs = (List.range (count xs)).map (piece xs) := by
  simp only [chunks,List.size_toArray,List.length_map]
  rfl

theorem count_pos (xs : Words) : 0 < count xs := by
  unfold count
  omega

theorem schedule_length (xs : Words) : (chunks xs).length = count xs := by
  rw [schedule,List.length_map,List.length_range]

theorem piece_at (xs : Words) (j : Nat) (hj : j < count xs) :
    (chunks xs)[j]? = some (piece xs j) := by
  rw [schedule,List.getElem?_map,List.getElem?_range hj,Option.map_some]

theorem piece_data (xs : Words) (j : Nat) :
    (piece xs j).data = (((xs.map as32).drop (16*j)).take (width xs j)).toArray := by
  apply Array.toList_inj.mp
  simp [piece,width,List.extract_eq_take_drop]

theorem piece_size (xs : Words) (j : Nat) :
    (piece xs j).data.size = width xs j := by
  have h : width xs j ≤ xs.length - 16*j := by
    unfold width stop
    omega
  rw [piece_data,List.size_toArray,List.length_take,List.length_drop,List.length_map,
    Nat.min_eq_left h]

theorem width_le (xs : Words) (j : Nat) : width xs j ≤ 16 := by
  unfold width stop
  omega

theorem piece_last (xs : Words) (j : Nat) (hj : j < count xs) :
    ((piece xs j).last = true ↔ j+1 = count xs) ∧
    (stop xs j = xs.length ↔ j+1 = count xs) ∧
    16*j + width xs j = stop xs j ∧
    (width xs j = 0 ↔ xs.length = 0) := by
  refine ⟨beq_iff_eq,?_⟩
  unfold count at hj
  unfold width stop count
  omega

theorem interior (xs : Words) (j : Nat) (hj : j+1 < count xs) :
    (piece xs j).data.size = 16 ∧ (piece xs j).count = 64*(j+1) ∧
      (piece xs j).last = false := by
  rw [piece_size]
  have h : (j+1 == count xs) = false := by
    cases e : (j+1 == count xs) with
    | false => rfl
    | true => exact (Nat.ne_of_lt hj (beq_iff_eq.mp e)).elim
  refine ⟨?_,?_,h⟩
  · unfold width stop
    unfold count at hj
    omega
  · change 4 * stop xs j = _
    unfold stop
    unfold count at hj
    omega

/-- Inside a row, the absolute source index is 16*j+i. There is no
read of the next block and no data in any unused lane. -/
theorem piece_read (xs : Words) (j i : Nat) (hi : i < 16) :
    at32 (piece xs j).data i = as32 (xs[16*j+i]?.getD 0) := by
  by_cases live : 16*j+i < xs.length
  · have hl : i < width xs j := by unfold width stop; omega
    rw [at32,piece_data,List.getElem?_toArray,List.getElem?_take_of_lt hl,
      List.getElem?_drop,List.getElem?_map,List.getElem?_eq_getElem live,
      Option.map_some,Option.getD_some,Option.getD_some]
  · have miss : (piece xs j).data.size ≤ i := by
      rw [piece_size]
      unfold width stop
      omega
    rw [at32,Array.getElem?_eq_none miss,List.getElem?_eq_none (Nat.le_of_not_gt live)]
    rfl

/-! Typed compression address. The original length is not reconstructed
from the counter, even after a wrap. -/

def chaining (h : State) : D := fun i => encode32 (at32 h i.val)
def payload (a : State) : BlockStar.Message := fun i => encode32 (at32 a i.val)
def restore (d : D) : State := Array.ofFn fun i => decode32 (d i)

def key (h : State) (b : Block) : Address :=
  (chaining h,payload b.data,encode32 b.count.toUInt32,b.last)

theorem word_roundtrip (w : Word) : encode32 (as32 w) = Statement.encode w := by
  apply Fin.ext
  change w.toNat % 2^32 = w.toNat
  exact Nat.mod_eq_of_lt w.isLt

theorem restore_chaining (h : State) (sz : h.size = 8) :
    restore (chaining h) = h := by
  apply Array.ext
  · rw [restore,Array.size_ofFn,sz]
  intro i _ hi
  simp only [restore,Array.getElem_ofFn,chaining,ConcreteGate.decode_encode,at32,
    Array.getElem?_eq_getElem hi,Option.getD_some]

theorem payload_reader (m : State) (sz : m.size ≤ 16) :
    messageReader (payload m) = at32 m := by
  funext i
  by_cases small : i < 16
  · rw [messageReader,dite_eq_left small]
    exact ConcreteGate.decode_encode (at32 m i)
  · have miss : m.size ≤ i := sz.trans (Nat.le_of_not_gt small)
    rw [messageReader,dite_eq_right small,at32,Array.getElem?_eq_none miss,Option.getD_none]

theorem counter_val (n : Nat) : (encode32 n.toUInt32).val = n % 2^32 := by
  rfl

theorem counter_word (n : Nat) : (encode32 n.toUInt32).val.toUInt32 = n.toUInt32 :=
  ConcreteGate.decode_encode n.toUInt32

theorem prepare_low (h : State) (n : Nat) (last : Bool) :
    prepare h (encode32 n.toUInt32).val last = prepare h n last := by
  unfold prepare
  rw [counter_word]

/-- The compression input and the full pre-feed-forward output are kept
separately from the eight words passed to the next block. -/
structure States where
  cv : State
  input : State
  mixed : State
  output : State

def evaluate (h : State) (r : Reader) (n : Nat) (last : Bool) : States :=
  let a := prepare h n last
  let v := ten r a
  ⟨h,a,v,ConcreteGate.emit h v⟩

def execute (q : Address) : States :=
  evaluate (restore q.1) (messageReader q.2.1) q.2.2.1.val q.2.2.2

def compress (h : State) (b : Block) : States :=
  evaluate h (at32 b.data) b.count b.last

theorem execute_key (h : State) (b : Block) (sz : h.size = 8) (fit : b.data.size ≤ 16) :
    execute (key h b) = compress h b := by
  change evaluate (restore (chaining h)) (messageReader (payload b.data))
    (encode32 b.count.toUInt32).val b.last = _
  rw [restore_chaining h sz,payload_reader b.data fit]
  unfold compress evaluate
  rw [prepare_low]

theorem compress_output (h : State) (b : Block) :
    (compress h b).output = forward h b :=
  (ConcreteGate.compress_factor h b.data b.count b.last).symm

theorem prepare_size (h : State) (n : Nat) (last : Bool) (sz : h.size = 8) :
    (prepare h n last).size = 16 := by
  have iv : Blake.iv.size = 8 := by rfl
  have base : (h ++ Blake.iv).size = 16 := by rw [Array.size_append,sz,iv]
  cases last <;> simp only [prepare,Bool.false_eq_true,↓reduceIte,
    Array.size_setIfInBounds,base]

theorem forward_size (h : State) (b : Block) : (forward h b).size = 8 := by
  rw [forward,ConcreteGate.compress_factor,ConcreteGate.emit,Array.size_ofFn]

theorem execute_sizes (q : Address) :
    (execute q).cv.size = 8 ∧ (execute q).input.size = 16 ∧
    (execute q).mixed.size = 16 ∧ (execute q).output.size = 8 := by
  have sz : (restore q.1).size = 8 := by rw [restore,Array.size_ofFn]
  have a := prepare_size (restore q.1) q.2.2.1.val q.2.2.2 sz
  refine ⟨sz,a,?_,?_⟩
  · exact (ConcreteGate.ten_size (messageReader q.2.1) (prepare (restore q.1) q.2.2.1.val q.2.2.2)).trans a
  · simp only [execute,evaluate,ConcreteGate.emit,Array.size_ofFn]

/-! Ordered execution, retaining every occurrence. -/

structure Entry where
  ordinal : Nat
  used : Nat
  bytes : Nat
  address : Address
  states : States

def Entry.isFirst (e : Entry) : Bool := e.ordinal == 0
def Entry.isLast (e : Entry) : Bool := e.address.2.2.2

def record (j : Nat) (h : State) (b : Block) : Entry :=
  ⟨j,b.data.size,b.count,key h b,compress h b⟩

def walk (j : Nat) (h : State) : List Block → List Entry
  | [] => []
  | b :: bs =>
    let e := record j h b
    e :: walk (j+1) e.states.output bs

def timeline (h : State) (xs : Words) : List Entry := walk 0 h (chunks xs)
def addresses (h : State) (xs : Words) := (timeline h xs).map Entry.address

def finish (h : State) (es : List Entry) : State :=
  es.foldl (fun _ e => e.states.output) h

def replay (h : State) (qs : List Address) : State :=
  qs.foldl (fun _ q => (execute q).output) h

theorem record_out (j : Nat) (h : State) (b : Block) :
    (record j h b).states.output = forward h b := compress_output h b

theorem walk_cons (j : Nat) (h : State) (b : Block) (bs : List Block) :
    walk j h (b::bs) = record j h b :: walk (j+1) (forward h b) bs := by
  simp only [walk,record_out]

theorem walk_length (bs : List Block) (h : State) (j : Nat) :
    (walk j h bs).length = bs.length := by
  induction bs generalizing h j with
  | nil => rfl
  | cons b bs ih => rw [walk_cons,List.length_cons,List.length_cons,ih]

theorem timeline_length (h : State) (xs : Words) :
    (timeline h xs).length = count xs := by
  rw [timeline,walk_length,schedule_length]

theorem addresses_length (h : State) (xs : Words) :
    (addresses h xs).length = count xs := by
  rw [addresses,List.length_map,timeline_length]

/-- The evaluated list gives a witness of the pre-existing pinned trace
relation at an arbitrary initial state. -/
theorem pinned_trace (bs : List Block) (h : State) (j : Nat) :
    V33.Pinned.Trace h bs (finish h (walk j h bs)) := by
  induction bs generalizing h j with
  | nil => exact .done h
  | cons b bs ih =>
    rw [walk_cons]
    change V33.Pinned.Trace h (b::bs)
      (finish (record j h b).states.output (walk (j+1) (forward h b) bs))
    rw [record_out]
    exact .step rfl (ih (forward h b) (j+1))

theorem walk_at (bs : List Block) (h : State) (j i : Nat) :
    (walk j h bs)[i]? =
      (bs[i]?).map (record (j+i) ((bs.take i).foldl forward h)) := by
  induction bs generalizing h j i with
  | nil => simp [walk]
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [walk_cons,List.getElem?_cons_succ,List.getElem?_cons_succ,
        List.take_succ_cons,List.foldl_cons,ih,show j+1+i = j+(i+1) by omega]

def prior (h : State) (xs : Words) (j : Nat) : State :=
  ((chunks xs).take j).foldl forward h

def row (h : State) (xs : Words) (j : Nat) : Entry :=
  record j (prior h xs j) (piece xs j)

theorem timeline_at (h : State) (xs : Words) (j : Nat) (hj : j < count xs) :
    (timeline h xs)[j]? = some (row h xs j) := by
  rw [timeline,walk_at,piece_at xs j hj,Nat.zero_add,Option.map_some,row,prior]

theorem addresses_at (h : State) (xs : Words) (j : Nat) (hj : j < count xs) :
    (addresses h xs)[j]? = some (key (prior h xs j) (piece xs j)) := by
  simp only [addresses,List.getElem?_map,timeline_at h xs j hj,Option.map_some,row,record]

theorem fold_size (bs : List Block) (h : State) (sz : h.size = 8) :
    (bs.foldl forward h).size = 8 := by
  induction bs generalizing h with
  | nil => exact sz
  | cons b bs ih => exact ih _ (forward_size h b)

theorem take_next (bs : List Block) (h : State) (i : Nat) (b : Block) (atI : bs[i]? = some b) :
    (bs.take (i+1)).foldl forward h = forward ((bs.take i).foldl forward h) b := by
  induction bs generalizing i h with
  | nil => simp at atI
  | cons a bs ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at atI
      have eq : a = b := Option.some.inj atI
      subst b
      rfl
    | succ i =>
      rw [List.take_succ_cons,List.foldl_cons,List.take_succ_cons,List.foldl_cons]
      rw [List.getElem?_cons_succ] at atI
      exact ih (h := forward h a) (i := i) atI

theorem row_out (h : State) (xs : Words) (j : Nat) (hj : j < count xs) :
    (row h xs j).states.output = prior h xs (j+1) :=
  (record_out j (prior h xs j) (piece xs j)).trans
    (take_next (chunks xs) h j _ (piece_at xs j hj)).symm

theorem head_row (h : State) (xs : Words) :
    (timeline h xs)[0]? = some (record 0 h (piece xs 0)) ∧
    (row h xs 0).states.cv = h ∧ (row h xs 0).address.1 = chaining h := by
  have z : prior h xs 0 = h := by simp only [prior,List.take_zero,List.foldl_nil]
  rw [timeline_at h xs 0 (count_pos xs),row,z]
  exact ⟨rfl,rfl,rfl⟩

theorem consecutive (h : State) (xs : Words) (j : Nat) (hj : j+1 < count xs) :
    (row h xs (j+1)).states.cv = (row h xs j).states.output ∧
    (row h xs (j+1)).address.1 = chaining (row h xs j).states.output := by
  rw [row_out h xs j (by omega)]
  exact ⟨rfl,rfl⟩

theorem terminal (h : State) (xs : Words) (j : Nat) (endAt : j+1 = count xs) :
    (row h xs j).states.output = finish h (timeline h xs) := by
  have len : (chunks xs).length ≤ j+1 := ((schedule_length xs).trans endAt.symm).le
  rw [row_out h xs j (by omega),prior,List.take_of_length_le len]
  exact (pinned_trace (chunks xs) h 0).replay

/-- First is metadata. Last is exactly the final flag in the address.
The full counter and the truncated word are both exposed here. -/
theorem row_control (h : State) (xs : Words) (j : Nat) (hj : j < count xs) :
    let e := row h xs j
    e.ordinal = j ∧ (e.isFirst = true ↔ j = 0) ∧
    (e.isLast = true ↔ j+1 = count xs) ∧ e.used = width xs j ∧
    e.bytes = 4 * stop xs j ∧ e.address.2.2.1.val = (4 * stop xs j) % 2^32 ∧
    decode32 e.address.2.2.1 = (4 * stop xs j).toUInt32 :=
  ⟨rfl,beq_iff_eq,(piece_last xs j hj).1,piece_size xs j,rfl,
    counter_val (4 * stop xs j),ConcreteGate.decode_encode _⟩

theorem row_lane (h : State) (xs : Words) (j : Nat) (i : Fin 16) :
    (row h xs j).address.2.1 i = Statement.encode (xs[16*j+i.val]?.getD 0) := by
  change encode32 (at32 (piece xs j).data i.val) = _
  rw [piece_read xs j i.val i.isLt,word_roundtrip]

theorem row_padding (h : State) (xs : Words) (j : Nat) (i : Fin 16)
    (pad : (row h xs j).used ≤ i.val) :
    (row h xs j).address.2.1 i = ReceiptPort.zword := by
  change (piece xs j).data.size ≤ i.val at pad
  change encode32 (at32 (piece xs j).data i.val) = _
  rw [at32,Array.getElem?_eq_none pad,Option.getD_none]
  rfl

theorem row_replay (h : State) (xs : Words) (j : Nat) (sz : h.size = 8) :
    execute (row h xs j).address = (row h xs j).states :=
  execute_key (prior h xs j) (piece xs j) (fold_size ((chunks xs).take j) h sz)
    ((piece_size xs j).le.trans (width_le xs j))

theorem member_replay {h : State} {xs : Words} {e : Entry}
    (sz : h.size = 8) (mem : e ∈ timeline h xs) :
    execute e.address = e.states := by
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
  have hj := (List.getElem?_eq_some_iff.mp atJ).choose
  rw [timeline_length] at hj
  rw [timeline_at h xs j hj] at atJ
  rw [← Option.some.inj atJ]
  exact row_replay h xs j sz

/-- The same address can occur at different positions or in different calls. -/
theorem equal_address {h g : State} {xs ys : Words} {a b : Entry}
    (hs : h.size = 8) (gs : g.size = 8)
    (ha : a ∈ timeline h xs) (hb : b ∈ timeline g ys) (eq : a.address = b.address) :
    a.states = b.states :=
  (member_replay hs ha).symm.trans ((congrArg execute eq).trans (member_replay gs hb))

theorem ordered_replay (h : State) (xs : Words) (sz : h.size = 8) :
    (addresses h xs).map execute = (timeline h xs).map Entry.states := by
  rw [addresses,List.map_map]
  exact List.map_congr_left (fun _ mem => member_replay sz mem)

theorem replay_end (h : State) (xs : Words) (sz : h.size = 8) :
    replay h (addresses h xs) = finish h (timeline h xs) := by
  have eq := congrArg (fun vs : List States => vs.foldl (fun _ v => v.output) h)
    (ordered_replay h xs sz)
  simp only [List.foldl_map] at eq
  exact eq

/-- Even a prefix ending strictly before the final block recovers its
exact chaining state. Taking a longer prefix leaves the result unchanged. -/
theorem finish_prefix (bs : List Block) (h : State) (j n : Nat) :
    finish h ((walk j h bs).take n) = (bs.take n).foldl forward h := by
  induction bs generalizing h j n with
  | nil => simp [walk,finish]
  | cons b bs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [walk_cons,List.take_succ_cons,List.take_succ_cons,List.foldl_cons]
      change finish (record j h b).states.output
        ((walk (j+1) (forward h b) bs).take n) = _
      rw [record_out]
      exact ih (forward h b) (j+1) n

theorem replay_prefix (h : State) (xs : Words) (sz : h.size = 8) (n : Nat) :
    replay h ((addresses h xs).take n) = prior h xs n := by
  have eq : ((addresses h xs).take n).map execute = ((timeline h xs).take n).map Entry.states := by
    rw [List.map_take,List.map_take,ordered_replay h xs sz]
  have folded := congrArg (fun vs : List States => vs.foldl (fun _ v => v.output) h) eq
  simp only [List.foldl_map] at folded
  exact folded.trans (finish_prefix (chunks xs) h 0 n)

/-! Boundary cases. Empty input still performs a full compression.
An exact positive multiple ends on its last data block. -/

theorem empty (h : State) :
    timeline h [] = [record 0 h ⟨#[],0,true⟩] ∧
    (row h [] 0).isFirst = true ∧ (row h [] 0).isLast = true ∧
    (row h [] 0).used = 0 ∧ (row h [] 0).bytes = 0 ∧
    (∀ i, (row h [] 0).address.2.1 i = ReceiptPort.zword) := by
  have one : chunks [] = [⟨#[],0,true⟩] := by rfl
  refine ⟨?_,rfl,rfl,rfl,rfl,?_⟩
  · rw [timeline,one,walk_cons]
    rfl
  · intro i
    exact row_padding h [] 0 i (Nat.zero_le _)

theorem exact_multiple (h : State) (xs : Words) (k : Nat)
    (len : xs.length = 16*(k+1)) :
    (timeline h xs).length = k+1 ∧ (timeline h xs)[k+1]? = none ∧
    (timeline h xs)[k]? = some (row h xs k) ∧
    (row h xs k).used = 16 ∧ (row h xs k).bytes = 64*(k+1) ∧
    (row h xs k).isLast = true ∧
    (row h xs k).states.output = finish h (timeline h xs) := by
  have n : count xs = k+1 := by unfold count; omega
  have bound : k < count xs := by omega
  have total := (timeline_length h xs).trans n
  refine ⟨total,List.getElem?_eq_none total.le,timeline_at h xs k bound,
    ?_,?_,((piece_last xs k bound).1.mpr n.symm),terminal h xs k n.symm⟩
  · change (piece xs k).data.size = 16
    rw [piece_size]
    unfold width stop
    omega
  · change 4 * stop xs k = _
    unfold stop
    omega

theorem partial_last (h : State) (xs : Words) (k r : Nat)
    (len : xs.length = 16*k+r) (pos : 0 < r) (small : r < 16) :
    (timeline h xs).length = k+1 ∧
    (timeline h xs)[k]? = some (row h xs k) ∧
    (row h xs k).used = r ∧ (row h xs k).bytes = 4*xs.length ∧
    (row h xs k).isLast = true ∧
    (row h xs k).states.output = finish h (timeline h xs) := by
  have n : count xs = k+1 := by unfold count; omega
  have bound : k < count xs := by omega
  refine ⟨(timeline_length h xs).trans n,timeline_at h xs k bound,
    ?_,?_,((piece_last xs k bound).1.mpr n.symm),terminal h xs k n.symm⟩
  · change (piece xs k).data.size = r
    rw [piece_size]
    unfold width stop
    omega
  · change 4 * stop xs k = _
    unfold stop
    omega

/-! Full Seed equality. The seeded API reads exactly the eight Seed.get
lanes, including its specified default for a short backing array. -/

def seedState (s : Seed) : State := Array.ofFn fun i => (s i).toNat.toUInt32
def asSeed (h : State) : Seed := ⟨h.map UInt32.toBitVec⟩

theorem seed_size (s : Seed) : (seedState s).size = 8 := by
  rw [seedState,Array.size_ofFn]

theorem seed_cv (s : Seed) : chaining (seedState s) = Statement.digest s := by
  funext i
  simp only [chaining,seedState,at32,Array.getElem?_ofFn,dite_eq_left i.isLt,
    Option.getD_some]
  exact word_roundtrip (s i)

theorem initial_size : WorkQuantum.initial.size = 8 := by rfl

def ordinaryLog (xs : Words) := timeline WorkQuantum.initial xs
def seededLog (s : Seed) (xs : Words) := timeline (seedState s) xs
def ordinary (xs : Words) := asSeed (finish WorkQuantum.initial (ordinaryLog xs))
def seeded (s : Seed) (xs : Words) := asSeed (finish (seedState s) (seededLog s xs))

theorem starts (s : Seed) (xs : Words) :
    ((ordinaryLog xs).map Entry.address)[0]? =
      some (WorkQuantum.seed,payload (piece xs 0).data,
        encode32 (piece xs 0).count.toUInt32,(piece xs 0).last) ∧
    ((seededLog s xs).map Entry.address)[0]? =
      some (Statement.digest s,payload (piece xs 0).data,
        encode32 (piece xs 0).count.toUInt32,(piece xs 0).last) := by
  constructor
  · rw [ordinaryLog,List.getElem?_map,(head_row WorkQuantum.initial xs).1,Option.map_some]
    rfl
  · rw [seededLog,List.getElem?_map,(head_row (seedState s) xs).1,Option.map_some]
    rw [← seed_cv]
    rfl

theorem absorb_fold (h : State) (xs : Words) :
    Blake.absorb h xs = asSeed ((chunks xs).foldl forward h) := by
  simp only [Blake.absorb,chunks,asSeed,forward,List.foldl_map,
    Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size,Nat.div_one,Nat.add_sub_cancel,List.range_eq_range']
  rfl

theorem evaluated (h : State) (xs : Words) :
    asSeed (finish h (timeline h xs)) = Blake.absorb h xs := by
  rw [absorb_fold]
  exact congrArg asSeed (pinned_trace (chunks xs) h 0).replay.symm

theorem replay_absorb (h : State) (xs : Words) (sz : h.size = 8) :
    asSeed (replay h (addresses h xs)) = Blake.absorb h xs := by
  rw [replay_end h xs sz,evaluated]

theorem ordinary_eq (xs : Words) : ordinary xs = Blake.hashes.hash xs :=
  evaluated WorkQuantum.initial xs

theorem seeded_eq (s : Seed) (xs : Words) : seeded s xs = Blake.hashes.chain s xs :=
  evaluated (seedState s) xs

theorem ordinary_replay (xs : Words) :
    asSeed (replay WorkQuantum.initial ((ordinaryLog xs).map Entry.address)) =
      Blake.hashes.hash xs :=
  replay_absorb WorkQuantum.initial xs initial_size

theorem seeded_replay (s : Seed) (xs : Words) :
    asSeed (replay (seedState s) ((seededLog s xs).map Entry.address)) =
      Blake.hashes.chain s xs :=
  replay_absorb (seedState s) xs (seed_size s)

theorem ordinary_size (xs : Words) : (ordinary xs).words.size = 8 := by
  rw [ordinary_eq]
  exact DenseCascade.ordinary_size xs

theorem seeded_size (s : Seed) (xs : Words) : (seeded s xs).words.size = 8 := by
  rw [seeded_eq]
  change (Blake.absorb (seedState s) xs).words.size = 8
  rw [absorb_fold]
  change (((chunks xs).foldl forward (seedState s)).map UInt32.toBitVec).size = 8
  rw [Array.size_map]
  exact fold_size (chunks xs) (seedState s) (seed_size s)

def transcript : Hashes := ⟨ordinary,seeded⟩

theorem transcript_eq : transcript = Blake.hashes := by
  have a : ordinary = Blake.hashes.hash := funext ordinary_eq
  have b : seeded = Blake.hashes.chain := funext fun s => funext (seeded_eq s)
  rw [transcript,a,b]

/-! Compatibility with the bounded one-block encoding. -/

def workWords (k : Work) : Words :=
  (NativeSampler.DrawLayout.Paired.unpack k).map Statement.asWord

theorem work_count (k : Work) : count (workWords k) = 1 := by
  have le := WorkQuantum.size k
  rw [count,workWords,List.length_map]
  omega

theorem work_payload (k : Work) : payload (piece (workWords k) 0).data = (addr k).2.1 := by
  funext i
  change encode32 (at32 (piece (workWords k) 0).data i.val) =
    (NativeSampler.DrawLayout.Paired.unpack k)[i.val]?.getD ReceiptPort.zword
  rw [piece_read _ 0 i.val i.isLt,Nat.mul_zero,Nat.zero_add,word_roundtrip,
    workWords,List.getElem?_map]
  cases (NativeSampler.DrawLayout.Paired.unpack k)[i.val]? <;> rfl

theorem work_key (k : Work) :
    key WorkQuantum.initial (piece (workWords k) 0) = addr k := by
  refine Prod.ext rfl (Prod.ext (work_payload k) (Prod.ext ?_ ?_))
  · apply Fin.ext
    change (encode32 (4 * stop (workWords k) 0).toUInt32).val =
      4 * (NativeSampler.DrawLayout.Paired.unpack k).length
    have le := WorkQuantum.size k
    have sm : (NativeSampler.DrawLayout.Paired.unpack k).length ≤ 16 * (0+1) := by omega
    rw [counter_val,stop,workWords,List.length_map,Nat.min_eq_right sm]
    exact Nat.mod_eq_of_lt (by omega)
  · change (0+1 == count (workWords k)) = true
    exact beq_iff_eq.mpr (work_count k).symm

theorem work_addresses (k : Work) :
    addresses WorkQuantum.initial (workWords k) = [addr k] := by
  rw [addresses,timeline,schedule,work_count]
  change [key WorkQuantum.initial (piece (workWords k) 0)] = [addr k]
  rw [work_key]

theorem work_response (k : Work) :
    ConcreteGate.digestOf (execute (addr k)).output = pin 0 Statement.hash k := by
  have h := ordinary_replay (workWords k)
  change asSeed (replay WorkQuantum.initial (addresses WorkQuantum.initial (workWords k))) =
    Blake.hashes.hash (workWords k) at h
  rw [work_addresses] at h
  exact congrArg Statement.digest h

/-! Replace the seeded computation in the caller. The ordinary
continuation still uses H. Internal compression records never become
additional journal observations. -/
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open DenseAbsorbs (Frame Op Step)

def operationLog (s : Frame) (k : Op) : List Entry :=
  seededLog s.seed (s.tape.take k.size)

theorem operation_length (s : Frame) (k : Op) :
    (operationLog s k).length = max 1 ((min k.size s.tape.length + 15) / 16) := by
  rw [operationLog,seededLog,timeline_length,count,List.length_take]

def operationSeed (s : Frame) (k : Op) : Seed :=
  asSeed (replay (seedState s.seed) ((operationLog s k).map Entry.address))

theorem operation_seed (s : Frame) (k : Op) :
    operationSeed s k = Blake.hashes.chain s.seed (s.tape.take k.size) :=
  seeded_replay s.seed (s.tape.take k.size)

def absorb (s : Frame) (k : Op) : DenseJournal.Call Step :=
  let xs := s.tape.take k.size
  let a := GkrDigestSteps.commit s.prior (s.seed.get,xs)
  let d := operationSeed s k
  let act := if k.blocks = 0 then a ++ GkrDigestSteps.digest s.prior d.get else a
  DenseJournal.nextCall (DenseCascade.draw d k.blocks) fun z =>
    DenseJournal.fixed ⟨⟨z.2,s.tape.drop k.size,s.prior+k.blocks⟩,
      VerifierReads.raw k.blocks z.1,act⟩

/-- Equality of calls includes the ordered journal on every ordinary
continuation oracle, also when zero draw blocks were requested. -/
theorem absorb_eq (s : Frame) (k : Op) : absorb s k = DenseCascade.absorb s k := by
  simp only [absorb,operation_seed,DenseCascade.absorb]

theorem checked (e : Nat) (s : Frame) (k : Op) : DenseJournal.Checked e (absorb s k) := by
  rw [absorb_eq]
  exact DenseCascade.seeded e s k

theorem operation_value (s : Frame) (k : Op) (H : DenseDispatch.Oracle) :
    (absorb s k H).value = DenseAbsorbs.generate (DenseCascade.hashes H) s k ∧
    (absorb s k H).log.length = k.blocks - 1 := by
  rw [absorb_eq]
  exact DenseCascade.seeded_value s k H

def program (s : Frame) : List Op → DenseJournal.Call Step
  | [] => DenseJournal.fixed ⟨s,[],[]⟩
  | k::ks => DenseJournal.nextCall (absorb s k) fun a =>
    DenseJournal.nextCall (program a.result ks) fun b =>
      DenseJournal.fixed ⟨b.result,a.reads ++ b.reads,a.actions ++ b.actions⟩

theorem program_eq (s : Frame) (ks : List Op) :
    program s ks = DenseCascade.program s ks := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [program,DenseCascade.program,absorb_eq,ih]

theorem concrete_program (s : Frame) (ks : List Op) :
    (program s ks DenseDispatch.concrete).value = DenseAbsorbs.run transcript s ks ∧
    (program s ks DenseDispatch.concrete).log.length =
      (ks.map fun k => k.blocks-1).sum := by
  have h := DenseCascade.link s ks DenseDispatch.concrete
  rw [DenseCascade.honest] at h
  rw [program_eq,transcript_eq]
  exact h

theorem concrete_plan (s : Frame) :
    let r := program s DenseAbsorbs.plan DenseDispatch.concrete
    r.value = DenseAbsorbs.run Blake.hashes s DenseAbsorbs.plan ∧
    r.log.length = 23 ∧ r.value.result.prior = s.prior + 47 := by
  simpa only [program_eq,DenseCascade.honest] using
    DenseCascade.transcript s DenseDispatch.concrete

#print axioms count
#print axioms stop
#print axioms width
#print axioms as32
#print axioms piece
#print axioms schedule
#print axioms count_pos
#print axioms schedule_length
#print axioms piece_at
#print axioms piece_data
#print axioms piece_size
#print axioms width_le
#print axioms piece_last
#print axioms interior
#print axioms piece_read
#print axioms chaining
#print axioms payload
#print axioms restore
#print axioms key
#print axioms word_roundtrip
#print axioms restore_chaining
#print axioms payload_reader
#print axioms counter_val
#print axioms counter_word
#print axioms prepare_low
#print axioms evaluate
#print axioms execute
#print axioms compress
#print axioms execute_key
#print axioms compress_output
#print axioms prepare_size
#print axioms forward_size
#print axioms execute_sizes
#print axioms Entry.isFirst
#print axioms Entry.isLast
#print axioms record
#print axioms walk
#print axioms timeline
#print axioms addresses
#print axioms finish
#print axioms replay
#print axioms record_out
#print axioms walk_cons
#print axioms walk_length
#print axioms timeline_length
#print axioms addresses_length
#print axioms pinned_trace
#print axioms walk_at
#print axioms prior
#print axioms row
#print axioms timeline_at
#print axioms addresses_at
#print axioms fold_size
#print axioms take_next
#print axioms row_out
#print axioms head_row
#print axioms consecutive
#print axioms terminal
#print axioms row_control
#print axioms row_lane
#print axioms row_padding
#print axioms row_replay
#print axioms member_replay
#print axioms equal_address
#print axioms ordered_replay
#print axioms replay_end
#print axioms finish_prefix
#print axioms replay_prefix
#print axioms empty
#print axioms exact_multiple
#print axioms partial_last
#print axioms seedState
#print axioms asSeed
#print axioms seed_size
#print axioms seed_cv
#print axioms initial_size
#print axioms ordinaryLog
#print axioms seededLog
#print axioms ordinary
#print axioms seeded
#print axioms starts
#print axioms absorb_fold
#print axioms evaluated
#print axioms replay_absorb
#print axioms ordinary_eq
#print axioms seeded_eq
#print axioms ordinary_replay
#print axioms seeded_replay
#print axioms ordinary_size
#print axioms seeded_size
#print axioms transcript
#print axioms transcript_eq
#print axioms workWords
#print axioms work_count
#print axioms work_payload
#print axioms work_key
#print axioms work_addresses
#print axioms work_response
#print axioms operationLog
#print axioms operation_length
#print axioms operationSeed
#print axioms operation_seed
#print axioms absorb
#print axioms absorb_eq
#print axioms checked
#print axioms operation_value
#print axioms program
#print axioms program_eq
#print axioms concrete_program
#print axioms concrete_plan

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteBlocks
