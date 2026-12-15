import SHA4Selected

/-!
One compression call of dev-shrincs on the RISC-V guest fe795895, with
Airbender e39610a6 word-RAM semantics for the decoded 0x7d2 operation.
The RAM model indexes whole words by byte address. No instruction decoder.
-/
namespace SHA4.Caller

open Selected
open Syscoin.SHA256Group4.E39610A6

abbrev Block := Fin 64 → B

/-- The guest parses each group of four block bytes as one big-endian word. -/
def parse (raw : Block) (i : Fin 16) : W :=
  raw ⟨4*i.val, by omega⟩ ++ raw ⟨4*i.val + 1, by omega⟩ ++
  raw ⟨4*i.val + 2, by omega⟩ ++ raw ⟨4*i.val + 3, by omega⟩

theorem parse_byte (raw : Block) (i : Fin 16) (j : Fin 4) :
    byte (parse raw i) (3-j.val) = raw ⟨4*i.val+j.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [byte, parse, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    decide_eq_true hk, Bool.true_and]
  repeat' split
  all_goals
    congr 2 <;> first | omega | (apply Fin.ext; simp only; omega)

structure Layout where
  x10 : Nat
  x11 : Nat

/-- Both buffers fit within the VM's tighter of the actual RAM limit and 1 GiB. -/
structure Valid (p : Layout) (rom ram : Nat) : Prop where
  a10 : p.x10 % 32 = 0
  a11 : p.x11 % 64 = 0
  r10 : rom ≤ p.x10
  r11 : rom ≤ p.x11
  e10 : p.x10 + 32 ≤ min ram (2^30)
  e11 : p.x11 + 64 ≤ min ram (2^30)
  apart : p.x10 + 32 ≤ p.x11 ∨ p.x11 + 64 ≤ p.x10

def addr (p : Layout) (j : Fin 24) : Nat :=
  if j.val < 8 then p.x10 + 4*j.val else p.x11 + 4*(j.val-8)

variable {p : Layout} {rom ram : Nat}

/-- The aligned 32-byte state cannot straddle one of the 64-byte blocks.
    Thus comparing block numbers detects exactly overlap of the two ranges. -/
theorem block_disjoint (a : p.x10 % 32 = 0) (b : p.x11 % 64 = 0) :
    (p.x10 + 32 ≤ p.x11 ∨ p.x11 + 64 ≤ p.x10) ↔ p.x10 / 64 ≠ p.x11 / 64 := by
  omega

theorem in_ram (v : Valid p rom ram) (i : Fin 24) :
    addr p i % 4 = 0 ∧ rom ≤ addr p i ∧ addr p i + 4 ≤ ram ∧
    addr p i + 4 ≤ 2^30 := by
  obtain ⟨a,b,c,d,e,f,_⟩ := v
  unfold addr
  split <;> omega

theorem distinct (v : Valid p rom ram) {i j : Fin 24} (h : addr p i = addr p j) :
    i = j := by
  have := v.apart
  apply Fin.ext
  unfold addr at h
  split at h <;> split at h <;> omega

theorem words_disjoint (v : Valid p rom ram) (i j : Fin 24) (h : i ≠ j) :
    addr p i + 4 ≤ addr p j ∨ addr p j + 4 ≤ addr p i := by
  have a := (in_ram v i).1
  have b := (in_ram v j).1
  have n : addr p i ≠ addr p j := fun e => h (distinct v e)
  omega

abbrev Words := Fin 24 → W
abbrev Pair := State × Window

def stateWord (s : State) (j : Fin 8) : W :=
  match j.val with
  | 0 => s.a | 1 => s.b | 2 => s.c | 3 => s.d
  | 4 => s.e | 5 => s.f | 6 => s.g | _ => s.h

def stateFrom (f : Fin 8 → W) : State :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

def encode (x : Pair) (j : Fin 24) : W :=
  if h : j.val < 8 then stateWord x.1 ⟨j.val,h⟩ else x.2 ⟨j.val-8, by omega⟩

def decode (w : Words) : Pair :=
  (stateFrom (fun j => w ⟨j.val, by omega⟩), fun j => w ⟨j.val+8, by omega⟩)

theorem read_back (x : Pair) : decode (encode x) = x := by
  apply Prod.ext
  · rfl
  · funext j
    change encode x ⟨j.val+8, by omega⟩ = x.2 j
    unfold encode
    rw [dite_eq_right (by simp)]
    rfl

theorem stateWord_of (f : Fin 8 → W) (i : Fin 8) : stateWord (stateFrom f) i = f i := by
  obtain ⟨i,hi⟩ := i
  iterate 8
    cases i
    case zero => rfl
    rename_i i
  omega

theorem write_back (w : Words) : encode (decode w) = w := by
  funext j
  unfold encode
  split
  · simp only [decode, stateWord_of]
  · change w ⟨j.val - 8 + 8, by omega⟩ = w j
    congr 1
    apply Fin.ext
    simp only
    omega

structure Cell where
  value : W
  stamp : Nat

abbrev RAM := Nat → Cell

def peek (p : Layout) (r : RAM) : Words := fun j => (r (addr p j)).value

def load (p : Layout) (r : RAM) : Pair := decode (peek p r)

/-- Ordered writes, as in addresses().into_iter().zip(words). -/
def written (p : Layout) (r : RAM) (w : Words) (stamp : Nat) : Nat → RAM
  | 0 => r
  | n + 1 =>
    let prev := written p r w stamp n
    if h : n < 24 then
      fun a => if a = addr p ⟨n,h⟩ then ⟨w ⟨n,h⟩, stamp⟩ else prev a
    else prev

def store (p : Layout) (r : RAM) (x : Pair) (stamp : Nat) : RAM :=
  written p r (encode x) stamp 24

/-- Before the n-th write, only earlier indices can differ from the initial RAM. -/
theorem prefix_ram (v : Valid p rom ram) (r : RAM) (w : Words) (stamp n : Nat) (j : Fin 24) :
    written p r w stamp n (addr p j) =
      if j.val < n then ⟨w j, stamp⟩ else r (addr p j) := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    rw [written]
    split
    case isTrue h =>
      by_cases same : addr p j = addr p ⟨n,h⟩
      · have eq := distinct v same
        subst j
        simp
      · have hn : j.val ≠ n := fun e => same (congrArg (addr p) (Fin.ext e))
        simp only [ite_eq_right same, ih]
        simp only [show j.val < n+1 ↔ j.val < n by omega]
    case isFalse h =>
      rw [ih]
      simp only [show j.val < n+1 ↔ j.val < n by omega]

theorem snapshot_old (v : Valid p rom ram) (r : RAM) (w : Words) (stamp : Nat) (j : Fin 24) :
    written p r w stamp j.val (addr p j) = r (addr p j) := by
  rw [prefix_ram v, ite_eq_right (Nat.lt_irrefl _)]

theorem stored (v : Valid p rom ram) (r : RAM) (x : Pair) (stamp : Nat) (j : Fin 24) :
    store p r x stamp (addr p j) = ⟨encode x j, stamp⟩ := by
  rw [store, prefix_ram v, ite_eq_left j.isLt]

theorem load_store (v : Valid p rom ram) (r : RAM) (x : Pair) (stamp : Nat) :
    load p (store p r x stamp) = x := by
  have h : peek p (store p r x stamp) = encode x := by
    funext j
    rw [peek, stored v]
  rw [load, h, read_back]

def Outside (p : Layout) (a : Nat) : Prop := ∀ j, a ≠ addr p j

theorem untouched {a : Nat} (ha : Outside p a) (r : RAM) (x : Pair) (stamp : Nat) :
    store p r x stamp a = r a := by
  suffices ∀ n, written p r (encode x) stamp n a = r a from this 24
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [written]
    split
    · simp only [ite_eq_right (ha _), ih]
    · exact ih

/-- Model the VM's four sequential register/schedule transitions after the
    caller has set x10 and x11 to the two base addresses and x12 to g. -/
def apply4 (g : Nat) (x : Pair) : Pair :=
  vmRound (constants (index g 3)) (vmRound (constants (index g 2))
    (vmRound (constants (index g 1)) (vmRound (constants (index g 0)) x)))

def invoke (p : Layout) (g tick : Nat) (r : RAM) : RAM :=
  store p r (apply4 g (load p r)) (tick ||| 3)

/-- The cell returned by the j-th destructive write, just before its replacement. -/
def snapshot (p : Layout) (g tick : Nat) (r : RAM) (j : Fin 24) : Cell :=
  written p r (encode (apply4 g (load p r))) (tick ||| 3) j.val (addr p j)

theorem regs_u32 (v : Valid p rom ram) (g : Fin 16) :
    (BitVec.ofNat 32 p.x10).toNat = p.x10 ∧
    (BitVec.ofNat 32 p.x11).toNat = p.x11 ∧
    (BitVec.ofNat 32 g.val).toNat = g.val := by
  have a := v.e10
  have b := v.e11
  simp only [BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)⟩

/-- Every admissible selector row for the current x12 predicts all 24 words that can be loaded after this write loop. -/
theorem row_compatible (v : Valid p rom ram) (g tick : Nat) (r : RAM)
    {s : Nat → Bool} {lo hi : Nat} (hr : Row s lo hi) (hid : lo + 65536*hi = g) :
    load p (invoke p g tick r) = rowStep s (load p r) := by
  rw [(selectedWords hr).1, Nat.mul_zero, Nat.add_zero] at hid
  subst g
  rw [invoke, load_store v, rowStep_eq hr, group4_vm]
  rfl

/-- The VM samples at tick | 3. Replay records tick | 1. The execution
    offset defined by common_constants is 2 for the indirect writes. -/
theorem tick_offsets (tick : Nat) (aligned : tick % 4 = 0) :
    (tick ||| 1) + 2 = (tick ||| 3) ∧ (tick ||| 3) = tick + 3 := by
  have shift : (tick / 4) <<< 2 = tick := by rw [Nat.shiftLeft_eq]; omega
  have one := Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2^2 by decide) (tick/4)
  have three := Nat.shiftLeft_add_eq_or_of_lt (show 3 < 2^2 by decide) (tick/4)
  rw [shift] at one three
  rw [← one, ← three]
  exact ⟨rfl, rfl⟩

abbrev Stamp := Nat × Nat × Nat

def stampData (t : Nat) : Stamp :=
  (t % 2^16, (t >>> 16) % 2^16, (t >>> 32) % 2^16)

def stampValue (d : Stamp) : Nat := d.1 ||| (d.2.1 <<< 16) ||| (d.2.2 <<< 32)

/-- The previous timestamp occupies three 16-bit lanes in the replay witness. -/
theorem stamp_roundtrip (t : Nat) (ht : t < 2^48) : stampValue (stampData t) = t := by
  have lo : t % 2^16 < 2^16 := Nat.mod_lt _ (by decide)
  have lo2 : ((t >>> 16) % 2^16) <<< 16 + t % 2^16 < 2^32 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  unfold stampValue stampData
  dsimp only
  rw [Nat.or_comm (t % 2^16), ← Nat.shiftLeft_add_eq_or_of_lt lo, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt lo2]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

def inputs (p : Layout) (g tick : Nat) (r : RAM) : Pair :=
  decode fun j => (snapshot p g tick r j).value

theorem replay_load (v : Valid p rom ram) (g tick : Nat) (r : RAM) :
    inputs p g tick r = load p r := by
  unfold inputs load
  apply congrArg decode
  funext j
  rw [snapshot, snapshot_old v]
  rfl

structure WitnessSlot where
  old : W
  new : W
  prev : Stamp

def replaySlot (p : Layout) (g tick : Nat) (r : RAM) (j : Fin 24) : WitnessSlot :=
  let old := snapshot p g tick r j
  ⟨old.value, encode (apply4 g (inputs p g tick r)) j, stampData old.stamp⟩

/-- Each old value, old timestamp, new value and effective write time agrees
    with the VM's word-RAM transition for the identical slot. -/
theorem replay_slot (v : Valid p rom ram) (r : RAM) (g : Fin 16) (tick : Nat) (j : Fin 24)
    (aligned : tick % 4 = 0) (fits : (r (addr p j)).stamp < 2^48) :
    let slot := replaySlot p g.val tick r j
    (r (addr p j) = ⟨slot.old, stampValue slot.prev⟩) ∧
    (invoke p g.val tick r (addr p j) = ⟨slot.new, (tick ||| 1) + 2⟩) := by
  simp only [replaySlot, replay_load v, snapshot, snapshot_old v, stamp_roundtrip _ fits,
    invoke, stored v, (tick_offsets _ aligned).1, true_and]

abbrev Clock := Nat → Nat

def loop (p : Layout) (r : RAM) (tick : Clock) : Nat → RAM
  | 0 => r
  | g+1 => invoke p g (tick g) (loop p r tick g)

/-- Guest iteration order for 0u32..16. -/
theorem loop_order (p : Layout) (r : RAM) (tick : Clock) (n : Nat) :
    loop p r tick n =
      (List.range n).foldl (fun mem g => invoke p g (tick g) mem) r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, ih, List.range_succ, List.foldl_append]
    rfl

def observed (p : Layout) (r : RAM) (tick : Clock) : Path :=
  fun i => load p (loop p r tick i.val)

theorem observed_legal (v : Valid p rom ram) (r : RAM) (tick : Clock) :
    Legal (load p r).2 (load p r).1 (observed p r tick) := by
  constructor
  · rfl
  · intro g
    refine ⟨canonical g, g.val, 0, attainable g, by simp, ?_⟩
    exact row_compatible v g.val (tick g.val) (loop p r tick g.val) (attainable g) (by simp)

theorem after_write (v : Valid p rom ram) (r : RAM) (tick : Clock)
    (g : Nat) (j : Fin 24) :
    loop p r tick (g+1) (addr p j) =
      ⟨encode (load p (loop p r tick (g+1))) j, tick g ||| 3⟩ := by
  rw [loop, invoke, stored v, load_store v]

/-- For every adjacent pair of calls, every snapshot reports the value
    and timestamp written by the preceding call at the identical address. -/
theorem continuity (v : Valid p rom ram) (r : RAM) (tick : Clock)
    (g : Fin 15) (j : Fin 24) :
    snapshot p (g.val+1) (tick (g.val+1)) (loop p r tick (g.val+1)) j =
      ⟨encode (observed p r tick ⟨g.val+1, by omega⟩) j, tick g.val ||| 3⟩ := by
  rw [snapshot, snapshot_old v, after_write v]
  rfl

theorem stable {a : Nat} (ha : Outside p a) (r : RAM) (tick : Clock) (n : Nat) :
    loop p r tick n a = r a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, invoke, untouched ha, ih]

/-- The original chaining state remains separately addressable during the calls. -/
def original (a : Nat) (r : RAM) : State :=
  stateFrom fun j => (r (a+4*j.val)).value

def Separate (p : Layout) (a : Nat) : Prop := ∀ j : Fin 8, Outside p (a+4*j.val)

def Prepared (p : Layout) (a : Nat) (raw : Block) (r : RAM) : Prop :=
  load p r = (original a r, parse raw)

/-- A modeled setup write suffices. Later theorems accept any initial memory
    satisfying Prepared, independently of the individual setup timestamps. -/
def prepare (p : Layout) (a : Nat) (raw : Block) (r : RAM) (stamp : Nat) : RAM :=
  store p r (original a r, parse raw) stamp

variable {a : Nat} {raw : Block} {r : RAM}

theorem prepare_ok (v : Valid p rom ram) (sep : Separate p a)
    (raw : Block) (r : RAM) (stamp : Nat) :
    Prepared p a raw (prepare p a raw r stamp) ∧
    original a (prepare p a raw r stamp) = original a r := by
  have kept : original a (prepare p a raw r stamp) = original a r := by
    unfold original
    apply congrArg stateFrom
    funext j
    rw [prepare, untouched (sep j)]
  refine ⟨?_, kept⟩
  unfold Prepared
  rw [kept, prepare, load_store v]

theorem guest_path (v : Valid p rom ram) (ready : Prepared p a raw r) (tick : Clock) :
    Legal (parse raw) (original a r) (observed p r tick) := by
  have h := observed_legal v r tick
  unfold Prepared at ready
  rw [ready] at h
  exact h

/-- In particular, these are the four schedule words actually read by this call. -/
theorem schedule_read (v : Valid p rom ram) (ready : Prepared p a raw r) (tick : Clock)
    (g : Fin 16) (j : Fin 4) :
    (snapshot p g.val (tick g.val) (loop p r tick g.val)
      ⟨j.val+8, by omega⟩).value = expanded (parse raw) (index g.val j.val) := by
  rw [snapshot, snapshot_old v]
  exact read_word (guest_path v ready tick) g j

/-- A range assumption only on the setup RAM and the 16 clock inputs suffices
    for lossless timestamp decoding throughout this particular caller. -/
structure Times (p : Layout) (r : RAM) (tick : Clock) : Prop where
  setup : ∀ j, (r (addr p j)).stamp < 2^48
  aligned : ∀ i : Fin 16, tick i.val % 4 = 0
  fits : ∀ i : Fin 16, tick i.val + 3 < 2^48

theorem old_stamp_fits (v : Valid p rom ram) {tick : Clock} (times : Times p r tick)
    (g : Fin 16) (j : Fin 24) :
    (loop p r tick g.val (addr p j)).stamp < 2^48 := by
  cases g using Fin.cases with
  | zero => exact times.setup j
  | succ g =>
    rw [Fin.val_succ, after_write v]
    exact (tick_offsets _ (times.aligned g.castSucc)).2 ▸ times.fits g.castSucc

def prefixState (m : Window) (iv : State) (g : Nat) : Pair :=
  (reference constants m iv (g*4), window m (g*4))

/-- Every one of the 16 × 24 slots agrees with the independently indexed
    scalar state and schedule at both ends of its group. -/
theorem all_slots (v : Valid p rom ram) (ready : Prepared p a raw r)
    {tick : Clock} (times : Times p r tick) (g : Fin 16) (j : Fin 24) :
    let slot := replaySlot p g.val (tick g.val) (loop p r tick g.val) j
    let atGroup := prefixState (parse raw) (original a r)
    slot.old = encode (atGroup g.val) j ∧
    slot.new = encode (atGroup (g.val+1)) j ∧
    stampValue slot.prev = (loop p r tick g.val (addr p j)).stamp := by
  have before := guest_path v ready tick
  have h := replay_slot v (loop p r tick g.val) g (tick g.val) j
    (times.aligned g) (old_stamp_fits v times g j)
  have values (i : Fin 17) :
      encode (prefixState (parse raw) (original a r) i.val) j =
      (loop p r tick i.val (addr p j)).value := by
    unfold prefixState
    rw [← everyPrefix before i]
    exact congrFun (write_back _) j
  exact ⟨(congrArg Cell.value h.1).symm.trans (values g.castSucc).symm,
    (congrArg Cell.value h.2).symm.trans (values g.succ).symm, (congrArg Cell.stamp h.1).symm⟩

/-- The guest zips the original and work arrays and adds each word modulo 2^32. -/
def finish (p : Layout) (a : Nat) (r : RAM) : State :=
  stateFrom fun j => (r (a+4*j.val)).value + stateWord (load p r).1 j

theorem feed_preserved (sep : Separate p a) (r : RAM) (tick : Clock) (n : Nat) :
    finish p a (loop p r tick n) = feed (original a r) (load p (loop p r tick n)).1 := by
  calc
    _ = stateFrom (fun j => (r (a+4*j.val)).value + stateWord (load p (loop p r tick n)).1 j) := by
      unfold finish
      apply congrArg stateFrom
      funext j
      rw [stable (sep j)]
    _ = _ := by rfl

theorem final_ram (v : Valid p rom ram) (sep : Separate p a) (ready : Prepared p a raw r)
    (tick : Clock) :
    let last := loop p r tick 16
    (finish p a last, (load p last).2) =
      (compress constants (parse raw) (original a r), fun i => expanded (parse raw) (64+i.val)) := by
  dsimp only
  rw [feed_preserved sep]
  exact selected_compression (guest_path v ready tick)

/-- Compression computed from the initial memory, the raw 64 bytes and the
    guest's actual list of group numbers. No selector or RAM continuity
    hypothesis appears here. All memory transitions are the modeled VM loop. -/
def caller (p : Layout) (a : Nat) (raw : Block) (r : RAM) (stamp : Nat) (tick : Clock) : State :=
  let init := prepare p a raw r stamp
  let last := (List.range 16).foldl (fun mem g => invoke p g (tick g) mem) init
  finish p a last

theorem caller_correct (v : Valid p rom ram) (sep : Separate p a)
    (raw : Block) (r : RAM) (stamp : Nat) (tick : Clock) :
    caller p a raw r stamp tick = compress constants (parse raw) (original a r) := by
  obtain ⟨ready, kept⟩ := prepare_ok v sep raw r stamp
  have h := congrArg Prod.fst (final_ram v sep ready tick)
  unfold caller
  dsimp only
  rw [← loop_order]
  rw [kept] at h
  exact h

#print axioms parse_byte
#print axioms block_disjoint
#print axioms in_ram
#print axioms words_disjoint
#print axioms read_back
#print axioms write_back
#print axioms snapshot_old
#print axioms regs_u32
#print axioms row_compatible
#print axioms tick_offsets
#print axioms stamp_roundtrip
#print axioms replay_slot
#print axioms loop_order
#print axioms observed_legal
#print axioms continuity
#print axioms schedule_read
#print axioms all_slots
#print axioms final_ram
#print axioms caller_correct

end SHA4.Caller
