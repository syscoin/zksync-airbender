import SHA4Execution
import Proven.Trace.RVPorts
import Proven.Arithmetic.Word

/-!
SYSCOIN. Interpret the 24 destructive SHA memory events as an upstream
RVHistory. As in transferEvent the event time includes one initialization
tick. RVHistory checks addresses and values without checking timestamps.
The clock theorem proves the shifted label separately. Global ordering and
register ports are outside this memory projection.
-/
set_option autoImplicit false

namespace V33.Group4.History

open Airbender Airbender.Arithmetic Airbender.Trace Airbender.Trace.Proofs
open Execution SHA4.Caller

def pack (w : RV.Word) : Nat :=
  Nat.pair (Word.ofBitVec w).lo (Word.ofBitVec w).hi

theorem unpack (w : RV.Word) : memoryWord (pack w) = w := by
  rw [pack, memoryWord, Nat.unpair_pair]
  exact Word.ofBitVec_roundtrip w

def ramCell (p : Layout) (i : Fin 24) := Airbender.Trace.Cell.ram (ptr p i)

def cells (p : Layout) := List.ofFn (ramCell p)

def access (p : Layout) (i : Fin 24) (time : Nat) (old new : RV.Word) : MemoryAccess :=
  (time + 1, (ramCell p i).addressCode, pack old, pack new)

/-- An equal-value write still has an event, even though applyRV treats
it as a read. In byte RAM, rewriting the four bytes is the identity. -/
theorem apply_word {a : RV.Word} (ha : RV.readable a 4) (s : RV.State) (w : RV.Word) :
    (Airbender.Trace.Cell.ram a).applyRV w s = some (s.store a w 4) := by
  rw [Airbender.Trace.Cell.applyRV, readRV_ram s ha]
  split
  case isTrue h =>
    rw [← Option.some.inj h, RV.State.store, rv_write_read_self]
  case isFalse => exact writeRV_ram w s

/-- Upstream events are reverse chronological. -/
def events (s : RV.State) (stamp : Nat → Nat) (tick : Nat) : Nat → List MemoryAccess
  | 0 => []
  | n+1 =>
    let prev := events s stamp tick n
    if h : n < 24 then
      let i : Fin 24 := ⟨n,h⟩
      let entry := replaySlot (layout s) (groupId s) tick (view s stamp) i
      access (layout s) i ((tick ||| 1)+2) entry.old entry.new :: prev
    else prev

theorem size (s : RV.State) (stamp : Nat → Nat) (tick n : Nat) :
    (events s stamp tick n).length = min n 24 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [events]
    split
    · rw [List.length_cons, ih]; omega
    · rw [ih]; omega

theorem clock (s : RV.State) (stamp : Nat → Nat) (tick n : Nat) (a : tick % 4 = 0)
    (e : MemoryAccess) (he : e ∈ events s stamp tick n) : e.1 = tick + 4 := by
  induction n with
  | zero => simp [events] at he
  | succ n ih =>
    rw [events] at he
    split at he
    · rcases List.mem_cons.mp he with eq | hm
      · rw [eq]
        exact congrArg (· + 1) ((tick_offsets tick a).1.trans (tick_offsets tick a).2)
      · exact ih hm
    · exact ih he

theorem prefix_history {s : RV.State} {limit : Nat} (h : allowed s limit)
    (stamp : Nat → Nat) (tick n : Nat) :
    RVHistory (cells (layout s)) (events s stamp tick n) s
      (Execution.prefixState (layout s) (updates s) s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    rw [events, Execution.prefixState]
    split
    case isFalse => exact ih
    case isTrue he =>
      let i : Fin 24 := ⟨n,he⟩
      have hr : RV.readable (ptr (layout s) i) 4 := by
        unfold RV.readable RV.RAM_END
        rw [ptr_exact h.2]
        have := (in_ram h.2 i).2.2.2
        omega
      let middle := Execution.prefixState (layout s) (updates s) s n
      let entry := replaySlot (layout s) (groupId s) tick (view s stamp) i
      have old : RV.read middle.mem (ptr (layout s) i) 4 = entry.old :=
        prefix_word h.2 (updates s) s stamp (tick ||| 3) i.val i
      have new : entry.new = updates s i := by
        unfold entry replaySlot
        rw [replay_load h.2]
        rfl
      refine .cons ih (ramCell (layout s) i) (List.mem_ofFn.mpr ⟨i,rfl⟩) rfl ?_ ?_
      · change (Airbender.Trace.Cell.ram _).readRV middle = some (memoryWord (pack entry.old))
        rw [unpack, readRV_ram middle hr, old]
      · change (Airbender.Trace.Cell.ram _).applyRV (memoryWord (pack entry.new)) middle = _
        rw [unpack, new, apply_word hr]

/-- The last step is the PC increment, separate from the 24 memory ports. -/
theorem history_step {s : RV.State} {limit : Nat} (hh : hit full s s.pc)
    (h : allowed s limit) (stamp : Nat → Nat) (tick : Nat) (a : tick % 4 = 0) :
    ∃ t, step limit s = some t.nextInstr ∧
      RVHistory (cells (layout s)) (events s stamp tick 24) s t ∧
      (events s stamp tick 24).length = 24 ∧
      ∀ e ∈ events s stamp tick 24, e.1 = tick + 4 :=
  ⟨_, (outcome hh limit).trans (ite_eq_left h), prefix_history h stamp tick 24,
    size s stamp tick 24, clock s stamp tick 24 a⟩

#print axioms unpack
#print axioms apply_word
#print axioms size
#print axioms clock
#print axioms prefix_history
#print axioms history_step

end V33.Group4.History
