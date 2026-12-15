import SHA4History
import AppRows

/-!
SYSCOIN. Scan the full text prefix against the loaded ROM, without replacing
the non-SHA instructions by zeros. A successful scan establishes an inventory
of static sites. It does not assert the runtime visits any specific PC.
-/
set_option autoImplicit false
namespace V33.Group4.Guest
open Airbender Airbender.Compiler Airbender.Trace Execution
open NativePublicSetup NativeArithmetic

def rom (bin : ByteArray) (a : RV.Word) : BitVec 8 :=
  if h : a.toNat < bin.size then bin[a.toNat].toBitVec else 0

def pcs (text : ByteArray) := prefixPCs (text.size / 4)

def scanned (bin text : ByteArray) : List PC :=
  (pcs text).filter fun p => decide (rvProgramFetchAllowed p ∧ RV.read (rom bin) p 4 = bits)

def accepts (bin text : ByteArray) : Bool :=
  decide (text.size % 4 = 0 ∧ text.size ≤ bin.size ∧ bin.size ≤ RV.ROM_END ∧
    text.size / 4 ≤ NativePublicSetup.decoderCapacity) &&
  bin.extract 0 text.size == text && scanned bin text == sites

variable {bin text : ByteArray} {s : RV.State}

theorem inventory (ok : accepts bin text) (loaded : s.rom = rom bin) :
    (pcs text).filter (hit full s) = sites := by
  have eq : hit full s = fun p => decide (rvProgramFetchAllowed p ∧ RV.read (rom bin) p 4 = bits) := by
    funext p
    simp only [hit, loaded, true_and]
  rw [eq]
  exact eq_of_beq (Bool.and_eq_true _ _ |>.mp ok).2

theorem bounds (ok : accepts bin text) :
    text.size % 4 = 0 ∧ text.size ≤ bin.size ∧ bin.size ≤ RV.ROM_END ∧
    text.size / 4 ≤ decoderCapacity := by
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1

theorem public_row (ok : accepts bin text) (loaded : s.rom = rom bin)
    (f : RVMachineDecoderFamily) {p : PC} (hp : p ∈ sites) :
    genericRow f s (prefixEntries s (text.size / 4))
      ((NativeLookups.circuitFor f).offset_for_decoder_table + p.toNat / 4) =
      projected f (some (groupEntry p)) := by
  have hn := (bounds ok).2.2.2
  have hi := (site_bounds p hp).2.2
  rw [← inventory ok loaded] at hp
  obtain ⟨hm, hh⟩ := List.mem_filter.mp hp
  rw [public_prefix_row _ _ _ _ hn hi, ← prefix_index _ _ _ hn hi]
  exact congrArg (projected f) (at_hit full s (pcs text) p hm hh).2

theorem all_sites (ok : accepts bin text) (loaded : s.rom = rom bin) :
    ∀ p ∈ sites, ∃ r ∈ Checked.records, Checked.Successful s (pcs text) p r :=
  Checked.checked_program _ _ (inventory ok loaded)

theorem here (ok : accepts bin text) (loaded : s.rom = rom bin) (member : s.pc ∈ sites) :
    s.pc ∈ pcs text ∧ hit full s s.pc := by
  rw [← inventory ok loaded] at member
  exact List.mem_filter.mp member

/-- A successful step characterizes the *entire* successor, including
the bytes outside the 24 touched words. The converse requires the frame
condition as well as the worker relation. -/
theorem successor {limit : Nat} (ok : accepts bin text) (loaded : s.rom = rom bin)
    (member : s.pc ∈ sites) (h : allowed s limit) {sel : Nat → Bool} {lo hi : Nat}
    (hr : SHA4.Worker.Select sel lo hi) (id : lo + 65536*hi = groupId s) (u : RV.State) :
    step limit s = some u ↔
      Frame s u ∧ SHA4.Worker.Active sel (words (layout s) s) (words (layout s) u) :=
  step_iff (here ok loaded member).2 h hr id u

theorem call {limit : Nat} (ok : accepts bin text) (loaded : s.rom = rom bin)
    (member : s.pc ∈ sites) (h : allowed s limit) (stamp : Nat → Nat)
    (tick : Nat) (aligned : tick % 4 = 0) :
    Checked.Successful s (pcs text) s.pc (Checked.expected s.pc) ∧
    step limit s = some (post s) ∧
    (∀ w, SHA4.Worker.Active (Syscoin.SHA256Group4.E39610A6.canonical ⟨groupId s,h.1⟩)
      (words (layout s) s) w ↔ w = words (layout s) (post s)) ∧
    Airbender.Trace.RVHistory (History.cells (layout s)) (History.events s stamp tick 24)
      s (Execution.prefixState (layout s) (updates s) s 24) ∧
    ∀ e ∈ History.events s stamp tick 24, e.1 = tick + 4 := by
  obtain ⟨hm,hh⟩ := here ok loaded member
  have linked := checked_call _ hm hh h
  exact ⟨linked.1, linked.2.1, linked.2.2.2, History.prefix_history h stamp tick 24,
    History.clock s stamp tick 24 aligned⟩

#print axioms inventory
#print axioms bounds
#print axioms public_row
#print axioms all_sites
#print axioms here
#print axioms successor
#print axioms call

end V33.Group4.Guest
