import GuestBridge

/-!
SYSCOIN. The registered fe795895 entry point runs from PC zero. It
sets up the stack and reaches the ROM-to-RAM copy loop before reading
any input. The model uses the exact byte image, including its constants.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace V33.Guest.Boot
open RV V33.Guest.Exit

abbrev Program := List (Word × Word)

def block : Word → List Word → Program
  | _, [] => []
  | pc, x :: xs => (pc,x) :: block (pc+4) xs

/-- Addresses stay explicit because the path crosses calls and branches. -/
def loaded (rom : Word → BitVec 8) (prog : Program) : Bool :=
  prog.all fun (pc,w) => read rom pc 4 == w

/-- Execute the supplied words while checking the actual PC at every step. -/
def replay : Program → State → Option State
  | [], s => some s
  | (pc,w) :: rest, s =>
    if s.pc = pc ∧ pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ ROM_END then
      ((RV.decode w).bind (RV.exec s)).bind (replay rest)
    else none

theorem replay_run {p : Program} {s t : State} (ok : loaded s.rom p)
    (trace : replay p s = some t) : Exit.run p.length s = some t := by
  induction p generalizing s with
  | nil => exact trace
  | cons pair rest ih =>
    obtain ⟨pc,w⟩ := pair
    rw [replay] at trace
    split at trace
    · rename_i valid
      obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp trace
      obtain ⟨eq,words⟩ : read s.rom pc 4 = w ∧ loaded s.rom rest := by
        simpa only [loaded,List.all_cons,Bool.and_eq_true,beq_iff_eq] using ok
      have start : Group4.Execution.step (2^30) s = some u := by
        apply Group4.Execution.unchanged
        rw [RV.step,valid.1,ite_eq_left valid.2,eq]
        exact one
      rw [List.length_cons,Exit.run,start,Option.bind_some]
      apply ih _ more
      rw [step_rom start]
      exact words
    · contradiction

def startup : Program :=
  block 0x000000 [
    0x00000097, 0x00c08093, 0x00008067, 0x02421197, 0x7f418193,
    0x02400117, 0xfec10113, 0x00010433, 0x0040006f, 0xff010113,
    0x00112623, 0x00812423, 0x01010413, 0x2492e0ef] ++
  block 0x02ea7c [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x5c1ed0ef] ++
  block 0x11c84c [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00400537,
    0x004005b7, 0x00058593, 0x00150613, 0x06c5f063, 0x004005b7,
    0x00058593, 0x00b12223, 0x06a59463, 0x02400537, 0x00050513,
    0x02421637, 0xd3860613, 0x40a60633, 0x0012f5b7, 0x66058593,
    0x060000ef] ++
  block 0x11c8fc [
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00a5e6b3,
    0x0036f693, 0x02068863] ++
  block 0x11c944 [
    0x04000693, 0x12d66463, 0x03f00713, 0x00050693]

def independent : Instr → Bool
  | .load .. | .inputRead .. | .delegate .. => false
  | _ => true

def localCode (prog : Program) := prog.all fun (_,w) =>
  ((RV.decode w).map independent).getD false

def attach (s : State) (image : ByteArray) (tape : List Word) : State :=
  { s with rom := Group4.Guest.rom image, input := tape }

theorem relocate {s t : State} {i : Instr} (localOp : independent i)
    (st : RV.exec s i = some t) (image : ByteArray) (tape : List Word) :
    RV.exec (attach s image tape) i = some (attach t image tape) := by
  have h : RV.exec (attach s image tape) i = (RV.exec s i).map (fun u => attach u image tape) := by
    cases i <;> simp only [independent] at localOp <;> try contradiction
    all_goals simp only [RV.exec,State.jumpAligned,attach,State.getReg]
    all_goals try split_ifs
    all_goals try simp only [*,ite_true,ite_false]
    all_goals rfl
  rw [h,st,Option.map_some]

theorem attach_replay {p : Program} {s t : State} (ok : localCode p)
    (trace : replay p s = some t) (image : ByteArray) (tape : List Word) :
    replay p (attach s image tape) = some (attach t image tape) := by
  induction p generalizing s with
  | nil => rw [replay,Option.some.injEq] at trace; rw [trace,replay]
  | cons pair rest ih =>
    obtain ⟨pc,w⟩ := pair
    rw [replay] at trace
    split at trace
    · rename_i valid
      obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp trace
      obtain ⟨i,decode,exe⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨localOp,restLocal⟩ : independent i ∧ localCode rest := by
        simpa only [localCode,List.all_cons,Bool.and_eq_true,decode,Option.map_some,Option.getD_some] using ok
      have current : (attach s image tape).pc = pc := valid.1
      rw [replay,ite_eq_left (And.intro current valid.2),decode,Option.bind_some,
        relocate localOp exe,Option.bind_some]
      exact ih restLocal more
    · contradiction

def seed := boot ByteArray.empty []
def ready := (replay startup seed).getD seed

def first (image : ByteArray) (tape : List Word) : State := attach ready image tape

theorem first_replay (image : ByteArray) (tape : List Word) :
    replay startup (boot image tape) = some (first image tape) := by
  have localOps : localCode startup = true := by decide +kernel
  have complete : (replay startup seed).isSome = true := by decide +kernel
  have h : replay startup seed = some ready := by
    unfold ready
    cases eq : replay startup seed with
    | none => rw [eq] at complete; contradiction
    | some _ => rfl
  exact attach_replay localOps h image tape

theorem start (image : ByteArray) (tape : List Word)
    (h : loaded (Group4.Guest.rom image) startup) :
    Exit.run 51 (boot image tape) = some (first image tape) :=
  replay_run (p := startup) (s := boot image tape) h (first_replay image tape)

theorem first_pc (image : ByteArray) (tape : List Word) :
    (first image tape).pc = 0x11c954 := by
  change ready.pc = _
  decide +kernel

theorem first_state (image : ByteArray) (tape : List Word) :
    let s := first image tape
    s.getReg 1 = 0x11c8a0 ∧ s.getReg 2 = 0x23fffc0 ∧ s.getReg 3 = 0x2421800 ∧
    s.getReg 8 = 0x23fffd0 ∧ s.getReg 10 = 0x2400000 ∧ s.getReg 11 = 0x12f660 ∧
    s.getReg 12 = 134456 ∧ s.getReg 13 = 0x2400000 ∧ s.getReg 14 = 63 ∧
    s.rom = Group4.Guest.rom image ∧ s.input = tape := by
  dsimp only [first,attach,State.getReg]
  repeat' apply And.intro
  all_goals rfl

#print axioms replay_run
#print axioms relocate
#print axioms attach_replay
#print axioms first_replay
#print axioms start
#print axioms first_pc
#print axioms first_state
end V33.Guest.Boot
