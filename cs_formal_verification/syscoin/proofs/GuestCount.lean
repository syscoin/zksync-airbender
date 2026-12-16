import GuestPrelude

/-!
SYSCOIN. The first 0x7c0 input produces the block count in x12.
The guest saves that exact word to the stack before the next CSR query.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V33.Guest.Boot
open RV V33.Guest.Exit

def countCode := block 0x2eb4c [0x7c001673,0x12c12023]
abbrev countAddress : Word := 0x22f8d20

def countOK (image : ByteArray) : Bool :=
  layoutOK image && loaded (Group4.Guest.rom image) preludeCode &&
    loaded (Group4.Guest.rom image) countCode

def afterRead (image : ByteArray) (w : Word) (rest : List Word) : State :=
  { ((atRead image (w::rest)).setReg 12 w).nextInstr with input := rest }

def afterStore (image : ByteArray) (w : Word) (rest : List Word) : State :=
  ((afterRead image w rest).store countAddress w 4).nextInstr

variable {image : ByteArray}

theorem count_next (ok : countOK image) (w : Word) (rest : List Word) :
    Exit.run 76025 (boot image (w::rest)) = some (afterRead image w rest) ∧
    (afterRead image w rest).pc = 0x2eb50 ∧
    (afterRead image w rest).input = rest ∧
    (afterRead image w rest).getReg 12 = w ∧
    (afterRead image w rest).mem = (atRead image (w::rest)).mem := by
  simp only [countOK,Bool.and_eq_true] at ok
  obtain ⟨previous,wait⟩ := before ok.1.1 ok.1.2 (w::rest)
  have f : Fetch image 0x2eb4c (.inputRead 12) := fetch ok.2 0x7c001673 (by decide +kernel) rfl
  have step : Group4.Execution.step (2^30) (atRead image (w::rest)) = some (afterRead image w rest) := by
    apply f.step wait.rom wait.pc
    rw [RV.exec,wait.input]
    rfl
  have one : Exit.run 1 (atRead image (w::rest)) = some (afterRead image w rest) := by
    rw [Exit.run,step,Option.bind_some,Exit.run]
  refine ⟨run_join previous one,?_,rfl,rfl,rfl⟩
  change (atRead image (w::rest)).pc + 4 = _
  rw [wait.pc]
  rfl

theorem count_saved (ok : countOK image) (w : Word) (rest : List Word) :
    Exit.run 76026 (boot image (w::rest)) = some (afterStore image w rest) ∧
    (afterStore image w rest).pc = 0x2eb54 ∧
    (afterStore image w rest).input = rest ∧
    (afterStore image w rest).getReg 12 = w ∧
    read (afterStore image w rest).mem countAddress 4 = w := by
  obtain ⟨previous,pc,_,value,_⟩ := count_next ok w rest
  simp only [countOK,Bool.and_eq_true] at ok
  have wait := (before ok.1.1 ok.1.2 (w::rest)).2
  have f : Fetch image 0x2eb50 (.store 4 12 2 288) := fetch ok.2 0x12c12023 (by decide +kernel) rfl
  have dest : (afterRead image w rest).getReg 2 + 288 = countAddress :=
    congrArg (· + 288) wait.sp
  have step : Group4.Execution.step (2^30) (afterRead image w rest) = some (afterStore image w rest) := by
    apply f.step (run_rom previous) pc
    simp only [RV.exec,dest,value,ite_eq_left
      (show aligned countAddress 4 ∧ writable countAddress 4 by decide)]
    rfl
  have one : Exit.run 1 (afterRead image w rest) = some (afterStore image w rest) := by
    rw [Exit.run,step,Option.bind_some,Exit.run]
  refine ⟨run_join previous one,?_,rfl,rfl,?_⟩
  · change (afterRead image w rest).pc + 4 = _
    rw [pc]
    rfl
  · exact read_write_same4 _ _ _

#print axioms count_next
#print axioms count_saved
end V33.Guest.Boot
