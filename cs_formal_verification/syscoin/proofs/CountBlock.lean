import GuestExit
import NC1Decode

/-!
SYSCOIN. Decode and run a straight-line RV32 block ending in the
packed counter. Each taken branch enters the same illegal instruction.
A successful run reaches the fall-through PC. RAM faults and the trap
have no successor in the upstream instruction semantics.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace V33.Counter.Block
open RV
open Guest.Exit (atPC)

inductive Move
  | upper (d : Reg) (k : Word)
  | load (d b : Reg) (k : Word)
  | bin (op : Op) (d a b : Reg)
  | imm (op : Op) (d a : Reg) (k : Word)
  | trap (c : Cond) (a b : Reg) (off : Word)

def Move.instr : Move → Instr
  | .upper d k => .lui d k
  | .load d b k => .load 4 true d b k
  | .bin op d a b => .op op d a b
  | .imm op d a k => .opImm op d a k
  | .trap c a b off => .branch c a b off

def Move.act (s : State) : Move → State
  | .upper d k => (s.setReg d k).nextInstr
  | .load d b k => (s.setReg d (read s.loadView (s.getReg b + k) 4)).nextInstr
  | .bin op d a b => (s.setReg d (alu op (s.getReg a) (s.getReg b))).nextInstr
  | .imm op d a k => (s.setReg d (alu op (s.getReg a) k)).nextInstr
  | .trap .. => s.nextInstr

def Move.ok (s : State) : Move → Bool
  | .load _ b k => let u := s.getReg b + k; decide (aligned u 4 ∧ readable u 4)
  | .trap c a b _ => !c.holds (s.getReg a) (s.getReg b)
  | _ => true

def Move.legal (pc bad : Word) (n : Nat) : Move → Bool
  | .load d .. => d != 0
  | .trap _ _ _ off => decide (pc + off = bad ∧ n ≠ 0)
  | _ => true

def valid (bad : Word) : List Move → Word → Bool
  | [], _ => true
  | i :: tail, pc =>
    decide (pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ ROM_END) &&
      i.legal pc bad tail.length && valid bad tail (pc + 4)

def pass : List Move → State → Bool
  | [], _ => true
  | i :: tail, s => i.ok s && pass tail (i.act s)

def result : List Move → State → State
  | [], s => s
  | i :: tail, s => result tail (i.act s)

def code (rom : Word → BitVec 8) (pc : Word) (ops : List Move) : Prop :=
  (atPC rom pc ops.length).map RV.decode = ops.map fun m => some m.instr

theorem unchanged (s : State) (i : Move) :
    (i.act s).pc = s.pc + 4 ∧ (i.act s).rom = s.rom := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem good {s : State} {i : Move} {bad : Word} {n : Nat}
    (ok : i.legal s.pc bad n = true) (keep : i.ok s = true) :
    RV.exec s i.instr = some (i.act s) := by
  cases i <;> try rfl
  · simp only [Move.legal,bne_iff_ne] at ok
    simp only [Move.ok,decide_eq_true_eq] at keep
    rw [Move.act,Move.instr,exec,ite_eq_right ok,ite_eq_left keep]
    simp only [ite_true,BitVec.setWidth_eq,BitVec.signExtend_eq]
  · simp [Move.ok] at keep
    simp [Move.act,Move.instr,exec,keep]

theorem reject {s : State} {i : Move} {bad : Word} {n : Nat}
    (ok : i.legal s.pc bad n = true) (take : i.ok s = false)
    (trap : RV.decode (read s.rom bad 4) = none) :
    (RV.exec s i.instr).bind (RV.run n) = none := by
  cases i <;> try contradiction
  · simp only [Move.legal,bne_iff_ne] at ok
    simp only [Move.ok,decide_eq_false_iff_not] at take
    simp only [Move.instr,exec,ok,take,ite_false,Option.bind_none]
  · simp only [Move.legal,decide_eq_true_eq] at ok
    simp [Move.ok] at take
    obtain ⟨target,notLast⟩ := ok
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero notLast
    simp only [Move.instr,exec,take,ite_true,target,State.jumpAligned]
    split
    · simp [run,step,State.setPC,trap]
    · rfl

theorem correct (ops : List Move) (s : State) (bad : Word)
    (validPC : valid bad ops s.pc = true) (image : code s.rom s.pc ops)
    (trap : RV.decode (read s.rom bad 4) = none) :
    RV.run ops.length s = if pass ops s then some (result ops s) else none := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at validPC
    obtain ⟨⟨fetch,okay⟩,remaining⟩ := validPC
    simp only [code,List.length_cons,atPC,List.map_cons,List.cons.injEq] at image
    rw [List.length_cons, RV.run, RV.step, ite_eq_left fetch, image.1, Option.bind_some, pass]
    cases c : i.ok s
    · exact reject okay c trap
    · rw [good okay c,Option.bind_some,result]
      simp only [Bool.true_and]
      have h := unchanged s i
      apply ih
      · rwa [h.1]
      · rw [h.1,h.2]
        exact image.2
      · rwa [h.2]

#print axioms unchanged
#print axioms good
#print axioms reject
#print axioms correct
end V33.Counter.Block
