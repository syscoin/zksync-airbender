import CountOrder

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
namespace V33.Counter.Image.Program
open RV Block
private theorem view_next (s : State) : s.nextInstr.loadView = s.loadView := rfl
private theorem view_set (s : State) (i : Reg) (v : Word) :
    (s.setReg i v).loadView = s.loadView := rfl
private theorem get_next (s : State) (i : Reg) :
    s.nextInstr.getReg i = s.getReg i := rfl
private theorem get_set (s : State) (i j : Reg) (v : Word) :
    (s.setReg i v).getReg j =
      if j = i ∧ j ≠ 0 then v else s.getReg j := by
  simp only [State.getReg, State.setReg]
  split_ifs <;> simp_all
private theorem get_zero (s : State) : s.getReg 0 = 0 := rfl

theorem branches (p : Program) (s : State) :
    pass p.ops s = (p.loads s && enough (p.registers s) (p.total s)) := by
  rw [← combine]
  cases p <;>
    simp (config := { decide := true }) only [ops,↓reduceIte,List.nil_append,List.cons_append,
      Block.pass.eq_1,Block.pass.eq_2,Move.ok,Move.act,Bool.true_and,view_next,view_set,
      get_next,get_set,get_zero,alu,Cond.holds] <;> rfl

theorem written (p : Program) (s : State) :
    (result p.ops s).getReg 10 = output (p.registers s).word (p.total s) := by
  cases p <;>
    simp (config := { decide := true }) only [ops,↓reduceIte,List.nil_append,List.cons_append,
      Block.result.eq_1,Block.result.eq_2,Move.act,view_next,view_set,get_next,get_set,
      get_zero,alu] <;> rfl

#print axioms branches
#print axioms written
end V33.Counter.Image.Program
