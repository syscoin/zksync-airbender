import CountOrder

/-! SYSCOIN. Both fall-through paths preserve memory and input. -/
set_option autoImplicit false
namespace V33.Counter.Image.Program
open RV Block

private theorem shape (ops : List Move) (s : State) :
    (result ops s).pc = s.pc + BitVec.ofNat 32 (4 * ops.length) ∧
    (result ops s).mem = s.mem ∧ (result ops s).input = s.input ∧
    (result ops s).rom = s.rom := by
  induction ops generalizing s with
  | nil => simp [Block.result]
  | cons i tail ih =>
    rw [Block.result]
    obtain ⟨p,m,n,r⟩ := ih (i.act s)
    rw [p,m,n,r,(unchanged s i).1,(unchanged s i).2]
    have keep : (i.act s).mem = s.mem ∧ (i.act s).input = s.input := by
      cases i <;> exact ⟨rfl,rfl⟩
    refine ⟨?_,keep.1,keep.2,rfl⟩
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm,BitVec.ofNat_add,
      BitVec.add_assoc]
    rfl

theorem reaches (p : Program) (s : State) (entry : s.pc = p.start) :
    (result p.ops s).pc = p.stop ∧ (result p.ops s).mem = s.mem ∧
      (result p.ops s).input = s.input ∧ (result p.ops s).rom = s.rom := by
  obtain ⟨h,rest⟩ := shape p.ops s
  refine ⟨?_,rest⟩
  rw [h,entry]
  cases p <;> decide +kernel

#print axioms reaches
end V33.Counter.Image.Program
