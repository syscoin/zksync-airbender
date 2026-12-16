import CountBranches
import CountShape

/-!
SYSCOIN. The two compiled windows finish a count. They do not
establish the separate earlier invariant on the accumulated total.
-/
set_option autoImplicit false
namespace V33.Counter.Image.Program
open RV Block

theorem all_inputs (p : Program) {s : State}
    (entry : s.pc = p.start) (image : p.loaded s.rom = true) :
    (RV.run p.ops.length s).map (fun t => t.getReg 10) =
      if p.loads s then (NC1.U32.finish (p.total s) (p.registers s)).map NC1.U32.State.word
      else none := by
  rw [p.execute entry image,branches,← checked]
  cases p.loads s <;> cases enough (p.registers s) (p.total s) <;>
    first | rfl | exact congrArg some (written p s)

theorem placement (p : Program) {s : State}
    (entry : s.pc = p.start) (image : p.loaded s.rom = true)
    (src : aligned (s.getReg p.source) 4) (sp : aligned (s.getReg 2) 4)
    (bound : p.total s ≤ 4095) :
    (RV.run p.ops.length s).map (fun t => (t.getReg 10).toNat) =
      (NC1.finish (NC1.U32.view (p.registers s)) (p.total s).toNat).map NC1.Regs.word := by
  have h := congrArg (Option.map BitVec.toNat) (p.all_inputs entry image)
  rw [p.all_loads s src sp,ite_eq_left rfl] at h
  rw [← NC1.U32.finish_all bound]
  simp only [Option.map_map] at h ⊢
  exact h

theorem exits (p : Program) {s t : State}
    (entry : s.pc = p.start) (image : p.loaded s.rom = true)
    (ok : RV.run p.ops.length s = some t) :
    t.pc = p.stop ∧ t.mem = s.mem ∧ t.input = s.input ∧ t.rom = s.rom := by
  rw [p.execute entry image] at ok
  split at ok
  · cases ok
    exact p.reaches s entry
  contradiction

#print axioms all_inputs
#print axioms placement
#print axioms exits
end V33.Counter.Image.Program
