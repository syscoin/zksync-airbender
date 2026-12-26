import GuestCarrier
import GuestRoute

/-!
SYSCOIN. State the outstanding computation at the first instruction after
the proved loader, independently of any proof checker. Both the initial
tape and the bytes that feed the public result stay fixed across the cut.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
namespace V33.NativeRoute.Execution
open NativeChain NativeChain.Boundary
open V33.Guest V33.Guest.Exit V33.Guest.Boot

variable {image text : ByteArray} {budget : Nat} {j : Job} {tr : Receipt}

structure Program (image text : ByteArray) : Prop where
  inventory : Group4.Guest.accepts image text = true
  layout : layoutOK image
  exitCode : atPC (Group4.Guest.rom image) enter 32 = code

/-- Only instructions after the copy and before the successful exit are
left to account for. The tape, PC, alignment and two buffers all matter. -/
structure Segment (image : ByteArray) (j : Job) where
  tape : List RV.Word
  n : Nat
  s : RV.State
  steps : Exit.run n (initialized image tape) = some s
  pc : s.pc = enter
  aligned5 : (s.getReg 5).toNat % 4 = 0
  aligned6 : (s.getReg 6).toNat % 4 = 0
  digest : bytesAt s 0 = outputStatement j.batch
  padding : bytesAt s 32 = fun _ => 0

def gap (j : Job) (image : ByteArray) (budget : Nat) : Prop :=
  ¬ ∃ x : Segment image j, initSteps + x.n + 31 ≤ budget

def success (j : Job) (image text : ByteArray) (budget : Nat) (tr : Receipt) : Prop :=
  ValidExecution image text budget j.batch ∧
  ∃ raw, InputExecution image text budget raw j.batch ∧
    (resume image text (budget - initSteps) raw j = true ↔ observed j tr) ∧
    ((∃ tape, checkJob image text budget tape j = true) ↔ observed j tr)

theorem joined (p : Program image text) (x : Segment image j)
    (limit : initSteps + x.n + 31 ≤ budget) :
    InputExecution image text budget (NC4.Sparse.bytesOf x.tape) j.batch := by
  have execution := run_join (relocate_all p.layout x.tape).1 x.steps
  have bytes := (congrArg (fun f => atPC f enter 32) (run_rom execution)).trans p.exitCode
  obtain ⟨t,run31,stop,h₁,h₂,_⟩ := success_tail x.s x.pc bytes x.aligned5 x.aligned6
  refine ⟨p.inventory,x.tape,initSteps + x.n + 31,t,rfl,limit,run_join execution run31,stop,?_,?_⟩
  · exact h₁.trans ((read_bytes x.s 0).trans (congrArg regs x.digest))
  · have hz : regs (fun _ => 0) = blank := by funext i; fin_cases i <;> rfl
    exact h₂.trans ((read_bytes x.s 32).trans ((congrArg regs x.padding).trans hz))

theorem finish (id : tr.digest = regs key) (statement : tr.statement = regs (outputStatement j.batch))
    (p : Program image text) (x : Segment image j) (limit : initSteps + x.n + 31 ≤ budget) :
    success j image text budget tr := by
  have checked := joined p x limit
  have valid := erase_input checked
  refine ⟨valid,NC4.Sparse.bytesOf x.tape,checked,?_,?_⟩
  · rw [resume_iff p.layout,observed_iff id statement,Nat.add_sub_of_le (by omega : initSteps ≤ budget)]
    exact and_iff_right checked
  · rw [checkJob_iff,observed_iff id statement]
    exact and_iff_right valid

theorem base (c : Checks) (app : Digest) (p : Program image text)
    (mid : Middle c app image budget) (ok : BaseChecked c app (regs (outputStatement j.batch)))
    (id : tr.digest = regs key) (statement : tr.statement = regs (outputStatement j.batch)) :
    success j image text budget tr := by
  obtain ⟨l,program,shapeOf,authenticated⟩ := ok
  obtain ⟨tape,n,s,bound,steps,pc,h5,h6,data,pad⟩ :=
    mid l (outputStatement j.batch) program shapeOf authenticated
  exact finish id statement p ⟨tape,n,s,steps,pc,h5,h6,data,pad⟩ bound

theorem exitOrGap (id : tr.digest = regs key) (statement : tr.statement = regs (outputStatement j.batch))
    (p : Program image text) : gap j image budget ∨ success j image text budget tr := by
  by_cases h : ∃ x : Segment image j, initSteps + x.n + 31 ≤ budget
  · obtain ⟨x,limit⟩ := h
    exact .inr (finish id statement p x limit)
  · exact .inl h

#print axioms joined
#print axioms finish
#print axioms base
#print axioms exitOrGap
end V33.NativeRoute.Execution
