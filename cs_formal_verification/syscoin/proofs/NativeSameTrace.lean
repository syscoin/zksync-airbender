import NativeCounted

/-!
SYSCOIN. Audit choices cannot assign different accumulator states or
openings to the same retained input. The retained encoding can omit
events, so agreement must come from deterministic loop evaluation.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
namespace RetainedEpilogue.Counted
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Walk run_complete)
open NC4.Sidecar.Setup (Cache)
variable {A B : Type} {t : Cache} {v : Iterations A B}

private theorem result {p : NC4.Sidecar.Plan A} {es} {a b : A}
    (x : Walk t p es a) (y : Walk t p es b) : a = b := by
  have eq := (run_complete x false []).symm.trans (run_complete y false [])
  exact congrArg (fun r => r.1) (Option.some.inj eq)

theorem Partition.identical {s w : Slice A B} {us us' : List (Call A)} {bs bs' : List (Call B)}
    (p : Partition t v s us bs) (q : Partition t v w us' bs')
    (same : s.h ++ words false us ++ [s.b] ++ words false bs ++ s.last =
      w.h ++ words false us' ++ [w.b] ++ words false bs' ++ w.last) :
    s = w ∧ us = us' ∧ bs = bs' := by
  obtain ⟨u,tag,b,tail⟩ := p.unique q same
  refine ⟨?_,u,b⟩
  simp only [List.append_assoc] at same
  have head := (List.append_inj same (p.matched.headlen.trans q.matched.headlen.symm)).1
  have ue := p.machineEvents.symm.trans ((congrArg (List.flatMap Call.events) u).trans q.machineEvents)
  have be := p.blakeEvents.symm.trans ((congrArg (List.flatMap Call.events) b).trans q.blakeEvents)
  have first := q.matched.first
  rw [← head,← ue] at first
  have mid := result p.matched.first first
  have second := q.matched.second
  rw [← head,← mid,← tag,← be] at second
  have fin := result p.matched.second second
  simp only [Slice.last, List.append_assoc] at tail
  have last := List.append_cancel_left tail
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at last
  cases s
  cases w
  simp only at head ue mid be fin tag last
  rcases last with ⟨rfl,rfl,rfl⟩
  cases head; cases mid; cases ue; cases tag; cases fin; cases be; rfl

#print axioms Partition.identical
end RetainedEpilogue.Counted
