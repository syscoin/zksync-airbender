import GuestMetadataFields
import GuestJobSegment

/-!
SYSCOIN. The complete job bytes select the same boot, observed first
fields, unread suffix and remaining bounded run. The checkpoint precedes
the block hashes. It makes no assertion of successful block execution.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V33.Guest.Metadata
open RV V33.Guest.Exit V33.Guest.Boot
open V33.NativeRoute.Execution (Segment)
open NC4.Sparse (bytesOf wordsOf words_bytes)

variable {image text : ByteArray} {raw : Buf} {f : Fields} {rest : List Word}
variable {budget : Nat} {b : Batch} {j : Job}

theorem drop_bytes (k : Nat) (ws : List Word) :
    (bytesOf ws).drop (4*k) = bytesOf (ws.drop k) := by
  induction k generalizing ws with
  | zero => simp
  | succ k ih =>
    cases ws with
    | nil => simp [bytesOf]
    | cons w ws =>
      change ((NC4.Sparse.le w ++ bytesOf ws).drop (4*(k+1))) = bytesOf (ws.drop k)
      rw [Nat.mul_succ,Nat.add_comm,← List.drop_drop]
      exact ih ws

theorem remaining (ok : metadataOK image) (src : JobTape.splitInput raw = some (reply f rest)) :
    bytesOf (afterFields image f rest).input = raw.drop 196 ∧
    readFields (afterFields image f rest) = (0x2f154,2102,0,List.ofFn f) := by
  obtain ⟨_,left,info⟩ := read_metadata ok f rest
  refine ⟨?_,info⟩
  rw [left,← JobTape.split_iff.mp src,show 196 = 4*49 by rfl,drop_bytes]
  have h : 49 = batchHeader.length + (1 + ((List.ofFn f).length + 1)) := by
    rw [List.length_ofFn]; rfl
  rw [h,← List.drop_drop,List.drop_left,reply,← List.drop_drop]
  simp only [List.drop_succ_cons,List.drop_zero]
  rw [← List.drop_drop,List.drop_left]
  rfl

/-- An exact characterization of the remaining requirement for the
independent application output on the supplied tape. -/
theorem input_iff (ok : metadataOK image) (src : JobTape.splitInput raw = some (reply f rest)) :
    InputExecution image text budget raw b ↔
    Group4.Guest.accepts image text = true ∧
      ∃ n t, 76538 + n ≤ budget ∧
        Exit.run n (afterFields image f rest) = some t ∧ fullOutput t b := by
  have chosen := JobTape.split_iff.mp src
  have r := from_boot ok f rest
  constructor
  · rintro ⟨inv,tape,k,u,bytes,le,ran,post⟩
    have same := congrArg wordsOf (bytes.trans chosen.symm)
    rw [words_bytes,words_bytes,Option.some.injEq] at same
    subst tape
    have pc : (afterFields image f rest).pc = 0x2f154 :=
      congrArg Prod.fst (read_metadata ok f rest).2.2
    obtain ⟨n,eq,steps⟩ := past_cut r (by rw [pc]; decide) ran post
    exact ⟨inv,n,u,eq ▸ le,steps,post⟩
  · rintro ⟨inv,n,t,le,steps,post⟩
    exact ⟨inv,batchHeader ++ reply f rest,76538+n,t,chosen,le,run_join r steps,post⟩

/-- Preserve the identical pre-exit segment, including the final
registers and output buffers required by the parent route. -/
theorem segment (p : NativeRoute.Execution.Program image text) (ok : metadataOK image)
    (x : Segment image j) (same : bytesOf x.tape = raw)
    (src : JobTape.splitInput raw = some (reply f rest)) :
    ∃ n, x.n = 840 + n ∧ Exit.run n (afterFields image f rest) = some x.s := by
  have tape := congrArg wordsOf (same.trans (JobTape.split_iff.mp src).symm)
  rw [words_bytes,words_bytes,Option.some.injEq] at tape
  have ran := run_join (relocate_all p.layout x.tape).1 x.steps
  rw [tape] at ran
  have ready := from_boot ok f rest
  by_cases enough : 840 ≤ x.n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le enough
    have elapsed : initSteps+x.n = 76538+k := by unfold initSteps; omega
    rw [elapsed,run_append,ready,Option.bind_some] at ran
    exact ⟨k,hk,ran⟩
  have order : initSteps+x.n ≤ 76538 := by unfold initSteps; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le order
  rw [hk,run_append,ran,Option.bind_some] at ready
  have floor := JobTape.exit_floor p x ready
  have pc : (afterFields image f rest).pc = 0x2f154 :=
    congrArg Prod.fst (read_metadata ok f rest).2.2
  rw [pc] at floor
  exact absurd floor (by decide)

#print axioms drop_bytes
#print axioms remaining
#print axioms input_iff
#print axioms segment
end V33.Guest.Metadata
