import GuestJobTape
import NativeExecution

/-!
SYSCOIN. The first 378 instructions after relocation belong to the
same bounded segment as the later exit buffers. Reaching the earlier
header PC via the exit tail is impossible because each exit instruction
advances by four bytes and the terminal instruction loops on itself.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace V33.Guest.JobTape
open RV V33.Guest.Exit V33.Guest.Boot
open V33.NativeRoute.Execution (Segment)

variable {image text : ByteArray} {s t : State} {n : Nat} {j : Job}

theorem progress (ms : List Move)
    (decodedOk : (atPC s.rom s.pc (ms.length+1)).map RV.decode = decoded ms)
    (bound : s.pc.toNat + 4*(ms.length+1) ≤ ROM_END)
    (count : n ≤ ms.length) (ran : Exit.run n s = some t) : s.pc.toNat ≤ t.pc.toNat := by
  induction ms generalizing s n with
  | nil =>
    have zero : n = 0 := by simpa using count
    rw [zero,Exit.run,Option.some.injEq] at ran
    rw [ran]
  | cons m ms ih =>
    cases n with
    | zero =>
      rw [Exit.run,Option.some.injEq] at ran
      rw [ran]
    | succ n =>
      simp only [List.length_cons, atPC, List.map_cons, decoded,
        List.cons_append, List.cons.injEq] at decodedOk
      rw [List.length_cons] at bound count
      rw [Exit.run,Option.bind_eq_some_iff] at ran
      obtain ⟨u,step,more⟩ := ran
      have eq := Exit.one (m := m) (inherited decodedOk.1 step)
      subst u
      have pc : (m.act s).pc.toNat = s.pc.toNat + 4 := by
        rw [(Exit.nextPC s m).1,BitVec.toNat_add]
        unfold ROM_END at bound
        change (s.pc.toNat + 4) % 2^32 = s.pc.toNat + 4
        omega
      have ok : (atPC (m.act s).rom (m.act s).pc (ms.length+1)).map RV.decode = decoded ms := by
        rw [(Exit.nextPC s m).1,(Exit.nextPC s m).2]
        exact decodedOk.2
      have laterPC := ih ok (by omega) (by omega) more
      omega

theorem exit_floor (p : V33.NativeRoute.Execution.Program image text)
    (x : Segment image j) (ran : Exit.run n x.s = some t) : enter.toNat ≤ t.pc.toNat := by
  have prefixRun := run_join (relocate_all p.layout x.tape).1 x.steps
  have words := (congrArg (fun rom => atPC rom enter 32) (run_rom prefixRun)).trans p.exitCode
  rcases le_total n 31 with first | later
  · have decode : (atPC x.s.rom x.s.pc (moves.length+1)).map RV.decode = decoded moves := by
      rw [x.pc,show moves.length+1 = 32 by rfl,words,exact_decode]
    rw [← x.pc]
    exact progress moves decode (by rw [x.pc]; decide) first ran
  obtain ⟨u,steps,stop,_⟩ := success_tail x.s x.pc words x.aligned5 x.aligned6
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le later
  rw [eq,run_append,steps,Option.bind_some] at ran
  rw [(hold stop k ran).1,stop.1]
  decide

theorem factor (p : V33.NativeRoute.Execution.Program image text) (ok : headerOK image)
    (x : Segment image j) {rest : List Word} (same : x.tape = batchHeader ++ rest) :
    ∃ k, x.n = 378+k ∧ Exit.run k (afterHeader image rest) = some x.s := by
  have ran := run_join (relocate_all p.layout x.tape).1 x.steps
  rw [same] at ran
  obtain ⟨head,_,decodedState⟩ := read_config ok rest
  by_cases enough : 378 ≤ x.n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le enough
    have elapsed : initSteps+x.n = 76076+k := by unfold initSteps; omega
    rw [elapsed,run_append,head,Option.bind_some] at ran
    exact ⟨k,hk,ran⟩
  have order : initSteps+x.n ≤ 76076 := by unfold initSteps; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le order
  rw [hk,run_append,ran,Option.bind_some] at head
  have floor := exit_floor p x head
  simp only [decodedHeader,Bool.and_eq_true,beq_iff_eq] at decodedState
  rw [decodedState.1.1.1.1.1.1.1.1.1] at floor
  exact absurd floor (by decide)

#print axioms progress
#print axioms exit_floor
#print axioms factor
end V33.Guest.JobTape
