import NativeSubmissionWeights

/-! SYSCOIN. Same terminal estimate on any accepted loop, with no sidecar
or callback-count limit needed. Counts here come from the last layer. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeWeights

variable {c : Checks} {s : Stage} {ls rest : List Layer} {last : Layer}
    {out : Receipt} {seen : List Image} {k : Nat}

private theorem prior_machines (a : Accepted c s ls out seen)
    (stage : s = .loop k) (order : ls = last :: rest) :
    0 < inLayer .machine last ∧ k+1 ≤ occurrences .machine rest := by
  cases a with
  | app => cases stage
  | @step t _ _ _ _ _ _ _ _ prior layout =>
    cases order
    have floor := (role_minima prior).2
    rw [stage] at layout
    have count : (minima t).2 = k+1 := by
      cases t <;> simp [Stage.next,minima] at stage ⊢ <;> omega
    rw [count] at floor
    exact ⟨machine_role layout (List.mem_cons_self ..),floor⟩

theorem accepted_terminal_price
    (a : Accepted c (.loop k) (last :: rest) out seen) :
    let u := inLayer .machine last
    let b := inLayer .blake last
    let price := budget (last :: rest) + slack k (last :: rest)
    price + terminalBonus u b ≤ unpairedCap ∧
      (2 ≤ u+b → price ≤ profileCap) := by
  intro u b price
  obtain ⟨pos,inner⟩ := prior_machines a rfl rfl
  have exactCost := accepted_price a
  have credit : terminalBonus u b ≤ bonus k (last :: rest) := by
    obtain ⟨_,dm,db,_⟩ := deltas
    rw [terminalBonus,bonus,dm,db,occurrences_cons .machine,occurrences_cons .blake]
    dsimp only [u,b]
    omega
  constructor
  · rw [← exactCost]
    exact Nat.add_le_add_left credit price
  · intro two
    exact (NativeWeights.price_iff exactCost).mpr
      (Nat.le_trans ((terminal_iff pos).mpr two) credit)

#print axioms accepted_terminal_price
end V33.NativeRoute.Finalized.Submission
