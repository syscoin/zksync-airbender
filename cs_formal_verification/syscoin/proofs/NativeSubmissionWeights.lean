import NativeSubmissionTrace
import NativeWeightsExact

/-!
SYSCOIN. Terminal callbacks from one Replay, followed by the charged
layers of its selected child occurrence. The child still needs an
accepted projection. The measured counts need no extra pair assumption.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary NativeWeights
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified.Statement
attribute [local irreducible] Pinned.digest

variable {tr : NC4.Sidecar.Receipt Receipt} {sl : CompleteSlice}
  {us : List (Call Main)} {bl : List (Call Totals)} {r n k : Nat}
  {K : Type} {p : Projection K} {node : K} {c : Checks}

def measuredBins (u b : Nat) : List (Ledger.Kind × Nat) :=
  (.unified_reduced_machine,u) :: (.blake2_with_extended_control,b) :: pairBins.drop 2

theorem measured_pair (u b : Nat) :
    measuredBins u b = pairBins ↔ u = 1 ∧ b = 1 := by
  simp [measuredBins,pairBins]

theorem Replay.bins (a : Replay tr sl us bl r n k) :
    (layer Pinned.digest sl.h sl.b).bins = measuredBins us.length bl.length := by
  rw [a.calls.machineCount,a.calls.blakeCount]
  rfl

theorem Replay.pair_iff (a : Replay tr sl us bl r n k) :
    (layer Pinned.digest sl.h sl.b).bins = pairBins ↔ us.length = 1 ∧ bl.length = 1 := by
  rw [a.bins,measured_pair]

private theorem counted {l : Layer} {u b : Nat} (h : l.bins = measuredBins u b) :
    inLayer .machine l = u ∧ inLayer .blake l = b ∧ (expand l.bins).length = u+b := by
  unfold inLayer
  rw [bin_sum,bin_sum,expand_length,h]
  simp [measuredBins,pairBins,mark]

private theorem earlier {ls : List Layer} {out : Receipt} {seen : List Image}
    (pos : 0 < r) (h : Accepted c (prev (r-1)) ls out seen) :
    2 ≤ occurrences .it ls ∧ r ≤ occurrences .machine ls ∧ ls.length = r+2 := by
  have roles := role_minima h
  have depth := h.depth
  rw [prev_state] at depth
  have values : minima (prev (r-1)) = (2,r) := by
    cases r with
    | zero => omega
    | succ j => cases j <;> rfl
  rw [values] at roles
  simp [NC1.depth,NC1.bits] at depth
  exact ⟨roles.1,roles.2,by omega⟩

theorem Replay.path_price (a : Replay tr sl us bl r n k)
    (prior : Accepted c (prev (r-1)) (layers p 10 node) (child sl.h) (images p 10 node)) :
    let ls := Root.path p node Pinned.digest sl
    (NativeChain.components ls).length = n ∧ ls.length = r+3 ∧
    r + us.length ≤ occurrences .machine ls ∧ bl.length ≤ occurrences .blake ls ∧
    budget ls + slack (r-1) ls + bonus (r-1) ls = unpairedCap := by
  intro ls
  have pos := a.final.1
  obtain ⟨it,machine,depth⟩ := earlier pos prior
  obtain ⟨localU,localB,localN⟩ := counted a.bins
  have inherited := (Prod.mk.inj (Option.some.inj (prior.decoded.symm.trans a.inherited))).2
  have count : (NativeChain.components ls).length = n := by
    change (expand (layer Pinned.digest sl.h sl.b).bins ++
      NativeChain.components (layers p 10 node)).length = n
    rw [List.length_append,localN,inherited,a.charge]
    omega
  have size : ls.length = r+3 := by
    rw [show ls = _ :: layers p 10 node from rfl,List.length_cons,depth]
  have hi : 2 ≤ occurrences .it ls := by
    rw [show ls = _ :: layers p 10 node from rfl,occurrences_cons]
    omega
  have hm : r + us.length ≤ occurrences .machine ls := by
    rw [show ls = _ :: layers p 10 node from rfl,occurrences_cons,localU]
    omega
  have hb : bl.length ≤ occurrences .blake ls := by
    rw [show ls = _ :: layers p 10 node from rfl,occurrences_cons,localB]
    omega
  have nonzero := a.size.suffixCount
  refine ⟨count,size,hm,hb,exact_price (by omega) ?_ hi (by omega)⟩
  rw [count]
  exact a.bounds.2.2.2

/-- Credit above the old slack guaranteed by the terminal counts alone.
Only one BLAKE can be new credit because slack already pays for the rest. -/
def terminalBonus (u b : Nat) :=
  (u-1) * delta .unified_reduced_machine +
  min b 1 * delta .blake2_with_extended_control

theorem terminal_iff {u b : Nat} (positive : 1 ≤ u) :
    delta .blake2_with_extended_control ≤ terminalBonus u b ↔ 2 ≤ u+b := by
  obtain ⟨_,dm,db,_⟩ := deltas
  rw [terminalBonus,dm,db]
  omega

/-- A count increment of two by itself does not identify the pair. -/
theorem Replay.pair_count (a : Replay tr sl us bl r n k) :
    (layer Pinned.digest sl.h sl.b).bins = pairBins ↔ n = k+2 ∧ 0 < bl.length := by
  rw [a.pair_iff]
  have pos := a.size.suffixCount
  have sum := a.charge
  omega

theorem Replay.completed_price {approved : Image} (a : Replay tr sl us bl r n k)
    (completed : Root.exactCharge c p node Pinned.digest sl approved r n tr.answer) :
    let ls := Root.path p node Pinned.digest sl
    let price := budget ls + slack (r-1) ls
    price + terminalBonus us.length bl.length ≤ unpairedCap ∧
    (price ≤ profileCap ↔ delta .blake2_with_extended_control ≤ bonus (r-1) ls) ∧
    (k+2 ≤ n → price ≤ profileCap) := by
  intro ls price
  obtain ⟨_,_,hm,hb,exactCost⟩ := a.path_price completed.2.1
  have positive := a.size.suffixCount
  have starts := a.final.1
  have credit : terminalBonus us.length bl.length ≤ bonus (r-1) ls := by
    obtain ⟨_,dm,db,_⟩ := deltas
    rw [terminalBonus,bonus,dm,db]
    change r + us.length ≤ occurrences .machine ls at hm
    change bl.length ≤ occurrences .blake ls at hb
    omega
  have iffPrice := NativeWeights.price_iff exactCost
  refine ⟨?_,iffPrice,?_⟩
  · rw [← exactCost]
    exact Nat.add_le_add_left credit price
  · intro two
    apply iffPrice.mpr
    apply Nat.le_trans _ credit
    apply (terminal_iff (Nat.le_trans positive.1 positive.2)).mpr
    have charge := a.charge
    omega

/-- Conditional telescope on this same occurrence. This still needs
coverage of each call, the reduction steps and a justified residual. -/
theorem Replay.measured_steps {approved : Image} {es : List Estimate} {total extra : Nat}
    (a : Replay tr sl us bl r n k)
    (completed : Root.exactCharge c p node Pinned.digest sl approved r n tr.answer)
    (covered : Covered (Root.path p node Pinned.digest sl) es)
    (steps : Steps (timeline es) total extra)
    (other : let ls := Root.path p node Pinned.digest sl
             extra ≤ Ledger.target - unpairedCap + slack (r-1) ls + bonus (r-1) ls) :
    (timeline es).length = 3 + r + n ∧ total ≤ Ledger.target := by
  obtain ⟨size,depth,_,_,eq⟩ := a.path_price completed.2.1
  refine ⟨?_,?_⟩
  · rw [covered.length,size,depth,Nat.add_comm r 3]
  · have admissible : unpairedCap ≤ Ledger.target := by decide +kernel
    have chain := steps.telescope
    rw [timeline_sum] at chain
    have limit := covered.le
    dsimp only at other
    omega

#print axioms measured_pair
#print axioms Replay.pair_iff
#print axioms Replay.path_price
#print axioms terminal_iff
#print axioms Replay.pair_count
#print axioms Replay.completed_price
#print axioms Replay.measured_steps
end V33.NativeRoute.Finalized.Submission
