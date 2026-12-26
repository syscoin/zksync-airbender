import NativeSubmissionWeights

/-!
SYSCOIN. Arithmetic controls only. These are ordered layers satisfying
the family rules, not claims of realizable proofs or wire acceptance.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V33.NativeRoute.Finalized.Submission.Controls
open NativeChain NativeWeights

def least (s : Stage) : Layer :=
  ⟨blank,(families s).map (fun k => (k,mark .it k + mark .machine k))⟩

def terminal (u b : Nat) : Layer := ⟨blank,measuredBins u b⟩

def sample (u b : Nat) : List Layer :=
  [terminal u b,least .bridge,least .unrolled,least .app]

private theorem least_shape (s : Stage) : shape s (least s) := by
  refine ⟨by simp [least,List.map_map,Function.comp_def],?_⟩
  intro k n member
  obtain ⟨x,_,eq⟩ := List.mem_map.mp member
  cases eq
  cases k <;> simp [mark,delegates]

theorem layouts {u b : Nat} (pos : 0 < u) :
    shape (.loop 0) (terminal u b) ∧ shape .bridge (least .bridge) ∧
    shape .unrolled (least .unrolled) ∧ shape .app (least .app) := by
  refine ⟨⟨rfl,?_⟩,least_shape _,least_shape _,least_shape _⟩
  intro k n mem
  simp [terminal,measuredBins,pairBins] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [delegates,pos]

/-- The terminal-only estimate is exact on these minimal inner layouts
for all 21 numerical cases allowed by the local meter. -/
theorem attained {u b : Nat} (pos : 0 < u) (cap : u+b ≤ 6) :
    budget (sample u b) + slack 0 (sample u b) + terminalBonus u b = unpairedCap := by
  have all : ∀ i j : Fin 7, 0 < i.val → i.val+j.val ≤ 6 →
      budget (sample i.val j.val) + slack 0 (sample i.val j.val) + terminalBonus i.val j.val =
      unpairedCap := by decide +kernel
  exact all ⟨u,by omega⟩ ⟨b,by omega⟩ pos cap

/-- The one-slot layout needs the higher cap if we retain the old slack. -/
theorem non_pair :
    (terminal 2 0).bins ≠ pairBins ∧ (expand (terminal 2 0).bins).length = 2 ∧
    budget (sample 2 0) + slack 0 (sample 2 0) + 8891755075756032 = profileCap ∧
    budget (sample 1 1) + slack 0 (sample 1 1) = profileCap ∧
    budget (sample 1 0) + slack 0 (sample 1 0) = unpairedCap ∧
    profileCap < unpairedCap := by
  refine ⟨fun h => ?_,?_⟩
  · have := (measured_pair 2 0).mp h
    omega
  · decide +kernel

#print axioms layouts
#print axioms attained
#print axioms non_pair
end V33.NativeRoute.Finalized.Submission.Controls
