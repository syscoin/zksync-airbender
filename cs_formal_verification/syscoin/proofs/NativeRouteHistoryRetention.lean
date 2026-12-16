import NativeRouteHistory

/-! SYSCOIN. Additional retention facts for the trace initialized at
genesis. A separately migrated legacy database can have a different
history floor and requires its own initialization evidence. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V33.NativeRoute.History
open NativeChain.Boundary

variable {p : Policy} {s : State} {a : List Carrier} {db : Index}

theorem floor_step (m f : Nat) (lower : f ≤ start m) (skip : f ≠ 1) :
    nextFloor f (m+1) ≤ start (m+1) ∧ nextFloor f (m+1) ≠ 1 := by
  unfold start at lower ⊢
  unfold nextFloor
  split at lower <;> split <;> split <;> omega

theorem floor_pop (m f : Nat) (lower : f ≤ start m) (skip : f ≠ 1)
    (restore : 50001 < m → f ≤ m-50001) : f ≤ start (m-1) ∧ f ≠ 1 := by
  unfold start at lower ⊢
  split at lower <;> split <;> omega

/-- Append first prunes at n = 100003, advancing the floor from 0 to 2.
Disconnect below available history requires a different recovery path. -/
theorem retained_window (run : Trace p s a) : s.floor ≤ start s.head ∧ s.floor ≠ 1 := by
  induction run with
  | initial g => exact ⟨Nat.zero_le _,by change (0 : Nat) ≠ 1; decide⟩
  | fresh _ _ _ ih | replay _ _ _ ih | certified _ _ _ ih =>
    exact floor_step _ _ ih.1 ih.2
  | retry _ _ _ _ _ ih => exact ih
  | pop _ _ restore _ ih => exact floor_pop _ _ ih.1 ih.2 restore
  | recover _ n _ kept _ ih =>
    simp only [rebuild]
    split
    · exact ⟨Nat.zero_le _,by decide⟩
    · exact ⟨kept.resolve_left (by assumption),ih.2⟩

theorem expired_retained (run : Trace p s a) (full : 50001 < s.head+1) :
    s.floor ≤ s.head+1-50001 ∧ s.head+1-50001 ≤ s.head := by
  have lower := (retained_window run).1
  unfold start at lower
  split at lower <;> omega

theorem live_all (run : Trace p s a) (stored : Persisted s db) (v : View) :
    LiveBacked db v := by
  apply live_backed run stored
  intro _
  rw [stored.floor,stored.head]
  exact (retained_window run).1

theorem live_iff (run : Trace p s a) (stored : Persisted s db) (q : Hash) :
    0 < db.live (typed q) ↔
      ∃ h, start db.head ≤ h ∧ h ≤ db.head ∧ typed q ∈ db.journal h := by
  constructor
  · exact live_all run stored ⟨db.head,db.canonical db.head⟩ rfl q
  · rintro ⟨h,lo,hi,mem⟩
    have floor : db.floor ≤ start db.head := by
      rw [stored.floor,stored.head]
      exact (retained_window run).1
    rw [stored.refs,(sound run).counts,total,← stored.head]
    rw [stored.rows _ (Nat.le_trans floor lo) hi] at mem
    exact tally_pos.mpr ⟨h,lo,by omega,mem⟩

#print axioms retained_window
#print axioms expired_retained
#print axioms live_all
#print axioms live_iff

end V33.NativeRoute.History
