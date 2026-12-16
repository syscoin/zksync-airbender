import NativeRouteHistoryRetention

/-! SYSCOIN. Construct a fresh publication, disconnect and exact replay
from one set of checked bytes. Equal live counts permit replay even when
an older history row was permanently retired by the first append. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace V33.NativeRoute.History
open NativeChain.Boundary
open V33.Guest (Buf)

variable {p : Policy} {s : State} {a : List Carrier} {b : Carrier}

theorem fits (run : Trace p s a) : Fits s := by
  induction run with
  | initial g => exact ⟨by change 0 < 2^64; decide,fun _ => by change 0 < 2^64; decide⟩
  | fresh _ link _ _ | replay _ link _ _ | certified _ link _ _ => exact link.fits
  | retry _ _ _ _ _ ih => exact ih
  | pop _ _ _ ok _ | recover _ _ _ _ ok _ => exact ok

theorem edge_same (j : Journal) (row : Row) (n : Nat) (e : Buf) :
    edge (write j n row) n e = edge j n e ∧
    edge (erase (write j n row) n) n e = edge j n e := by
  by_cases full : 50001 < n
  · have lt : n-50001 ≠ n := by omega
    have keep : ¬(100002 < n ∧ n-50001 = n-100002) := by omega
    simp [edge,full,erase,lt,write,retire,keep]
  · simp [edge,full]

theorem rollback_live (run : Trace p s a) (b : Carrier) (e : Buf) :
    (rewind (advance s b)).live e = s.live e := by
  have prior := (add_count s.journal s.head b.row e (sound run).empty).1
  rw [← (sound run).counts] at prior
  simp only [rewind,advance,(edge_same s.journal b.row (s.head+1) e).1]
  rw [show write s.journal (s.head+1) b.row (s.head+1) = b.row by simp [write]]
  omega

theorem replay_live (run : Trace p s a) (b : Carrier) (e : Buf) :
    (advance (rewind (advance s b)) b).live e = (advance s b).live e := by
  change (rewind (advance s b)).live e -
    edge (erase (write s.journal (s.head+1) b.row) (s.head+1)) (s.head+1) e +
    b.row.count e = _
  rw [rollback_live run b e,(edge_same _ _ _ _).2]
  rfl

theorem restore_available (s : State) (b : Carrier) (run : Trace p s a)
    (full : 50001 < (advance s b).head) :
    (advance s b).floor ≤ (advance s b).head - 50001 := by
  change 50001 < s.head+1 at full
  have retained := (expired_retained run full).1
  change nextFloor s.floor (s.head+1) ≤ s.head+1-50001
  unfold nextFloor
  split <;> omega

/-- This is a constructive trace, with no separate historical certificate.
The final connect uses Trace.replay and the original checked carrier. -/
theorem replay_after_pop {xs : List Input}
    (run : Trace p s a) (link : Extends p s b) (passed : Checked p b xs) :
    Trace p (advance (rewind (advance s b)) b) (b::a) := by
  have added := Trace.fresh run link passed
  have undo : Fits (rewind (advance s b)) :=
    ⟨(fits run).1,fun e => by rw [rollback_live run]; exact (fits run).2 e⟩
  have popped := Trace.pop added (Nat.zero_lt_succ _) (restore_available s b run) undo
  have parent : b.predecessor = (rewind (advance s b)).canonical (rewind (advance s b)).head := by
    simpa [advance,rewind] using link.parent
  have again : Fits (advance (rewind (advance s b)) b) :=
    ⟨link.fits.1,fun e => by rw [replay_live run]; exact link.fits.2 e⟩
  have ext : Extends p (rewind (advance s b)) b :=
    ⟨link.next,link.started,link.position,parent,link.nonzero,link.auth,link.enabled,again⟩
  exact Trace.replay popped ext (List.mem_cons_self ..)

/-- The replayed positive tip is observable through the exact tagged read.
No seek-completeness, collision or additional sidecar check premise. -/
theorem replay_hit {xs : List Input} {q : Hash}
    (run : Trace p s a) (link : Extends p s b) (passed : Checked p b xs)
    (mem : q ∈ b.keys) (seek : Seek) :
    let s' := advance (rewind (advance s b)) b
    readAt (snapshot s' seek) ⟨b.height,b.nevm⟩ (typed q) = some true := by
  let s' := advance (rewind (advance s b)) b
  let db := snapshot s' seek
  have after := replay_after_pop run link passed
  have head : b.height = db.head := link.next
  have canon : db.canonical b.height = b.nevm := by
    change s'.canonical b.height = _
    rw [link.next]
    simp [s',advance,rewind]
  have kept : db.floor ≤ start b.height := head.symm ▸ (retained_window after).1
  have visible : Available db ⟨b.height,b.nevm⟩ :=
    ⟨link.nonzero,canon,Nat.le_of_eq head,kept⟩
  have hit : typed q ∈ db.journal db.head := by
    change typed q ∈ s'.journal s'.head
    simpa [s',advance,write] using (typed_row b q).mpr mem
  have pos : 0 < db.live (typed q) := by
    apply (live_iff after (projected s' seek) q).mpr
    have hi : start db.head ≤ db.head := by unfold start; split <;> omega
    exact ⟨db.head,hi,le_rfl,hit⟩
  change readAt db ⟨b.height,b.nevm⟩ (typed q) = some true
  rw [readAt,ite_eq_right (not_not.mpr visible),ite_eq_left head,decide_eq_true pos]

#print axioms rollback_live
#print axioms replay_live
#print axioms replay_after_pop
#print axioms replay_hit

end V33.NativeRoute.History
