import NativeFinalizedLink
import NativeRouteHistoryRetention

/-! SYSCOIN. A distinct sufficient condition for the second read. If a
certified finalized hit remains within the live window on a forward chain
extension and the later lookup is at that head, no completeness assumption
on a historical seek is necessary. No liveness statement is made across a
fork, a missing row, or a receipt that has aged out. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf keccak key outputStatement receiptId)
open NativeChain.Boundary (Hash typed)
open History

theorem head_after (s : State) (suffix : List Carrier) :
    (suffix.foldl advance s).head = s.head + suffix.length := by
  induction suffix generalizing s with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    change s.head + 1 + rest.length = _
    omega

theorem same_row (suffix : List Carrier) {s : State} {h : Nat} (before : h ≤ s.head)
    (recent : (suffix.foldl advance s).head - h < 50001) :
    (suffix.foldl advance s).journal h = s.journal h ∧
    (suffix.foldl advance s).canonical h = s.canonical h := by
  induction suffix generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b rest ih =>
    rw [List.foldl_cons] at recent ⊢
    have next : h ≤ (advance s b).head := Nat.le_succ_of_le before
    obtain ⟨row,canonical⟩ := ih next recent
    rw [head_after] at recent
    change s.head + 1 + rest.length - h < 50001 at recent
    have low := ((window (s.head+1) h).mpr ⟨next,by omega⟩).1
    rw [row,canonical]
    refine ⟨retained s.journal _ h b.row low (by omega),?_⟩
    simp [advance,show h ≠ s.head + 1 by omega]

variable {policy : Policy} {state : State} {archive : List Carrier} {db : Index}
    {v : View} {q : Hash} {h : Nat}

theorem state_row (stored : Persisted state db) (access : Available db v)
    (le : h ≤ v.height) (age : v.height - h < 50001)
    (row : typed q ∈ db.journal h) :
    h ≤ state.head ∧ typed q ∈ state.journal h ∧ db.canonical h = state.canonical h := by
  have lo := Nat.le_trans access.2.2.2 ((window v.height h).mpr ⟨le,age⟩).1
  have hi := Nat.le_trans le access.2.2.1
  rw [stored.rows h lo hi] at row
  exact ⟨stored.head ▸ hi,row,stored.canonical h lo hi⟩

theorem tip_hit (suffix : List Carrier) (published : typed q ∈ state.journal h)
    (before : h ≤ state.head) (run : Trace policy (suffix.foldl advance state) archive)
    (stored : Persisted (suffix.foldl advance state) db)
    (tip : v.height = db.head) (nonzero : v.block ≠ 0)
    (id : db.canonical db.head = v.block) (recent : db.head - h < 50001) :
    db.canonical h = state.canonical h ∧ readAt db v (typed q) = some true := by
  have upper : h ≤ db.head := by rw [stored.head,head_after]; omega
  have low := ((window db.head h).mpr ⟨upper,recent⟩).1
  have kept : db.floor ≤ start db.head := by
    rw [stored.floor,stored.head]
    exact (retained_window run).1
  obtain ⟨r,c⟩ := same_row suffix before (by rwa [← stored.head])
  have lo := Nat.le_trans kept low
  have yes : Available db v := by
    unfold Available
    rw [tip]
    exact ⟨nonzero,id,Nat.le_refl _,kept⟩
  have live : 0 < db.live (typed q) := by
    apply (live_iff run stored q).mpr
    refine ⟨h,low,upper,?_⟩
    rwa [stored.rows h lo upper,r]
  refine ⟨(stored.canonical h lo upper).trans c,?_⟩
  rw [readAt,ite_eq_right (not_not.mpr yes),ite_eq_left tip,decide_eq_true live]

/-- A later, independent query is justified at this height only if its
snapshot corresponds to a forward extension and still covers the carrier. -/
def Carries (policy : Policy) (s : State) (h : Nat) (a : Deployment)
    (old : Stored) (p : Pending) : Prop :=
  ∀ (suffix archive : List Carrier) (last : Index) (tx : Context),
    Trace policy (suffix.foldl advance s) archive →
    Persisted (suffix.foldl advance s) last →
    tx.number = last.head + 1 → tx.parent ≠ 0 →
    last.canonical last.head = tx.parent → tx.active = true → last.head - h < 50001 →
    last.canonical h = s.canonical h ∧ execution last tx a.diamond old p = some true

theorem carrier (r : Provider) (a : Deployment) (c : Context) (old : Stored) (p : Pending)
    (hash : policy.hash = keccak)
    (run : Trace policy state archive) (stored : Persisted state db)
    (go : eligible a.diamond old p)
    (yes : checkAt r a db c (server old p configHash) = some true) :
    let entry := typed (receiptId (guestBatch old p))
    Configured r a (selected c) ∧
    ∃ h wire, 0 < h ∧ h ≤ c.number ∧ c.number - h < 50001 ∧ entry ∈ db.journal h ∧
      db.canonical h = state.canonical h ∧ policy.paired h (db.canonical h) wire entry ∧
      RetainedEpilogue.ABI.accepts policy.count keccak policy.bad policy.cache policy.plan
        wire entry = true ∧ Carries policy state h a old p := by
  have hit := yes
  rw [server_statement,ready] at hit
  obtain ⟨cfg,_,_,read⟩ := hit
  obtain ⟨height,wire,pos,le,age,row,pair,passed⟩ := hit_origin run stored read
  obtain ⟨before,member,id⟩ := state_row stored (available_of_hit read) le age row
  rw [hash] at passed
  refine ⟨cfg,height,wire,pos,le,age,row,id,pair,passed,?_⟩
  intro suffix known last tx continued memory next nonzero canonical on recent
  have tip : (prior tx).height = last.head := by simp [prior,next]
  obtain ⟨unchanged,newRead⟩ :=
    tip_hit suffix member before continued memory tip nonzero canonical recent
  refine ⟨unchanged,?_⟩
  rw [later r a db last c tx old p go yes,ite_eq_left on,newRead]

#print axioms head_after
#print axioms same_row
#print axioms state_row
#print axioms tip_hit
#print axioms carrier
end V33.NativeRoute.Finalized
