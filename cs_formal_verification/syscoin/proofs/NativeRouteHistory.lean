import NativeRouteHistoryTrace

/-! SYSCOIN. Relate the trace state to a single coherent retained Sysgeth
snapshot. Positive membership needs no assumption on the completeness of
the seek iterator. No information about a discarded journal is required. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V33.NativeRoute.History
open NativeChain.Boundary
open V33.Guest (Buf)

structure Persisted (s : State) (db : Index) : Prop where
  head : db.head = s.head
  floor : db.floor = s.floor
  canonical : ∀ h, db.floor ≤ h → h ≤ db.head → db.canonical h = s.canonical h
  rows : ∀ h, db.floor ≤ h → h ≤ db.head → db.journal h = s.journal h
  refs : ∀ q, db.live (typed q) = s.live (typed q)

abbrev Seek := Buf → (lo : Nat) → Option {height : Nat // lo ≤ height}

/-- Exact in-memory projection. Real durable read correspondence is separate. -/
def snapshot (s : State) (seek : Seek) : Index :=
  ⟨s.head,s.floor,s.canonical,s.journal,s.live,seek⟩

theorem projected (s : State) (seek : Seek) : Persisted s (snapshot s seek) :=
  ⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩

variable {p : Policy} {s : State} {a : List Carrier} {db : Index} {v : View}

theorem live_backed (run : Trace p s a) (stored : Persisted s db)
    (tip : v.height = db.head → db.floor ≤ start db.head) : LiveBacked db v := by
  intro top q pos
  rw [stored.refs,(sound run).counts,total,← stored.head] at pos
  obtain ⟨h,lo,hi,mem⟩ := tally_pos.mp pos
  have le : h ≤ db.head := by omega
  exact ⟨h,lo,le,by rwa [stored.rows h (Nat.le_trans (tip top) lo) le]⟩

theorem accepted_origins (run : Trace p s a) (stored : Persisted s db)
    (kept : db.floor ≤ start v.height) (below : v.height ≤ db.head) :
    AcceptedOrigins db v p.paired p.count p.hash p.bad p.cache p.plan := by
  intro h q le age hit
  have lo := Nat.le_trans kept (((window v.height h).mpr ⟨le,age⟩).1)
  have hi := Nat.le_trans le below
  rw [stored.rows _ lo hi] at hit
  have good := sound run
  have pos : 0 < h := by
    by_contra! nonpos
    rw [show h = 0 by omega,good.empty] at hit
    contradiction
  obtain ⟨b,prior,level,id,mem⟩ := good.published h (by rwa [← stored.head]) q hit
  obtain ⟨auth,xs,cert⟩ := good.certified _ prior
  obtain ⟨x,member,eq⟩ := (cert.keys q).mp mem
  obtain ⟨attached,passed⟩ := cert.passed _ member
  refine ⟨pos,x.wire,?_,?_⟩
  · have src := p.project b _ _ auth attached
    rw [level,id,eq] at src
    rwa [stored.canonical _ lo hi]
  · rwa [eq] at passed

theorem available_of_hit {e : Buf} (hit : readAt db v e = some true) : Available db v := by
  unfold readAt at hit
  split at hit
  · contradiction
  exact Classical.byContradiction (by assumption)

/-- The two premises of parent_origin follow from a successful selected
read, a trace, and correspondence with its retained snapshot. -/
theorem verified_history {active : Bool} {i : Hash} {xs proof : List (BitVec 256)}
    (run : Trace p s a) (stored : Persisted s db)
    (ok : verify p.hash db v active i xs proof) :
    LiveBacked db v ∧ AcceptedOrigins db v p.paired p.count p.hash p.bad p.cache p.plan := by
  obtain ⟨_,_,_,_,_,hit⟩ := verify_shape ok
  obtain ⟨_,_,below,kept⟩ := available_of_hit hit
  exact ⟨live_backed run stored (fun tip => tip ▸ kept),
    accepted_origins run stored kept below⟩

/-- A selected positive read alone, including historical eth_call,
identifies a publication in the retained window and its Core check. -/
theorem hit_origin {q : Hash} (run : Trace p s a) (stored : Persisted s db)
    (hit : readAt db v (typed q) = some true) :
    ∃ h wire, 0 < h ∧ h ≤ v.height ∧ v.height - h < 50001 ∧
      typed q ∈ db.journal h ∧ p.paired h (db.canonical h) wire (typed q) ∧
      RetainedEpilogue.ABI.accepts p.count p.hash p.bad p.cache p.plan wire (typed q) = true := by
  obtain ⟨_,_,below,kept⟩ := available_of_hit hit
  have live := live_backed (v:=v) run stored (fun top => top ▸ kept)
  obtain ⟨_,h,le,age,mem⟩ := positive live hit
  obtain ⟨pos,wire,pair,passed⟩ := accepted_origins (v:=v) run stored kept below h q le age mem
  exact ⟨h,wire,pos,le,age,mem,pair,passed⟩

#print axioms projected
#print axioms live_backed
#print axioms accepted_origins
#print axioms verified_history
#print axioms hit_origin

end V33.NativeRoute.History
