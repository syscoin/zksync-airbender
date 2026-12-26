import NativeFinalizedBatch

/-! SYSCOIN. Connection to NativeRoute.verify at the actual parent view.
This composes model functions on the direct singleton branch only.
No assumption that a selected eth_call and a later execution see the
same block or even the same result is used by execution_iff. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf keccak key outputStatement receiptId)
open NativeChain.Boundary (typed)

def eligible (d : Address) (old : Stored) (p : Pending) :=
  d ≠ 0 ∧ old.number.toNat + 1 = p.number.toNat

/-- Projection to the verifier response, conditional on submission,
admission of the records and dispatch to the stated adapter. -/
def execution (db : Index) (tx : Context) (d : Address) (old : Stored) (p : Pending) :=
  let candidate := prepare d old p configHash (outputStatement (guestBatch old p))
  let invokeAt := candidate.bind (eraCall d (wide p.number) (wide p.number))
  invokeAt.bind (result keccak db (prior tx) tx.active key)

theorem dispatch (db : Index) (tx : Context) (d : Address) (old : Stored) (p : Pending)
    (go : eligible d old p) :
    execution db tx d old p =
      result keccak db (prior tx) tx.active key (direct (outputStatement (guestBatch old p))) := by
  have args := on_checked_statement d old p
  dsimp only at args
  unfold eligible at go
  rw [execution,args,ite_eq_left go,Option.bind_some]

theorem execution_iff (db : Index) (tx : Context) (d : Address) (old : Stored) (p : Pending) :
    execution db tx d old p = some true ↔
      eligible d old p ∧
      verify keccak db (prior tx) tx.active key [uint (outputStatement (guestBatch old p))] [] := by
  by_cases go : eligible d old p
  · rw [dispatch _ _ _ _ _ go,success,and_iff_right go]
  · have args := on_checked_statement d old p
    dsimp only at args
    unfold eligible at go
    rw [execution,args,ite_eq_right go,Option.bind_none]
    exact iff_of_false (by simp) (fun h => go h.1)

/-- The same selected view and activation suffice for *all three* values.
This is an identity for two views of a single snapshot. -/
theorem same_view (r : Provider) (a : Deployment) (db : Index) (c tx : Context)
    (old : Stored) (p : Pending) (go : eligible a.diamond old p)
    (configured : Configured r a (selected c))
    (block : prior tx = selected c) (activation : tx.active = c.active) :
    execution db tx a.diamond old p =
      checkAt r a db c (server old p configHash) := by
  rw [dispatch _ _ _ _ _ go,block,activation,checkAt,server_statement,
    ite_eq_left ((preflight_iff _ _ _).mpr configured)]

/-- A positive finalized result supplies a nonzero ID, not a subsequent
index hit. This equation explicitly identifies the remaining observation. -/
theorem later (r : Provider) (a : Deployment) (first last : Index) (c tx : Context)
    (old : Stored) (p : Pending) (go : eligible a.diamond old p)
    (yes : checkAt r a first c (server old p configHash) = some true) :
    execution last tx a.diamond old p =
      if tx.active then readAt last (prior tx) (typed (receiptId (guestBatch old p))) else none := by
  rw [server_statement] at yes
  have nz := ((ready _ _ _ _ _).mp yes).2.1
  rw [dispatch _ _ _ _ _ go,exact_result]
  exact nonzero_result last (prior tx) tx.active nz

#print axioms dispatch
#print axioms execution_iff
#print axioms same_view
#print axioms later
end V33.NativeRoute.Finalized
