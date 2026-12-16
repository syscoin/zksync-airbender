import GuestBridge
import NativeRouteAcceptance

/-!
SYSCOIN. This join separates a missing projected invocation from a failed
opening within an admitted invocation. It concerns one branch and one call.
The step limit is independent of the program and component ceilings.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace V33.NativeRoute
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue RetainedEpilogue.Counted
open V33.Guest (Buf regs regs_bytes abi_input outputStatement key keccak receiptId)
open V33.Guest.Exit

/-- The base CPU has no recursion identity in the upper eight words. The
final receipt uses the recursion identity when forming the query. -/
def observed (j : Job) (r : Receipt) : Prop :=
  j.statement = NC4.Sparse.bytesOf (List.ofFn r.statement) ∧
  j.cpu = List.ofFn r.statement ++ List.ofFn blank ∧
  j.receipt = typed (keccak (payload r.digest r.statement))

theorem observed_iff {j : Job} {r : Receipt}
    (id : r.digest = regs key) (out : r.statement = regs (outputStatement j.batch)) :
    observed j r ↔ j.matches := by
  rw [observed,id,out,regs_bytes,abi_input]
  rfl

/-- No admitted root is assumed. A matching invocation must be exhibited or
its absence must remain a separate outcome. The registration, projection
and memory-to-instruction obligations are explicit. -/
theorem parent_guest {A B K : Type} {iters : Iterations A B} {c : Checks}
    {digest : Words → Digest} {bits : Nat} {t : Cache} {bad : Word → Word}
    {db : Index} {ctx : Context} {paired : Paired} {j : Job}
    {image text : ByteArray} {budget : Nat} {app unrolled bridge unified : Digest}
    (p : Projection K)
    (platform : 32 ≤ bits) (limit : ABI.LocalBounds t iters)
    (live : LiveBacked db (prior ctx))
    (origin : AcceptedOrigins db (prior ctx) paired (machine bits) keccak bad t (terminalPlan iters c digest))
    (ok : verify keccak db (prior ctx) ctx.active key [uint (outputStatement j.batch)] [])
    (expected : regs key = c.hash (trusted app unrolled bridge unified))
    (inventory : Group4.Guest.accepts image text = true)
    (words : atPC (Group4.Guest.rom image) enter 32 = code)
    (extract : ExtractPrefix c app image budget) :
    ∃ h bs tr, 0 < h ∧ h < ctx.number ∧ ctx.number - h ≤ 50001 ∧
      paired h (db.canonical h) bs (typed (receiptId j.batch)) ∧
      checked t (terminalPlan iters c digest) keccak bs (typed (receiptId j.batch)) tr ∧
      (Different keccak tr.answer (regs key) (regs (outputStatement j.batch)) ∨
       (¬ ∃ root, p.admitted root ∧ p.receipt root = tr.answer) ∨
       ∃ root, p.admitted root ∧ p.receipt root = tr.answer ∧
        (Missing c p root ∨ Collision c (trusted app unrolled bridge unified) p root ∨
         ∃ artifact count, Complete c (trusted app unrolled bridge unified) p root artifact count ∧
           count = (NativeChain.components (layers p 10 root)).length ∧
           count ≤ 4095 ∧ (layers p 10 root).length ≤ 10 ∧
           ValidExecution image text budget j.batch ∧
           ((∃ tape, checkJob image text budget tape j = true) ↔ observed j tr.answer))) := by
  obtain ⟨_,_,_,hit,h,bs,tr,pos,priorBlock,recent,_,pair,_,source,_,_,agreement⟩ :=
    parent_origin platform limit live origin ok
  have echo : projected db (prior ctx) (receiptId j.batch) = receiptId j.batch := hit.2
  have same := source
  rw [echo] at same
  refine ⟨h,bs,tr,pos,priorBlock,recent,pair,same,?_⟩
  rcases agreement with diff | ⟨id,out,_⟩
  · exact .inl diff
  by_cases admitted : ∃ root, p.admitted root ∧ p.receipt root = tr.answer
  · obtain ⟨root,yes,eq⟩ := admitted
    rcases receipt_execution hit source expected yes eq inventory words extract with
      diff | missing | collision | ⟨valid,art,n,complete⟩
    · exact .inl diff
    · exact .inr (.inr ⟨root,yes,eq,.inl missing⟩)
    · exact .inr (.inr ⟨root,yes,eq,.inr (.inl collision)⟩)
    · refine .inr (.inr ⟨root,yes,eq,.inr (.inr ⟨art,n,complete,?_⟩)⟩)
      obtain ⟨_,_,_,account⟩ := complete
      refine ⟨account.count,account.componentLimit,account.programLimit,valid,?_⟩
      rw [checkJob_iff,observed_iff id out]
      exact and_iff_right valid
  · exact .inr (.inl admitted)

#print axioms observed_iff
#print axioms parent_guest
end V33.NativeRoute
