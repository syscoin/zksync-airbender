import NativeRelease

/-! SYSCOIN. Select an actual trace from the preceding canonical view.
The modeled history must still be bound to the host database and the
guest program to the deployed bytecode. Neither an outer invocation nor
a child opening is assumed as a condition for the publication result. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words)
open RetainedEpilogue RetainedEpilogue.Counted
open RetainedEpilogue.Unified.Statement (fixed iterations CompleteSlice)
open V33.Guest (Buf regs outputStatement key keccak receiptId queryBytes abi_input)
open V33.Guest.Exit

variable {bits : Nat} {db : Index} {ctx : Context} {state : History.State}
  {archive : List History.Carrier} {image text : ByteArray} {j : Job} {K : Type}
  {env : History.Policy} {h : Nat} {bs : Buf} {tr : NC4.Sidecar.Receipt Receipt}

structure Published (bits : Nat) (env : History.Policy) (db : Index) (ctx : Context)
    (b : Guest.Batch) (h : Nat) (bs : Buf) (tr : NC4.Sidecar.Receipt Receipt) : Prop where
  enabled : ctx.active = true
  available : Available db (prior ctx)
  nonzero : receiptId b ≠ zero
  positive : 0 < h
  parent : h < ctx.number
  recent : ctx.number - h ≤ 50001
  recorded : typed (receiptId b) ∈ db.journal h
  associated : env.paired h (db.canonical h) bs (typed (receiptId b))
  accepted : accepts bits env.bad bs (typed (receiptId b)) = true
  parsed : checked Settlement.cache plan keccak bs (typed (receiptId b)) tr
  returned : output bits env.bad bs = some (copyOut (raw tr.answer))
  binding : Different keccak tr.answer (regs key) (regs (outputStatement b)) ∨
    (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement b) ∧
    copyOut (raw tr.answer) = queryBytes b)

/-- The exact historical hit leads to a checked outer occurrence, for
any choice of error word on a failed callback. -/
theorem from_hit {b : Guest.Batch} (platform : 32 ≤ bits)
    (run : History.Trace (policy bits env) state archive)
    (stored : History.Persisted state db)
    (ok : verify keccak db (prior ctx) ctx.active key [uint (outputStatement b)] []) :
    ∃ h bs tr, Published bits env db ctx b h bs tr := by
  obtain ⟨live,origin⟩ := History.verified_history run stored ok
  obtain ⟨on,ready,nz,h,bs,pos,le,age,mem,pair,passed⟩ := publication live origin ok
  change accepts bits env.bad bs (typed (receiptId b)) = true at passed
  obtain ⟨tr,src⟩ := (accepts_iff platform _ _ _).mp passed
  change h ≤ ctx.number-1 at le
  change ctx.number-1-h < 50001 at age
  refine ⟨h,bs,tr,on,ready,nz,pos,by omega,by omega,mem,pair,passed,src,
    payload_of_checked platform env.bad src,?_⟩
  obtain ⟨adapter,echo⟩ := projected_hit ok
  have hit := (Guest.adapter_found _ _ _ _).mp adapter
  have agree : payload (regs key) (regs (outputStatement b)) = queryBytes b := abi_input _ _
  have actual : checked Settlement.cache plan keccak bs
      (typed (projected db (prior ctx) (receiptId b))) tr := by
    rw [show projected db (prior ctx) (receiptId b) = receiptId b from echo]
    exact src
  unfold receiptId at actual
  rw [← agree] at actual
  rcases match_or_collision hit actual with diff | ⟨id,out⟩
  · exact .inl diff
  · exact .inr ⟨id,out,by rw [copy_exact,id,out]; exact agree⟩

/-- Audit choices affect the classification of missing *inner* evidence
only. They have no effect on which historical carrier is selected. -/
theorem admission (platform : 32 ≤ bits)
    (run : History.Trace (policy bits env) state archive)
    (stored : History.Persisted state db)
    (ok : verify keccak db (prior ctx) ctx.active key [uint (outputStatement j.batch)] []) :
    ∃ h bs tr, Published bits env db ctx j.batch h bs tr ∧
      (Different keccak tr.answer (regs key) (regs (outputStatement j.batch)) ∨
       (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement j.batch) ∧
        copyOut (raw tr.answer) = queryBytes j.batch ∧
        ∀ (audit : Settlement.Local) (p : Projection K) (select : CompleteSlice → Option K)
          (image text : ByteArray) (budget : Nat), Execution.Program image text →
          Settlement.observedRoot Settlement.cache fixed (Settlement.release audit)
            p select Pinned.digest Pinned.approved image text budget j bs tr)) := by
  obtain ⟨h,bs,tr,pub⟩ := from_hit platform run stored ok
  refine ⟨h,bs,tr,pub,?_⟩
  rcases pub.binding with diff | ⟨id,out,bytes⟩
  · exact .inl diff
  refine .inr ⟨id,out,bytes,?_⟩
  intro audit p select image text budget program
  have src := pub.parsed
  rw [← audit_irrelevant audit] at src
  exact Settlement.deriveRoot p select (v:=fixed) (app:=Pinned.app) (unr:=Pinned.unrolled)
    (bridge:=Pinned.bridge) (uni:=Pinned.unified) Pinned.registered program
    (FinalImage.to_checked src) id out

#print axioms from_hit
#print axioms admission
end V33.NativeRoute.Release
