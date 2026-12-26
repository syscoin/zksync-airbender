import NativeExecution
import NativeBlakeAccepted
import NativeAnchors
import NativeRouteHistory
import NativeReadRoot
import NativeRegistered
import NativeWhirLeaf

/-!
A modeled 5757 parent-state read reaches the particular checked wire that
supplied the typed identifier. The accepted outer opening and the partition
of its component calls are derived from that wire. The caller does not
supply an admitted outer invocation or an oracle for execution validity.

The remaining alternatives are obligations, not assumptions that any of
them are rare. In particular the selected child occurrence still needs an
extractor and an opened base check still needs a guest run between loader and exit.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000
namespace V33.NativeRoute.Settlement
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue RetainedEpilogue.Counted
open V33.Guest (Buf regs outputStatement key keccak receiptId queryBytes)
open V33.Guest.Exit
open Execution (Program exitOrGap)
open RetainedEpilogue.Unified.Delegation.Complete (Values model join Meter meter Replays inspect_all)

variable {A B K : Type} {v : Values A B} {c : Checks} {t : Cache}
    {digest : Words → Digest} {ctx : Context} {db : Index} {bits : Nat}
    {policy : History.Policy} {state : History.State} {archive : List History.Carrier}
    {image text : ByteArray} {budget : Nat} {j : Job}
    {app unr bridge uni : Digest}

/-- Only the executable choices of the modeled direct profile. Authentication
of the pairing and the retained snapshot belong to the history premises. -/
structure Direct (policy : History.Policy) (bits : Nat) (t : Cache)
    (iters : Iterations A B) (c : Checks) (digest : Words → Digest) : Prop where
  count : policy.count = machine bits
  hash : policy.hash = keccak
  cache : policy.cache = t
  plan : policy.plan = terminalPlan iters c digest

/-- No separate bound on the expansion of an arbitrary caller-supplied
reader is needed. The individual limits are proved from both readers. -/
theorem limits (t : Cache) (v : Values A B) : ABI.LocalBounds t (model v) := by
  constructor
  · intro h i a es out w
    exact Nat.le_trans (Unified.Whir.Complete.callback_limit (v:=join v) w) (by decide +kernel)
  · exact fun hdr _ _ => Unified.Delegation.callback_within t v.delegation hdr

def imageConflict (c : Checks) (xs : List Image) : Prop :=
  xs.length ≤ 20 ∧ ∃ x ∈ xs, ∃ y ∈ xs, c.hash x = c.hash y ∧ x ≠ y

def localResult (c : Checks) (p : Projection K) (digest : Words → Digest)
    (approved : Image) (image text : ByteArray) (budget : Nat) (j : Job)
    (s : Slice A B) (r n : Nat) (out : Receipt) (node : K) : Prop :=
  Missing c p node ∨ imageConflict c (Root.scope p node digest s approved r) ∨
  (BaseChecked c approved.app (regs (outputStatement j.batch)) ∧
    Root.exactCharge c p node digest s approved r n out ∧
    n = (NativeChain.components (Root.path p node digest s)).length ∧
    (Root.path p node digest s).length ≤ 10 ∧
    (Execution.gap j image budget ∨ Execution.success j image text budget out))

def observedRoot (t : Cache) (v : Values A B) (c : Checks)
    (p : Projection K) (select : Slice (Unified.State A) B → Option K)
    (digest : Words → Digest) (approved : Image) (image text : ByteArray)
    (budget : Nat) (j : Job) (bs : Buf) (tr : NC4.Sidecar.Receipt Receipt) : Prop :=
  ∃ s us bl r n k, Partition t (model v) s us bl ∧ tr.events = s.events ∧
    Unified.Whir.Complete.Replays t (join v) s us bl tr ∧ Replays t v s us bl tr ∧
    Meter s.h us.length bl.length tr.retained.length tr.full.length ∧
    NC4.Sparse.ManyPilot.decode (bs.drop 4) = some tr.retained ∧
    tr.retained = s.h ++ s.middle ++ s.last ∧ coreProfile tr.answer r n ∧
    NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
    n = k + us.length + bl.length ∧ k < n ∧ n ≤ k + 6 ∧ n ≤ 4095 ∧
    Link (RetainedEpilogue.observed t (Counted.components (model v)) c.hash digest tr.events (r-1)) tr.answer (child s.h)
      (prev (r-1)) (layer digest s.h s.b) (RetainedEpilogue.image s.xs) (us.length + bl.length) n ∧
    ((¬ ∃ node, Root.Selected p (select s) s node) ∨
      ∃ node, Root.Selected p (select s) s node ∧
        localResult c p digest approved image text budget j s r n tr.answer node)

theorem deriveRoot {bs : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (p : Projection K) (select : Slice (Unified.State A) B → Option K)
    (expected : regs key = c.hash (trusted app unr bridge uni))
    (program : Program image text)
    (source : checked t (terminalPlan (model v) c digest) keccak bs (typed (receiptId j.batch)) tr)
    (id : tr.answer.digest = regs key) (out : tr.answer.statement = regs (outputStatement j.batch)) :
    observedRoot t v c p select digest (trusted app unr bridge uni) image text budget j bs tr := by
  obtain ⟨s,r,n,k,ok,events,kept,core,kd,total,lt,cap,link,alt⟩ :=
    Root.fromWireChild p select source (id.trans expected) out
  obtain ⟨us,bl,part⟩ := partition (v := model v) ok
  have measurements := meter (v:=v) source.1 part events
  have size := measurements.total
  refine ⟨s,us,bl,r,n,k,part,events,
    Unified.Whir.Complete.inspect_all (v:=join v) part events,
    inspect_all (v:=v) part events,measurements,?_,kept,core,kd,?_,lt,?_,cap,?_,?_⟩
  · exact (NC4.Sparse.ManyPilot.retained source.1).1
  · rw [part.machineCount,part.blakeCount,total]
  · rw [← part.machineCount, ← part.blakeCount] at total
    omega
  · rw [part.machineCount,part.blakeCount]
    exact link
  rcases alt with no | ⟨node,loc,rest⟩
  · exact .inl no
  refine .inr ⟨node,loc,?_⟩
  rcases rest with miss | clash | ⟨base,charge⟩
  · exact .inl miss
  · exact .inr (.inl clash)
  exact .inr (.inr ⟨base,charge,charge.2.2.count,charge.2.2.programLimit,
    exitOrGap id out program⟩)


abbrev Local := Stage → Layer → Option Receipt → Digest → Prop

def release (audit : Local) : Checks := ⟨Pinned.imageHash, audit⟩

abbrev cache : Cache := Pinned.Anchors.tables

/-- A typed hit on the parent view is traced to this exact canonical
publication and the checked bytes. A Keccak mismatch is a separate event.
Every other branch contains both counted callback sequences of the final
invocation. The selector receives the publication identity, wire and slice,
so a caller need not assign the same occurrence to equal receipt values. -/
theorem fromHistory (audit : Local) (v : Values A B)
    (p : Projection K) (select : Nat → Block → Buf → Slice (Unified.State A) B → Option K)
    (platform : 32 ≤ bits)
    (direct : Direct policy bits cache (model v) (release audit) Pinned.digest)
    (run : History.Trace policy state archive) (stored : History.Persisted state db)
    (ok : verify keccak db (prior ctx) ctx.active key [uint (outputStatement j.batch)] [])
    (program : Program image text) :
    let t := cache
    let c := release audit
    let digest := Pinned.digest
    ctx.active = true ∧ Available db (prior ctx) ∧ receiptId j.batch ≠ zero ∧
    ∃ h bs tr, 0 < h ∧ h < ctx.number ∧ ctx.number - h ≤ 50001 ∧
      typed (receiptId j.batch) ∈ db.journal h ∧
      policy.paired h (db.canonical h) bs (typed (receiptId j.batch)) ∧
      ABI.accepts (machine bits) keccak policy.bad t (terminalPlan (model v) c digest)
        bs (typed (receiptId j.batch)) = true ∧
      checked t (terminalPlan (model v) c digest) keccak bs (typed (receiptId j.batch)) tr ∧
      returnBytes (machine bits) t policy.bad (terminalPlan (model v) c digest) bs =
        some (copyOut (raw tr.answer)) ∧
      (Different keccak tr.answer (regs key) (regs (outputStatement j.batch)) ∨
       (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement j.batch) ∧
        copyOut (raw tr.answer) = queryBytes j.batch ∧
        observedRoot t v c p (select h (db.canonical h) bs) digest Pinned.approved
          image text budget j bs tr)) := by
  intro installed checkedImage compress
  have verifyPolicy := ok
  rw [← direct.hash] at verifyPolicy
  obtain ⟨live,origin⟩ := History.verified_history run stored verifyPolicy
  rw [direct.count,direct.hash,direct.cache,direct.plan] at origin
  obtain ⟨active,available,nz,hit,h,bs,tr,pos,priorBlock,recent,mem,pair,passed,source,_,ret,agreement⟩ :=
    parent_origin platform (limits cache v) live origin ok
  have echo : projected db (prior ctx) (receiptId j.batch) = receiptId j.batch := hit.2
  rw [echo] at source
  refine ⟨active,available,nz,h,bs,tr,pos,priorBlock,recent,mem,pair,passed,source,ret,?_⟩
  rcases agreement with diff | ⟨id,out,bytes⟩
  · exact .inl diff
  exact .inr ⟨id,out,bytes,
    deriveRoot p (select h (db.canonical h) bs) (v:=v)
      (app := Pinned.app) (unr := Pinned.unrolled) (bridge := Pinned.bridge)
      (uni := Pinned.unified) Pinned.registered program source id out⟩

#print axioms deriveRoot
#print axioms fromHistory
#print axioms exitOrGap
#print axioms limits
end V33.NativeRoute.Settlement
