import NativeRouteIndex
import GuestKeccak

/-! SYSCOIN. Join the two sides of the 0x67 caller. The selected journal
is an input. Canonical provenance is a separate obligation for every typed
entry, including when the original proof bytes have been pruned locally. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V33.NativeRoute
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Plan)
open NC4.Sidecar.Setup (Cache)
open NC4.Sidecar.Cursor (readWire)
open RetainedEpilogue RetainedEpilogue.Counted
open V33.Guest (Buf regs abi_input Batch outputStatement key keccak receiptId queryBytes)

variable {t : Cache} {p : Plan Receipt} {wire : Buf} {bad : Word → Word}
  {count : Nat → Nat} {k : Keccak} {i s q : Hash} {db : Index}
  {v : View} {active : Bool}

/-- Forward direction. The terminal read returns statement first. Only
an indexed occurrence and nonzero identifier are needed beyond Core success
to get the matching active adapter echo. No hash binding assumption. -/
theorem forward {r : Receipt} {rounds n : Nat}
    (out : readWire count t bad p wire = some r)
    (shape : coreProfile r rounds n)
    (identity : r.digest = regs i) (statement : r.statement = regs s)
    (eq : q = k (List.ofFn i ++ List.ofFn s))
    (nz : q ≠ zero) (read : readAt db v (typed q) = some true) :
    returnBytes count t bad p wire = some (abiWords i (uint s)) ∧
    ABI.accepts count k bad t p wire (typed q) = true ∧
    invoke db v true 0x67 (query q) = some (List.ofFn q) ∧
    verify k db v true i [uint s] [] := by
  have ret : returnBytes count t bad p wire = some (abiWords i (uint s)) := by
    rw [returnBytes,out]
    simp only [Bind.bind,Option.bind,shape.2]
    simp [shape.1,abi_copy r i s identity statement]
  refine ⟨ret,?_,(echo_iff db v true q nz).mpr ⟨rfl,read⟩,?_⟩
  · rw [return_exact] at ret
    have length : (typed q).length = 33 := (lengths r.digest r.statement q).2
    have first : (typed q).head? = some 2 := rfl
    rw [ABI.accepts,length,first,ret]
    simp only [ne_eq,not_true_eq_false,or_self,↓reduceIte]
    rw [abiWords,uint_bytes,← eq]
    exact decide_eq_true rfl
  · apply (verify_iff _ _ _ _ _ _).mpr
    dsimp only
    rw [← eq]
    exact ⟨nz,rfl,read⟩

/-- The index projection in NativeReceipt is used only after a successful
read. Unavailable reads are never used to infer membership. -/
def projected (db : Index) (v : View) (q : Hash) : Hash :=
  if readAt db v (typed q) = some true then q else zero

theorem projected_hit
    (ok : verify k db v active i [uint s] []) :
    Guest.adapter k (projected db v) i [s] [] ∧
    projected db v (k (List.ofFn i ++ List.ofFn s)) = k (List.ofFn i ++ List.ofFn s) := by
  obtain ⟨nz,_,hit⟩ := (verify_iff _ _ _ _ _ _).mp ok
  have eq : projected db v (k (List.ofFn i ++ List.ofFn s)) = k (List.ofFn i ++ List.ofFn s) :=
    ite_eq_left hit
  exact ⟨⟨nz,eq⟩,eq⟩

/-- The external relation relates a publication height, its canonical NEVM
block hash, and the original Core sidecar and commitment on its paired chain.
The obligation concerns that exact pair on this branch, irrespective of who
published it or whether this node still stores the sidecar. -/
abbrev Paired := Nat → Block → Buf → Buf → Prop

def AcceptedOrigins (db : Index) (v : View) (paired : Paired) (count : Nat → Nat)
    (k : Keccak) (bad : Word → Word) (t : Cache) (p : Plan Receipt) : Prop :=
  ∀ h q, h ≤ v.height → v.height - h < 50001 → typed q ∈ db.journal h →
    0 < h ∧ ∃ wire, paired h (db.canonical h) wire (typed q) ∧
      ABI.accepts count k bad t p wire (typed q) = true

theorem publication {paired : Paired}
    (live : LiveBacked db v) (origin : AcceptedOrigins db v paired count k bad t p)
    (ok : verify k db v active i [uint s] []) :
    let q := k (List.ofFn i ++ List.ofFn s)
    active = true ∧ Available db v ∧ q ≠ zero ∧
    ∃ h wire, 0 < h ∧ h ≤ v.height ∧ v.height - h < 50001 ∧
      typed q ∈ db.journal h ∧ paired h (db.canonical h) wire (typed q) ∧
      ABI.accepts count k bad t p wire (typed q) = true := by
  obtain ⟨nz,on,hit⟩ := (verify_iff _ _ _ _ _ _).mp ok
  obtain ⟨available,h,le,age,mem⟩ := positive live hit
  obtain ⟨pos,bs,atBlock,checked⟩ := origin h _ le age mem
  exact ⟨on,available,nz,h,bs,pos,le,age,mem,atBlock,checked⟩

variable {A B : Type} {iters : Iterations A B} {c : Checks}
    {digest : Words → Digest} {bits : Nat}

abbrev terminalPlan (iters : Iterations A B) (c : Checks) (digest : Words → Digest) :=
  terminal (components iters) c digest

abbrev machine (bits : Nat) (n : Nat) := n % (2^bits)

/-- Obtain the actual modeled answer associated with the accepted wire.
The trace is derived, never supplied separately as part of provenance. -/
theorem checked_output (platform : 32 ≤ bits) (limit : ABI.LocalBounds t iters)
    (ok : ABI.accepts (machine bits) k bad t (terminalPlan iters c digest) wire (typed q) = true) :
    ∃ tr, checked t (terminalPlan iters c digest) k wire (typed q) tr ∧
      readWire (machine bits) t bad (terminalPlan iters c digest) wire = some tr.answer ∧
      returnBytes (machine bits) t bad (terminalPlan iters c digest) wire =
        some (copyOut (raw tr.answer)) := by
  rw [ABI.machine_accepts bits platform bad limit] at ok
  obtain ⟨tr,src⟩ := (Entry.accept_iff _ _).mp ok
  have read : readWire (machine bits) t bad (terminalPlan iters c digest) wire = some tr.answer := by
    rw [ABI.machine_wire bits platform bad limit,NC4.Sidecar.Cursor.wire_eq,src.1]
    rfl
  refine ⟨tr,src,read,?_⟩
  obtain ⟨rounds,n,pos,decoded⟩ := src.2.1
  rw [returnBytes,read]
  simp only [Bind.bind,Option.bind,decoded]
  simp [pos]

/-- Era's 5757 direct adapter in a transaction sees the preceding paired view.
A matching historical hit yields a particular earlier carrier. The returned
words either match the deployment and batch or exhibit a Keccak collision.
No Rust translation, extraction, cryptographic hardness or database invariant
is asserted by the theorem. -/
theorem parent_origin {ctx : Context} {paired : Paired} {b : Batch}
    (platform : 32 ≤ bits) (limit : ABI.LocalBounds t iters)
    (live : LiveBacked db (prior ctx))
    (origin : AcceptedOrigins db (prior ctx) paired (machine bits) keccak bad t (terminalPlan iters c digest))
    (ok : verify keccak db (prior ctx) ctx.active key [uint (outputStatement b)] []) :
    ctx.active = true ∧ Available db (prior ctx) ∧ receiptId b ≠ zero ∧
    Guest.adapter keccak (projected db (prior ctx)) key [outputStatement b] [] ∧
    ∃ h bs tr, 0 < h ∧ h < ctx.number ∧ ctx.number - h ≤ 50001 ∧
      typed (receiptId b) ∈ db.journal h ∧ paired h (db.canonical h) bs (typed (receiptId b)) ∧
      ABI.accepts (machine bits) keccak bad t (terminalPlan iters c digest) bs (typed (receiptId b)) = true ∧
      checked t (terminalPlan iters c digest) keccak bs
        (typed (projected db (prior ctx) (receiptId b))) tr ∧
      readWire (machine bits) t bad (terminalPlan iters c digest) bs = some tr.answer ∧
      returnBytes (machine bits) t bad (terminalPlan iters c digest) bs =
        some (copyOut (raw tr.answer)) ∧
      (Different keccak tr.answer (regs key) (regs (outputStatement b)) ∨
        (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement b) ∧
         copyOut (raw tr.answer) = queryBytes b)) := by
  obtain ⟨enabled,available,nz,h,bs,positive,le,age,mem,pair,passed⟩ :=
    publication live origin ok
  obtain ⟨tr,checkedCore,read,out⟩ := checked_output platform limit passed
  obtain ⟨adapter,echo⟩ := projected_hit ok
  have source : checked t (terminalPlan iters c digest) keccak bs
      (typed (projected db (prior ctx) (receiptId b))) tr := by
    rw [show projected db (prior ctx) (receiptId b) = receiptId b from echo]
    exact checkedCore
  change h ≤ ctx.number-1 at le
  change ctx.number-1-h < 50001 at age
  refine ⟨enabled,available,nz,adapter,h,bs,tr,positive,by omega,by omega,
    mem,pair,passed,source,read,out,?_⟩
  have hit := (Guest.adapter_found _ _ _ _).mp adapter
  have agree : payload (regs key) (regs (outputStatement b)) = queryBytes b :=
    abi_input _ _
  unfold receiptId at source
  rw [← agree] at source
  rcases match_or_collision hit source with diff | ⟨d,s⟩
  · exact .inl diff
  · exact .inr ⟨d,s,by rw [copy_exact,d,s]; exact agree⟩

#print axioms forward
#print axioms projected_hit
#print axioms publication
#print axioms checked_output
#print axioms parent_origin
end V33.NativeRoute
