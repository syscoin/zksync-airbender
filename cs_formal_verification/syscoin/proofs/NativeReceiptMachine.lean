import NativeCoupling
import NativeRouteIndex

/-!
SYSCOIN. Specialize the modeled receipt event to the single-batch direct
adapter at the parent view. The index result and the stored NC4 carrier are
separate checks. No caller-supplied successful receipt, count, or output
array is presumed. The release, availability of associated bytes, history
invariants, actual execution and translation of the host code remain external.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeReceiptBudget.Machine
open NativeChain NativeChain.Boundary FreshTrials
open V33.NativeRoute RetainedEpilogue RetainedEpilogue.Counted
open V33.Guest (Buf Batch regs claim abi_input)
open scoped Classical

variable {K A M Ω : Type} {v : Release} {bits : Nat} {key : Boundary.Hash}

/-- Fixed machine obligations. The counter width reduction only needs
a local bound on implicit words at each generated component callback. -/
structure Profile (v : Release) (key : Boundary.Hash) (bits : Nat) : Prop where
  keyEq : v.id = regs key
  width : 32 ≤ bits
  bounded : ∃ (U B : Type) (it : Iterations U B) (c : Checks)
      (d : NC4.Sidecar.Words → Digest),
    v.reader = terminal (components it) c d ∧ ABI.LocalBounds v.setup it

structure Input (K : Type) where
  db : Index
  ctx : Context
  batch : Batch
  wire : Buf
  projected : Projection K
  root : K
  localCheck : Stage → Layer → Option Receipt → Digest → Prop

def identifier (v : Release) (key : Boundary.Hash) (x : Input K) :=
  v.carrierHash (List.ofFn key ++ List.ofFn (claim v.carrierHash x.batch))

def hit (v : Release) (key : Boundary.Hash) (x : Input K) : Prop :=
  verify v.carrierHash x.db (prior x.ctx) x.ctx.active key
    [uint (claim v.carrierHash x.batch)] []

def index (x : Input K) (q : Boundary.Hash) :=
  if x.ctx.active = true ∧ readAt x.db (prior x.ctx) (typed q) = some true then q else zero

def carrier (v : Release) (key : Boundary.Hash) (bits : Nat)
    (fallback : NC4.Sidecar.Word → NC4.Sidecar.Word) (x : Input K) : Prop :=
  ABI.accepts (· % 2^bits) v.carrierHash fallback v.setup v.reader x.wire
    (typed (identifier v key x)) = true

/-- A rejected wire is mapped to an arbitrary placeholder. The checked
event still requires the verifier to have returned this exact record. -/
def trial (v : Release) (x : Input K) : Trial K where
  wire := x.wire
  record := (NC4.Wire.verify v.setup v.reader x.wire).getD
    ⟨⟨blank, blank, NC1.start⟩, [], []⟩
  claim := regs (claim v.carrierHash x.batch)
  index := index x
  projected := x.projected
  root := x.root
  localCheck := x.localCheck

theorem query (p : Profile v key bits) (x : Input K) :
    v.carrierHash (payload v.id (trial v x).claim) = identifier v key x := by
  rw [p.keyEq]
  exact congrArg v.carrierHash (abi_input _ _)

theorem hit_iff (p : Profile v key bits) (x : Input K) :
    hit v key x ↔ found v.carrierHash (index x) v.id (trial v x).claim := by
  rw [hit, verify_iff, found, query p]
  change (identifier v key x ≠ zero ∧ x.ctx.active = true ∧
      readAt x.db (prior x.ctx) (typed (identifier v key x)) = some true) ↔
    identifier v key x ≠ zero ∧ index x (identifier v key x) = identifier v key x
  constructor
  · exact fun h => ⟨h.1, ite_eq_left h.2⟩
  · rintro ⟨nz,echo⟩
    refine ⟨nz,?_⟩
    unfold index at echo
    split at echo
    · assumption
    · exact (nz echo.symm).elim

variable (fallback : NC4.Sidecar.Word → NC4.Sidecar.Word)

theorem bounded_accept (p : Profile v key bits) (x : Input K) :
    carrier v key bits fallback x ↔ ∃ rec, checked v.setup v.reader v.carrierHash
      x.wire (typed (identifier v key x)) rec := by
  obtain ⟨U,B,it,c,d,eq,limit⟩ := p.bounded
  rw [carrier,eq,ABI.machine_accepts bits p.width fallback limit,Entry.accept_iff]

theorem selected (p : Profile v key bits) (x : Input K) :
    accepted v (trial v x) ↔ hit v key x ∧ carrier v key bits fallback x := by
  rw [hit_iff p, bounded_accept fallback p,accepted]
  refine and_congr_right fun h => ?_
  change checked v.setup v.reader v.carrierHash x.wire
    (typed ((trial v x).index (v.carrierHash (payload v.id (trial v x).claim)))) (trial v x).record ↔ _
  rw [h.2,query p]
  constructor
  · exact fun a => ⟨_,a⟩
  · rintro ⟨rec,ok⟩
    have same : (trial v x).record = rec := by simp only [trial,ok.1,Option.getD_some]
    rw [same]
    exact ok

/-- An accepted non-genesis parent query has an actual journal occurrence
under the live reference-count invariant. This alone does not prove that
the selected wire was published there. -/
theorem journal (p : Profile v key bits) (x : Input K)
    (live : LiveBacked x.db (prior x.ctx)) (pos : 0 < x.ctx.number)
    (ok : accepted v (trial v x)) :
    x.ctx.active = true ∧ Available x.db (prior x.ctx) ∧
    ∃ h, h < x.ctx.number ∧ x.ctx.number - h ≤ 50001 ∧
      typed (identifier v key x) ∈ x.db.journal h := by
  have yes := (hit_iff p x).mpr ok.1
  obtain ⟨_,active,row⟩ := (verify_iff _ _ _ _ _ _).mp yes
  obtain ⟨available,h,le,age,mem⟩ := positive live row
  change h ≤ x.ctx.number - 1 at le
  change x.ctx.number - 1 - h < 50001 at age
  exact ⟨active,available,h,by omega,by omega,mem⟩

/-- The actual modeled output order is recovered before its identity
and claim are related to the adapter by the existing binding argument. -/
theorem returned (p : Profile v key bits) (x : Input K)
    (ok : accepted v (trial v x)) :
    returnBytes (· % 2^bits) v.setup fallback v.reader x.wire =
      some (copyOut (raw (trial v x).record.answer)) := by
  obtain ⟨_,source⟩ := ok
  obtain ⟨r,n,pos,decoded⟩ := source.2.1
  have run : NC4.Wire.verify v.setup v.reader x.wire = some (trial v x).record := source.1
  obtain ⟨U,B,it,c,d,eq,limit⟩ := p.bounded
  have read : NC4.Sidecar.Cursor.readWire (· % 2^bits) v.setup fallback v.reader x.wire =
      some (trial v x).record.answer := by
    rw [eq,ABI.machine_wire bits p.width fallback limit,NC4.Sidecar.Cursor.wire_eq,← eq,run]
    rfl
  rw [returnBytes,read]
  simp only [Bind.bind,Option.bind,decoded]
  simp [pos]

/-- The contract consumes the public claim on an index hit. A carrier
in the ideal observation is deliberately not required for this to succeed. -/
def outcome (v : Release) (key : Boundary.Hash) (x : Input K) (executes : Digest → Prop) :
    Outcome :=
  ⟨if hit v key x then some (regs key,(trial v x).claim) else none, executes⟩

def aligned (v : Release) (key : Boundary.Hash) (bits : Nat)
    (fallback : NC4.Sidecar.Word → NC4.Sidecar.Word)
    (x y : Input K) (executes : Digest → Prop) : Prop :=
  hit v key x →
    (trial v x).claim = (trial v y).claim ∧ hit v key y ∧ carrier v key bits fallback y ∧
      (v.valid (trial v x).claim → executes (trial v x).claim)

theorem agrees_iff (p : Profile v key bits) (x y : Input K) (executes : Digest → Prop) :
    agrees v (outcome v key x executes) (trial v y) ↔
      aligned v key bits fallback x y executes := by
  constructor
  · intro same ok
    obtain ⟨_,eq,yes,valid⟩ := same (regs key) (trial v x).claim (by simp only [outcome,ok,ite_true])
    exact ⟨eq,((selected fallback p y).mp yes).1,((selected fallback p y).mp yes).2,valid⟩
  · intro fine i s ok
    by_cases yes : hit v key x
    · simp only [outcome,yes,ite_true,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨eq,echo,src,valid⟩ := fine yes
      exact ⟨p.keyEq.symm,eq,(selected fallback p y).mpr ⟨echo,src⟩,valid⟩
    · simp [outcome,yes] at ok

/-- Equality of the adapter words also binds the two represented batches,
apart from a clash on their concrete preimage or output bytes. -/
theorem batch_or_clash {x y : Input K} {executes : Digest → Prop}
    (same : aligned v key bits fallback x y executes) (ok : hit v key x) :
    x.batch = y.batch ∨
    V33.Guest.Clash v.carrierHash (V33.Guest.preimage v.carrierHash x.batch)
      (V33.Guest.preimage v.carrierHash y.batch) ∨
    V33.Guest.Clash v.carrierHash (V33.Guest.out x.batch) (V33.Guest.out y.batch) :=
  V33.Guest.binding v.carrierHash x.batch y.batch (same ok).1

theorem gaps_eq {real : Finset A} {space : Finset M} {q : Nat}
    (j : Pairing real space q Ω) (p : Profile v key bits)
    (input : A → Input K) (executes : A → Digest → Prop)
    (observe : List (Reply M) → Input K) :
    gaps j v (fun a => outcome v key (input a) (executes a)) (fun h => trial v (observe h)) =
      j.pool.filter fun w => ¬ aligned v key bits fallback (input (j.implementation w))
        (observe (j.tape w)) (executes (j.implementation w)) := by
  ext w
  simp only [gaps,Finset.mem_filter,agrees_iff fallback p]

#print axioms query
#print axioms hit_iff
#print axioms bounded_accept
#print axioms selected
#print axioms journal
#print axioms returned
#print axioms agrees_iff
#print axioms batch_or_clash
#print axioms gaps_eq
end Ledger.NativeReceiptBudget.Machine
end
