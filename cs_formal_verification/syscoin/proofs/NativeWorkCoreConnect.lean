import NativeWorkCoreOmission

/-!
Core 6d0deb02, validation.cpp 3363–3374, 6326–6372, 6414–6428 and
6780–6799. Specialize the source model to ConnectBlock after initial
download, for all ordered transaction lists. The disk flag used by
ProcessNEVMData is derived at this call site, including on a reindexing
host. This requires the observed latch, block index, history, extracted
transactions and queue outcomes to be authentic. A proceeding decision
is local to this part of block validation.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreConnect

open CoreOmission
open CoreResult (Claim)
open V33.Guest (keccak)

variable {e : Chain} {s : Site} {ts : List Tx} {a : Admission} {t : Tx} {x : Claim}

/-- On the ordinary post-download path, merely loading blocks cannot
switch off the data deadline. -/
theorem live_site (done : e.completed = true)
    (atCall : connect e true false false = .run s) :
    s = .connect false false := by
  by_cases on : enabled e = true
  · simpa [connect,done,on] using atCall.symm
  · simp [connect,on] at atCall

theorem omitted (done : e.completed = true)
    (atCall : connect e true false false = .run s)
    (ok : judge e s ts = .proceed a) (mem : t ∈ ts)
    (claim : extracted t = some ⟨.native,x⟩) (empty : x.wire = []) :
    e.index.mtp < clock e - 7200 ∧
      ((a = .priorCheck ∧ e.status.indexed = true ∧ e.status.carrier = true ∧
        e.status.unchecked = false) ∨
       (a = .pending ∧ prior e.status = false ∧ authenticated e = true ∧
        persist e s ts (judge e s ts) true = ⟨true,true,true⟩)) := by
  have site := live_site done atCall
  subst s
  obtain ⟨on,miss,age,_⟩ := native_gap ok mem claim empty
  have run := ((proceed_iff _ _ _ _).mp ok).1
  have out := connection_gap e false false ts on run miss
  have gate : gapExit e.status true (authenticated e) = .proceed a := by
    rw [← done,← out]
    exact ok
  refine ⟨age.resolve_left (by decide),?_⟩
  cases saved : prior e.status with
  | true =>
    have tag : Admission.priorCheck = a := by
      simpa [gapExit,checkMissing,saved] using gate
    exact Or.inl ⟨tag.symm,(prior_iff _ true (authenticated e)).mp
      (by simp [checkMissing,saved])⟩
  | false =>
    cases auth : authenticated e with
    | false => simp [gapExit,checkMissing,saved,auth] at gate
    | true =>
      have tag : Admission.pending = a := by
        simpa [gapExit,checkMissing,saved,auth] using gate
      subst a
      exact Or.inr ⟨rfl,rfl,rfl,pending_persists e false ts on ok⟩

/-- A present occurrence must satisfy the check even if an earlier
transaction supplied an identical digest. -/
theorem occurrence (done : e.completed = true)
    (atCall : connect e true false false = .run s)
    (ok : judge e s ts = .proceed a) (mem : t ∈ ts)
    (claim : extracted t = some ⟨.native,x⟩)
    (required : clock e - 7200 ≤ e.index.mtp ∨
      (prior e.status = false ∧ authenticated e = false)) :
    x.wire ≠ [] ∧ x.path = .joined ∧
      ∃ tr, NativeChain.Boundary.checked V33.NativeRoute.Settlement.cache
        V33.NativeRoute.Release.plan keccak x.wire x.tag tr := by
  have seen : x.wire ≠ [] := by
    intro empty
    obtain ⟨age,history⟩ := omitted done atCall ok mem claim empty
    rcases required with hot | ⟨fresh,no⟩
    · exact (not_lt_of_ge hot) age
    rcases history with ⟨_,indexed,carrier,clear⟩ | ⟨_,_,auth,_⟩
    · simp [prior,indexed,carrier,clear] at fresh
    · cases no.symm.trans auth
  exact ⟨seen,(present_checked ((proceed_iff _ _ _ _).mp ok).1 mem claim seen).2⟩

/-- An unchecked omission with no prior checked carrier must join the
actual indexed ancestor, even when the transaction is old enough. -/
theorem pending_ancestor (done : e.completed = true)
    (atCall : connect e true false false = .run s)
    (ok : judge e s ts = .proceed a) (mem : t ∈ ts)
    (claim : extracted t = some ⟨.native,x⟩) (empty : x.wire = [])
    (fresh : prior e.status = false) :
    a = .pending ∧ e.handler = true ∧ e.store = true ∧
      ∃ recd, e.record = some recd ∧ e.index.height ≤ recd.height ∧
        ∃ node, e.lookup recd.blockHash = some node ∧ node.height = recd.height ∧
          node.ancestors[e.index.height]? = some e.index.id := by
  rcases (omitted done atCall ok mem claim empty).2 with
    ⟨_,indexed,carrier,clear⟩ | ⟨tag,_,auth,_⟩
  · simp [prior,indexed,carrier,clear] at fresh
  · exact ⟨tag,(authenticated_iff e).mp auth⟩

#print axioms live_site
#print axioms omitted
#print axioms occurrence
#print axioms pending_ancestor

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreConnect
