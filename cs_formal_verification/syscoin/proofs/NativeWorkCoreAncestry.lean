import GuestABI
import NativeWorkCorePersist
import NativeWorkCoreConnect
import NativeWorkCoreOmission
import NativeWorkCoreResult
import NativeRouteIndex

/-!
FF09 v33, Lean 4.35.0
Airbender 26d73f4df72d1b2d405241a291b69f2a5613efbc
Core 6d0deb02a6d31c14c78779d4f00be7480ecb1747 (paths relative to src/).

All pointer operations below are in one locked block-index snapshot.
A row is a projection of a populated CBlockIndex. A placeholder is not a
row. The table can also contain missing, malformed and disconnected rows.
Across restarts use the stable hash/height/ordered-slot key of CorePersist.
No equality of pointer values across snapshots is used.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreAncestry

open CoreOmission (Node Chain Signed Tx Site Admission onBranch statusBits
  prior authenticated authenticated_iff judge connect persist clock)
open CorePersist (Visit AtSlot Verified Earlier Store IndexEvent Archive Notice Epoch
  PrefixAt Account payload publishable confirmed aligned finalityCommand replay clean usableIndex)
open CoreResult (Claim)
open V33.NativeRoute (Block Index)
open V33.Guest (Buf)

attribute [local irreducible] V33.Guest.keccak CoreResult.check
  ReleaseStream.check ReleaseStream.readWire V33.NativeRoute.Release.output
  ReleaseReadback.model

/-! ## Predecessors and skip pointers

node/blockstorage.cpp 188–256, 326–331, 338–361, 550–564, 597–645.
The reverse checks (map key and previous hash) are audit checks. The disk
loader uses the constructed header hash and can allocate a placeholder.
-/

structure Entry where
  populated : Bool
  hash : Block
  height : Nat
  previousHash : Block
  prev : Option Nat
  skip : Option Nat
  word : Nat
  mtp : Int
  work : Nat

structure Table where
  genesis : Block
  row : Nat → Entry
  lookup : Block → Option Nat

/-- Total index for equations only. A missing edge above height zero
is rejected by edge. The traversal itself also checks the pointer. -/
def parent (t : Table) (i : Nat) := (t.row i).prev.getD i

def localRow (t : Table) (i h : Nat) : Bool :=
  decide ((t.row i).populated = true ∧ (t.row i).hash ≠ 0 ∧
    t.lookup (t.row i).hash = some i ∧ (t.row i).height = h)

theorem local_facts {t : Table} {i h : Nat} (ok : localRow t i h = true) :
    (t.row i).populated = true ∧ (t.row i).hash ≠ 0 ∧
    t.lookup (t.row i).hash = some i ∧ (t.row i).height = h :=
  of_decide_eq_true ok

/-- chain.cpp 93–105. Move 2 to the other side of the signed strict
inequality in the skip preference to avoid truncated subtraction. -/
def invertOne (n : Nat) := n &&& (n-1)

def skipHeight (h : Nat) : Nat :=
  if h < 2 then 0 else
  if (h &&& 1) = 1 then invertOne (invertOne (h-1)) + 1 else invertOne h

def prefer (h k : Nat) : Bool :=
  let s := skipHeight h
  let p := skipHeight (h-1)
  decide (s = k ∨ (k < s ∧ ¬(p+2 < s ∧ k ≤ p)))

theorem prefer_bound {h k : Nat} (yes : prefer h k = true) : k ≤ skipHeight h := by
  have choice : skipHeight h = k ∨
      (k < skipHeight h ∧ ¬(skipHeight (h-1)+2 < skipHeight h ∧ k ≤ skipHeight (h-1))) :=
    of_decide_eq_true yes
  rcases choice with eq | lt
  · exact eq.ge
  · exact lt.1.le

/-- chain.cpp 107–132. Nonnegative query heights. The fuel is justified
below for every validated path. None includes a missing mandatory link. -/
def travel (t : Table) : Nat → Nat → Nat → Nat → Option Nat
  | 0,_,_,_ => none
  | fuel+1,i,h,k =>
    if h < k then none else if k = h then some i else
    if (t.row i).skip.isSome && prefer h k then
      (t.row i).skip.bind fun j => travel t fuel j (skipHeight h) k
    else (t.row i).prev.bind fun p => travel t fuel p (h-1) k

def getAncestor (t : Table) (i k : Nat) :=
  travel t ((t.row i).height+1) i (t.row i).height k

/-- BuildSkip (chain.cpp 139–143) calls the parent's own GetAncestor.
Check the observed assignment by executing that call, without comparing
the skip pointer to a supplied ancestor vector. Check descent numerically. -/
def edge (t : Table) (i n : Nat) : Bool :=
  decide ((t.row i).prev = some (parent t i) ∧
    (t.row i).previousHash = (t.row (parent t i)).hash ∧
    skipHeight (n+1) ≤ n ∧
    (t.row i).skip = travel t (n+1) (parent t i) n (skipHeight (n+1)))

def checkPath (t : Table) : Nat → Nat → Bool
  | 0,i => localRow t i 0 && decide ((t.row i).hash = t.genesis ∧
      (t.row i).prev = none ∧ (t.row i).previousHash = 0)
  | n+1,i => localRow t i (n+1) && (edge t i n && checkPath t n (parent t i))

def valid (t : Table) (i : Nat) := checkPath t (t.row i).height i

def backwards (t : Table) : Nat → Nat → List Nat
  | 0,i => [i]
  | n+1,i => i :: backwards t n (parent t i)

def ids (t : Table) (h i : Nat) := (backwards t h i).reverse

def node (t : Table) (i : Nat) : Node :=
  ⟨i,(t.row i).height,(t.row i).mtp,(t.row i).work,ids t (t.row i).height i⟩

theorem path_row {t : Table} {h i : Nat} (ok : checkPath t h i = true) :
    localRow t i h = true := by
  cases h <;> exact (Bool.and_eq_true_iff.mp ok).1

theorem path_down {t : Table} {n i : Nat} (ok : checkPath t (n+1) i = true) :
    checkPath t n (parent t i) = true ∧
    (t.row i).prev = some (parent t i) ∧
    (t.row i).previousHash = (t.row (parent t i)).hash ∧
    skipHeight (n+1) ≤ n ∧
    (t.row i).skip = travel t (n+1) (parent t i) n (skipHeight (n+1)) := by
  obtain ⟨e,pre⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨pre,of_decide_eq_true e⟩

theorem ids_next (t : Table) (n i : Nat) :
    ids t (n+1) i = ids t n (parent t i) ++ [i] := by
  simp only [ids,backwards,List.reverse_cons]

theorem size_ids (t : Table) (h i : Nat) : (ids t h i).length = h+1 := by
  induction h generalizing i with
  | zero => rfl
  | succ n ih => simp only [ids_next,List.length_append,ih,List.length_singleton]

theorem self_id (t : Table) (h i : Nat) : (ids t h i)[h]? = some i := by
  cases h with
  | zero => rfl
  | succ n =>
    simp only [ids_next,List.getElem?_append_right (size_ids t n (parent t i)).le,
      size_ids,Nat.sub_self,List.getElem?_cons_zero]

/-- Only immediate predecessor edges are used in this prefix lemma.
The skip algorithm is justified afterwards. -/
theorem cut {t : Table} {h i : Nat} (ok : checkPath t h i = true)
    (k : Nat) (bound : k ≤ h) :
    ∃ j, (ids t h i)[k]? = some j ∧ checkPath t k j = true ∧
      ids t k j = (ids t h i).take (k+1) := by
  induction h generalizing i with
  | zero =>
    have eq : k = 0 := by omega
    subst k
    exact ⟨i,rfl,ok,rfl⟩
  | succ n ih =>
    by_cases top : k = n+1
    · subst k
      exact ⟨i,self_id _ _ _,ok,(List.take_of_length_le (size_ids t (n+1) i).le).symm⟩
    · obtain ⟨j,hit,path,part⟩ := ih (path_down ok).1 (by omega)
      have lt : k < (ids t n (parent t i)).length := by rw [size_ids]; omega
      rw [ids_next,List.getElem?_append_left lt,List.take_append_of_le_length (Nat.succ_le_of_lt lt)]
      exact ⟨j,hit,path,part⟩

theorem at_id {t : Table} {h i k j : Nat} (ok : checkPath t h i = true)
    (hit : (ids t h i)[k]? = some j) :
    k ≤ h ∧ checkPath t k j = true ∧ ids t k j = (ids t h i).take (k+1) := by
  have le : k ≤ h := by
    by_contra high
    rw [List.getElem?_eq_none (by rw [size_ids]; omega)] at hit
    cases hit
  obtain ⟨q,pos,path,part⟩ := cut ok k le
  have eq := Option.some.inj (pos.symm.trans hit)
  subst q
  exact ⟨le,path,part⟩

/-- Simultaneous correctness for the skip calls made by BuildSkip and
the online walk. The induction on height applies also to a skip landing
strictly below the immediate predecessor. -/
theorem travel_ids (t : Table) (h : Nat) :
    ∀ i k fuel, checkPath t h i = true → k ≤ h → h < fuel →
      travel t fuel i h k = (ids t h i)[k]? := by
  induction h using Nat.strong_induction_on with
  | h h smaller =>
    intro i k fuel ok bound enough
    cases fuel with
    | zero => omega
    | succ f =>
      rw [travel,ite_eq_right (Nat.not_lt.mpr bound)]
      by_cases top : k = h
      · subst k
        rw [ite_eq_left rfl,self_id]
      rw [ite_eq_right top]
      cases h with
      | zero => omega
      | succ n =>
        obtain ⟨prev,link,_,short,built⟩ := path_down ok
        obtain ⟨j,hit,subpath,part⟩ := cut prev _ short
        have skip : (t.row i).skip = some j :=
          built.trans ((smaller n (Nat.lt_succ_self _) (parent t i) _ (n+1)
            prev short (Nat.lt_succ_self _)).trans hit)
        have lt : k < (ids t n (parent t i)).length := by rw [size_ids]; omega
        rw [ids_next,List.getElem?_append_left lt,skip]
        cases useSkip : prefer (n+1) k with
        | false =>
          rw [link]
          exact smaller n (Nat.lt_succ_self _) (parent t i) k f prev (by omega) (by omega)
        | true =>
          have toJump := prefer_bound useSkip
          have answer := smaller (skipHeight (n+1)) (by omega) j k f subpath toJump (by omega)
          rw [part,List.getElem?_take_of_lt (Nat.lt_succ_of_le toJump)] at answer
          exact answer

theorem ancestor_ids {t : Table} {i : Nat} (ok : valid t i = true) (k : Nat) :
    getAncestor t i k = (node t i).ancestors[k]? := by
  by_cases bound : k ≤ (t.row i).height
  · exact travel_ids t _ i k _ ok bound (Nat.lt_succ_self _)
  · change travel t ((t.row i).height+1) i (t.row i).height k =
      (ids t (t.row i).height i)[k]?
    rw [travel,ite_eq_left (Nat.lt_of_not_ge bound),List.getElem?_eq_none (by rw [size_ids]; omega)]

theorem on_branch {t : Table} {i : Nat} (ok : valid t i = true) (j : Nat) :
    onBranch (node t i) (node t j) = true ↔ getAncestor t i (t.row j).height = some j := by
  rw [ancestor_ids ok]
  simp only [onBranch,node]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem common {t : Table} {i j : Nat} (ok : valid t i = true)
    (hit : onBranch (node t i) (node t j) = true) :
    valid t j = true ∧ (node t j).height ≤ (node t i).height ∧
      (node t j).ancestors = (node t i).ancestors.take ((node t j).height+1) := by
  have pos : (ids t (t.row i).height i)[(t.row j).height]? = some j :=
    of_decide_eq_true hit
  obtain ⟨le,path,part⟩ := at_id (t := t) (i := i) ok pos
  exact ⟨path,le,part⟩

/-! ## CChain::SetTip and Contains

chain.cpp 35–43, chain.h 636–652. Construct the resized vector in
reverse, stopping at the first equal pointer. Indexing the old vector
at or below the new height is unaffected by resize (new slots are null).
The old vector must come from this table epoch, or be empty on reload.
-/

def paint (t : Table) (old : List Nat) : Nat → Nat → List Nat
  | 0,i => if old[0]? = some i then (old.take 1).reverse else [i]
  | n+1,i =>
    if old[n+1]? = some i then (old.take (n+2)).reverse
    else i :: paint t old n (parent t i)

def priorVector (t : Table) (old : Option Nat) : List Nat :=
  (old.map fun j => (node t j).ancestors).getD []

def usableOld (t : Table) (old : Option Nat) : Bool := (old.map (valid t)).getD true

theorem shared {t : Table} {old : Option Nat} {k i : Nat}
    (good : usableOld t old = true) (hit : (priorVector t old)[k]? = some i) :
    (priorVector t old).take (k+1) = ids t k i := by
  cases old with
  | none => simp [priorVector] at hit
  | some j =>
    have path : checkPath t (t.row j).height j = true := good
    have pos : (ids t (t.row j).height j)[k]? = some i := hit
    exact (at_id path pos).2.2.symm

theorem paint_correct {t : Table} {old : Option Nat} (good : usableOld t old = true)
    (h i : Nat) : (paint t (priorVector t old) h i).reverse = ids t h i := by
  induction h generalizing i with
  | zero =>
    rw [paint]
    split
    · rename_i hit
      rw [List.reverse_reverse]
      exact shared good hit
    · rfl
  | succ n ih =>
    rw [paint]
    split
    · rename_i hit
      rw [List.reverse_reverse]
      exact shared good hit
    · rw [List.reverse_cons,ih,ids_next]

def selected (t : Table) (old : Option Nat) (tip : Nat) : List Nat :=
  (paint t (priorVector t old) (t.row tip).height tip).reverse

/-- validation.cpp 11946–11963. Use the active coins view. For the
same-hash early return the old valid row already fixes the lookup. -/
def choose (t : Table) (old : Option Nat) (coins : Block) : Option Nat :=
  match old with
  | none => t.lookup coins
  | some j => if (t.row j).hash = coins then some j else t.lookup coins

theorem chosen_lookup {t : Table} {old : Option Nat} (good : usableOld t old = true)
    (coins : Block) : choose t old coins = t.lookup coins := by
  cases old with
  | none => rfl
  | some j =>
    have path : checkPath t (t.row j).height j = true := good
    have eq := (local_facts (path_row path)).2.2.1
    by_cases same : (t.row j).hash = coins
    · rw [choose,ite_eq_left same,← same,eq]
    · rw [choose,ite_eq_right same]

/-- From a position in the newly selected vector, recover the actual
lookup, stored height, skip traversal and shared prefix, including after
a replacement of the suffix. No ancestor array is supplied. -/
theorem selection {t : Table} {old : Option Nat} {tip h i : Nat}
    (good : usableOld t old = true) (path : valid t tip = true)
    (hit : (selected t old tip)[h]? = some i) :
    (t.row i).height = h ∧ t.lookup (t.row i).hash = some i ∧
    valid t i = true ∧ onBranch (node t tip) (node t i) = true ∧
    getAncestor t tip h = some i ∧
    (node t i).ancestors = (node t tip).ancestors.take (h+1) := by
  rw [selected,paint_correct good] at hit
  obtain ⟨_,p,part⟩ := at_id (t := t) (i := tip) path hit
  obtain ⟨_,_,lookup,height⟩ := local_facts (path_row p)
  have ok : valid t i = true := by unfold valid; rw [height]; exact p
  have ancestorEq : getAncestor t tip h = some i := (ancestor_ids path h).trans hit
  refine ⟨height,lookup,ok,(on_branch path i).mpr ?_,ancestorEq,?_⟩
  · rw [height]; exact ancestorEq
  · change ids t (t.row i).height i = _
    rw [height]
    exact part

theorem replaced {t : Table} {old : Option Nat} {tip i : Nat}
    (good : usableOld t old = true)
    (lost : (selected t old tip)[(t.row i).height]? ≠ some i) :
    onBranch (node t tip) (node t i) = false := by
  rw [selected,paint_correct good] at lost
  simp [onBranch,node,lost]

/-! ## Record lookup and accepted branch

llmq/quorums_chainlocks.cpp 4411–4424, 6824–6840, 12755–12776.
GetBestRecordLocked projects the immutable statement from m_best
(llmq/pq_chainlock_store.cpp 1780–1810). A Keyed value is the decoded
record identity, full ChainLock equality representation and the fields
used here. Equal digests alone are never used to identify two witnesses.
Negative or undecodable heights are outside the Nat decoder.
-/

structure Keyed where
  identity : Block
  fullLock : Buf
  height : Nat
  hash : Block
  prevHeight : Nat
  prevHash : Block
  prevCursorNull : Bool
  deriving DecidableEq

def Keyed.statement (r : Keyed) : Signed := ⟨r.height,r.hash⟩

def indexOf (t : Table) (r : Keyed) : Option Nat := do
  let j ← t.lookup r.hash
  if (t.row j).height = r.height then some j else none

theorem index_iff (t : Table) (r : Keyed) (j : Nat) :
    indexOf t r = some j ↔ t.lookup r.hash = some j ∧ (t.row j).height = r.height := by
  cases p : t.lookup r.hash with
  | none => simp [indexOf,p]
  | some i =>
    by_cases hi : (t.row i).height = r.height
    · by_cases eq : i = j
      · subst i
        simp [indexOf,p,hi]
      · simp [indexOf,p,hi,eq]
    · constructor
      · simp [indexOf,p,hi]
      · rintro ⟨eq,h⟩
        exact (hi ((Option.some.inj eq).symm ▸ h)).elim

inductive Relation where
  | unknown | agrees | conflict
  deriving DecidableEq

def acceptedBranch (t : Table) (r : Keyed) (h : Nat) (hash : Block) : Relation :=
  if hash = 0 ∨ r.height < h ∨ r.hash = 0 then .unknown else
  match indexOf t r with
  | none => .unknown
  | some j =>
    match getAncestor t j h with
    | none => .unknown
    | some i => if (t.row i).hash = hash then .agrees else .conflict

theorem branch_decision {t : Table} {r : Keyed} {j : Nat}
    (find : indexOf t r = some j) (path : valid t j = true)
    (target : (t.row j).hash = r.hash) (h : Nat) (bound : h ≤ r.height)
    (hash : Block) (nz : hash ≠ 0) :
    ∃ i, getAncestor t j h = some i ∧ (t.row i).height = h ∧
      t.lookup (t.row i).hash = some i ∧
      acceptedBranch t r h hash =
        (if (t.row i).hash = hash then .agrees else .conflict) := by
  have level := ((index_iff _ _ _).mp find).2
  have nonzero : r.hash ≠ 0 := by
    rw [← target]
    exact (local_facts (path_row (t := t) (h := (t.row j).height) (i := j) path)).2.1
  obtain ⟨i,pos,subpath,_⟩ := cut (t := t) (h := (t.row j).height) (i := j)
    path h (by omega)
  have ancestorEq : getAncestor t j h = some i := (ancestor_ids path h).trans pos
  have facts := local_facts (path_row subpath)
  exact ⟨i,ancestorEq,facts.2.2.2,facts.2.2.1,by
    have yes : ¬(hash = 0 ∨ r.height < h ∨ r.hash = 0) :=
      not_or.mpr ⟨nz,not_or.mpr ⟨Nat.not_lt.mpr bound,nonzero⟩⟩
    simp only [acceptedBranch,ite_eq_right yes,find,ancestorEq]⟩

/-- Match by block hash gives an actual pointer equality when the map
lookup for the requested row is checked. This does not compare proofs. -/
theorem branch_match {t : Table} {r : Keyed} {j i : Nat}
    (find : indexOf t r = some j) (path : valid t j = true)
    (target : (t.row j).hash = r.hash) (row : valid t i = true)
    (le : (t.row i).height ≤ r.height) :
    acceptedBranch t r (t.row i).height (t.row i).hash = .agrees ↔
      getAncestor t j (t.row i).height = some i := by
  have facts := local_facts (path_row (t := t) (i := i) (h := (t.row i).height) row)
  obtain ⟨p,ancestorEq,_,lookup,verdict⟩ := branch_decision find path target _ le _ facts.2.1
  rw [verdict,ancestorEq]
  constructor
  · intro h
    split at h
    · rename_i eq
      rw [eq,facts.2.2.1] at lookup
      exact lookup.symm
    · cases h
  · intro eq
    have same := Option.some.inj eq
    subst p
    exact ite_eq_left rfl

/-- Conditions not checked by the two simple lookup functions are
additional audit inputs. In particular the reverse hash check rejects
a mismatched map image. -/
def located (t : Table) (r : Keyed) (j : Nat) : Prop :=
  indexOf t r = some j ∧ valid t j = true ∧ (t.row j).hash = r.hash

instance decLocated (t : Table) (r : Keyed) (j : Nat) : Decidable (located t r j) := by
  unfold located
  infer_instance

/-- Replace all index-bearing fields used by the local omission and
clock tests. The hot header and active tip are distinct observations.
The participation gate applies to GetBestChainLockIndex only. -/
structure Local where
  base : Chain
  active : Option Nat
  header : Option Nat
  participating : Bool
  best : Option Keyed

def bindChain (t : Table) (c : Local) (i : Nat) : Chain :=
  { c.base with
    index := node t i
    status := statusBits (t.row i).word
    tip := c.active.map (node t)
    best := c.header.map fun j =>
      ⟨node t j,!CorePersist.failed (t.row j).word && decide (2 ≤ (7 &&& (t.row j).word)),
        (t.row j).word.testBit 9⟩
    record := c.best.map Keyed.statement
    lookup := fun hash => (t.lookup hash).map (node t)
    bestLock := if c.participating && c.base.store then
        (c.best.bind (indexOf t)).map (node t) else none }

/-- validation.cpp 3395–3404. A competing best header cannot age the
carrier. The active fallback is also computed from an actual walk. -/
def fallback (t : Table) (c : Local) (i : Nat) : Int :=
  match c.active with
  | none => (t.row i).mtp
  | some j =>
    if getAncestor t j (t.row i).height = some i then (t.row j).mtp else (t.row i).mtp

def reference (t : Table) (c : Local) (i : Nat) : Int :=
  match c.header with
  | none => fallback t c i
  | some j =>
    let a := t.row j
    if ((!CorePersist.failed a.word && decide (2 ≤ (7 &&& a.word))) &&
        !a.word.testBit 9 && decide (c.base.minWork ≤ a.work) &&
        decide (getAncestor t j (t.row i).height = some i)) then a.mtp
    else fallback t c i

theorem exact_clock {t : Table} {c : Local} (i : Nat)
    (tipOK : usableOld t c.active = true) (bestOK : usableOld t c.header = true) :
    clock (bindChain t c i) = reference t c i := by
  have back : CoreOmission.fallbackTime (bindChain t c i) = fallback t c i := by
    cases eq : c.active with
    | none => simp [CoreOmission.fallbackTime,bindChain,eq,fallback,node]
    | some j =>
      have v : valid t j = true := by simpa [usableOld,eq] using tipOK
      simp [CoreOmission.fallbackTime,bindChain,eq,fallback,ancestor_ids v,onBranch,node]
  rw [clock,back]
  cases eq : c.header with
  | none => simp [bindChain,eq,reference]
  | some j =>
    have v : valid t j = true := by simpa [usableOld,eq] using bestOK
    simp [bindChain,eq,reference,CoreOmission.usable,ancestor_ids v,onBranch,node]

theorem lookup_prefix {t : Table} {c : Local} {r : Keyed} {j i : Nat}
    (read : c.best = some r) (atTarget : located t r j) :
    PrefixAt (bindChain t c i) ↔
      c.base.handler = true ∧ c.base.store = true ∧ (t.row i).height ≤ r.height ∧
      getAncestor t j (t.row i).height = some i := by
  obtain ⟨find,path,_⟩ := atTarget
  obtain ⟨look,height⟩ := (index_iff _ _ _).mp find
  rw [ancestor_ids path]
  simp [PrefixAt,bindChain,read,Keyed.statement,look,node,height]

theorem no_record (t : Table) (c : Local) (i : Nat) (missing : c.best = none) :
    authenticated (bindChain t c i) = false := by
  simp [authenticated,bindChain,missing]

theorem stale_record {t : Table} {c : Local} {r : Keyed} (i : Nat)
    (read : c.best = some r) (stale : indexOf t r = none) :
    ¬PrefixAt (bindChain t c i) := by
  rintro ⟨_,_,s,record,_,n,look,height,_⟩
  have eq : r.statement = s := by simpa [bindChain,read] using record
  subst s
  change (t.lookup r.hash).map (node t) = some n at look
  cases found : t.lookup r.hash with
  | none => simp [found] at look
  | some j =>
    have same : node t j = n := by simpa [found] using look
    subst n
    have f := (index_iff t r j).mpr ⟨found,height⟩
    cases stale.symm.trans f

def visit (t : Table) (c : Local) (i : Nat) (ts : List Tx) : Visit :=
  ⟨(t.row i).hash,bindChain t c i,ts⟩

/-- Precisely the pending alternative of the post-download local check.
It can use a signed winner that has yet to become active. An earlier
checked visit uses a nonempty witness, unlike the current omitted slot. -/
theorem after_ibd {t : Table} {c : Local} {r : Keyed} {j i k : Nat} {ts : List Tx}
    {x : Claim} {site : Site} {how : Admission} {s z : Store} {log : List IndexEvent}
    (read : c.best = some r) (atTarget : located t r j) (row : valid t i = true)
    (tipOK : usableOld t c.active = true) (bestOK : usableOld t c.header = true)
    (done : c.base.completed = true)
    (call : connect (bindChain t c i) true false false = .run site)
    (ok : judge (bindChain t c i) site ts = .proceed how)
    (occ : AtSlot (visit t c i ts) k x)
    (run : CorePersist.replay (visit t c i ts).key s log = some z) (seed : clean s = true)
    (word : (t.row i).word = z.mem) :
    Verified x ∨ (x.wire = [] ∧ (t.row i).mtp < reference t c i - 7200 ∧
      ((how = .priorCheck ∧ Earlier (visit t c i ts) log k x ∧
        ∃ old y, AtSlot old k y ∧ old.key = (visit t c i ts).key ∧
          y.txid = x.txid ∧ y.tag = x.tag ∧ y.wire ≠ x.wire ∧ Verified y) ∨
       (how = .pending ∧ acceptedBranch t r (t.row i).height (t.row i).hash = .agrees ∧
        getAncestor t j (t.row i).height = some i ∧
        persist (bindChain t c i) site ts (judge (bindChain t c i) site ts) true =
          ⟨true,true,true⟩))) := by
  have stamp : (visit t c i ts).e.status = statusBits z.mem := congrArg statusBits word
  rcases CorePersist.post_download (v := visit t c i ts) done call ok occ run seed stamp with
    checked | ⟨empty,age,alternatives⟩
  · exact .inl checked
  rw [← exact_clock (t := t) (c := c) i tipOK bestOK]
  refine .inr ⟨empty,age,?_⟩
  rcases alternatives with ⟨tag,earlier⟩ | ⟨tag,auth,newStatus⟩
  · refine .inl ⟨tag,earlier,?_⟩
    obtain ⟨old,_,_,_,_,key,_,_,y,atY,id,same,proof⟩ := earlier
    exact ⟨old,y,atY,key,id,same,fun eq => proof.1 (eq.trans empty),proof⟩
  · obtain ⟨_,_,le,hit⟩ := (lookup_prefix (i := i) read atTarget).mp auth
    have matchRow := (branch_match atTarget.1 atTarget.2.1 atTarget.2.2 row le).mpr hit
    exact .inr ⟨tag,matchRow,hit,newStatus⟩

theorem absent_fresh {t : Table} {c : Local} {i k : Nat} {ts : List Tx}
    {x : Claim} {site : Site} {how : Admission}
    (done : c.base.completed = true)
    (call : connect (bindChain t c i) true false false = .run site)
    (ok : judge (bindChain t c i) site ts = .proceed how)
    (occ : AtSlot (visit t c i ts) k x)
    (fresh : prior (statusBits (t.row i).word) = false)
    (unavailable : c.best = none ∨ ∃ r, c.best = some r ∧ indexOf t r = none) :
    Verified x := by
  have no : authenticated (bindChain t c i) = false := by
    rcases unavailable with missing | ⟨r,read,stale⟩
    · exact no_record t c i missing
    · cases eq : authenticated (bindChain t c i) with
      | false => rfl
      | true => exact (stale_record i read stale ((authenticated_iff _).mp eq)).elim
  obtain ⟨tx,get,ex⟩ := occ
  have mem : tx ∈ ts := List.mem_iff_getElem?.mpr ⟨k,get⟩
  exact CoreConnect.occurrence (e := bindChain t c i) done call ok mem ex (.inr ⟨fresh,no⟩)

/-! ## A concrete origin for the best record

Scoped to startup restoration of a persisted winner into an empty store.
llmq/pq_chainlock_persistence.cpp 1444–1506, 2113–2136, 3242–3269,
4311–4317. LoadBest reads a cache. llmq/quorums_chainlocks.cpp
12016–12037, 12162–12212, 12746–12753, 20989–21123. Check both durable
comparisons around preparation/verification. llmq/pq_chainlock_store.cpp
510–529, 577–592, 712–744, 936–949, 1356–1367, 1382–1509. Trusted
restoration does not write the record again. These are sufficient audit
conditions on decoded inputs and subcall results, not the full admission
implementation. They stop at installation, before later cleanup can fail.
-/

structure Recovery where
  pending : Option Keyed
  beforeVerify : Option Keyed
  afterVerify : Option Keyed
  activationParent : Nat
  eligibleHeight : Nat → Bool
  target : Nat
  preparedRevision : Nat
  lockedRevision : Nat
  configured : Bool
  participation : Bool
  baseReady : Bool
  schemaOK : Bool
  structural : Bool
  derivedLogical : Block
  storedLogical : Block
  derivedWitness : Block
  storedWitness : Block
  computedChecksum : Block
  rosterGenesis : Option Block
  exactInitializer : Bool
  canonicalSuccessor : Bool
  rejectedWitness : Bool
  duplicateHeight : Bool
  snapshotPending : Bool
  seenWitness : Bool
  exactRetainedBase : Bool
  scripts : Bool
  special : Bool
  btcc : Bool
  token : Block
  preparedContext : Buf
  rebuiltContext : Option Buf
  runtimeRoster : Bool
  preparedChecks : Bool
  verifyChecks : Bool
  publicationStarted : Bool
  emptyAtPrepare : Bool
  emptyUnderLock : Bool

def diskChecks (t : Table) (d : Recovery) (r : Keyed) : Bool :=
  d.schemaOK && d.structural && d.eligibleHeight r.height &&
  decide (d.derivedLogical = d.storedLogical ∧ d.derivedWitness = d.storedWitness ∧
    d.computedChecksum = r.identity ∧ d.rosterGenesis = some t.genesis) &&
  d.exactInitializer && d.canonicalSuccessor &&
  decide (d.activationParent < r.height ∧ d.activationParent ≤ r.prevHeight ∧
    (r.prevHeight = d.activationParent → r.prevHash ≠ 0 ∧ r.prevCursorNull = true) ∧
    (d.activationParent < r.prevHeight → d.eligibleHeight r.prevHeight = true))

/-- Remaining calls at the trusted-persistence seam. Context comparison
uses the entire observed projection. Authenticated material and actual
results of external checks are required, not reconstructed. -/
def externalChecks (d : Recovery) : Bool :=
  d.configured && d.participation && d.baseReady && !d.rejectedWitness &&
  !d.duplicateHeight && (!d.seenWitness || d.exactRetainedBase) &&
  !d.snapshotPending && d.scripts && d.special && d.btcc &&
  decide (d.token ≠ 0 ∧ d.rebuiltContext = some d.preparedContext) &&
  d.runtimeRoster && d.preparedChecks && d.publicationStarted &&
  d.emptyAtPrepare && d.emptyUnderLock

def below (t : Table) (j h : Nat) (hash : Block) : Prop :=
  h < (t.row j).height ∧
  (getAncestor t j h).map (fun i => (t.row i).hash) = some hash

instance decBelow (t : Table) (j h : Nat) (hash : Block) : Decidable (below t j h hash) := by
  unfold below
  infer_instance

/-- PrepareCandidateInternal 852–869. With no local winner the requested
local predecessor (including cursor) is copied from the statement. Thus
the declared and local GetAncestor hash tests have identical arguments
in this admission mode. The cursor remains part of the external checks. -/
def installable (t : Table) (d : Recovery) (r : Keyed) : Prop :=
  diskChecks t d r = true ∧ d.beforeVerify = some r ∧
  located t r d.target ∧ below t d.target r.prevHeight r.prevHash ∧
  externalChecks d = true ∧
  d.verifyChecks = true ∧ d.afterVerify = some r ∧ d.preparedRevision = d.lockedRevision

instance decInstallable (t : Table) (d : Recovery) (r : Keyed) :
    Decidable (installable t d r) := by
  unfold installable
  infer_instance

/-- Audit projection of the newly installed value only. None includes
missing inputs, pending import and invalid/quarantined candidates. It says
nothing about other occupants of a store or the physical DB after failure. -/
def restored (t : Table) (d : Recovery) : Option Keyed :=
  match d.pending with
  | none => none
  | some r => if installable t d r then some r else none

theorem restored_iff (t : Table) (d : Recovery) (r : Keyed) :
    restored t d = some r ↔ d.pending = some r ∧ installable t d r := by
  constructor
  · intro ok
    unfold restored at ok
    cases q : d.pending with
    | none => rw [q] at ok; cases ok
    | some s =>
      by_cases yes : installable t d s
      · have eq : s = r := by simpa [q,yes] using ok
        subst s
        exact ⟨rfl,yes⟩
      · simp [q,yes] at ok
  · rintro ⟨p,ok⟩
    simp [restored,p,ok]

theorem changed_record (t : Table) (d : Recovery)
    (moved : d.beforeVerify ≠ d.afterVerify ∨ d.preparedRevision ≠ d.lockedRevision ∨
      d.verifyChecks = false) : restored t d = none := by
  cases eq : restored t d with
  | none => rfl
  | some r =>
    obtain ⟨_,_,first,_,_,_,verified,last,rev⟩ := (restored_iff t d r).mp eq
    rcases moved with diff | diff | bad
    · exact (diff (first.trans last.symm)).elim
    · exact (diff rev).elim
    · cases bad.symm.trans verified

def LowerRow (t : Table) (j h : Nat) (hash : Block) : Prop :=
  ∃ i, t.lookup hash = some i ∧ (t.row i).height = h ∧ (t.row i).hash = hash ∧
    getAncestor t j h = some i ∧ valid t i = true ∧
    (node t i).ancestors = (node t j).ancestors.take (h+1)

theorem lower_row {t : Table} {j h : Nat} {hash : Block} (path : valid t j = true)
    (fromHash : below t j h hash) : LowerRow t j h hash := by
  obtain ⟨lt,same⟩ := fromHash
  obtain ⟨i,get,subpath,part⟩ :=
    cut (t := t) (i := j) (h := (t.row j).height) path h lt.le
  have ancestorEq : getAncestor t j h = some i := (ancestor_ids path h).trans get
  have eq : (t.row i).hash = hash := by simpa [ancestorEq] using same
  obtain ⟨_,_,lookup,height⟩ := local_facts (path_row subpath)
  rw [eq] at lookup
  refine ⟨i,lookup,height,eq,ancestorEq,?_,?_⟩
  · unfold valid
    rw [height]
    exact subpath
  · change ids t (t.row i).height i = _
    rw [height]
    exact part

theorem restore_chain {t : Table} {d : Recovery} {r : Keyed}
    (installed : restored t d = some r) :
    d.pending = some r ∧ d.beforeVerify = some r ∧ d.afterVerify = some r ∧
    d.verifyChecks = true ∧ d.preparedRevision = d.lockedRevision ∧
    located t r d.target ∧ LowerRow t d.target r.prevHeight r.prevHash := by
  obtain ⟨pending,_,early,loc,declared,_,checked,late,rev⟩ :=
    (restored_iff t d r).mp installed
  exact ⟨pending,early,late,checked,rev,loc,lower_row loc.2.1 declared⟩

/-- Selected best values are not replaced by archive-only acceptances.
This is the m_best projection of the post-admission write at 1491–1509. -/
inductive Write where
  | failed | receiptArchive | trustedUnsealed | preseal
  | live (r : Keyed) | catchup (r : Keyed) | restore (d : Recovery)

def applyWrite (t : Table) (best : Option Keyed) : Write → Option Keyed
  | .failed | .receiptArchive | .trustedUnsealed | .preseal => best
  | .live r | .catchup r => some r
  | .restore d =>
    match best with
    | some r => some r
    | none => restored t d

theorem archive_stable (t : Table) (old : Option Keyed) :
    [Write.receiptArchive,.failed,.trustedUnsealed,.preseal].foldl (applyWrite t) old = old :=
  rfl

/-- After a restore the same store is nonempty. Failed admission and a
rejected second trusted restore leave it unchanged. All successful writes,
including archive-only writes, bump m_revision (pq_chainlock_store.cpp
1491–1508). These are observations at the write, not final handler returns. -/
structure Version where
  revision : Nat
  best : Keyed

def advanceBest (v : Version) : Write → Version
  | .failed | .restore _ => v
  | .receiptArchive | .trustedUnsealed | .preseal => ⟨v.revision+1,v.best⟩
  | .live r | .catchup r => ⟨v.revision+1,r⟩

theorem revision_step (v : Version) (a : Write) :
    advanceBest v a = v ∨ v.revision < (advanceBest v a).revision := by
  cases a <;> first | exact .inl rfl | exact .inr (Nat.lt_succ_self _)

theorem revision_trace (v : Version) (later : List Write) :
    later.foldl advanceBest v = v ∨ v.revision < (later.foldl advanceBest v).revision := by
  induction later generalizing v with
  | nil => exact .inl rfl
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases revision_step v a with same | grew
    · rw [same]
      exact ih v
    · right
      rcases ih (advanceBest v a) with fixed | more
      · rw [fixed]
        exact grew
      · exact Nat.lt_trans grew more

/-! ## Active SYS/NEVM pairing and delivery

validation.cpp 4590–4615 and 4738–4746, validation.h 255,
primitives/transaction.h 872–889, uint256.cpp 11–18. The input is the
result of GetSyscoinData on the coinbase. Search for the first "nevm".
The header consists of three serialized uint256 values. Extra payload
bytes are allowed. For this comparison use the numeric GetHex convention.
No inference of execution from the mere presence of a block body.
-/

def magic : Buf := [0x6e,0x65,0x76,0x6d]

def findHeader : Buf → Option Buf
  | [] => none
  | b :: bs =>
    if (b :: bs).take 4 = magic then some ((b :: bs).drop 4)
    else findHeader bs

def headerHash (payloadBytes : Buf) : Option Block :=
  match findHeader payloadBytes with
  | none => none
  | some tail =>
    if 96 ≤ tail.length then some (BitVec.ofNat 256 (V33.Guest.number (tail.take 32).reverse))
    else none

theorem short_header {bs tail : Buf} (first : findHeader bs = some tail)
    (short : tail.length < 96) : headerHash bs = none := by
  simp [headerHash,first,Nat.not_le.mpr short]

structure Body where
  coinbaseData : Option Buf
  hasNEVMBody : Bool

def fromBody (b : Body) : Option Block :=
  if b.hasNEVMBody then b.coinbaseData.bind headerHash else none

/-- zmq/zmqpublishnotifier.cpp 407–465 and 509–520. The echo
is for the complete command, in the exact two response frames.
The observer supplies frames after deserialization. -/
def hexHash (hash : Block) : String :=
  String.ofList ((List.range 64).map fun i =>
    let d := (hash.toNat / 16^(63-i)) % 16
    Char.ofNat (if d < 10 then 48+d else 87+d))

def finalityWire (number : Nat) (hash : Block) :=
  "finality-v1:" ++ toString number ++ ":" ++ hexHash hash

structure Exchange where
  timeoutSet : Bool
  sent : Option String
  frames : Option (List String)
  finalized : Option (Nat × Block)

def echoed (x : Exchange) (wire : String) : Prop :=
  x.timeoutSet = true ∧ x.sent = some wire ∧ x.frames = some ["nevmcomms",wire]

instance decEchoed (x : Exchange) (wire : String) : Decidable (echoed x wire) := by
  unfold echoed
  infer_instance

/-- Restrict the audit to an observed successful finality exchange and
an independent finality readback. MaybePublishNEVMFinality discards the
response. No conversion from a mere flush or durable-pair echo. -/
def received (x : Exchange) (n : Nat) (hash : Block) : Option (Nat × Block) :=
  if echoed x (finalityWire n hash) then x.finalized else none

theorem echo_alone (x : Exchange) (n : Nat) (hash : Block)
    (missing : x.finalized = none) : received x n hash = none := by
  simp [received,missing]

theorem receiver_iff (x : Exchange) (n : Nat) (hash : Block) :
    received x n hash = some (n,hash) ↔
      echoed x (finalityWire n hash) ∧ x.finalized = some (n,hash) := by
  by_cases live : echoed x (finalityWire n hash) <;> simp [received,live]

/-- Distinct applied-endpoint check, validation.cpp 6161–6179.
The Nat start projection is for a decoded nonnegative start only. -/
def applied (start count expected : Nat) (reported sys : Block) : Bool :=
  decide (0 < count ∧ reported ≠ 0 ∧ sys ≠ 0 ∧ start+count ≤ 9223372036854775807 ∧
    start+count-1 = expected ∧ reported = sys)

theorem applied_number {start count expected : Nat} {reported sys : Block}
    (ok : applied start count expected reported sys = true) :
    start ≤ expected ∧ count = expected-start+1 ∧ reported = sys := by
  unfold applied at ok
  obtain ⟨pos,_,_,_,eq,same⟩ := of_decide_eq_true ok
  exact ⟨by omega,by omega,same⟩

/-! ## Reconstruct the Epoch

This sufficient route uses an empty-store import and the same unchanged
table up to publication, with a checked revision fence. Reopening or
changing the active chain requires a fresh selection. The old vector is
optional and belongs to this table. Use none for a clean reopen.
-/

structure Capture where
  recovery : Recovery
  readRevision : Nat
  oldTip : Option Nat
  coins : Block
  tip : Nat
  first : Nat
  connected : Bool
  enforced : Bool
  store : Bool
  participation : Bool
  interrupt : Bool
  startupPair : Bool
  payloadRepair : Bool
  replayDue : Bool
  pendingPQ : Bool
  finishedLatch : Bool
  exchange : Exchange
  body : Block → Body

def vector (t : Table) (b : Capture) := selected t b.oldTip b.tip

def sysHeight (b : Capture) (h : Nat) := b.first + h - 1

def pairAt (t : Table) (b : Capture) (h : Nat) : Option (Block × Block) := do
  if h = 0 then none else
    let i ← (vector t b)[sysHeight b h]?
    let hash := (t.row i).hash
    let evm ← fromBody (b.body hash)
    some (hash,evm)

def notice (t : Table) (b : Capture) : Notice :=
  { connected := b.connected
    enforced := b.enforced
    store := b.store
    participation := b.participation
    interrupt := b.interrupt
    startupPair := b.startupPair
    payloadRepair := b.payloadRepair
    obligation := b.replayDue
    pendingPQ := b.pendingPQ
    first := b.first
    best := (restored t b.recovery).map fun r => (r.height,r.hash)
    lookup := t.lookup
    target := node t b.recovery.target
    hash := (t.row b.recovery.target).hash
    tip := node t b.tip
    word := fun n => (t.row n.id).word }

def epoch (t : Table) (b : Capture) : Epoch :=
  let p := notice t b
  ⟨p,b.finishedLatch,received b.exchange (payload p).1 p.hash,pairAt t b⟩

def branchInput (t : Table) (b : Capture) : Prop :=
  usableOld t b.oldTip = true ∧ b.coins ≠ 0 ∧ choose t b.oldTip b.coins = some b.tip ∧
  valid t b.tip = true ∧ (t.row b.tip).hash = b.coins

instance decBranchInput (t : Table) (b : Capture) : Decidable (branchInput t b) := by
  unfold branchInput
  infer_instance

/-- Observe the block hash at the statement height via the actual tip
walk. No assumption on the relation between two ancestor arrays. -/
def selectedHash (t : Table) (b : Capture) (r : Keyed) :=
  ((vector t b)[r.height]?).map (fun j => (t.row j).hash)

theorem active_winner {t : Table} {b : Capture} {r : Keyed}
    (chain : branchInput t b) (loc : located t r b.recovery.target)
    (hit : selectedHash t b r = some r.hash) :
    (vector t b)[r.height]? = some b.recovery.target ∧
    onBranch (node t b.tip) (node t b.recovery.target) = true ∧
    (node t b.recovery.target).ancestors =
      (node t b.tip).ancestors.take ((node t b.recovery.target).height+1) := by
  unfold selectedHash at hit
  cases pos : (vector t b)[r.height]? with
  | none => rw [pos] at hit; cases hit
  | some j =>
    have hash : (t.row j).hash = r.hash := by simpa [pos] using hit
    obtain ⟨_,lookup,_,active,_,_⟩ := selection (t := t) (old := b.oldTip)
      (tip := b.tip) (i := j) (h := r.height) chain.1 chain.2.2.2.1 pos
    rw [hash] at lookup
    have eq := Option.some.inj (lookup.symm.trans ((index_iff _ _ _).mp loc.1).1)
    subst j
    exact ⟨rfl,active,(common chain.2.2.2.1 active).2.2⟩

/-- Publish guards at quorums_chainlocks.cpp 22598–22632. These are
raw flags and a raw word. Neither the ancestor projection nor a finality
verdict occurs in this test. The latch plus absence of a pending startup
pair is the fast IsInitialBlockDownload branch (validation.cpp 3484–3497). -/
def controls (t : Table) (b : Capture) : Prop :=
  b.connected = true ∧ b.enforced = true ∧ b.store = true ∧ b.participation = true ∧
  b.interrupt = false ∧ b.startupPair = false ∧ b.payloadRepair = false ∧
  b.replayDue = false ∧ b.pendingPQ = false ∧
  b.first ≤ (t.row b.recovery.target).height ∧
  CorePersist.failed (t.row b.recovery.target).word = false ∧
  5 ≤ (7 &&& (t.row b.recovery.target).word) ∧
  (t.row b.recovery.target).word.testBit 8 = false

instance decControls (t : Table) (b : Capture) : Decidable (controls t b) := by
  unfold controls
  infer_instance

def ready (t : Table) (b : Capture) (r : Keyed) : Prop :=
  restored t b.recovery = some r ∧ b.readRevision = b.recovery.lockedRevision + 1 ∧
  branchInput t b ∧ selectedHash t b r = some r.hash ∧ controls t b

instance decReady (t : Table) (b : Capture) (r : Keyed) : Decidable (ready t b r) := by
  unfold ready
  infer_instance

/-- Equality of revisions suffices for the entire record over this
store lifetime, even if calls failed between restore and GetBestRecord.
A new process may reuse revision numbers and needs a new trace. -/
theorem read_fence {t : Table} {b : Capture} {r : Keyed} (src : ready t b r)
    (later : List Write)
    (read : (later.foldl advanceBest ⟨b.recovery.lockedRevision+1,r⟩).revision = b.readRevision) :
    (later.foldl advanceBest ⟨b.recovery.lockedRevision+1,r⟩).best = r ∧
    (notice t b).best = some (r.height,r.hash) := by
  have stable := src.2.1
  have same : later.foldl advanceBest ⟨b.recovery.lockedRevision+1,r⟩ =
      ⟨b.recovery.lockedRevision+1,r⟩ := by
    rcases revision_trace ⟨b.recovery.lockedRevision+1,r⟩ later with no | more
    · exact no
    · rw [read,stable] at more
      exact (Nat.lt_irrefl _ more).elim
  constructor
  · rw [same]
  · simp only [notice,src.1,Option.map_some]

theorem dispatch {t : Table} {b : Capture} {r : Keyed} (src : ready t b r) :
    publishable (notice t b) ∧ payload (notice t b) = (r.height-b.first+1,r.hash) ∧
    (notice t b).target.ancestors =
      (notice t b).tip.ancestors.take ((notice t b).target.height+1) := by
  obtain ⟨installed,_,chain,hit,ctl⟩ := src
  have loc := (restore_chain installed).2.2.2.2.2.1
  obtain ⟨_,active,part⟩ := active_winner chain loc hit
  obtain ⟨look,height⟩ := (index_iff _ _ _).mp loc.1
  have hash := loc.2.2
  have best : (notice t b).best = some ((notice t b).target.height,(notice t b).hash) := by
    simp only [notice,installed,Option.map_some,node,height,hash]
  have key : (notice t b).lookup (notice t b).hash = some (notice t b).target.id := by
    change t.lookup (t.row b.recovery.target).hash = some b.recovery.target
    rw [hash]
    exact look
  obtain ⟨a,c,d,e,f,g,h,i,j,k,l,m,n⟩ := ctl
  refine ⟨⟨a,c,d,e,f,g,h,i,j,best,key,k,l,m,n,active⟩,?_,part⟩
  simp only [payload,notice,node,height,hash]

/-- The command alone is insufficient. After the source guards, the
remaining confirmation test reduces to the latch, exact echo and
independent receiver readback of this very height and SYS hash. -/
theorem confirmed_iff {t : Table} {b : Capture} {r : Keyed} (src : ready t b r) :
    confirmed (epoch t b) ↔ b.finishedLatch = true ∧
      echoed b.exchange (finalityWire (r.height-b.first+1) r.hash) ∧
      b.exchange.finalized = some (r.height-b.first+1,r.hash) := by
  obtain ⟨pub,msg,part⟩ := dispatch src
  have cmd : finalityCommand (notice t b) = some (payload (notice t b)) :=
    ite_eq_left pub
  have eq : received b.exchange (payload (notice t b)).1 (notice t b).hash =
      some (payload (notice t b)) ↔
      echoed b.exchange (finalityWire (r.height-b.first+1) r.hash) ∧
      b.exchange.finalized = some (r.height-b.first+1,r.hash) := by
    change received b.exchange (payload (notice t b)).1 (payload (notice t b)).2 =
      some (payload (notice t b)) ↔ _
    rw [msg]
    exact receiver_iff _ _ _
  change (b.finishedLatch = true ∧ finalityCommand (notice t b) = some (payload (notice t b)) ∧
    received b.exchange (payload (notice t b)).1 (notice t b).hash = some (payload (notice t b)) ∧
    (notice t b).target.ancestors = (notice t b).tip.ancestors.take
      ((notice t b).target.height+1)) ↔ _
  constructor
  · rintro ⟨latch,_,got,_⟩
    exact ⟨latch,eq.mp got⟩
  · rintro ⟨latch,observed⟩
    exact ⟨latch,cmd,eq.mpr observed,part⟩

/-! ## From raw selected rows to CorePersist.aligned

Use the physical block selected by height and obtain its SYS identity
from the index. The independent NEVM canonical read must match the
coinbase header. Only the raw word, body and replay are tested here.
This is independent of any Era or settlement transaction.
-/

structure Log where
  base : Chain
  header : Option Nat
  txs : List Tx
  initial : Store
  events : List IndexEvent
  disk : Option Nat
  dirty : Bool

def snapshot (t : Table) (b : Capture) (l : Log) : Local :=
  ⟨{ l.base with store := b.store, completed := b.finishedLatch },
    some b.tip,l.header,b.participation,restored t b.recovery⟩

def archive (t : Table) (b : Capture) (l : Log) (i : Nat) : Archive :=
  ⟨visit t (snapshot t b l) i l.txs,l.initial,l.events,⟨(t.row i).word,l.disk,l.dirty⟩⟩

def observations (t : Table) (b : Capture) (db : Index) (l : Log) (h i : Nat) : Prop :=
  0 < h ∧ h ≤ (t.row b.recovery.target).height - b.first + 1 ∧
  (vector t b)[sysHeight b h]? = some i ∧
  fromBody (b.body (t.row i).hash) = some (db.canonical h) ∧
  l.base.handler = true ∧ usableIndex (t.row i).word = true ∧
  (t.row i).word.testBit 13 = true ∧ (t.row i).word.testBit 14 = true ∧
  CorePersist.replay (archive t b l i).v.key l.initial l.events =
    some ⟨(t.row i).word,l.disk,l.dirty⟩ ∧
  ((t.row i).word.testBit 15 = false → clean l.initial = true)

instance decObservations (t : Table) (b : Capture) (db : Index) (l : Log) (h i : Nat) :
    Decidable (observations t b db l h i) := by
  unfold observations
  infer_instance

theorem row_alignment {t : Table} {b : Capture} {db : Index} {l : Log} {h i : Nat}
    (chain : branchInput t b) (obs : observations t b db l h i) :
    aligned (epoch t b) db h (archive t b l i) := by
  obtain ⟨positive,within,pos,body,_,usable,indexed,carrier,run,seed⟩ := obs
  obtain ⟨height,look,_,active,_,_⟩ := selection (t := t) (old := b.oldTip)
    (tip := b.tip) (i := i) (h := sysHeight b h) chain.1 chain.2.2.2.1 pos
  have pair : pairAt t b h = some ((t.row i).hash,db.canonical h) := by
    simp [pairAt,Nat.ne_of_gt positive,pos,body]
  have offset : b.first + h = (t.row i).height + 1 := by
    unfold sysHeight at height
    omega
  exact ⟨positive,offset,within,pair,look,active,rfl,usable,rfl,indexed,carrier,run,seed⟩

/-- Turn selected, fully audited observations into the actual prefix
test for this carrier. Includes rows still flagged UNCHECKED. -/
theorem row_prefix {t : Table} {b : Capture} {db : Index} {l : Log}
    {r : Keyed} {h i : Nat} (src : ready t b r) (obs : observations t b db l h i) :
    PrefixAt (archive t b l i).v.e ∧
    getAncestor t b.recovery.target (t.row i).height = some i ∧
    acceptedBranch t r (t.row i).height (t.row i).hash = .agrees := by
  obtain ⟨installed,_,chain,hit,ctl⟩ := src
  have loc := (restore_chain installed).2.2.2.2.2.1
  obtain ⟨_,_,part⟩ := active_winner chain loc hit
  obtain ⟨positive,within,pos,_,handler,_,_,_,_,_⟩ := obs
  obtain ⟨height,_,row,active,_,_⟩ := selection (t := t) (old := b.oldTip)
    (tip := b.tip) (h := sysHeight b h) (i := i) chain.1 chain.2.2.2.1 pos
  obtain ⟨_,_,store,_,_,_,_,_,_,start,_,_,_⟩ := ctl
  have targetHeight := ((index_iff _ _ _).mp loc.1).2
  unfold sysHeight at height
  have le : (t.row i).height ≤ (t.row b.recovery.target).height := by omega
  have ancestorEq : getAncestor t b.recovery.target (t.row i).height = some i := by
    rw [ancestor_ids loc.2.1,part,List.getElem?_take_of_lt (show (t.row i).height < (node t b.recovery.target).height + 1 from Nat.lt_succ_of_le le)]
    exact of_decide_eq_true active
  have bound : (t.row i).height ≤ r.height := le.trans targetHeight.le
  have pre := (lookup_prefix (t := t) (c := snapshot t b l) (i := i) (r := r)
    installed loc).mpr ⟨handler,store,bound,ancestorEq⟩
  exact ⟨pre,ancestorEq,(branch_match loc.1 loc.2.1 loc.2.2 row bound).mpr ancestorEq⟩

/-- An observation audit, not a protocol acceptance function. Missing data
is a separate result. A failure is never converted to a positive record.
The first failure in this audit is independent of Core's rejection order. -/
inductive Finding where
  | unavailable | importGap | stale | detached | withheld | noReadback
  | unlinked | coveredUnchecked | verifiedHistory
  deriving DecidableEq

def inspect (t : Table) (b : Capture) (db : Index) (l : Log) (h : Nat) : Finding :=
  match restored t b.recovery with
  | none => .importGap
  | some r =>
    if b.readRevision ≠ b.recovery.lockedRevision+1 ∨ ¬branchInput t b then .stale
    else if selectedHash t b r ≠ some r.hash then .detached
    else if ¬controls t b ∨ b.finishedLatch ≠ true then .withheld
    else if received b.exchange (r.height-b.first+1) r.hash ≠
        some (r.height-b.first+1,r.hash) then .noReadback
    else
      match (vector t b)[sysHeight b h]? with
      | none => .unavailable
      | some i =>
        if observations t b db l h i then
          if (t.row i).word.testBit 15 then .coveredUnchecked else .verifiedHistory
        else .unlinked

def report (t : Table) (b : Capture) (db : Index) (l : Option Log) (h : Nat) : Finding :=
  match l with
  | none => .unavailable
  | some log => inspect t b db log h

def positive : Finding → Bool
  | .coveredUnchecked | .verifiedHistory => true
  | _ => false

theorem inspect_facts {t : Table} {b : Capture} {db : Index} {l : Log} {h : Nat}
    (ok : positive (inspect t b db l h) = true) :
    ∃ r i, ready t b r ∧ confirmed (epoch t b) ∧ observations t b db l h i ∧
      inspect t b db l h =
        (if (t.row i).word.testBit 15 then .coveredUnchecked else .verifiedHistory) := by
  generalize answer : inspect t b db l h = out at ok ⊢
  have reject : ∀ f, positive f = false → f = out → False := by
    intro f no same
    rw [same,ok] at no
    cases no
  unfold inspect at answer
  cases read : restored t b.recovery with
  | none =>
    simp only [read] at answer
    exact (reject .importGap rfl answer).elim
  | some r =>
    simp only [read] at answer
    split at answer
    · exact (reject .stale rfl answer).elim
    rename_i stable
    obtain ⟨rev,validBranch⟩ := not_or.mp stable
    split at answer
    · exact (reject .detached rfl answer).elim
    rename_i seen
    split at answer
    · exact (reject .withheld rfl answer).elim
    rename_i go
    obtain ⟨ctl,latch⟩ := not_or.mp go
    have src : ready t b r :=
      ⟨read,not_not.mp rev,not_not.mp validBranch,not_not.mp seen,not_not.mp ctl⟩
    split at answer
    · exact (reject .noReadback rfl answer).elim
    rename_i got
    have ack := (confirmed_iff src).mpr ⟨not_not.mp latch,(receiver_iff _ _ _).mp (not_not.mp got)⟩
    cases pos : (vector t b)[sysHeight b h]? with
    | none =>
      simp only [pos] at answer
      exact (reject .unavailable rfl answer).elim
    | some i =>
      simp only [pos] at answer
      by_cases data : observations t b db l h i
      · rw [ite_eq_left data] at answer
        exact ⟨r,i,src,ack,data,answer.symm⟩
      · rw [ite_eq_right data] at answer
        exact (reject .unlinked rfl answer).elim

theorem from_report {t : Table} {b : Capture} {db : Index} {log : Option Log} {h : Nat}
    (ok : positive (report t b db log h) = true) :
    ∃ l i, log = some l ∧ confirmed (epoch t b) ∧
      aligned (epoch t b) db h (archive t b l i) ∧ Account (epoch t b) db h (archive t b l i) ∧
      PrefixAt (archive t b l i).v.e ∧ getAncestor t b.recovery.target (t.row i).height = some i ∧
      ∀ k x, AtSlot (archive t b l i).v k x →
        (report t b db log h = .coveredUnchecked ∧ (t.row i).word.testBit 15 = true) ∨
        (report t b db log h = .verifiedHistory ∧ Earlier (archive t b l i).v l.events k x) := by
  cases log with
  | none => cases ok
  | some l =>
    obtain ⟨r,i,src,ack,data,labelEq⟩ :=
      inspect_facts (t := t) (b := b) (db := db) (l := l) (h := h) ok
    have join := row_alignment src.2.2.1 data
    have evidence := CorePersist.account ack join
    obtain ⟨pre,ancestorEq,_⟩ := row_prefix src data
    refine ⟨l,i,rfl,ack,join,evidence,pre,ancestorEq,?_⟩
    intro k x occ
    have each := evidence.2.2.2.2.2.2.2 k x occ
    change inspect t b db l h = .coveredUnchecked ∧ _ ∨ inspect t b db l h = .verifiedHistory ∧ _
    rw [labelEq]
    rcases each with ⟨clear,hist⟩ | ⟨pending,_,_⟩
    · change (t.row i).word.testBit 15 = false at clear
      exact .inr ⟨by simp [clear],hist⟩
    · change (t.row i).word.testBit 15 = true at pending
      exact .inl ⟨by simp [pending],pending⟩

/-! ## Optional deferred-replay endpoint

validation.cpp 3954–3964, 5014–5043, 5905–5929, 6106–6129 and
zmq/zmqpublishnotifier.cpp 679–732. Inputs start after the last replay
send or an already-applied prefix. Use canonical decimal and lower-case
hex frames as a sufficient subset of the accepted block-info encodings.
"durable-pair-v1" acknowledges the applied endpoint. The following
result provides no finality readback and does not assume confirmed.
-/

structure Endpoint where
  count : Nat
  hash : Block
  throughHeight : Nat
  throughHash : Block
  flushCall : Exchange
  statusReady : Bool
  infoTimeout : Bool
  infoSent : Bool
  infoFrames : Option (List String)
  beforeFence : Bool
  durableCall : Exchange
  afterFence : Bool
  finalizedMarker : Bool

def durableWire (count : Nat) (hash : Block) :=
  "durable-pair-v1:" ++ toString count ++ ":" ++ hexHash hash

def exactEnd (t : Table) (b : Capture) (x : Endpoint) : Prop :=
  x.throughHeight = (t.row b.tip).height ∧ x.throughHash = (t.row b.tip).hash

instance decExactEnd (t : Table) (b : Capture) (x : Endpoint) : Decidable (exactEnd t b x) := by
  unfold exactEnd
  infer_instance

def drained (start : Nat) (x : Endpoint) : Prop :=
  x.flushCall.timeoutSet = true ∧ x.flushCall.sent = some "flush" ∧
  x.flushCall.frames = some ["nevmcomms","flushed"] ∧
  x.statusReady = true ∧ x.infoTimeout = true ∧ x.infoSent = true ∧
  x.infoFrames = some ["nevmblockinfo",toString x.count,hexHash x.hash] ∧
  applied start x.count x.throughHeight x.hash x.throughHash = true

instance decDrained (start : Nat) (x : Endpoint) : Decidable (drained start x) := by
  unfold drained
  infer_instance

inductive EndResult where
  | unconfirmed | retry | denied | lostDurability | markerFailed | complete
  deriving DecidableEq

def finishReplay (t : Table) (b : Capture) (x : Endpoint) : EndResult :=
  if ¬drained b.first x then .unconfirmed
  else if ¬exactEnd t b x then .retry
  else if ¬x.beforeFence = true then .denied
  else if ¬(b.connected = true ∧ b.interrupt = false ∧
    echoed x.durableCall (durableWire x.count x.hash)) then .lostDurability
  else if ¬x.afterFence = true then .denied
  else if ¬x.finalizedMarker = true then .markerFailed
  else .complete

/-- An equal-height reorganisation can return true from the finalizer
while clearing complete. Such a return does not release the marker. -/
theorem changed_tip {t : Table} {b : Capture} {x : Endpoint}
    (appliedEnd : drained b.first x) (changed : x.throughHash ≠ (t.row b.tip).hash) :
    finishReplay t b x = .retry := by
  have different : ¬exactEnd t b x := fun h => changed h.2
  rw [finishReplay,ite_eq_right (not_not.mpr appliedEnd),ite_eq_left different]

theorem durable_endpoint {t : Table} {b : Capture} {x : Endpoint} {r : Keyed}
    (src : ready t b r) (done : finishReplay t b x = .complete) :
    x.hash = (t.row b.tip).hash ∧ x.count = (t.row b.tip).height - b.first + 1 ∧
    echoed x.durableCall (durableWire x.count x.hash) ∧
    x.beforeFence = true ∧ x.afterFence = true ∧ x.finalizedMarker = true ∧
    (payload (notice t b)).1 ≤ x.count ∧
    getAncestor t b.tip r.height = some b.recovery.target := by
  unfold finishReplay at done
  split at done
  · cases done
  rename_i drain
  split at done
  · cases done
  rename_i tip
  split at done
  · cases done
  rename_i auth1
  split at done
  · cases done
  rename_i fence
  split at done
  · cases done
  rename_i auth2
  split at done
  · cases done
  rename_i marker
  obtain ⟨_,_,_,_,_,_,_,ap⟩ := not_not.mp drain
  obtain ⟨height,hash⟩ := not_not.mp tip
  obtain ⟨_,number,same⟩ := applied_number ap
  have loc := (restore_chain src.1).2.2.2.2.2.1
  obtain ⟨_,active,_⟩ := active_winner src.2.2.1 loc src.2.2.2.1
  have chain := src.2.2.1
  have ancestorEq := (on_branch chain.2.2.2.1 b.recovery.target).mp active
  have le : (t.row b.recovery.target).height ≤ (t.row b.tip).height :=
    (common chain.2.2.2.1 active).2.1
  rw [((index_iff _ _ _).mp loc.1).2] at ancestorEq
  rw [height] at number
  refine ⟨same.trans hash,number,(not_not.mp fence).2.2,not_not.mp auth1,
    not_not.mp auth2,not_not.mp marker,?_,ancestorEq⟩
  change (t.row b.recovery.target).height - b.first + 1 ≤ x.count
  omega

/-! ## Reopened rows and the original population -/

theorem split_restart {key : CorePersist.Key} {s z : Store} (xs ys : List IndexEvent)
    (image : CorePersist.Image) (run : CorePersist.replay key s (xs ++ .restart image :: ys) = some z) :
    ∃ m, CorePersist.replay key s xs = some m ∧ m.disk = some image.word ∧
      image.dbKey = key.hash ∧ image.header = key.hash ∧ image.height = key.height ∧
      CorePersist.replay key ⟨image.word,some image.word,false⟩ ys = some z := by
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append,CorePersist.replay] at run
    split at run
    · rename_i good
      have checks : image.dbKey = key.hash ∧ image.header = key.hash ∧
          image.height = key.height ∧ s.disk = some image.word := of_decide_eq_true good
      exact ⟨s,rfl,checks.2.2.2,checks.1,checks.2.1,checks.2.2.1,run⟩
    · cases run
  | cons a rest ih =>
    rw [List.cons_append,CorePersist.replay] at run
    split at run
    · rename_i join
      obtain ⟨m,pre,more⟩ := ih run
      refine ⟨m,?_,more⟩
      rw [CorePersist.replay,ite_eq_left join]
      exact pre
    · cases run

/-- A checked restart in the selected block's log has a specific earlier
successful batch, with the ordered verified occurrence strictly before that
batch. Changes after that restart are allowed. No durability conclusion
about present sidecar bytes or the finality store follows from this batch. -/
theorem recovered_history {t : Table} {b : Capture} {db : Index} {l : Log}
    {h i k : Nat} {x : Claim} {xs ys : List IndexEvent} {image : CorePersist.Image}
    (obs : observations t b db l h i) (seed : clean l.initial = true)
    (atRestart : l.events = xs ++ .restart image :: ys)
    (checked : prior (statusBits image.word) = true)
    (occ : AtSlot (archive t b l i).v k x) :
    image.dbKey = (t.row i).hash ∧ image.header = (t.row i).hash ∧
    image.height = (t.row i).height ∧
    ∃ before after batch, xs = before ++ IndexEvent.save batch :: after ∧
      Earlier (archive t b l i).v before k x ∧ batch.batchOK = true ∧
      (batch.dirtyFiles = true → batch.filesOK = true) ∧
      (batch.database = true → batch.syncOK = true) := by
  obtain ⟨_,_,_,_,_,_,_,_,run,_⟩ := obs
  rw [atRestart] at run
  obtain ⟨m,pre,was,key,header,height,_⟩ := split_restart xs ys image run
  obtain ⟨a,d,batch,_,eq,_,_,_,hist,ok,files,sync⟩ :=
    CorePersist.durable_occurrence (v := (archive t b l i).v) pre seed was checked occ
  exact ⟨key,header,height,a,d,batch,eq,hist,ok,files,sync⟩

/-- A publication attempt that passed the other flags still cannot issue
a command for a target no longer on the selected branch. -/
theorem no_detached_command {t : Table} {b : Capture}
    (good : usableOld t b.oldTip = true)
    (lost : (vector t b)[(t.row b.recovery.target).height]? ≠ some b.recovery.target) :
    finalityCommand (notice t b) = none ∧ ¬confirmed (epoch t b) := by
  have off := replaced (t := t) (old := b.oldTip) (tip := b.tip) (i := b.recovery.target)
    good lost
  have no : ¬publishable (notice t b) := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,active⟩
    cases off.symm.trans active
  have cmd : finalityCommand (notice t b) = none := ite_eq_right no
  refine ⟨cmd,?_⟩
  intro confirmedHere
  exact no (CorePersist.confirmation _ confirmedHere).1

/-- Exact partition by BOTH the original ordered outcomes and the
ancestry finding, for every original subpopulation. This includes
unavailable logs, failed jobs, repeated attempts and reorgs. No new
price, sampling law or successful-execution condition is introduced. -/
def joint {C : Type} (events : C → List CoreOmission.Event)
    (finding : C → Finding) (c : C) := (CoreOmission.history events c,finding c)

def bill {C : Type} (events : C → List CoreOmission.Event)
    (finding : C → Finding) (cs sub : Finset C) : Nat :=
  ∑ label ∈ cs.image (joint events finding),
    (sub.filter fun c => joint events finding c = label).card

theorem same_bill {C : Type} (events : C → List CoreOmission.Event)
    (finding : C → Finding) {cs sub : Finset C} (incl : sub ⊆ cs) :
    bill events finding cs sub = CoreOmission.tally events cs sub := by
  rw [CoreOmission.tally_exact events incl]
  have maps : Set.MapsTo (joint events finding) ↑sub ↑(cs.image (joint events finding)) :=
    fun c mem => Finset.mem_image_of_mem _ (incl mem)
  exact (Finset.card_eq_sum_card_fiberwise maps).symm

/-!
Boundary of this module.

* Pin the actual active chainstate, coins, map keys, headers, pointer
  identities, populated rows and call epochs. The validated edge path
  must be complete to configured genesis. Best header, tip and signed
  target are separate. Failed callbacks after SetTip do not undo it
  (validation.cpp 8341–8347, 8607–8618). A replacement snapshot or
  restart needs fresh pointer observations. A partially built index
  is insufficient. The arithmetic projection uses in-range decoded
  heights, true status words, nonwrapping revisions and actual MTP/work.
* Supply authoritative disk decoding, exact certificate/roster identity,
  schedule/initializer and external verification results, snapshot
  authorization, complete context equality and store transitions. Verify
  the sync and reopen provenance of the persisted BEST record externally.
  The two LoadBest calls are cache reads. Live and catch-up admission,
  changes after the revision fence and rollback are not inferred from
  startup. A changed or missing anchor needs new evidence.
* Supply the selected coinbase and ordered transaction projections,
  actual worker/FFI events, complete per-block log and real host return
  values. Check the GetHex numeric convention against the receiver.
  The observed reply must be for the same call and receiver. Confirmed
  requires a separate finalized-pair read, including branch continuity
  through the observation. An applied tip is not this readback.
* No statement here authenticates a signature, creates release evidence,
  or proves a new settlement. The historical witness may differ from
  today's bytes. The covered unchecked case need not have such a witness.
-/

#print axioms Entry
#print axioms Table
#print axioms parent
#print axioms localRow
#print axioms local_facts
#print axioms invertOne
#print axioms skipHeight
#print axioms prefer
#print axioms prefer_bound
#print axioms travel
#print axioms getAncestor
#print axioms edge
#print axioms checkPath
#print axioms valid
#print axioms backwards
#print axioms ids
#print axioms node
#print axioms path_row
#print axioms path_down
#print axioms ids_next
#print axioms size_ids
#print axioms self_id
#print axioms cut
#print axioms at_id
#print axioms travel_ids
#print axioms ancestor_ids
#print axioms on_branch
#print axioms common
#print axioms paint
#print axioms priorVector
#print axioms usableOld
#print axioms shared
#print axioms paint_correct
#print axioms selected
#print axioms choose
#print axioms chosen_lookup
#print axioms selection
#print axioms replaced
#print axioms Keyed
#print axioms Keyed.statement
#print axioms indexOf
#print axioms index_iff
#print axioms Relation
#print axioms acceptedBranch
#print axioms branch_decision
#print axioms branch_match
#print axioms located
#print axioms decLocated
#print axioms Local
#print axioms bindChain
#print axioms fallback
#print axioms reference
#print axioms exact_clock
#print axioms lookup_prefix
#print axioms no_record
#print axioms stale_record
#print axioms visit
#print axioms after_ibd
#print axioms absent_fresh
#print axioms Recovery
#print axioms diskChecks
#print axioms externalChecks
#print axioms below
#print axioms decBelow
#print axioms installable
#print axioms decInstallable
#print axioms restored
#print axioms restored_iff
#print axioms changed_record
#print axioms LowerRow
#print axioms lower_row
#print axioms restore_chain
#print axioms Write
#print axioms applyWrite
#print axioms archive_stable
#print axioms Version
#print axioms advanceBest
#print axioms revision_step
#print axioms revision_trace
#print axioms magic
#print axioms findHeader
#print axioms headerHash
#print axioms short_header
#print axioms Body
#print axioms fromBody
#print axioms hexHash
#print axioms finalityWire
#print axioms Exchange
#print axioms echoed
#print axioms decEchoed
#print axioms received
#print axioms echo_alone
#print axioms receiver_iff
#print axioms applied
#print axioms applied_number
#print axioms Capture
#print axioms vector
#print axioms sysHeight
#print axioms pairAt
#print axioms notice
#print axioms epoch
#print axioms branchInput
#print axioms decBranchInput
#print axioms selectedHash
#print axioms active_winner
#print axioms controls
#print axioms decControls
#print axioms ready
#print axioms decReady
#print axioms read_fence
#print axioms dispatch
#print axioms confirmed_iff
#print axioms Log
#print axioms snapshot
#print axioms archive
#print axioms observations
#print axioms decObservations
#print axioms row_alignment
#print axioms row_prefix
#print axioms Finding
#print axioms inspect
#print axioms report
#print axioms positive
#print axioms inspect_facts
#print axioms from_report
#print axioms Endpoint
#print axioms durableWire
#print axioms exactEnd
#print axioms decExactEnd
#print axioms drained
#print axioms decDrained
#print axioms EndResult
#print axioms finishReplay
#print axioms changed_tip
#print axioms durable_endpoint
#print axioms split_restart
#print axioms recovered_history
#print axioms no_detached_command
#print axioms joint
#print axioms bill
#print axioms same_bill

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreAncestry
