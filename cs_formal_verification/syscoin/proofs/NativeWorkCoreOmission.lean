import NativeWorkCoreResult
import NativeWorkCoreReceiptControl
import NativeWorkReleaseFailureSource
import NativeWorkReleaseCensus
import NativeWorkReleaseCoverageCount
import NativeWorkReceiptCoverage
import NativeWorkSourceHistory

/-!
FF09 v33. Core PoDA omission and retry. Lean 4.35.0.
Airbender 1991ff2281131105c7f8952a2c202a675b9cd5bc plus the round103 imports
NativeWorkCoreResult        e8d26bca2cd0c5e5b509c638b8c41d231a9535e16359ec93b9215f6188d39a20
NativeWorkCoreReceiptControl afe406b71185428c175c2384704bc0363d1ac07101b85b23fa3a797dd4855567

Core 6d0deb02a6d31c14c78779d4f00be7480ecb1747. Source locations below
are at this revision. Paths are relative to src/. Inputs are projections
of CBlock.vtx in occurrence order. Scripts and sidecars are separate.
The projection starts after C++ transaction deserialization. Use the
representation at each actual invocation, including FillNEVMData effects
(validation.cpp 6266–6284). The path records host events only if reached.
No sorting by txid, key, receipt status or outcome is permitted here.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreOmission

open NativeChain (Digest)
open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf keccak)
open CoreResult (Claim ThreadPath Context Verdict)
open ReleaseFailureSource (Flags)
open Finset

attribute [local irreducible] V33.Guest.keccak CoreResult.check
  ReleaseStream.check ReleaseStream.readWire V33.NativeRoute.Release.output
  ReleaseReadback.model

variable {C T U B K A D : Type} {bits : Nat}

/-! ## Transaction representation

primitives/transaction.cpp 32–62,393–396,475–477,496–552,731–774,
primitives/transaction.h 62,72–82,441–489, script/script.h 38,553–555,
script/script.cpp 294–344, version.h 14, serialize.h 382–411,963–980.
PROTOCOL_VERSION has no SERIALIZE_TRANSACTION_PODA bit. The only
canonical CompactSizes that survive hash decoding are 32 and 33.
A failed final GetOp is significant even with a residual script byte.
-/

structure Out where
  script : Buf
  aux : Buf

structure Tx where
  version : Int
  txid : BitVec 256
  outputs : List Out
  path : ThreadPath

def nevm (t : Tx) : Bool := decide (t.version = 137)

def selectable (o : Out) : Bool :=
  decide (o.script.head? = some 0x6a ∨ 10000 < o.script.length)

def hasAux (os : List Out) : Bool := os.any fun o => !o.aux.isEmpty

/-- Record stray bytes on either side of the first unspendable output.
Defer their rejection until after the null-payload test. -/
def pick : List Out → Option (Out × Bool)
  | [] => none
  | o :: os =>
    if selectable o then some (o,hasAux os)
    else (pick os).map fun p => (p.1,!o.aux.isEmpty || p.2)

def pushed (n : Nat) (bs : Buf) : Option (Buf × Buf) :=
  if n ≤ bs.length then some (bs.take n,bs.drop n) else none

def getOp : Buf → Option (Buf × Buf)
  | [] => none
  | op :: bs =>
    if op.toNat < 76 then pushed op.toNat bs
    else if op = 76 then
      match bs with
      | a :: rest => pushed a.toNat rest
      | _ => none
    else if op = 77 then
      match bs with
      | a :: b :: rest => pushed (a.toNat + 256*b.toNat) rest
      | _ => none
    else if op = 78 then
      match bs with
      | a :: b :: c :: d :: rest =>
        pushed (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat) rest
      | _ => none
    else some ([],bs)

def sysData : Buf → Option Buf
  | [] => none
  | op :: bs => do
    if op ≠ 0x6a then none else
    let p ← getOp bs
    let pair ← if 36 ≤ p.1.length ∧ p.1.take 4 = [0xaa,0x21,0xa9,0xed] then
        getOp p.2 else some p
    if (getOp pair.2).isSome then none else some pair.1

inductive Kind where
  | legacy | blake | native
  deriving DecidableEq

def readId (bs : Buf) : Hash := fun i => bs[i.val]?.getD 0

def packet : Buf → Option (Kind × Hash)
  | [] => none
  | n :: bs =>
    if n = 32 ∧ bs.length = 32 then some (.legacy,readId bs)
    else match bs with
      | [] => none
      | tag :: tail =>
        if n = 33 ∧ tail.length = 32 then
          if tag = 1 then some (.blake,readId tail)
          else if tag = 2 then some (.native,readId tail)
          else none
        else none

/-- The row is shared storage for the payload fields. Only kind native
uses Claim.tag or Claim.queueOK. Ordinary keys have no type prefix. -/
structure Payload where
  kind : Kind
  row : Claim

def Payload.key (p : Payload) : Buf :=
  if p.kind = .native then p.row.tag else List.ofFn p.row.receipt

def nativeRow (p : Payload) : Option Claim :=
  if p.kind = .native then some p.row else none

def asClaim (id : BitVec 256) (q : Hash) (bs : Buf) (path : ThreadPath) : Claim :=
  ⟨id,q,if bs.isEmpty then none else some bs,path⟩

theorem wire_eq (id : BitVec 256) (q : Hash) (bs : Buf) (path : ThreadPath) :
    (asClaim id q bs path).wire = bs := by
  cases bs <;> rfl

def decodeTx (t : Tx) : Option (Payload × Bool) := do
  let (out,stray) ← pick t.outputs
  let data ← sysData out.script
  let (kind,q) ← packet data
  return (⟨kind,asClaim t.txid q out.aux t.path⟩,stray)

/-- The single direct push form used to exercise the raw extraction path. -/
def scriptFor (q : Hash) : Buf := 0x6a :: 34 :: 33 :: typed q

def nativeTx (id : BitVec 256) (q : Hash) (bs : Buf) (path : ThreadPath) : Tx :=
  ⟨137,id,[⟨scriptFor q,bs⟩],path⟩

private theorem direct_push (bs : Buf) (h : bs.length = 34) :
    sysData (0x6a :: 34 :: bs) = some bs := by
  have push : getOp (34 :: bs) = some (bs,[]) := by
    change pushed 34 bs = _
    rw [pushed,ite_eq_left (Nat.le_of_eq h.symm)]
    rw [← h,List.take_length,List.drop_eq_nil_of_le le_rfl]
  have small : ¬ 36 ≤ bs.length := by omega
  have last : getOp [] = none := rfl
  rw [sysData]
  simp only [ne_eq,not_true_eq_false,↓reduceIte,push,Option.bind_eq_bind,Option.bind_some]
  simp only [small,false_and,↓reduceIte,last,Option.isSome_none,Bool.false_eq_true]

private theorem packet_native (q : Hash) : packet (33 :: typed q) = some (.native,q) := by
  have eq : readId (List.ofFn q) = q := by
    funext i
    simp only [readId,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]
  unfold typed
  simp only [packet,List.length_ofFn,eq]
  all_goals rfl

private theorem selected_native (t : Tx) (q : Hash) (bs : Buf) (extra : Bool)
    (sel : pick t.outputs = some (⟨scriptFor q,bs⟩,extra)) :
    decodeTx t = some (⟨.native,asClaim t.txid q bs t.path⟩,extra) := by
  have data : sysData (scriptFor q) = some (33 :: typed q) :=
    direct_push _ (by simp [typed])
  simp only [decodeTx,sel,Option.bind_eq_bind,Option.bind_some,data,packet_native]
  all_goals rfl

theorem decode_native (id : BitVec 256) (q : Hash) (bs : Buf) (path : ThreadPath) :
    decodeTx (nativeTx id q bs path) =
      some (⟨.native,asClaim id q bs path⟩,false) :=
  selected_native (nativeTx id q bs path) q bs false rfl

/-! ## ProcessNEVMData, validation.cpp 6374–6428

The failing transaction does not enter rows. next is its original
zero-based position on error, and the number of transactions on success.
The caller keeps the entire input on either exit. No queue starts until
the first pass has finished. -/

inductive Fault where
  | tooMany | malformed | stray | legacyNative | size | presence | interrupted | blob
  deriving DecidableEq

structure Scan where
  rows : List Payload
  fault : Option Fault
  next : Nat

def Scan.advance (s : Scan) : Scan := { s with next := s.next + 1 }

def Scan.add (s : Scan) (p : Payload) : Scan := { s.advance with rows := p :: s.rows }

def scan (used : Nat) : List Tx → Scan
  | [] => ⟨[],none,0⟩
  | t :: ts =>
    if nevm t then
      if 32 ≤ used then ⟨[],some .tooMany,0⟩ else
      match decodeTx t with
      | none => ⟨[],some .malformed,0⟩
      | some (_,true) => ⟨[],some .stray,0⟩
      | some (p,false) => (scan (used+1) ts).add p
    else (scan used ts).advance

def extracted (t : Tx) : Option Payload :=
  if nevm t then (decodeTx t).map Prod.fst else none

theorem scan_order (used : Nat) (ts : List Tx) (ok : (scan used ts).fault = none) :
    (scan used ts).rows = ts.filterMap extracted ∧
    (scan used ts).next = ts.length ∧
    (scan used ts).rows.length = (ts.filter nevm).length ∧
    used + (scan used ts).rows.length ≤ max used 32 := by
  induction ts generalizing used with
  | nil => exact ⟨rfl,rfl,rfl,le_max_left used 32⟩
  | cons t ts ih =>
    by_cases takeIt : nevm t = true
    · rw [scan,ite_eq_left takeIt] at ok ⊢
      split at ok
      · contradiction
      rename_i room
      rw [ite_eq_right room]
      cases h : decodeTx t with
      | none => rw [h] at ok; contradiction
      | some pair =>
        obtain ⟨p,stray⟩ := pair
        cases stray with
        | true => rw [h] at ok; contradiction
        | false =>
          rw [h] at ok
          have sub := ih (used+1) ok
          have ex : extracted t = some p := by
            rw [extracted,ite_eq_left takeIt,h,Option.map_some]
          rw [List.filterMap_cons,ex,List.filter_cons,ite_eq_left takeIt]
          change p :: (scan (used+1) ts).rows = p :: ts.filterMap extracted ∧
            (scan (used+1) ts).next + 1 = ts.length + 1 ∧
            (scan (used+1) ts).rows.length + 1 = (ts.filter nevm).length + 1 ∧
            used + ((scan (used+1) ts).rows.length + 1) ≤ max used 32
          exact ⟨congrArg (List.cons p) sub.1,congrArg Nat.succ sub.2.1,
            congrArg Nat.succ sub.2.2.1,by have := sub.2.2.2; omega⟩
    · rw [scan,ite_eq_right takeIt] at ok ⊢
      have sub := ih used ok
      have ex : extracted t = none := by rw [extracted,ite_eq_right takeIt]
      rw [List.filterMap_cons,ex,List.filter_cons,ite_eq_right takeIt]
      exact ⟨sub.1,congrArg Nat.succ sub.2.1,sub.2.2⟩

/-! ## First failing screen, then the common queue

validation.cpp 6300–6372 and checkqueue.h 81–124. Ordinary BLAKE2s
uses the separately supplied Core digest implementation. No ordinary
hash result is used for a native claim. A failed queue has no inferred
order of evaluation or claim that all workers ran. -/

structure Runtime where
  ctx : Context
  lockTime : Option Int
  blake : Buf → Hash

def forbidden (r : Runtime) : Bool :=
  match r.ctx.reference,r.lockTime with
  | some t,some lock =>
    r.ctx.legacy && decide (r.ctx.mtp < t - 28800 ∧ t - 7200 ≤ lock)
  | _,_ => false

def missing (p : Payload) : Bool := p.row.wire.isEmpty

def one (r : Runtime) (p : Payload) : Option Fault :=
  if p.kind = .native ∧ r.ctx.legacy = true then some .legacyNative
  else if 2097152 < p.row.wire.length then some .size
  else if (CoreResult.required r.ctx && missing p) || (forbidden r && !missing p)
    then some .presence else none

def screens (r : Runtime) : List Payload → Option Fault
  | [] => none
  | p :: ps => if one r p = none then screens r ps else one r p

def queued (r : Runtime) (p : Payload) : Bool :=
  match p.kind with
  | .native => p.row.queueOK
  | .legacy => missing p || decide (List.ofFn (keccak p.row.wire) = p.key)
  | .blake => missing p || decide (List.ofFn (r.blake p.row.wire) = p.key)

def helper (r : Runtime) (ps : List Payload) : Option Fault :=
  if screens r ps = none then
    if r.ctx.cancelled && ps.any (fun p => !missing p) then some .interrupted
    else if ps.all (queued r) then none else some .blob
  else screens r ps

def process (r : Runtime) (ts : List Tx) : Option Fault :=
  let s := scan 0 ts
  if s.fault = none then helper r s.rows else s.fault

theorem process_iff (r : Runtime) (ts : List Tx) :
    process r ts = none ↔
      (scan 0 ts).fault = none ∧ helper r (scan 0 ts).rows = none := by
  change (if (scan 0 ts).fault = none then helper r (scan 0 ts).rows
    else (scan 0 ts).fault) = none ↔ _
  split
  · rename_i h
    exact ⟨fun ok => ⟨h,ok⟩,And.right⟩
  · rename_i h
    exact iff_of_false h (fun both => h both.1)

theorem helper_iff (r : Runtime) (ps : List Payload) :
    helper r ps = none ↔ screens r ps = none ∧
      ¬ (r.ctx.cancelled && ps.any (fun p => !missing p)) = true ∧
      ps.all (queued r) = true := by
  unfold helper
  by_cases ok : screens r ps = none
  · rw [ite_eq_left ok]
    split
    · rename_i cancelled
      exact iff_of_false (by simp) (fun h => h.2.1 cancelled)
    · rename_i live
      split
      · rename_i pass
        exact iff_of_true rfl ⟨ok,live,pass⟩
      · rename_i fail
        exact iff_of_false (by simp) (fun h => fail h.2.2)
  · rw [ite_eq_right ok]
    exact iff_of_false ok (fun h => ok h.1)

private theorem one_pass {r : Runtime} {ps : List Payload} (ok : screens r ps = none)
    {p : Payload} (mem : p ∈ ps) : one r p = none := by
  induction ps with
  | nil => cases mem
  | cons q qs ih =>
    rw [screens] at ok
    split at ok
    · rename_i h
      rcases List.mem_cons.mp mem with rfl | later
      · exact h
      · exact ih ok later
    · contradiction

def natives (ps : List Payload) : List Claim := ps.filterMap nativeRow

theorem member (ps : List Payload) (x : Claim) :
    x ∈ natives ps ↔ (⟨.native,x⟩ : Payload) ∈ ps := by
  constructor
  · intro h
    obtain ⟨⟨k,y⟩,mem,hit⟩ := List.mem_filterMap.mp h
    cases k with
    | blake => cases hit
    | legacy => cases hit
    | native =>
      have eq : y = x := Option.some.inj hit
      exact eq ▸ mem
  · intro mem
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩

private theorem native_screen {r : Runtime} {x : Claim}
    (ok : one r ⟨.native,x⟩ = none) :
    r.ctx.legacy = false ∧ CoreResult.screen r.ctx x = true := by
  unfold one at ok
  split at ok
  · contradiction
  rename_i active
  split at ok
  · contradiction
  rename_i size
  split at ok
  · contradiction
  rename_i allowed
  refine ⟨Bool.eq_false_iff.mpr (fun h => active ⟨rfl,h⟩),?_⟩
  rw [CoreResult.screen,decide_eq_true_eq]
  refine ⟨Nat.le_of_not_gt size,?_⟩
  intro due absent
  apply allowed
  simp [missing,absent,due]

/-- Project only after the mixed vector has passed. In particular,
a later legacy-native error cannot take precedence over an earlier
ordinary presence failure. -/
theorem project {r : Runtime} {ps : List Payload} (ok : helper r ps = none) :
    CoreResult.verdict r.ctx (natives ps) = .valid := by
  obtain ⟨scr,live,all⟩ := (helper_iff r ps).mp ok
  have front : ∀ x ∈ natives ps, r.ctx.legacy = false ∧ CoreResult.screen r.ctx x = true :=
    fun x hx => native_screen (one_pass scr ((member ps x).mp hx))
  have sizes : (natives ps).all (CoreResult.screen r.ctx) = true :=
    List.all_eq_true.mpr fun x hx => (front x hx).2
  have queue : (natives ps).all Claim.queueOK = true :=
    List.all_eq_true.mpr fun x hx => List.all_eq_true.mp all ⟨.native,x⟩ ((member ps x).mp hx)
  have running : ¬ (r.ctx.cancelled && (natives ps).any (fun x => !x.wire.isEmpty)) = true := by
    intro shut
    obtain ⟨stop,any⟩ := Bool.and_eq_true_iff.mp shut
    obtain ⟨x,mem,nonempty⟩ := List.any_eq_true.mp any
    exact live (Bool.and_eq_true_iff.mpr
      ⟨stop,List.any_eq_true.mpr ⟨⟨.native,x⟩,(member ps x).mp mem,nonempty⟩⟩)
  unfold CoreResult.verdict
  split
  · rfl
  rename_i nonempty
  have active : r.ctx.legacy = false := by
    cases h : natives ps with
    | nil => exact (nonempty (by simp [h])).elim
    | cons x xs => exact (front x (by rw [h]; exact List.mem_cons_self ..)).1
  simp only [active,Bool.false_eq_true,↓reduceIte]


theorem processed {r : Runtime} {ts : List Tx} (ok : process r ts = none) :
    (scan 0 ts).rows = ts.filterMap extracted ∧ (ts.filter nevm).length ≤ 32 ∧
    CoreResult.verdict r.ctx (natives (ts.filterMap extracted)) = .valid := by
  obtain ⟨first,second⟩ := (process_iff r ts).mp ok
  obtain ⟨order,_,count,bound⟩ := scan_order 0 ts first
  rw [order] at second
  exact ⟨order,by omega,project second⟩

/-- For each occurrence, including an overshadowed duplicate, the
positive conclusion concerns the supplied wire and exactly this tag. -/
theorem present_checked {r : Runtime} {ts : List Tx} (ok : process r ts = none)
    {t : Tx} (mem : t ∈ ts) {x : Claim}
    (native : extracted t = some ⟨.native,x⟩) (seen : x.wire ≠ []) :
    r.ctx.legacy = false ∧ x.path = .joined ∧
      ∃ tr, NativeChain.Boundary.checked V33.NativeRoute.Settlement.cache
        V33.NativeRoute.Release.plan keccak x.wire x.tag tr := by
  have found := (member (ts.filterMap extracted) x).mpr (List.mem_filterMap.mpr ⟨t,mem,native⟩)
  have checks := CoreResult.each _ _ (processed ok).2.2 x found
  exact ⟨checks.1,(CoreResult.checked_iff _ _ _).mp (checks.2.2.2 seen)⟩

/-- A missing occurrence invalidates an independently checked source
history at any position, including when its key has a full neighbour. -/
theorem scan_gap {r : Runtime} {ts : List Tx} (ok : process r ts = none)
    {x : Claim} (mem : (⟨.native,x⟩ : Payload) ∈ (scan 0 ts).rows) (absent : x.wire = [])
    (width : 32 ≤ bits) (env : V33.NativeRoute.History.Policy)
    (book : SourceHistory.Book) (st : V33.NativeRoute.History.State)
    (pre post : List SourceHistory.Commit) (base : SourceHistory.Commit) :
    CoreResult.required r.ctx = false ∧
    SourceHistory.scan bits env book st (pre ++
      CoreResult.populate base (natives (scan 0 ts).rows) :: post) = false := by
  have pass := project ((process_iff r ts).mp ok).2
  have no := CoreResult.omitted width env book (SourceHistory.stateAfter st pre)
    r.ctx base _ pass x ((member _ x).mpr mem) absent
  refine ⟨no.1,?_⟩
  rw [SourceHistory.scan_append,SourceHistory.scan,no.2,Bool.false_and,Bool.and_false]

/-! ## Reference and coverage

validation.cpp 3354–3373,3395–3404,3467–3522,6413–6428,
validation.h 1762–1765, chain.h 171–175, chain.cpp 196–227 and
llmq/quorums_chainlocks.cpp 4411–4424,6824–6840. Index IDs represent
pointer identity within one locked snapshot. The list is the results of
GetAncestor indexed by absolute height. The record lookup is by the
signed block hash. GetBestChainLockIndex and the BTCC store lookup
are separate observations. -/

structure Node where
  id : Nat
  height : Nat
  mtp : Int
  work : Nat
  ancestors : List Nat

def onBranch (tip index : Node) : Bool :=
  decide (tip.ancestors[index.height]? = some index.id)

structure Best where
  node : Node
  treeValid : Bool
  conflict : Bool

structure Status where
  indexed : Bool
  carrier : Bool
  unchecked : Bool
  deriving DecidableEq

def statusBits (n : Nat) : Status := ⟨n.testBit 13,n.testBit 14,n.testBit 15⟩

def prior (s : Status) : Bool := s.indexed && s.carrier && !s.unchecked

structure Signed where
  height : Nat
  blockHash : BitVec 256

structure Chain where
  index : Node
  status : Status
  poda : Nat
  pq : Nat
  minWork : Nat
  best : Option Best
  tip : Option Node
  adjusted : Int
  handler : Bool
  store : Bool
  record : Option Signed
  lookup : BitVec 256 → Option Node
  bestLock : Option Node
  completed : Bool
  loading : Bool
  cancelled : Bool
  blake : Buf → Hash

def enabled (e : Chain) := decide (e.poda ≤ e.index.height)
def tracked (e : Chain) := decide (max e.poda e.pq ≤ e.index.height)

def contains (e : Chain) : Bool :=
  (e.tip.map fun t => onBranch t e.index).getD false

def usable (e : Chain) (b : Best) : Bool :=
  b.treeValid && !b.conflict && decide (e.minWork ≤ b.node.work) &&
    onBranch b.node e.index

def fallbackTime (e : Chain) : Int :=
  match e.tip with
  | none => e.index.mtp
  | some t => if onBranch t e.index then t.mtp else e.index.mtp

def clock (e : Chain) : Int :=
  match e.best with
  | none => fallbackTime e
  | some b => if usable e b then b.node.mtp else fallbackTime e

def runtime (e : Chain) (disk : Bool) : Runtime :=
  let ref := if tracked e then (if disk then none else some (clock e)) else some e.adjusted
  ⟨⟨!tracked e,e.index.mtp,ref,e.cancelled⟩,
    if e.handler then e.bestLock.map Node.mtp else none,e.blake⟩

theorem due_iff (e : Chain) (disk : Bool) (on : tracked e = true) :
    CoreResult.required (runtime e disk).ctx = true ↔
      disk = false ∧ clock e - 7200 ≤ e.index.mtp := by
  cases disk <;> simp [runtime,on,CoreResult.required]

theorem own_clock (e : Chain) (on : tracked e = true)
    (miss : contains e = false) (bad : ∀ b, e.best = some b → usable e b = false) :
    CoreResult.required (runtime e false).ctx = true := by
  have base : fallbackTime e = e.index.mtp := by
    unfold contains at miss
    cases t : e.tip with
    | none => rw [fallbackTime,t]
    | some tip =>
      rw [t,Option.map_some,Option.getD_some] at miss
      simp [fallbackTime,t,miss]
  have own : clock e = e.index.mtp := by
    cases h : e.best with
    | none => rw [clock,h]; exact base
    | some b => simp [clock,h,bad b h,base]
  rw [due_iff e false on,own]
  exact ⟨rfl,by omega⟩

def authenticated (e : Chain) : Bool :=
  e.handler && e.store &&
    match e.record with
    | none => false
    | some a =>
      decide (e.index.height ≤ a.height) &&
        match e.lookup a.blockHash with
        | none => false
        | some t => decide (t.height = a.height) && onBranch t e.index

theorem authenticated_iff (e : Chain) :
    authenticated e = true ↔ e.handler = true ∧ e.store = true ∧
      ∃ a, e.record = some a ∧ e.index.height ≤ a.height ∧
        ∃ t, e.lookup a.blockHash = some t ∧ t.height = a.height ∧
        t.ancestors[e.index.height]? = some e.index.id := by
  cases h : e.record with
  | none => simp [authenticated,h]
  | some a =>
    cases g : e.lookup a.blockHash with
    | none => simp [authenticated,h,g]
    | some t => simp [authenticated,h,g,onBranch,and_assoc]

/-- finished is the actual IBD latch at CheckMissingPoDA. AcceptBlock
calls IsInitialBlockDownload between the two reads of that latch. -/
def flags (e : Chain) (finished : Bool) : Flags :=
  ⟨e.status.indexed,e.status.carrier,e.status.unchecked,finished,authenticated e⟩

inductive Admission where
  | complete | oldRule | priorCheck | pending | recovery
  deriving DecidableEq

def checkMissing (s : Status) (finished auth : Bool) : Option Admission :=
  if prior s then some .priorCheck
  else if finished && !auth then none else some .pending

theorem pending_iff (s : Status) (finished auth : Bool) :
    checkMissing s finished auth = some .pending ↔
      prior s = false ∧ (finished = false ∨ auth = true) := by
  cases h : prior s <;> cases finished <;> cases auth <;> simp [checkMissing,h]

theorem prior_iff (s : Status) (finished auth : Bool) :
    checkMissing s finished auth = some .priorCheck ↔
      s.indexed = true ∧ s.carrier = true ∧ s.unchecked = false := by
  have eq : checkMissing s finished auth = some .priorCheck ↔ prior s = true := by
    cases h : prior s <;> cases finished <;> cases auth <;> simp [checkMissing,h]
  rw [eq]
  simp [prior,and_assoc]

theorem gap_allowed (s : Status) (finished auth : Bool) :
    (checkMissing s finished auth).isSome = true ↔
      prior s = true ∨ finished = false ∨ auth = true := by
  cases h : prior s <;> cases finished <;> cases auth <;> simp [checkMissing,h]

/-- Actual invocation, once the process succeeded. An old-rule
omission can involve ordinary keys only. Recovery has no missing
pointer. Retain its occurrence information separately in the audit. -/
def admitGap (e : Chain) (finished recovering absent : Bool) : Option Admission :=
  if recovering then some .recovery
  else if !absent then some .complete
  else if tracked e then checkMissing e.status finished (authenticated e)
  else some .oldRule

def classifyGap : Option Admission → ReleaseFailureSource.Omission
  | some .priorCheck => .priorCheck
  | some .pending => .unchecked
  | some .recovery => .rollforward
  | _ => .uncovered

theorem omission_link (e : Chain) (disk finished recovering : Bool)
    (on : tracked e = true) (free : CoreResult.required (runtime e disk).ctx = false) :
    ReleaseFailureSource.omission false e.index.mtp (runtime e disk).ctx.reference
        (!recovering) (flags e finished) =
      classifyGap (admitGap e finished recovering true) := by
  change ((runtime e disk).ctx.reference.map
    (fun t => decide (t - 7200 ≤ e.index.mtp))).getD false = false at free
  rw [ReleaseFailureSource.omission,ite_eq_right (by decide : ¬ false = true),
    free,ite_eq_right (by decide : ¬ false = true)]
  cases recovering with
  | true => rfl
  | false =>
    have gap : admitGap e finished false true =
        checkMissing e.status finished (authenticated e) := by simp [admitGap,on]
    rw [gap]
    change (if prior e.status then ReleaseFailureSource.Omission.priorCheck
      else if finished && !authenticated e then .uncovered else .unchecked) =
        classifyGap (checkMissing e.status finished (authenticated e))
    unfold checkMissing
    cases prior e.status <;> cases (finished && !authenticated e) <;> rfl

/-- Persistent history of the last potentially unresolved carrier.
An assumed-valid or script-valid row without provenance is conservative. -/
structure Pending where
  node : Node
  explicitBit : Bool

def updateLast (on scripts assumed : Bool) (idx : Node) (s : Status)
    (previous : Option Pending) : Option Pending :=
  if !on then none
  else if (!s.indexed && (scripts || assumed)) || s.unchecked then some ⟨idx,s.unchecked⟩
  else previous

def uncovered (tip : Node) (last : Option Pending) (finalized : Option Node) : Bool :=
  match last with
  | none => false
  | some p =>
    (p.explicitBit && decide (tip.mtp - p.node.mtp ≤ 7200)) ||
    match finalized with
    | none => true
    | some f => !(onBranch tip f && onBranch f p.node)

theorem pending_tip (tip idx : Node) (prev : Option Pending)
    (scripts assumed carrier : Bool) (f : Option Node) :
    uncovered tip (updateLast true scripts assumed idx ⟨true,carrier,true⟩ prev) f = false ↔
      7200 < tip.mtp - idx.mtp ∧
      ∃ lock, f = some lock ∧ onBranch tip lock = true ∧ onBranch lock idx = true := by
  cases f <;> simp [uncovered,updateLast,not_le]; omega

/-! ## Calling sites and decision order

validation.cpp 11593–11761 AcceptBlock, 6675–6799,7279,7344–7357
ConnectBlock and 12351–12362 RollforwardBlock. The observations below
belong to the corresponding call, not a later representation of the
block. pendingRepair means GetPendingPoDARepair() == pindex at 11634.
The prerequisites for that lookup are at 3375–3393. The two completion
fields are the actual pre-import and post-IsInitialBlockDownload reads.
Here a bypass says which branch returned before processing. It does
not certify any transaction or the remainder of the caller. -/

structure Arrival where
  headerOK : Bool
  haveData : Bool
  requested : Bool
  dbp : Bool
  reindex : Bool
  fromDisk : Bool
  database : Bool
  pendingRepair : Bool
  nTx : Nat
  blockOK : Bool
  contextual : Bool
  afterIBD : Bool

def acceptDisk (e : Chain) (a : Arrival) : Bool :=
  (a.dbp && a.reindex) || (a.fromDisk && e.loading && !e.completed)

def skipDownload (e : Chain) (a : Arrival) : Bool :=
  let height := (e.tip.map (fun t => (t.height : Int))).getD (-1)
  let less := (e.tip.map (fun t => decide (e.index.work < t.work))).getD false
  !a.requested && (decide (a.nTx ≠ 0) || less ||
    decide (height + 288 < (e.index.height : Int)) || decide (e.index.work < e.minWork))

def repairable (e : Chain) (a : Arrival) : Bool :=
  a.requested && !a.dbp && a.database &&
    (a.pendingRepair || (e.status.unchecked && contains e))

inductive Before where
  | header | existing | unsolicited | block | contextual | inactive | genesis | prerequisite
  deriving DecidableEq

inductive Site where
  | fresh (disk contextual afterIBD : Bool)
  | repair (pendingRepair : Bool)
  | connect (disk justCheck : Bool)
  | rollforward
  deriving DecidableEq

inductive Route where
  | bypass (why : Before)
  | run (site : Site)
  deriving DecidableEq

def accept (e : Chain) (a : Arrival) : Route :=
  if !a.headerOK then .bypass .header
  else if a.haveData then
    if !repairable e a then .bypass .existing
    else if !a.blockOK then .bypass .block
    else if !a.contextual then .bypass .contextual
    else .run (.repair a.pendingRepair)
  else if skipDownload e a then .bypass .unsolicited
  else if !a.blockOK then .bypass .block
  else if enabled e then .run (.fresh (acceptDisk e a) a.contextual a.afterIBD)
  else if !a.contextual then .bypass .contextual
  else .bypass .inactive

def connect (e : Chain) (reached genesis justCheck : Bool) : Route :=
  if !reached then .bypass .prerequisite
  else if genesis then .bypass .genesis
  else if enabled e then .run (.connect (!justCheck && e.loading && !e.completed) justCheck)
  else .bypass .inactive

/-- The duplicate-header path can return true without looking at vtx.
On a requested eligible repair both independent block checks precede
the invocation. Cold reindex selects disk mode on the fresh path. -/
theorem accept_paths (e : Chain) (a : Arrival) (on : enabled e = true) :
    accept e { a with headerOK := true, haveData := true, requested := false } =
      .bypass .existing ∧
    accept e { a with headerOK := true, haveData := true, requested := true, dbp := false, database := true, pendingRepair := true, blockOK := true, contextual := true } = .run (.repair true) ∧


    accept e { a with headerOK := true, haveData := false, requested := true, dbp := true, reindex := true, blockOK := true } =

        .run (.fresh true a.contextual a.afterIBD) := by
  refine ⟨rfl,rfl,?_⟩
  change (if enabled e then Route.run (.fresh true a.contextual a.afterIBD)
    else if !a.contextual then .bypass .contextual else .bypass .inactive) = _
  rw [ite_eq_left on]

def Site.disk : Site → Bool
  | .fresh d _ _ | .connect d _ => d
  | .repair _ => false
  | .rollforward => true

def Site.finished (e : Chain) : Site → Bool
  | .fresh _ _ after => after
  | _ => e.completed

def Site.recovering : Site → Bool
  | .rollforward => true
  | _ => false

inductive Exit where
  | failed (why : Fault)
  | contextFailed
  | incompleteRepair
  | uncovered
  | proceed (how : Admission)
  deriving DecidableEq

def post (e : Chain) (site : Site) (absent emptyMap : Bool) : Exit :=
  match site with
  | .repair _ => if absent || emptyMap then .incompleteRepair else .proceed .complete
  | .fresh _ false _ => .contextFailed
  | _ =>
    match admitGap e (Site.finished e site) site.recovering absent with
    | none => .uncovered
    | some how => .proceed how

/-- Empty input map at normal entry and repair. Only repair inspects
emptyMap here. Connection uses a freshly staged map. Rollforward may
share a map across blocks and never uses this emptiness test. -/
def judge (e : Chain) (s : Site) (ts : List Tx) : Exit :=
  match process (runtime e s.disk) ts with
  | some f => .failed f
  | none => post e s ((scan 0 ts).rows.any missing) (scan 0 ts).rows.isEmpty

def consensus : Fault → Bool
  | .tooMany | .malformed | .legacyNative => true
  | _ => false

/-- The reason in Exit.failed is retained even if a repair caller
translates the result to auxiliary invalid. Rollforward returns an error. -/
def report (s : Site) (f : Fault) : Option Verdict :=
  match s with
  | .repair _ => some .auxiliaryInvalid
  | .rollforward => none
  | _ => some (if consensus f then .consensusInvalid else .auxiliaryInvalid)

theorem proceed_iff (e : Chain) (s : Site) (ts : List Tx) (a : Admission) :
    judge e s ts = .proceed a ↔
      process (runtime e s.disk) ts = none ∧
      post e s ((scan 0 ts).rows.any missing) (scan 0 ts).rows.isEmpty = .proceed a := by
  unfold judge
  cases process (runtime e s.disk) ts <;> simp

theorem repair_iff (e : Chain) (pending : Bool) (ts : List Tx) :
    judge e (.repair pending) ts = .proceed .complete ↔
      process (runtime e false) ts = none ∧
      (scan 0 ts).rows.any missing = false ∧ (scan 0 ts).rows.isEmpty = false := by
  rw [proceed_iff,Site.disk]
  generalize (scan 0 ts).rows = ps
  cases ps.any missing <;> cases ps.isEmpty <;> simp [post]

theorem repair_payload (e : Chain) (pending : Bool) (ts : List Tx)
    (ok : judge e (.repair pending) ts = .proceed .complete)
    {t : Tx} (mem : t ∈ ts) {x : Claim} (native : extracted t = some ⟨.native,x⟩) :
    x.wire ≠ [] ∧ CoreResult.check x.path x.wire x.tag = true := by
  obtain ⟨run,no,_⟩ := (repair_iff e pending ts).mp ok
  have found : (⟨.native,x⟩ : Payload) ∈ ts.filterMap extracted :=
    List.mem_filterMap.mpr ⟨_,mem,native⟩
  rw [(processed run).1] at no
  have seen : x.wire ≠ [] := by
    intro empty
    have yes : (ts.filterMap extracted).any missing = true :=
      List.any_eq_true.mpr ⟨_,found,by simp [missing,empty]⟩
    exact Bool.false_ne_true (no.symm.trans yes)
  exact ⟨seen,(CoreResult.each _ _ (processed run).2.2 x ((member _ _).mpr found)).2.2.2 seen⟩

def gapExit (s : Status) (done auth : Bool) : Exit :=
  match checkMissing s done auth with
  | none => .uncovered
  | some how => .proceed how

private theorem gap_cases {st : Status} {done auth : Bool} {a : Admission}
    (pass : gapExit st done auth = .proceed a) : a = .priorCheck ∨ a = .pending := by
  unfold gapExit checkMissing at pass
  by_cases before : prior st = true
  · rw [ite_eq_left before] at pass
    exact .inl (Exit.proceed.inj pass).symm
  · rw [ite_eq_right before] at pass
    by_cases stop : (done && !auth) = true
    · rw [ite_eq_left stop] at pass
      cases pass
    · rw [ite_eq_right stop] at pass
      exact .inr (Exit.proceed.inj pass).symm

private theorem fresh_gap (e : Chain) (on : tracked e = true) (disk done empty : Bool) :
    post e (.fresh disk true done) true empty = gapExit e.status done (authenticated e) := by
  simp [post,Site.finished,Site.recovering,admitGap,on,gapExit]

private theorem connect_gap (e : Chain) (on : tracked e = true) (disk just empty : Bool) :
    post e (.connect disk just) true empty = gapExit e.status e.completed (authenticated e) := by
  simp [post,Site.finished,Site.recovering,admitGap,on,gapExit]

theorem native_gap {e : Chain} {s : Site} {ts : List Tx} {a : Admission}
    (ok : judge e s ts = .proceed a) {t : Tx} (mem : t ∈ ts) {x : Claim}
    (native : extracted t = some ⟨.native,x⟩) (absent : x.wire = []) :
    tracked e = true ∧ (scan 0 ts).rows.any missing = true ∧
    (s.disk = true ∨ e.index.mtp < clock e - 7200) ∧
    (a = .recovery ∨ a = .priorCheck ∨ a = .pending) := by
  obtain ⟨run,after⟩ := (proceed_iff _ _ _ _).mp ok
  have found : (⟨.native,x⟩ : Payload) ∈ ts.filterMap extracted :=
    List.mem_filterMap.mpr ⟨_,mem,native⟩
  have pass := CoreResult.each _ _ (processed run).2.2 x ((member _ _).mpr found)
  have on : tracked e = true := by
    have act := pass.1
    change (!tracked e) = false at act
    simpa using act
  have miss : (scan 0 ts).rows.any missing = true := by
    rw [(processed run).1]
    exact List.any_eq_true.mpr ⟨_,found,by simp [missing,absent]⟩
  have age : s.disk = true ∨ e.index.mtp < clock e - 7200 := by
    by_cases d : s.disk = true
    · exact .inl d
    · right
      exact lt_of_not_ge (fun h => pass.2.2.1
        ((due_iff e s.disk on).mpr ⟨Bool.eq_false_iff.mpr d,h⟩) absent)
  refine ⟨on,miss,age,?_⟩
  rw [miss] at after
  cases s with
  | repair => simp [post] at after
  | rollforward =>
    change Exit.proceed .recovery = .proceed a at after
    exact .inl (Exit.proceed.inj after).symm
  | fresh disk ctx done =>
    cases ctx with
    | false => cases after
    | true =>
      rw [fresh_gap e on] at after
      exact .inr (gap_cases after)
  | connect disk just =>
    rw [connect_gap e on] at after
    exact .inr (gap_cases after)

theorem connection_gap (e : Chain) (disk just : Bool) (ts : List Tx)
    (on : tracked e = true) (run : process (runtime e disk) ts = none)
    (miss : (scan 0 ts).rows.any missing = true) :
    judge e (.connect disk just) ts = gapExit e.status e.completed (authenticated e) := by
  rw [judge,Site.disk,run,miss]
  exact connect_gap e on disk just _

/-- Successful non-template tail only. Prior checked history stays clear
on an allowed omission. A winner repair leaves the index untouched.
The active repair also splices the cached pointer chain at 11655–60. -/
def persist (e : Chain) (s : Site) (ts : List Tx) (out : Exit) (tailOK : Bool) : Status :=
  if !tailOK then e.status else
  match s,out with
  | .repair false,.proceed _ => { e.status with unchecked := false }
  | .connect _ false,.proceed how =>
    if tracked e then ⟨true,!(scan 0 ts).rows.isEmpty,decide (how = .pending)⟩
    else e.status
  | _,_ => e.status

theorem pending_persists (e : Chain) (disk : Bool) (ts : List Tx)
    (on : tracked e = true) (ok : judge e (.connect disk false) ts = .proceed .pending) :
    persist e (.connect disk false) ts (judge e (.connect disk false) ts) true =
      ⟨true,true,true⟩ := by
  have after := ((proceed_iff _ _ _ _).mp ok).2
  have ne : (scan 0 ts).rows.isEmpty = false := by
    cases h : (scan 0 ts).rows with
    | nil =>
      rw [h] at after
      cases after
    | cons => rfl
  rw [ok]
  simp [persist,on,ne]

/-! ## Ordered controls

The physical 320-transfer host result is used via CoreReceiptControl.
The input file, bank and count checks bind it to a replay. No proof
bytes, release identity or registration are synthesized here. -/

def row (id : BitVec 256) (q : Hash) (bs : Buf) (path : ThreadPath) : Payload :=
  ⟨.native,asClaim id q bs path⟩

theorem scan_cons (n : Nat) (room : n < 32) (id : BitVec 256) (q : Hash)
    (bs : Buf) (path : ThreadPath) (ts : List Tx) :
    scan n (nativeTx id q bs path :: ts) =
      (scan (n+1) ts).add (row id q bs path) := by
  rw [scan,ite_eq_left (show nevm (nativeTx id q bs path) = true from rfl),
    ite_eq_right (Nat.not_le_of_lt room),decode_native]
  rfl

theorem repeated_limit (id : BitVec 256) (q : Hash) (path : ThreadPath)
    (ts : List Tx) (n k : Nat) (sum : n+k = 32) :
    let t := nativeTx id q [] path
    let s := scan n (List.replicate k t ++ t :: ts)
    s.fault = some .tooMany ∧ s.next = k ∧
      s.rows = List.replicate k (row id q [] path) := by
  induction k generalizing n with
  | zero =>
    have eq : n = 32 := by omega
    subst n
    exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    intro t s
    have smaller := ih (n+1) (by omega)
    change (scan n (List.replicate (k+1) t ++ t :: ts)).fault = _ ∧
      (scan n (List.replicate (k+1) t ++ t :: ts)).next = _ ∧
      (scan n (List.replicate (k+1) t ++ t :: ts)).rows = _
    rw [List.replicate_succ,List.cons_append,scan_cons n (by omega),List.replicate_succ]
    exact ⟨smaller.1,congrArg Nat.succ smaller.2.1,
      congrArg (List.cons (row id q [] path)) smaller.2.2⟩

/-- The 33rd NEVM transaction fails even if all keys are identical. -/
theorem thirty_three (id : BitVec 256) (q : Hash) (r : Runtime) (ts : List Tx) :
    let t := nativeTx id q [] .joined
    process r (List.replicate 32 t ++ t :: ts) = some .tooMany := by
  intro t
  have bad : (scan 0 (List.replicate 32 t ++ t :: ts)).fault = some .tooMany :=
    (repeated_limit id q .joined ts 0 32 rfl).1
  unfold process
  dsimp only
  rw [bad]
  rfl

/-- Null payload wins over stray bytes. A malformed *trailing* push
fails GetOp, unlike a complete extra opcode. -/
theorem extraction_controls (q : Hash) (r : Runtime) (ts : List Tx) :
    let t := nativeTx 0 q [] .joined
    let a : Tx := { t with outputs := [⟨[0x6a],[]⟩,⟨scriptFor q,[1]⟩] }
    let b : Tx := { t with outputs := [⟨[],[1]⟩,⟨scriptFor q,[]⟩] }
    sysData [0x6a,1,7,76] = some [7] ∧ sysData [0x6a,1,7,0] = none ∧
      process r (a :: ts) = some .malformed ∧ process r (t :: b :: ts) = some .stray ∧
      (scan 0 (t :: b :: ts)).next = 1 ∧ (scan 0 (t :: b :: ts)).rows.any missing = true := by
  intro t a b
  have extra : decodeTx b = some (row 0 q [] .joined,true) :=
    selected_native b q [] true rfl
  have stop : scan 1 (b :: ts) = ⟨[],some .stray,0⟩ := by
    rw [scan,ite_eq_left (show nevm b = true from rfl),
      ite_eq_right (by decide : ¬ 32 ≤ 1),extra]
  have first : scan 0 (t :: b :: ts) =
      (scan 1 (b :: ts)).add (row 0 q [] .joined) :=
    scan_cons 0 (by decide) _ _ _ _ _
  rw [stop] at first
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · unfold process
    rw [first]
    rfl
  · rw [first]; rfl
  · rw [first]; rfl

private theorem active_one (r : Runtime) (id : BitVec 256) (q : Hash)
    (bs : Buf) (path : ThreadPath) (on : r.ctx.legacy = false)
    (small : bs.length ≤ 2097152)
    (present : CoreResult.required r.ctx = true → bs ≠ []) :
    one r (row id q bs path) = none := by
  have free : forbidden r = false := by
    unfold forbidden
    cases r.ctx.reference <;> cases r.lockTime <;> simp [on]
  have no : ¬ (CoreResult.required r.ctx && bs.isEmpty) = true := by
    intro hit
    obtain ⟨due,empty⟩ := Bool.and_eq_true_iff.mp hit
    exact present due (List.isEmpty_iff.mp empty)
  simp only [one,row,missing,wire_eq,on,free,Bool.false_and,Bool.or_false,
    Bool.false_eq_true,and_false,ite_false,ite_eq_right (Nat.not_lt_of_ge small),
    ite_eq_right no]

theorem absent_only (r : Runtime) (id : BitVec 256) (q : Hash)
    (on : r.ctx.legacy = false) :
    process r [nativeTx id q [] .joined] =
      if CoreResult.required r.ctx then some .presence else none := by
  have sc : scan 0 [nativeTx id q [] .joined] = ⟨[row id q [] .joined],none,1⟩ :=
    scan_cons 0 (by decide) _ _ _ _ []
  unfold process
  rw [sc]
  cases h : CoreResult.required r.ctx with
  | true =>
    have deny : one r (row id q [] .joined) = some .presence := by
      simp [one,row,missing,wire_eq,h,on]
    simp [helper,screens,deny]
  | false =>
    have allow := active_one r id q [] .joined on (by decide)
      (fun due => (Bool.false_ne_true (h.symm.trans due)).elim)
    have skip : queued r (row id q [] .joined) = true := rfl
    have miss : missing (row id q [] .joined) = true := rfl
    simp [helper,screens,allow,miss,skip]

/-- First occurrence absent, second occurrence supplied, same digest.
Both survive extraction. The second check decides the queue whereas
the first occurrence determines the value retained by try_emplace. -/
def mixed (q : Hash) (w : Buf) : List Tx :=
  [nativeTx 0 q [] .joined,nativeTx 1 q w .joined]

theorem mixed_scan (q : Hash) (w : Buf) :
    scan 0 (mixed q w) =
      ⟨[row 0 q [] .joined,row 1 q w .joined],none,2⟩ := by
  rw [mixed,scan_cons 0 (by decide),scan_cons 1 (by decide)]
  rfl

theorem mixed_run (r : Runtime) (q : Hash) (w : Buf)
    (on : r.ctx.legacy = false) (due : CoreResult.required r.ctx = false)
    (live : r.ctx.cancelled = false) (nonempty : w ≠ []) (size : w.length ≤ 2097152) :
    process r (mixed q w) =
      if CoreResult.check .joined w (typed q) then none else some .blob := by
  have left := active_one r 0 q [] .joined on (by decide)
    (fun h => (Bool.false_ne_true (due.symm.trans h)).elim)
  have right := active_one r 1 q w .joined on size (fun _ => nonempty)
  have skip : queued r (row 0 q [] .joined) = true := rfl
  have later : queued r (row 1 q w .joined) = CoreResult.check .joined w (typed q) := by
    change (asClaim 1 q w .joined).queueOK = _
    rw [CoreResult.Claim.queueOK,wire_eq,ite_eq_right nonempty]
    rfl
  unfold process
  rw [mixed_scan]
  simp only [helper,screens,left,right,live,skip,later,List.all_cons,List.all_nil]
  simp

theorem archive_mixed (r : Runtime) (on : r.ctx.legacy = false)
    (free : CoreResult.required r.ctx = false) (live : r.ctx.cancelled = false)
    {w : Buf} {f : ReleaseStream.Files} {d : ReleaseStream.Report}
    (read : ReleaseStream.check w f = some d) (bank : f.registers = ReleaseBinding.ercRegisters)
    (counts : f.counts = CoreResult.archiveCounts) :
    let q := keccak CoreResult.archiveBytes
    let xs := natives (scan 0 (mixed q w)).rows
    process r (mixed q w) = none ∧ (scan 0 (mixed q w)).rows.any missing = true ∧
    CoreResult.retain r.ctx CoreResult.emptyStore xs (typed q) =
      some (CoreResult.metadata r.ctx (asClaim 0 q [] .joined)) ∧
    process r (mixed (keccak CoreReceiptControl.withReleaseKey) w) = some .blob ∧
    ReleaseStream.release w f = none := by
  intro q xs
  have ret := (CoreResult.archive_call read bank counts).1
  have compare := CoreReceiptControl.compare ret
  have run := (ReleaseStream.verified read).source.1
  obtain ⟨_,lo,hi,_⟩ := NC4.Wire.verify_iff.mp run
  have nz : w ≠ [] := by
    intro empty
    rw [empty] at lo
    exact (by decide : ¬ 9 ≤ ([] : Buf).length) lo
  have ok : process r (mixed q w) = none := by
    rw [mixed_run r q w on free live nz hi]
    exact ite_eq_left ((CoreReceiptControl.exact_carrier ret _).mpr CoreReceiptControl.control_ids.1)
  have pass := project ((process_iff _ _).mp ok).2
  refine ⟨ok,?_,?_,?_,(CoreReceiptControl.compare_file read bank counts).2.2⟩
  · rw [mixed_scan]; rfl
  · have first : xs = [asClaim 0 q [] .joined,asClaim 1 q w .joined] := by
      unfold xs
      rw [mixed_scan]
      rfl
    change CoreResult.verdict r.ctx xs = .valid at pass
    rw [first] at pass ⊢
    exact CoreResult.first_at _ _ _ _ pass rfl
  · rw [mixed_run _ _ _ on free live nz hi,compare.2]
    rfl

/-! ## Read-only controls and retries

validation.cpp 4746–4750,5047–5092. After predecessor, disk read,
nonempty block, unmutated Merkle comparison and MN diff, the historical
NEVM rebuild loop uses CNEVMData directly. There is no blob-check
queue in this loop. The returned list gives the keys *before*
try_emplace. It is also the input for first-wins insertion. -/

def rebuild : List Tx → Option (List Payload)
  | [] => some []
  | t :: ts =>
    if nevm t then
      match decodeTx t with
      | none => none
      | some (p,_) => (rebuild ts).map (List.cons p)
    else rebuild ts

theorem rebuild_key (id : BitVec 256) (q : Hash) (w : Buf) (path : ThreadPath) :
    (rebuild [nativeTx id q w path]).map (List.map Payload.key) = some [typed q] := by
  rw [rebuild,ite_eq_left (show nevm (nativeTx id q w path) = true from rfl),decode_native]
  rfl

/-- Complete decision for a raw single missing native output. The
fresh caller here has reached Process and passes ContextualCheckBlock.
The latch it uses can differ from the one used to select disk mode. -/
theorem single_missing (e : Chain) (q : Hash) (on : tracked e = true)
    (disk just finished : Bool) :
    let ts := [nativeTx 0 q [] .joined]
    let due := CoreResult.required (runtime e disk).ctx
    judge e (.connect disk just) ts =
      (if due then .failed .presence else gapExit e.status e.completed (authenticated e)) ∧
    judge e (.fresh disk true finished) ts =
      (if due then .failed .presence else gapExit e.status finished (authenticated e)) := by
  intro ts due
  have run : process (runtime e disk) ts = if due then some .presence else none :=
    absent_only (runtime e disk) 0 q (by simp [runtime,on])
  have miss : (scan 0 ts).rows.any missing = true := by
    unfold ts
    rw [scan_cons 0 (by decide)]
    rfl
  cases h : due with
  | true =>
    have stop : process (runtime e disk) ts = some .presence := by simpa [h] using run
    simp [judge,Site.disk,stop]
  | false =>
    have pass : process (runtime e disk) ts = none := by simpa [h] using run
    refine ⟨connection_gap e disk just ts on pass miss,?_⟩
    rw [judge,Site.disk,pass,miss]
    exact fresh_gap e on disk finished _

private theorem gap_exists (s : Status) (done auth : Bool) :
    (∃ a, gapExit s done auth = .proceed a) ↔
      prior s = true ∨ done = false ∨ auth = true := by
  rw [← gap_allowed s done auth,gapExit]
  cases checkMissing s done auth <;> simp

/-- At equality the data are required. With a completed latch and no
prior local check, the BTCC condition expands via authenticated_iff.
The result concerns only the connection's PoDA gate. -/
theorem can_advance (e : Chain) (q : Hash) (on : tracked e = true) (disk just : Bool) :
    (∃ a, judge e (.connect disk just) [nativeTx 0 q [] .joined] = .proceed a) ↔
      (disk = true ∨ e.index.mtp < clock e - 7200) ∧
      (prior e.status = true ∨ e.completed = false ∨ authenticated e = true) := by
  have single := (single_missing e q on disk just false).1
  have age : ¬ CoreResult.required (runtime e disk).ctx = true ↔
      disk = true ∨ e.index.mtp < clock e - 7200 := by
    rw [due_iff e disk on]
    cases disk <;> simp [not_le]; omega
  rw [← age]
  by_cases due : CoreResult.required (runtime e disk).ctx = true
  · rw [ite_eq_left due] at single
    refine iff_of_false ?_ (fun h => h.1 due)
    rintro ⟨a,ok⟩
    rw [single] at ok
    cases ok
  · rw [ite_eq_right due] at single
    rw [single]
    exact ⟨fun h => ⟨due,(gap_exists _ _ _).mp h⟩,
      fun h => (gap_exists _ _ _).mpr h.2⟩

/-- Same omitted occurrence, different caller decisions. Reindex input
may select disk mode even after the IBD latch. This does not bypass
the missing-data gate on a fresh acceptance. -/
theorem absence_calls (e : Chain) (q : Hash) (on : tracked e = true) (finished : Bool) :
    let ts := [nativeTx 0 q [] .joined]
    judge e (.fresh true true finished) ts = gapExit e.status finished (authenticated e) ∧
    judge e (.connect true false) ts = gapExit e.status e.completed (authenticated e) ∧
    judge e .rollforward ts = .proceed .recovery ∧
    judge e (.repair false) ts ≠ .proceed .complete ∧
    (rebuild ts).map (List.map Payload.key) = some [typed q] := by
  intro ts
  have run : process (runtime e true) ts = none := by
    rw [absent_only (runtime e true) 0 q (by simp [runtime,on])]
    simp [runtime,on,CoreResult.required]
  have miss : (scan 0 ts).rows.any missing = true := by
    unfold ts
    rw [scan_cons 0 (by decide)]
    rfl
  refine ⟨?_,connection_gap e true false ts on run miss,?_,?_,rebuild_key ..⟩
  · rw [judge,Site.disk,run,miss]
    exact fresh_gap e on true finished _
  · rw [judge,Site.disk,run]
    rfl
  · intro ok
    exact Bool.false_ne_true (((repair_iff e false ts).mp ok).2.1.symm.trans miss)

/-- With no prior local verdict, finishing IBD between entry and
the omission check can deny the same disk omission. A BTCC record
can permit it while leaving the explicit pending bit set. -/
theorem latch_change (e : Chain) (q : Hash) (on : tracked e = true)
    (nonePrior : prior e.status = false) :
    let ts := [nativeTx 0 q [] .joined]
    judge e (.fresh true true false) ts = .proceed .pending ∧
    judge e (.fresh true true true) ts =
      if authenticated e then .proceed .pending else .uncovered := by
  intro ts
  rw [(absence_calls e q on false).1,(absence_calls e q on true).1]
  cases authenticated e <;> simp [gapExit,checkMissing,nonePrior]

theorem mask_controls :
    checkMissing (statusBits 0x6000) true false = some .priorCheck ∧
    checkMissing (statusBits 0xe000) true false = none ∧
    checkMissing (statusBits 0x4000) false false = some .pending ∧
    checkMissing (statusBits 0) true true = some .pending ∧
    report (.repair true) .tooMany = some .auxiliaryInvalid ∧
    report (.fresh true true false) .tooMany = some .consensusInvalid := by
  decide +kernel

theorem hot_missing (e : Chain) (q : Hash) (on : tracked e = true)
    (fresh : clock e - 7200 ≤ e.index.mtp) (s : Site) (live : s.disk = false) :
    judge e s [nativeTx 0 q [] .joined] = .failed .presence := by
  have due := (due_iff e false on).mpr ⟨rfl,fresh⟩
  rw [judge,live,absent_only (runtime e false) 0 q (by simp [runtime,on]),ite_eq_left due]

/-- Host queue errors cannot be covered by the history mask. -/
theorem refused_single (e : Chain) (s : Site) (q : Hash) (w : Buf)
    (on : tracked e = true) (live : e.cancelled = false)
    (nonempty : w ≠ []) (size : w.length ≤ 2097152)
    (bad : CoreResult.check .joined w (typed q) = false) :
    judge e s [nativeTx 0 q w .joined] = .failed .blob := by
  let r := runtime e s.disk
  have off := active_one r 0 q w .joined (by simp [r,runtime,on]) size (fun _ => nonempty)
  have failed : queued r (row 0 q w .joined) = false := by
    change (asClaim 0 q w .joined).queueOK = false
    rw [CoreResult.Claim.queueOK,wire_eq,ite_eq_right nonempty]
    exact bad
  have no : r.ctx.cancelled = false := live
  have hit : process r [nativeTx 0 q w .joined] = some .blob := by
    unfold process
    rw [scan_cons 0 (by decide)]
    simp only [scan,Scan.add,Scan.advance,helper,screens,off,no,failed,List.all_cons,List.all_nil]
    simp
  rw [judge,hit]

/-! node/blockconnection.h 29–73, consensus/validation.h 171–183,
node/blockstorage.cpp 1348–1379, validation.cpp 8473–8521. The disk
origin used by the retry is distinct from LoadingBlocks. This models
the retry gate at the PoDA boundary, allowing independent observations
of auxiliary rejection outside it. Only staged outputs reset. The caller
retains live NEVM acknowledgement separately. -/

def anyAux (ts : List Tx) : Bool :=
  ts.any fun t => nevm t && hasAux t.outputs

def strip (t : Tx) : Tx :=
  { t with outputs := t.outputs.map fun o => { o with aux := [] } }

inductive Tail where
  | success | auxiliary | failure
  deriving DecidableEq

/-- A skipped or failed entry has no successful PoDA observation.
The raw input and original suffix remain in the input record. -/
structure Observation where
  chain : Chain
  route : Route
  txs : List Tx
  other : Tail

structure Mark where
  atTx : Nat
  extractedCount : Nat
  nativeCount : Nat
  missingCount : Nat
  nativeMissing : Nat
  outcome : Exit
  downstream : Option Tail
  deriving DecidableEq

inductive Label where
  | early (why : Before) (other : Tail)
  | invoked (site : Site) (mark : Mark)
  | readFailed
  deriving DecidableEq

def mark (o : Observation) : Label :=
  match o.route with
  | .bypass why => .early why o.other
  | .run s =>
    let result := judge o.chain s o.txs
    let seen := scan 0 o.txs
    let xs := natives seen.rows
    let next := match result with
      | .proceed _ => some o.other
      | _ => none
    .invoked s ⟨seen.next,seen.rows.length,xs.length,(seen.rows.filter missing).length,
      (xs.filter fun x => x.wire.isEmpty).length,result,next⟩

def auxiliaryExit (other : Tail) : Exit → Bool
  | .failed why => !consensus why
  | .uncovered => true
  | .proceed _ => decide (other = .auxiliary)
  | _ => false

def auxiliary (o : Observation) : Bool :=
  match o.route with
  | .run s => auxiliaryExit o.other (judge o.chain s o.txs)
  | .bypass _ => decide (o.other = .auxiliary)

def retry (loaded : Bool) (first : Observation) (reread : Option Observation) : List Label :=
  if loaded && auxiliary first && anyAux first.txs then
    [mark first,(reread.map mark).getD .readFailed]
  else [mark first]

theorem retry_keeps_first (loaded : Bool) (first : Observation) (next : Option Observation) :
    (retry loaded first next).head? = some (mark first) ∧
      ((retry loaded first next).length = 2 ↔
        loaded = true ∧ auxiliary first = true ∧ anyAux first.txs = true) := by
  unfold retry
  split
  · rename_i yes
    rw [Bool.and_eq_true,Bool.and_eq_true,and_assoc] at yes
    exact ⟨rfl,iff_of_true rfl yes⟩
  · rename_i no
    rw [Bool.and_eq_true,Bool.and_eq_true,and_assoc] at no
    exact ⟨rfl,iff_of_false (by simp) no⟩

/-- Concrete conditional control. The first representation has the
actual nine-byte mock. A successful auxiliary-free reread of the same
committed transaction during cold connection can pass pending. This
is a two-attempt history. The new status remains unchecked if the
remaining connection checks succeed. -/
theorem mock_retry (e : Chain) (q : Hash) (tail : Tail) (on : tracked e = true)
    (loading : e.loading = true) (cold : e.completed = false)
    (pending : prior e.status = false) (live : e.cancelled = false) :
    let ts := [nativeTx 0 q (ReleaseFailureSource.sample 128) .joined]
    let route := connect e true false false
    let first : Observation := ⟨e,route,ts,.success⟩
    let again : Observation := ⟨e,route,ts.map strip,tail⟩
    let s := Site.connect true false
    route = .run s ∧ judge e s ts = .failed .blob ∧
    retry true first (some again) = [mark first,mark again] ∧
    judge e s again.txs = .proceed .pending ∧
    persist e s again.txs (judge e s again.txs) true = ⟨true,true,true⟩ := by
  intro ts route first again s
  have active : enabled e = true := by
    rw [tracked,decide_eq_true_eq] at on
    exact decide_eq_true (le_trans (le_max_left _ _) on)
  have path : route = .run s := by simp [route,connect,active,loading,cold,s]
  have fail : judge e s ts = .failed .blob :=
    refused_single e s q (ReleaseFailureSource.sample 128) on live (by decide +kernel) (by decide +kernel)
      (CoreResult.mock .joined (typed q) []).2
  have aux : auxiliary first = true := by
    change auxiliary ⟨e,route,ts,.success⟩ = true
    rw [path]
    change auxiliaryExit .success (judge e s ts) = true
    rw [fail]
    rfl
  have second : judge e s again.txs = .proceed .pending := by
    change judge e (.connect true false) [nativeTx 0 q [] .joined] = _
    have gap := (absence_calls e q on false).2.1
    exact gap.trans (by simp [gapExit,checkMissing,pending,cold])
  refine ⟨path,fail,?_,second,pending_persists e true again.txs on second⟩
  rw [retry,aux,ite_eq_left (show (true && true && anyAux first.txs) = true from rfl)]
  rfl

/-! ## Accounting
A record may contain no invocation, an early stop, a failed reread,
or multiple calls. Equality of the whole ordered list is used. No
predicate on a positive receipt or a successful attempt selects coins.
-/

/-- Inputs to ConnectBlock through the non-template ConnectTip path.
An independent reread provides a second snapshot. The committed
transaction list must come from the same index with auxiliary loading
disabled. No route or successful outcome is supplied as an input. -/
structure Snapshot where
  chain : Chain
  reached : Bool
  genesis : Bool
  other : Tail

def Snapshot.call (x : Snapshot) (ts : List Tx) (just : Bool) : Observation :=
  ⟨x.chain,connect x.chain x.reached x.genesis just,ts,x.other⟩

inductive Event where
  | acceptBlock (e : Chain) (a : Arrival) (ts : List Tx) (other : Tail)
  | connectBlock (x : Snapshot) (ts : List Tx) (just : Bool)
  | connectTip (loaded : Bool) (first : Snapshot) (ts : List Tx)
      (reread : Option (Snapshot × List Tx))
  | recoverBlock (e : Chain) (reached : Bool) (ts : List Tx) (other : Tail)
  | readFailed

def labels : Event → List Label
  | .acceptBlock e a ts other => [mark ⟨e,accept e a,ts,other⟩]
  | .connectBlock x ts just => [mark (x.call ts just)]
  | .connectTip loaded first ts reread =>
    retry loaded (first.call ts false) (reread.map fun p => p.1.call p.2 false)
  | .recoverBlock e reached ts other =>
    [mark ⟨e,if reached then .run .rollforward else .bypass .prerequisite,ts,other⟩]
  | .readFailed => [.readFailed]

def history (log : C → List Event) (c : C) : List Label := (log c).flatMap labels

def tally (log : C → List Event) (cs sub : Finset C) : Nat :=
  ∑ h ∈ cs.image (history log), (sub.filter fun c => history log c = h).card

theorem tally_exact (log : C → List Event) {cs sub : Finset C} (incl : sub ⊆ cs) :
    tally log cs sub = sub.card := by
  have maps : Set.MapsTo (history log) ↑sub ↑(cs.image (history log)) :=
    fun _ h => Finset.mem_image_of_mem _ (incl h)
  exact (Finset.card_eq_sum_card_fiberwise maps).symm

/-- Each source class carries the original independent reviews. A
refusal need not itself be a review. The denominator and all three
debit suprema use the same original inputs and schedules. -/
theorem census [DecidableEq U] (d : ReleaseCensus.Inputs C T U B K A D)
    (study : ReleaseCensus.Study C) (cs : Finset C) (valid : Digest → Prop)
    (width : 32 ≤ d.bits) (log : C → List Event) :
    ReleaseCensus.Target d study cs valid ↔
      ReceiptCoverage.countsFit (tally log cs cs)
        (tally log cs (ReleaseCensus.faults d cs))
        (ReleaseCoverageCount.debit d.family valid cs study.choices d.bits d.fallback) := by
  have sub : ReleaseCensus.faults d cs ⊆ cs := Finset.filter_subset _ _
  rw [tally_exact log (show cs ⊆ cs from fun _ h => h),tally_exact log sub,
    ReleaseCensus.target_eq d study cs valid width]

/- Scope. The raw scripts, txids, sidecars at each call, relevant fork,
authenticated store and lock lookups, time and IBD observations, queue
cancellation and thread paths require external provenance. Comparisons
assume representable index, work and time arithmetic and the pinned
C++/Rust implementations. The block/header/MN checks and effects outside
the PoDA boundary are not proved here. Pending repair selection and the
active-chain pointer splice after repair require a trusted index. The controls describe cases,
not observed frequencies or production executions. A supplied log,
including the original registration, independent reads and coverage
of every failed and repeated attempt, must be linked to deployment.
No claim about a fixed-hash rate or general QROM follows. -/

#print axioms Out
#print axioms Tx
#print axioms nevm
#print axioms selectable
#print axioms hasAux
#print axioms pick
#print axioms pushed
#print axioms getOp
#print axioms sysData
#print axioms Kind
#print axioms readId
#print axioms packet
#print axioms Payload
#print axioms Payload.key
#print axioms nativeRow
#print axioms asClaim
#print axioms wire_eq
#print axioms decodeTx
#print axioms scriptFor
#print axioms nativeTx
#print axioms direct_push
#print axioms packet_native
#print axioms selected_native
#print axioms decode_native
#print axioms Fault
#print axioms Scan
#print axioms Scan.advance
#print axioms Scan.add
#print axioms scan
#print axioms extracted
#print axioms scan_order
#print axioms Runtime
#print axioms forbidden
#print axioms missing
#print axioms one
#print axioms screens
#print axioms queued
#print axioms helper
#print axioms process
#print axioms process_iff
#print axioms helper_iff
#print axioms one_pass
#print axioms natives
#print axioms member
#print axioms native_screen
#print axioms project
#print axioms processed
#print axioms present_checked
#print axioms scan_gap
#print axioms Node
#print axioms onBranch
#print axioms Best
#print axioms Status
#print axioms statusBits
#print axioms prior
#print axioms Signed
#print axioms Chain
#print axioms enabled
#print axioms tracked
#print axioms contains
#print axioms usable
#print axioms fallbackTime
#print axioms clock
#print axioms runtime
#print axioms due_iff
#print axioms own_clock
#print axioms authenticated
#print axioms authenticated_iff
#print axioms flags
#print axioms Admission
#print axioms checkMissing
#print axioms pending_iff
#print axioms prior_iff
#print axioms gap_allowed
#print axioms admitGap
#print axioms classifyGap
#print axioms omission_link
#print axioms Pending
#print axioms updateLast
#print axioms uncovered
#print axioms pending_tip
#print axioms Arrival
#print axioms acceptDisk
#print axioms skipDownload
#print axioms repairable
#print axioms Before
#print axioms Site
#print axioms Route
#print axioms accept
#print axioms connect
#print axioms accept_paths
#print axioms Site.disk
#print axioms Site.finished
#print axioms Site.recovering
#print axioms Exit
#print axioms post
#print axioms judge
#print axioms consensus
#print axioms report
#print axioms proceed_iff
#print axioms repair_iff
#print axioms repair_payload
#print axioms gapExit
#print axioms gap_cases
#print axioms fresh_gap
#print axioms connect_gap
#print axioms native_gap
#print axioms connection_gap
#print axioms persist
#print axioms pending_persists
#print axioms row
#print axioms scan_cons
#print axioms repeated_limit
#print axioms thirty_three
#print axioms extraction_controls
#print axioms active_one
#print axioms absent_only
#print axioms mixed
#print axioms mixed_scan
#print axioms mixed_run
#print axioms archive_mixed
#print axioms rebuild
#print axioms rebuild_key
#print axioms single_missing
#print axioms gap_exists
#print axioms can_advance
#print axioms absence_calls
#print axioms latch_change
#print axioms mask_controls
#print axioms hot_missing
#print axioms refused_single
#print axioms anyAux
#print axioms strip
#print axioms Tail
#print axioms Observation
#print axioms Mark
#print axioms Label
#print axioms mark
#print axioms auxiliaryExit
#print axioms auxiliary
#print axioms retry
#print axioms retry_keeps_first
#print axioms mock_retry
#print axioms Snapshot
#print axioms Snapshot.call
#print axioms Event
#print axioms labels
#print axioms history
#print axioms tally
#print axioms tally_exact
#print axioms census

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreOmission
