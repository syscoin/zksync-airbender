import NativeWorkCoreConnect
import NativeWorkCoreOmission
import NativeWorkCoreResult
import NativeWorkReleaseFailureSource
import NativeWorkReleaseDebits
import NativeWorkLocalPrices
import NativeWorkFixedExecution
import NativeRouteIndex
import NativeRouteHistory
import NativeRouteHistoryCounts
import NativeFinalizedLink

/-!
FF09 v33. Lean 4.35.0. Dependency revision 849000e6aa2cfeea783efa1341db2192197ca420.
Core 6d0deb02a6d31c14c78779d4f00be7480ecb1747. Line references are relative to src/.
This is an executable projection of observations under cs_main. No block hash,
signature, queue, database or engine call is axiomatised here. Interpreting the
observations as a deployment requires their authenticity and completeness.

The history is for ONE block, including all changes of that index entry, even
when inactive. Process-local Node.id is used only within a snapshot. Stable
joins use the header hash, height and the entire ordered native projection.
Witness bytes can change across fills, disk reads and requested repairs.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CorePersist

open CoreOmission
open CoreResult (Claim)
open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf keccak receiptId)
open V33.NativeRoute (Block View Index)
open V33.NativeRoute.Finalized (Provider Deployment)
open FixedExecution (Bound selection)

attribute [local irreducible] V33.Guest.keccak CoreResult.check
  ReleaseStream.check ReleaseStream.readWire V33.NativeRoute.Release.output
  ReleaseReadback.model

/-! ## The unit of evidence is an occurrence -/

def slot (t : Tx) : Option (Block × Buf) :=
  match extracted t with
  | some ⟨.native,x⟩ => some (x.txid,x.tag)
  | _ => none

structure Key where
  hash : Block
  height : Nat
  slots : List (Option (Block × Buf))
  deriving DecidableEq

structure Visit where
  hash : Block
  e : Chain
  ts : List Tx

def Visit.key (v : Visit) : Key := ⟨v.hash,v.e.index.height,v.ts.map slot⟩

def AtSlot (v : Visit) (i : Nat) (x : Claim) : Prop :=
  ∃ t, v.ts[i]? = some t ∧ extracted t = some ⟨.native,x⟩

def Verified (x : Claim) : Prop :=
  x.wire ≠ [] ∧ x.path = .joined ∧
    ∃ tr, NativeChain.Boundary.checked V33.NativeRoute.Settlement.cache
      V33.NativeRoute.Release.plan keccak x.wire x.tag tr

def Full (v : Visit) : Prop :=
  ∃ disk, process (runtime v.e disk) v.ts = none ∧
    (scan 0 v.ts).rows.any missing = false

theorem at_key {v : Visit} {i : Nat} {x : Claim} (occ : AtSlot v i x) :
    v.key.slots[i]? = some (some (x.txid,x.tag)) := by
  obtain ⟨t,h,c⟩ := occ
  simp [Visit.key,List.getElem?_map,h,slot,c]

theorem key_at {v : Visit} {i : Nat} {id : Block} {tag : Buf}
    (h : v.key.slots[i]? = some (some (id,tag))) :
    ∃ x, AtSlot v i x ∧ x.txid = id ∧ x.tag = tag := by
  change (v.ts.map slot)[i]? = _ at h
  rw [List.getElem?_map] at h
  cases get : v.ts[i]? with
  | none => simp [get] at h
  | some t =>
    have hit : slot t = some (id,tag) := by simpa only [get,Option.map_some,Option.some.injEq] using h
    unfold slot at hit
    cases ex : extracted t with
    | none => simp [ex] at hit
    | some p =>
      rcases p with ⟨k,x⟩
      cases k with
      | legacy => simp [ex] at hit
      | blake => simp [ex] at hit
      | native =>
        have eqs : x.txid = id ∧ x.tag = tag := by simpa [ex] using hit
        exact ⟨x,⟨t,get,ex⟩,eqs⟩

theorem full_occurrence {v : Visit} {i : Nat} {x : Claim}
    (ok : Full v) (occ : AtSlot v i x) : Verified x := by
  obtain ⟨disk,run,no⟩ := ok
  obtain ⟨t,get,native⟩ := occ
  have mem : t ∈ v.ts := List.mem_iff_getElem?.mpr ⟨i,get⟩
  have seen : x.wire ≠ [] := by
    intro empty
    rw [(processed run).1] at no
    have m : (⟨.native,x⟩ : Payload) ∈ v.ts.filterMap extracted :=
      List.mem_filterMap.mpr ⟨t,mem,native⟩
    have yes : (v.ts.filterMap extracted).any missing = true :=
      List.any_eq_true.mpr ⟨_,m,by simp [missing,empty]⟩
    cases no.symm.trans yes
  exact ⟨seen,(present_checked run mem native seen).2⟩

theorem transport_occurrence {old now : Visit} {i : Nat} {x : Claim}
    (same : old.key = now.key) (ok : Full old) (occ : AtSlot now i x) :
    ∃ y, AtSlot old i y ∧ y.txid = x.txid ∧ y.tag = x.tag ∧ Verified y := by
  have a := at_key occ
  rw [← same] at a
  obtain ⟨y,here,id,tag⟩ := key_at (v := old) a
  exact ⟨y,here,id,tag,full_occurrence ok here⟩

/-! ## Raw index writes

chain.h 111–175. validation.cpp 2994–3005, 7344–7356, 10423–10460,
10639, 10747, 11630–11661. node/blockstorage.cpp 383–396, 632–644.
Words from disk and memory are uint32 values represented by Nat. The
overwrite is the normal form after replacing the three PoDA bits.
-/

def overwrite (n : Nat) (s : Status) : Nat :=
  (if s.indexed then 8192 else 0) ||| ((if s.carrier then 16384 else 0) |||
    ((if s.unchecked then 32768 else 0) ||| (0xffff1fff &&& n)))

theorem overwrite_bits (n : Nat) (s : Status) : statusBits (overwrite n s) = s := by
  rcases s with ⟨i,c,u⟩
  cases i <;> cases c <;> cases u <;>
    simp only [statusBits,overwrite,Nat.testBit_or,Nat.testBit_and] <;> rfl

inductive Edit where
  | prune | fail | child | reconsider | conflict | unconflict | revokePQ | detach
  deriving DecidableEq

def edit (op : Edit) (n : Nat) : Nat :=
  match op with
  | .prune => 0xffffffe7 &&& n
  | .fail => 32 ||| n
  | .child => 64 ||| n
  | .reconsider => 0xffffff9f &&& n
  | .conflict => 512 ||| n
  | .unconflict => 0xfffffdff &&& n
  | .revokePQ => 0xffffe7ff &&& n
  | .detach => n

theorem edit_bits (op : Edit) (n : Nat) : statusBits (edit op n) = statusBits n := by
  cases op <;> simp only [edit,statusBits,Nat.testBit_or,Nat.testBit_and] <;> rfl

def failed (n : Nat) := n.testBit 5 || n.testBit 6
def usableIndex (n : Nat) := !failed n && !n.testBit 9

theorem invalidation_keeps_history (n : Nat) :
    prior (statusBits (edit .fail n)) = prior (statusBits n) ∧
    usableIndex (edit .fail n) = false ∧ usableIndex (edit .conflict n) = false := by
  refine ⟨congrArg prior (edit_bits .fail n),?_,?_⟩
  · simp only [usableIndex,failed,edit,Nat.testBit_or]
    rfl
  · unfold usableIndex
    have flag : (edit .conflict n).testBit 9 = true := by
      simp only [edit,Nat.testBit_or]
      rfl
    simp [flag]

theorem prune_loses_body (n : Nat) :
    (edit .prune n).testBit 3 = false ∧ (edit .prune n).testBit 4 = false ∧
    statusBits (edit .prune n) = statusBits n := by
  refine ⟨?_,?_,edit_bits .prune n⟩ <;> simp only [edit,Nat.testBit_and] <;> rfl

/-- The administrative boundary in InvalidateBlock, validation.cpp 10312–10350.
Passing this gate does not imply success of disconnect or invalidation. -/
def mayInvalidate (handler readOK active : Bool) (idx : Node)
    (floor target : Option Node) : Bool :=
  if !handler then true else if !readOK then false else
  match floor,target with
  | none,none => true
  | some f,some t =>
    !(active && decide (idx.height ≤ f.height)) &&
    !(decide (idx.height ≤ t.height) && onBranch t idx)
  | _,_ => false

theorem protected_ancestor (readOK active : Bool) (idx f t : Node)
    (le : idx.height ≤ t.height) (path : onBranch t idx = true) :
    mayInvalidate true readOK active idx (some f) (some t) = false := by
  cases readOK <;> simp [mayInvalidate,le,path]

/-! ## Pending repair and the only sources of a checked write

validation.cpp 3375–3393. The candidate is *rbegin(), not any descendant.
Lookup is in the same snapshot. Absence of a current lock is permitted.
For a named repair the guard concerns the winner's failure mask. -/

structure Request where
  winner : Block
  carrier : Block
  deriving DecidableEq

structure RepairView where
  lookup : Block → Option Node
  word : Node → Nat
  parent : Node → Option Nat
  tip : Option Node
  highest : Option Node
  current : Option Node

def activeAt (tip : Option Node) (n : Node) : Bool :=
  (tip.map fun t => onBranch t n).getD false

def eligible (s : RepairView) (r : Request) (c : Node) : Bool :=
  if r.winner = 0 then
    decide (s.parent c = s.tip.map Node.id) && (s.word c).testBit 3 &&
    usableIndex (s.word c) && decide (3 ≤ (7 &&& s.word c)) &&
    activeAt s.highest c
  else
    match s.lookup r.winner with
    | none => false
    | some w =>
      (s.current.map fun t => decide (t.id = w.id)).getD true &&
        !failed (s.word w) && onBranch w c && !activeAt s.tip c

def pending (s : RepairView) (req : Option Request) : Option Node := do
  let r ← req
  let c ← s.lookup r.carrier
  if eligible s r c then some c else none

theorem named_inactive {s : RepairView} {r : Request} {c : Node}
    (named : r.winner ≠ 0) (hit : pending s (some r) = some c) :
    s.lookup r.carrier = some c ∧ activeAt s.tip c = false ∧
      ∃ w, s.lookup r.winner = some w ∧ failed (s.word w) = false ∧
        onBranch w c = true ∧ (s.current.map fun t => decide (t.id = w.id)).getD true = true := by
  cases get : s.lookup r.carrier with
  | none => simp [pending,get] at hit
  | some d =>
    by_cases h : eligible s r d = true
    · have eq : d = c := by simpa [pending,get,h] using hit
      subst d
      rw [eligible,ite_eq_right named] at h
      cases find : s.lookup r.winner with
      | none => simp [find] at h
      | some w =>
        have ok : (((s.current.map fun t => decide (t.id = w.id)).getD true = true ∧
            failed (s.word w) = false) ∧ onBranch w c = true) ∧ activeAt s.tip c = false := by
          simpa [find,and_assoc] using h
        refine ⟨?_,ok.2,w,?_,ok.1.1.2,ok.1.2,ok.1.1.1⟩ <;> rfl
    · simp [pending,get,h] at hit

inductive Call where
  | connection (reached genesis justCheck : Bool)
  | arrival (args : Arrival) (snap : RepairView) (req : Option Request)
  | rollforward

def route (v : Visit) (method : Call) : Route :=
  match method with
  | .connection reached genesis just => connect v.e reached genesis just
  | .arrival a s r =>
    let snap := { s with
      lookup := v.e.lookup
      tip := v.e.tip
      current := if v.e.handler then v.e.bestLock else none }
    let p := (pending snap r).map Node.id
    accept v.e { a with
      haveData := (s.word v.e.index).testBit 3
      pendingRepair := decide (p = some v.e.index.id) }
  | .rollforward => .run .rollforward

/-- For a connection the tail input records reaching the non-template
write. For repair it records the successful return of VerifiedRepair cache
insertion. No change on the other paths, including failed queue joins. -/
def put (v : Visit) (tailOK : Bool) (whereAt : Route) : Option Status :=
  if !tailOK then none else
  match whereAt with
  | .run (.connect disk false) =>
    if tracked v.e then
      match judge v.e (.connect disk false) v.ts with
      | .proceed a => some (persist v.e (.connect disk false) v.ts (.proceed a) true)
      | _ => none
    else none
  | .run (.repair false) =>
    if judge v.e (.repair false) v.ts = .proceed .complete then
      some (persist v.e (.repair false) v.ts (.proceed .complete) true)
    else none
  | _ => none

theorem pending_repair_no_write (v : Visit) (tailOK : Bool) :
    put v tailOK (.run (.repair true)) = none := by
  cases tailOK <;> rfl

/-- AcceptBlock 11639–11654. Applied to the pending-repair arm only.
A cache exception leaves the request pending even after a full run. -/
def afterResponse (v : Visit) (old : Request) (cacheOK : Bool) : Option Request :=
  if judge v.e (.repair true) v.ts = .proceed .complete ∧ cacheOK = true then none
  else some old

theorem response_reset (v : Visit) (old : Request) (cacheOK : Bool) :
    afterResponse v old cacheOK = none ↔
    (process (runtime v.e false) v.ts = none ∧
      (scan 0 v.ts).rows.any missing = false ∧ (scan 0 v.ts).rows.isEmpty = false) ∧
      cacheOK = true := by
  unfold afterResponse
  split
  · rename_i yes
    exact iff_of_true rfl ⟨(repair_iff _ _ _).mp yes.1,yes.2⟩
  · rename_i no
    exact iff_of_false (by intro h; cases h) (fun h => no ⟨(repair_iff _ _ _).mpr h.1,h.2⟩)

theorem active_repair_checked (v : Visit) (s : Status)
    (h : put v true (.run (.repair false)) = some s) :
    Full v ∧ (scan 0 v.ts).rows.isEmpty = false ∧
      s = { v.e.status with unchecked := false } := by
  by_cases g : judge v.e (.repair false) v.ts = .proceed .complete
  · obtain ⟨run,no,ne⟩ := (repair_iff _ _ _).mp g
    refine ⟨⟨false,run,no⟩,ne,?_⟩
    simpa [put,g,persist] using h.symm
  · simp [put,g] at h

theorem connect_origin (v : Visit) (disk : Bool) (a : Admission)
    (on : tracked v.e = true) (pass : judge v.e (.connect disk false) v.ts = .proceed a)
    (mark : prior (persist v.e (.connect disk false) v.ts (.proceed a) true) = true) :
    prior v.e.status = true ∨ Full v := by
  by_cases pre : prior v.e.status = true
  · exact .inl pre
  have run : process (runtime v.e disk) v.ts = none :=
    ((proceed_iff _ _ _ _).mp pass).1
  cases miss : (scan 0 v.ts).rows.any missing with
  | false => exact .inr ⟨disk,run,miss⟩
  | true =>
    have gate := (connection_gap v.e disk false v.ts on run miss).symm.trans pass
    unfold gapExit checkMissing at gate
    rw [ite_eq_right pre] at gate
    by_cases stop : (v.e.completed && !authenticated v.e) = true
    · rw [ite_eq_left stop] at gate
      cases gate
    · rw [ite_eq_right stop] at gate
      have p : a = .pending := (Exit.proceed.inj gate).symm
      subst a
      simp [persist,on,prior] at mark

theorem put_origin (v : Visit) (tailOK : Bool) (dest : Route) (s : Status)
    (written : put v tailOK dest = some s) (mark : prior s = true) :
    prior v.e.status = true ∨ Full v := by
  cases tailOK with
  | false => cases written
  | true =>
    cases dest with
    | bypass => cases written
    | run site =>
      cases site with
      | fresh => cases written
      | rollforward => cases written
      | repair pendingRepair =>
        cases pendingRepair with
        | true => cases written
        | false => exact .inr (active_repair_checked v s written).1
      | connect disk just =>
        cases just with
        | true => cases written
        | false =>
          by_cases on : tracked v.e = true
          · cases pass : judge v.e (.connect disk false) v.ts with
            | proceed a =>
              have eq : persist v.e (.connect disk false) v.ts (.proceed a) true = s := by
                simpa [put,on,pass] using written
              exact connect_origin v disk a on pass (eq.symm ▸ mark)
            | _ => simp [put,on,pass] at written
          · simp [put,on] at written

/-- The pointer splice in AcceptBlock affects only the initial run of
equal pointers in ActiveChain().Next order. -/
def splice (id : Nat) (prev : Option Nat) : List (Option Nat) → List (Option Nat)
  | [] => []
  | x :: xs => if x = some id then prev :: splice id prev xs else x :: xs

theorem splice_stops (id : Nat) (prev later : Option Nat) (xs : List (Option Nat))
    (other : later ≠ some id) (n : Nat) :
    splice id prev (List.replicate n (some id) ++ later :: xs) =
      List.replicate n prev ++ later :: xs := by
  induction n with
  | zero => simp [splice,other]
  | succ n ih => simp [List.replicate_succ,splice,ih]

/-! ## Durable projection

chain.h 233–239, 516–564. node/blockstorage.cpp 80–100, 188–256,
650–684. CDiskBlockIndex carries the complete nStatus. Reload uses the
constructed header hash. The key comparison below is an audit requirement
in addition to the loader's own checks. This projection tracks the latest
confirmed batch. An ambiguous I/O outcome needs durable readback. A
different reopened row fails the join. There is no payload rollback model.
-/

structure Batch where
  dirtyFiles : Bool
  filesOK : Bool
  others : List Nat
  database : Bool
  syncOK : Bool
  batchOK : Bool

def publishes (n : Nat) : Bool := (statusBits n).carrier && !(statusBits n).unchecked

def syncNeeded (b : Batch) (n : Nat) : Bool :=
  (publishes n || b.others.any publishes) && b.database

def commits (b : Batch) (n : Nat) : Bool :=
  ((!b.dirtyFiles || b.filesOK) && (!syncNeeded b n || b.syncOK)) && b.batchOK

theorem sync_before_index (b : Batch) (n : Nat)
    (ok : commits b n = true) (checked : prior (statusBits n) = true)
    (db : b.database = true) :
    (b.dirtyFiles = true → b.filesOK = true) ∧ b.syncOK = true ∧ b.batchOK = true := by
  have pub : publishes n = true := by
    simp only [prior,Bool.and_eq_true,and_assoc] at checked
    exact Bool.and_eq_true_iff.mpr checked.2
  obtain ⟨guards,batch⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨files,synced⟩ := Bool.and_eq_true_iff.mp guards
  refine ⟨?_,?_,batch⟩
  · intro dirty
    simpa [dirty] using files
  · simpa [syncNeeded,pub,db] using synced

structure Image where
  dbKey : Block
  header : Block
  height : Nat
  word : Nat

structure Store where
  mem : Nat
  disk : Option Nat
  dirty : Bool
  deriving DecidableEq

def flush (b : Batch) (s : Store) : Store :=
  if s.dirty && commits b s.mem then ⟨s.mem,some s.mem,false⟩ else s

theorem retry_save (b : Batch) (s : Store) (fail : commits b s.mem = false) :
    flush b s = s := by simp [flush,fail]

theorem flushed (b : Batch) (s : Store) (dirty : s.dirty = true)
    (ok : commits b s.mem = true) :
    (flush b s).disk = some s.mem ∧ (flush b s).dirty = false := by
  simp [flush,dirty,ok]

/-- 'other' permits observed changes to validity, data, undo, etc.
Only the three preserved bits are checked there. Detachment itself
changes neither the index entry nor the dirty flag. -/
inductive IndexEvent where
  | call (v : Visit) (method : Call) (tailOK : Bool)
  | change (op : Edit)
  | other (word : Nat) (markDirty : Bool)
  | save (b : Batch)
  | restart (row : Image)

def sameWord (v : Visit) (n : Nat) : Call → Bool
  | .arrival _ snap _ => decide (snap.word v.e.index = n)
  | _ => true

def consistent (k : Key) (s : Store) : IndexEvent → Bool
  | .call v m _ => decide (v.key = k ∧ v.e.status = statusBits s.mem ∧ sameWord v s.mem m = true)
  | .restart d => decide (d.dbKey = k.hash ∧ d.header = k.hash ∧
      d.height = k.height ∧ s.disk = some d.word)
  | .other n _ => decide (statusBits n = statusBits s.mem)
  | _ => true

def advance (s : Store) : IndexEvent → Store
  | .call v m tailOK =>
    match put v tailOK (route v m) with
    | none => s
    | some status => ⟨overwrite s.mem status,s.disk,true⟩
  | .change op => ⟨edit op s.mem,s.disk,s.dirty || decide (op ≠ .detach)⟩
  | .other n dirty => ⟨n,s.disk,s.dirty || dirty⟩
  | .save b => flush b s
  | .restart d => ⟨d.word,some d.word,false⟩

def replay (k : Key) (s : Store) : List IndexEvent → Option Store
  | [] => some s
  | a :: as => if consistent k s a then replay k (advance s a) as else none

def marked (s : Store) : Prop :=
  prior (statusBits s.mem) = true ∨ ∃ n, s.disk = some n ∧ prior (statusBits n) = true

def Origin (k : Key) (a : IndexEvent) : Prop :=
  ∃ v m tailOK st, a = .call v m tailOK ∧ v.key = k ∧
    put v tailOK (route v m) = some st ∧ prior st = true ∧ Full v

theorem saved_mark (s : Store) (b : Batch) (h : marked (flush b s)) : marked s := by
  unfold flush at h
  split at h
  · rcases h with mem | ⟨n,disk,was⟩
    · exact .inl mem
    · have eq : s.mem = n := Option.some.inj disk
      exact .inl (eq.symm ▸ was)
  · exact h

/-- One step backward, allowing any number of earlier failures, flushes,
reorganisations or restarts. A stale durable copy is tracked separately. -/
theorem step_back (k : Key) (s : Store) (a : IndexEvent) (join : consistent k s a = true)
    (h : marked (advance s a)) : marked s ∨ Origin k a := by
  cases a with
  | save b => exact .inl (saved_mark s b h)
  | change op =>
    left
    simpa only [marked,advance,edit_bits] using h
  | other n dirty =>
    have eq : statusBits n = statusBits s.mem := of_decide_eq_true join
    left
    simpa only [marked,advance,eq] using h
  | restart d =>
    have info : d.dbKey = k.hash ∧ d.header = k.hash ∧
        d.height = k.height ∧ s.disk = some d.word := of_decide_eq_true join
    left
    right
    rcases h with was | ⟨n,eq,was⟩
    · exact ⟨d.word,info.2.2.2,was⟩
    · exact ⟨n,info.2.2.2.trans eq,was⟩
  | call v m tailOK =>
    have info : v.key = k ∧ v.e.status = statusBits s.mem ∧ sameWord v s.mem m = true :=
      of_decide_eq_true join
    rw [advance] at h
    cases w : put v tailOK (route v m) with
    | none =>
      rw [w] at h
      exact .inl h
    | some st =>
      rw [w] at h
      rcases h with mem | disk
      · have was : prior st = true := by
          change prior (statusBits (overwrite s.mem st)) = true at mem
          rwa [overwrite_bits] at mem
        rcases put_origin v tailOK (route v m) st w was with pre | checked
        · rw [info.2.1] at pre
          exact .inl (.inl pre)
        · exact .inr ⟨v,m,tailOK,st,rfl,info.1,w,was,checked⟩
      · exact .inl (.inr disk)

theorem provenance {k : Key} {s z : Store} {log : List IndexEvent}
    (run : replay k s log = some z) (h : marked z) :
    marked s ∨ ∃ a ∈ log, Origin k a := by
  induction log generalizing s with
  | nil =>
    have eq : s = z := Option.some.inj run
    exact .inl (eq.symm ▸ h)
  | cons a as ih =>
    rw [replay] at run
    split at run
    · rename_i join
      rcases ih run with old | ⟨b,mem,fromLog⟩
      · rcases step_back k s a join old with pre | origin
        · exact .inl pre
        · exact .inr ⟨a,(List.mem_cons_self ..),origin⟩
      · exact .inr ⟨b,List.mem_cons_of_mem _ mem,fromLog⟩
    · cases run

def clean (s : Store) : Bool :=
  !prior (statusBits s.mem) && !(s.disk.map fun n => prior (statusBits n)).getD false

theorem clean_excludes {s : Store} (h : clean s = true) : ¬marked s := by
  intro old
  rcases old with mem | ⟨n,eq,was⟩
  · simp [clean,mem] at h
  · simp [clean,eq,was] at h

/-- Include failure of a dirty save followed by a successful reload of
the previous, unchecked image. No successful in-memory check alone
forces publication. -/
theorem lost_on_restart (k : Key) (b : Batch) (n old : Nat)
    (fail : commits b n = false) :
    replay k ⟨n,some old,true⟩ [.save b,.restart ⟨k.hash,k.hash,k.height,old⟩] =
      some ⟨old,some old,false⟩ := by
  simp [replay,consistent,advance,flush,fail]

/-- Script-valid with DATA and UNDO, then pruned, invalidated, and
reconsidered. A carrier lacking INDEXED still triggers the batch-level
sync. A missing database bypasses this sync. These are status controls. -/
theorem mask_controls :
    edit .prune 0x601d = 0x6005 ∧
    edit .reconsider (edit .fail 0x6005) = 0x6005 ∧
    prior (statusBits 0x6005) = true ∧ prior (statusBits 0xe005) = false ∧
    prior (statusBits 0x4005) = false ∧ publishes 0x4005 = true ∧
    commits ⟨false,false,[],true,false,true⟩ 0x6005 = false ∧
    commits ⟨false,false,[],false,false,true⟩ 0x6005 = true ∧
    commits ⟨false,false,[0x4005],true,false,true⟩ 0xe005 = false := by
  decide

/-! ## CheckWinnerPoDA, validation.cpp 3408–3454

Lists below are pointer traversals, in descending walk order. The active
and winner suffixes exclude the fork. The carrier chain starts at the
winner's m_last_poda_carrier and follows pprev->m_last_poda_carrier.
The observations include disk reads with the actual filled auxiliary data.
-/

def carrierHead (on scripts assumed : Bool) (n : Node) (st : Status)
    (prev : Option Node) : Option Node :=
  if !on then none else
  if (!st.indexed && (scripts || assumed)) || st.carrier then some n else prev

theorem unknown_summary (n : Node) (prev : Option Node) (last : Option Pending) :
    carrierHead true true false n ⟨false,false,false⟩ prev = some n ∧
    updateLast true true false n ⟨false,false,false⟩ last = some ⟨n,false⟩ :=
  ⟨rfl,rfl⟩

structure Race where
  winner : Visit
  snap : RepairView
  request : Option Request
  pruned : Bool
  forkFound : Bool
  undoWalk : List Node
  bodyWalk : List Node
  carriers : List Node
  readOK : Node → Bool
  fetch : Node → Visit

def Race.start (r : Race) := max r.winner.e.poda r.winner.e.pq
def Race.cutoff (r : Race) := clock r.winner.e - 7200
def Race.first (r : Race) := pending r.snap r.request

def Race.visit (r : Race) (n : Node) : Visit :=
  let v := r.fetch n
  { v with e := { v.e with index := n, status := statusBits (r.snap.word n) } }

def recentWalk (r : Race) : List Node → List Node
  | [] => []
  | c :: cs =>
    if c.height < r.start ∨ activeAt r.snap.tip c = true ∨ c.mtp < r.cutoff then []
    else if some c.id = r.first.map Node.id then recentWalk r cs
    else c :: recentWalk r cs

def checks (r : Race) : List Node :=
  let rest := recentWalk r r.carriers
  match r.first with
  | none => rest
  | some c =>
    if r.cutoff ≤ c.mtp ∧ onBranch r.winner.e.index c = true then c :: rest else rest

inductive Outcome where
  | go
  | stop
  | request (repair : Request)
  deriving DecidableEq

def ask (r : Race) (n : Node) := Outcome.request ⟨r.winner.hash,(r.visit n).hash⟩

def ready (r : Race) (n : Node) : Outcome :=
  if !(r.snap.word n).testBit 3 || !r.readOK n then .stop else
  let v := r.visit n
  match process (runtime v.e false) v.ts with
  | some f => if consensus f then .stop else ask r n
  | none => if (scan 0 v.ts).rows.any missing then ask r n else .go

def sweep (r : Race) : List Node → Outcome
  | [] => .go
  | c :: cs =>
    match ready r c with
    | .go => sweep r cs
    | other => other

def preflight (r : Race) : Outcome :=
  if !r.pruned then .go else
  if !r.forkFound || r.undoWalk.any (fun n => !(r.snap.word n).testBit 4) then .stop else
  match r.bodyWalk.find? (fun n => !(r.snap.word n).testBit 3) with
  | none => .go
  | some n => ask r n

def fast (r : Race) : Bool :=
  decide (r.winner.e.index.height < r.start) || activeAt r.snap.tip r.winner.e.index

def winnerResult (r : Race) : Outcome :=
  if fast r then .go else
  match preflight r with
  | .go => sweep r (checks r)
  | other => other

/-- The previous volatile request was cleared before the fast paths.
A chainstate reset also discards it (validation.cpp 16044). -/
def nextRequest : Outcome → Option Request
  | .request q => some q
  | _ => none

theorem fast_no_retry (r : Race) (h : fast r = true) :
    winnerResult r = .go ∧ nextRequest (winnerResult r) = none := by
  simp [winnerResult,h,nextRequest]

theorem undo_stop (r : Race) (slow : fast r = false) (pruned : r.pruned = true)
    (gap : r.undoWalk.any (fun n => !(r.snap.word n).testBit 4) = true) :
    winnerResult r = .stop := by
  simp [winnerResult,slow,preflight,pruned,gap]

theorem no_body (r : Race) (n : Node) (missingBody : (r.snap.word n).testBit 3 = false) :
    ready r n = .stop ∧ nextRequest (ready r n) = none := by
  simp [ready,missingBody,nextRequest]

theorem pruned_request (r : Race) (n : Node) (slow : fast r = false)
    (wasPruned : r.pruned = true) (fork : r.forkFound = true)
    (undo : r.undoWalk.any (fun a => !(r.snap.word a).testBit 4) = false)
    (firstGap : r.bodyWalk.find? (fun a => !(r.snap.word a).testBit 3) = some n) :
    winnerResult r = .request ⟨r.winner.hash,(r.visit n).hash⟩ := by
  simp [winnerResult,slow,preflight,wasPruned,fork,undo,firstGap,ask]

theorem ready_full {r : Race} {n : Node} (h : ready r n = .go) :
    (r.snap.word n).testBit 3 = true ∧ r.readOK n = true ∧ Full (r.visit n) := by
  cases body : (r.snap.word n).testBit 3 with
  | false => simp [ready,body] at h
  | true =>
    cases read : r.readOK n with
    | false => simp [ready,body,read] at h
    | true =>
      refine ⟨rfl,rfl,?_⟩
      cases run : process (runtime (r.visit n).e false) (r.visit n).ts with
      | some f =>
        cases bad : consensus f <;> simp [ready,body,read,run,bad,ask] at h
      | none =>
        cases miss : (scan 0 (r.visit n).ts).rows.any missing with
        | true => simp [ready,body,read,run,miss,ask] at h
        | false => exact ⟨false,run,miss⟩

theorem sweep_all (r : Race) (ns : List Node) (h : sweep r ns = .go)
    (n : Node) (mem : n ∈ ns) : ready r n = .go := by
  induction ns with
  | nil => cases mem
  | cons c cs ih =>
    cases one : ready r c with
    | stop => simp [sweep,one] at h
    | request => simp [sweep,one] at h
    | go =>
      rcases List.mem_cons.mp mem with eq | later
      · exact eq.symm ▸ one
      · exact ih (by simpa only [sweep,one] using h) later

theorem winner_occurrence {r : Race} {n : Node} {i : Nat} {x : Claim}
    (slow : fast r = false) (ok : winnerResult r = .go)
    (included : n ∈ checks r) (occ : AtSlot (r.visit n) i x) : Verified x := by
  have pass : sweep r (checks r) = .go := by
    cases p : preflight r <;> simp [winnerResult,slow,p] at ok
    exact ok
  exact full_occurrence (ready_full (sweep_all r _ pass n included)).2.2 occ

/-- Two different callers at the pre-disconnect gate only. ActivateBestChainStep
9358–9367 can return true while leaving the old tip in place. EnforceBlock
10149–10154 reports a pre-disconnect failure. Neither has published conflict
flags here. These functions apply only when the respective call is reached. -/
inductive Gate where
  | continueWork | leaveTip | error
  deriving DecidableEq

def beforeDisconnect (enforce bestDescends : Bool) (result : Outcome) : Gate :=
  if result ≠ .go then (if enforce then .error else .leaveTip)
  else if !enforce && !bestDescends then .leaveTip else .continueWork

theorem blocked_winner (bestDescends : Bool) (out : Outcome) (blocked : out ≠ .go) :
    beforeDisconnect false bestDescends out = .leaveTip ∧
    beforeDisconnect true bestDescends out = .error := by
  simp [beforeDisconnect,blocked]

/-- ConnectTip 8504–8522. Applied only on FAILED / BLOCK_AUX_DATA_INVALID.
GetPendingPoDARepair is recomputed, so a stale ineligible request does not
suppress a new request. -/
def refresh (s : RepairView) (old : Option Request) (active : Bool) (v : Visit)
    (reason : String) : Option Request :=
  if active = true ∧ s.parent v.e.index = s.tip.map Node.id ∧
      (reason = "poda-aux-data-invalid" ∨ reason = "poda-uncovered-data-unavailable") ∧
      (pending s old).isNone = true then some ⟨0,v.hash⟩ else old

theorem keep_request (s : RepairView) (old : Option Request) (active : Bool) (v : Visit)
    (why : String) (c : Node) (p : pending s old = some c) :
    refresh s old active v why = old := by
  simp [refresh,p]

/-- Retry at the exact inclusive cutoff precedes the carrier walk. -/
theorem first_retry (r : Race) (n : Node) (p : r.first = some n)
    (recent : r.cutoff ≤ n.mtp) (same : onBranch r.winner.e.index n = true)
    (slow : fast r = false) (pre : preflight r = .go) (blocked : ready r n ≠ .go) :
    winnerResult r = ready r n := by
  cases h : ready r n with
  | go => exact (blocked h).elim
  | stop => simp [winnerResult,slow,pre,checks,p,recent,same,sweep,h]
  | request => simp [winnerResult,slow,pre,checks,p,recent,same,sweep,h]

/-! ## Closing the local prior case

A post-download connection can see a repeated key, an old disk entry or a
new fill. The historical witness retains both the event and the ordinal.
The authenticated alternative exposes the actual record and index lookup.
-/

def Earlier (v : Visit) (log : List IndexEvent) (i : Nat) (x : Claim) : Prop :=
  ∃ old m tailOK st, IndexEvent.call old m tailOK ∈ log ∧ old.key = v.key ∧
    put old tailOK (route old m) = some st ∧ prior st = true ∧
    ∃ y, AtSlot old i y ∧ y.txid = x.txid ∧ y.tag = x.tag ∧ Verified y

theorem earlier_of_prior {v : Visit} {s z : Store} {log : List IndexEvent} {i : Nat} {x : Claim}
    (run : replay v.key s log = some z) (init : clean s = true)
    (saved : prior (statusBits z.mem) = true) (occ : AtSlot v i x) :
    Earlier v log i x := by
  obtain ⟨a,inLog,old,m,t,st,eq,same,write,mark,full⟩ :=
    (provenance run (.inl saved)).resolve_left (clean_excludes init)
  subst a
  exact ⟨old,m,t,st,inLog,same,write,mark,transport_occurrence same full occ⟩

/-- Locate a batch introducing a particular durable word in a segment.
Restarts can recover an existing value, never create one. -/
theorem disk_step (k : Key) (s : Store) (a : IndexEvent) (n : Nat)
    (join : consistent k s a = true) (hit : (advance s a).disk = some n) :
    s.disk = some n ∨ ∃ b, a = .save b ∧ s.mem = n ∧ s.dirty = true ∧ commits b n = true := by
  cases a with
  | change => exact .inl hit
  | other => exact .inl hit
  | restart d =>
    have eq : d.dbKey = k.hash ∧ d.header = k.hash ∧
        d.height = k.height ∧ s.disk = some d.word := of_decide_eq_true join
    exact .inl (eq.2.2.2.trans hit)
  | call v m tailOK =>
    left
    rw [advance] at hit
    split at hit <;> exact hit
  | save b =>
    change (flush b s).disk = some n at hit
    unfold flush at hit
    split at hit
    · rename_i saved
      have eq : s.mem = n := Option.some.inj hit
      obtain ⟨dirty,commit⟩ := Bool.and_eq_true_iff.mp saved
      rw [eq] at commit
      exact .inr ⟨b,rfl,eq,dirty,commit⟩
    · exact .inl hit

theorem disk_origin {k : Key} {s z : Store} {log : List IndexEvent} {n : Nat}
    (run : replay k s log = some z) (hit : z.disk = some n) :
    s.disk = some n ∨ ∃ before after b mid,
      log = before ++ IndexEvent.save b :: after ∧ replay k s before = some mid ∧
      mid.mem = n ∧ mid.dirty = true ∧ commits b n = true := by
  induction log generalizing s with
  | nil =>
    have eq : s = z := Option.some.inj run
    exact .inl (eq.symm ▸ hit)
  | cons a rest ih =>
    rw [replay] at run
    split at run
    · rename_i join
      rcases ih run with old | ⟨xs,ys,b,mid,eq,pre,flags⟩
      · rcases disk_step k s a n join old with initial | ⟨b,eq,flags⟩
        · exact .inl initial
        · subst a
          exact .inr ⟨[],rest,b,s,rfl,rfl,flags⟩
      · refine .inr ⟨a :: xs,ys,b,mid,?_,?_,flags⟩
        · rw [eq,List.cons_append]
        · rw [replay,ite_eq_left join]
          exact pre
    · cases run

/-- For a checked word actually recovered from disk, locate the earlier
verified occurrence strictly before a dirty commit of that very word.
The mandatory payload sync depends on the database being present. -/
theorem durable_occurrence {v : Visit} {s z : Store} {log : List IndexEvent}
    {i n : Nat} {x : Claim} (run : replay v.key s log = some z)
    (init : clean s = true) (hit : z.disk = some n)
    (saved : prior (statusBits n) = true) (occ : AtSlot v i x) :
    ∃ before after b mid, log = before ++ IndexEvent.save b :: after ∧
      replay v.key s before = some mid ∧ mid.mem = n ∧ mid.dirty = true ∧
      Earlier v before i x ∧ b.batchOK = true ∧
      (b.dirtyFiles = true → b.filesOK = true) ∧ (b.database = true → b.syncOK = true) := by
  rcases disk_origin run hit with initial | ⟨xs,ys,b,mid,eq,pre,word,dirty,commit⟩
  · exact (clean_excludes init (.inr ⟨n,initial,saved⟩)).elim
  have mark : prior (statusBits mid.mem) = true := by rw [word]; exact saved
  obtain ⟨guards,batch⟩ := Bool.and_eq_true_iff.mp commit
  have files := (Bool.and_eq_true_iff.mp guards).1
  refine ⟨xs,ys,b,mid,eq,pre,word,dirty,earlier_of_prior pre init mark occ,batch,?_,?_⟩
  · intro needed
    simpa [needed] using files
  · intro db
    exact (sync_before_index b n commit saved db).2.1

def PrefixAt (e : Chain) : Prop :=
  e.handler = true ∧ e.store = true ∧
    ∃ recd, e.record = some recd ∧ e.index.height ≤ recd.height ∧
      ∃ node, e.lookup recd.blockHash = some node ∧ node.height = recd.height ∧
        node.ancestors[e.index.height]? = some e.index.id

theorem post_download {v : Visit} {s z : Store} {log : List IndexEvent}
    {i : Nat} {x : Claim} {site : Site} {a : Admission}
    (done : v.e.completed = true) (atCall : connect v.e true false false = .run site)
    (ok : judge v.e site v.ts = .proceed a) (occ : AtSlot v i x)
    (run : replay v.key s log = some z) (init : clean s = true)
    (join : v.e.status = statusBits z.mem) :
    Verified x ∨ (x.wire = [] ∧ v.e.index.mtp < clock v.e - 7200 ∧
      ((a = .priorCheck ∧ Earlier v log i x) ∨
       (a = .pending ∧ PrefixAt v.e ∧
        persist v.e site v.ts (judge v.e site v.ts) true = ⟨true,true,true⟩))) := by
  obtain ⟨t,get,native⟩ := occ
  have mem : t ∈ v.ts := List.mem_iff_getElem?.mpr ⟨i,get⟩
  by_cases absent : x.wire = []
  · obtain ⟨age,history⟩ := CoreConnect.omitted done atCall ok mem native absent
    refine .inr ⟨absent,age,?_⟩
    rcases history with ⟨tag,indexed,carrier,clear⟩ | ⟨tag,_,auth,stamp⟩
    · have pre : prior (statusBits z.mem) = true := by
        rw [← join]
        simp [prior,indexed,carrier,clear]
      exact .inl ⟨tag,earlier_of_prior (v := v) run init pre ⟨t,get,native⟩⟩
    · exact .inr ⟨tag,(authenticated_iff _).mp auth,stamp⟩
  · exact .inl ⟨absent,(present_checked ((proceed_iff _ _ _ _).mp ok).1 mem native absent).2⟩

/-! ## Coverage of older pending rows

chain.cpp 196–227, validation.cpp 3467–3475, 12742. Rebuild the last
unchecked pointer over the remaining active suffix in increasing height.
For the lemma only a lower bound on every later height is needed.
No inference from the IBD latch to absence of unresolved history.
-/

structure Row where
  node : Node
  status : Status
  scripts : Bool
  assumed : Bool

def extend (last : Option Pending) (r : Row) :=
  updateLast true r.scripts r.assumed r.node r.status last

theorem later_pending (h : Nat) (xs : List Row) (p : Pending)
    (le : h ≤ p.node.height) (ordered : ∀ r ∈ xs, h ≤ r.node.height) :
    ∃ q, xs.foldl extend (some p) = some q ∧ h ≤ q.node.height := by
  induction xs generalizing p with
  | nil => exact ⟨p,rfl,le⟩
  | cons r rs ih =>
    have next : ∀ y ∈ rs, h ≤ y.node.height := fun y hy =>
      ordered y (List.mem_cons_of_mem _ hy)
    have head := ordered r (List.mem_cons_self ..)
    rw [List.foldl_cons]
    by_cases flag : ((!r.status.indexed && (r.scripts || r.assumed)) || r.status.unchecked) = true
    · have changeHead : extend (some p) r = some ⟨r.node,r.status.unchecked⟩ := by
        exact ite_eq_left flag
      rw [changeHead]
      exact ih _ head next
    · have keepHead : extend (some p) r = some p := by
        exact ite_eq_right flag
      rw [keepHead]
      exact ih _ le next

/-- Ancestor arrays are observed in this epoch. The prefix comparison
is necessary here because the imported Node type admits arbitrary arrays. -/
theorem covered_pending (tip f idx : Node) (prev : Option Pending)
    (scripts assumed carrier : Bool) (xs : List Row)
    (ordered : ∀ r ∈ xs, idx.height ≤ r.node.height)
    (resolved : uncovered tip
      (xs.foldl extend (updateLast true scripts assumed idx ⟨true,carrier,true⟩ prev))
      (some f) = false)
    (active : onBranch tip idx = true)
    (size : f.ancestors.length = f.height + 1)
    (common : f.ancestors = tip.ancestors.take (f.height+1)) :
    idx.height ≤ f.height ∧ onBranch tip f = true ∧ onBranch f idx = true := by
  have head : updateLast true scripts assumed idx ⟨true,carrier,true⟩ prev =
      some ⟨idx,true⟩ := by simp [updateLast]
  obtain ⟨q,last,le⟩ := later_pending idx.height xs ⟨idx,true⟩ (Nat.le_refl _) ordered
  rw [head,last] at resolved
  have links : onBranch tip f = true ∧ onBranch f q.node = true := by
    cases a : onBranch tip f <;> cases b : onBranch f q.node <;>
      simp [uncovered,a,b] at resolved ⊢
  have hit := of_decide_eq_true (show decide
      (f.ancestors[q.node.height]? = some q.node.id) = true from links.2)
  have len : q.node.height < f.ancestors.length := by
    by_contra beyond
    rw [List.getElem?_eq_none (Nat.le_of_not_gt beyond)] at hit
    cases hit
  have lt : idx.height < f.height + 1 := by omega
  refine ⟨by omega,links.1,?_⟩
  unfold onBranch at active ⊢
  rw [common,List.getElem?_take_of_lt lt]
  exact active

/-! ## Current branch and finality observations

llmq/quorums_chainlocks.cpp 22598–22632. Model the payload of finality-v1
after parsing (NEVM height, SYS hash). The sender ignores the response.
The witness for a durable receiver readback is a DIFFERENT input. No
unresolved-history or IBD test is inserted into MaybePublishNEVMFinality.
-/

structure Notice where
  connected : Bool
  enforced : Bool
  store : Bool
  participation : Bool
  interrupt : Bool
  startupPair : Bool
  payloadRepair : Bool
  obligation : Bool
  pendingPQ : Bool
  first : Nat
  best : Option (Nat × Block)
  lookup : Block → Option Nat
  target : Node
  hash : Block
  tip : Node
  word : Node → Nat

def publishable (p : Notice) : Prop :=
  p.connected = true ∧ p.enforced = true ∧ p.store = true ∧ p.participation = true ∧
  p.interrupt = false ∧ p.startupPair = false ∧ p.payloadRepair = false ∧
  p.obligation = false ∧ p.pendingPQ = false ∧
  p.best = some (p.target.height,p.hash) ∧ p.lookup p.hash = some p.target.id ∧
  p.first ≤ p.target.height ∧ failed (p.word p.target) = false ∧
  5 ≤ (7 &&& p.word p.target) ∧ (p.word p.target).testBit 8 = false ∧
  onBranch p.tip p.target = true

instance decPublishable (p : Notice) : Decidable (publishable p) := by
  unfold publishable
  infer_instance

def payload (p : Notice) : Nat × Block := (p.target.height - p.first + 1,p.hash)

def finalityCommand (p : Notice) : Option (Nat × Block) :=
  if publishable p then some (payload p) else none

structure Epoch where
  notice : Notice
  postIBD : Bool
  received : Option (Nat × Block)
  pairs : Nat → Option (Block × Block)

/-- Additional audit. Compare the active prefix in the same cs_main
snapshot, and the independently read finalized pair after delivery.
The meaning and provenance of that readback remain external. -/
def confirmed (u : Epoch) : Prop :=
  u.postIBD = true ∧ finalityCommand u.notice = some (payload u.notice) ∧
  u.received = some (payload u.notice) ∧
  u.notice.target.ancestors =
    u.notice.tip.ancestors.take (u.notice.target.height + 1)

instance decConfirmed (u : Epoch) : Decidable (confirmed u) := by
  unfold confirmed
  infer_instance

theorem confirmation (u : Epoch) (h : confirmed u) :
    publishable u.notice ∧ u.postIBD = true ∧ u.received = some (payload u.notice) := by
  obtain ⟨done,cmd,got,_⟩ := h
  by_cases ok : publishable u.notice
  · exact ⟨ok,done,got⟩
  · simp [finalityCommand,ok] at cmd

theorem no_readback (u : Epoch) (noneSeen : u.received = none) : ¬confirmed u := by
  intro ok
  cases noneSeen.symm.trans ok.2.2.1

structure Archive where
  v : Visit
  initial : Store
  events : List IndexEvent
  current : Store

/-- The Visit supplies the current index node and ordered projection.
Its current sidecars need not be the ones used at the originating call.
A post-download snapshot can include carriers connected during IBD.
The index word need not have HAVE_DATA or HAVE_UNDO set. -/
def aligned (u : Epoch) (db : Index) (h : Nat) (a : Archive) : Prop :=
  0 < h ∧ u.notice.first + h = a.v.e.index.height + 1 ∧
  h ≤ (payload u.notice).1 ∧
  u.pairs h = some (a.v.hash,db.canonical h) ∧
  u.notice.lookup a.v.hash = some a.v.e.index.id ∧
  onBranch u.notice.tip a.v.e.index = true ∧
  u.notice.word a.v.e.index = a.current.mem ∧ usableIndex a.current.mem = true ∧
  a.v.e.status = statusBits a.current.mem ∧
  a.v.e.status.indexed = true ∧ a.v.e.status.carrier = true ∧
  replay a.v.key a.initial a.events = some a.current ∧
  (a.v.e.status.unchecked = false → clean a.initial = true)

instance decAligned (u : Epoch) (db : Index) (h : Nat) (a : Archive) :
    Decidable (aligned u db h a) := by
  unfold aligned
  infer_instance

/-- Every ordinal, including all duplicate tags, gets the same branch
comparison. An unchecked entry is justified only as prefix coverage.
A checked entry also supplies an actual recorded full native check. -/
def Account (u : Epoch) (db : Index) (h : Nat) (a : Archive) : Prop :=
  u.pairs h = some (a.v.hash,db.canonical h) ∧
  u.notice.lookup a.v.hash = some a.v.e.index.id ∧
  u.notice.first + h = a.v.e.index.height + 1 ∧
  onBranch u.notice.tip a.v.e.index = true ∧
  a.v.e.index.height ≤ u.notice.target.height ∧
  u.notice.target.ancestors[a.v.e.index.height]? = some a.v.e.index.id ∧
  usableIndex a.current.mem = true ∧
  ∀ i x, AtSlot a.v i x →
    (a.v.e.status.unchecked = false ∧ Earlier a.v a.events i x) ∨
    (a.v.e.status.unchecked = true ∧ a.v.e.status.indexed = true ∧ a.v.e.status.carrier = true)

theorem account {u : Epoch} {db : Index} {h : Nat} {a : Archive}
    (ack : confirmed u) (ok : aligned u db h a) : Account u db h a := by
  obtain ⟨_,offset,within,pair,lookup,active,_,good,status,idx,car,run,seed⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,start,_,_,_,_⟩ := (confirmation u ack).1
  change h ≤ u.notice.target.height - u.notice.first + 1 at within
  have le : a.v.e.index.height ≤ u.notice.target.height := by omega
  refine ⟨pair,lookup,offset,active,le,?_,good,?_⟩
  · rw [ack.2.2.2,List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
    exact of_decide_eq_true active
  · intro i x occ
    cases unchecked : a.v.e.status.unchecked with
    | true => exact .inr ⟨rfl,idx,car⟩
    | false =>
      have pre : prior (statusBits a.current.mem) = true := by
        rw [← status]
        simp [prior,idx,car,unchecked]
      exact .inl ⟨rfl,earlier_of_prior run (seed unchecked) pre occ⟩

theorem detached {u : Epoch} {db : Index} {h : Nat} {a : Archive}
    (lost : onBranch u.notice.tip a.v.e.index = false) : ¬aligned u db h a := by
  intro ok
  cases lost.symm.trans ok.2.2.2.2.2.1

/-! ## Two independent index reads

A positive head read uses a single-key live-count reconciliation. Older
reads already check the actual journal row. Search only the 50001-height
window. For the audit, retain a matching archive at every publication of
this key in the retained window. The journal is a key list, not a source
of ordinal or proof bytes. Those are recovered from the Core list.
-/

def reconcile (db : Index) (v : View) (q : Hash) : Bool :=
  if v.height = db.head then decide
    (db.live (typed q) = V33.NativeRoute.History.total db.journal db.head (typed q))
  else true

theorem journal_of_read {db : Index} {v : View} {q : Hash}
    (hit : V33.NativeRoute.readAt db v (typed q) = some true)
    (count : reconcile db v q = true) :
    ∃ h, h ≤ v.height ∧ v.height - h < 50001 ∧ typed q ∈ db.journal h := by
  by_cases head : v.height = db.head
  · have avail := V33.NativeRoute.History.available_of_hit hit
    rw [V33.NativeRoute.readAt,ite_eq_right (not_not.mpr avail),ite_eq_left head] at hit
    have pos : 0 < db.live (typed q) := of_decide_eq_true (Option.some.inj hit)
    rw [reconcile,ite_eq_left head] at count
    have eq := of_decide_eq_true count
    rw [eq] at pos
    obtain ⟨h,lo,hi,mem⟩ := V33.NativeRoute.History.tally_pos.mp pos
    have upper : h ≤ db.head := Nat.le_of_lt_succ hi
    rw [head]
    exact ⟨h,upper,((V33.NativeRoute.window _ _).mp ⟨lo,upper⟩).2,mem⟩
  · exact (V33.NativeRoute.positive (fun he => (head he).elim) hit).2

def seenTag (v : Visit) (tag : Buf) : Bool :=
  v.key.slots.any fun s =>
    match s with
    | none => false
    | some p => decide (p.2 = tag)

theorem tag_occurrence {v : Visit} {tag : Buf} (h : seenTag v tag = true) :
    ∃ i x, AtSlot v i x ∧ x.tag = tag := by
  obtain ⟨s,mem,found⟩ := List.any_eq_true.mp h
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  cases s with
  | none => cases found
  | some p =>
    have eq : p.2 = tag := of_decide_eq_true found
    obtain ⟨x,atI,_,same⟩ := key_at (v := v) (id := p.1) (tag := p.2) get
    exact ⟨i,x,atI,same.trans eq⟩

abbrev Book := Nat → Option Archive

def rowTest (u : Epoch) (db : Index) (book : Book) (q : Hash) (h : Nat) : Bool :=
  if typed q ∈ db.journal h then
    match book h with
    | none => false
    | some a => decide (aligned u db h a) && seenTag a.v (typed q)
  else true

def audit (u : Epoch) (db : Index) (v : View) (book : Book) (q : Hash) : Bool :=
  reconcile db v q &&
    (List.range (min (v.height+1) 50001)).all (fun d => rowTest u db book q (v.height-d))

def OnRecord (u : Epoch) (db : Index) (v : View) (book : Book) (q : Hash) : Prop :=
  ∃ h a i x, h ≤ v.height ∧ v.height - h < 50001 ∧ typed q ∈ db.journal h ∧
    book h = some a ∧ AtSlot a.v i x ∧ x.tag = typed q ∧ Account u db h a

theorem from_index {u : Epoch} {db : Index} {v : View} {q : Hash} {book : Book}
    (ack : confirmed u) (hit : V33.NativeRoute.readAt db v (typed q) = some true)
    (test : audit u db v book q = true) : OnRecord u db v book q := by
  obtain ⟨count,all⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨h,upper,age,mem⟩ := journal_of_read hit count
  have offset : v.height-h ∈ List.range (min (v.height+1) 50001) :=
    List.mem_range.mpr (by omega)
  have one : rowTest u db book q (v.height-(v.height-h)) = true :=
    List.all_eq_true.mp all _ offset
  rw [show v.height-(v.height-h) = h by omega,rowTest,ite_eq_left mem] at one
  cases row : book h with
  | none => rw [row] at one; cases one
  | some a =>
    rw [row] at one
    have both : decide (aligned u db h a) = true ∧ seenTag a.v (typed q) = true :=
      Bool.and_eq_true_iff.mp one
    obtain ⟨i,x,occ,tag⟩ := tag_occurrence both.2
    exact ⟨h,a,i,x,upper,age,mem,row,occ,tag,account ack (of_decide_eq_true both.1)⟩

/-- Independent reads of the same batch identity. This test does not
change settles or any pricing event. Failed tests mean insufficient
evidence for this attribution. All original attempts remain in scope. -/
structure Query where
  provider : Provider
  deployment : Deployment
  db : Index
  ctx : V33.NativeRoute.Context
  mode : ReleaseFailureSource.RequestMode
  published : Bool
  turn : ReleaseFailureSource.Turn
  removed : Bool
  sent : Bool

variable {U : Type}

def certificate (b : Bound U) (q : Query) (u : Epoch) (providerLog executionLog : Book) : Bool :=
  let key := receiptId (selection b).batch
  ReleaseFailureSource.settles b q.provider q.deployment q.db q.ctx q.mode q.published
    q.turn q.removed q.sent &&
  (decide (confirmed u) &&
    (audit u q.db (V33.NativeRoute.selected q.ctx) providerLog key &&
      audit u (selection b).db (V33.NativeRoute.prior (selection b).ctx) executionLog key))

/-- A sufficient audit, conditional on the observation boundary described
below. The two carriers can have different heights and ordinals. No
presumed equality of snapshots or finality of the transaction itself. -/
theorem settlement_sources (b : Bound U) (q : Query) (u : Epoch) (p e : Book)
    (pass : certificate b q u p e = true) :
    publishable u.notice ∧ u.postIBD = true ∧ u.received = some (payload u.notice) ∧
    receiptId (selection b).batch ≠ V33.NativeRoute.zero ∧
    OnRecord u q.db (V33.NativeRoute.selected q.ctx) p (receiptId (selection b).batch) ∧
    OnRecord u (selection b).db (V33.NativeRoute.prior (selection b).ctx) e
      (receiptId (selection b).batch) := by
  unfold certificate at pass
  obtain ⟨settled,more⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨ack,logs⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨providerAudit,parentAudit⟩ := Bool.and_eq_true_iff.mp logs
  have observed : confirmed u := of_decide_eq_true ack
  obtain ⟨issued,done,received⟩ := confirmation u observed
  have both := (ReleaseFailureSource.settles_iff b q.provider q.deployment q.db q.ctx
    q.mode q.published q.turn q.removed q.sent).mp settled
  have parent := (ReleaseDebits.registered_iff (selection b)).mp both.2.2.2
  exact ⟨issued,done,received,both.1.1.2.2.1,
    from_index observed both.1.1.2.2.2.2 providerAudit,
    from_index observed parent.2.2 parentAudit⟩

/-!
Scope of the result.

* Observe complete, correctly ordered calls and masks for the same block
  with real queue, FFI, timestamp and lock snapshots. The projection of
  process and its checked relation is inherited from CoreOmission/CoreResult.
  The 32-bit words, stable header identifiers, merkle/transaction binding,
  lookup identity, database codec, dirty set and durable write outcomes
  must correspond to this execution. A missing or untrusted initial stamp
  cannot be promoted to a recorded check. On failure retain the whole log.
* winnerResult takes the actual fork walks and readbacks. A successful
  winner scan does not write the historical verdict. ConnectBlock can
  write one before ConnectTip's fallible staging, flush and SetTip
  (validation.cpp 8534–8616). Neither a persisted bit nor a key in
  services/nevmconsensus.cpp 87–199 establishes current byte availability.
* confirmed requires the real best record and a separately authenticated
  receiver observation. Supply common-epoch header arrays, pair mapping
  and canonical journal snapshots, with branch continuity through use.
  The external store, signature validation, restart and engine transport
  are not implemented by this model. No claim about final inclusion of
  the forwarding transaction follows from the two successful reads.
* No pricing or population change, no recovery of missing proof bytes,
  and no transfer of the historical receipt to a release identity.
-/

#print axioms slot
#print axioms Key
#print axioms Visit
#print axioms Visit.key
#print axioms AtSlot
#print axioms Verified
#print axioms Full
#print axioms at_key
#print axioms key_at
#print axioms full_occurrence
#print axioms transport_occurrence
#print axioms overwrite
#print axioms overwrite_bits
#print axioms Edit
#print axioms edit
#print axioms edit_bits
#print axioms failed
#print axioms usableIndex
#print axioms invalidation_keeps_history
#print axioms prune_loses_body
#print axioms mayInvalidate
#print axioms protected_ancestor
#print axioms Request
#print axioms RepairView
#print axioms activeAt
#print axioms eligible
#print axioms pending
#print axioms named_inactive
#print axioms Call
#print axioms route
#print axioms put
#print axioms pending_repair_no_write
#print axioms afterResponse
#print axioms response_reset
#print axioms active_repair_checked
#print axioms connect_origin
#print axioms put_origin
#print axioms splice
#print axioms splice_stops
#print axioms Batch
#print axioms publishes
#print axioms syncNeeded
#print axioms commits
#print axioms sync_before_index
#print axioms Image
#print axioms Store
#print axioms flush
#print axioms retry_save
#print axioms flushed
#print axioms IndexEvent
#print axioms sameWord
#print axioms consistent
#print axioms advance
#print axioms replay
#print axioms marked
#print axioms Origin
#print axioms saved_mark
#print axioms step_back
#print axioms provenance
#print axioms clean
#print axioms clean_excludes
#print axioms lost_on_restart
#print axioms mask_controls
#print axioms carrierHead
#print axioms unknown_summary
#print axioms Race
#print axioms Race.start
#print axioms Race.cutoff
#print axioms Race.first
#print axioms Race.visit
#print axioms recentWalk
#print axioms checks
#print axioms Outcome
#print axioms ask
#print axioms ready
#print axioms sweep
#print axioms preflight
#print axioms fast
#print axioms winnerResult
#print axioms nextRequest
#print axioms fast_no_retry
#print axioms undo_stop
#print axioms no_body
#print axioms pruned_request
#print axioms ready_full
#print axioms sweep_all
#print axioms winner_occurrence
#print axioms Gate
#print axioms beforeDisconnect
#print axioms blocked_winner
#print axioms refresh
#print axioms keep_request
#print axioms first_retry
#print axioms Earlier
#print axioms earlier_of_prior
#print axioms disk_step
#print axioms disk_origin
#print axioms durable_occurrence
#print axioms PrefixAt
#print axioms post_download
#print axioms Row
#print axioms extend
#print axioms later_pending
#print axioms covered_pending
#print axioms Notice
#print axioms publishable
#print axioms decPublishable
#print axioms payload
#print axioms finalityCommand
#print axioms Epoch
#print axioms confirmed
#print axioms decConfirmed
#print axioms confirmation
#print axioms no_readback
#print axioms Archive
#print axioms aligned
#print axioms decAligned
#print axioms Account
#print axioms account
#print axioms detached
#print axioms reconcile
#print axioms journal_of_read
#print axioms seenTag
#print axioms tag_occurrence
#print axioms Book
#print axioms rowTest
#print axioms audit
#print axioms OnRecord
#print axioms from_index
#print axioms Query
#print axioms certificate
#print axioms settlement_sources

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CorePersist
