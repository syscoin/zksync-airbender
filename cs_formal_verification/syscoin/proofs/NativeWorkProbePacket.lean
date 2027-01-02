import NativeWorkReadCheck
import NativeWorkIndex
import NativeWorkExecutionBridge

/-!
SYSCOIN. Full-round CPU lookup and memory probe packets, scoped to one
launch. Each packet is exactly five little-endian u32s. There is no
sentinel, padding, worker ordinal, launch id or discard bit on the wire.

Use checkAt with an independently supplied (worker, local ordinal) at an
arbitrary packet boundary. For a complete prefix per worker, audit uses
FIFO *within each worker* and allows any interleaving between workers.
It checks the externally claimed prefix lengths, including losing work.
The order of the wire, the actual call chronology and the counting order
of NativeWorkSchedule.candidates may differ. Capture, provenance and
chronology still need Rust evidence. No distributional premise is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ProbePacket
open HashRead NativeWorkSchedule
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes bytes_words)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

structure Packet where
  worker : Word
  lo : Word
  hi : Word
  raw : Word
  passed : Bool
  deriving DecidableEq, Repr

def Packet.words (p : Packet) : Words :=
  [p.worker,p.lo,p.hi,p.raw,if p.passed then 1 else 0]

def Packet.bytes (p : Packet) := bytesOf p.words

def unpack : Words → Option Packet
  | [w,lo,hi,raw,flag] =>
    if flag = 0 then some ⟨w,lo,hi,raw,false⟩
    else if flag = 1 then some ⟨w,lo,hi,raw,true⟩
    else none
  | _ => none

theorem unpack_iff (ws : Words) (p : Packet) : unpack ws = some p ↔ ws = p.words := by
  constructor
  · intro ok
    unfold unpack at ok
    split at ok
    · split at ok
      · rename_i zero
        cases Option.some.inj ok
        rw [zero]; rfl
      split at ok
      · rename_i one
        cases Option.some.inj ok
        rw [one]; rfl
      contradiction
    contradiction
  · rintro rfl
    cases p with
    | mk w lo hi raw flag => cases flag <;> rfl

def decode (bs : List Byte) := (wordsOf bs).bind unpack

theorem decode_iff (bs : List Byte) (p : Packet) : decode bs = some p ↔ bs = p.bytes := by
  rw [decode,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ws,le,ok⟩
    rw [(unpack_iff ws p).mp ok] at le
    exact (bytes_words le).symm
  · rintro rfl
    exact ⟨p.words,words_bytes _,(unpack_iff _ _).mpr rfl⟩

theorem packet_size (p : Packet) : p.words.length = 5 ∧ p.bytes.length = 20 := ⟨rfl,rfl⟩

def wire (ps : List Packet) := ps.flatMap Packet.bytes

theorem wire_size (ps : List Packet) : (wire ps).length = 20 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.bytes ++ wire ps).length = _
    rw [List.length_append,(packet_size p).2,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- A parser step consumes one entire packet and leaves the exact suffix. -/
def pop (bs : List Byte) : Option (Packet × List Byte) :=
  (decode (bs.take 20)).map fun p => (p,bs.drop 20)

theorem pop_iff (bs : List Byte) (p : Packet) (rest : List Byte) :
    pop bs = some (p,rest) ↔ bs = p.bytes ++ rest := by
  simp only [pop,Option.map_eq_some_iff,Prod.mk.injEq,decode_iff]
  constructor
  · rintro ⟨_,head,rfl,rfl⟩
    rw [← head,List.take_append_drop]
  · rintro rfl
    exact ⟨p,List.take_left' (packet_size p).2,rfl,List.drop_left' (packet_size p).2⟩

/-- cores is the configured CPU width. The serial path has one effective
worker even on a multi-core machine. The seed and bit width are reported
by the caller, independently of the source preimage. -/
structure Launch where
  src : Source
  seed : Block
  bits : Nat
  cores : Nat

def Launch.workers (l : Launch) := if l.bits ≤ 16 then 1 else l.cores

/-- The serial Rust range includes a partial last block. Only the
parallel loop truncates the number of rounds to whole blocks. -/
def Launch.capacity (l : Launch) :=
  if l.bits ≤ 16 then limit else rounds l.workers * 65536

structure Launch.Valid (l : Launch) : Prop where
  cores : 0 < l.cores ∧ l.cores ≤ WorkStops.CPU.workers
  width : l.bits = l.src.width
  bits : l.bits ≤ 32
  seed : l.seed = l.src.seed.get

/-- Do this once outside the packet loop. -/
def header (l : Launch) : Bool :=
  decide (0 < l.cores ∧ l.cores ≤ WorkStops.CPU.workers) &&
  decide (l.bits = l.src.width) && decide (l.bits ≤ 32) &&
  ReadCheck.block l.seed l.src.seed.get

theorem header_iff (l : Launch) : header l = true ↔ l.Valid := by
  simp only [header,ReadCheck.block,Bool.and_eq_true,decide_eq_true_eq,List.ofFn_inj]
  exact ⟨fun ⟨⟨⟨c,w⟩,b⟩,s⟩ => ⟨c,w,b,s⟩,fun v => ⟨⟨⟨v.cores,v.width⟩,v.bits⟩,v.seed⟩⟩

def Packet.index (p : Packet) := p.worker.toNat
def Packet.value (p : Packet) := Statement.packedNonce p.lo p.hi

def Packet.args (p : Packet) (l : Launch) : Args :=
  ⟨l.src,l.seed,UInt64.ofNatLT p.value (Statement.limbs p.lo p.hi).1,p.lo,p.hi,l.bits⟩

theorem reassemble (p : Packet) (l : Launch) :
    (p.args l).nonce.toNat = p.lo.toNat + p.hi.toNat * 2^32 ∧
    (p.args l).nonce.toFin = Statement.nonce p.lo p.hi := ⟨rfl,rfl⟩

theorem valid_args {l : Launch} (h : l.Valid) (p : Packet) : (p.args l).Valid :=
  ⟨h.seed,(Statement.limbs p.lo p.hi).2.1.symm,(Statement.limbs p.lo p.hi).2.2.symm,h.width⟩

/-- w and i are zero-based. i is this worker's local index, never the
position in the global file. A correctly reported failure is valid. -/
structure Verified (l : Launch) (w i : Nat) (p : Packet) : Prop where
  worker : p.index = w
  bound : w < l.workers
  ordinal : i < l.capacity
  scheduled : (p.args l).nonce.toNat = nonce l.workers w i
  args : (p.args l).Valid
  probe : Reading.Checked (p.args l) (.probe p.raw p.passed)

/-- Hash only the eight reported seed words and this pair of limbs. -/
def check (l : Launch) (w i : Nat) (p : Packet) : Bool :=
  decide (p.index = w) && decide (w < l.workers) && decide (i < l.capacity) &&
  decide (p.value = nonce l.workers w i) &&
  ReadCheck.reading (p.args l) (.probe p.raw p.passed)

theorem check_iff {l : Launch} (h : l.Valid) (w i : Nat) (p : Packet) :
    check l w i p = true ↔ Verified l w i p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,ReadCheck.reading_iff]
  exact ⟨fun ⟨⟨⟨⟨e,b⟩,o⟩,n⟩,r⟩ => ⟨e,b,o,n,valid_args h p,r⟩,
    fun v => ⟨⟨⟨⟨v.worker,v.bound⟩,v.ordinal⟩,v.scheduled⟩,v.probe⟩⟩

/-- A reusable handle for individually delivered packets. Holding this
value avoids rehashing the launch preimage across calls to Prepared.read.
It stores the reported seed, source, width and core count together. -/
structure Prepared where
  launch : Launch
  valid : launch.Valid

def prepare (l : Launch) : Option Prepared :=
  if h : header l then some ⟨l,(header_iff l).mp h⟩ else none

theorem prepare_iff (l : Launch) (r : Prepared) :
    prepare l = some r ↔ r.launch = l := by
  cases r with
  | mk a h =>
    change _ ↔ a = l
    constructor
    · intro ok
      unfold prepare at ok
      split at ok
      · exact (congrArg Prepared.launch (Option.some.inj ok)).symm
      contradiction
    · rintro rfl
      rw [prepare,dite_eq_left ((header_iff a).mpr h)]

def Prepared.read (r : Prepared) (w i : Nat) (bs : List Byte) : Option Packet :=
  (decode bs).filter (check r.launch w i)

theorem Prepared.read_iff (r : Prepared) (w i : Nat) (bs : List Byte) (p : Packet) :
    r.read w i bs = some p ↔ bs = p.bytes ∧ Verified r.launch w i p := by
  rw [Prepared.read,Option.filter_eq_some_iff,decode_iff,check_iff r.valid]

/-- Convenience wrapper for just one packet at an external position. -/
def checkAt (l : Launch) (w i : Nat) (bs : List Byte) : Option Packet :=
  (prepare l).bind fun r => r.read w i bs

theorem checkAt_iff (l : Launch) (w i : Nat) (bs : List Byte) (p : Packet) :
    checkAt l w i bs = some p ↔ l.Valid ∧ bs = p.bytes ∧ Verified l w i p := by
  simp only [checkAt,Option.bind_eq_some_iff,prepare_iff,Prepared.read_iff]
  constructor
  · rintro ⟨r,rfl,data,v⟩
    exact ⟨r.valid,data,v⟩
  · rintro ⟨h,data,v⟩
    exact ⟨⟨l,h⟩,rfl,data,v⟩

variable {l : Launch} {w i : Nat} {p : Packet}

theorem Verified.position (v : Verified l w i p) :
    owner l.workers p.value = w ∧ offset l.workers p.value = i := by
  obtain ⟨hw,eq⟩ := reconstruct (Nat.zero_lt_of_lt v.bound) p.value
  exact nonce_injective hw v.bound (eq.trans v.scheduled)

theorem Verified.below_limit (v : Verified l w i p) : p.value < limit := by
  have small := v.ordinal
  have hw := v.bound
  by_cases serial : l.bits ≤ 16
  · have one : l.workers = 1 := ite_eq_left serial
    rw [one] at hw
    rw [Launch.capacity,ite_eq_left serial] at small
    rw [show p.value = nonce l.workers w i from v.scheduled,one,show w = 0 by omega,
      nonce,Nat.mul_one,Nat.zero_add]
    omega
  · rw [Launch.capacity,ite_eq_right serial] at small
    rw [show p.value = nonce l.workers w i from v.scheduled]
    exact nonce_bound hw small

theorem Verified.native (v : Verified l w i p) :
    NativeRead (p.args l).request l.src.isMemory .probe (.word p.raw.toNat) :=
  HashRead.native v.args v.probe

/-- An extractor still binds the key and slot and supplies discard
status. The probe itself carries no information about publication. -/
theorem Verified.toMatches {J K : Type} (v : Verified l w i p) (s : Scenario J K)
    (j : J) (discarded : Bool)
    (req : s.req j = (Statement.digest l.src.seed,Statement.nonce p.lo p.hi))
    (slot : (s.test j).slot = some l.src.slot) :
    Matches s ⟨j,p.args l,.probe p.raw p.passed,discarded⟩ :=
  ⟨v.args,v.probe,req.trans (encoding v.args).1.symm,slot⟩

/-- Number of earlier packets of this worker in a given prefix. -/
def ordinal (w : Nat) (pre : List Packet) :=
  pre.countP fun q => q.index == w

private def nextIndex (ns : Array Nat) (w : Nat) (pre : List Packet) : Nat :=
  ns[w]?.getD 0 + ordinal w pre

private theorem increment {ns : Array Nat} {p : Packet} {n : Nat}
    (atWorker : ns[p.index]? = some n) (w : Nat) (pre : List Packet) :
    nextIndex ns w (p :: pre) =
      nextIndex (ns.setIfInBounds p.index (n+1)) w pre := by
  have lt : p.index < ns.size := by
    by_contra bad
    rw [Array.getElem?_eq_none (by omega)] at atWorker
    contradiction
  simp only [nextIndex,ordinal,List.countP_cons,beq_iff_eq,Array.getElem?_setIfInBounds]
  by_cases eq : p.index = w
  · subst w
    rw [atWorker,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left lt]
    simp only [Option.getD_some]
    omega
  · rw [ite_eq_right eq,ite_eq_right eq,Nat.add_zero]

private theorem advance {ns : List Nat} {w n : Nat} (get : ns[w]? = some n) :
    (nonce ns.length w n :: candidates ns).Perm (candidates (ns.set w (n+1))) := by
  obtain ⟨hw,eq⟩ := List.getElem?_eq_some_iff.mp get
  have len : (ns.take w).length = w := List.length_take_of_le (by omega)
  have split : ns.take w ++ n :: ns.drop (w+1) = ns := by
    rw [← eq,← List.drop_eq_getElem_cons hw,List.take_append_drop]
  have step := WorkStops.CPU.Bridge.advance (ns.take w) (ns.drop (w+1)) n
  dsimp only at step
  rw [split,len] at step
  rw [List.set_eq_take_append_cons_drop,ite_eq_left hw]
  exact step

private theorem smaller {bs rest : List Byte} {p : Packet} (h : pop bs = some (p,rest)) :
    rest.length < bs.length := by
  rw [(pop_iff bs p rest).mp h,List.length_append,(packet_size p).2]
  omega

/-- The fixed launch header has already been checked. On a pass the
worker must have reached its reported length. A cut may have no winner.
Only the per-worker counters are updated, with no list of nonces built. -/
private def scan (l : Launch) (ends ns : Array Nat) (bs : List Byte) : Bool :=
  if bs = [] then decide (ns = ends)
  else
    match _h : pop bs with
    | none => false
    | some (p,rest) =>
      match ns[p.index]? with
      | none => false
      | some n =>
        if check l p.index n p && (!p.passed || decide (ends[p.index]? = some (n+1)))
        then scan l ends (ns.setIfInBounds p.index (n+1)) rest
        else false
termination_by bs.length
decreasing_by exact smaller _h

private structure Trace (l : Launch) (ends ns : Array Nat) (ps : List Packet) : Prop where
  counts : ∀ w, w < l.workers → ends[w]? = some (nextIndex ns w ps)
  packets : ∀ pre p post, ps = pre ++ p :: post →
    let n := nextIndex ns p.index pre
    Verified l p.index n p ∧ (p.passed = true → ends[p.index]? = some (n+1))
  order : (ps.map Packet.value ++ candidates ns.toList).Perm (candidates ends.toList)

private theorem trace_cons {ends ns : Array Nat} {ps : List Packet} {n : Nat}
    (size : ns.size = l.workers) (atWorker : ns[p.index]? = some n)
    (v : Verified l p.index n p) (exit : p.passed = true → ends[p.index]? = some (n+1))
    (tail : Trace l ends (ns.setIfInBounds p.index (n+1)) ps) :
    Trace l ends ns (p :: ps) := by
  constructor
  · intro w hw
    rw [increment atWorker]
    exact tail.counts w hw
  · rintro (_|⟨q,pre⟩) r post eq
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      simpa only [nextIndex,ordinal,List.countP_nil,atWorker,Option.getD_some,Nat.add_zero] using
        And.intro v exit
    · obtain ⟨rfl,sub⟩ := List.cons.inj eq
      dsimp only
      rw [increment atWorker]
      exact tail.packets pre r post sub
  · have step := advance (ns := ns.toList) (w := p.index) (n := n) (by
      rw [Array.getElem?_toList,atWorker])
    rw [Array.length_toList,size,← show p.value = nonce l.workers p.index n from v.scheduled,
      ← Array.toList_setIfInBounds] at step
    rw [List.map_cons,List.cons_append]
    exact List.perm_middle.symm.trans ((step.append_left _).trans tail.order)

private theorem scan_sound (h : l.Valid) (ends ns : Array Nat) (bs : List Byte)
    (size : ns.size = l.workers) (ok : scan l ends ns bs = true) :
    ∃ ps, bs = wire ps ∧ Trace l ends ns ps := by
  rw [scan] at ok
  split at ok
  · rename_i empty
    have same := of_decide_eq_true ok
    subst ends
    refine ⟨[],empty,?_,?_,by simp⟩
    · intro w hw
      have hit := Array.getElem?_eq_getElem (xs := ns) (i := w) (by omega)
      simp only [nextIndex,ordinal,List.countP_nil,hit,Option.getD_some,Nat.add_zero]
    · simp
  · split at ok
    · contradiction
    · rename_i p rest head
      split at ok
      · contradiction
      · rename_i n read
        split at ok
        · rename_i test
          obtain ⟨checked,last⟩ := Bool.and_eq_true_iff.mp test
          have exit : p.passed = true → ends[p.index]? = some (n+1) := by
            intro pass
            simpa only [pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] using last
          obtain ⟨ps,wireEq,tail⟩ := scan_sound h ends _ rest
            (by rw [Array.size_setIfInBounds,size]) ok
          exact ⟨p :: ps,by rw [(pop_iff _ _ _).mp head,wireEq]; rfl,
            trace_cons size read ((check_iff h _ _ _).mp checked) exit tail⟩
        contradiction
termination_by bs.length
decreasing_by exact smaller (by assumption)

/-- All byte boundaries and all worker prefixes, including partial
blocks and zero counts. No worker can contribute past its first pass.
The permutation is for billing only. The per-occurrence clause is in
wire order, even for losing workers. -/
structure Checked (l : Launch) (prefixes : List Nat) (ps : List Packet) : Prop where
  launch : l.Valid
  width : prefixes.length = l.workers
  counts : ∀ w, w < l.workers → prefixes[w]? = some (ordinal w ps)
  packets : ∀ pre p post, ps = pre ++ p :: post →
    let n := ordinal p.index pre
    Verified l p.index n p ∧ (p.passed = true → prefixes[p.index]? = some (n+1))
  order : (ps.map Packet.value).Perm (candidates prefixes)

/-- Prefix lengths are external metadata, never embedded in the wire.
The equality at EOF also rules out dropping or adding a whole packet
relative to those lengths. The header is evaluated once per launch. -/
def audit (l : Launch) (prefixes : List Nat) (bs : List Byte) : Bool :=
  header l && decide (prefixes.length = l.workers) &&
    scan l prefixes.toArray (Array.replicate l.workers 0) bs

theorem audit_sound {prefixes : List Nat} {bs : List Byte}
    (ok : audit l prefixes bs = true) : ∃ ps, bs = wire ps ∧ Checked l prefixes ps := by
  simp only [audit,Bool.and_eq_true,header_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨h,len⟩,run⟩ := ok
  obtain ⟨ps,eq,t⟩ := scan_sound h _ _ _ (by rw [Array.size_replicate]) run
  have zero (w : Nat) (pre : List Packet) :
      nextIndex (Array.replicate l.workers 0) w pre = ordinal w pre := by
    rw [nextIndex,Array.getElem?_replicate]
    split <;> simp
  refine ⟨ps,eq,h,len,?_,?_,?_⟩
  · intro w hw
    simpa only [List.getElem?_toArray,zero] using t.counts w hw
  · intro pre p post same
    simpa only [List.getElem?_toArray,zero] using t.packets pre p post same
  · have empty : candidates (List.replicate l.workers 0) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [length_candidates,List.sum_replicate_nat,Nat.mul_zero]
    simpa only [Array.toList_replicate,empty,List.append_nil,List.toList_toArray] using t.order

theorem footprint {prefixes : List Nat} {bs : List Byte} (ok : audit l prefixes bs = true) :
    bs.length = 20 * prefixes.sum := by
  obtain ⟨ps,rfl,t⟩ := audit_sound ok
  have len := t.order.length_eq
  rw [List.length_map,length_candidates] at len
  rw [wire_size,len]

/-- The byte stream has at most one parse, including failed probes. -/
theorem wire_injective : Function.Injective wire := by
  intro ps qs eq
  induction ps generalizing qs with
  | nil =>
    have len := congrArg List.length eq
    rw [wire_size,wire_size,List.length_nil] at len
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons p ps ih =>
    cases qs with
    | nil =>
      have len := congrArg List.length eq
      rw [wire_size,wire_size,List.length_cons,List.length_nil] at len
      omega
    | cons q qs =>
      have hp : pop (wire (p :: ps)) = some (p,wire ps) := (pop_iff _ _ _).mpr rfl
      have hq : pop (wire (q :: qs)) = some (q,wire qs) := (pop_iff _ _ _).mpr rfl
      rw [eq,hq] at hp
      obtain ⟨rfl,tail⟩ := Prod.mk.inj (Option.some.inj hp)
      rw [ih tail.symm]

private theorem scan_complete (h : l.Valid) (ends : Array Nat) (width : ends.size = l.workers)
    (ns : Array Nat) (size : ns.size = l.workers) (ps : List Packet)
    (counts : ∀ w, w < l.workers → ends[w]? = some (nextIndex ns w ps))
    (packets : ∀ pre p post, ps = pre ++ p :: post →
      let n := nextIndex ns p.index pre
      Verified l p.index n p ∧ (p.passed = true → ends[p.index]? = some (n+1))) :
    scan l ends ns (wire ps) = true := by
  induction ps generalizing ns with
  | nil =>
    have same : ns = ends := by
      apply Array.ext_getElem?
      intro w
      by_cases hw : w < l.workers
      · have hit := Array.getElem?_eq_getElem (xs := ns) (i := w) (by omega)
        rw [counts w hw,nextIndex,hit]
        rfl
      · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
    rw [scan,ite_eq_left (by rfl),decide_eq_true_eq]
    exact same
  | cons p ps ih =>
    obtain ⟨v,exit⟩ := packets [] p ps rfl
    have hw : p.index < ns.size := by rw [size]; exact v.bound
    have hit := Array.getElem?_eq_getElem hw
    simp only [nextIndex,hit,Option.getD_some,ordinal,List.countP_nil,Nat.add_zero] at v exit
    have yes := (check_iff h _ _ _).mpr v
    have last : (!p.passed || decide (ends[p.index]? = some (ns[p.index]+1))) = true := by
      cases pass : p.passed with
      | false => rfl
      | true => simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq,exit pass]
    have more := ih (ns.setIfInBounds p.index (ns[p.index]+1))
      (by rw [Array.size_setIfInBounds,size])
      (fun w hw => by rw [← increment hit]; exact counts w hw)
      (fun pre r post eq => by
        dsimp only
        rw [← increment hit]
        exact packets (p :: pre) r post (by rw [eq]; rfl))
    have head : pop (wire (p :: ps)) = some (p,wire ps) := (pop_iff _ _ _).mpr rfl
    have ne : wire (p :: ps) ≠ [] := by
      intro eq
      have len := congrArg List.length eq
      rw [wire_size,List.length_cons,List.length_nil] at len
      omega
    rw [scan,ite_eq_right ne]
    split
    · rename_i read
      rw [head] at read
      contradiction
    · rename_i x rest read
      rw [head] at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      simp only [hit,yes,last,Bool.and_self,ite_true,more]

/-- In the reverse direction the per-worker counts, individual checks
and pass positions suffice. No candidate permutation is assumed. -/
theorem audit_complete {prefixes : List Nat} {ps : List Packet}
    (h : l.Valid) (len : prefixes.length = l.workers)
    (counts : ∀ w, w < l.workers → prefixes[w]? = some (ordinal w ps))
    (packets : ∀ pre p post, ps = pre ++ p :: post →
      let n := ordinal p.index pre
      Verified l p.index n p ∧ (p.passed = true → prefixes[p.index]? = some (n+1))) :
    audit l prefixes (wire ps) = true := by
  rw [audit,Bool.and_eq_true,Bool.and_eq_true,header_iff,decide_eq_true_eq]
  refine ⟨⟨h,len⟩,scan_complete h _ (by rw [List.size_toArray,len]) _
    (by rw [Array.size_replicate]) _ ?_ ?_⟩
  · intro w hw
    simpa only [List.getElem?_toArray,nextIndex,Array.getElem?_replicate,ite_eq_left hw,
      Option.getD_some,Nat.zero_add] using counts w hw
  · intro pre p post eq
    have hw := (packets pre p post eq).1.bound
    simpa only [List.getElem?_toArray,nextIndex,Array.getElem?_replicate,ite_eq_left hw,
      Option.getD_some,Nat.zero_add] using packets pre p post eq

theorem audit_iff (l : Launch) (prefixes : List Nat) (ps : List Packet) :
    audit l prefixes (wire ps) = true ↔ Checked l prefixes ps := by
  constructor
  · intro ok
    obtain ⟨qs,eq,t⟩ := audit_sound ok
    exact wire_injective eq ▸ t
  · exact fun t => audit_complete t.launch t.width t.counts t.packets

/-- Project a particular wire occurrence. A hit can be followed by
other workers' packets, but this worker has no more probes. -/
theorem occurrence {prefixes : List Nat} {pre post : List Packet}
    (ok : audit l prefixes (wire pre ++ p.bytes ++ wire post) = true) :
    Verified l p.index (ordinal p.index pre) p ∧
      (p.passed = true → ∀ q ∈ post, q.index ≠ p.index) := by
  have eq : wire (pre ++ p :: post) = wire pre ++ p.bytes ++ wire post := by
    rw [List.append_assoc,wire,List.flatMap_append]
    rfl
  rw [← eq,audit_iff] at ok
  obtain ⟨v,last⟩ := ok.packets pre p post rfl
  refine ⟨v,fun pass => ?_⟩
  have n := Option.some.inj ((ok.counts _ v.bound).symm.trans (last pass))
  simp only [ordinal,List.countP_append,List.countP_cons,beq_self_eq_true,ite_true] at n
  have zero : ordinal p.index post = 0 := by unfold ordinal; omega
  simpa only [ordinal,List.countP_eq_zero,beq_iff_eq] using zero

/-- The reported lengths obey the correct serial or parallel bound.
Use the counting permutation to look up a hypothetical out-of-range
ordinal, then the injectivity of the schedule to identify it. -/
theorem Checked.prefix_bound {prefixes : List Nat} {ps : List Packet}
    (t : Checked l prefixes ps) : ∀ n ∈ prefixes, n ≤ l.capacity := by
  intro n hn
  obtain ⟨w,hw,eq⟩ := List.getElem_of_mem hn
  by_contra high
  have within : l.capacity < prefixes[w] := by omega
  have hit : nonce prefixes.length w l.capacity ∈ candidates prefixes :=
    mem_candidates.mpr ⟨w,hw,l.capacity,within,rfl⟩
  obtain ⟨p,hp,same⟩ := List.mem_map.mp (t.order.mem_iff.mpr hit)
  obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp hp
  have v := (t.packets pre p post split).1
  rw [t.width] at hw same
  have equal := (nonce_injective v.bound hw (v.scheduled.symm.trans same)).2
  exact (Nat.ne_of_lt v.ordinal) equal

/-! Executable regressions against fixtures/native/erc20_320.le32 at
cf8e626. Zero-based LE32 slices as in archive_work.py. The archive
fixes the preimages and selected nonces. Python hashlib.blake2s on
the LE32 messages independently supplies the raw lanes below. The
candidate histories, core choices and interleavings are test inputs,
not recovered logs of this particular run. -/
namespace Terminal

-- Header [0,271), tops [271,273), three 128-word caps [273,657).
private def fields : Words :=
  [2508033701,608633088,652124698,1257786295,3132292868,216097712,2350953088,2673222512,
   3274982094,3941500153,2194795030,2748721105,1028475414,2100446584,1714094157,2514258094,
   908129747,1296432053,1225176816,2656851179,2255801034,3837251946,3470821819,632291205,
   2403040572,1730177851,1350539364,850096940,2041181045,1667027051,1015345958,1247285668,
   3210923909,2960503766,177231156,3575286993,3080126273,1633561660,1059140416,602682521,
   2059614421,3487558081,133231181,2612567733,3928936690,4283385821,3121846098,3074405077,
   2793978793,3439369602,3954074571,473227997,3863254016,2927941575,3027905934,524863769,
   1545865730,1334123463,432327133,1499382654,2957634339,1967496618,1111529327,2356344934,
   1985094058,354327099,470722248,266799910,554567639,3432302188,1447950497,1022360893,
   959065388,1230418997,437009589,4188413273,2471479556,2589277402,2789403845,1615926034,
   1575459548,815500819,568225494,2025411293,1554109764,148382329,3581189565,1907031772,
   792789429,3931591114,3798000401,993509406,3032818604,2418763517,196094146,1906332159,
   3942314478,642542021,3780015047,3278427341,2968215505,3805232772,2361692467,3259197386,
   229332617,2537595327,3132446486,4077150977,3021540204,1727435508,544440482,3491328136,
   1741913025,41336073,865416959,3116480634,1813619349,170566341,2431509458,3939929616,
   2285379387,1910298281,2349727289,1631098482,4224157140,805205077,3273216900,705865194,
   0,145714,93,0,145670,93,0,145674,
   93,0,145678,93,0,145682,93,0,
   145686,93,0,145690,93,0,145694,93,
   0,145698,93,0,145702,93,1182980955,145590,
   93,2436598112,145594,93,2952751351,145598,93,353640863,
   145602,93,436942117,145606,93,1465635013,145610,93,
   3543388705,145614,93,305532764,145618,93,3253406207,145622,
   93,1083612898,145626,93,976838319,145630,93,2271066236,
   145634,93,1123609159,145638,93,922716257,145642,93,
   4058224382,145646,93,3818814133,145650,93,0,145654,
   93,1,145658,93,0,145662,93,3858826051,
   145666,93,0,145706,93,0,145710,93,
   1382396,145716,93,1663451632,602001603,13390749,931708766,1117765363,
   209037408,452219544,170119301,1720298441,50180597,1084738654,60420656,797201721,
   1096644982,278865473,1791460640,1259141165,1256653953,777683529,444691433,1677514419,
   1201783729,769014332,499935283,1205487410,129506476,17152215,1235198215,1416662494,
   731409813,1542232928,1410198235,1816610372,1953902183,1999319548,167295343,1006087807,
   1894069632,712347751,1039502198,206253308,451846800,1,1,0,
   1,2508033701,608633088,652124698,1257786295,3132292868,216097712,2350953088,
   2673222512,3274982094,3941500153,2194795030,2748721105,1028475414,2100446584,1714094157,
   2514258094,908129747,1296432053,1225176816,2656851179,2255801034,3837251946,3470821819,
   632291205,2403040572,1730177851,1350539364,850096940,2041181045,1667027051,1015345958,
   1247285668,3210923909,2960503766,177231156,3575286993,3080126273,1633561660,1059140416,
   602682521,2059614421,3487558081,133231181,2612567733,3928936690,4283385821,3121846098,
   3074405077,2793978793,3439369602,3954074571,473227997,3863254016,2927941575,3027905934,
   524863769,1545865730,1334123463,432327133,1499382654,2957634339,1967496618,1111529327,
   2356344934,1985094058,354327099,470722248,266799910,554567639,3432302188,1447950497,
   1022360893,959065388,1230418997,437009589,4188413273,2471479556,2589277402,2789403845,
   1615926034,1575459548,815500819,568225494,2025411293,1554109764,148382329,3581189565,
   1907031772,792789429,3931591114,3798000401,993509406,3032818604,2418763517,196094146,
   1906332159,3942314478,642542021,3780015047,3278427341,2968215505,3805232772,2361692467,
   3259197386,229332617,2537595327,3132446486,4077150977,3021540204,1727435508,544440482,
   3491328136,1741913025,41336073,865416959,3116480634,1813619349,170566341,2431509458,
   3939929616,2285379387,1910298281,2349727289,1631098482,4224157140,805205077,3273216900,
   705865194,2571674486,2349158035,2055151916,3192804158,819636400,293296957,2507585886,
   3155480766,2025934379,3930470538,3167996459,992882154,1695740576,1514351330,1338930657,
   560077483,2806916007,3599317109,1591809987,2083088868,2695275325,1419934163,17556093,
   2392220831,3740818303,341757851,4252117185,1876141337,845073038,387555069,3104512892,
   4126298514,1645976592,2408532234,3328497020,3507554980,774547198,3671488776,3985077644,
   2913611526,241140379,2157808012,3008965166,3097801776,662365814,346889629,772610161,
   3580888004,1732597873,4281912570,493467562,1703874513,2565410315,1593650184,2381844177,
   2715607466,3357691708,2982041928,2633981074,3987304292,3324164701,199242593,4186809503,
   3098766841,3154825640,201984820,966755392,1911069764,3816435639,432393786,4255603237,
   3323846223,519535580,1629528353,1321102928,3920219338,1356756226,327427514,3594961889,
   269726932,4112472671,1773242871,2286197214,721944813,3613755603,3291657210,785150622,
   244687394,968820698,2503375142,776554960,1950980939,1923820583,2309424731,2581028218,
   2811235964,4069735601,1983147058,2494947062,3586133391,2937537177,279511098,3927249041,
   216102946,3906912468,592609436,2803376069,84859586,765843872,256454182,748302207,
   1606593314,1818326709,1843290342,1903999524,514445697,4287018221,1936603394,914565885,
   1463814195,1406424213,3555212993,3502743521,3413365774,3377157124,3509673080,3904033857,
   3626877297,1586646719,3620674576,2580090442,1681093386,4223846213,3465370773,4087038719,
   2825381848,2765873093,35565095,2833488041,1085645836,2894107878,4153748330,3214902851,
   4013643332,1867462485,1647435439,4010751981,3214830548,2713212436,2003650531,1500632314,
   2594347094,1820045036,2174753337,3821181003,3787896901,4081038554,318468691,692908845,
   510249849,3785568716,2867791494,1493053834,158577660,1029805565,2908647901,799268396,
   2883808603,1433213449,331037910,2732807004,1702581498,2804908042,1377342909,2050545798,
   3687912146,950027498,3193884304,3446540086,81565573,491684531,3904863767,3986818630,
   611076443,2663546526,1862326486,1534015728,2010607941,3007750775,1138888298,2955229104,
   3528040282,314542485,449862867,4221580918,360854884,3595801262,2122713920,1671705550,
   3662761903,3391720611,4230469525,246029529,231213802,201016618,3945649378,3588963316,
   2890652928,3932070529,39161915,2225994609,2470551094,2585609785,159261913,2945320465,
   97280568,3490977869,3498097602,2076150377,2535390107,1640928750,2084689251,2129573229,
   3926209718,358407407,1628540304,96817812,1622163195,1942203165,3126073422,1479706108,
   1529096344,1766470867,455184500,546094086,3308347991,1691837224,3653435165,1719401076,
   1513271369,3385544273,1248364956,2530611337,3710014055,4242529017,1734977826,1733778371,
   744458420,3652427912,3201785944,2394736939,830907944,2015187869,1162254751,2854926452,
   1057336973]

-- Memory delegation cap [186274,186402).
private def delegation : Words :=
  [2865859756,4083229807,2886137995,3585929308,4284592349,2004165066,4080757047,1649033324,
   90319958,1781459531,2921475247,4130967284,3096000409,3161465788,103441483,1994606733,
   2679066826,1869938173,3666232015,1368290258,213081588,2967400069,3812509689,2639843195,
   1651900410,595868542,2837833436,1180618818,3520818967,2262316782,3397904530,1975458682,
   3848637028,11782873,2246274886,1997519737,3459171108,4200251384,2557933659,681493668,
   450084354,1720358255,3810002313,196167135,4000725849,3553419576,2391524092,1496922102,
   3916714773,2001888200,1030358890,1975154440,835029659,3775157121,4188177217,1242832467,
   3939474955,2443256259,2022721427,3090923050,1846917932,1478035711,2709738469,3828073238,
   556550703,1627691950,2549515377,1210475999,1738968902,4261390730,1662814594,3019613308,
   3093217802,153567312,3856036949,3908950284,503736788,3661060741,2794980089,835968504,
   758131853,2040817137,3627160809,550126861,2981121913,1747752403,1617330366,613125132,
   2274230983,4127561989,2698583381,3771154379,3785796067,822668233,1999748298,10897779,
   3470875471,2987942583,2502129427,2629055385,2519738111,2828640068,3059128339,531131267,
   2878847654,2962681303,3897921952,533638972,4012451252,3139360787,1959275952,614704444,
   562459149,2816845656,159018099,1640333023,3494230504,154579085,826261632,3056339842,
   4143132954,3821630612,4216751120,958299008,3967708494,2173680433,2210725633,708448966]

private def segment (start len : Nat) := (fields.drop start).take len

private def lookup : Launch :=
  ⟨.lookup .unified_reduced_machine
    ⟨segment 271 2,segment 273 128,segment 401 128,segment 529 128⟩ (fields.take 271),
   ![0xd0c3afa2,0x04d538cc,0x74220c7f,0xe534fb6a,0xa5332f95,0xc3ced267,0xb6ec73d2,0xf3a7f493],
   5,3⟩

private def memory : Launch :=
  ⟨.memory (fields.take 271) 1
    ([128] ++ segment 271 2 ++ List.replicate 13 0 ++ segment 401 128) delegation,
   ![0x4e5f64c3,0xede71e1b,0x384fc689,0x8a9d8913,0x447701a0,0x7c413fa7,0x69b4376a,0x93fc6873],
   19,3⟩

-- Serial reconstruction through the selected nonce [657,659).
private def serialWords : Words :=
  [0,0,0,2181590025,0,
   0,1,0,4292140622,0,
   0,2,0,3572240306,0,
   0,3,0,1892013472,0,
   0,4,0,3374950425,0,
   0,5,0,3362222098,0,
   0,6,0,4242144972,0,
   0,7,0,1019417540,0,
   0,8,0,2559476302,0,
   0,9,0,1078236096,0,
   0,10,0,664205442,0,
   0,11,0,3943464752,0,
   0,12,0,2991928980,0,
   0,13,0,1707679477,0,
   0,14,0,2881611181,0,
   0,15,0,23029400,1]

-- Three-worker memory cut in wire order 2, 1, 0, 1, 2, 0.
private def interleaved : Words :=
  [2,131072,0,866599359,0,
   1,65536,0,3972889287,0,
   0,0,0,2678887310,0,
   1,65537,0,2281955463,0,
   2,131073,0,3493403010,0,
   0,1,0,1529549481,0]


-- Full serial prefix, a prefix of all failures, and a cut before any probe.
#guard audit lookup [16] (bytesOf serialWords)
#guard audit lookup [15] (bytesOf (serialWords.take 75))
#guard audit lookup [0] []
#guard audit memory [2,2,2] (bytesOf interleaved)
#guard audit memory [0,1,1] (bytesOf (interleaved.take 10))

-- Four complete LE words plus a truncated flag, or a trailing byte.
#guard (decode ((bytesOf serialWords).take 19)).isNone
#guard (decode ((bytesOf serialWords).take 21)).isNone
#guard (unpack [0,0,0,2181590025,2]).isNone
#guard (unpack [0,0,0,2181590025,0xffffffff]).isNone
#guard !audit lookup [16] (bytesOf (serialWords ++ [0]))
#guard !audit lookup [16] (bytesOf (serialWords.take 75))
#guard !audit lookup [16] (bytesOf (serialWords.set 3 2181590024))
#guard !audit lookup [16] (bytesOf (serialWords.set 4 1))
#guard !audit lookup [16] (bytesOf (serialWords.set 79 0))
-- Even a correct digest for nonce 16 cannot continue past the pass.
#guard !audit lookup [17] (bytesOf (serialWords ++ [0,16,0,772380870,0]))
#guard !audit { lookup with seed := memory.seed } [0] []
#guard !audit { lookup with bits := 3 } [0] []
#guard !audit memory [2,2] (bytesOf interleaved)
#guard !audit memory [2,1,3] (bytesOf interleaved)
#guard !audit memory [2,2,2] (bytesOf (interleaved.set 0 1))
#guard !audit memory [2,2,2] (bytesOf (interleaved.set 0 3))
-- Duplicated first candidate on worker 2 in place of its second.
#guard !audit memory [2,2,2] (bytesOf
  (interleaved.take 20 ++ interleaved.take 5 ++ interleaved.drop 25))

-- Selected memory nonce [end-66,end-64) on worker 2 in its second block.
-- Use independently packed bytes for all five fields, including the flag.
private def selected : List Byte :=
  [2,0,0,0, 0x12,1,5,0, 0,0,0,0, 0x43,7,0,0, 1,0,0,0]
#guard checkAt memory 2 65810 selected == some ⟨2,327954,0,1859,true⟩
#guard (checkAt memory 1 65810 selected).isNone
#guard (checkAt memory 2 327954 selected).isNone
#guard (checkAt { memory with cores := 4 } 2 65810 selected).isNone

-- A rejected candidate at 2^32 + 7. The local ordinal differs from
-- the challenge. This is a position test, with no prefix claim.
private def high : List Byte :=
  [1,0,0,0, 7,0,0,0, 1,0,0,0, 0x27,0xc2,0x88,0x59, 0,0,0,0]
#guard checkAt memory 1 1431633927 high == some ⟨1,7,1,1502134823,false⟩
#guard (checkAt memory 1 1431633927 (high.set 8 0)).isNone

-- Individual packets can arrive out of order when the local ordinals
-- are supplied independently. Both reads use a single prepared header.
#guard match prepare memory with
  | none => false
  | some r => (r.read 2 65810 selected).isSome &&
    (r.read 2 0 (bytesOf (interleaved.take 5))).isSome

-- Terminal bounds with independently computed raw words. The serial
-- search includes its last partial block. One-core parallel work does
-- not. These tests make no assertion that either search gets this far.
#guard (checkAt lookup 0 (2^64-3)
  (bytesOf [0,0xfffffffd,0xffffffff,1928858756,0])).isSome
#guard (checkAt lookup 0 (2^64-2)
  (bytesOf [0,0xfffffffe,0xffffffff,1416179789,0])).isNone
#guard (checkAt { memory with cores := 1 } 0 (2^64-65537)
  (bytesOf [0,0xfffeffff,0xffffffff,126763512,0])).isSome
#guard (checkAt { memory with cores := 1 } 0 (2^64-65536)
  (bytesOf [0,0xffff0000,0xffffffff,1178271122,0])).isNone

end Terminal

#print axioms unpack_iff
#print axioms decode_iff
#print axioms packet_size
#print axioms wire_size
#print axioms pop_iff
#print axioms header_iff
#print axioms reassemble
#print axioms valid_args
#print axioms check_iff
#print axioms prepare_iff
#print axioms Prepared.read_iff
#print axioms checkAt_iff
#print axioms Verified.position
#print axioms Verified.below_limit
#print axioms Verified.native
#print axioms Verified.toMatches
#print axioms audit_sound
#print axioms footprint
#print axioms wire_injective
#print axioms audit_complete
#print axioms audit_iff
#print axioms occurrence
#print axioms Checked.prefix_bound
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ProbePacket
