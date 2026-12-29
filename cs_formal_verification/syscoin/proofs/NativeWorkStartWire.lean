import NativeWorkObservedSequence

/-!
Completed CPU starts, from ProbeCapture::start_rows in
transcript/src/pow/audit/packets.rs. Each row has 13 little-endian u32s.
The encoder checks narrowing and requires both optional indices. The
wire inverse checks the start ordinal even when all seed limbs coincide.

The wire alone has no packet tickets, report contents, role or caller
identity. Inventory checks use absolute Capture.events indices. The
separate Observed join uses the unfiltered observation array and the
R7 consecutive-caller grammar, including verifier-only calls. Overlapping
search callers are outside that grammar. Worker overlap is supported.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.StartWire

open Observed
open Blocks.Concrete (Scenario)
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes bytes_words)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash

variable {i k : Nat} {r : StartRow} {rs : List StartRow} {ws : Words} {bs : List Byte}

/-- Exactly the completed, representable fields of one Rust start. -/
def pack (i : Nat) (r : StartRow) : Option Words := do
  let v ← r.verification
  let q ← r.report
  if i < 2^32 ∧ r.seed.length = 8 ∧ r.bits < 2^32 ∧ r.cores < 2^32 ∧
      v < 2^32 ∧ q < 2^32 then
    some (BitVec.ofNat 32 i :: (r.seed ++ [BitVec.ofNat 32 r.bits,
      BitVec.ofNat 32 r.cores, BitVec.ofNat 32 v, BitVec.ofNat 32 q]))
  else none

def unpack (i : Nat) : Words → Option StartRow
  | [] => none
  | tag :: rest =>
    match rest.drop 8 with
    | [w,n,v,q] =>
      if tag.toNat = i then
        some ⟨rest.take 8,w.toNat,n.toNat,some v.toNat,some q.toNat⟩
      else none
    | _ => none

theorem pack_iff : pack i r = some ws ↔
    ∃ v q, r.verification = some v ∧ r.report = some q ∧
      i < 2^32 ∧ r.seed.length = 8 ∧ r.bits < 2^32 ∧ r.cores < 2^32 ∧
      v < 2^32 ∧ q < 2^32 ∧
      ws = BitVec.ofNat 32 i :: (r.seed ++ [BitVec.ofNat 32 r.bits,
        BitVec.ofNat 32 r.cores, BitVec.ofNat 32 v, BitVec.ofNat 32 q]) := by
  simp only [pack,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v,h,q,h',ok⟩
    split at ok
    · next fit => exact ⟨v,q,h,h',fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fit.2.2.2.2.1,
        fit.2.2.2.2.2,(Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨v,q,h,h',a,b,c,d,f,g,rfl⟩
    exact ⟨v,h,q,h',ite_eq_left ⟨a,b,c,d,f,g⟩⟩

theorem pack_length (ok : pack i r = some ws) : ws.length = 13 := by
  obtain ⟨_,_,_,_,_,len,_,_,_,_,rfl⟩ := pack_iff.mp ok
  simp [len]

theorem unpack_iff : unpack i ws = some r ↔ pack i r = some ws := by
  rw [pack_iff]
  constructor
  · cases ws with
    | nil => intro h; contradiction
    | cons tag rest =>
      intro ok
      rw [unpack] at ok
      split at ok
      · next w n v q eq =>
        split at ok
        · next h =>
          subst i
          cases Option.some.inj ok
          have len := congrArg List.length eq
          simp only [List.length_drop,List.length_cons,List.length_nil] at len
          refine ⟨v.toNat,q.toNat,rfl,rfl,tag.isLt,?_,w.isLt,n.isLt,v.isLt,q.isLt,?_⟩
          · simp only [List.length_take]
            omega
          · simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,← eq,List.take_append_drop]
        · contradiction
      · contradiction
  · rintro ⟨v,q,h,h',a,b,c,d,f,g,rfl⟩
    rw [unpack,List.drop_left' b]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,ite_true,List.take_left' b,
      Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
      ← h,← h']


def packAll : Nat → List StartRow → Option Words
  | _, [] => some []
  | i, r :: tail => do
    let x ← pack i r
    let y ← packAll (i+1) tail
    some (x ++ y)

/-- Demand exactly n complete rows and consume the entire remainder. -/
def parse : Nat → Nat → Words → Option (List StartRow)
  | 0, _, ws => if ws = [] then some [] else none
  | n+1, i, ws => do
    let head ← unpack i (ws.take 13)
    let tail ← parse n (i+1) (ws.drop 13)
    some (head :: tail)

private theorem pack_cons {tail : List StartRow} :
    packAll i (r :: tail) = some ws ↔
    ∃ x y, pack i r = some x ∧ packAll (i+1) tail = some y ∧ ws = x ++ y := by
  simp only [packAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
  constructor
  · rintro ⟨x,h,y,g,h'⟩; exact ⟨x,y,h,g,h'.symm⟩
  · rintro ⟨x,y,h,g,h'⟩; exact ⟨x,h,y,g,h'.symm⟩

theorem packed_length (ok : packAll i rs = some ws) : ws.length = rs.length * 13 := by
  induction rs generalizing i ws with
  | nil => cases Option.some.inj ok; rfl
  | cons _ _ ih =>
    obtain ⟨x,y,h,g,rfl⟩ := pack_cons.mp ok
    rw [List.length_append,pack_length h,ih g,List.length_cons]
    omega

theorem parse_iff {n : Nat} :
    parse n i ws = some rs ↔ packAll i rs = some ws ∧ rs.length = n := by
  induction n generalizing i ws rs with
  | zero =>
    cases rs <;> cases ws <;> simp [parse,packAll]
  | succ n ih =>
    simp only [parse,Option.bind_eq_bind,Option.bind_eq_some_iff,unpack_iff,
      ih,Option.some.injEq]
    constructor
    · rintro ⟨head,h,tail,⟨g,len⟩,rfl⟩
      exact ⟨pack_cons.mpr ⟨_,_,h,g,(List.take_append_drop 13 ws).symm⟩,by simp [len]⟩
    · rintro ⟨ok,len⟩
      cases rs with
      | nil => contradiction
      | cons head tail =>
        obtain ⟨x,y,h,g,rfl⟩ := pack_cons.mp ok
        rw [List.take_left' (pack_length h),List.drop_left' (pack_length h)]
        exact ⟨head,h,tail,⟨g,Nat.succ.inj len⟩,rfl⟩

def encode (rs : List StartRow) := (packAll 0 rs).map bytesOf

def decode (bs : List Byte) : Option (List StartRow) := do
  let ws ← wordsOf bs
  parse (ws.length / 13) 0 ws

/-- Two-sided byte-level inverse. No padding, inferred event IDs or modular
truncation can be introduced in a successful round trip. -/
theorem decode_iff : decode bs = some rs ↔ encode rs = some bs := by
  simp only [decode,encode,Option.bind_eq_bind,Option.bind_eq_some_iff,parse_iff,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨ws,w,h,_⟩; exact ⟨ws,h,bytes_words w⟩
  · rintro ⟨ws,h,rfl⟩
    exact ⟨ws,words_bytes ws,h,by rw [packed_length h,Nat.mul_div_cancel _ (by decide)]⟩

private theorem width (ws : Words) : (bytesOf ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (NC4.Sparse.le w ++ bytesOf ws).length = _
    rw [List.length_append,ih,List.length_cons,show (NC4.Sparse.le w).length = 4 from rfl]
    omega

theorem decoded_length (ok : decode bs = some rs) : bs.length = rs.length * 52 := by
  obtain ⟨ws,h,rfl⟩ := Option.map_eq_some_iff.mp (decode_iff.mp ok)
  rw [width,packed_length h,Nat.mul_assoc]


/-- The k-th physical row, addressed in bytes. -/
def slice (bs : List Byte) (k : Nat) := (bs.drop (k*52)).take 52

private theorem packed_at (h : packAll i rs = some ws) (atK : rs[k]? = some r) :
    ∃ x, pack (i+k) r = some x ∧ slice (bytesOf ws) k = bytesOf x := by
  induction rs generalizing i ws k with
  | nil => simp at atK
  | cons head tail ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := pack_cons.mp h
    have size : (bytesOf x).length = 52 := by rw [width,pack_length hx]
    have eq : bytesOf (x ++ y) = bytesOf x ++ bytesOf y := List.flatMap_append
    rw [eq]
    cases k with
    | zero =>
      cases Option.some.inj atK
      exact ⟨x,hx,List.take_left' size⟩
    | succ k =>
      obtain ⟨z,hz,hit⟩ := ih hy (k := k) atK
      refine ⟨z,by rw [show i+(k+1) = i+1+k by omega]; exact hz,?_⟩
      rw [slice,show (k+1)*52 = 52+k*52 by omega,← List.drop_drop,List.drop_left' size]
      exact hit

theorem occurrence (ok : decode bs = some rs) (atK : rs[k]? = some r) :
    ∃ x, pack k r = some x ∧ wordsOf (slice bs k) = some x ∧ unpack k x = some r := by
  obtain ⟨ws,h,rfl⟩ := Option.map_eq_some_iff.mp (decode_iff.mp ok)
  obtain ⟨x,hx,eq⟩ := packed_at h atK
  rw [Nat.zero_add] at hx
  exact ⟨x,hx,by rw [eq,words_bytes],unpack_iff.mpr hx⟩

/-- Absolute event positions. Each occurrence contributes its own pair.
Scheduling order between pairs is deliberately unrestricted here. -/
def refs (rs : List StartRow) : List Nat :=
  rs.flatMap fun r => r.verification.toList ++ r.report.toList

def sane (count : Nat) (r : StartRow) : Bool :=
  match r.verification,r.report with
  | some v,some q => decide (r.bits ≤ 32 ∧ 1 ≤ r.cores ∧ r.cores ≤ 192 ∧ v < q ∧ q < count)
  | _,_ => false

/-- Additional metadata checks. The event count is an external input.
The bytes alone do not certify a count or the events it indexes. -/
def inventory (count : Nat) (bs : List Byte) :=
  (decode bs).filter fun rows => rows.all (sane count) && decide (refs rows).Nodup

theorem inventory_iff {count : Nat} :
    inventory count bs = some rs ↔ encode rs = some bs ∧
    (∀ r ∈ rs, ∃ v q, r.verification = some v ∧ r.report = some q ∧
      r.bits ≤ 32 ∧ 1 ≤ r.cores ∧ r.cores ≤ 192 ∧ v < q ∧ q < count) ∧
    (refs rs).Nodup := by
  simp only [inventory,Option.filter_eq_some_iff,decode_iff,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  congr! 3 with x _
  cases a : x.verification <;> cases b : x.report <;> simp [sane,a,b]


/-- At positions 2*k and 2*k+1 in the reference list, the entries are
the absolute indices of start k, even if other event calls intervene. -/
theorem references {count : Nat} (ok : inventory count bs = some rs)
    (atK : rs[k]? = some r) :
    (refs rs)[2*k]? = r.verification ∧ (refs rs)[2*k+1]? = r.report := by
  have all := (inventory_iff.mp ok).2.1
  clear ok
  induction rs generalizing k with
  | nil => simp at atK
  | cons h tail ih =>
    obtain ⟨v,q,a,b,_⟩ := all h List.mem_cons_self
    have front : refs (h :: tail) = v :: q :: refs tail := by
      simp [refs,a,b]
    rw [front]
    cases k with
    | zero =>
      cases Option.some.inj atK
      exact ⟨a.symm,b.symm⟩
    | succ k =>
      rw [Nat.mul_succ]
      exact ih (k := k) atK (fun x hx => all _ (List.mem_cons_of_mem _ hx))

variable {J K : Type} {s : Scenario J K} {det : Bool} {hs : List (Hint J)}
  {fs : List (Frame J)} {t : Capture} {es : List Event} {obs : List Observation}

def capture (bs : List Byte) (es : List Event) (obs : List Observation) : Option Capture :=
  (inventory es.length bs).map fun rows => ⟨rows,es,obs⟩

theorem capture_iff :
    capture bs es obs = some t ↔
      inventory es.length bs = some t.starts ∧ t.events = es ∧ t.obs = obs := by
  cases t
  simp only [capture,Option.map_eq_some_iff,Capture.mk.injEq]
  simp [eq_comm]

/-- Decode starts before invoking the complete R7 replay. No start
metadata in the result is supplied by hints or looked up by seed. -/
def replay [DecidableEq J] (det : Bool) (hs : List (Hint J))
    (bs : List Byte) (es : List Event) (obs : List Observation) := do
  let t ← capture bs es obs
  let fs ← Observed.validate det hs t
  some (t,fs)

theorem replay_iff [DecidableEq J] :
    replay det hs bs es obs = some (t,fs) ↔
    capture bs es obs = some t ∧ Observed.validate det hs t = some fs := by
  simp [replay,Option.bind_eq_some_iff]

/-- R7 evidence includes the R6 Recorded, Joined and Bound conclusions
for the compiled policy. Source key binding remains an external proof. -/
theorem validated [DecidableEq J]
    (keys : ∀ j, Hint.search j ∈ hs → Worker.Binding j.c s workers)
    (ok : replay det hs bs es obs = some (t,fs)) :
    encode t.starts = some bs ∧ t.events = es ∧ t.obs = obs ∧ Evidence s det hs t fs := by
  obtain ⟨hit,run⟩ := replay_iff.mp ok
  obtain ⟨rows,ev,o⟩ := capture_iff.mp hit
  exact ⟨(inventory_iff.mp rows).1,ev,o,Observed.validated keys run⟩

open Blocks.Concrete (ask gated)

theorem histories [DecidableEq J]
    (keys : ∀ j, Hint.search j ∈ hs → Worker.Binding j.c s workers)
    (ok : replay det hs bs es obs = some (t,fs)) :
    let g := gated Blocks.Concrete.Integrated.quota (Sequence.plan (policy fs) fs.length)
      (scenario s (policy fs) fs.length)
    Histories g.test g.trace g.req (ask g) g.fuel workers 54 54 5 :=
  quota_histories (validated keys ok).2.2.2.valid _

/-! Relating cursor positions to the actual search block. The predicate
selects a start ordinal or a completion using absolute positions. -/
open Worker.RecordedRun (Input packetInput)

private def Located (hs : List (Hint J)) (a b e : Nat) (t : Capture)
    (pick : Nat → Nat → List Op → Prop) : Prop :=
  ∃ (k i : Nat) (j : Job J) (os : List Op) (xs : List Input)
      (pre post : List Observation),
    Hint.search j ∈ hs ∧
    t.starts[k]? = some ⟨j.seedWords,j.l.bits,j.l.cores,some (e+i),some (e+i+1)⟩ ∧
    t.events[i]? = some (.verification j.seedWords j.winner j.l.bits) ∧
    t.events[i+1]? = some (j.report os) ∧
    t.obs = pre ++ ((j.block (a+k) (e+i) os).obs ++ post) ∧
    Projects (a+k) (b+pre.length) 1 [] os xs ∧ j.check os xs = true ∧
    pick (a+k) (b+pre.length) os

variable {a b e : Nat} {prev : List (Job J)} {pick : Nat → Nat → List Op → Prop}

private theorem here {j : Job J} {os : List Op} {xs : List Input}
    (order : Projects a b 1 [] os xs) (done : j.check os xs = true) (sel : pick a b os) :
    Located (.search j :: hs) a b e ((j.block a e os).add t) pick :=
  ⟨0,0,j,os,xs,[],t.obs,List.mem_cons_self,rfl,rfl,rfl,rfl,order,done,sel⟩

private theorem later {head : Hint J} {u : Capture}
    (h : Located hs (a+u.starts.length) (b+u.obs.length) (e+u.events.length) t pick) :
    Located (head :: hs) a b e (u.add t) pick := by
  obtain ⟨k,i,j,os,xs,l,r,hj,row,ver,rep,block,order,done,sel⟩ := h
  refine ⟨u.starts.length+k,u.events.length+i,j,os,xs,u.obs ++ l,r,
    List.mem_cons_of_mem _ hj,?_,?_,?_,?_,?_,done,?_⟩
  · rw [Capture.add,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,← Nat.add_assoc]
    exact row
  · rw [Capture.add,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact ver
  · rw [Capture.add,List.getElem?_append_right (by omega),
      show u.events.length+i+1-u.events.length = i+1 by omega]
    exact rep
  · rw [Capture.add,← Nat.add_assoc,← Nat.add_assoc,List.append_assoc,← block]
  · rw [List.length_append,← Nat.add_assoc,← Nat.add_assoc]
    exact order
  · rw [List.length_append,← Nat.add_assoc,← Nat.add_assoc]
    exact sel


private theorem byStart (run : Flat det hs prev b e t fs) (h : k < t.starts.length) :
    Located hs prev.length b e t (fun sid _ _ => sid = prev.length+k) := by
  induction run generalizing k with
  | stop => exact absurd h (Nat.not_lt_zero _)
  | @search hs prev b e t fs os xs j _ order done _ ih =>
    cases k with
    | zero => exact here order done rfl
    | succ k =>
      apply later
      have eq : (prev ++ [j]).length = prev.length+1 := by simp
      have res := ih (k := k) (Nat.lt_of_succ_lt_succ h)
      rw [eq,show prev.length+1+k = prev.length+(k+1) by omega] at res
      exact res
  | again _ _ _ ih => exact later (ih h)

private theorem inBody {j : Job J} {os : List Op} {n id : Nat}
    (hit : (j.block a e os).obs[n]? = some (.work (.complete id))) :
    ∃ m, n = 1+m ∧ os[m]? = some (.complete id) := by
  change (Observation.start a :: (os.map Observation.work ++
    [.event e,.digest e (List.ofFn j.final.output),.event (e+1)]))[n]? = _ at hit
  cases n with
  | zero => simp at hit
  | succ n =>
    rw [List.getElem?_cons_succ] at hit
    by_cases h : n < (os.map Observation.work).length
    · rw [List.getElem?_append_left h,List.getElem?_map] at hit
      obtain ⟨op,slot,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact ⟨n,by omega,slot⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      generalize n - (os.map Observation.work).length = z at hit
      match z with
      | 0 | 1 | 2 | _+3 => simp at hit

private theorem byTicket {n id : Nat} (run : Flat det hs prev b e t fs)
    (hit : t.obs[n]? = some (.work (.complete id))) :
    Located hs prev.length b e t
      (fun _ base os => ∃ m, b+n = base+1+m ∧ os[m]? = some (.complete id)) := by
  induction run generalizing n with
  | stop => simp [Capture.empty] at hit
  | @search hs prev b e t fs os xs j _ order done _ ih =>
    let u := j.block prev.length e os
    change (u.obs ++ t.obs)[n]? = _ at hit
    by_cases h : n < u.obs.length
    · rw [List.getElem?_append_left h] at hit
      obtain ⟨m,l,slot⟩ := inBody hit
      exact here order done ⟨m,by omega,slot⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      have res := ih hit
      have eq : (prev ++ [j]).length = prev.length+1 := by simp
      rw [eq,show b+u.obs.length+(n-u.obs.length) = b+n by omega] at res
      exact later res
  | @again hs prev b e t fs src v j _ _ _ ih =>
    change (Observation.event e :: .digest e (List.ofFn v.row.output) :: t.obs)[n]? = _ at hit
    match n with
    | 0 | 1 => simp at hit
    | n+2 =>
      have res := ih (n := n) hit
      rw [show b+2+n = b+(n+2) by omega] at res
      exact later res


/-- One search in all three spaces. k is the start ordinal, i the
verification event index, b the absolute observation index of Start.
Job.block includes the eight-word digest and the report event tag.
The prefix length is measured before any observations are removed. -/
structure Matched (bs : List Byte) (hs : List (Hint J)) (t : Capture)
    (k i b : Nat) (j : Job J) (os : List Op) (xs : List Input) : Prop where
  member : Hint.search j ∈ hs
  row : t.starts[k]? = some ⟨j.seedWords,j.l.bits,j.l.cores,some i,some (i+1)⟩
  wire : ∃ w, wordsOf (slice bs k) = some w ∧
    unpack k w = some ⟨j.seedWords,j.l.bits,j.l.cores,some i,some (i+1)⟩
  verification : t.events[i]? = some (.verification j.seedWords j.winner j.l.bits)
  report : t.events[i+1]? = some (j.report os)
  block : ∃ pre post : List Observation, b = pre.length ∧
    t.obs = pre ++ ((j.block k i os).obs ++ post)
  start : t.obs[b]? = some (.start k)
  project : Projects k b 1 [] os xs
  checked : j.check os xs = true
  tickets : (Observed.completions os).Nodup ∧ (Observed.completions os).Perm (issues (b+1) os)

private theorem enrich (wire : decode bs = some t.starts)
    (found : Located hs 0 0 0 t pick) :
    ∃ k i b j os xs, Matched bs hs t k i b j os xs ∧ pick k b os := by
  obtain ⟨k,i,j,os,xs,l,r,hj,row,v,q,eq,order,done,sel⟩ := found
  simp only [Nat.zero_add] at row eq order sel
  obtain ⟨w,_,read,back⟩ := occurrence wire row
  refine ⟨k,i,l.length,j,os,xs,⟨hj,row,⟨w,read,back⟩,v,q,⟨l,r,rfl,eq⟩,?_,
    order,done,order.tickets⟩,sel⟩
  rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem projected [DecidableEq J] (ok : replay det hs bs es obs = some (t,fs)) :
    decode bs = some t.starts ∧ Flat det hs [] 0 0 t fs := by
  obtain ⟨log,run⟩ := replay_iff.mp ok
  refine ⟨decode_iff.mpr (inventory_iff.mp (capture_iff.mp log).1).1,?_⟩
  unfold Observed.validate at run
  split at run
  · exact flat (Option.filter_eq_some_iff.mp run).1
  · contradiction

theorem matched [DecidableEq J] (ok : replay det hs bs es obs = some (t,fs))
    (h : k < t.starts.length) :
    ∃ i b j os xs, Matched bs hs t k i b j os xs := by
  obtain ⟨wire,run⟩ := projected ok
  obtain ⟨d,i,b,j,os,xs,hit,eq⟩ := enrich wire (byStart run h)
  simp only [List.length_nil,Nat.zero_add] at eq
  exact ⟨i,b,j,os,xs,eq ▸ hit⟩

/-- A completion in the *supplied* unfiltered observations determines
a strictly earlier absolute issue ticket. Both worker turns belong to
the same checked search, including the packet's worker and pass bit.
Binding is needed for the ideal conclusion, not this positional fact. -/
theorem physical [DecidableEq J] {n id : Nat}
    (ok : replay det hs bs es obs = some (t,fs))
    (hit : obs[n]? = some (.work (.complete id))) :
    ∃ k i b j os xs u m p, Matched bs hs t k i b j os xs ∧
      b < id ∧ id < n ∧ obs[b]? = some (.start k) ∧
      obs[id]? = some (.work (.probe k p)) ∧
      id = b+1+u ∧ n = b+1+m ∧ u < m ∧
      os[u]? = some (.probe k p) ∧ os[m]? = some (.complete id) ∧
      xs[u]? = some (packetInput p) ∧
      xs[m]? = some (.quiet p.index (.complete (1+u) p.raw.toNat p.passed)) := by
  have eq := (capture_iff.mp (replay_iff.mp ok).1).2.2
  rw [← eq] at hit ⊢
  obtain ⟨wire,run⟩ := projected ok
  obtain ⟨k,i,b,j,os,xs,h,m,pos,slot⟩ := enrich wire (byTicket run hit)
  rw [Nat.zero_add] at pos
  obtain ⟨u,lt,p,addr,issue,turn⟩ := h.project.origin slot
  refine ⟨k,i,b,j,os,xs,u,m,p,h,by omega,by omega,h.start,?_,addr,pos,lt,issue,slot,
    (h.project.issue issue).2,turn⟩
  obtain ⟨pre,post,len,block⟩ := h.block
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp issue
  rw [block,List.getElem?_append_right (by omega),show id-pre.length = u+1 by omega]
  simp only [Job.block,List.cons_append,List.getElem?_cons_succ,List.append_assoc]
  rw [List.getElem?_append_left (by simpa using bound),List.getElem?_map,issue]
  rfl



/-- Immediately after Start, the next operations through the report
have their original absolute positions. No other caller may start in
this window. This is a consequence of the replay grammar only. -/
theorem Matched.window {j : Job J} {os : List Op} {xs : List Input}
    (h : Matched bs hs t k i b j os xs) :
    (t.obs.drop (b+1)).take (os.length+3) =
      os.map Observation.work ++
        [.event i,.digest i (List.ofFn j.final.output),.event (i+1)] ∧
    ∀ d, Observation.start d ∉ (t.obs.drop (b+1)).take (os.length+3) := by
  obtain ⟨l,r,len,block⟩ := h.block
  have eq : (t.obs.drop (b+1)).take (os.length+3) =
      os.map Observation.work ++
        [.event i,.digest i (List.ofFn j.final.output),.event (i+1)] := by
    rw [block,len,← List.drop_drop,List.drop_left,Job.block]
    simp only [List.cons_append,List.drop_succ_cons,List.drop_zero]
    exact List.take_left' (by simp)
  exact ⟨eq,by simp [eq]⟩

/-! A smaller intermediate check when event payloads are available
before worker observations. It makes no adjacency assumption and needs
no work-role assignment. It checks the identities of the two events,
leaving prefix and pass correctness to the actual worker replay. -/

def paired (es : List Event) (r : StartRow) : Bool :=
  match r.verification.bind (fun i => es[i]?), r.report.bind (fun i => es[i]?) with
  | some (.verification seed n bits), some (.search seed' bits' _ _ winner) =>
    decide (seed = r.seed ∧ bits = r.bits ∧ seed' = r.seed ∧ bits' = r.bits ∧ winner = n)
  | _,_ => false

def eventCheck (bs : List Byte) (es : List Event) :=
  (inventory es.length bs).filter fun rows => rows.all (paired es)

theorem paired_iff {v q : Nat} (a : r.verification = some v) (b : r.report = some q) :
    paired es r = true ↔ ∃ n ns ps,
      es[v]? = some (.verification r.seed n r.bits) ∧
      es[q]? = some (.search r.seed r.bits ns ps n) := by
  simp only [paired,a,b,Option.bind_some]
  generalize es[v]? = x
  generalize es[q]? = y
  cases x with
  | none => simp
  | some x =>
    cases y with
    | none => cases x <;> simp
    | some y =>
      cases x <;> cases y <;> simp [and_assoc]

theorem eventCheck_iff :
    eventCheck bs es = some rs ↔ inventory es.length bs = some rs ∧
      ∀ r ∈ rs, ∃ v q n ns ps,
        r.verification = some v ∧ r.report = some q ∧
        es[v]? = some (.verification r.seed n r.bits) ∧
        es[q]? = some (.search r.seed r.bits ns ps n) := by
  rw [eventCheck,Option.filter_eq_some_iff,List.all_eq_true]
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun r h => ?_⟩
    obtain ⟨v,q,a,b,_⟩ := (inventory_iff.mp ok).2.1 r h
    obtain ⟨n,ns,ps,x,y⟩ := (paired_iff a b).mp (all r h)
    exact ⟨v,q,n,ns,ps,a,b,x,y⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun r h => ?_⟩
    obtain ⟨v,q,n,ns,ps,a,b,x,y⟩ := all r h
    exact (paired_iff a b).mpr ⟨n,ns,ps,x,y⟩

theorem replay_events [DecidableEq J] (ok : replay det hs bs es obs = some (t,fs)) :
    eventCheck bs es = some t.starts := by
  obtain ⟨inv,eq,_⟩ := capture_iff.mp (replay_iff.mp ok).1
  refine eventCheck_iff.mpr ⟨inv,fun r mem => ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨i,b,j,os,xs,h⟩ := matched ok hk
  have row := (Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h.row))
  rw [row,← eq]
  exact ⟨i,i+1,j.winner,j.ns,Observed.passing j.ns.length (packets os),rfl,rfl,h.verification,h.report⟩

/-! Controls. This is the R7 repeated Unified test, not the 124-row
joined inventory. The second launch starts at absolute ticket 36.
Both launches have the same seed. Event 4 is a separate verifier. -/
namespace Tests
open Observed.Control
open Blocks.Concrete.RecordedChecks (seed)

/-- Two independent start ordinals despite identical request data. -/
def pair : List Byte := bytesOf
  ([0] ++ List.ofFn seed ++ [5,1,0,1,1] ++ List.ofFn seed ++ [5,1,2,3])

private theorem link : pairHints.all linked = true := by
  have same : unified.c.seed = Statement.digest unified.l.src.seed :=
    Blocks.Concrete.RecordedChecks.seed_binding
  simp only [pairHints,List.all_cons,linked,Bool.and_eq_true,decide_eq_true_eq,
    same,List.all_nil]
  exact ⟨⟨⟨rfl,trivial⟩,rfl⟩,⟨⟨⟨rfl,trivial⟩,rfl⟩,⟨trivial,trivial⟩⟩⟩

theorem repeated :
    replay false pairHints pair twice.events twice.obs = some (twice,pairFrames) := by
  apply replay_iff.mpr
  refine ⟨capture_iff.mpr ⟨?_,rfl,rfl⟩,?_⟩
  · rw [inventory,Option.filter_eq_some_iff,decode_iff]
    exact ⟨rfl,by decide +kernel⟩
  · rw [Observed.validate,ite_eq_left link]
    exact Observed.Control.two_jobs

theorem event_controls :
    eventCheck pair twice.events = some twice.starts ∧
    eventCheck pair (twice.events.set 2 (.verification (List.ofFn seed) 16 5)) = none := by
  exact ⟨replay_events repeated,by decide +kernel⟩

theorem second :
    ∃ i j os xs, Matched pair pairHints twice 1 i 36 j os xs ∧
      i = 2 ∧ twice.obs[37]? = some (.work (.probe 1 (Blocks.Concrete.RecordedChecks.packets[0]))) := by
  have hit : twice.obs[38]? = some (.work (.complete 37)) := by decide +kernel
  obtain ⟨k,i,b,j,os,xs,u,m,p,h,_,_,_,pos,_⟩ := physical repeated hit
  have eq : twice.obs[37]? =
      some (.work (.probe 1 (Blocks.Concrete.RecordedChecks.packets[0]))) := by decide +kernel
  rw [eq] at pos
  cases pos
  have hi := congrArg (fun x => x.bind StartRow.verification) h.row
  change some 2 = some i at hi
  have start := h.start
  have range := List.getElem?_eq_some_iff.mp start
  have unique : ∀ d : Fin twice.obs.length, twice.obs[d.val]? = some (.start 1) → d.val = 36 := by
    decide +kernel
  have hb : b = 36 := unique ⟨b,range.choose⟩ start
  subst b
  exact ⟨i,j,os,xs,h,(Option.some.inj hi).symm,eq⟩

private def row (n v q : Nat) : StartRow := ⟨List.ofFn seed,5,n,some v,some q⟩

theorem rejected :
    decode (pair.take 103) = none ∧ decode (pair ++ [0,0,0,0]) = none ∧
    decode (pair.set 52 0) = none ∧
    encode [{row 1 0 1 with verification := none}] = none ∧
    encode [row 1 0 (2^32)] = none ∧
    inventory 5 (pair.set 40 0) = none ∧
    inventory 5 (pair.set 100 5) = none ∧
    inventory 5 (pair.set 96 4) = none ∧
    inventory 5 (pair.set 96 0) = none ∧
    (replay false pairHints (pair.set 52 0) twice.events twice.obs).isNone = true := by
  decide +kernel

end Tests


/-! The round10 joined2 start sidecar. The prefix is synthetic and
the terminal uses the historical test case. The 316-event count is
the supplied marker endpoint. This fixture contains no event payloads,
observation positions, worker packets or assignment of work roles.

After compilation, import NativeWorkStartWire and evaluate
Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.StartWire.Joined2.replayFile
on the path to starts.bin. The proof below checks the embedded words
independently of the filesystem.
-/
namespace Joined2

/-- SHA-256 of the little-endian bytes is
c5735c05ec5aca687cf7838e1439445697e2e93fb87071844a0adb724073f0ee. -/
def words : Words := [
  0,100,100,100,100,100,100,100,100,19,1,0,1,
  1,0,0,0,0,0,0,0,0,0,1,2,3,
  2,1,1,1,1,1,1,1,1,0,1,4,5,
  3,2,2,2,2,2,2,2,2,0,1,6,7,
  4,3,3,3,3,3,3,3,3,0,1,8,9,
  5,4,4,4,4,4,4,4,4,0,1,10,11,
  6,5,5,5,5,5,5,5,5,0,1,12,13,
  7,6,6,6,6,6,6,6,6,0,1,14,15,
  8,7,7,7,7,7,7,7,7,0,1,16,17,
  9,8,8,8,8,8,8,8,8,0,1,18,19,
  10,9,9,9,9,9,9,9,9,0,1,20,21,
  11,10,10,10,10,10,10,10,10,0,1,22,23,
  12,11,11,11,11,11,11,11,11,0,1,24,25,
  13,12,12,12,12,12,12,12,12,0,1,26,27,
  14,13,13,13,13,13,13,13,13,0,1,28,29,
  15,14,14,14,14,14,14,14,14,0,1,30,31,
  16,15,15,15,15,15,15,15,15,0,1,32,33,
  17,16,16,16,16,16,16,16,16,0,1,34,35,
  18,17,17,17,17,17,17,17,17,0,1,36,37,
  19,18,18,18,18,18,18,18,18,0,1,38,39,
  20,19,19,19,19,19,19,19,19,0,1,40,41,
  21,20,20,20,20,20,20,20,20,0,1,42,43,
  22,21,21,21,21,21,21,21,21,0,1,44,45,
  23,22,22,22,22,22,22,22,22,0,1,46,47,
  24,23,23,23,23,23,23,23,23,0,1,48,49,
  25,101,101,101,101,101,101,101,101,19,1,50,51,
  26,24,24,24,24,24,24,24,24,0,1,52,53,
  27,25,25,25,25,25,25,25,25,0,1,54,55,
  28,26,26,26,26,26,26,26,26,0,1,56,57,
  29,27,27,27,27,27,27,27,27,0,1,58,59,
  30,28,28,28,28,28,28,28,28,0,1,60,61,
  31,29,29,29,29,29,29,29,29,0,1,62,63,
  32,30,30,30,30,30,30,30,30,0,1,64,65,
  33,31,31,31,31,31,31,31,31,0,1,66,67,
  34,32,32,32,32,32,32,32,32,0,1,68,69,
  35,33,33,33,33,33,33,33,33,0,1,70,71,
  36,34,34,34,34,34,34,34,34,0,1,72,73,
  37,35,35,35,35,35,35,35,35,0,1,74,75,
  38,36,36,36,36,36,36,36,36,0,1,76,77,
  39,37,37,37,37,37,37,37,37,0,1,78,79,
  40,38,38,38,38,38,38,38,38,0,1,80,81,
  41,39,39,39,39,39,39,39,39,0,1,82,83,
  42,102,102,102,102,102,102,102,102,19,1,84,85,
  43,40,40,40,40,40,40,40,40,0,1,86,87,
  44,41,41,41,41,41,41,41,41,0,1,88,89,
  45,42,42,42,42,42,42,42,42,0,1,90,91,
  46,43,43,43,43,43,43,43,43,0,1,92,93,
  47,44,44,44,44,44,44,44,44,0,1,94,95,
  48,45,45,45,45,45,45,45,45,0,1,96,97,
  49,46,46,46,46,46,46,46,46,0,1,98,99,
  50,47,47,47,47,47,47,47,47,0,1,100,101,
  51,103,103,103,103,103,103,103,103,19,1,102,103,
  52,48,48,48,48,48,48,48,48,0,1,104,105,
  53,49,49,49,49,49,49,49,49,0,1,106,107,
  54,50,50,50,50,50,50,50,50,0,1,108,109,
  55,51,51,51,51,51,51,51,51,0,1,110,111,
  56,1314874563,3991346715,944752265,2325580051,1148649888,2084650919,1773418346,2482792563,19,1,112,113,
  57,3502485410,81082572,1948388479,3845454698,2771595157,3285111399,3068949458,4087870611,5,1,114,115,
  58,1151293608,105285268,4119432995,448855566,3180016513,3213050641,876583653,2615881682,10,1,116,117,
  59,2214628432,2033631198,1696030754,3384583156,3194147825,926612609,26947834,3449207558,6,1,118,119,
  60,108095745,1844064505,781529614,520443117,1449029215,2182110208,363892682,4018600857,10,1,120,121,
  61,284717525,2094299935,3585380166,1026454528,236994925,2594745555,280589084,2756092485,19,1,122,123,
  62,1412995560,1221132982,1125380950,1434702683,1762692964,3395559874,3796534507,2862585571,18,1,124,125,
  63,2205499881,2553982256,995745011,775909625,3882006748,416222874,3183626674,3820531729,18,1,126,127,
  64,1902742685,3905231771,2569519995,1527934637,212270476,2799871875,4206646604,1382615265,18,1,128,129,
  65,2526813892,496527739,125382735,328390186,4261599852,4270882911,356936867,1851018844,18,1,130,131,
  66,1483675279,4139890416,2772567432,3630196395,3676153696,3388679972,3666470812,3839116527,9,1,132,133,
  67,2055565151,4139341725,1494630785,316097994,726364549,1679737462,711509612,2975298534,18,1,134,135,
  68,2291164105,4116137576,4024070311,4174399850,3636877693,1560138994,4086999682,1462748652,18,1,136,137,
  69,621578190,2151439123,1920311029,3958626906,20618385,1610353417,3975420395,2084613996,18,1,138,139,
  70,1001869374,572480837,3177225367,944893483,3958178507,959919720,3926332966,2473698152,18,1,140,141,
  71,464277338,2330984634,3701318105,2860197886,257620795,1019925561,2662669493,4000433467,18,1,142,143,
  72,2866043958,2939157125,3618961191,2343007061,3319819941,3348288896,53762912,3705388909,7,1,144,145,
  73,821962976,3367180028,1365996674,1317140037,2003558027,1260863789,3392965187,1867969678,17,1,146,147,
  74,2362017133,1337154725,2366262179,3933993353,648398827,3269296182,3882611323,3706190636,17,1,148,149,
  75,2192105328,4287831282,540573228,573053350,2219552098,717706971,1575712026,41978489,17,1,150,151,
  76,4238180324,1709881402,1141768652,1497547133,253834327,1174587138,4023555908,1508242972,17,1,152,153,
  77,3408898115,1019494207,1854695063,3065837324,3357645566,67510258,1471436074,3752895604,17,1,154,155,
  78,1502521128,2459632463,3142870151,3125174902,2757164650,296064867,4128619963,2658730813,6,1,156,157,
  79,475627775,3939567450,861274513,349249162,2928593098,1568361514,1322626835,538819044,17,1,158,159,
  80,2083062969,3497748524,3781352868,3661704990,3719947501,2167629673,1540354104,3950910529,16,1,160,161,
  81,613801505,1571206710,2991484451,2957168500,1649867293,1459534145,1053146688,2247740690,16,1,162,163,
  82,3284798806,421468195,816001159,3400117693,1097584950,71202410,219408056,3406105792,16,1,164,165,
  83,161162260,4067273066,3354920748,4128248736,583267482,129527312,4009327151,2105746963,16,1,166,167,
  84,1158757526,4127885287,3723603047,3099505450,1791869816,1258259672,65360175,1461293735,4,1,168,169,
  85,2748412981,2664235518,4256463540,1544441248,524869516,2744474911,3975201477,3626568562,18,1,170,171,
  86,3070644765,3322154138,3626509930,202350668,1233408619,412244812,1314654669,2463582548,15,1,172,173,
  87,2524707497,2727267164,1448321329,3127408496,1046139326,2895749014,1824724521,3526840115,15,1,174,175,
  88,205947746,1344107153,1108344220,2978357381,3649357960,715308220,3193553295,4263358978,15,1,176,177,
  89,3783697674,3114736381,1851899989,2347207618,1552199471,146200965,3648913119,4102780188,15,1,178,179,
  90,470448665,3224013693,3797310251,3566577314,4046189114,42938541,3462647945,3950522853,17,1,180,181,
  91,133657121,3476106188,2628808686,3830323911,698503956,1429218590,1324945272,2641529084,3,1,182,183,
  92,1775286014,2753916313,1280737233,2816112631,1649270671,4208866592,3678324997,615117310,10,1,184,185,
  93,3712147507,4032360535,378141081,806268370,2673477049,716587787,22355197,28809504,9,1,186,187,
  94,2764318573,1857175355,638342616,3726254843,2290499022,3057431809,3348164000,2239326045,19,1,188,189,
  95,3728785374,2440958843,1308195940,1082279978,2658820426,2482648023,2382262509,2868400605,17,1,190,191,
  96,3267921693,2483437434,1777916012,3969827070,2053448782,3294125012,3006215965,1355783991,17,1,192,193,
  97,238557587,3726387933,1020401394,2446864992,3867057843,2691448415,82476468,3284922304,17,1,194,195,
  98,1943561602,3402058908,3803496129,1939182312,1407542350,260172254,37798921,1089361621,17,1,196,197,
  99,3811563357,3558189686,2694217304,131428316,774534374,2408213607,3625292929,2481795667,7,1,198,199,
  100,4048680402,1833603901,681670746,4007575100,174058237,3630994871,388557768,1954783964,17,1,200,201,
  101,251469027,5844100,1956966885,2139626781,1178137080,3181051479,4174166040,3561180832,15,1,202,203,
  102,1106750013,1104714862,1656804343,1282087612,407394736,138039327,1748320072,383074701,15,1,204,205,
  103,4129025465,3476154078,2903795407,2089250448,4174523481,1631899918,3144437176,243851547,15,1,206,207,
  104,1416451878,3713462212,3302156287,72348748,4225647618,3269219842,4058009175,3309170796,15,1,208,209,
  105,2402418283,610647024,95202087,1665794103,4173348496,1735206956,2254587414,2857956272,6,1,210,211,
  106,3794195213,3326372764,4103907584,51383100,2506081404,3175749885,420502832,2527414192,18,1,212,213,
  107,3926033872,4043789584,765343657,3681244248,1449356256,4205694013,2206813061,2846700085,15,1,214,215,
  108,3968289033,1938104262,4280287774,3325742633,4017050703,1083086416,2992269664,2743797189,15,1,216,217,
  109,1319598579,1462129585,1547321162,3767160714,3616229900,1631264544,3241569899,2561806147,15,1,218,219,
  110,1924882006,967137214,601054631,1019032892,2297463525,2175364913,1881495113,3670977878,15,1,220,221,
  111,2926857186,2183585381,4040459368,1177352689,2744610550,3048656698,2130944573,3090191980,4,1,222,223,
  112,1561382528,3191324085,967875574,317891200,1180113900,1293224803,2530364027,2604234328,17,1,224,225,
  113,1438982320,1393844493,126717372,2260915648,2955449725,2878399934,79165750,2189051999,14,1,226,227,
  114,665629084,689433119,1478651359,1641132423,2443522350,1500253928,3362498994,3842586224,14,1,228,229,
  115,2420920212,2293348282,1136873840,1937954043,1987981410,2244228698,694827773,3055292676,14,1,230,231,
  116,469844205,3453842405,3131691808,3919214395,2546706204,813321788,53459420,319585712,14,1,232,233,
  117,288772048,2878788357,243823394,661550561,134257672,1801068887,3008636365,2547131541,3,1,234,235,
  118,2197750489,1687418319,3957763354,1801774398,1798370461,1301092023,2545725391,2020877330,17,1,236,237,
  119,2854187653,3468449817,317795444,3035622905,820205880,1874444645,422984384,1590237117,13,1,238,239,
  120,2536932949,425023598,1478664950,2552353796,3749332622,2991410315,4119015007,3623239418,13,1,240,241,
  121,2024210972,1034564010,3649677701,453004307,176983167,871758919,1372579556,4043623868,13,1,242,243,
  122,3564432807,349917985,2941901307,3755277400,3670748389,3526000235,2306176159,257351767,13,1,244,245,
  123,923478507,222046619,3863759572,2881598374,3920338699,280995638,2301255478,3162235667,18,1,246,247]

def bytes := bytesOf words

def rows := (parse 124 0 words).getD []

private theorem decoded : decode bytes = some rows := by
  rw [decode,bytes,words_bytes]
  have len : words.length / 13 = 124 := by decide +kernel
  simp only [Option.bind_eq_bind,Option.bind_some,len]
  have h : (parse 124 0 words).isSome = true := by decide +kernel
  unfold rows
  cases eq : parse 124 0 words with
  | none => rw [eq] at h; contradiction
  | some => rfl

theorem profile :
    rows.length = 124 ∧ refs rows = List.range 248 ∧
    rows.all (fun r => r.cores == 1) = true ∧
    (rows.filter (fun r => r.bits == 0)).length = 52 := by
  decide +kernel

theorem accepted :
    inventory 316 bytes = some rows ∧ encode rows = some bytes ∧ bytes.length = 6448 := by
  have saneRows : rows.all (sane 316) = true := by decide +kernel
  have distinctRows : (refs rows).Nodup := profile.2.1.symm ▸ List.nodup_range
  exact ⟨Option.filter_eq_some_iff.mpr ⟨decoded,
    by rw [saneRows,decide_eq_true distinctRows]; rfl⟩,decode_iff.mp decoded,
    by rw [decoded_length decoded,profile.1]⟩


/-- Computed position by position, without using seed uniqueness. -/
theorem positions (atK : rows[k]? = some r) :
    r.verification = some (2*k) ∧ r.report = some (2*k+1) ∧ r.cores = 1 ∧
    ∃ w, wordsOf (slice bytes k) = some w ∧ unpack k w = some r := by
  have size := (List.getElem?_eq_some_iff.mp atK).choose
  rw [profile.1] at size
  obtain ⟨v,q⟩ := references accepted.1 atK
  rw [profile.2.1,List.getElem?_range (by omega)] at v q
  have one := List.all_eq_true.mp profile.2.2.1 _ (List.mem_of_getElem? atK)
  obtain ⟨w,_,read,back⟩ := occurrence decoded atK
  exact ⟨v.symm,q.symm,eq_of_beq one,w,read,back⟩

/-- Exact remaining event-payload check for this inventory. The theorem
asks only about the first 248 events. No terminal verifier information
is inferred from those positions. -/
theorem events_iff (count : es.length = 316) :
    eventCheck bytes es = some rows ↔
    ∀ k r, rows[k]? = some r → ∃ n ns ps,
      es[2*k]? = some (.verification r.seed n r.bits) ∧
      es[2*k+1]? = some (.search r.seed r.bits ns ps n) := by
  rw [eventCheck,Option.filter_eq_some_iff,count,accepted.1,List.all_eq_true]
  constructor
  · rintro ⟨_,all⟩ k r hit
    obtain ⟨a,b,_⟩ := positions hit
    exact (paired_iff a b).mp (all r (List.mem_of_getElem? hit))
  · intro all
    refine ⟨rfl,fun r mem => ?_⟩
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
    have hit := List.getElem?_eq_getElem hk
    obtain ⟨a,b,_⟩ := positions hit
    exact (paired_iff a b).mpr (all _ _ hit)

/-- Supply the remaining arrays unchanged. Validating them still needs
a suitable R7 caller and hints. In particular the wire has no role tags
and does not turn WHIR work into R7 lookup or memory jobs. -/
theorem join [DecidableEq J] (count : es.length = 316) :
    replay det hs bytes es obs = some (⟨rows,es,obs⟩,fs) ↔
      Observed.validate det hs ⟨rows,es,obs⟩ = some fs := by
  have assembled : capture bytes es obs = some ⟨rows,es,obs⟩ :=
    capture_iff.mpr ⟨by rw [count]; exact accepted.1,rfl,rfl⟩
  rw [replay_iff,and_iff_right assembled]

/-- Appending the supplied 68 event positions fills [0,316) exactly.
This statement is about positions and leaves all payloads open. -/
theorem partition :
    refs rows ++ List.range' 248 68 = List.range 316 ∧
    ∀ n ∈ List.range' 248 68, n ∉ refs rows := by
  rw [profile.2.1]
  constructor
  · rw [show 316 = 248+68 by rfl,List.range_add]
    rfl
  · intro n h g
    have lo := (List.mem_range'_1.mp h).1
    have hi := List.mem_range.mp g
    omega

def compareFile (raw : List Byte) : Bool :=
  decide (raw = bytes) && decide (inventory 316 raw = some rows) &&
    decide (encode rows = some raw)

theorem compare_iff : compareFile bs = true ↔ bs = bytes := by
  simp only [compareFile,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.1.1,fun h => by subst bs; exact ⟨⟨rfl,accepted.1⟩,accepted.2.1⟩⟩

def replayFile (path : System.FilePath) : IO Bool := do
  let raw ← IO.FS.readBinFile path
  return compareFile (raw.data.toList.map UInt8.toBitVec)

end Joined2

#print axioms pack
#print axioms unpack
#print axioms pack_iff
#print axioms pack_length
#print axioms unpack_iff
#print axioms packAll
#print axioms parse
#print axioms packed_length
#print axioms parse_iff
#print axioms encode
#print axioms decode
#print axioms decode_iff
#print axioms decoded_length
#print axioms slice
#print axioms occurrence
#print axioms refs
#print axioms sane
#print axioms inventory
#print axioms inventory_iff
#print axioms references
#print axioms capture
#print axioms capture_iff
#print axioms replay
#print axioms replay_iff
#print axioms validated
#print axioms histories
#print axioms Matched
#print axioms matched
#print axioms physical
#print axioms Matched.window
#print axioms paired
#print axioms eventCheck
#print axioms paired_iff
#print axioms eventCheck_iff
#print axioms replay_events
#print axioms Tests.pair
#print axioms Tests.repeated
#print axioms Tests.event_controls
#print axioms Tests.second
#print axioms Tests.rejected
#print axioms Joined2.words
#print axioms Joined2.bytes
#print axioms Joined2.rows
#print axioms Joined2.profile
#print axioms Joined2.accepted
#print axioms Joined2.positions
#print axioms Joined2.events_iff
#print axioms Joined2.join
#print axioms Joined2.partition
#print axioms Joined2.compareFile
#print axioms Joined2.compare_iff
#print axioms Joined2.replayFile

end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.StartWire
