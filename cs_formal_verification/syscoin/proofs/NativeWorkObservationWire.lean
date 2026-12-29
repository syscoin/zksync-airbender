import NativeWorkStartWire

/-!
ProbeCapture::write_records, observations.bin (round12 transcript/src/pow/audit/packets.rs).
No count, padding or separators. The absolute ticket in Complete counts
all observations in the original stream, including events and digests.
No tag or ticket is renumbered. Chunk boundaries may fall inside words.

The codec uses the R7 Observation type, including the canonical Boolean
probe flag. Decoding imposes no scheduling, protocol or role check. In
particular, arbitrary IDs and interleaved starts survive the codec. Only
the later R7 replay requires consecutive callers, a common deterministic
setting, complete jobs, the actual event array and the caller hints.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.ObservationWire

open Observed
open Blocks.Concrete (Scenario)
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash

variable {o : Observation} {xs ys os : List Observation} {a b c bs rest : List Byte}

def fits : Observation → Bool
  | .start i | .event i => decide (i < 2^32)
  | .work (.poll s w x y) | .work (.publish s w x y) =>
    decide (s < 2^32 ∧ w < 2^32 ∧ x < 2^64 ∧ y < 2^64)
  | .work (.probe s _) => decide (s < 2^32)
  | .work (.complete k) => decide (k < 2^64)
  | .digest i ws => decide (i < 2^32 ∧ ws.length = 8)

private def low (n : Nat) : Word := BitVec.ofNat 32 n
private def high (n : Nat) : Word := low (n / 2^32)
private def combine (l h : Word) := l.toNat + 2^32 * h.toNat

private theorem small {n : Nat} (h : n < 2^32) : (low n).toNat = n :=
  Nat.mod_eq_of_lt h

private theorem wide {n : Nat} (h : n < 2^64) : combine (low n) (high n) = n := by
  have lt : n / 2^32 < 2^32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
  rw [combine,high,small lt]
  exact Nat.mod_add_div n (2^32)

/-- The full words of one record. Use encode for checked narrowing. -/
def words : Observation → Words
  | .start i => [0,low i]
  | .work (.poll s w x y) => [1,low s,low w,low x,high x,low y,high y]
  | .work (.publish s w x y) => [2,low s,low w,low x,high x,low y,high y]
  | .work (.probe s p) => 3 :: low s :: p.words
  | .work (.complete k) => [4,low k,high k]
  | .event i => [5,low i]
  | .digest i ds => 6 :: low i :: ds

def frame (o : Observation) := bytesOf (words o)

private def readWords : Words → Option Observation
  | [] => none
  | tag :: ws =>
    match tag.toNat, ws with
    | 0,[i] => some (.start i.toNat)
    | 1,[s,w,l,h,u,v] => some (.work (.poll s.toNat w.toNat (combine l h) (combine u v)))
    | 2,[s,w,l,h,u,v] => some (.work (.publish s.toNat w.toNat (combine l h) (combine u v)))
    | 3,s :: ps => (Blocks.Concrete.ProbePacket.unpack ps).map (fun p => .work (.probe s.toNat p))
    | 4,[l,h] => some (.work (.complete (combine l h)))
    | 5,[i] => some (.event i.toNat)
    | 6,i :: ds => some (.digest i.toNat ds)
    | _,_ => none

private theorem read_back (h : fits o = true) : readWords (words o) = some o := by
  cases o with
  | start i => exact congrArg (fun n => some (Observation.start n)) (small (of_decide_eq_true h))
  | event i => exact congrArg (fun n => some (Observation.event n)) (small (of_decide_eq_true h))
  | digest i ds =>
    simp only [fits,decide_eq_true_eq] at h
    exact congrArg (fun n => some (Observation.digest n ds)) (small h.1)
  | work op =>
    cases op with
    | poll s w x y =>
      simp only [fits,decide_eq_true_eq] at h
      change some (Observation.work (.poll (low s).toNat (low w).toNat
        (combine (low x) (high x)) (combine (low y) (high y)))) = _
      rw [small h.1,small h.2.1,wide h.2.2.1,wide h.2.2.2]
    | publish s w x y =>
      simp only [fits,decide_eq_true_eq] at h
      change some (Observation.work (.publish (low s).toNat (low w).toNat
        (combine (low x) (high x)) (combine (low y) (high y)))) = _
      rw [small h.1,small h.2.1,wide h.2.2.1,wide h.2.2.2]
    | probe s p =>
      simp only [fits,decide_eq_true_eq] at h
      change (Blocks.Concrete.ProbePacket.unpack p.words).map
        (fun q => Observation.work (.probe (low s).toNat q)) = _
      rw [(Blocks.Concrete.ProbePacket.unpack_iff _ _).mpr rfl,small h]
      rfl
    | complete k =>
      exact congrArg (fun n => some (Observation.work (.complete n))) (wide (of_decide_eq_true h))

private def width : Nat → Nat
  | 0 | 5 => 8
  | 1 | 2 | 3 => 28
  | 4 => 12
  | 6 => 40
  | _ => 0

private def extent (bs : List Byte) : Nat :=
  match wordsOf (bs.take 4) with
  | some [tag] => width tag.toNat
  | _ => 0

private theorem extent_cons (x : Word) (ws : Words) (tail : List Byte) :
    extent (bytesOf (x :: ws) ++ tail) = width x.toNat := by
  change extent ((bytesOf [x] ++ bytesOf ws) ++ tail) = _
  rw [extent,List.append_assoc,List.take_left' (show (bytesOf [x]).length = 4 from rfl),words_bytes]

private theorem bytes_len (ws : Words) : (bytesOf ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (NC4.Sparse.le w ++ bytesOf ws).length = _
    rw [List.length_append,ih,List.length_cons,show (NC4.Sparse.le w).length = 4 from rfl]
    omega

private theorem sized (h : fits o = true) (tail : List Byte) :
    extent (frame o ++ tail) = (frame o).length ∧
      8 ≤ (frame o).length ∧ (frame o).length ≤ 40 := by
  cases o with
  | digest i ds =>
    simp only [fits,decide_eq_true_eq] at h
    rw [frame,words,extent_cons,bytes_len,List.length_cons,List.length_cons,h.2]
    decide
  | work op =>
    cases op <;> rw [frame,words,extent_cons,bytes_len] <;>
      simp only [Blocks.Concrete.ProbePacket.Packet.words,List.length_cons,List.length_nil] <;> decide
  | start | event =>
    rw [frame,words,extent_cons,bytes_len]
    simp only [List.length_cons,List.length_nil]
    decide

theorem frame_size (h : fits o = true) :
    8 ≤ (frame o).length ∧ (frame o).length ≤ 40 := (sized h []).2

/-- Each attempt looks at at most 40 bytes. Check every byte of the
slice, so an incomplete digest or a malformed packet cannot be padded. -/
def front (bs : List Byte) : Option (Observation × List Byte) := do
  let n := extent bs
  let ws ← wordsOf (bs.take n)
  let o ← readWords ws
  if fits o = true ∧ bs.take n = frame o then some (o,bs.drop n) else none

theorem front_iff :
    front bs = some (o,rest) ↔ fits o = true ∧ bs = frame o ++ rest := by
  constructor
  · intro ok
    simp only [front,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,ok⟩ := ok
    split at ok
    · next check =>
      cases Option.some.inj ok
      exact ⟨check.1,by rw [← check.2,List.take_append_drop]⟩
    · contradiction
  · rintro ⟨h,rfl⟩
    simp only [front,(sized h rest).1,List.take_left,List.drop_left]
    simp only [frame,words_bytes,Option.bind_eq_bind,Option.bind_some,read_back h,h,and_self,ite_true]


def wire (xs : List Observation) := xs.flatMap frame

def encode (xs : List Observation) : Option (List Byte) :=
  if xs.all fits then some (wire xs) else none

theorem encode_iff : encode xs = some bs ↔ xs.all fits = true ∧ bs = wire xs := by
  unfold encode
  split
  · next h => simp only [h,true_and,Option.some.injEq]; exact eq_comm
  · next h => simp [h]

theorem wire_append (xs ys : List Observation) :
    wire (xs ++ ys) = wire xs ++ wire ys := List.flatMap_append

theorem bounds (ok : xs.all fits = true) :
    8 * xs.length ≤ (wire xs).length ∧ (wire xs).length ≤ 40 * xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons o xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have size := frame_size ok.1
    have tail := ih ok.2
    change 8 * (xs.length+1) ≤ (frame o ++ wire xs).length ∧
      (frame o ++ wire xs).length ≤ 40 * (xs.length+1)
    rw [List.length_append]
    omega

/-- A partial record can be deferred to the next buffer. Malformed
short input can also remain here until the next buffer or EOF. -/
def PendingBytes (bs : List Byte) := front bs = none ∧ bs.length < 40

private def loop : Nat → List Byte → List Observation →
    Option (List Observation × List Byte)
  | 0,_,_ => none
  | fuel+1,bs,acc =>
    match front bs with
    | some (o,t) => loop fuel t (o :: acc)
    | none => if bs.length < 40 then some (acc.reverse,bs) else none

private theorem sound_loop {fuel : Nat} {acc : List Observation}
    (ok : loop fuel bs acc = some (os,c)) :
    ∃ xs, os = acc.reverse ++ xs ∧ xs.all fits = true ∧
      bs = wire xs ++ c ∧ PendingBytes c := by
  induction fuel generalizing bs acc with
  | zero => contradiction
  | succ n ih =>
    rw [loop] at ok
    cases e : front bs with
    | none =>
      rw [e] at ok
      change (if bs.length < 40 then some (acc.reverse,bs) else none) = _ at ok
      split at ok
      · next lt =>
        cases Option.some.inj ok
        exact ⟨[],(List.append_nil _).symm,rfl,rfl,e,lt⟩
      · contradiction
    | some pair =>
      obtain ⟨o,t⟩ := pair
      rw [e] at ok
      obtain ⟨xs,eq,fit,w,p⟩ := ih ok
      obtain ⟨h,z⟩ := front_iff.mp e
      refine ⟨o :: xs,?_,?_,?_,p⟩
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using eq
      · rw [List.all_cons,h,fit]; rfl
      · change bs = (frame o ++ wire xs) ++ c
        rw [List.append_assoc,← w,z]

private theorem full_loop {fuel : Nat} (h : xs.all fits = true)
    (p : PendingBytes c) (hn : xs.length < fuel) (acc : List Observation) :
    loop fuel (wire xs ++ c) acc = some (acc.reverse ++ xs,c) := by
  induction xs generalizing fuel acc with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      change loop (n+1) c acc = _
      rw [loop,p.1,List.append_nil]
      exact ite_eq_left p.2
  | cons o xs ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      rw [List.all_cons,Bool.and_eq_true] at h
      change loop (n+1) ((frame o ++ wire xs) ++ c) acc = _
      rw [List.append_assoc,loop,front_iff.mpr ⟨h.1,rfl⟩]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
        using ih h.2 (Nat.lt_of_succ_lt_succ hn) (o :: acc)

/-- Tail recursive. Fuel is measured in bytes of this buffer only. -/
def chunk (bs : List Byte) := loop (bs.length+1) bs []

theorem chunk_iff : chunk bs = some (xs,c) ↔
    xs.all fits = true ∧ bs = wire xs ++ c ∧ PendingBytes c := by
  constructor
  · intro ok
    obtain ⟨zs,eq,h,w,p⟩ := sound_loop (acc := []) (fuel := bs.length+1) ok
    change xs = zs at eq
    exact eq.symm ▸ And.intro h ⟨w,p⟩
  · rintro ⟨h,rfl,p⟩
    have sz := (bounds h).1
    exact full_loop h p (by rw [List.length_append]; omega) []

/-- EOF requires an empty carry. -/
def decode (bs : List Byte) : Option (List Observation) := do
  let (xs,c) ← chunk bs
  if c = [] then some xs else none

theorem decode_iff : decode bs = some xs ↔ encode xs = some bs := by
  rw [encode_iff]
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨ys,c⟩,ok,done⟩
    change (if c = [] then some ys else none) = _ at done
    split at done
    · next eq =>
      subst c
      cases Option.some.inj done
      obtain ⟨h,w,_⟩ := chunk_iff.mp ok
      exact ⟨h,w.trans (List.append_nil _)⟩
    · contradiction
  · rintro ⟨fit,rfl⟩
    exact ⟨(xs,[]),chunk_iff.mpr ⟨fit,(List.append_nil _).symm,rfl,by decide⟩,rfl⟩


theorem append (left : decode a = some xs) (right : decode b = some ys) :
    decode (a ++ b) = some (xs ++ ys) := by
  rw [decode_iff,encode_iff] at left right ⊢
  simp only [List.all_append,left.1,right.1,wire_append,left.2,right.2,Bool.true_and,and_self]

/-- A previously emitted prefix can be discarded. Only the pending
bytes have to be passed to the next call. -/
theorem continue_iff (prev : chunk a = some (xs,c)) :
    chunk (a ++ b) = some (xs ++ ys,rest) ↔ chunk (c ++ b) = some (ys,rest) := by
  obtain ⟨fit,rfl,_⟩ := chunk_iff.mp prev
  simp only [chunk_iff,List.all_append,fit,Bool.true_and,wire_append,List.append_assoc,
    List.append_cancel_left_eq]

private theorem short (fit : fits o = true) (eq : a ++ b = frame o ++ rest)
    (lt : a.length < (frame o).length) : PendingBytes a := by
  refine ⟨?_,lt.trans_le (frame_size fit).2⟩
  cases hit : front a with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨fit',ha⟩ := front_iff.mp hit
    have same : front (a ++ b) = some (p,t ++ b) :=
      front_iff.mpr ⟨fit',by rw [ha,List.append_assoc]⟩
    rw [front_iff.mpr ⟨fit,eq⟩] at same
    cases Option.some.inj same
    rw [ha,List.length_append] at lt
    omega

private theorem cut (fit : os.all fits = true) (eq : a ++ b = wire os) :
    ∃ xs c ys, chunk a = some (xs,c) ∧ ys.all fits = true ∧
      c ++ b = wire ys ∧ os = xs ++ ys := by
  induction os generalizing a with
  | nil =>
    change a ++ b = [] at eq
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨[],[],[],rfl,rfl,rfl,rfl⟩
  | cons o os ih =>
    change a ++ b = frame o ++ wire os at eq
    by_cases lt : a.length < (frame o).length
    · have pending := short (by rw [List.all_cons,Bool.and_eq_true] at fit; exact fit.1) eq lt
      exact ⟨[],a,o :: os,chunk_iff.mpr ⟨rfl,rfl,pending⟩,fit,eq,rfl⟩
    rw [List.all_cons,Bool.and_eq_true] at fit
    have head : a.take (frame o).length = frame o := by
      rw [← List.take_append_of_le_length (l₂ := b) (by omega),eq,List.take_left]
    have splitA : a = frame o ++ a.drop (frame o).length := by
      conv => rhs; lhs; rw [← head]
      exact (List.take_append_drop _ _).symm
    have eq' : a.drop (frame o).length ++ b = wire os := by
      apply List.append_cancel_left (as := frame o)
      rw [← List.append_assoc,← splitA,eq]
    obtain ⟨xs,c,ys,prev,good,w,rfl⟩ := ih fit.2 eq'
    have one : chunk (frame o) = some ([o],[]) := by
      apply chunk_iff.mpr
      exact ⟨by simp [fit.1],by simp [wire],rfl,by decide⟩
    refine ⟨o :: xs,c,ys,?_,good,w,rfl⟩
    rw [splitA]
    exact (continue_iff one).mpr prev

/-- An arbitrary byte cut, including a cut through a ticket or digest,
has the same acceptance and the same chronological output as EOF on the
whole input. A decoder error cannot be repaired by a later chunk. -/
theorem split_iff :
    decode (a ++ b) = some os ↔
      ∃ xs c ys, chunk a = some (xs,c) ∧ decode (c ++ b) = some ys ∧ os = xs ++ ys := by
  simp only [decode_iff,encode_iff]
  constructor
  · rintro ⟨fit,w⟩
    obtain ⟨xs,c,ys,h,f,back,eq⟩ := cut fit w
    exact ⟨xs,c,ys,h,⟨f,back⟩,eq⟩
  · rintro ⟨xs,c,ys,h,⟨fit,w⟩,rfl⟩
    obtain ⟨f,rfl,_⟩ := chunk_iff.mp h
    rw [List.all_append,f,fit,wire_append,List.append_assoc,w]
    exact ⟨rfl,rfl⟩


/-- Only the absolute next record number and at most 39 pending bytes
are retained between buffers. Consumers must check EOF before accepting. -/
structure Stream where
  count : Nat
  carry : List Byte
  deriving DecidableEq

def initial : Stream := ⟨0,[]⟩

def feed (s : Stream) (more : List Byte) : Option (List Observation × Stream) := do
  let (ys,c) ← chunk (s.carry ++ more)
  some (ys,⟨s.count+ys.length,c⟩)

def finish (s : Stream) : Bool := s.carry.isEmpty

/-- Specification only. Neither history is kept by feed. -/
def Reached (bs : List Byte) (xs : List Observation) (s : Stream) :=
  chunk bs = some (xs,s.carry) ∧ s.count = xs.length

theorem empty : Reached [] [] initial := ⟨rfl,rfl⟩

variable {s t : Stream}

theorem feed_iff (prev : Reached a xs s) :
    feed s b = some (ys,t) ↔ Reached (a ++ b) (xs ++ ys) t := by
  rw [Reached,continue_iff prev.1,List.length_append,← prev.2]
  constructor
  · intro h
    simp only [feed,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨z,d⟩,ok,eq⟩ := h
    cases Option.some.inj eq
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,count⟩
    rw [feed,ok]
    change some (ys,Stream.mk (s.count+ys.length) t.carry) = _
    rw [← count]

theorem bounded (ok : feed s b = some (ys,t)) : t.carry.length < 40 := by
  simp only [feed,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,h,eq⟩ := ok
  cases Option.some.inj eq
  exact (chunk_iff.mp h).2.2.2

theorem finish_iff (prev : Reached a xs s) :
    finish s = true ↔ decode a = some xs := by
  rw [decode,prev.1]
  simp [finish]

/-- The caller may zip the returned batch with the *incoming* count.
The global record index then includes every preceding observation.
The ticket inside a Complete is preserved verbatim, even across cuts. -/
theorem absolute (prev : Reached a xs s) (step : feed s b = some (ys,t)) :
    Reached (a ++ b) (xs ++ ys) t ∧
    (xs ++ ys).zipIdx = xs.zipIdx ++ ys.zipIdx s.count ∧
    ∀ n o, ys[n]? = some o → (xs ++ ys)[s.count+n]? = some o := by
  refine ⟨(feed_iff prev).mp step,?_,?_⟩
  · rw [List.zipIdx_append,prev.2,Nat.zero_add]
  · intro n o h
    rw [prev.2,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact h

/-- Specification of the output collected from an arbitrary finite
list of chunks. The operational reader below folds each batch into a
caller-supplied accumulator instead of collecting this list. -/
def batches : Stream → List (List Byte) → Option (List Observation)
  | state,[] => if finish state then some [] else none
  | state,d :: ds => do
    let (ys,next) ← feed state d
    let zs ← batches next ds
    some (ys ++ zs)

private theorem batch_equiv {ds : List (List Byte)} (carry : PendingBytes s.carry) :
    batches s ds = some os ↔ decode (s.carry ++ ds.flatten) = some os := by
  induction ds generalizing s os with
  | nil =>
    have base : chunk s.carry = some ([],s.carry) := chunk_iff.mpr ⟨rfl,rfl,carry⟩
    simp only [List.flatten_nil,List.append_nil,batches,finish,decode,base,Option.bind_eq_bind,
      Option.bind_some,List.isEmpty_iff]
  | cons d ds ih =>
    rw [List.flatten_cons,← List.append_assoc,split_iff]
    simp only [batches,feed,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
    constructor
    · rintro ⟨⟨xs,t⟩,⟨⟨ys,c⟩,h,eq⟩,zs,run,back⟩
      cases eq
      exact ⟨ys,c,zs,h,(ih (s := ⟨s.count+ys.length,c⟩)
        (chunk_iff.mp h).2.2).mp run,back.symm⟩
    · rintro ⟨ys,c,zs,h,run,rfl⟩
      exact ⟨(ys,⟨s.count+ys.length,c⟩),⟨(ys,c),h,rfl⟩,zs,
        (ih (s := ⟨s.count+ys.length,c⟩) (chunk_iff.mp h).2.2).mpr run,rfl⟩

/-- Arbitrary chunking, including empty buffers and incomplete words.
Both rejection and acceptance agree with the full byte inverse. -/
theorem batches_iff {ds : List (List Byte)} :
    batches initial ds = some os ↔ encode os = some ds.flatten :=
  (batch_equiv (s := initial) ⟨rfl,by decide⟩).trans decode_iff

/-- An independently framed prefix of exactly n observations followed
by the specified complete record. No byte offset or row number is
inferred from a seed, nonce, worker number or event ID. -/
def At (bs : List Byte) (n : Nat) (o : Observation) : Prop :=
  ∃ a b xs rest, bs = a ++ b ∧ decode a = some xs ∧ xs.length = n ∧
    front b = some (o,rest)

theorem at_iff {n : Nat} (ok : decode bs = some os) :
    At bs n o ↔ os[n]? = some o := by
  constructor
  · rintro ⟨l,r,pre,tail,rfl,left,rfl,found⟩
    obtain ⟨f,w⟩ := encode_iff.mp (decode_iff.mp left)
    have complete : chunk l = some (pre,[]) :=
      chunk_iff.mpr ⟨f,by rw [List.append_nil,w],rfl,by decide⟩
    obtain ⟨as,c,zs,h,valid,rfl⟩ := split_iff.mp ok
    rw [complete] at h
    cases Option.some.inj h
    obtain ⟨fit,eq⟩ := encode_iff.mp (decode_iff.mp valid)
    change r = wire zs at eq
    cases zs with
    | nil =>
      rw [eq] at found
      exact absurd found (by change (none : Option (Observation × List Byte)) ≠ _; simp)
    | cons x zs =>
      rw [List.all_cons,Bool.and_eq_true] at fit
      have fr : front r = some (x,wire zs) := front_iff.mpr ⟨fit.1,eq⟩
      rw [fr] at found
      cases Option.some.inj found
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
  · intro h
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨fit,rfl⟩ := encode_iff.mp (decode_iff.mp ok)
    have split : os = os.take n ++ os[n] :: os.drop (n+1) := by
      rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
    have checks := congrArg (fun l => l.all fits) split
    change os.all fits = _ at checks
    replace checks := checks.symm.trans fit
    simp only [List.all_append,List.all_cons,Bool.and_eq_true] at checks
    refine ⟨wire (os.take n),wire (os[n] :: os.drop (n+1)),os.take n,wire (os.drop (n+1)),
      ?_,decode_iff.mpr (encode_iff.mpr ⟨checks.1,rfl⟩),?_,front_iff.mpr ⟨checks.2.1,rfl⟩⟩
    · rw [← wire_append,← split]
    · rw [List.length_take,Nat.min_eq_left (by omega)]


/-! Interface to the independent events decoder. Pass its exact result
as es. Equality to those same-run events remains a caller obligation.
No assumption about the interleaving is required to form a Capture. -/
variable {J K : Type} {game : Scenario J K} {det : Bool} {hs : List (Hint J)}
  {fs : List (Frame J)} {log : Capture} {es : List Event} {starts : List Byte}

def capture (starts : List Byte) (es : List Event) (bs : List Byte) :=
  (decode bs).bind (StartWire.capture starts es)

theorem capture_iff : capture starts es bs = some log ↔
    StartWire.inventory es.length starts = some log.starts ∧
      log.events = es ∧ encode log.obs = some bs := by
  rw [capture,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨os,h,ok⟩
    obtain ⟨i,e,rfl⟩ := StartWire.capture_iff.mp ok
    exact ⟨i,e,decode_iff.mp h⟩
  · rintro ⟨i,e,w⟩
    exact ⟨_,decode_iff.mpr w,StartWire.capture_iff.mpr ⟨i,e,rfl⟩⟩

def replay [DecidableEq J] (det : Bool) (hs : List (Hint J))
    (starts : List Byte) (es : List Event) (bs : List Byte) :=
  (decode bs).bind (StartWire.replay det hs starts es)

theorem replay_iff [DecidableEq J] :
    replay det hs starts es bs = some (log,fs) ↔
    capture starts es bs = some log ∧ Observed.validate det hs log = some fs := by
  simp only [replay,capture,Option.bind_eq_some_iff,StartWire.replay_iff]
  constructor
  · rintro ⟨os,d,c,v⟩; exact ⟨⟨os,d,c⟩,v⟩
  · rintro ⟨⟨os,d,c⟩,v⟩; exact ⟨os,d,c,v⟩

theorem joined [DecidableEq J] (ok : replay det hs starts es bs = some (log,fs)) :
    decode bs = some log.obs ∧ StartWire.replay det hs starts es log.obs = some (log,fs) := by
  obtain ⟨cap,run⟩ := replay_iff.mp ok
  obtain ⟨i,e,w⟩ := capture_iff.mp cap
  exact ⟨decode_iff.mpr w,StartWire.replay_iff.mpr
    ⟨StartWire.capture_iff.mpr ⟨i,e,rfl⟩,run⟩⟩

theorem validated [DecidableEq J]
    (keys : ∀ j, Hint.search j ∈ hs → Worker.Binding j.c game workers)
    (ok : replay det hs starts es bs = some (log,fs)) :
    StartWire.encode log.starts = some starts ∧ log.events = es ∧
    encode log.obs = some bs ∧ Evidence game det hs log fs := by
  obtain ⟨back,run⟩ := joined ok
  obtain ⟨st,ev,_,proof⟩ := StartWire.validated keys run
  exact ⟨st,ev,decode_iff.mp back,proof⟩

open Blocks.Concrete (ask gated)
open Worker.RecordedRun (packetInput)

/-- The ideal result continues to concern the compiled R7 policy. -/
theorem histories [DecidableEq J]
    (keys : ∀ j, Hint.search j ∈ hs → Worker.Binding j.c game workers)
    (ok : replay det hs starts es bs = some (log,fs)) :
    let g := gated Blocks.Concrete.Integrated.quota (Sequence.plan (policy fs) fs.length)
      (scenario game (policy fs) fs.length)
    Histories g.test g.trace g.req (ask g) g.fuel workers 54 54 5 :=
  StartWire.histories keys (joined ok).2

/-- Even when the packet payload repeats, the issue, completion and
start each have their own byte framing at the original absolute ordinal. -/
theorem physical [DecidableEq J] {n id : Nat}
    (ok : replay det hs starts es bs = some (log,fs))
    (hit : At bs n (.work (.complete id))) :
    ∃ k i base j ops turns u m p, StartWire.Matched starts hs log k i base j ops turns ∧
      base < id ∧ id < n ∧ At bs base (.start k) ∧ At bs id (.work (.probe k p)) ∧
      id = base+1+u ∧ n = base+1+m ∧ u < m ∧
      ops[u]? = some (.probe k p) ∧ ops[m]? = some (.complete id) ∧
      turns[u]? = some (packetInput p) ∧
      turns[m]? = some (.quiet p.index (.complete (1+u) p.raw.toNat p.passed)) := by
  obtain ⟨back,run⟩ := joined ok
  obtain ⟨k,i,b,j,ops,ts,u,m,p,h,lt,lt',st,issue,rest⟩ :=
    StartWire.physical run ((at_iff back).mp hit)
  exact ⟨k,i,b,j,ops,ts,u,m,p,h,lt,lt',(at_iff back).mpr st,(at_iff back).mpr issue,rest⟩


/-- Bounded-memory I/O wrapper for a stable regular file. The pure sink
receives the absolute index of its first record and may keep just its
own summary. Only the final result, after checking the byte count and
the empty carry, is usable. I/O failures propagate to the caller. -/
def foldFile {α : Type} (path : System.FilePath) (buffer : USize) (init : α)
    (sink : α → Nat → List Observation → Option α) : IO (Option (α × Nat)) := do
  if buffer = 0 then return none
  let size := (← path.metadata).byteSize.toNat
  IO.FS.withFile path .read fun handle => do
    let mut state := initial
    let mut acc := init
    let mut pos := 0
    for _ in [:size+1] do
      let data ← handle.read buffer
      if data.isEmpty then
        if pos = size ∧ finish state = true then return some (acc,state.count)
        return none
      pos := pos + data.size
      if pos > size then return none
      let some (batch,next) := feed state (data.data.toList.map UInt8.toBitVec) | return none
      let some newAcc := sink acc state.count batch | return none
      acc := newAcc
      state := next
    return none

namespace Controls

/-- Deliberately only wire data. Exercise every tag, simultaneous starts,
u32 limits, high u64 limbs, the sentinel and a ticket above 2^32. -/
def edge : List Observation :=
  [.start 4294967295,.start 1,
   .work (.poll 4294967295 4294967295 4294967296 18446744073709551615),
   .work (.publish 1 7 8589934597 4294967296),
   .work (.probe 1 ⟨7,5,2,42,true⟩),.work (.complete 4294967313),
   .event 4294967295,.digest 4294967295 [0,1,2,3,4,5,6,7]]

def vector : List Byte := bytesOf [
    0,4294967295, 0,1,
    1,4294967295,4294967295,0,1,4294967295,4294967295,
    2,1,7,5,2,0,1,
    3,1,7,5,2,42,1,
    4,17,1, 5,4294967295, 6,4294967295,0,1,2,3,4,5,6,7]

theorem positive : decode vector = some edge ∧ encode edge = some vector := by
  have ok : encode edge = some vector := by decide +kernel
  exact ⟨decode_iff.mpr ok,ok⟩

theorem refused :
    encode [.start (2^32)] = none ∧
    encode [.work (.publish 0 (2^32) 0 0)] = none ∧
    encode [.work (.poll 0 0 0 (2^64))] = none ∧
    encode [.work (.complete (2^64))] = none ∧
    encode [.digest 0 [0,1,2,3,4,5,6]] = none ∧
    decode (bytesOf [3,0,0,0,0,0,2]) = none ∧
    decode (bytesOf [4,7]) = none ∧
    decode (bytesOf [6,0,1,2,3,4,5,6,7]) = none ∧
    decode (bytesOf [7,0]) = none ∧
    decode (bytesOf [256,0]) = none ∧
    decode (bytesOf [0,0] ++ [0]) = none := by
  decide +kernel

end Controls


/-! Public FF09_TEST_PACKET_EXPORT in transcript/tests/pow_audit.rs,
observe_packets, with unwinding. Two identical 9-bit searches, with a
caught failed verifier call between them. This is a standalone test.

Observations SHA-256 8cc4d5626e1c0025dbddb11ae75c48909dfe55c46b4d6f56a994239b7da32337.
Starts SHA-256 24677659d25bbeb24a18c32db23926c6c5656fbca989cd60433132ecf329af20.
The file comparison checks all bytes, including the issue flags, tags,
and the absolute ticket on each completion. The typed events are an
input to the join and must agree with the independent event decoder.
-/
namespace Sample
open Worker.RecordedRun (Input)
open Blocks.Concrete.ProbePacket (Packet)

/-- Identical candidate words in each of the two recorded searches. -/
def raw : Words := [
  2339140275,2196972081,2909118491,1590413711,2334153448,4269582008,3485812601,2677657643,1098034289,
  2499503067,3687815736,1689174827,677280790,2222366481,456846043,4155536587,3338451373,1180533175,
  4057361697,3390658072,764034975,3714195394,108480346,2169011418,804750286,2449007545,58111178,
  2529336937,3788307996,2351010509,1786665676,1299642936,1864762361,3942662694,3030439220,2982972312,
  2574097997,1948543215,1109366205,2951667149,2935326955,1334831042,99017769,904196722,4293930477,
  2428737887,2404447936,2755227454,806414603,4010022603,2740012105,2519394684,581628090,2600733821,
  2640386014,3854089558,3931188023,573459564,2194275765,280000903,3004026276,391298727,3366532447,
  3128325080,3702850366,716982743,1989628885,261609100,2478754959,486641956,57958104,3491697373,
  1998191302,2346936362,2031409583,3356121882,1260982542,2929605670,4194209351,2829096905,3838369774,
  2290510158,2132545911,2338789222,2734620226,1357133780,2166708569,1695299602,3163779231,421755360,
  111987657,3923501358,3367718741,3217340481,2860584848,3284490356,2810556344,278431349,2191753747,
  3071787819,3501350243,434873340,1303068327,2316457483,1179385783,2558177276,3670474962,719129022,
  3769905022,3325586874,2994067944,3037842202,772593543,4966040]

def winning : Words :=
  [4966040,1954189278,2753776321,2479745430,3342217874,2016955514,954415533,3308926237]

def rejected : Words :=
  [2339140275,604961650,2089503491,11254992,1220211231,3975477806,688527863,1899554076]

def packet (i : Nat) (w : Word) : Packet := ⟨0,BitVec.ofNat 32 i,0,w,i == 113⟩

def ops (sid base : Nat) : List Op :=
  raw.zipIdx.flatMap fun z =>
    [.probe sid (packet z.2 z.1),.complete (base+1+2*z.2)]

def turns : List Input :=
  raw.zipIdx.flatMap fun z =>
    [.issue 0 z.2 z.1.toNat,.quiet 0 (.complete (1+2*z.2) z.1.toNat (z.2 == 113))]

def run (sid base e : Nat) : List Observation :=
  .start sid :: ((ops sid base).map Observation.work ++
    [.event e,.digest e winning,.event (e+1)])

def observations : List Observation :=
  run 0 0 0 ++ [.event 2,.digest 2 rejected] ++ run 1 234 3

def bytes := wire observations

def seed : Words := [0,1,2,3,4,5,6,7]

def startBytes : List Byte := bytesOf
  ([0] ++ seed ++ [9,1,0,1,1] ++ seed ++ [9,1,3,4])

def events : List Event :=
  [.verification seed 113 9,.search seed 9 [114] [some 113] 113,
   .verification seed 0 9,
   .verification seed 113 9,.search seed 9 [114] [some 113] 113]

def trace : Capture :=
  ⟨[⟨seed,9,1,some 0,some 1⟩,⟨seed,9,1,some 3,some 4⟩],events,observations⟩

theorem decoded : decode bytes = some observations :=
  decode_iff.mpr (encode_iff.mpr ⟨by decide +kernel,rfl⟩)

theorem lengths :
    raw.length = 114 ∧ observations.length = 466 ∧
    (wire (run 0 0 0)).length = 4624 ∧
    (wire [Observation.event 2,.digest 2 rejected]).length = 48 ∧
    (wire (run 1 234 3)).length = 4624 ∧ bytes.length = 9296 := by
  decide +kernel

theorem assembled :
    capture startBytes events bytes = some trace ∧
    StartWire.eventCheck startBytes events = some trace.starts := by
  have pairs : StartWire.eventCheck startBytes events = some trace.starts := by decide +kernel
  exact ⟨capture_iff.mpr ⟨(StartWire.eventCheck_iff.mp pairs).1,rfl,decode_iff.mp decoded⟩,pairs⟩

/-- Actual R7 worker projection from the two unfiltered slices. The
absolute tickets differ. The local worker inputs agree, including every
failed probe and its completion. -/
theorem scans :
    scan 0 0 1 [] (body observations.tail) = some turns ∧
    scan 1 234 1 [] (body (observations.drop 235)) = some turns := by
  decide +kernel

theorem projects :
    Projects 0 0 1 [] (body observations.tail) turns ∧
    Projects 1 234 1 [] (body (observations.drop 235)) turns :=
  ⟨projection scans.1,projection scans.2⟩

theorem tickets :
    let a := body observations.tail
    let b := body (observations.drop 235)
    (Observed.completions a).Nodup ∧ (Observed.completions a).Perm (issues 1 a) ∧
    (Observed.completions b).Nodup ∧ (Observed.completions b).Perm (issues 235 b) :=
  ⟨projects.1.tickets.1,projects.1.tickets.2,projects.2.tickets⟩

theorem occurrences :
    At bytes 0 (.start 0) ∧ At bytes 234 (.start 1) ∧
    At bytes 227 (.work (.probe 0 (packet 113 4966040))) ∧
    At bytes 228 (.work (.complete 227)) ∧
    At bytes 461 (.work (.probe 1 (packet 113 4966040))) ∧
    At bytes 462 (.work (.complete 461)) ∧
    At bytes 230 (.digest 0 winning) ∧ At bytes 464 (.digest 3 winning) ∧
    At bytes 1 (.work (.probe 0 (packet 0 2339140275))) ∧
    At bytes 232 (.event 2) ∧ At bytes 233 (.digest 2 rejected) ∧
    events[2]? = some (.verification seed 0 9) := by
  simp only [at_iff decoded]
  decide +kernel

/-- Compare both physical packet slices to the complete reports. All
threshold tests here are on recorded u32 words. These equalities do
not supply a source preimage or establish how the words were produced. -/
theorem reports :
    let a := packets (body observations.tail)
    let b := packets (body (observations.drop 235))
    a = b ∧ a.length = 114 ∧
    a.zipIdx.all (fun z => decide (z.1.index = 0 ∧ z.1.value = z.2 ∧
      z.1.passed = decide (z.1.raw.toNat < 2^23))) = true ∧
    events[1]? = some (.search seed 9 [a.length] (Observed.passing 1 a) 113) ∧
    events[4]? = some (.search seed 9 [b.length] (Observed.passing 1 b) 113) ∧
    rejected[0].toNat ≥ 2^23 ∧ winning[0].toNat < 2^23 := by
  decide +kernel

/-- The first issue of start zero is a legitimate u64 to encode, but
substituting that ticket at the second start fails the worker scan. -/
theorem stale :
    decode (wire (observations.set 236 (.work (.complete 1)))) =
      some (observations.set 236 (.work (.complete 1))) ∧
    scan 1 234 1 [] (body ((observations.set 236 (.work (.complete 1))).drop 235)) = none := by
  exact ⟨decode_iff.mpr (encode_iff.mpr ⟨by decide +kernel,rfl⟩),by decide +kernel⟩


/-- The check uses the independent event array and compares every
observation, in addition to checking the start sidecar. -/
def compare (st : List Byte) (es : List Event) (obs : List Byte) :=
  decide (st = startBytes) && decide (capture st es obs = some trace) &&
    decide (StartWire.eventCheck st es = some trace.starts)

theorem compare_iff :
    compare starts es bs = true ↔ starts = startBytes ∧ es = events ∧ bs = bytes := by
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨eq,ok⟩,_⟩
    obtain ⟨_,ev,w⟩ := capture_iff.mp ok
    exact ⟨eq,ev.symm,(encode_iff.mp w).2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨⟨rfl,assembled.1⟩,assembled.2⟩

/-- Supply the events.bin decoder separately, with no event-format
assumptions baked into observation parsing. -/
def checkFiles (readEvents : List Byte → Option (List Event)) (st ev obs : List Byte) :=
  match readEvents ev with
  | some es => compare st es obs
  | none => false

theorem checkFiles_iff {readEvents : List Byte → Option (List Event)} {ev : List Byte} :
    checkFiles readEvents starts ev bs = true ↔
      starts = startBytes ∧ readEvents ev = some events ∧ bs = bytes := by
  cases h : readEvents ev <;> simp [checkFiles,h,compare_iff]

/-- The file checks discharge the capture premise. Full replay still
needs the actual search jobs, verifier visit and deterministic setting. -/
theorem remaining [DecidableEq J] {readEvents : List Byte → Option (List Event)}
    {ev : List Byte} (ok : checkFiles readEvents starts ev bs = true) :
    readEvents ev = some events ∧ capture starts events bs = some trace ∧
    (replay det hs starts events bs = some (trace,fs) ↔
      Observed.validate det hs trace = some fs) := by
  obtain ⟨rfl,h,rfl⟩ := checkFiles_iff.mp ok
  exact ⟨h,assembled.1,by rw [replay_iff,and_iff_right assembled.1]⟩

private def load (path : System.FilePath) : IO (List Byte) := do
  return (← IO.FS.readBinFile path).data.toList.map UInt8.toBitVec

/-- For the small public fixture only. Use the checked event result
as the second argument. The constant events allows a separate test of
the other two files before the events decoder is integrated. -/
def replayFiles (dir : System.FilePath) (es : List Event) : IO Bool := do
  let st ← load (dir / "starts.bin")
  let obs ← load (dir / "observations.bin")
  return compare st es obs && decide (encode observations = some obs)

/-- Exercise the file reader against the public fixture in bounded
batches, checking each batch at its absolute ordinal. -/
def streamed (path : System.FilePath) (size : USize) : IO Bool := do
  let result ← foldFile path size observations fun todo base batch =>
    if base + todo.length = observations.length ∧ todo.take batch.length = batch then
      some (todo.drop batch.length)
    else none
  return decide (result = some ([],466))

end Sample

#print axioms fits
#print axioms words
#print axioms frame
#print axioms frame_size
#print axioms front
#print axioms front_iff
#print axioms wire
#print axioms encode
#print axioms encode_iff
#print axioms wire_append
#print axioms bounds
#print axioms PendingBytes
#print axioms chunk
#print axioms chunk_iff
#print axioms decode
#print axioms decode_iff
#print axioms append
#print axioms continue_iff
#print axioms split_iff
#print axioms Stream
#print axioms initial
#print axioms feed
#print axioms finish
#print axioms Reached
#print axioms empty
#print axioms feed_iff
#print axioms bounded
#print axioms finish_iff
#print axioms absolute
#print axioms batches
#print axioms batches_iff
#print axioms At
#print axioms at_iff
#print axioms capture
#print axioms capture_iff
#print axioms replay
#print axioms replay_iff
#print axioms joined
#print axioms validated
#print axioms histories
#print axioms physical
#print axioms foldFile
#print axioms Controls.edge
#print axioms Controls.vector
#print axioms Controls.positive
#print axioms Controls.refused
#print axioms Sample.raw
#print axioms Sample.winning
#print axioms Sample.rejected
#print axioms Sample.packet
#print axioms Sample.ops
#print axioms Sample.turns
#print axioms Sample.run
#print axioms Sample.observations
#print axioms Sample.bytes
#print axioms Sample.seed
#print axioms Sample.startBytes
#print axioms Sample.events
#print axioms Sample.trace
#print axioms Sample.decoded
#print axioms Sample.lengths
#print axioms Sample.assembled
#print axioms Sample.scans
#print axioms Sample.projects
#print axioms Sample.tickets
#print axioms Sample.occurrences
#print axioms Sample.reports
#print axioms Sample.stale
#print axioms Sample.compare
#print axioms Sample.compare_iff
#print axioms Sample.checkFiles
#print axioms Sample.checkFiles_iff
#print axioms Sample.remaining
#print axioms Sample.replayFiles
#print axioms Sample.streamed

end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.ObservationWire
