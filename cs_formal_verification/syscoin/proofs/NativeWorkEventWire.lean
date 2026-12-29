import NativeWorkStartWire
import NativeWorkFixedExecution
import NativeWorkSuffixWire

/-!
The bare events.bin stream from ProbeCapture::write_records
(transcript/src/pow/audit/packets.rs, round12, lines 197–241).
The two event kinds have different field orders. Counts refer only to
workers. There is no count of events, end marker or success bit here.

Only encode/decode and their array adapters are stream codecs. The word
constructors describe layout even for out-of-range mathematical inputs.
Start metadata, observation grammar, source binding and the caller scan
are separate checks. The streams must come from one complete capture,
including successful writes and flushes.
-/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.EventWire
open Observed
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes bytes_words)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash
open Blocks.Concrete.SuffixWire (nonce nonce_iff toArray bytes_toArray toArray_bytes)

variable {e : Event} {es : List Event} {ws rest : Words} {bs : List Byte}
  {ns : List Nat} {ps : List (Option Nat)} {count i n : Nat} {p : Option Nat}

private def lo (x : Nat) : Word := BitVec.ofNat 32 x
private def hi (x : Nat) : Word := BitVec.ofNat 32 (x / 2^32)

private theorem narrow {x : Nat} (h : x < 2^32) : (lo x).toNat = x := by
  rw [lo,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem back (w : Word) : lo w.toNat = w := by simp [lo]

private theorem join64 (u : UInt64) : nonce (lo u.toNat) (hi u.toNat) = u :=
  (nonce_iff _ _ _).mpr ⟨rfl,rfl⟩

private theorem joinNat {x : Nat} (h : x < 2^64) :
    (nonce (lo x) (hi x)).toNat = x :=
  congrArg UInt64.toNat (join64 (UInt64.ofNatLT x h))

private theorem halves (a b : Word) :
    lo (nonce a b).toNat = a ∧ hi (nonce a b).toNat = b :=
  (nonce_iff a b _).mp rfl

/-- Includes all lanes, even a successful pass that lost publication. -/
def worker (x : Nat) (y : Option Nat) : Words :=
  [lo x,hi x,if y.isSome then 1 else 0,lo (y.getD 0),hi (y.getD 0)]

def workersFit (xs : List Nat) (ys : List (Option Nat)) : Bool :=
  decide (xs.length = ys.length) && xs.all (fun x => decide (x < 2^64)) &&
    ys.all (fun y => decide (y.getD 0 < 2^64))

def lanes (xs : List Nat) (ys : List (Option Nat)) : Words :=
  (xs.zip ys).flatMap fun xy => worker xy.1 xy.2

private theorem fit_cons {x : Nat} {y : Option Nat} :
    workersFit (x::ns) (y::ps) = true ↔
      x < 2^64 ∧ y.getD 0 < 2^64 ∧ workersFit ns ps = true := by
  simp only [workersFit,List.length_cons,Nat.succ.injEq,List.all_cons,Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,b,c⟩,d,f⟩ => ⟨b,d,⟨a,c⟩,f⟩,fun ⟨b,d,⟨a,c⟩,f⟩ => ⟨⟨a,b,c⟩,d,f⟩⟩

private theorem lengths (h : workersFit ns ps = true) : ns.length = ps.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- An absent nonce has a unique zero payload. Present zero is distinct. -/
def readPass (tag a b : Word) : Option (Option Nat) :=
  if tag = 0 then (if a = 0 ∧ b = 0 then some none else none)
  else if tag = 1 then some (some (nonce a b).toNat) else none

theorem absent_iff (a b : Word) : readPass 0 a b = some none ↔ a = 0 ∧ b = 0 := by
  simp [readPass]

theorem bad_absence {a b : Word} (h : a ≠ 0 ∨ b ≠ 0) : readPass 0 a b = none := by
  have ne : ¬(a = 0 ∧ b = 0) := fun ⟨x,y⟩ => h.elim (· x) (· y)
  rw [readPass,ite_eq_left rfl,ite_eq_right ne]

private theorem pass_put (y : Option Nat) (h : y.getD 0 < 2^64) :
    readPass (if y.isSome then 1 else 0) (lo (y.getD 0)) (hi (y.getD 0)) = some y := by
  cases y with
  | none => rfl
  | some k =>
    change some (some (nonce (lo k) (hi k)).toNat) = some (some k)
    rw [joinNat (x := k) h]

attribute [local irreducible] nonce

private def PassAt (tag a b : Word) (q : Option Nat) : Prop :=
  q.getD 0 < 2^64 ∧ (if q.isSome then (1 : Word) else 0) = tag ∧
    lo (q.getD 0) = a ∧ hi (q.getD 0) = b

private theorem pass0 : PassAt 0 0 0 none :=
  ⟨Nat.two_pow_pos 64,rfl,rfl,rfl⟩

private theorem pass1 (u : UInt64) (a b : Word)
    (h : lo u.toNat = a ∧ hi u.toNat = b) : PassAt 1 a b (some u.toNat) :=
  ⟨UInt64.toNat_lt u,rfl,h⟩

private theorem pass_read {tag a b : Word} (h : readPass tag a b = some p) :
    PassAt tag a b p := by
  by_cases ht : tag = 0
  · subst tag
    simp only [readPass,ite_true,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact pass0
  · simp only [readPass,ht,ite_false,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact pass1 _ a b (halves a b)

/-- Recursion consumes a row before decrementing. A large declared count
on short input cannot trigger allocation of the declared number of lanes. -/
def readLanes : Nat → Words → Option (List Nat × List (Option Nat) × Words)
  | 0, w => some ([],[],w)
  | k+1, a::b::t::c::d::w => do
    let y ← readPass t c d
    let (xs,ys,r) ← readLanes k w
    return ((nonce a b).toNat::xs,y::ys,r)
  | _+1, _ => none

theorem readLanes_put (ok : workersFit ns ps = true) (r : Words) :
    readLanes ns.length (lanes ns ps ++ r) = some (ns,ps,r) := by
  induction ns generalizing ps with
  | nil =>
    have h := lengths ok
    cases ps with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ps with
    | nil => have h := lengths ok; contradiction
    | cons y ys =>
      obtain ⟨hx,hy,h⟩ := fit_cons.mp ok
      change readLanes (xs.length+1) (lo x :: hi x :: _ :: _ :: _ :: (lanes xs ys ++ r)) = _
      rw [readLanes,pass_put y hy,ih h,joinNat hx]
      rfl

theorem readLanes_exact (h : readLanes count ws = some (ns,ps,rest)) :
    ns.length = count ∧ workersFit ns ps = true ∧ ws = lanes ns ps ++ rest := by
  induction count generalizing ws ns ps with
  | zero =>
    rw [readLanes] at h
    cases h
    exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    match ws with
    | a::b::t::c::d::w =>
      rw [readLanes] at h
      obtain ⟨y,hy,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨xs,ys,r⟩,sub,eq⟩ := Option.bind_eq_some_iff.mp more
      change some ((nonce a b).toNat::xs,y::ys,r) = _ at eq
      cases eq
      obtain ⟨len,ok,hx⟩ := ih sub
      obtain ⟨hp,tag,c₁,d₁⟩ := pass_read hy
      refine ⟨congrArg Nat.succ len,fit_cons.mpr ⟨(nonce a b).toNat_lt,hp,ok⟩,?_⟩
      change _ = lo (nonce a b).toNat :: hi (nonce a b).toNat ::
        (if y.isSome then 1 else 0) :: lo (y.getD 0) :: hi (y.getD 0) :: (lanes xs ys ++ rest)
      rw [(halves a b).1,(halves a b).2,tag,c₁,d₁,hx]
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => cases h

/-- The Rust u64 fields of verification and winner are already UInt64.
The seed in the Lean capture is a list, so its exact width is checked. -/
def fits : Event → Bool
  | .verification s _ b => decide (s.length = 8 ∧ b < 2^32)
  | .search s b xs ys _ =>
    decide (s.length = 8 ∧ b < 2^32 ∧ xs.length < 2^32) && workersFit xs ys

theorem fits_search_iff {s : Words} {bits : Nat} {win : UInt64} :
    fits (.search s bits ns ps win) = true ↔
      (s.length = 8 ∧ bits < 2^32 ∧ ns.length < 2^32) ∧
      ns.length = ps.length ∧ (∀ x ∈ ns, x < 2^64) ∧ (∀ y ∈ ps, y.getD 0 < 2^64) := by
  simp only [fits,workersFit,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem fits_verification_iff {s : Words} {bits : Nat} {v : UInt64} :
    fits (.verification s v bits) = true ↔ s.length = 8 ∧ bits < 2^32 :=
  by simp only [fits,decide_eq_true_eq]

def record : Event → Words
  | .verification s v b => 0 :: (s ++ [lo v.toNat,hi v.toNat,lo b])
  | .search s b xs ys v =>
    1 :: (s ++ (lo b :: lo v.toNat :: hi v.toNat :: lo xs.length :: lanes xs ys))

/-- Consume the indicated event only. The remainder is returned untouched. -/
def readOne : Words → Option (Event × Words)
  | [] => none
  | t::w =>
    let s := w.take 8
    if s.length = 8 then
      match w.drop 8 with
      | x::y::z::r =>
        if t = 0 then some (.verification s (nonce x y) z.toNat,r)
        else if t = 1 then
          match r with
          | [] => none
          | k::u => do
            let (xs,ys,v) ← readLanes k.toNat u
            return (.search s x.toNat xs ys (nonce y z),v)
        else none
      | _ => none
    else none

theorem readOne_put (ok : fits e = true) (r : Words) :
    readOne (record e ++ r) = some (e,r) := by
  cases e with
  | verification s v b =>
    obtain ⟨hs,hb⟩ := of_decide_eq_true ok
    simp only [record,List.cons_append,List.append_assoc,readOne,List.take_left' hs,
      List.drop_left' hs,hs,ite_true,List.nil_append,join64,narrow hb]
  | search s b xs ys v =>
    obtain ⟨h,hfit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hs,hb,hx⟩ := of_decide_eq_true h
    simp only [record,List.cons_append,List.append_assoc,readOne,List.take_left' hs,
      List.drop_left' hs,hs,ite_true,show (1 : Word) ≠ 0 by decide,ite_false,
      narrow hx,readLanes_put hfit,join64,narrow hb]
    rfl

theorem readOne_exact (h : readOne ws = some (e,rest)) :
    fits e = true ∧ ws = record e ++ rest := by
  cases ws with
  | nil => contradiction
  | cons t w =>
    have splitW := (List.take_append_drop 8 w).symm
    simp only [readOne] at h
    split at h
    · rename_i len
      split at h
      · rename_i x y z r eq
        rw [eq] at splitW
        split at h
        · subst t
          cases h
          exact ⟨decide_eq_true ⟨len,z.isLt⟩,by
            simp only [record,List.cons_append,List.append_assoc,List.nil_append,back,
              (halves x y).1,(halves x y).2]
            exact congrArg (List.cons _) splitW⟩
        · split at h
          · subst t
            cases r with
            | nil => contradiction
            | cons k u =>
              obtain ⟨⟨xs,ys,v⟩,sub,res⟩ := Option.bind_eq_some_iff.mp h
              change some (Event.search _ _ xs ys _,v) = some (e,rest) at res
              cases res
              obtain ⟨size,ok,same⟩ := readLanes_exact sub
              refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨len,x.isLt,by
                rw [size]; exact k.isLt⟩,ok⟩,?_⟩
              simp only [record,List.cons_append,List.append_assoc,size,back,
                (halves y z).1,(halves y z).2]
              rw [same] at splitW
              exact congrArg (List.cons _) splitW
          · contradiction
      · contradiction
    · contradiction

/-- The fuel is an upper bound in words. The accumulator keeps stream
decoding tail recursive. Individual lane rows use their own count. -/
def scan : Nat → Words → List Event → Option (List Event)
  | _, [], acc => some acc.reverse
  | 0, _::_, _ => none
  | k+1, t::w, acc => do
    let (a,r) ← readOne (t::w)
    scan k r (a::acc)

def stream (xs : List Event) : Words := xs.flatMap record

private theorem nonempty (a : Event) (r : Words) : record a ++ r ≠ [] := by
  cases a <;> simp [record]

private theorem scan_exact {k : Nat} {acc : List Event} (ok : scan k ws acc = some es) :
    ∃ ys, ys.all fits = true ∧ ws = stream ys ∧ es = acc.reverse ++ ys := by
  induction k generalizing ws acc with
  | zero =>
    cases ws with
    | nil => cases ok; exact ⟨[],rfl,rfl,(List.append_nil _).symm⟩
    | cons => contradiction
  | succ k ih =>
    cases ws with
    | nil => cases ok; exact ⟨[],rfl,rfl,(List.append_nil _).symm⟩
    | cons x xs =>
      rw [scan] at ok
      obtain ⟨⟨a,r⟩,h,sub⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ha,same⟩ := readOne_exact h
      obtain ⟨ys,good,tail,eq⟩ := ih sub
      refine ⟨a::ys,by simp only [List.all_cons,ha,good,Bool.and_self],?_,?_⟩
      · rw [same,tail]; rfl
      · rw [eq,List.reverse_cons,List.append_assoc]; rfl

private theorem scan_put {k : Nat} (ok : es.all fits = true)
    (space : (stream es).length ≤ k) (acc : List Event) :
    scan k (stream es) acc = some (acc.reverse ++ es) := by
  induction es generalizing k acc with
  | nil => cases k <;> simp [stream,scan]
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := Bool.and_eq_true_iff.mp ok
    have pos := List.length_pos_iff.mpr (nonempty a [])
    rw [List.append_nil] at pos
    change (record a ++ stream xs).length ≤ k at space
    rw [List.length_append] at space
    cases k with
    | zero => omega
    | succ k =>
      have one := readOne_put ha (stream xs)
      change scan (k+1) (record a ++ stream xs) _ = _
      generalize hh : record a ++ stream xs = w at one ⊢
      cases w with
      | nil => exact (nonempty _ _ hh).elim
      | cons x w =>
        rw [scan,one]
        change scan k (stream xs) (a::acc) = _
        rw [ih hxs (by omega),List.reverse_cons,List.append_assoc]
        rfl

theorem scan_iff : scan ws.length ws [] = some es ↔ es.all fits = true ∧ ws = stream es := by
  constructor
  · intro h
    obtain ⟨ys,ok,same,rfl⟩ := scan_exact h
    exact ⟨ok,same⟩
  · rintro ⟨ok,rfl⟩
    exact scan_put ok (Nat.le_refl _) []

/-- The encoder rejects the entire list on the first unrepresentable row. -/
def encode (xs : List Event) : Option (List Byte) :=
  if xs.all fits then some (bytesOf (stream xs)) else none

def decode (raw : List Byte) : Option (List Event) := do
  let w ← Blocks.Concrete.ReleaseStream.le32 raw
  scan w.length w []

theorem encode_iff : encode es = some bs ↔ es.all fits = true ∧ bytesOf (stream es) = bs := by
  simp only [encode,Option.ite_none_right_eq_some,Option.some.injEq]

theorem overflow : encode es = none ↔ ∃ a ∈ es, fits a = false := by
  simp [encode,List.all_eq_true]

theorem decode_iff : decode bs = some es ↔ encode es = some bs := by
  rw [encode_iff]
  simp only [decode,Blocks.Concrete.ReleaseStream.le32_eq,Option.bind_eq_bind,
    Option.bind_eq_some_iff,scan_iff]
  constructor
  · rintro ⟨w,h,ok,rfl⟩
    exact ⟨ok,bytes_words h⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,words_bytes _,ok,rfl⟩

theorem roundtrip (ok : es.all fits = true) :
    decode (bytesOf (stream es)) = some es :=
  decode_iff.mpr (encode_iff.mpr ⟨ok,rfl⟩)

def encodeFile (xs : List Event) := (encode xs).map toArray
def decodeFile (b : ByteArray) := decode (Blocks.Concrete.ArchiveReader.bytes b)

theorem file_iff {b : ByteArray} : decodeFile b = some es ↔ encodeFile es = some b := by
  rw [decodeFile,decode_iff,encodeFile,Option.map_eq_some_iff]
  constructor
  · intro h; exact ⟨_,h,toArray_bytes _⟩
  · rintro ⟨xs,h,rfl⟩
    rw [bytes_toArray]
    exact h

private theorem byte_len (w : Words) : (bytesOf w).length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem byte_app (a b : Words) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b :=
  List.flatMap_append

theorem lane_width (h : workersFit ns ps = true) : (lanes ns ps).length = 5 * ns.length := by
  induction ns generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    cases ps with
    | nil => have he := lengths h; contradiction
    | cons y ys =>
      change (worker x y ++ lanes xs ys).length = _
      rw [List.length_append,show (worker x y).length = 5 from rfl,
        ih (fit_cons.mp h).2.2,List.length_cons,Nat.mul_succ,Nat.add_comm]

def width : Event → Nat
  | .verification .. => 12
  | .search _ _ xs _ _ => 13 + 5 * xs.length

theorem record_width (ok : fits e = true) : (record e).length = width e := by
  cases e with
  | verification s v b =>
    simp only [record,List.length_cons,List.length_append,List.length_nil,
      (of_decide_eq_true ok).1,width]
  | search s b xs ys v =>
    obtain ⟨h,f⟩ := Bool.and_eq_true_iff.mp ok
    simp only [record,List.length_cons,List.length_append,(of_decide_eq_true h).1,
      lane_width f,width]
    omega

/-- Event positions count all earlier records, including verifier-only events. -/
def offset (xs : List Event) (k : Nat) := 4 * (stream (xs.take k)).length

theorem occurrence (ok : decode bs = some es) (hit : es[i]? = some e) :
    fits e = true ∧ (bs.drop (offset es i)).take (4 * width e) = bytesOf (record e) := by
  obtain ⟨fit,rfl⟩ := encode_iff.mp (decode_iff.mp ok)
  have he := List.all_eq_true.mp fit _ (List.mem_of_getElem? hit)
  refine ⟨he,?_⟩
  have split : stream es = stream (es.take i) ++ record e ++ stream (es.drop (i+1)) := by
    have drop : es.drop i = e :: es.drop (i+1) := by
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
      rw [List.drop_eq_getElem_cons lt,eq]
    have eq := List.take_append_drop i es
    rw [drop] at eq
    have same := congrArg stream eq.symm
    simpa only [stream,List.flatMap_append,List.flatMap_cons,List.append_assoc] using same
  rw [split,List.append_assoc,byte_app,offset,← byte_len,List.drop_left,byte_app,
    ← record_width he,← byte_len,List.take_left]

/-- Exact paired positions of prefix and passing nonce. No filtering by winner. -/
theorem lane_at (hx : ns[i]? = some n) (hy : ps[i]? = some p) :
    ((lanes ns ps).drop (5*i)).take 5 = worker n p := by
  induction i generalizing ns ps with
  | zero =>
    cases ns <;> cases ps <;> simp only [List.getElem?_nil,List.getElem?_cons_zero] at hx hy
      <;> first | contradiction | (cases hx; cases hy; rfl)
  | succ i ih =>
    cases ns with
    | nil => contradiction
    | cons x xs =>
      cases ps with
      | nil => contradiction
      | cons y ys =>
        rw [Nat.mul_succ,Nat.add_comm]
        change ((worker x y ++ lanes xs ys).drop (5 + 5*i)).take 5 = _
        rw [← List.drop_drop, List.drop_left' (show (worker x y).length = 5 from rfl)]
        exact ih hx hy

private theorem lane_slice (hx : ns[i]? = some n) (hy : ps[i]? = some p) :
    ((bytesOf (lanes ns ps)).drop (20*i)).take 20 = bytesOf (worker n p) := by
  induction i generalizing ns ps with
  | zero =>
    cases ns <;> cases ps <;> simp only [List.getElem?_nil,List.getElem?_cons_zero] at hx hy
      <;> first | contradiction | (cases hx; cases hy)
    rename_i xs ys
    change (bytesOf (worker n p ++ lanes xs ys)).take 20 = _
    rw [byte_app,List.take_left' (show (bytesOf (worker n p)).length = 20 from rfl)]
  | succ i ih =>
    cases ns with
    | nil => contradiction
    | cons x xs =>
      cases ps with
      | nil => contradiction
      | cons y ys =>
        rw [Nat.mul_succ,Nat.add_comm]
        change ((bytesOf (worker x y ++ lanes xs ys)).drop (20 + 20*i)).take 20 = _
        rw [byte_app,← List.drop_drop,
          List.drop_left' (show (bytesOf (worker x y)).length = 20 from rfl)]
        exact ih hx hy

/-- Direct access to all 20 bytes of any worker by event and worker
ordinal. The offset skips the 13-word header and exactly i earlier lanes. -/
theorem worker_at {s : Words} {bits k : Nat} {win : UInt64}
    (ok : decode bs = some es) (hit : es[k]? = some (.search s bits ns ps win))
    (hx : ns[i]? = some n) (hy : ps[i]? = some p) :
    (bs.drop (offset es k + (52 + 20*i))).take 20 = bytesOf (worker n p) := by
  obtain ⟨fit,part⟩ := occurrence ok hit
  have len := (fits_search_iff.mp fit).1.1
  let front : Words := 1 :: (s ++ [lo bits,lo win.toNat,hi win.toNat,lo ns.length])
  have header : (bytesOf front).length = 52 := by
    rw [byte_len]
    simp [front,len]
  have layout : record (.search s bits ns ps win) = front ++ lanes ns ps := by
    simp only [record,front,List.cons_append,List.append_assoc,List.nil_append]
  rw [layout,byte_app] at part
  have bound := (List.getElem?_eq_some_iff.mp hx).choose
  have room : 52 + 20*i + 20 ≤ 4 * width (.search s bits ns ps win) := by
    rw [width]; omega
  rw [← List.drop_drop,List.take_drop,← Nat.min_eq_left room,← List.take_take,
    part,← List.take_drop,← List.drop_drop,List.drop_left' header]
  exact lane_slice hx hy

private theorem bytes_split {a b : Words} {tail : List Byte}
    (h : bytesOf a ++ tail = bytesOf b) :
    ∃ c, b = a ++ c ∧ tail = bytesOf c := by
  induction a generalizing b with
  | nil => exact ⟨b,rfl,h⟩
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs) ++ tail = _ at h
    rw [List.append_assoc] at h
    have one := NC4.Sparse.read_le x (bytesOf xs ++ tail)
    rw [h] at one
    cases b with
    | nil => contradiction
    | cons y ys =>
      change NC4.Sparse.readLe (NC4.Sparse.le y ++ bytesOf ys) = _ at one
      rw [NC4.Sparse.read_le,Option.some.injEq,Prod.mk.injEq] at one
      obtain ⟨rfl,same⟩ := one
      obtain ⟨c,rfl,hc⟩ := ih same.symm
      exact ⟨c,rfl,hc⟩

private theorem words_split {as zs : List Event} {tail : Words}
    (ha : as.all fits = true) (hz : zs.all fits = true)
    (h : stream as ++ tail = stream zs) :
    ∃ ys, zs = as ++ ys ∧ ys.all fits = true ∧ tail = stream ys := by
  induction as generalizing zs with
  | nil => exact ⟨zs,rfl,hz,h⟩
  | cons a xs ih =>
    obtain ⟨fa,fx⟩ := Bool.and_eq_true_iff.mp ha
    change (record a ++ stream xs) ++ tail = _ at h
    rw [List.append_assoc] at h
    have head := readOne_put fa (stream xs ++ tail)
    rw [h] at head
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨fz,fr⟩ := Bool.and_eq_true_iff.mp hz
      change readOne (record z ++ stream zs) = _ at head
      rw [readOne_put fz,Option.some.injEq,Prod.mk.injEq] at head
      obtain ⟨rfl,same⟩ := head
      obtain ⟨ys,rfl,f,eq⟩ := ih fx fr same.symm
      exact ⟨ys,rfl,f,eq⟩

/-- A prefix can decode exactly at a record boundary. Both directions
are at the byte level, so cutting a word is covered too. -/
theorem boundary {pre suf : List Byte} {xs : List Event}
    (left : decode pre = some xs) :
    decode (pre ++ suf) = some es ↔ ∃ ys, es = xs ++ ys ∧ decode suf = some ys := by
  obtain ⟨hx,rfl⟩ := encode_iff.mp (decode_iff.mp left)
  constructor
  · intro ok
    obtain ⟨he,eq⟩ := encode_iff.mp (decode_iff.mp ok)
    obtain ⟨w,h,rfl⟩ := bytes_split eq.symm
    obtain ⟨ys,same,hy,rfl⟩ := words_split hx he h.symm
    exact ⟨ys,same,roundtrip hy⟩
  · rintro ⟨ys,rfl,ok⟩
    obtain ⟨hy,rfl⟩ := encode_iff.mp (decode_iff.mp ok)
    apply decode_iff.mpr
    apply encode_iff.mpr
    exact ⟨by rw [List.all_append,hx,hy]; rfl,by rw [stream,List.flatMap_append,byte_app]; rfl⟩

private theorem decode_empty {u : List Byte} (h : decode u = some []) : u = [] :=
  (encode_iff.mp (decode_iff.mp h)).2.symm

/-- Losing any positive number of bytes inside a record fails, even
after a valid prefix. Dropping an entire final record needs external
framing, as expressed by boundary and counted below. -/
theorem truncated {pre a b : List Byte} (prefixOk : decode pre = some es)
    (ok : fits e = true) (cut : bytesOf (record e) = a ++ b) (ha : a ≠ []) (hb : b ≠ []) :
    decode (pre ++ a) = none := by
  have one : decode (a ++ b) = some [e] := by
    rw [← cut]
    have h := roundtrip (es := [e]) (by simp [ok])
    simpa only [stream,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h
  cases eq : decode (pre ++ a) with
  | none => rfl
  | some xs =>
    obtain ⟨ys,_,hit⟩ := (boundary prefixOk).mp eq
    obtain ⟨zs,same,tail⟩ := (boundary hit).mp one
    have len := congrArg List.length same
    rw [List.length_append,List.length_cons,List.length_nil] at len
    have hy := List.length_pos_iff.mpr (show ys ≠ [] from fun h => ha (decode_empty (h ▸ hit)))
    have hz := List.length_pos_iff.mpr (show zs ≠ [] from fun h => hb (decode_empty (h ▸ tail)))
    omega

/-- Optional external count, for example the final verified-event cursor. -/
def counted (expected : Nat) (raw : List Byte) :=
  (decode raw).filter fun xs => decide (xs.length = expected)

theorem counted_iff : counted count bs = some es ↔ encode es = some bs ∧ es.length = count := by
  rw [counted,Option.filter_eq_some_iff,decode_iff,decide_eq_true_eq]

theorem counted_truncation {pre suf : List Byte} (tail : suf ≠ [])
    (ok : counted count (pre ++ suf) = some es) : counted count pre = none := by
  cases h : counted count pre with
  | none => rfl
  | some xs =>
    obtain ⟨whole,total⟩ := counted_iff.mp ok
    obtain ⟨front,size⟩ := counted_iff.mp h
    obtain ⟨ys,rfl,last⟩ := (boundary (decode_iff.mpr front)).mp (decode_iff.mpr whole)
    rw [List.length_append,size] at total
    have : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst ys
    exact (tail (decode_empty last)).elim

/-! The joins keep the complete event list. A start can refer to two
positions in that list without consuming intervening verifications. -/

variable {start : List Byte} {rs : List StartRow} {obs : List Observation}
  {J : Type} {hs : List (Hint J)} {det : Bool} {t : Capture} {fs : List (Frame J)}

def checkPair (starts events : List Byte) : Option (List StartRow × List Event) := do
  let xs ← decode events
  let rows ← StartWire.eventCheck starts xs
  return (rows,xs)

theorem checkPair_iff :
    checkPair start bs = some (rs,es) ↔
    encode es = some bs ∧ StartWire.eventCheck start es = some rs := by
  simp [checkPair,Option.bind_eq_some_iff,decode_iff]

theorem paired (ok : checkPair start bs = some (rs,es)) :
    StartWire.inventory es.length start = some rs ∧
      ∀ r ∈ rs, ∃ v q u xs ys,
        r.verification = some v ∧ r.report = some q ∧
        es[v]? = some (.verification r.seed u r.bits) ∧
        es[q]? = some (.search r.seed r.bits xs ys u) :=
  StartWire.eventCheck_iff.mp (checkPair_iff.mp ok).2

/-- The adjoining observation codec can supply obs directly. -/
def replay [DecidableEq J] (d : Bool) (hints : List (Hint J))
    (starts events : List Byte) (os : List Observation) :=
  (decode events).bind fun xs => StartWire.replay d hints starts xs os

theorem replay_iff [DecidableEq J] :
    replay det hs start bs obs = some (t,fs) ↔
      encode t.events = some bs ∧ StartWire.inventory t.events.length start = some t.starts ∧
      t.obs = obs ∧ Observed.validate det hs t = some fs := by
  simp only [replay,Option.bind_eq_some_iff,StartWire.replay_iff,StartWire.capture_iff,decode_iff]
  constructor
  · rintro ⟨xs,h,⟨inv,rfl,o⟩,valid⟩
    exact ⟨h,inv,o,valid⟩
  · rintro ⟨h,inv,o,valid⟩
    exact ⟨_,h,⟨inv,rfl,o⟩,valid⟩

theorem replay_pair [DecidableEq J] (ok : replay det hs start bs obs = some (t,fs)) :
    checkPair start bs = some (t.starts,t.events) := by
  obtain ⟨h,inv,o,valid⟩ := replay_iff.mp ok
  exact checkPair_iff.mpr ⟨h,StartWire.replay_events
    (StartWire.replay_iff.mpr ⟨StartWire.capture_iff.mpr ⟨inv,rfl,o⟩,valid⟩)⟩

open Blocks.Concrete
open Blocks.WorkView
open Blocks (Request)

/-- Preserve both files and the full stopped log of the fixed caller.
Keys and the finite scan are obligations of this stronger conclusion only. -/
theorem measured {C B K A : Type} (b : FixedExecution.Bound C)
    (d : FixedExecution.Driver B K A)
    {hints : List (Hint Request)} {frames : List (Frame Request)}
    (keys : ∀ j, Hint.search j ∈ hints → Worker.Binding j.c (FixedExecution.CPU.base b d) workers)
    (ok : replay det hints start bs obs = some (t,frames))
    (agree : FixedExecution.CPU.aligned d frames = true) :
    let u := Observed.views frames
    checkPair start bs = some (t.starts,t.events) ∧ t.obs = obs ∧
    u = fixed (FixedExecution.stopped b d) ∧
    Sequence.chronological (FixedExecution.bill d) u = Observed.bills hints ∧
    t.starts.length = (Observed.bills hints).length ∧
    FixedInputs.replay (FixedExecution.selection b) (FixedExecution.compile d) u =
      ⟨FixedExecution.selection b,(FixedExecution.atView d u).state,u⟩ := by
  obtain ⟨_,_,o,valid⟩ := replay_iff.mp ok
  exact ⟨replay_pair ok,o,FixedExecution.CPU.measured b d keys valid agree⟩

/-- Locate an entire paired report in the original bytes, preserving the
exact passing vector recomputed by the observation checker. -/
theorem matched [DecidableEq J] {k : Nat} (ok : replay det hs start bs obs = some (t,fs))
    (valid : k < t.starts.length) :
    ∃ i b j os xs, StartWire.Matched start hs t k i b j os xs ∧
      (bs.drop (offset t.events i)).take 48 =
        bytesOf (record (.verification j.seedWords j.winner j.l.bits)) ∧
      (bs.drop (offset t.events (i+1))).take (4 * (13 + 5*j.ns.length)) =
        bytesOf (record (.search j.seedWords j.l.bits j.ns
          (Observed.passing j.ns.length (packets os)) j.winner)) := by
  obtain ⟨h,inv,o,run⟩ := replay_iff.mp ok
  obtain ⟨i,b,j,os,xs,m⟩ := StartWire.matched (StartWire.replay_iff.mpr
    ⟨StartWire.capture_iff.mpr ⟨inv,rfl,o⟩,run⟩) valid
  have read := decode_iff.mpr h
  exact ⟨i,b,j,os,xs,m,(occurrence read m.verification).2,(occurrence read m.report).2⟩

theorem short_lanes (h : ws.length < 5 * count) : readLanes count ws = none := by
  cases eq : readLanes count ws with
  | none => rfl
  | some x =>
    obtain ⟨xs,ys,r⟩ := x
    obtain ⟨len,f,same⟩ := readLanes_exact eq
    rw [same,List.length_append,lane_width f,len] at h
    omega

theorem noncanonical {x y a b : Word} (h : a ≠ 0 ∨ b ≠ 0) :
    readLanes (count+1) (x::y::0::a::b::ws) = none := by
  rw [readLanes,bad_absence h]
  rfl

theorem invalid_tag {x y t a b : Word} (h : t ≠ 0) (g : t ≠ 1) :
    readLanes (count+1) (x::y::t::a::b::ws) = none := by
  rw [readLanes,readPass,ite_eq_right h,ite_eq_right g]
  rfl

namespace Tests

def seed : Words := [0,1,2,3,4,5,6,7]

/-- Repeated 9-bit test from transcript/tests/pow_audit.rs:527–694.
Event 2 is the rejected check. No validity flag is encoded. -/
def events : List Event := [
  .verification seed 113 9, .search seed 9 [114] [some 113] 113,
  .verification seed 0 9,
  .verification seed 113 9, .search seed 9 [114] [some 113] 113]

def rows : List StartRow :=
  [⟨seed,9,1,some 0,some 1⟩,⟨seed,9,1,some 3,some 4⟩]

def starts := bytesOf [0,0,1,2,3,4,5,6,7,9,1,0,1, 1,0,1,2,3,4,5,6,7,9,1,3,4]

/-- Literal 72 LE32 words from samples/events.bin, SHA-256
43bd90e45a4678e698bb26ff4ec4dae8deba5569c83c85df63c18274a03a07ab. -/
def bytes := bytesOf [
  0,0,1,2,3,4,5,6,7,113,0,9,
  1,0,1,2,3,4,5,6,7,9,113,0,1,114,0,1,113,0,
  0,0,1,2,3,4,5,6,7,0,0,9,
  0,0,1,2,3,4,5,6,7,113,0,9,
  1,0,1,2,3,4,5,6,7,9,113,0,1,114,0,1,113,0]

theorem sample :
    checkPair starts bytes = some (rows,events) ∧
    decode bytes = some events ∧ encode events = some bytes ∧
    events[2]? = some (.verification seed 0 9) ∧
    (events.map width) = [12,18,12,12,18] ∧ bytes.length = 288 := by
  have h : encode events = some bytes := by decide +kernel
  exact ⟨checkPair_iff.mpr ⟨h,by decide +kernel⟩,decode_iff.mpr h,h,rfl,rfl,rfl⟩

/-- A wire-only control with two different passes, one absent lane,
a zero pass and nonzero high halves. No scheduler validity is asserted. -/
def multi : List Event :=
  [.verification seed 4294967303 17,
   .search seed 17 [4294967298,18446744073709551615,1]
     [some 4294967303,none,some 0] 4294967303]

def multiBytes := bytesOf [
  0,0,1,2,3,4,5,6,7,7,1,17,
  1,0,1,2,3,4,5,6,7,17,7,1,3,
  2,1,1,7,1, 4294967295,4294967295,0,0,0, 1,0,1,0,0]

theorem discarded :
    decode multiBytes = some multi ∧ encode multi = some multiBytes := by
  have h : encode multi = some multiBytes := by decide +kernel
  exact ⟨decode_iff.mpr h,h⟩

private def bad (tag a b : Word) := bytesOf
  ([1] ++ seed ++ [9,113,0,1,114,0,tag,a,b])

theorem negatives :
    decode (bad 0 1 0) = none ∧ decode (bad 0 0 1) = none ∧
    decode (bad 2 0 0) = none ∧ decode (bytesOf [2,0,1,2,3,4,5,6,7,0,0,9]) = none ∧
    decode (bytesOf ([1] ++ seed ++ [9,113,0,4294967295])) = none ∧
    decode (bytes.take 287) = none ∧ decode (bytes.take 284) = none ∧
    counted 5 (bytes.take 216) = none ∧ decode (bytes.take 216) = some (events.take 4) ∧
    encode [.search seed 9 [1] [] 0] = none ∧
    encode [.verification seed 0 (2^32)] = none ∧ encode [.verification [] 0 9] = none ∧
    encode [.search seed 9 [2^64] [none] 0] = none ∧
    encode [.search seed 9 [1] [some (2^64)] 0] = none := by
  decide +kernel

open Observed.Control

/-- Separate 5-bit R7 control with observations. Transport the existing
complete two-job replay through the event file. -/
theorem repeated :
    replay false pairHints StartWire.Tests.pair (bytesOf (stream twice.events)) twice.obs =
      some (twice,pairFrames) := by
  have ok : twice.events.all fits = true := by decide +kernel
  exact Option.bind_eq_some_iff.mpr ⟨twice.events,roundtrip ok,StartWire.Tests.repeated⟩

end Tests

namespace Combined

/-- Synthetic prefix with historical terminal only. The start rows have
the same bytes as Joined2. These winners and the final order describe
the fixture, not a general relationship inferred from start metadata.
Full events.bin SHA-256
bbddd4a87c523e83dd8ff1eca0ed3d3e78261a9b181d97d5621376d2f7214a67. -/
def winners : List UInt64 := [
  275659,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  1067029,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,1415336,0,0,0,0,0,0,0,0,17238,0,0,0,0,327954,
  15,3,341,603,69627,249,2491519,93560,439512,719,179335,160054,84279,
  7504,412925,57,167897,120728,315147,63882,66447,7,38063,143289,57356,
  240506,69514,2,233536,9063,17326,42530,7885,73233,0,624,111,496647,
  330730,86763,88092,101148,88,292153,54878,71208,32961,12369,4,305193,
  4683,18785,28838,65661,19,79831,19680,2287,73593,9829,1,101899,8326,
  13664,12275,1613,140349]

private def verify (pair : StartRow × UInt64) : Event :=
  .verification pair.1.seed pair.2 pair.1.bits

private def report (pair : StartRow × UInt64) : Event :=
  .search pair.1.seed pair.1.bits [pair.2.toNat+1] [some pair.2.toNat] pair.2

def terminal : List Event :=
  let jobs := StartWire.Joined2.rows.zip winners
  ((jobs.drop 57) ++ (jobs.drop 56).take 1).map verify

def events : List Event :=
  (StartWire.Joined2.rows.zip winners).flatMap (fun job => [verify job,report job]) ++ terminal

def bytes := bytesOf (stream events)

set_option maxHeartbeats 1800000 in
theorem profile :
    winners.length = 124 ∧ (winners.filter (· == 0)).length = 53 ∧
    events.length = 316 ∧ terminal.length = 68 ∧ events.drop 248 = terminal ∧
    events.all fits = true ∧ (stream events).length = 4536 := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem joined :
    checkPair StartWire.Joined2.bytes bytes = some (StartWire.Joined2.rows,events) ∧
    decode bytes = some events ∧ encode events = some bytes ∧ bytes.length = 18144 := by
  have hc := profile.2.2.1
  obtain ⟨fit,len⟩ := profile.2.2.2.2.2
  have h : decode bytes = some events := roundtrip fit
  refine ⟨checkPair_iff.mpr ⟨decode_iff.mp h,?_⟩,h,decode_iff.mp h,?_⟩
  · rw [StartWire.eventCheck,Option.filter_eq_some_iff,hc]
    exact ⟨StartWire.Joined2.accepted.1,by decide +kernel⟩
  · rw [bytes,byte_len,len]

end Combined

/-- Execute both directions against two given buffers. Equality includes
the unreferenced events. This does not require reading observations.bin. -/
def compareFiles (expectedRows : List StartRow) (expectedEvents : List Event)
    (starts events : ByteArray) : Bool :=
  let a := ArchiveReader.bytes starts
  let b := ArchiveReader.bytes events
  decide (checkPair a b = some (expectedRows,expectedEvents)) &&
    decide (StartWire.encode expectedRows = some a) &&
    decide (encode expectedEvents = some b)

theorem compareFiles_iff {a b : ByteArray} :
    compareFiles rs es a b = true ↔
    StartWire.encode rs = some (ArchiveReader.bytes a) ∧ encodeFile es = some b ∧
      StartWire.eventCheck (ArchiveReader.bytes a) es = some rs := by
  simp only [compareFiles,Bool.and_eq_true,decide_eq_true_eq,checkPair_iff,← file_iff,
    decodeFile,decode_iff]
  exact ⟨fun ⟨⟨⟨_,c⟩,s⟩,h⟩ => ⟨s,h,c⟩,fun ⟨s,h,c⟩ => ⟨⟨⟨h,c⟩,s⟩,h⟩⟩

/-- A true comparison against either certified fixture is equivalent to
byte equality on *both* files, including all trailing verifications. -/
theorem compare_exact {a b : ByteArray} (ok : checkPair start bs = some (rs,es)) :
    compareFiles rs es a b = true ↔
      ArchiveReader.bytes a = start ∧ ArchiveReader.bytes b = bs := by
  obtain ⟨enc,check⟩ := checkPair_iff.mp ok
  have rowsOk := (StartWire.inventory_iff.mp (paired ok).1).1
  rw [compareFiles_iff,← file_iff,decodeFile,decode_iff]
  constructor
  · rintro ⟨ha,hb,_⟩
    exact ⟨Option.some.inj (ha.symm.trans rowsOk),Option.some.inj (hb.symm.trans enc)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rowsOk,enc,check⟩

/-- For the two exports, use Tests.rows with Tests.events, or
StartWire.Joined2.rows with Combined.events. Only the two files named
below are opened. Both paths must refer to the same complete capture. -/
def runFiles (dir : System.FilePath) (expectedRows : List StartRow)
    (expectedEvents : List Event) : IO Bool := do
  let a ← IO.FS.readBinFile (dir / "starts.bin")
  let b ← IO.FS.readBinFile (dir / "events.bin")
  return compareFiles expectedRows expectedEvents a b


#print axioms worker
#print axioms workersFit
#print axioms lanes
#print axioms readPass
#print axioms absent_iff
#print axioms bad_absence
#print axioms readLanes
#print axioms readLanes_put
#print axioms readLanes_exact
#print axioms fits
#print axioms fits_search_iff
#print axioms fits_verification_iff
#print axioms record
#print axioms readOne
#print axioms readOne_put
#print axioms readOne_exact
#print axioms scan
#print axioms stream
#print axioms scan_iff
#print axioms encode
#print axioms decode
#print axioms encode_iff
#print axioms overflow
#print axioms decode_iff
#print axioms roundtrip
#print axioms encodeFile
#print axioms decodeFile
#print axioms file_iff
#print axioms lane_width
#print axioms width
#print axioms record_width
#print axioms offset
#print axioms occurrence
#print axioms lane_at
#print axioms worker_at
#print axioms boundary
#print axioms truncated
#print axioms counted
#print axioms counted_iff
#print axioms counted_truncation
#print axioms checkPair
#print axioms checkPair_iff
#print axioms paired
#print axioms replay
#print axioms replay_iff
#print axioms replay_pair
#print axioms measured
#print axioms matched
#print axioms short_lanes
#print axioms noncanonical
#print axioms invalid_tag
#print axioms Tests.seed
#print axioms Tests.events
#print axioms Tests.rows
#print axioms Tests.starts
#print axioms Tests.bytes
#print axioms Tests.sample
#print axioms Tests.multi
#print axioms Tests.multiBytes
#print axioms Tests.discarded
#print axioms Tests.negatives
#print axioms Tests.repeated
#print axioms Combined.winners
#print axioms Combined.terminal
#print axioms Combined.events
#print axioms Combined.bytes
#print axioms Combined.profile
#print axioms Combined.joined
#print axioms compareFiles
#print axioms compareFiles_iff
#print axioms compare_exact
#print axioms runFiles

end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.EventWire
