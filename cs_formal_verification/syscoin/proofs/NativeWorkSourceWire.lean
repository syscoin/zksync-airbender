import GuestABI
import GuestKeccak
import NativeReceipt
import NativeRoute
import NativeRouteIndex
import NativeRouteHistory
import NativeRouteHistoryTrace
import NativeFinalizedPayload
import NativeWorkFixedExecution
import NativeWorkBudgetProjection
import NativeWorkGuestPublication
import NativeWorkReleaseIndependent
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex
import NativeWorkSourceReads
import NativeWorkSourceDecision

/-!
FF09 v33, Lean 4.35.0. PR #34 248be22672d23f8fe3ddb8d16d0486ca787368f7.
Wire 13f91732a8604939b281e44aecdf75afa1e3ff02, tree
1cbd79a6c6c8340726d2a2c6d8de2c417224b99f. syscoin/wire/nevmblock.go
14-53, 61-244, 246-380 and binary_serializer.go 25, 99-106, 154-159.
btcd v0.24.2 wire/common.go 488-600 and 711-780.
Sysgeth e0c5eb3adcc0f66334bf8226d4622fb4053586be. See the consumer
sections below. This is functional correspondence to the specified
Go branches on copied bytes. The exact reader is bytes.NewReader.
A failed read supplies no completed value, regardless of receiver
mutation or incomplete consumption. Writer equations concern completed
writes with representable slice lengths. No deployment claim.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceWire

open V33.Guest (Buf be number be_size number_be keccak receiptId)
open NativeChain.Boundary (Hash typed)
open V33.NativeRoute (Block Index prior query query_bytes invoke)
open V33.NativeRoute.History (Policy)
open SourceLiveIndex (Capture legal)
open SourceHistory (Record Book)
open SourceReads (Observations Calls)
open FixedExecution (Bound Engine)
open GuestPublication (Command)
open BudgetProjection (Evidence Result)
open ReleaseIndependent (Readback)
open SubmissionBinding (atHistory verdict)
open WorkStops.CPU

attribute [local irreducible] V33.Guest.keccak V33.Pinned.digest
  V33.NativeRoute.Release.output ReleaseStream.check ReleaseStream.readWire
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model

/-! ## Prefix readers and the separate full-consumption test -/

abbrev Parser (α : Type) := Buf → Option (α × Buf)

structure Codec (α : Type) where
  put : α → Buf
  get : Parser α
  valid : α → Prop
  spec : ∀ {bs x rest}, get bs = some (x, rest) ↔ valid x ∧ bs = put x ++ rest

variable {α β : Type} {bs tail : Buf} {n : Nat}

def exactRead (c : Codec α) (input : Buf) : Option α := do
  let p ← c.get input
  if p.2 = [] then some p.1 else none

theorem exact_iff (c : Codec α) {x : α} :
    exactRead c bs = some x ↔ c.valid x ∧ bs = c.put x := by
  unfold exactRead
  constructor
  · intro ok
    obtain ⟨⟨y, rest⟩, get, test⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨valid, data⟩ := c.spec.mp get
    change (if rest = [] then some y else none) = some x at test
    split at test
    · rename_i empty
      have same := Option.some.inj test
      subst rest
      subst y
      exact ⟨valid, by simpa only [List.append_nil] using data⟩
    · contradiction
  · rintro ⟨valid, data⟩
    exact Option.bind_eq_some_iff.mpr ⟨(x, []),
      c.spec.mpr ⟨valid, by rw [List.append_nil, data]⟩, ite_eq_left rfl⟩

/-- Prefix freeness gives failure of every strict truncation, including
one ending inside a vector element. It does not require an EOF test. -/
theorem truncated (c : Codec α) {x : α} (valid : c.valid x)
    (cut : c.put x = bs ++ tail) (missing : tail ≠ []) : c.get bs = none := by
  cases found : c.get bs with
  | none => rfl
  | some pair =>
    obtain ⟨y, rest⟩ := pair
    obtain ⟨good, data⟩ := c.spec.mp found
    have a : c.get (c.put x) = some (x, []) :=
      c.spec.mpr ⟨valid, (List.append_nil _).symm⟩
    have b : c.get (c.put x) = some (y, rest ++ tail) :=
      c.spec.mpr ⟨good, by rw [cut, data, List.append_assoc]⟩
    have eq := (Prod.mk.inj (Option.some.inj (b.symm.trans a))).2
    exact (missing (List.append_eq_nil_iff.mp eq).2).elim

def both (a : Codec α) (b : Codec β) : Codec (α × β) where
  put p := a.put p.1 ++ b.put p.2
  valid p := a.valid p.1 ∧ b.valid p.2
  get input := do
    let x ← a.get input
    let y ← b.get x.2
    some ((x.1, y.1), y.2)
  spec := by
    intro input p rest
    obtain ⟨x, y⟩ := p
    constructor
    · intro ok
      obtain ⟨⟨u, mid⟩, one, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨v, last⟩, two, final⟩ := Option.bind_eq_some_iff.mp more
      change some ((u, v), last) = some ((x, y), rest) at final
      obtain ⟨pair, rfl⟩ := Prod.mk.inj (Option.some.inj final)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      obtain ⟨va, f⟩ := a.spec.mp one
      obtain ⟨vb, g⟩ := b.spec.mp two
      change mid = b.put _ ++ _ at g
      exact ⟨⟨va, vb⟩, by rw [f, g, List.append_assoc]⟩
    · rintro ⟨⟨va, vb⟩, data⟩
      refine Option.bind_eq_some_iff.mpr ⟨(x, b.put y ++ rest),
        a.spec.mpr ⟨va, ?_⟩, ?_⟩
      · exact data.trans (List.append_assoc _ _ _)
      · exact Option.bind_eq_some_iff.mpr ⟨(y, rest), b.spec.mpr ⟨vb, rfl⟩, rfl⟩

def restrict (c : Codec α) (test : α → Bool) : Codec α where
  put := c.put
  valid x := c.valid x ∧ test x = true
  get input := do
    let p ← c.get input
    if test p.1 then some p else none
  spec := by
    intro input x rest
    constructor
    · intro ok
      obtain ⟨p, get, seen⟩ := Option.bind_eq_some_iff.mp ok
      split at seen
      · rename_i passed
        have eq := Option.some.inj seen
        subst p
        obtain ⟨good, data⟩ := c.spec.mp get
        exact ⟨⟨good, passed⟩, data⟩
      · contradiction
    · rintro ⟨⟨good, passed⟩, data⟩
      exact Option.bind_eq_some_iff.mpr ⟨(x, rest), c.spec.mpr ⟨good, data⟩,
        ite_eq_left passed⟩

def fixed (w : Nat) : Codec Buf where
  put x := x
  valid x := x.length = w
  get input := if w ≤ input.length then some (input.take w, input.drop w) else none
  spec := by
    intro input x rest
    constructor
    · intro ok
      split at ok
      · rename_i enough
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact ⟨by rw [List.length_take, Nat.min_eq_left enough], (List.take_append_drop ..).symm⟩
      · contradiction
    · rintro ⟨size, rfl⟩
      rw [ite_eq_left (by rw [List.length_append, size]; omega),
        List.take_left' size, List.drop_left' size]

def little (w n : Nat) : Buf := (be w n).reverse

theorem little_size (w n : Nat) : (little w n).length = w := by simp [little]

def leField (w : Nat) : Codec Nat where
  put := little w
  valid x := x < 256^w
  get input := ((fixed w).get input).map fun p => (number p.1.reverse, p.2)
  spec := by
    intro input x rest
    constructor
    · intro ok
      obtain ⟨⟨raw, last⟩, get, eq⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, data⟩ := (fixed w).spec.mp get
      change raw.length = w at len
      change input = raw ++ last at data
      change (number raw.reverse, last) = (x, rest) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have bound := V33.NativeRoute.bytes_number raw.reverse
      rw [List.length_reverse, len] at bound
      exact ⟨bound.2, by rw [little, bound.1, List.reverse_reverse, data]⟩
    · rintro ⟨fit, data⟩
      refine Option.map_eq_some_iff.mpr ⟨(little w x, rest),
        (fixed w).spec.mpr ⟨little_size w x, data⟩, ?_⟩
      change (number (little w x).reverse, rest) = _
      rw [little, List.reverse_reverse, number_be w x fit]

/-! ## CompactSize and VarBytes

Read the discriminant and the indicated little-endian width first.
The comparison against the writer simultaneously checks shortest
encoding and availability of all indicated bytes. -/

def compact (x : Nat) : Buf :=
  if x < 253 then [BitVec.ofNat 8 x]
  else if x < 65536 then 0xfd :: little 2 x
  else if x < 4294967296 then 0xfe :: little 4 x
  else 0xff :: little 8 x

def probe : Buf → Nat
  | [] => 0
  | d :: rest =>
    if d.toNat < 253 then d.toNat else
    let w := if d = 0xfd then 2 else if d = 0xfe then 4 else 8
    number (rest.take w).reverse

private theorem probe_wide (d : BitVec 8) (w : Nat)
    (large : ¬ d.toNat < 253)
    (which : (if d = 0xfd then 2 else if d = 0xfe then 4 else 8) = w)
    (fit : n < 256^w) :
    probe ((d :: little w n) ++ tail) = n := by
  rw [List.cons_append, probe, ite_eq_right large]
  dsimp only
  rw [which, List.take_left' (little_size w n), little, List.reverse_reverse, number_be w n fit]

theorem probe_put (fit : n < 2^64) : probe (compact n ++ tail) = n := by
  unfold compact
  split
  · rename_i small
    have eq : (BitVec.ofNat 8 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [List.cons_append, probe, eq, ite_eq_left small]
  · split
    · exact probe_wide (n := n) (tail := tail) 0xfd 2 (by decide) (by decide)
        (by change n < 65536; assumption)
    · split
      · exact probe_wide (n := n) (tail := tail) 0xfe 4 (by decide) (by decide)
          (by change n < 4294967296; assumption)
      · exact probe_wide (n := n) (tail := tail) 0xff 8 (by decide) (by decide) fit

def count : Codec Nat where
  put := compact
  valid x := x < 2^64
  get input :=
    let x := probe input
    let size := (compact x).length
    if x < 2^64 ∧ input.take size = compact x then some (x, input.drop size) else none
  spec := by
    intro input x rest
    dsimp only
    constructor
    · intro ok
      split at ok
      · rename_i pass
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        refine ⟨pass.1, ?_⟩
        exact (List.take_append_drop (compact (probe input)).length input).symm.trans
          (congrArg (fun front => front ++ input.drop (compact (probe input)).length) pass.2)
      · contradiction
    · rintro ⟨fit, rfl⟩
      rw [probe_put fit, List.take_left, List.drop_left]
      exact ite_eq_left ⟨fit, rfl⟩

theorem compact_min (n : Nat) : 1 ≤ (compact n).length := by
  unfold compact
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split <;> exact Nat.succ_le_succ (Nat.zero_le _)

def varBytes (limit : Nat) : Codec Buf where
  put x := compact x.length ++ x
  valid x := x.length ≤ limit ∧ x.length < 2^64
  get input := do
    let p ← count.get input
    if p.1 ≤ limit then (fixed p.1).get p.2 else none
  spec := by
    intro input x rest
    constructor
    · intro ok
      obtain ⟨⟨k, mid⟩, read, more⟩ := Option.bind_eq_some_iff.mp ok
      change (if k ≤ limit then (fixed k).get mid else none) = some (x, rest) at more
      split at more
      · rename_i fits
        obtain ⟨len, data⟩ := (fixed k).spec.mp more
        change x.length = k at len
        subst k
        obtain ⟨small, first⟩ := count.spec.mp read
        change input = compact x.length ++ mid at first
        change mid = x ++ rest at data
        exact ⟨⟨fits, small⟩, by rw [first, data, List.append_assoc]⟩
      · contradiction
    · rintro ⟨⟨fits, small⟩, data⟩
      refine Option.bind_eq_some_iff.mpr ⟨(x.length, x ++ rest),
        count.spec.mpr ⟨small, data.trans (List.append_assoc _ _ _)⟩, ?_⟩
      change (if x.length ≤ limit then (fixed x.length).get (x ++ rest) else none) = _
      rw [ite_eq_left fits]
      exact (fixed x.length).spec.mpr ⟨rfl, rfl⟩

/-! ## Vectors and address changes -/

def many (c : Codec α) : Nat → Parser (List α)
  | 0, input => some ([], input)
  | k+1, input => do
    let p ← c.get input
    let ps ← many c k p.2
    some (p.1 :: ps.1, ps.2)

theorem many_iff (c : Codec α) {xs : List α} :
    many c n bs = some (xs, tail) ↔ xs.length = n ∧
      (∀ x ∈ xs, c.valid x) ∧ bs = xs.flatMap c.put ++ tail := by
  induction n generalizing bs xs with
  | zero =>
    cases xs <;> simp [many, eq_comm]
  | succ n ih =>
    rw [many]
    constructor
    · intro ok
      obtain ⟨⟨x, mid⟩, read, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨ys, last⟩, seen, final⟩ := Option.bind_eq_some_iff.mp more
      change some (x :: ys, last) = some (xs, tail) at final
      obtain ⟨xsEq, endEq⟩ := Prod.mk.inj (Option.some.inj final)
      subst xs
      obtain ⟨valid, data⟩ := c.spec.mp read
      change many c n mid = some (ys, last) at seen
      subst last
      obtain ⟨len, good, rest⟩ := ih.mp seen
      refine ⟨by rw [List.length_cons, len], ?_, ?_⟩
      · intro y h
        rcases List.mem_cons.mp h with rfl | mem
        · exact valid
        · exact good _ mem
      · rw [data, rest, List.flatMap_cons, List.append_assoc]
    · rintro ⟨len, good, data⟩
      cases xs with
      | nil => contradiction
      | cons x ys =>
        rw [List.flatMap_cons, List.append_assoc] at data
        refine Option.bind_eq_some_iff.mpr ⟨(x, ys.flatMap c.put ++ tail),
          c.spec.mpr ⟨good x (by simp), data⟩, ?_⟩
        exact Option.bind_eq_some_iff.mpr ⟨(ys, tail),
          ih.mpr ⟨Nat.succ.inj len, fun y h => good y (List.mem_cons_of_mem _ h), rfl⟩, rfl⟩

theorem min_payload (c : Codec α) (w : Nat)
    (small : ∀ x, c.valid x → w ≤ (c.put x).length)
    (xs : List α) (ok : ∀ x ∈ xs, c.valid x) :
    xs.length * w ≤ (xs.flatMap c.put).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := small x (ok x (by simp))
    have t := ih (fun y mem => ok y (List.mem_cons_of_mem _ mem))
    rw [List.length_cons, Nat.succ_mul, List.flatMap_cons, List.length_append]
    omega

abbrev maximum : Nat := 33554432

/-- For positive w, count ≤ Len()/w is expressed without division.
The slice's initial capacity min(count,64) is not a count bound. -/
def vector (w : Nat) (c : Codec α)
    (small : ∀ x, c.valid x → w ≤ (c.put x).length) : Codec (List α) where
  put xs := compact xs.length ++ xs.flatMap c.put
  valid xs := xs.length ≤ maximum ∧ ∀ x ∈ xs, c.valid x
  get input := do
    let p ← count.get input
    if p.1 ≤ maximum ∧ p.1 * w ≤ p.2.length then many c p.1 p.2 else none
  spec := by
    intro input xs rest
    constructor
    · intro ok
      obtain ⟨⟨k, mid⟩, first, more⟩ := Option.bind_eq_some_iff.mp ok
      change (if k ≤ maximum ∧ k * w ≤ mid.length then many c k mid else none) =
        some (xs, rest) at more
      split at more
      · rename_i guardOK
        obtain ⟨len, valid, tailEq⟩ := (many_iff c).mp more
        have data : input = compact k ++ mid := (count.spec.mp first).2
        exact ⟨⟨Nat.le_trans len.le guardOK.1, valid⟩, by rw [data, tailEq, len, List.append_assoc]⟩
      · contradiction
    · rintro ⟨⟨bound, valid⟩, data⟩
      have fit : xs.length < 2^64 := Nat.lt_of_le_of_lt bound (by decide)
      have lower : xs.length * w ≤ (xs.flatMap c.put ++ rest).length := by
        rw [List.length_append]
        exact Nat.le_trans (min_payload c w small xs valid) (Nat.le_add_right _ _)
      refine Option.bind_eq_some_iff.mpr ⟨(xs.length, xs.flatMap c.put ++ rest),
        count.spec.mpr ⟨fit, data.trans (List.append_assoc _ _ _)⟩, ?_⟩
      change (if xs.length ≤ maximum ∧ xs.length * w ≤ (xs.flatMap c.put ++ rest).length
        then many c xs.length (xs.flatMap c.put ++ rest) else none) = _
      rw [ite_eq_left (And.intro bound lower)]
      exact (many_iff c).mpr ⟨rfl, valid, rfl⟩

abbrev Added := Buf × Nat
abbrev Updated := Buf × Buf × Nat
abbrev Diff := List Added × List Updated × List Buf

def added := both (varBytes 32) (leField 4)
def updated := both (varBytes 32) added

theorem min_var (n : Nat) (x : Buf) : 1 ≤ ((varBytes n).put x).length := by
  change 1 ≤ (compact x.length ++ x).length
  rw [List.length_append]
  exact Nat.le_trans (compact_min _) (Nat.le_add_right _ _)

theorem min_added (x : Added) : 5 ≤ (added.put x).length := by
  change 5 ≤ ((varBytes 32).put x.1 ++ little 4 x.2).length
  rw [List.length_append, little_size]
  have h := min_var 32 x.1
  omega

theorem min_updated (x : Updated) : 6 ≤ (updated.put x).length := by
  change 6 ≤ ((varBytes 32).put x.1 ++ added.put x.2).length
  rw [List.length_append]
  have a := min_var 32 x.1
  have b := min_added x.2
  omega

def changes : Codec Diff :=
  both (vector 5 added (fun x _ => min_added x))
    (both (vector 6 updated (fun x _ => min_updated x))
      (vector 1 (varBytes 32) (fun x _ => min_var 32 x)))

/-! ## NEVMBlockWire. A type byte is part of the VarBytes payload.
The legacy decoder imposes only the length limit, even on short inputs. -/

def entry (poda : Bool) : Codec Buf :=
  if poda then restrict (varBytes 33) legal else varBytes 32

theorem entry_put (poda : Bool) (x : Buf) :
    (entry poda).put x = compact x.length ++ x := by cases poda <;> rfl

theorem poda_valid (x : Buf) : (entry true).valid x ↔ legal x = true := by
  change ((x.length ≤ 33 ∧ x.length < 2^64) ∧ legal x = true) ↔ _
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  unfold legal at h
  rcases of_decide_eq_true h with size | ⟨size, _⟩ <;> omega

theorem legacy_valid (x : Buf) : (entry false).valid x ↔ x.length ≤ 32 := by
  change (x.length ≤ 32 ∧ x.length < 2^64) ↔ _
  omega

theorem receipt_bytes (q : Hash) :
    (entry true).put (typed q) = 0x21 :: 0x02 :: List.ofFn q ∧
    (entry true).valid (typed q) ∧ ¬ (entry false).valid (typed q) := by
  refine ⟨?_, (poda_valid _).mpr (SourceLiveIndex.legal_typed q), ?_⟩
  · rw [entry_put, typed, List.length_cons, List.length_ofFn]; rfl
  · rw [legacy_valid]
    simp [typed]

theorem ordinary_bytes (q : Hash) :
    (entry true).put (List.ofFn q) = 0x20 :: List.ofFn q ∧
    (entry true).valid (List.ofFn q) ∧ SourceDecision.tagId (List.ofFn q) = none := by
  refine ⟨?_, ?_, SourceDecision.ordinary_rejected (by rw [List.length_ofFn])⟩
  · rw [entry_put, List.length_ofFn]; rfl
  · rw [poda_valid]
    simp [legal]

theorem wrong_type {d : BitVec 8} (bad : d ≠ 2) (q : Hash) :
    ¬ (entry true).valid (d :: List.ofFn q) := by
  rw [poda_valid]
  simp [legal]
  exact bad

def commitments (poda : Bool) : Codec (List Buf) :=
  vector 1 (entry poda) (fun x _ => by
    rw [entry_put]
    exact min_var 32 x)

/-- NEVMBlockHash, TxRoot, ReceiptRoot, NEVMBlockData, SYSBlockHash,
VersionHashes, Diff, BTCPrevHash. Hashes are raw byte strings. -/
abbrev Frame := Buf × Buf × Buf × Buf × Buf × List Buf × Diff × Buf

def nevm (f : Frame) := f.1
def txRoot (f : Frame) := f.2.1
def receiptRoot (f : Frame) := f.2.2.1
def data (f : Frame) := f.2.2.2.1
def sys (f : Frame) := f.2.2.2.2.1
def entries (f : Frame) := f.2.2.2.2.2.1
def diff (f : Frame) := f.2.2.2.2.2.2.1
def btc (f : Frame) := f.2.2.2.2.2.2.2

def envelope (poda : Bool) : Codec Frame :=
  both (fixed 32) (both (fixed 32) (both (fixed 32) (both (varBytes maximum)
    (both (fixed 32) (both (commitments poda) (both changes (fixed 32)))))))

def normalize (f : Frame) : Frame :=
  (nevm f, txRoot f, receiptRoot f, data f, sys f, entries f, diff f,
    if btc f = [] then List.replicate 32 0 else btc f)

/-- NEVMBlockWire.Serialize does not validate lengths or tags. An empty
BTCPrevHash is replaced by 32 zero bytes. No other slice is repaired. -/
def serialize (f : Frame) := (envelope true).put (normalize f)

theorem layout (f : Frame) :
    serialize f = nevm f ++ (txRoot f ++ (receiptRoot f ++
      ((compact (data f).length ++ data f) ++ (sys f ++
      ((compact (entries f).length ++ (entries f).flatMap (fun x => compact x.length ++ x)) ++
       (changes.put (diff f) ++ btc (normalize f))))))) := rfl

structure Valid (f : Frame) : Prop where
  blockLen : (nevm f).length = 32
  txLen : (txRoot f).length = 32
  receiptLen : (receiptRoot f).length = 32
  payload : (data f).length ≤ maximum
  sysLen : (sys f).length = 32
  bound : (entries f).length ≤ maximum
  members : ∀ x ∈ entries f, legal x = true
  addresses : changes.valid (diff f)
  btcLen : (btc f).length = 32

theorem valid_iff (f : Frame) : (envelope true).valid f ↔ Valid f := by
  constructor
  · intro ok
    obtain ⟨a, b, c, ⟨d, _⟩, e, ⟨g, h⟩, i, j⟩ := ok
    exact ⟨a, b, c, d, e, g, fun x mem => (poda_valid x).mp (h x mem), i, j⟩
  · intro ok
    exact ⟨ok.blockLen, ok.txLen, ok.receiptLen,
      ⟨ok.payload, Nat.lt_of_le_of_lt ok.payload (by decide)⟩, ok.sysLen,
      ⟨ok.bound, fun x mem => (poda_valid x).mpr (ok.members x mem)⟩, ok.addresses, ok.btcLen⟩

theorem normalize_valid {f : Frame} (ok : Valid f) : normalize f = f := by
  have nz : btc f ≠ [] := by
    intro zero
    have len := ok.btcLen
    rw [zero] at len
    contradiction
  rw [normalize, ite_eq_right nz]; rfl

def decode (input : Buf) : Option Frame := exactRead (envelope true) input

theorem decode_iff {f : Frame} : decode bs = some f ↔ Valid f ∧ bs = serialize f := by
  rw [decode, exact_iff, valid_iff]
  exact and_congr_right fun ok => by rw [serialize, normalize_valid ok]

theorem serialize_read {f : Frame} (ok : Valid (normalize f)) :
    decode (serialize f) = some (normalize f) :=
  (exact_iff (envelope true)).mpr ⟨(valid_iff _).mpr ok, rfl⟩

theorem prefix_read {f : Frame} (ok : Valid f) (extra : Buf) :
    (envelope true).get (serialize f ++ extra) = some (f, extra) := by
  rw [serialize, normalize_valid ok]
  exact (envelope true).spec.mpr ⟨(valid_iff f).mpr ok, rfl⟩

theorem trailing {f : Frame} (ok : Valid f) (extra : Buf) (nz : extra ≠ []) :
    decode (serialize f ++ extra) = none := by
  unfold decode exactRead
  simp only [prefix_read ok, Option.bind_eq_bind, Option.bind_some, ite_eq_right nz]

theorem cut_frame {f : Frame} (ok : Valid f) (cut : serialize f = bs ++ tail)
    (lost : tail ≠ []) : (envelope true).get bs = none := by
  rw [serialize, normalize_valid ok] at cut
  exact truncated (envelope true) ((valid_iff f).mpr ok) cut lost

/-- A proof device for rejection of *serialized* malformed entries.
The same length-delimited bytes have a unique interpretation even if
the tag check is omitted. No extra wire format is introduced. -/
private def loose : Codec Frame :=
  both (fixed 32) (both (fixed 32) (both (fixed 32) (both (varBytes maximum)
    (both (fixed 32) (both (vector 1 (varBytes (2^64)) (fun x _ => min_var (2^64) x))
      (both changes (fixed 32)))))))

private theorem relaxed (poda : Bool) {f : Frame} (h : (envelope poda).valid f) :
    loose.valid f := by
  obtain ⟨a, b, c, d, e, ⟨n, all⟩, g, j⟩ := h
  refine ⟨a, b, c, d, e, ⟨n, fun x mem => ?_⟩, g, j⟩
  have h := all x mem
  have fit : x.length < 2^64 := by
    cases poda with
    | false => exact h.2
    | true => exact h.1.2
  exact ⟨fit.le, fit⟩

private theorem compare_read (poda : Bool) {f y : Frame}
    (shape : loose.valid f) (seen : exactRead (envelope poda) (loose.put f) = some y) :
    y = f := by
  obtain ⟨valid, data⟩ := (exact_iff _).mp seen
  have same : loose.put f = loose.put y := by
    cases poda <;> exact data
  have left : exactRead loose (loose.put f) = some y :=
    (exact_iff loose).mpr ⟨relaxed poda valid, same⟩
  have right : exactRead loose (loose.put f) = some f := (exact_iff loose).mpr ⟨shape, rfl⟩
  exact Option.some.inj (left.symm.trans right)

theorem reject_element {f : Frame} (others : Valid f) (values : List Buf)
    (bound : values.length ≤ maximum) (fits : ∀ x ∈ values, x.length < 2^64)
    (bad : ∃ x ∈ values, legal x ≠ true) :
    let replaced : Frame := (nevm f, txRoot f, receiptRoot f, data f, sys f,
      values, diff f, btc f)
    decode (serialize replaced) = none := by
  intro replaced
  have shape : loose.valid (normalize replaced) := by
    have last : btc (normalize replaced) = btc f := by
      change btc (normalize f) = btc f
      exact congrArg btc (normalize_valid others)
    exact ⟨others.blockLen, others.txLen, others.receiptLen,
      ⟨others.payload, Nat.lt_of_le_of_lt others.payload (by decide)⟩, others.sysLen,
      ⟨bound, fun x m => ⟨(fits x m).le, fits x m⟩⟩,
      others.addresses, (congrArg List.length last).trans others.btcLen⟩
  cases seen : decode (serialize replaced) with
  | none => rfl
  | some y =>
    have valid := (decode_iff.mp seen).1
    have same := compare_read true (y := y) shape seen
    obtain ⟨x, mem, no⟩ := bad
    rw [same] at valid
    exact (no (valid.members x mem)).elim

theorem no_legacy {f : Frame} (ok : Valid f) {q : Hash}
    (native : typed q ∈ entries f) :
    exactRead (envelope false) (serialize f) = none := by
  rw [serialize, normalize_valid ok]
  cases seen : exactRead (envelope false) ((envelope true).put f) with
  | none => rfl
  | some y =>
    have same := compare_read false (y := y) (relaxed true ((valid_iff _).mpr ok)) seen
    have valid := ((exact_iff _).mp seen).1
    rw [same] at valid
    exact ((receipt_bytes q).2.2 (valid.2.2.2.2.2.1.2 _ native)).elim

/-! ## Split before common.BytesToHash
Sysgeth core/types/block.go 303-380, common/types.go 60-63,147-153.
Only full 32-byte slices reach hash conversion. Never reverse display
hex or treat a length-32 string starting in 02 as a typed receipt.
core/rawdb/accessors_chain.go 900-934,1151-1185 appends ordinary
entries first and re-tags the second slice, with multiplicities. -/

def ordinary (xs : List Buf) := xs.filter (fun x => decide (x.length = 32))
def receipts (xs : List Buf) := xs.filter (fun x => decide (x.length = 33))
def versions (xs : List Buf) := (ordinary xs).map SourceHistory.unpack
def proofs (xs : List Buf) := (receipts xs).map (fun x => SourceHistory.unpack x.tail)

def journal (xs : List Buf) :=
  (versions xs).map (fun q => List.ofFn q) ++ (proofs xs).map typed

theorem unpack_exact (x : Buf) (size : x.length = 32) :
    List.ofFn (SourceHistory.unpack x) = x := by
  apply List.ext_getElem
  · rw [List.length_ofFn, size]
  · intro i _ hj
    simp only [List.getElem_ofFn, SourceHistory.unpack, List.getElem?_eq_getElem hj,
      Option.getD_some]

theorem ordinary_roundtrip (xs : List Buf) :
    (versions xs).map (fun q => List.ofFn q) = ordinary xs := by
  unfold versions
  rw [List.map_map]
  have aux : ∀ ys : List Buf, (∀ x ∈ ys, x.length = 32) →
      ys.map (fun x => List.ofFn (SourceHistory.unpack x)) = ys := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons x ys ih =>
      intro all
      rw [List.map_cons, unpack_exact x (all x (by simp)),
        ih (fun y h => all y (List.mem_cons_of_mem _ h))]
  exact aux _ (fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2)

theorem strip {x : Buf} (valid : legal x = true) (size : x.length = 33) :
    typed (SourceHistory.unpack x.tail) = x := by
  unfold legal at valid
  rcases of_decide_eq_true valid with short | ⟨_, tag⟩
  · omega
  · cases x with
    | nil => contradiction
    | cons d rest =>
      change some d = some 2 at tag
      have h := Option.some.inj tag
      change 2 :: List.ofFn (SourceHistory.unpack rest) = d :: rest
      rw [h, unpack_exact rest (Nat.succ.inj size)]

theorem proof_roundtrip {xs : List Buf} (ok : ∀ x ∈ xs, legal x = true) :
    (proofs xs).map typed = receipts xs := by
  unfold proofs
  rw [List.map_map]
  have aux : ∀ ys : List Buf, (∀ x ∈ ys, legal x = true ∧ x.length = 33) →
      ys.map (fun x => typed (SourceHistory.unpack x.tail)) = ys := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons x ys ih =>
      intro all
      obtain ⟨a, b⟩ := all x (by simp)
      rw [List.map_cons, strip a b, ih (fun y h => all y (List.mem_cons_of_mem _ h))]
  apply aux
  intro x mem
  obtain ⟨listed, size⟩ := List.mem_filter.mp mem
  exact ⟨ok x listed, of_decide_eq_true size⟩

theorem journal_order {xs : List Buf} (ok : ∀ x ∈ xs, legal x = true) :
    journal xs = ordinary xs ++ receipts xs := by
  rw [journal, ordinary_roundtrip, proof_roundtrip ok]

theorem proof_member {xs : List Buf} (ok : ∀ x ∈ xs, legal x = true) (q : Hash) :
    q ∈ proofs xs ↔ typed q ∈ xs := by
  constructor
  · intro hit
    have mem : typed q ∈ (proofs xs).map typed := List.mem_map.mpr ⟨q, hit, rfl⟩
    rw [proof_roundtrip ok] at mem
    exact (List.mem_filter.mp mem).1
  · intro hit
    have mem : typed q ∈ receipts xs := List.mem_filter.mpr ⟨hit, by simp [typed]⟩
    exact List.mem_map.mpr ⟨typed q, mem, SourceHistory.unpack_encode q⟩

theorem proof_position {xs : List Buf} (ok : ∀ x ∈ xs, legal x = true)
    (left right : List Buf) (q : Hash) (atWire : xs = left ++ typed q :: right) :
    proofs xs = proofs left ++ q :: proofs right ∧
    journal xs = ordinary xs ++ (receipts left ++ typed q :: receipts right) ∧
    xs[left.length]? = some (typed q) := by
  have split : receipts xs = receipts left ++ typed q :: receipts right := by
    rw [atWire, receipts, List.filter_append, List.filter_cons]
    have size : decide ((typed q).length = 33) = true := by simp [typed]
    rw [ite_eq_left size]; rfl
  refine ⟨?_, by rw [journal_order ok, split], ?_⟩
  · have id : SourceHistory.unpack (typed q).tail = q := SourceHistory.unpack_encode q
    rw [proofs, split, List.map_append, List.map_cons, id]; rfl
  · rw [atWire, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-! ## Header projection and the actual tuple comparisons

Sysgeth core/types/block.go 82-117,135-137,237-243,303-380,509-518,
566-574,703-710, core/types/gen_header_rlp.go 8-35 and rlp/decode.go
92ff, 841ff, 1040ff. Extract the two list boundaries and nine strings.
The remaining header fields and block body are retained verbatim.
The projection is deliberately incomplete as a validator. The full Go
DecodeBytes success, exact header re-encoding by EncodeRLP, and later
body validation are outside this projection. In particular equality
to TxHash and ReceiptHash checks two header fields, not execution.
-/

def rlpLong (base : Nat) (x : Buf) : Buf :=
  if x.length < 56 then BitVec.ofNat 8 (base + x.length) :: x
  else
    let size := (be 8 x.length).dropWhile (fun b => b == 0)
    BitVec.ofNat 8 (base + 55 + size.length) :: (size ++ x)

def rlpString (x : Buf) : Buf :=
  match x with
  | [d] => if d.toNat < 128 then [d] else rlpLong 128 x
  | _ => rlpLong 128 x

def rlpArray (x : Buf) := rlpLong 192 x

/-- Read the bounded length-of-length before slicing. The exact
re-encoding comparison rejects non-minimal and truncated items. -/
def rlpItem (array : Bool) : Parser Buf
  | [] => none
  | d :: rest =>
    if d.toNat < 128 then
      if array then none else some ([d], rest)
    else
      let base := if array then 192 else 128
      if d.toNat < base ∨ base + 64 ≤ d.toNat then none
      else
        let k := d.toNat - base
        let w := k - 55
        let size := if k ≤ 55 then k else number (rest.take w)
        let raw := (rest.drop w).take size
        let used := 1 + w + size
        let encoded := if array then rlpArray raw else rlpString raw
        if raw.length = size ∧ encoded = (d :: rest).take used then
          some (raw, (d :: rest).drop used)
        else none

def strings : Nat → Parser (List Buf)
  | 0, input => some ([], input)
  | k+1, input => do
    let p ← rlpItem false input
    let ps ← strings k p.2
    some (p.1 :: ps.1, ps.2)

structure Fields where
  parent : Buf
  uncle : Buf
  coinbase : Buf
  stateRoot : Buf
  tx : Buf
  receiptsRoot : Buf
  bloom : Buf
  difficulty : Buf
  heightBytes : Buf
  headerTail : Buf
  bodyTail : Buf

def Fields.height (h : Fields) : Nat := number h.heightBytes
def Fields.header (h : Fields) : Buf :=
  rlpArray ([h.parent, h.uncle, h.coinbase, h.stateRoot, h.tx, h.receiptsRoot,
    h.bloom, h.difficulty, h.heightBytes].flatMap rlpString ++ h.headerTail)
def Fields.block (h : Fields) := rlpArray (h.header ++ h.bodyTail)
def Fields.hash (h : Fields) := List.ofFn (keccak h.header)

def project (input : Buf) : Option Fields := do
  let outer ← rlpItem true input
  if outer.2 ≠ [] then none else do
    let head ← rlpItem true outer.1
    let fields ← strings 9 head.1
    match fields.1 with
    | [p, u, c, s, t, r, b, d, n] =>
      some ⟨p, u, c, s, t, r, b, d, n, fields.2, head.2⟩
    | _ => none

def widthsOK (h : Fields) : Bool :=
  decide (h.parent.length = 32 ∧ h.uncle.length = 32 ∧ h.coinbase.length = 20 ∧
    h.stateRoot.length = 32 ∧ h.tx.length = 32 ∧ h.receiptsRoot.length = 32 ∧
    h.bloom.length = 256 ∧ h.difficulty.head? ≠ some 0 ∧ h.heightBytes.head? ≠ some 0)

/-- Exact raw SYS string and BTC hash remain in f. The string is not
a component of the RLP header hash. -/
def unpackBlock (f : Frame) : Option Fields :=
  if data f = [] then none else do
    let h ← project (data f)
    if widthsOK h = true ∧ data f = h.block ∧ nevm f = h.hash ∧
        txRoot f = h.tx ∧ receiptRoot f = h.receiptsRoot then some h else none

structure Compared (f : Frame) (h : Fields) : Prop where
  nonempty : data f ≠ []
  projected : project (data f) = some h
  widths : widthsOK h = true
  encoded : data f = h.block
  blockHash : nevm f = List.ofFn (keccak h.header)
  tx : txRoot f = h.tx
  root : receiptRoot f = h.receiptsRoot

theorem compared_iff {f : Frame} {h : Fields} :
    unpackBlock f = some h ↔ Compared f h := by
  unfold unpackBlock
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i present
      obtain ⟨y, parsed, test⟩ := Option.bind_eq_some_iff.mp ok
      split at test
      · rename_i matched
        have eq := Option.some.inj test
        subst y
        obtain ⟨a, b, c, d, e⟩ := matched
        exact ⟨present, parsed, a, b, c, d, e⟩
      · contradiction
  · intro good
    rw [ite_eq_right good.nonempty]
    exact Option.bind_eq_some_iff.mpr ⟨h, good.projected,
      ite_eq_left ⟨good.widths, good.encoded, good.blockHash, good.tx, good.root⟩⟩

theorem mismatch {f : Frame} {h : Fields} (decoded : project (data f) = some h)
    (bad : nevm f ≠ h.hash ∨ txRoot f ≠ h.tx ∨ receiptRoot f ≠ h.receiptsRoot) :
    unpackBlock f = none := by
  cases result : unpackBlock f with
  | none => rfl
  | some y =>
    have bound := compared_iff.mp result
    have same := Option.some.inj (bound.projected.symm.trans decoded)
    subst y
    rcases bad with bh | tx | root
    · exact (bh bound.blockHash).elim
    · exact (tx bound.tx).elim
    · exact (root bound.root).elim

/-! ## Connect requests

eth/zmqpubsub.go 254-267, eth/nevm_connect_result.go 90-131.
Topic is independently observed. Only nevmconnectpair carries
LE64 number and the raw 32-byte parent SYS string. nevmvalidate is
a separate recovery path and is never an append. The Go method
NEVMBlockConnect.Serialize at core/types/block.go 383-407 fills only
the first four fields. It is not the full Core connect encoder. -/

inductive Topic where
  | plain
  | guarded
  | validate
  deriving DecidableEq

abbrev Position := Nat × Buf
def position := both (leField 8) (fixed 32)
abbrev PairFrame := Position × Frame
def guarded := both position (envelope true)

theorem guarded_iff {p : Position} {f : Frame} :
    exactRead guarded bs = some (p, f) ↔
    p.1 < 2^64 ∧ p.2.length = 32 ∧ Valid f ∧
      bs = (little 8 p.1 ++ p.2) ++ serialize f := by
  rw [exact_iff]
  constructor
  · rintro ⟨⟨⟨num, size⟩, valid⟩, eq⟩
    have ok := (valid_iff f).mp valid
    refine ⟨num, size, ok, ?_⟩
    rw [serialize, normalize_valid ok]
    exact eq
  · rintro ⟨num, size, ok, eq⟩
    rw [serialize, normalize_valid ok] at eq
    exact ⟨⟨⟨num, size⟩, (valid_iff f).mpr ok⟩, eq⟩

theorem short_guard (short : bs.length < 40) : exactRead guarded bs = none := by
  cases read : exactRead guarded bs with
  | none => rfl
  | some pair =>
    obtain ⟨p, f⟩ := pair
    obtain ⟨_, size, _, eq⟩ := guarded_iff.mp read
    rw [eq, List.length_append, List.length_append, little_size, size] at short
    omega

def incoming (topic : Topic) (input : Buf) : Option (Option Position × Frame) :=
  match topic with
  | .guarded => (exactRead guarded input).map fun p => (some p.1, p.2)
  | .plain | .validate => (decode input).map fun f => (none, f)

theorem incoming_iff {topic : Topic} {p : Option Position} {f : Frame} :
    incoming topic bs = some (p, f) ↔
      Valid f ∧
        match topic, p with
        | .guarded, some pos =>
          pos.1 < 2^64 ∧ pos.2.length = 32 ∧ bs = (little 8 pos.1 ++ pos.2) ++ serialize f
        | .plain, none | .validate, none => bs = serialize f
        | _, _ => False := by
  cases topic with
  | plain | validate =>
    rw [incoming, Option.map_eq_some_iff]
    constructor
    · rintro ⟨y, hit, eq⟩
      change ((none : Option Position), y) = (p, f) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact decode_iff.mp hit
    · cases p with
      | none => exact fun h => ⟨f, decode_iff.mpr h, rfl⟩
      | some _ => exact fun h => False.elim h.2
  | guarded =>
    rw [incoming, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨pos, y⟩, parsed, eq⟩
      change (some pos, y) = (p, f) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨a, b, c, d⟩ := guarded_iff.mp parsed
      exact ⟨c, a, b, d⟩
    · cases p with
      | none => exact fun h => False.elim h.2
      | some pos =>
        intro h
        exact ⟨(pos, f), guarded_iff.mpr ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩, rfl⟩

/-- core/types/block.go 269-281. Genesis has no stored parent SYS
string. The first supplied parent is a 32-byte zero hash, not []. -/
def matchesParent (p : Position) (stored : Buf) : Bool :=
  if p.1 = 1 then decide (p.2 = be 32 0 ∧ stored = [])
  else decide (1 < p.1 ∧ p.2 ≠ be 32 0 ∧ p.2 = stored)

theorem parent_iff (p : Position) (stored : Buf) :
    matchesParent p stored = true ↔
      (p.1 = 1 ∧ p.2 = be 32 0 ∧ stored = []) ∨
      (1 < p.1 ∧ p.2 ≠ be 32 0 ∧ p.2 = stored) := by
  unfold matchesParent
  split
  · rename_i one
    simp [one]
  · rename_i other
    simp [other]

/-- Local branch before buffering, conditional on successful payload
decoding. The parent argument is the independently read predecessor
at the position (one slot earlier on retry). It is not BTCPrevHash.
The last number and hashes are from the actual buffered or applied tip.
eth/backend.go 398-509,553-579 and core/blockchain.go 1874-1893. -/
structure Tip where
  height : BitVec 64
  nevmHash : Block
  sysHash : Block
  parentSYS : Buf

inductive Branch where
  | reject
  | retry
  | candidate
  | stage
  | validation
  deriving DecidableEq

def guardOK (tip : Tip) (p : Position) (h : Fields) : Bool :=
  decide (p.1 ≠ 0 ∧ (p.1 = tip.height.toNat ∨ p.1 = (tip.height + 1).toNat) ∧
    matchesParent p tip.parentSYS = true ∧ h.height < 2^64 ∧ h.height = p.1)

def positionOK (tip : Tip) (h : Fields) : Option Position → Bool
  | none => true
  | some pos => guardOK tip pos h

def branch (topic : Topic) (tip : Tip) (p : Option Position) (f : Frame) (h : Fields) : Branch :=
  if topic = .validate then .validation
  else if positionOK tip h p = false then .reject
  else
    let n := (BitVec.ofNat 64 h.height).toNat
    if n = tip.height.toNat ∧ nevm f = be 32 tip.nevmHash.toNat then
      if tip.sysHash ≠ 0 ∧ sys f = be 32 tip.sysHash.toNat then .retry else .reject
    else if n ≠ (tip.height + 1).toNat ∨ h.parent ≠ be 32 tip.nevmHash.toNat then .reject
    else if sys f = be 32 0 then .candidate else .stage

theorem stage_fields {topic : Topic} {tip : Tip} {p : Option Position} {f : Frame} {h : Fields}
    (ok : branch topic tip p f h = .stage) :
    topic ≠ .validate ∧ (∀ pos, p = some pos → guardOK tip pos h = true) ∧
    (BitVec.ofNat 64 h.height).toNat = (tip.height + 1).toNat ∧
    h.parent = be 32 tip.nevmHash.toNat ∧ sys f ≠ be 32 0 := by
  unfold branch at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i submit
    split at ok
    · contradiction
    · rename_i guardedOK
      split at ok
      · split at ok <;> contradiction
      · split at ok
        · contradiction
        · rename_i adjacent
          split at ok
          · contradiction
          · rename_i nonzero
            have tested : ∀ pos, p = some pos → guardOK tip pos h = true := by
              intro pos eq
              subst p
              change ¬ guardOK tip pos h = false at guardedOK
              cases value : guardOK tip pos h with
              | false => exact (guardedOK value).elim
              | true => rfl
            exact ⟨submit, tested, Classical.byContradiction (fun no => adjacent (.inl no)),
              Classical.byContradiction (fun no => adjacent (.inr no)), nonzero⟩

/-! ## Association to a checked history

Topic, tip and bytes are observations. Activation is determined by
ProofReceiptBlock (params/config.go 723-724,1104-1109).
validateNEVMData looks at the publishing height (core/blockchain.go
1662-1709). The transaction's own rule is evaluated one height later.
Block numbers representing hashes mean the raw bytes read big-endian,
including SYS. No display reversal.

Only a fresh selected append is used. The comparisons with the history
are additional consistency checks. A retry can return success without
replacing buffered metadata. Partial flush and selection are external.
-/

def activeAt (fork : Option Nat) (height : Nat) : Bool :=
  match fork with
  | none => false
  | some start => decide (start ≤ height)

def predecessorSYS (book : Book) : Nat → Option Buf
  | 0 => some []
  | n+1 => (book.headers[n]?).map (fun x => be 32 x.source.toNat)

def pairedPosition (book : Book) (a : Record) (tip : Tip) : Option Position → Bool
  | none => true
  | some p => decide (p.1 = a.current.block.height ∧
      predecessorSYS book a.current.parentIndex = some tip.parentSYS)

structure Request where
  topic : Topic
  tip : Tip
  bytes : Buf

structure Decoded where
  pos : Option Position
  frame : Frame
  fields : Fields

def associated (fork : Option Nat) (book : Book) (a : Record)
    (r : Request) (v : Decoded) : Bool :=
  let c := a.current
  let f := v.frame
  decide (branch r.topic r.tip v.pos f v.fields = .stage ∧
    pairedPosition book a r.tip v.pos = true ∧
    r.tip.height.toNat = c.parentIndex ∧ r.tip.nevmHash = c.block.predecessor ∧
    v.fields.height = c.block.height ∧
    nevm f = be 32 c.block.nevm.toNat ∧ sys f = be 32 c.block.source.toNat ∧
    ordinary (entries f) = c.block.ordinary.map (fun q => List.ofFn q) ∧
    receipts (entries f) = c.block.keys.map typed ∧
    activeAt fork c.block.height = c.enabled)

def inspect (fork : Option Nat) (book : Book) (a : Record) (r : Request) :
    Option Decoded := do
  let pair ← incoming r.topic r.bytes
  let h ← unpackBlock pair.2
  let v : Decoded := ⟨pair.1, pair.2, h⟩
  if associated fork book a r v then some v else none

variable {fork : Option Nat} {book : Book} {a : Record} {r : Request} {v : Decoded}

theorem inspect_iff :
    inspect fork book a r = some v ↔
    incoming r.topic r.bytes = some (v.pos, v.frame) ∧
    Compared v.frame v.fields ∧ associated fork book a r v = true := by
  unfold inspect
  constructor
  · intro ok
    obtain ⟨⟨p, f⟩, read, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨h, header, test⟩ := Option.bind_eq_some_iff.mp more
    change (if associated fork book a r ⟨p, f, h⟩ then some (Decoded.mk p f h) else none) =
      some v at test
    split at test
    · rename_i agree
      have eq := Option.some.inj test
      subst v
      exact ⟨read, compared_iff.mp header, agree⟩
    · contradiction
  · rintro ⟨read, header, agree⟩
    refine Option.bind_eq_some_iff.mpr ⟨(v.pos, v.frame), read, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨v.fields, compared_iff.mpr header, ite_eq_left agree⟩

structure Link (fork : Option Nat) (a : Record) (r : Request) (v : Decoded) : Prop where
  valid : Valid v.frame
  header : Compared v.frame v.fields
  staged : branch r.topic r.tip v.pos v.frame v.fields = .stage
  height : v.fields.height = a.current.block.height
  parent : v.fields.parent = be 32 a.current.block.predecessor.toNat
  blockHash : nevm v.frame = be 32 a.current.block.nevm.toNat
  sysHash : sys v.frame = be 32 a.current.block.source.toNat
  nonzero : sys v.frame ≠ be 32 0
  plain : ordinary (entries v.frame) = a.current.block.ordinary.map (fun q => List.ofFn q)
  tags : receipts (entries v.frame) = a.current.block.keys.map typed
  activation : activeAt fork a.current.block.height = a.current.enabled

theorem linked (ok : inspect fork book a r = some v) : Link fork a r v := by
  obtain ⟨read, header, agree⟩ := inspect_iff.mp ok
  unfold associated at agree
  dsimp only at agree
  obtain ⟨stage, _, _, tip, height, block, source, plain, tags, enabled⟩ :=
    of_decide_eq_true agree
  obtain ⟨_, _, _, parent, nz⟩ := stage_fields stage
  rw [tip] at parent
  exact ⟨(incoming_iff.mp read).1, header, stage, height, parent, block, source, nz,
    plain, tags, enabled⟩

theorem guarded_parent (ok : inspect fork book a r = some v) (guardedTopic : r.topic = .guarded) :
    ∃ pos, v.pos = some pos ∧
      r.bytes = (little 8 a.current.block.height ++ pos.2) ++ serialize v.frame ∧
      predecessorSYS book a.current.parentIndex = some r.tip.parentSYS ∧
      ((a.current.block.height = 1 ∧ pos.2 = be 32 0 ∧ r.tip.parentSYS = []) ∨
       (1 < a.current.block.height ∧ pos.2 ≠ be 32 0 ∧ pos.2 = r.tip.parentSYS)) := by
  obtain ⟨read, _, agree⟩ := inspect_iff.mp ok
  have bytes := (incoming_iff.mp read).2
  rw [guardedTopic] at bytes
  unfold associated at agree
  dsimp only at agree
  obtain ⟨stage, paired, _⟩ := of_decide_eq_true agree
  cases posEq : v.pos with
  | none =>
    rw [posEq] at bytes
    exact False.elim bytes
  | some pos =>
    have g := (stage_fields stage).2.1 pos posEq
    unfold guardOK at g
    have parent := (parent_iff pos r.tip.parentSYS).mp (of_decide_eq_true g).2.2.1
    rw [posEq, pairedPosition] at paired
    obtain ⟨num, prev⟩ := of_decide_eq_true paired
    rw [posEq] at bytes
    have enc : r.bytes = (little 8 pos.1 ++ pos.2) ++ serialize v.frame := bytes.2.2
    rw [num] at enc parent
    exact ⟨pos, rfl, enc, prev, parent⟩

theorem split_exact (ok : inspect fork book a r = some v) :
    versions (entries v.frame) = a.current.block.ordinary ∧
    proofs (entries v.frame) = a.current.block.keys ∧
    journal (entries v.frame) = a.current.block.row := by
  have s := linked ok
  have inverse (xs : List Hash) :
      (xs.map (fun q => List.ofFn q)).map SourceHistory.unpack = xs ∧
      (xs.map typed).map (fun x => SourceHistory.unpack x.tail) = xs := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons q xs ih =>
      have same : SourceHistory.unpack (typed q).tail = q := SourceHistory.unpack_encode q
      constructor
      · rw [List.map_cons, List.map_cons, SourceHistory.unpack_encode, ih.1]
      · rw [List.map_cons, List.map_cons, same, ih.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [versions, s.plain]
    exact (inverse _).1
  · rw [proofs, s.tags]
    exact (inverse _).2
  · rw [journal_order s.valid.members, s.plain, s.tags]; rfl

theorem all_keys (ok : inspect fork book a r = some v) (q : Hash) :
    typed q ∈ entries v.frame ↔ q ∈ a.current.block.keys := by
  rw [← proof_member (linked ok).valid.members, (split_exact ok).2.1]

theorem bad_branch {p : Option Position} {f : Frame} {h : Fields}
    (read : incoming r.topic r.bytes = some (p, f)) (block : unpackBlock f = some h)
    (other : branch r.topic r.tip p f h ≠ .stage) : inspect fork book a r = none := by
  cases found : inspect fork book a r with
  | none => rfl
  | some y =>
    obtain ⟨get, header, _⟩ := inspect_iff.mp found
    obtain ⟨pos, frame⟩ := Prod.mk.inj (Option.some.inj (get.symm.trans read))
    have hdr := compared_iff.mpr header
    rw [frame] at hdr
    have eq := Option.some.inj (hdr.symm.trans block)
    have stage := (linked found).staged
    rw [pos, frame, eq] at stage
    exact (other stage).elim

/-! ## Wire to receipt(bytes32)

core/vm/contracts.go 225-238,1242-1260. The argument carries no
type byte. core/evm.go 77-90 and core/execution_context.go 159-166
read the parent during non-genesis execution. A local read error is
sticky (core/state_processor.go 58-65). A nil result on its own is
not evidence of a successful negative observation.
-/

def fetch (target : Buf) : List Buf → Option Buf
  | [] => none
  | x :: xs => if x = target then some x else fetch target xs

theorem fetch_iff {x e : Buf} {xs : List Buf} :
    fetch e xs = some x ↔ x = e ∧ e ∈ xs := by
  induction xs with
  | nil => simp [fetch]
  | cons y ys ih =>
    by_cases same : y = e
    · subst y
      simp [fetch, eq_comm]
    · rw [fetch, ite_eq_right same, ih]
      simp [Ne.symm same]

/-- Look up the typed bytes of the actual ordinal read. No presumed
equality between a Core attachment ordinal and a mixed vector slot. -/
def fromWire (book : Book) (a : Record) (f : Frame) : Option Hash := do
  let q ← SourceDecision.atOrdinal book a
  let e ← fetch (typed q) (entries f)
  SourceDecision.tagId e

theorem fromWire_iff {f : Frame} {q : Hash} :
    fromWire book a f = some q ↔
      SourceDecision.packet book a = some (a.wire, typed q) ∧ typed q ∈ entries f := by
  unfold fromWire
  constructor
  · intro ok
    obtain ⟨id, ordinal, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e, found, tag⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨eq, listed⟩ := fetch_iff.mp found
    have same := OuterSource.tag_eq (eq.symm.trans (SourceDecision.tagId_iff.mp tag))
    subst id
    exact ⟨SourceDecision.ordinal_iff.mp ordinal, listed⟩
  · rintro ⟨ordinal, mem⟩
    refine Option.bind_eq_some_iff.mpr ⟨q, SourceDecision.ordinal_iff.mpr ordinal, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨typed q, fetch_iff.mpr ⟨rfl, mem⟩,
      SourceDecision.tagId_iff.mpr rfl⟩

/-- A separate direct adapter comparison. This takes an arbitrary batch
and arbitrary callbacks. It never requires a registered execution,
successful storage, positive proof or nonzero receipt. The equality
test compares the full type and ID after reading the Core ordinal. -/
def dispatchID (c : Capture) (tx : V33.NativeRoute.Context) (fork : Option Nat)
    (id : Hash) (xs : Calls) : Option Bool :=
  if List.ofFn id = List.ofFn V33.NativeRoute.zero then some false
  else SourceDecision.lookupCall c (prior tx) (activeAt fork tx.number) 0x67 (query id) xs

theorem dispatch_eq (c : Capture) (tx : V33.NativeRoute.Context) (fork : Option Nat)
    (batch : V33.Guest.Batch) (xs : Calls) :
    dispatchID c tx fork (receiptId batch) xs =
      SourceDecision.adapter c (prior tx) (activeAt fork tx.number)
        (V33.NativeRoute.Finalized.direct (V33.Guest.outputStatement batch)) xs := by
  let s := V33.Guest.outputStatement batch
  let id := keccak (V33.NativeRoute.abiWords V33.Guest.key (V33.NativeRoute.uint s))
  have same : id = receiptId batch := by
    change keccak (V33.NativeRoute.abiWords V33.Guest.key (V33.NativeRoute.uint s)) =
      keccak (List.ofFn V33.Guest.key ++ List.ofFn s)
    rw [V33.NativeRoute.abiWords, V33.NativeRoute.uint_bytes]
  rw [SourceDecision.adapter, (V33.NativeRoute.Finalized.direct_shape _).2.2, Option.bind_some]
  change dispatchID c tx fork (receiptId batch) xs = dispatchID c tx fork id xs
  rw [same]

def directWire (fork : Option Nat) (book : Book) (a : Record) (r : Request)
    (batch : V33.Guest.Batch) (c : Capture) (tx : V33.NativeRoute.Context)
    (xs : Calls) : Option Bool := do
  let v ← inspect fork book a r
  let id ← fromWire book a v.frame
  if typed id = typed (receiptId batch) then dispatchID c tx fork id xs else none

/-- Both true and false are reflected. If the conjunction fails for
both answers there is no completed comparison. This is a field-level
identity, independent of whether tx actually executes on this parent.
The registered path below derives that association. -/
theorem direct_iff {batch : V33.Guest.Batch} {c : Capture} {tx : V33.NativeRoute.Context}
    {xs : Calls} {ans : Bool} :
    directWire fork book a r batch c tx xs = some ans ↔
      (∃ v, inspect fork book a r = some v) ∧
      SourceDecision.packet book a = some (a.wire, typed (receiptId batch)) ∧
      receiptId batch ∈ a.current.block.keys ∧
      SourceDecision.adapter c (prior tx) (activeAt fork tx.number)
        (V33.NativeRoute.Finalized.direct (V33.Guest.outputStatement batch)) xs = some ans := by
  unfold directWire
  rw [← dispatch_eq]
  constructor
  · intro ok
    obtain ⟨v, parsed, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨id, seen, test⟩ := Option.bind_eq_some_iff.mp more
    split at test
    · rename_i agree
      have same := OuterSource.tag_eq agree
      subst id
      obtain ⟨raw, mem⟩ := fromWire_iff.mp seen
      exact ⟨⟨v, parsed⟩, raw, (all_keys parsed _).mp mem, test⟩
    · contradiction
  · rintro ⟨⟨v, parsed⟩, raw, mem, ansEq⟩
    refine Option.bind_eq_some_iff.mpr ⟨v, parsed, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨receiptId batch,
      fromWire_iff.mpr ⟨raw, (all_keys parsed _).mpr mem⟩,
      by rw [ite_eq_left rfl]; exact ansEq⟩

def wireCall (fork : Option Nat) (book : Book) (a : Record) (f : Frame)
    (c : Capture) (tx : V33.NativeRoute.Context) (calls : Calls) : Option Bool := do
  let id ← fromWire book a f
  SourceDecision.lookupCall c (prior tx) (activeAt fork tx.number) 0x67 (query id) calls

variable {U B K A D : Type} {bits : Nat} {env : Policy}
  {log : SourceReadback.Log} {qs : List (Command U)}
  {b : Bound U} {m : Engine B K A} {ev : Evidence D}
  {c : Capture} {db : Index} {row : SubmissionBinding.Row U D}
  {obs : Observations} {calls : Calls}

variable [DecidableEq U]

theorem receipt (parsed : inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row)) :
    let x := atHistory b m ev
    let q := receiptId x.batch
    fromWire book a v.frame = some q ∧
    (proofs (entries v.frame)).Nodup ∧
    activeAt fork a.current.block.height = true ∧
    activeAt fork x.ctx.number = true ∧
    journal (entries v.frame) = db.journal a.current.block.height ∧
    nevm v.frame = be 32 (db.canonical a.current.block.height).toNat := by
  intro x q
  have source := linked parsed
  obtain ⟨decoded, join, _⟩ := SourceLiveIndex.check_iff.mp live
  have gate := (SourceLiveIndex.joined_reads join).1
  obtain ⟨hist, picked, stored, _, level, _⟩ := SourceHistory.gate_parts gate
  obtain ⟨hdr, _, _, inputs⟩ := SourceHistory.parts (Bool.and_eq_true_iff.mp hist).2
  obtain ⟨unique, keys, _⟩ := SourceHistory.input_checks inputs
  have chosen : SourceHistory.chosen book a q = true := picked
  obtain ⟨u, found, _, id⟩ := (SourceHistory.chosen_iff hist q).mp chosen
  have keyMem : q ∈ a.current.block.keys :=
    (keys q).mpr ⟨u, List.mem_of_getElem? found, id⟩
  have atRaw : SourceDecision.packet book a = some (a.wire, typed q) :=
    SourceDecision.ordinal_iff.mp (SourceDecision.binding live).2.2.2.1
  have tagMem : typed q ∈ a.current.block.keys.map typed :=
    List.mem_map.mpr ⟨q, keyMem, rfl⟩
  have active : activeAt fork a.current.block.height = true := by
    apply source.activation.trans
    apply hdr.enabled
    intro empty
    rw [empty] at tagMem
    contradiction
  have next : activeAt fork x.ctx.number = true := by
    have successor : x.ctx.number = a.current.block.height + 1 := level
    rw [successor]
    cases fork with
    | none => simp [activeAt] at active
    | some start =>
      simp only [activeAt, decide_eq_true_eq] at active ⊢
      exact Nat.le_trans active (Nat.le_succ _)
  obtain ⟨head, floor, rows⟩ := SourceHistory.stored_cells stored
  obtain ⟨height, _, canon, saved, _⟩ := SourceHistory.header_cells hdr
  have top : db.head = a.current.block.height := head.trans height
  obtain ⟨valid, index⟩ := SourceLiveIndex.decode_iff.mp decoded
  have low : db.floor ≤ db.head := by
    rw [← index]
    exact (SourceLiveIndex.boundaries valid).2.2.2.1
  have kept : (SourceHistory.after book a).floor ≤ a.current.block.height :=
    floor.symm.le.trans (low.trans top.le)
  obtain ⟨same, rowEq, _⟩ := rows _ kept height.symm.le
  have canonical := (same.trans canon).trans hdr.canonical
  have journalEq := (rowEq.trans saved).trans hdr.row
  obtain ⟨_, split, ordered⟩ := split_exact parsed
  refine ⟨fromWire_iff.mpr ⟨atRaw, (all_keys parsed q).mpr keyMem⟩,
    ?_, active, next, ordered.trans journalEq.symm, ?_⟩
  · rw [split]
    exact unique
  · change db.canonical a.current.block.height = a.current.block.nevm at canonical
    rw [canonical]
    exact source.blockHash

/-- No answer is assumed. The byte-directed execution agrees on
every callback list, including missing, stale and failed reads. -/
theorem callback_eq (parsed : inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (xs : Calls) :
    let x := atHistory b m ev
    wireCall fork book a v.frame c x.ctx xs =
      SourceDecision.read book a c x.ctx row.observed xs := by
  intro x
  obtain ⟨id, _, _, active, _⟩ := receipt parsed live
  change wireCall fork book a v.frame c (atHistory b m ev).ctx xs =
    SourceDecision.read book a c (atHistory b m ev).ctx row.observed xs
  rw [SourceDecision.read_eq live]
  unfold wireCall
  simp only [id, Option.bind_eq_bind, Option.bind_some]
  rw [SourceDecision.lookup_query, ite_eq_left active]; rfl

def check (fork : Option Nat) (r : Request) (bits : Nat) (env : Policy)
    (book : Book) (a : Record) (obs : Observations) (calls : Calls)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) :
    Option (Decoded × Capture × Index × SubmissionBinding.Row U D) := do
  let v ← inspect fork book a r
  let c ← SourceReads.collect obs
  let t ← SourceLiveIndex.check bits env book a c log qs b m ev
  if (wireCall fork book a v.frame c (atHistory b m ev).ctx calls).isSome then
    some (v, c, t)
  else none

theorem check_iff :
    check fork r bits env book a obs calls log qs b m ev = some (v, c, db, row) ↔
      inspect fork book a r = some v ∧
      SourceDecision.check bits env book a obs calls log qs b m ev = some (c, db, row) := by
  rw [SourceDecision.check_iff]
  unfold check
  constructor
  · intro ok
    obtain ⟨w, parsed, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨d, collected, rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨index, y⟩, live, test⟩ := Option.bind_eq_some_iff.mp rest
    split at test
    · rename_i done
      have eq : (w, d, index, y) = (v, c, db, row) := Option.some.inj test
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      rw [← callback_eq parsed live]
      exact ⟨parsed, collected, live, done⟩
    · contradiction
  · rintro ⟨parsed, collected, live, yes⟩
    refine Option.bind_eq_some_iff.mpr ⟨v, parsed, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨c, collected, ?_⟩
    rw [← callback_eq parsed live] at yes
    exact Option.bind_eq_some_iff.mpr ⟨(db, row), live, ite_eq_left yes⟩

/-! The Header in the checked book can be recovered from the actual
wire fields and the activation schedule. An arbitrary external Policy
still requires its interpretation of those fields and attachments. -/

def asBlock (x : Buf) : Block := BitVec.ofNat 256 (number x)

theorem asBlock_be (x : Block) : asBlock (be 32 x.toNat) = x := by
  have fit : x.toNat < 256^32 := x.isLt
  rw [asBlock, number_be 32 _ fit]
  simp [BitVec.ofNat_toNat]

def wireHeader (fork : Option Nat) (v : Decoded) : SourceHistory.Header :=
  ⟨asBlock (sys v.frame), asBlock (nevm v.frame), asBlock v.fields.parent,
    ordinary (entries v.frame), receipts (entries v.frame), activeAt fork v.fields.height⟩

theorem recovered (parsed : inspect fork book a r = some v) :
    wireHeader fork v = SourceHistory.fields a.current.block a.current.enabled := by
  have link := linked parsed
  rw [wireHeader, link.sysHash, link.blockHash, link.parent, asBlock_be,
    asBlock_be, asBlock_be, link.plain, link.tags, link.height, link.activation]; rfl

theorem selected_header (ok : check fork r bits env book a obs calls log qs b m ev =
    some (v, c, db, row)) :
    let i := v.fields.height - 1
    book.headers[i]? = some (wireHeader fork v) ∧
    SourceHistory.blockAt book i = some (asBlock v.fields.parent) ∧
    SourceHistory.carrier env.first i (wireHeader fork v) = a.current.block ∧
    asBlock (nevm v.frame) = db.canonical v.fields.height := by
  intro i
  obtain ⟨parsed, old⟩ := check_iff.mp ok
  have live := (SourceDecision.check_iff.mp old).2.1
  have gate := (SourceLiveIndex.joined_reads (SourceLiveIndex.check_iff.mp live).2.1).1
  have hist := (SourceHistory.gate_parts gate).1
  have hdr := (SourceHistory.parts (Bool.and_eq_true_iff.mp hist).2).1
  have src := linked parsed
  have atIndex : i = a.current.parentIndex := by
    change v.fields.height - 1 = _
    rw [src.height, hdr.level, Nat.add_sub_cancel]
  rw [atIndex, recovered parsed, src.parent, asBlock_be, src.height,
    (receipt parsed live).2.2.2.2.2, asBlock_be]
  exact ⟨hdr.found, hdr.parent, SourceHistory.reconstruct _ hdr.level hdr.core, rfl⟩

/-- Every receipt belongs to an original input, and every raw packet
at every ordinal retains the release check. No index equality between
the lists, deduplication of attempts or authenticity premise is used. -/
theorem attachments (ok : check fork r bits env book a obs calls log qs b m ev =
    some (v, c, db, row)) (q : Hash) :
    let source := asBlock (sys v.frame)
    (typed q ∈ entries v.frame ↔ ∃ w, SourceHistory.occurrence book source w (typed q)) ∧
    (∀ (j : Nat) (w : Buf),
      (book.raw source).bind (fun ps => ps[j]?) = some (w, typed q) →
      typed q ∈ entries v.frame ∧
      V33.NativeRoute.Release.accepts bits env.bad w (typed q) = true) := by
  intro source
  obtain ⟨parsed, old⟩ := check_iff.mp ok
  have live := (SourceDecision.check_iff.mp old).2.1
  have gate := (SourceLiveIndex.joined_reads (SourceLiveIndex.check_iff.mp live).2.1).1
  have hist := (SourceHistory.gate_parts gate).1
  obtain ⟨_, _, raw, inputs⟩ := SourceHistory.parts (Bool.and_eq_true_iff.mp hist).2
  obtain ⟨_, keys, passes⟩ := SourceHistory.input_checks inputs
  have sourceEq : source = a.current.block.source := by
    change asBlock (sys v.frame) = _
    rw [(linked parsed).sysHash, asBlock_be]
  rw [sourceEq]
  have each (j : Nat) (w : Buf)
      (seen : (book.raw a.current.block.source).bind (fun ps => ps[j]?) = some (w, typed q)) :
      typed q ∈ entries v.frame ∧ V33.NativeRoute.Release.accepts bits env.bad w (typed q) = true := by
    obtain ⟨x, pos, wire, tag⟩ := (SourceHistory.raw_iff raw j w (typed q)).mp seen
    have id := OuterSource.tag_eq tag
    have mem := List.mem_of_getElem? pos
    have verified := passes x mem
    rw [wire, id] at verified
    exact ⟨(all_keys parsed q).mpr ((keys q).mpr ⟨x, mem, id⟩), verified⟩
  refine ⟨⟨?_, ?_⟩, each⟩
  · intro present
    obtain ⟨x, mem, id⟩ := (keys q).mp ((all_keys parsed q).mp present)
    obtain ⟨j, pos⟩ := List.mem_iff_getElem?.mp mem
    have e := (SourceHistory.raw_iff raw j x.wire (typed q)).mpr
      ⟨x, pos, rfl, congrArg typed id⟩
    obtain ⟨ps, read, get⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨x.wire, ps, j, read, get⟩
  · rintro ⟨w, ps, j, read, get⟩
    exact (each j w (Option.bind_eq_some_iff.mpr ⟨ps, read, get⟩)).1

def vectorStart (f : Frame) : Buf :=
  nevm f ++ txRoot f ++ receiptRoot f ++ compact (data f).length ++ data f ++
    sys f ++ compact (entries f).length

def pack (xs : List Buf) := xs.flatMap (fun x => compact x.length ++ x)

theorem serialized_slot {f : Frame} {left right : List Buf} {q : Hash}
    (atWire : entries f = left ++ typed q :: right) :
    serialize f = (vectorStart f ++ pack left) ++
      ((0x21 :: 0x02 :: List.ofFn q) ++ (pack right ++ (changes.put (diff f) ++ btc (normalize f)))) := by
  have encoded : compact (typed q).length ++ typed q = 0x21 :: 0x02 :: List.ofFn q := by
    rw [← entry_put true]
    exact (receipt_bytes q).1
  rw [layout]
  simp only [vectorStart, pack, atWire, List.flatMap_append, List.flatMap_cons, encoded,
    List.append_assoc]

/-- Extraction in the original mixed order and the actual journal order.
Only the former locates the CompactSize-delimited byte segment. -/
theorem occurrence (ok : check fork r bits env book a obs calls log qs b m ev =
    some (v, c, db, row)) :
    let q := receiptId (atHistory b m ev).batch
    SourceDecision.packet book a = some (a.wire, typed q) ∧
    (∃ left right, entries v.frame = left ++ typed q :: right ∧
      (entries v.frame)[left.length]? = some (typed q) ∧
      proofs (entries v.frame) = proofs left ++ q :: proofs right ∧
      db.journal a.current.block.height =
        ordinary (entries v.frame) ++ (receipts left ++ typed q :: receipts right) ∧
      serialize v.frame = (vectorStart v.frame ++ pack left) ++
        ((0x21 :: 0x02 :: List.ofFn q) ++
          (pack right ++ (changes.put (diff v.frame) ++ btc (normalize v.frame))))) := by
  intro q
  obtain ⟨parsed, old⟩ := check_iff.mp ok
  have live := (SourceDecision.check_iff.mp old).2.1
  obtain ⟨read, _, _, _, rowEq, _⟩ := receipt parsed live
  obtain ⟨raw, listed⟩ := fromWire_iff.mp read
  obtain ⟨left, right, split⟩ := List.mem_iff_append.mp listed
  obtain ⟨ids, order, atIndex⟩ := proof_position (linked parsed).valid.members left right q split
  exact ⟨raw, left, right, split, atIndex, ids, rowEq.symm.trans order, serialized_slot split⟩

open V33.NativeRoute.Finalized (wide payloadFrom body tuple intoStored execution)

/-- Separate wire tag 02, index metadata version 01, marker value
01 and payload version 01. The output digest is untagged in the
36-byte call. No inference of a physical invocation is made. -/
theorem accepted (width : 32 ≤ bits)
    (ok : check fork r bits env book a obs calls log qs b m ev = some (v, c, db, row)) :
    let x := atHistory b m ev
    let q := receiptId x.batch
    let t := row.observed.call
    let n := wide t.pending.number
    let h := a.current.block.height
    v.fields.height = db.head ∧
    List.ofFn (keccak v.fields.header) = be 32 (db.canonical h).toNat ∧
    prior x.ctx = ⟨h, a.current.block.nevm⟩ ∧
    typed q = 0x02 :: List.ofFn q ∧
    c.metadata.2 = 1 :: (be 8 c.head ++ be 8 c.floor) ∧
    SourceLiveIndex.marker (typed q) h =
      (0x77 :: 0x02 :: (List.ofFn q ++ be 8 h), [1]) ∧
    payloadFrom t.addresses.diamond n n t.calldata =
      some (1 :: body (tuple t.old (intoStored t.pending))) ∧
    query q = [0x19, 0x8a, 0x27, 0xaa] ++ List.ofFn q ∧
    wireCall fork book a v.frame c x.ctx calls = some true ∧
    invoke db (prior x.ctx) x.ctx.active 0x67 (query q) = some (List.ofFn q) ∧
    execution db x.ctx t.addresses.diamond t.old t.pending = some true ∧
    V33.Guest.adapter keccak (V33.NativeRoute.projected db (prior x.ctx))
      V33.Guest.key [V33.Guest.outputStatement x.batch] [] ∧
    SourceDecision.route ev.provider c x.ctx x.batch t calls = some true := by
  intro x q t n h
  obtain ⟨parsed, old⟩ := check_iff.mp ok
  obtain ⟨raw, live, _⟩ := SourceDecision.check_iff.mp old
  have link := linked parsed
  have block := (receipt parsed live).2.2.2.2.2
  have metadata := (SourceLiveIndex.boundaries (SourceReads.collect_iff.mp raw).2.1).1
  obtain ⟨view, height, exec, _, _, guest, _, echo⟩ := SourceDecision.at_parent old
  have wire := (callback_eq parsed live calls).trans (SourceDecision.completed old).1
  have payload := (SourceDecision.transport width old).2.2.2.2.1
  refine ⟨link.height.trans height, link.header.blockHash.symm.trans block,
    view, rfl, congrArg Prod.snd metadata, ?_, payload, ?_, wire, echo, exec, guest,
    SourceDecision.route_registered width old⟩
  · simp [SourceLiveIndex.marker, SourceLiveIndex.liveKey, typed]
  · have method : be 4 0x198a27aa = [0x19, 0x8a, 0x27, 0xaa] := by decide
    rw [query, method]

theorem stored_wire {store : Buf → Option Buf} {freezer : Nat → Option Buf}
    (iter : SourceReads.Storage obs store) (points : SourceReads.PointStorage obs store freezer)
    (width : 32 ≤ bits)
    (ok : check fork r bits env book a obs calls log qs b m ev = some (v, c, db, row)) :
    let q := receiptId (atHistory b m ev).batch
    let h := a.current.block.height
    let tag := typed q
    store (SourceLiveIndex.journalKey h) =
      some (SourceLiveIndex.rlpList (ordinary (entries v.frame) ++ receipts (entries v.frame))) ∧
    (if h < c.frozen then freezer h else store (SourceLiveIndex.canonicalKey h)) =
      some (nevm v.frame) ∧
    store (SourceLiveIndex.marker tag h).1 = some [1] ∧
    store (SourceLiveIndex.liveKey tag) = some (be 8 (db.live tag)) ∧ 0 < db.live tag := by
  intro q h tag
  obtain ⟨parsed, old⟩ := check_iff.mp ok
  obtain ⟨pos, countRead, markerRead, canon, saved, _⟩ :=
    SourceDecision.stored_receipt iter points width old
  have associatedFrame := linked parsed
  have live := (SourceDecision.check_iff.mp old).2.1
  have rowEq := (receipt parsed live).2.2.2.2.1
  rw [← rowEq, journal_order associatedFrame.valid.members] at saved
  rw [← associatedFrame.blockHash] at canon
  exact ⟨saved, canon, markerRead, countRead, pos⟩

/-! ## The optional refinement never filters the population

No data from the request replaces the sender observation or external
result. Drop the optional evidence on a failed join, never the case.
The original attempt list and full journal remain in the family. -/

def evidence (fork : Option Nat) (book : Book) (request : Option Request)
    (input : Option SourceReads.InputReads) : Option SourceReads.InputReads := do
  let r ← request
  let i ← input
  let _ ← inspect fork book i.1 r
  some i

def review (fork : Option Nat) (request : Option Request) (bits : Nat)
    (env : Policy) (book : Book) (input : Option SourceReads.InputReads)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) (sender : Readback) (z : Result) :=
  SourceDecision.review bits env book (evidence fork book request input)
    log qs b m ev sender z

theorem review_eq (width : 32 ≤ bits) (request : Option Request)
    (input : Option SourceReads.InputReads) (sender : Readback) (z : Result) :
    review fork request bits env book input log qs b m ev sender z =
      (verdict bits env.bad qs b m ev sender z).review := by
  apply Bool.eq_iff_iff.mpr
  exact SourceDecision.review_exact width (evidence fork book request input) z

section Population
open Finset

variable {C T : Type} (labels : C → T) (jobs : T → Bound U)
  (build : C → FixedExecution.App U → Engine B K A) (evs : C → Evidence D)
  (commands : List (Command U)) (logs : C → SourceReadback.Log)
  (books : C → Book) (inputs : C → Option SourceReads.InputReads)
  (requests : C → Option Request) (records : C → Readback) (result : C → Result) (cs : Finset C)

theorem audit_eq (width : 32 ≤ bits) :
    (cs.filter fun i => review fork (requests i) bits env (books i) (inputs i)
      (logs i) commands (jobs (labels i)) (build i (jobs (labels i)).app)
      (evs i) (records i) (result i) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) evs cs
      (AcceptedClasses.collect commands) result :=
  SourceDecision.audit_eq (env := env) labels jobs build evs commands logs books
    (fun i => evidence fork (books i) (requests i) (inputs i)) records result cs width

end Population

/-! ## Pin checks for the verification server

Run this module under Lean 4.35.0 with the PR proof imports available.
The guards are finite executable checks, separate from the proofs.
With dependencies already cached, in the 13f9173 module root run

    GOWORK=off GOPROXY=off GOTOOLCHAIN=local go test -mod=readonly -count=1 ./syscoin/wire -run '^TestNEVMProofReceipt$'

In the complete e0c5eb3a module root the corresponding consumer tests are

    GOWORK=off GOPROXY=off GOTOOLCHAIN=local go test -mod=readonly -count=1 ./core/types -run '^TestNEVMPayloadDeserializeEnvelopeMismatch$'
    GOWORK=off GOPROXY=off GOTOOLCHAIN=local go test -mod=readonly -count=1 ./eth -run '^TestNative(ProofReceiptActivation|PoDAProofLookup)$'

syscoin/wire/nevmblock_test.go 109-134, TestNEVMProofReceipt.
The exact 232 bytes in hex with run lengths are
00*129  02 20  00*32  21 02  00*67
SHA-256 6b4e176c0f87e80efd02aa9d359140f5319bcde5b2cc444245c29d4af95e6afb.
Changing just byte 164 (zero based) to 01 still serializes, then
DeserializePoDA fails. SHA-256 of that serialized input is
329498b8c652277d507f27961cc142aef29cca5dfb6c78973290fb0c15d9ab8c.
The original is positive only at the wire layer. Block data is empty.
-/

def sample (tag : BitVec 8) : Frame :=
  let z : Buf := List.replicate 32 0
  (z, z, z, [], z, [z, tag :: z], ([], [], []), z)

def sampleBytes (tag : BitVec 8) : Buf :=
  List.replicate 129 0 ++ [2, 32] ++ List.replicate 32 0 ++ [33, tag] ++ List.replicate 67 0

#guard serialize (sample 2) == sampleBytes 2
#guard decode (sampleBytes 2) == some (sample 2)
#guard (unpackBlock (sample 2)).isNone
#guard (exactRead (envelope false) (sampleBytes 2)).isNone
#guard serialize (sample 1) == sampleBytes 1
#guard (decode (sampleBytes 1)).isNone
#guard (decode ((sampleBytes 2).take 231)).isNone
#guard (envelope true).get (sampleBytes 2 ++ [7]) == some (sample 2, [7])
#guard (decode (sampleBytes 2 ++ [7])).isNone
#guard (count.get [0xfd, 0x21, 0]).isNone
#guard count.get [0xfd, 0xfd, 0] == some (253, [])
#guard (count.get [0xfe, 0, 0, 1]).isNone
#guard count.get [0xfe, 0, 0, 1, 0] == some (65536, [])
#guard count.get [0xff, 0, 0, 0, 0, 1, 0, 0, 0] == some (4294967296, [])

/-! Sysgeth core/types/nevm_payload_test.go 297ff, nevmPayloadTestWire.
Empty trie and uncle constants from core/types/hashes.go. Build the
exact header from its serialized fields independently of project.
The body has two empty lists and no withdrawals. The 696 bytes are
Keccak(header) || trie || trie || fd 11 02 || f9 02 0e || header ||
c0 c0 || 21 43 || 00*30 || 00*4 || 65 || 00*31.
Only the envelope tx root changes in the negative case. -/

def emptyTrie : Buf :=
  be 32 0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421

def headerFixture : Buf :=
  [0xf9, 0x02, 0x09, 0xa0, 1] ++ List.replicate 31 0 ++ [0xa0] ++
  be 32 0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347 ++
  [0x94] ++ List.replicate 20 0 ++ [0xa0] ++ List.replicate 32 0 ++
  [0xa0] ++ emptyTrie ++ [0xa0] ++ emptyTrie ++ [0xb9, 1, 0] ++ List.replicate 256 0 ++
  [0x80, 7, 0x84, 1, 0xc9, 0xc3, 0x80, 0x80, 0x2a, 0x98] ++
  be 24 0x6c6f63616c2070726f76656e616e63652066697874757265 ++
  [0xa0] ++ List.replicate 32 0 ++ [0x88] ++ List.replicate 8 0

def blockFixture (tx : Buf) : Buf :=
  List.ofFn (keccak headerFixture) ++ tx ++ emptyTrie ++
    [0xfd, 0x11, 0x02, 0xf9, 0x02, 0x0e] ++ headerFixture ++
    [0xc0, 0xc0, 0x21, 0x43] ++ List.replicate 34 0 ++ [0x65] ++ List.replicate 31 0

#guard headerFixture.length == 524
#guard (blockFixture emptyTrie).length == 696
#guard ((decode (blockFixture emptyTrie)).bind unpackBlock).map Fields.height == some 7
#guard (decode (blockFixture emptyTrie)).map serialize == some (blockFixture emptyTrie)
#guard ((decode (blockFixture ([0xa1, 0xb2, 0xc3] ++ List.replicate 29 0))).bind unpackBlock).isNone

/-- The mixed entries in eth/nevm_proof_test.go use a 32-byte
ordinary value equal to the first 32 bytes of the typed receipt. -/
def mixedTest : Bool :=
  let id := be 32 0x42
  let tagged := 2 :: id
  let other := tagged.take 32
  let xs := [tagged, other]
  pack xs == ([0x21] ++ tagged ++ [0x20] ++ other) &&
    journal xs == [other, tagged] && (SourceDecision.tagId other).isNone

#guard mixedTest

/-- Local guarded routing test using the header above. The tip and
guard are test inputs only. No canonical chain or execution is claimed. -/
def pairTest : Bool :=
  let parent := be 32 9
  let prefixBytes : Buf := [7, 0, 0, 0, 0, 0, 0, 0] ++ parent
  let tip : Tip := ⟨6, asBlock (1 :: List.replicate 31 0), 9, parent⟩
  match incoming .guarded (prefixBytes ++ blockFixture emptyTrie) with
  | some (some pos, f) =>
    match unpackBlock f with
    | some h =>
      decide (pos = (7, parent) ∧
        branch .guarded tip (some pos) f h = .stage ∧
        branch .guarded { tip with parentSYS := be 32 8 } (some pos) f h = .reject ∧
        branch .validate tip none f h = .validation ∧
        branch .plain ⟨7, asBlock (nevm f), asBlock (sys f), parent⟩ none f h = .retry)
    | none => false
  | _ => false

#guard pairTest
#guard (incoming .guarded (List.replicate 39 0)).isNone
#guard matchesParent (1, be 32 0) []
#guard !(matchesParent (1, be 32 0) (be 32 0))
#guard !(activeAt none 7)
#guard !(activeAt (some 8) 7)
#guard activeAt (some 8) 8

/-!
Scope of the result. This is a specification of byte reads and the
completed-value branch, not a formal semantics of Go, its heap, I/O
exceptions, mutation, diagnostic strings or error provenance. The
field checks can reject a mismatched projection. A successful limited
header projection alone cannot certify Go RLP, consensus, body roots,
receipt execution or a canonical import. See core/block_validator.go
87-120, eth/backend.go 553-579 and core/blockchain.go 1874-1893.
The first guarded pair is rechecked against the applied predecessor
when SyscoinBlock is configured. A local buffer entry alone does not
establish this. An exact retry cannot attest new metadata. Diff and
BTCPrevHash are parsed but have no receipt-pair authentication role.

The pin resolves the Go wire constant, serializer, decoder and consumer.
Physical use still requires the actual build and linked modules, topic
and payload bytes, correct Go header encoding and validation, selected
chain history, buffered and applied predecessor reads, active config,
successful canonical publication, Core packet list and same-generation
storage and execution observations. No C++ sender capture or deployed
binary is inferred. Arbitrary Policy predicates need their external
interpretation. The release and provider still need the actual bound
program, setup, command, tape, runtime, call and response records.
Independent submission requires independent observations of that
sender, including failures. Using one fixture twice supplies none.
No change is made to the population, reservations, protocol or budget.
-/

#print axioms Parser
#print axioms Codec
#print axioms exactRead
#print axioms exact_iff
#print axioms truncated
#print axioms both
#print axioms restrict
#print axioms fixed
#print axioms little
#print axioms little_size
#print axioms leField
#print axioms compact
#print axioms probe
#print axioms probe_wide
#print axioms probe_put
#print axioms count
#print axioms compact_min
#print axioms varBytes
#print axioms many
#print axioms many_iff
#print axioms min_payload
#print axioms maximum
#print axioms vector
#print axioms Added
#print axioms Updated
#print axioms Diff
#print axioms added
#print axioms updated
#print axioms min_var
#print axioms min_added
#print axioms min_updated
#print axioms changes
#print axioms entry
#print axioms entry_put
#print axioms poda_valid
#print axioms legacy_valid
#print axioms receipt_bytes
#print axioms ordinary_bytes
#print axioms wrong_type
#print axioms commitments
#print axioms Frame
#print axioms nevm
#print axioms txRoot
#print axioms receiptRoot
#print axioms data
#print axioms sys
#print axioms entries
#print axioms diff
#print axioms btc
#print axioms envelope
#print axioms normalize
#print axioms serialize
#print axioms layout
#print axioms Valid
#print axioms valid_iff
#print axioms normalize_valid
#print axioms decode
#print axioms decode_iff
#print axioms serialize_read
#print axioms prefix_read
#print axioms trailing
#print axioms cut_frame
#print axioms loose
#print axioms relaxed
#print axioms compare_read
#print axioms reject_element
#print axioms no_legacy
#print axioms ordinary
#print axioms receipts
#print axioms versions
#print axioms proofs
#print axioms journal
#print axioms unpack_exact
#print axioms ordinary_roundtrip
#print axioms strip
#print axioms proof_roundtrip
#print axioms journal_order
#print axioms proof_member
#print axioms proof_position
#print axioms rlpLong
#print axioms rlpString
#print axioms rlpArray
#print axioms rlpItem
#print axioms strings
#print axioms Fields
#print axioms Fields.height
#print axioms Fields.header
#print axioms Fields.block
#print axioms Fields.hash
#print axioms project
#print axioms widthsOK
#print axioms unpackBlock
#print axioms Compared
#print axioms compared_iff
#print axioms mismatch
#print axioms Topic
#print axioms Position
#print axioms position
#print axioms PairFrame
#print axioms guarded
#print axioms guarded_iff
#print axioms short_guard
#print axioms incoming
#print axioms incoming_iff
#print axioms matchesParent
#print axioms parent_iff
#print axioms Tip
#print axioms Branch
#print axioms guardOK
#print axioms positionOK
#print axioms branch
#print axioms stage_fields
#print axioms activeAt
#print axioms predecessorSYS
#print axioms pairedPosition
#print axioms Request
#print axioms Decoded
#print axioms associated
#print axioms inspect
#print axioms inspect_iff
#print axioms Link
#print axioms linked
#print axioms guarded_parent
#print axioms split_exact
#print axioms all_keys
#print axioms bad_branch
#print axioms fetch
#print axioms fetch_iff
#print axioms fromWire
#print axioms fromWire_iff
#print axioms dispatchID
#print axioms dispatch_eq
#print axioms directWire
#print axioms direct_iff
#print axioms wireCall
#print axioms receipt
#print axioms callback_eq
#print axioms check
#print axioms check_iff
#print axioms asBlock
#print axioms asBlock_be
#print axioms wireHeader
#print axioms recovered
#print axioms selected_header
#print axioms attachments
#print axioms vectorStart
#print axioms pack
#print axioms serialized_slot
#print axioms occurrence
#print axioms accepted
#print axioms stored_wire
#print axioms evidence
#print axioms review
#print axioms review_eq
#print axioms audit_eq
#print axioms sample
#print axioms sampleBytes
#print axioms emptyTrie
#print axioms headerFixture
#print axioms blockFixture
#print axioms mixedTest
#print axioms pairTest

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceWire
