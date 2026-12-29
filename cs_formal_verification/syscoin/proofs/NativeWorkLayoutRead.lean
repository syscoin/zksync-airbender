import NativeWorkEmissionRows
import NativeBlakeSetup

/-!
FF09, cf8e626aeffa349aaa7c2ff97892ec0d55da6e22. Read a flat list of
untagged column values against a separate view of a tested layout.
The executable scan uses counters and the unconsumed suffix. It never
builds the list of positions, the denotational walk, or a finite universe.

Inputs are semantic observations, with no change to any wire format.
Rust must supply the actual cap bins and leading Unified count, compiled
descriptors, execute bits and coefficient readers for this key. These
include address-space selection, timestamp offsets, window expansion,
virtual register, and final-read/initial-write boundaries. The comparison
has meaning only if the reference columns come from that computation.
Account for every tested start, even if the work is later discarded.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.LayoutRead
open NativeSampler hiding p
open Positions
open Syscoin.BabyBear6.E39610A6 (L p)
open Syscoin.BabyBear6.E39610A6.Native (liftWord)

variable {α J K : Type} {m n : Nat} {cs : Fin m → Component}

/-- One address-space tag and six coefficients in permutation challenge
order. Supply canonical base-field Montgomery residues at this boundary.
See `cs/src/definitions/constants.rs:15–20,29–36` and the memory query
in `prover/src/gkr/prover/forward_loop/utils.rs:286`. PC uses value lanes.
The common additive challenge is outside the row. -/
structure Cell where
  space : Fin p
  addressLo : Fin p
  addressHi : Fin p
  timeLo : Fin p
  timeHi : Fin p
  valueLo : Fin p
  valueHi : Fin p
  deriving DecidableEq

/-- Read first, write second. No slot, mask, index or proof on either row. -/
abbrev Entry := Cell × Cell

noncomputable def Cell.row (x : Cell) : Memory.Row L :=
  (liftWord x.space.val, fun i => liftWord
    (![x.addressLo,x.addressHi,x.timeLo,x.timeHi,x.valueLo,x.valueHi] i).val)

noncomputable def decode (x : Entry) : Pair := ⟨x.1.row,x.2.row⟩

/-- One descriptor per sequence, never per coset. The RAM count excludes
the last PC or delegation register. -/
structure Shape where
  kind : Kind
  sequence : Nat
  cycles : Nat
  ram : Nat
  sets : Nat
  deriving DecidableEq

/-- The six unrolled machine layouts and standard Unified have three RAM
access sets. For delegations `arity` selects the pinned family count instead.
See `native_spans.py:310–390`, `cs/src/gkr_compiler/family_circuit.rs:229–239`
and `circuit_defs/unrolled_circuits/*/generated/layout.json` at
`memory_layout.ram_access_sets` (local indices 0, 1 and 2). Standard
cycle lengths and set counts come from the native140 verifier constants.
The compression trace lengths are separate. -/
abbrev width (c : Component) := arity c.kind 3

/-- `execution_prover/src/prover/baby_bear/proof_artifacts.rs:116–141`
counts sequences before the search. Use the family-local sequence to
select trailing Unified attachments, as at lines 352–377 and in
`full_statement_verifier/src/unified_circuit_statement.rs:92,143–151`. -/
def plan (caps : CPU.Caps α) (leading : Nat) : List Shape :=
  List.ofFn fun i =>
    let c := inventory caps.bins leading i
    ⟨c.kind,((CPU.indices caps.bins).get i).2,(factors c.kind).1,width c - 1,windows c⟩

/-- Absolute component, cycle and local access-set indices. `word i w x`
selects the expanded set w at absolute word x. The readers need only be
faithful on their respective domains. They can project dense arrays.
In particular, `last` supplies the cycle PC or the delegation register
(`cs/src/gkr_compiler/delegation_circuit.rs:197–212`). Windows are dense
after `cpu_execution_prover/src/jobs/inits_and_teardowns.rs:25–80`.
For `reg` and `pc` see `prover/src/definitions/mod.rs:357–441`.
No physical worker scheduling order is imposed. -/
structure Columns where
  shapes : List Shape
  execute : Nat → Nat → Bool
  ram : Nat → Nat → Nat → Entry
  last : Nat → Nat → Entry
  word : Nat → Nat → Nat → Entry
  reg : Nat → Entry
  pc : Entry

def lane (c : Columns) (i r : Nat) (j : Fin n) : Entry :=
  if j.val < n - 1 then c.ram i r j.val else c.last i r

/-- Check one exact prefix, retaining the suffix for the next block.
Failure is distinct from successful exhaustion. -/
abbrev Reader := List Entry → Option (List Entry)

def one (e : Entry) : Reader
  | [] => none
  | x :: xs => if x = e then some xs else none

def seq (a b : Reader) : Reader := fun xs => (a xs).bind b

/-- A tail-recursive increasing counter. The invariant permits a loop
over the full compiled dimension without allocating `List.finRange`. -/
def loop (f : Fin n → Reader) : (k start : Nat) → start + k = n → Reader
  | 0, _, _, xs => some xs
  | k+1, start, h, xs =>
    match f ⟨start,by omega⟩ xs with
    | none => none
    | some ys => loop f k (start+1) (by omega) ys
termination_by structural k => k

def scan (f : Fin n → Reader) : Reader := loop f n 0 (Nat.zero_add _)

def block (f : Fin n → Entry) : Reader := scan (fun j => one (f j))

/-- Skip an inactive ordinary cycle. Never skip a zero-valued active
coefficient. All ordinary lane groups have a common mask in
`cs/src/gkr_compiler/memory_like_grand_product.rs:744–756`. -/
def ordinaryRead (c : Columns) (i : Nat) (a : Component) : Reader :=
  if width a = 0 then some else
    scan fun r : Fin (factors a.kind).1 =>
      if c.execute i r.val then block (n := width a) (lane c i r.val) else some

def windowRow (c : Columns) (i : Nat) (a : Component) (x : Fin (2^24)) : Reader :=
  block fun w : Fin (windows a) => c.word i w.val x.val

/-- No empty-set loop on an unattached component. Each real set includes
all 2^24 words, including the zero-filled parts of expanded pages. -/
def windowRead (c : Columns) (i : Nat) (a : Component) : Reader :=
  if windows a = 0 then some else
    scan (windowRow c i a)

def stream (cs : Fin m → Component) (c : Columns) : Reader :=
  seq (scan fun i => seq (ordinaryRead c i.val (cs i)) (windowRead c i.val (cs i)))
    (seq (block fun j : Fin 32 => c.reg j.val) (one c.pc))

/-- Exact consumption rejects a short stream, a different value or a
trailing suffix. Equal values still consume separate positions. -/
def check (caps : CPU.Caps α) (leading : Nat) (c : Columns) (xs : List Entry) : Bool :=
  decide (c.shapes = plan caps leading) &&
    match stream (inventory caps.bins leading) c xs with
    | some [] => true
    | _ => false

/-! Specification of suffix consumption. These lists occur only in proofs. -/

private def Consumes (q : Reader) (es : List Entry) : Prop :=
  ∀ xs ys, q xs = some ys ↔ xs = es ++ ys

private theorem one_spec (e : Entry) : Consumes (one e) [e] := by
  intro xs ys
  cases xs with
  | nil => simp [one]
  | cons x xs =>
    by_cases h : x = e <;> simp [one,h]

private theorem seq_spec {a b : Reader} {u v : List Entry}
    (ha : Consumes a u) (hb : Consumes b v) : Consumes (seq a b) (u ++ v) := by
  intro xs ys
  unfold Consumes at ha hb
  simp only [seq,Option.bind_eq_some_iff,ha,hb,List.append_assoc]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact h
  · intro h
    exact ⟨_,h,rfl⟩

private theorem loop_spec (f : Fin n → Reader) (g : Fin n → List Entry)
    (h : ∀ i, Consumes (f i) (g i)) (k start : Nat) (e : start + k = n) :
    Consumes (loop f k start e)
      (Rows.each fun i : Fin k => g ⟨start + i.val,by omega⟩) := by
  induction k generalizing start with
  | zero =>
    intro xs ys
    simp [loop,Rows.each]
  | succ k ih =>
    have step : loop f (k+1) start e =
        seq (f ⟨start,by omega⟩) (loop f k (start+1) (by omega)) := by
      funext xs
      rw [loop,seq]
      cases f ⟨start,by omega⟩ xs <;> rfl
    rw [step,Rows.each,List.ofFn_succ,List.flatten_cons]
    have tail : (fun i : Fin k => g ⟨start + i.succ.val,by omega⟩) =
        (fun i : Fin k => g ⟨start+1 + i.val,by omega⟩) := by
      funext i
      apply congrArg g
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [tail]
    exact seq_spec (h _) (ih (start+1) (by omega))

private theorem scan_spec (f : Fin n → Reader) (g : Fin n → List Entry)
    (h : ∀ i, Consumes (f i) (g i)) : Consumes (scan f) (Rows.each g) := by
  simpa only [scan,Nat.zero_add,Fin.eta] using loop_spec f g h n 0 (Nat.zero_add _)

private theorem block_spec (f : Fin n → Entry) : Consumes (block f) (List.ofFn f) := by
  have single : Rows.each (fun i => [f i]) = List.ofFn f := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Rows.each,List.ofFn_succ,List.flatten_cons,List.ofFn_succ (f := f)]
      exact congrArg (List.cons (f 0)) (ih fun i => f i.succ)
  rw [← single]
  exact scan_spec _ _ fun i => one_spec (f i)

private def cycles (c : Columns) (i : Nat) (a : Component) : List Entry :=
  Rows.each fun r : Fin (factors a.kind).1 =>
    if c.execute i r.val then List.ofFn (lane (n := width a) c i r.val) else []

private def words (c : Columns) (i : Nat) (a : Component) : List Entry :=
  Rows.each fun x : Fin (2^24) =>
    List.ofFn fun w : Fin (windows a) => c.word i w.val x.val

/-- The reference list is used to state exactness, never by `check`. -/
def serialization (cs : Fin m → Component) (c : Columns) : List Entry :=
  (Rows.each fun i => cycles c i.val (cs i) ++ words c i.val (cs i)) ++
    (List.ofFn (fun j : Fin 32 => c.reg j.val) ++ [c.pc])

private theorem ordinary_spec (c : Columns) (i : Nat) (a : Component) :
    Consumes (ordinaryRead c i a) (cycles c i a) := by
  unfold ordinaryRead
  split
  · rename_i h
    have empty (r : Fin (factors a.kind).1) :
        (if c.execute i r.val then List.ofFn (lane (n := width a) c i r.val) else []) =
          [] := by
      split
      · exact List.ofFn_eq_nil_iff.mpr h
      · rfl
    intro xs ys
    simp only [cycles,Rows.each,empty,List.ofFn_const,List.flatten_replicate_nil,
      List.nil_append,Option.some.injEq]
  · apply scan_spec
    intro r
    cases h : c.execute i r.val with
    | false => intro xs ys; simp
    | true => simp only [ite_true]; exact block_spec _

private theorem window_spec (c : Columns) (i : Nat) (a : Component) :
    Consumes (windowRead c i a) (words c i a) := by
  unfold windowRead
  split
  · rename_i h
    have empty (x : Fin (2^24)) :
        (List.ofFn fun w : Fin (windows a) => c.word i w.val x.val) = [] :=
      List.ofFn_eq_nil_iff.mpr h
    intro xs ys
    simp only [words,Rows.each,empty,List.ofFn_const,List.flatten_replicate_nil,
      List.nil_append,Option.some.injEq]
  · unfold windowRow
    exact scan_spec _ _ fun _ => block_spec _

theorem suffix (cs : Fin m → Component) (c : Columns) (xs ys : List Entry) :
    stream cs c xs = some ys ↔ xs = serialization cs c ++ ys := by
  unfold stream serialization
  exact seq_spec (scan_spec _ _ fun i =>
    seq_spec (ordinary_spec c i.val (cs i)) (window_spec c i.val (cs i)))
    (seq_spec (block_spec _) (one_spec _)) xs ys

theorem check_iff (caps : CPU.Caps α) (leading : Nat) (c : Columns) (xs : List Entry) :
    check caps leading c xs = true ↔ c.shapes = plan caps leading ∧
      xs = serialization (inventory caps.bins leading) c := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  have done := suffix (inventory caps.bins leading) c xs []
  rw [List.append_nil] at done
  rw [← done]
  cases stream (inventory caps.bins leading) c xs with
  | none => simp
  | some ys => cases ys <;> simp

/-- A header counted from the checked descriptors has exactly the cap
count used at the search site, even with repeated cap values. -/
theorem checked_count (caps : CPU.Caps α) (leading : Nat) (c : Columns)
    {xs : List Entry} (ok : check caps leading c xs = true) :
    caps.count = c.shapes.length := by
  rw [((check_iff _ _ _ _).mp ok).1,plan,List.length_ofFn,CPU.cap_count]

/-- Compile the independent columns to the existing semantic table.
This definition is used only in the proof. No semantic row equality
test, occurrence tags or list of active cycles is an input. -/
noncomputable def table (cs : Fin m → Component) (c : Columns) : Table cs where
  machineRAM _ := 3
  cycle i r := ⟨c.execute i.val r.val,
    fun j => decode (c.ram i.val r.val j.val), fun _ => decode (c.last i.val r.val)⟩
  word i w x := decode (c.word i.val w.val x.val)
  reg j := decode (c.reg j.val)
  pc := decode c.pc

private theorem map_each (f : Fin n → List Entry) :
    (Rows.each f).map decode = Rows.each (fun i => (f i).map decode) := by
  rw [Rows.each,List.map_flatten,List.map_ofFn]
  rfl

private theorem lane_eq (cs : Fin m → Component) (c : Columns) (i : Fin m)
    (r : Fin (factors (cs i).kind).1) :
    (List.ofFn (lane (n := width (cs i)) c i.val r.val)).map decode =
      Rows.lanes ((table cs c).cycle i r) := by
  rw [List.map_ofFn,Rows.lanes_order]
  apply congrArg List.ofFn
  funext j
  change decode (lane (n := width (cs i)) c i.val r.val j) =
    ((table cs c).cycle i r).atLane j
  unfold lane Cycle.atLane
  dsimp only [table,width] at j ⊢
  by_cases h : j.val < arity (cs i).kind 3 - 1
  · erw [ite_eq_left h,dite_eq_left h]
  · erw [ite_eq_right h,dite_eq_right h]

private theorem component_eq (cs : Fin m → Component) (c : Columns) (i : Fin m) :
    (cycles c i.val (cs i) ++ words c i.val (cs i)).map decode =
      Rows.component (table cs c) i := by
  rw [List.map_append,Rows.component,cycles,words,map_each,map_each,Rows.dense]
  refine congrArg₂ (fun u v : List Pair => u ++ v) ?_ ?_
  · apply congrArg Rows.each
    funext r
    dsimp only
    change _ = if c.execute i.val r.val then Rows.lanes ((table cs c).cycle i r) else []
    cases h : c.execute i.val r.val with
    | true => exact lane_eq cs c i r
    | false => rfl
  · apply congrArg Rows.each
    funext x
    rw [List.map_ofFn,Rows.set_order,← List.ofFn_eq_map]
    rfl

theorem serialization_eq (cs : Fin m → Component) (c : Columns) :
    (serialization cs c).map decode = Rows.walk (table cs c) := by
  rw [serialization,Rows.walk,List.map_append,map_each,List.map_append,List.map_ofFn,
    List.map_cons,List.map_nil]
  refine congrArg₂ (fun u v : List Pair => u ++ v) ?_ rfl
  exact congrArg Rows.each (funext (component_eq cs c))

theorem indexed (caps : CPU.Caps α) (leading : Nat) (c : Columns)
    {xs : List Entry} (ok : check caps leading c xs = true) :
    let d := table (inventory caps.bins leading) c
    Rows.Indexed d (xs.map decode) (Rows.tags d) := by
  rw [((check_iff _ _ _ _).mp ok).2,serialization_eq]
  exact Rows.indexed_walk _

/-- Constructive version for an isolated launch. The size condition here
serves only to construct the ambient trace. A 54-component reservation
is more than sufficient. -/
theorem collected (caps : CPU.Caps α) (leading : Nat) (c : Columns)
    {xs : List Entry} (ok : check caps leading c xs = true)
    (small : caps.count ≤ 2^13 + 8) :
    let d := table (inventory caps.bins leading) c
    Rows.collect (xs.map decode) =
      some (Rows.trace d (by rw [← CPU.cap_count]; exact small)) := by
  rw [((check_iff _ _ _ _).mp ok).2,serialization_eq]
  exact Rows.collect_walk _ _

/-! To consume a pre-existing CPU scenario, compare the flat candidate
stream with its two independently recorded raw sides as well. This keeps
the link to the key separate from layout validation. -/

structure Sides where
  reads : List Cell
  writes : List Cell

def aligned : List Entry → List Cell → List Cell → Bool
  | [], [], [] => true
  | (r,w) :: xs, a :: rs, b :: ws =>
      if r = a ∧ w = b then aligned xs rs ws else false
  | _, _, _ => false

theorem aligned_iff (xs : List Entry) (rs ws : List Cell) :
    aligned xs rs ws = true ↔ rs = xs.map Prod.fst ∧ ws = xs.map Prod.snd := by
  induction xs generalizing rs ws with
  | nil => cases rs <;> cases ws <;> simp [aligned]
  | cons x xs ih =>
    obtain ⟨r,w⟩ := x
    cases rs <;> cases ws <;> simp [aligned,ih]
    grind

/-- Check the two raw sides in lockstep, including exact exhaustion.
Reject over-cap streams before constructing any semantic trace. -/
def audit (caps : CPU.Caps α) (leading : Nat) (c : Columns)
    (xs : List Entry) (sides : Sides) : Bool :=
  check caps leading c xs && aligned xs sides.reads sides.writes &&
    decide (xs.length ≤ Memory.cap)

def Sides.Fits (s : Sides) : Prop :=
  s.reads.length ≤ Memory.cap ∧ s.writes.length ≤ Memory.cap

noncomputable def Sides.trace (s : Sides) (h : s.Fits) : Memory.Trace :=
  ⟨s.reads.map Cell.row,s.writes.map Cell.row,
    by rw [Multiset.coe_card,List.length_map]; exact h.1,
    by rw [Multiset.coe_card,List.length_map]; exact h.2⟩

variable {caps : CPU.Caps α} {leading : Nat} {c : Columns} {xs : List Entry} {sides : Sides}

private theorem audited (ok : audit caps leading c xs sides = true) :
    (check caps leading c xs = true ∧
      (sides.reads = xs.map Prod.fst ∧ sides.writes = xs.map Prod.snd)) ∧
      xs.length ≤ Memory.cap := by
  simpa only [audit,Bool.and_eq_true,aligned_iff,decide_eq_true_eq] using ok

theorem fits (ok : audit caps leading c xs sides = true) : sides.Fits := by
  obtain ⟨⟨_,r,w⟩,h⟩ := audited ok
  rw [Sides.Fits,r,w,List.length_map,List.length_map]
  exact ⟨h,h⟩

/-- For the flat input alone one can build its sides directly. The
successful positional check and component budget imply the cap test. -/
theorem audit_of_check (ok : check caps leading c xs = true)
    (small : caps.count ≤ 2^13 + 8) :
    audit caps leading c xs ⟨xs.map Prod.fst,xs.map Prod.snd⟩ = true := by
  have source := collected caps leading c ok small
  unfold Rows.collect at source
  split at source
  · rename_i h
    rw [List.length_map] at h
    rw [audit,Bool.and_eq_true,Bool.and_eq_true,aligned_iff,decide_eq_true_eq]
    exact ⟨⟨ok,rfl,rfl⟩,h⟩
  · contradiction

/-- Both inputs to `Rows.memory_bound` follow from one successful audit.
In particular the extractor supplies no occurrence labels, completeness
or uniqueness proof, multiset comparison, or cardinality bound. -/
theorem evidence (ok : audit caps leading c xs sides = true) :
    let d := table (inventory caps.bins leading) c
    Rows.Indexed d (xs.map decode) (Rows.tags d) ∧
      Rows.collect (xs.map decode) = some (sides.trace (fits ok)) := by
  obtain ⟨⟨good,r,w⟩,size⟩ := audited ok
  refine ⟨indexed _ _ _ good,?_⟩
  have bound : (xs.map decode).length ≤ Memory.cap := by rwa [List.length_map]
  rw [Rows.collect,dite_eq_left bound]
  congr 1
  cases sides with
  | mk rs ws =>
    dsimp only at r w
    subst rs ws
    simp only [Sides.trace,List.map_map]
    rfl

/-- The semantic source at a key must come from that key's raw side
record. The key also selects the test action. This obligation applies
equally to probes, rechecks and singleton verifications. -/
theorem memory_bound (s : Blocks.Concrete.Scenario J K) {hdr : CPU.Bridge.Header J}
    (slot : hdr.slot = .memory) (i : Nat) (count : caps.count = hdr.components)
    (ok : audit caps leading c xs sides = true)
    (keyed : s.trace (hdr.key i) = sides.trace (fits ok))
    (action : s.test (hdr.key i) = NativeMemoryTrials.action (s.trace (hdr.key i))) :
    hdr.bound s i := by
  obtain ⟨positions,source⟩ := evidence ok
  exact Rows.memory_bound s slot i caps leading count _ positions
    (source.trans (congrArg some keyed.symm)) action

/-- Each candidate can have its own execution mask and values. Use only
the prefix, without any test-result filter or successful return premise. -/
theorem launch_geometry (tr : J → Memory.Trace) (l : CPU.Launch J)
    (caps : CPU.Caps α) (leading : Nat) (count : caps.count = l.components)
    (issued : ∀ i ∈ NativeWorkSchedule.candidates l.job.prefixes,
      ∃ (cols : Columns) (flat : List Entry) (raw : Sides)
        (ok : audit caps leading cols flat raw = true),
        tr (l.job.key i) = raw.trace (fits ok)) :
    ∀ j ∈ l.job.keys, Geometry (tr j) l.components := by
  apply Rows.launch_collected tr l caps leading count
  intro i hi
  obtain ⟨cols,flat,raw,ok,keyed⟩ := issued i hi
  obtain ⟨positions,source⟩ := evidence ok
  exact ⟨_,_,_,positions,source.trans (congrArg some keyed.symm)⟩

namespace Regression
open RetainedEpilogue.Unified.Delegation (kind permutationTerms setup_source)

/-- The existing setup extract checks the first delegation entry in
`circuit_defs/setups/generated/delegation_parameters_ethproofs_soundcalc.rs`.
The compiler multiplies the trace length by RAM count plus one in
`circuit_defs/setups/src/circuits/mod.rs:174–179`. -/
theorem blake_width :
    kind = 1991 ∧ permutationTerms =
      width ⟨.blake2_with_extended_control,false⟩ *
        (factors .blake2_with_extended_control).1 :=
  ⟨setup_source.1,setup_source.2.1⟩

/-- Two cosets of one delegation sequence. The labels and rows below
are synthetic. The family uses the standard native140 dimensions.
Only the first and last cycles execute. -/
def fixture : CPU.Caps Unit :=
  ⟨[],[],[(.blake2_with_extended_control,[[(),()]])]⟩

private def residue (x : Nat) : Fin p :=
  ⟨(x * 268435454) % 2013265921,Nat.mod_lt _ (by decide)⟩

private def cell (space address stamp value : Nat) : Cell :=
  ⟨residue space,residue address,residue 0,residue stamp,residue 0,
    residue value,residue 0⟩

private def access (j : Nat) : Entry :=
  (cell 1 (j / 2) 0 0,cell 1 (j / 2) 1 7)

private def port (t : Nat) : Entry := (cell 0 1991 t 0,cell 0 1991 0 0)
private def boundary (r : Nat) : Entry := (cell 0 r 0 0,cell 0 r 0 0)
private def counter : Entry := (cell 2 0 2 16,cell 2 0 0 0)

def columns : Columns where
  shapes := [⟨.blake2_with_extended_control,0,1048576,43,0⟩]
  execute _ r := r == 0 || r == 1048575
  ram _ _ j := access j
  last _ r := port (if r = 0 then 1 else 2)
  word _ _ _ := counter
  reg := boundary
  pc := counter

def flat : List Entry :=
  let ram := (List.range 43).map access
  (ram ++ [port 1]) ++ (ram ++ [port 2]) ++ (List.range 32).map boundary ++ [counter]

def captured : Sides := ⟨flat.map Prod.fst,flat.map Prod.snd⟩

#guard audit fixture 0 columns flat captured

private theorem edges (k : Nat) (f : Fin (k+2) → List Entry)
    (middle : ∀ i : Fin k, f i.castSucc.succ = []) :
    Rows.each f = f 0 ++ f (Fin.last (k+1)) := by
  have e : (fun i : Fin k => f i.castSucc.succ) = (fun _ => []) := funext middle
  rw [Rows.each,List.ofFn_succ,List.flatten_cons,
    List.ofFn_succ' (fun i : Fin (k+1) => f i.succ),List.concat_eq_append,e,
    List.ofFn_const,List.flatten_append,List.flatten_replicate_nil,List.nil_append,
    List.flatten_singleton]
  rfl

private def active (i : Fin (1048574+2)) : List Entry :=
  if columns.execute 0 i.val then List.ofFn (lane (n := 44) columns 0 i.val) else []

private theorem cycles_eq :
    cycles columns 0 ⟨.blake2_with_extended_control,false⟩ =
      ((List.range 43).map access ++ [port 1]) ++
      ((List.range 43).map access ++ [port 2]) := by
  change Rows.each active = _
  have mid (i : Fin 1048574) : active i.castSucc.succ = [] := by
    have ne : i.val ≠ 1048574 := by omega
    simp [active,columns,ne]
  rw [edges 1048574 active mid]
  rfl

private theorem serialized : serialization (inventory fixture.bins 0) columns = flat := by
  let a : Component := ⟨.blake2_with_extended_control,false⟩
  have empty : words columns 0 a = [] := by
    have e (x : Fin (2^24)) :
        (List.ofFn fun w : Fin (windows a) => columns.word 0 w.val x.val) = [] := by
      exact List.ofFn_eq_nil_iff.mpr rfl
    rw [words,Rows.each]
    simp only [e,List.ofFn_const,List.flatten_replicate_nil]
  have single (f : Fin 1 → List Entry) : Rows.each f = f 0 := by
    rw [Rows.each,List.ofFn_succ,List.ofFn_zero,List.flatten_singleton]
  have localEq : inventory fixture.bins 0 = (fun _ : Fin 1 => a) := by
    funext i
    have eq : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
    rw [eq]
    rfl
  unfold serialization
  erw [localEq,single]
  change (cycles columns 0 a ++ words columns 0 a) ++
    (List.ofFn (fun j : Fin 32 => columns.reg j.val) ++ [columns.pc]) = flat
  rw [empty,List.append_nil (cycles columns 0 a)]
  unfold a
  rw [cycles_eq]
  rfl

/-- Genuine compiled count, synthetic raw values with repeated entries.
The proof uses a symbolic middle interval of inactive cycles. The guard
above also executes the whole counter loop. -/
theorem accepted : audit fixture 0 columns flat captured = true ∧ flat.length = 121 := by
  rw [audit,Bool.and_eq_true,Bool.and_eq_true,check_iff,aligned_iff,serialized]
  exact ⟨⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,by decide +kernel⟩,by decide +kernel⟩

/-- Reject omission, trailing duplication and a same-length substitution.
The first two accesses deliberately have equal values. -/
theorem controls :
    check fixture 0 columns (flat.drop 1) = false ∧
    check fixture 0 columns (flat ++ [counter]) = false ∧
    check fixture 0 columns (port 1 :: flat.drop 1) = false ∧
    aligned flat captured.reads (captured.writes.drop 1) = false := by
  have reject (xs : List Entry) (bad : xs ≠ flat) : check fixture 0 columns xs = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [check_iff,serialized] at h
    exact bad h.2
  refine ⟨reject _ ?_,reject _ ?_,reject _ ?_,?_⟩
  · intro e
    have h := congrArg List.length e
    rw [List.length_drop,accepted.2] at h
    contradiction
  · intro e
    have h := congrArg List.length e
    rw [List.length_append,List.length_singleton] at h
    exact Nat.succ_ne_self _ h
  · intro e
    have h := congrArg List.head? e
    exact (by decide +kernel : (port 1 :: flat.drop 1).head? ≠ flat.head?) h
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [aligned_iff] at h
    have sizes := congrArg List.length h.2
    simp only [captured,List.length_drop,List.length_map,accepted.2] at sizes
    contradiction

private def combined : CPU.Caps Unit :=
  ⟨[(.unified_reduced_machine,[[()],[()]])],[[()]],[]⟩

private def inlineCols : Columns :=
  { columns with word := fun _ w x => port (2*x + w) }

/-- Standalone, leading dummy, trailing attachment. Swapping the two
sets at the second word fails even though the first pair is correct. -/
theorem attachments :
    plan combined 1 =
      [⟨.inits_and_teardowns,0,16777216,0,8⟩,
       ⟨.unified_reduced_machine,0,16777216,3,0⟩,
       ⟨.unified_reduced_machine,1,16777216,3,2⟩] ∧
    windowRead inlineCols 1 ⟨.unified_reduced_machine,false⟩ [counter] = some [counter] ∧
    (let row := windowRow inlineCols 2 ⟨.unified_reduced_machine,true⟩
     seq (row 0) (row 1) [port 0,port 1,port 2,port 3,counter] = some [counter] ∧
     seq (row 0) (row 1) [port 0,port 1,port 3,port 2,counter] = none) := by
  decide +kernel

-- Exercise the executable path separately from the proof of exactness.
#guard !check fixture 0 { columns with shapes :=
  [⟨.blake2_with_extended_control,0,1048576,42,0⟩] } flat
#guard !check fixture 0 { columns with execute := fun _ r => r == 0 } flat
#guard !check fixture 0 columns (port 1 :: flat.drop 1)
#guard !audit fixture 0 columns flat { captured with writes := captured.writes.drop 1 }

end Regression

#print axioms suffix
#print axioms check_iff
#print axioms checked_count
#print axioms serialization_eq
#print axioms indexed
#print axioms collected
#print axioms aligned_iff
#print axioms fits
#print axioms audit_of_check
#print axioms evidence
#print axioms memory_bound
#print axioms launch_geometry
#print axioms Regression.blake_width
#print axioms Regression.accepted
#print axioms Regression.controls
#print axioms Regression.attachments
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.LayoutRead
