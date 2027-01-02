import NativeWorkExecutionBridge

/-!
FF09, c194d3881d6ac221a2fbd18af0337508defb591e. Ordered factor traversal
for one tested memory start. The walk reads the primitive fields of
`Emission.Table`. A second traversal tags the positions and proves exact
coverage before any projection to values. Order here is a canonical
serialization of the layout. Parallel workers need not run in this order.

The raw input obligation remains. Recover the caps, leading Unified count,
compiled widths, execute bits, RAM and last leaves, dense window columns
and boundaries for the actual tested computation, including discarded
starts. Relate them to the charged key and action. This module does not
extract those inputs from Rust, a counter log or a receipt.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.Rows
open Finset NativeSampler Positions

variable {α β : Type} {n m : Nat} {cs : Fin m → Component}

/-- `execution_prover/src/prover/baby_bear/proof_artifacts.rs:116–141`
counts standalone sequences, machine families and delegations once across
cosets. Use this inventory order, with each family's local sequence number.
Lines 352–377 select the leading dummy Unified sequences by that number.
See `execution_prover/src/workers/simulation.rs:162–202,485–508` and
`full_statement_verifier/src/unified_circuit_statement.rs:92,143–151`. -/
theorem inventory_order (caps : CPU.Caps α) (leading : Nat) :
    List.ofFn (inventory caps.bins leading) =
      (CPU.indices caps.bins).map (fun slot =>
        (⟨slot.1, match slot.1 with
          | .unified_reduced_machine => decide (leading ≤ slot.2)
          | _ => false⟩ : Component)) ∧
    (List.ofFn (inventory caps.bins leading)).length = caps.count := by
  constructor
  · conv => rhs; arg 2; rw [← List.ofFn_get (CPU.indices caps.bins)]
    rw [List.map_ofFn]
    rfl
  · rw [List.length_ofFn,CPU.cap_count]

/-- Concatenate the blocks in ascending local index order, preserving repeats. -/
def each (f : Fin n → List α) : List α := (List.ofFn f).flatten

/-- `cs/src/gkr_compiler/memory_like_grand_product.rs:215–221,358–361,477–559`.
Consume RAM two at a time. The PC or virtual register joins the odd RAM
remainder, or forms a singleton after the last complete pair. -/
def groups (last : α) : List α → List (List α)
  | [] => [[last]]
  | [x] => [[x,last]]
  | x :: y :: xs => [x,y] :: groups last xs

private theorem flatten_groups (last : α) :
    ∀ xs : List α, (groups last xs).flatten = xs ++ [last]
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by
    rw [groups,List.flatten_cons,flatten_groups last xs]
    rfl

/-- The standalone circuit has no ordinary leaf, even on a true mask. -/
def lanes (c : Cycle n) : List Pair :=
  if h : 0 < n then (groups (c.last h) (List.ofFn c.ram)).flatten else []

theorem lanes_order (c : Cycle n) : lanes c = List.ofFn c.atLane := by
  cases n with
  | zero => rw [lanes,dite_eq_right (Nat.lt_irrefl 0),List.ofFn_zero]
  | succ k =>
    have ram : (fun i : Fin k => c.atLane i.castSucc) = c.ram := by
      funext i
      simp [Cycle.atLane,i.isLt]
    have last : c.atLane (Fin.last k) = c.last (Nat.succ_pos k) := by
      simp [Cycle.atLane]
    rw [lanes,dite_eq_left (Nat.succ_pos k),flatten_groups,List.ofFn_succ' c.atLane,
      List.concat_eq_append,ram,last]

/-- Like the complete-pair slice of `as_chunks::<2>()` in
`cs/src/gkr_compiler/inits_and_teardowns.rs:72–80` and
`inits_and_teardowns_inline.rs:85–94`. A leftover set would be skipped. -/
def setPairs : List α → List (α × α)
  | x :: y :: xs => (x,y) :: setPairs xs
  | _ => []

def setOrder (c : Component) : List (Fin (windows c)) :=
  (setPairs (List.finRange (windows c))).flatMap fun p => [p.1,p.2]

/-- The only three shapes have zero, two or eight sets. In particular the
complete pairs lose no attached window. -/
theorem set_order (c : Component) : setOrder c = List.finRange (windows c) := by
  obtain ⟨k,b⟩ := c
  cases k <;> cases b <;> decide +kernel

/-- At absolute row `x`, visit the two sets of each pair left to right.
`cpu_execution_prover/src/jobs/inits_and_teardowns.rs:25–80` expands to
dense set columns, including zero words. See the two evaluations at the
same row in `prover/src/gkr/prover/forward_loop/inits_and_teardowns.rs:51–118`.
The standard dimensions are checked in
`cs_formal_verification/syscoin/native_spans.py:310–390`. -/
def dense (c : Component) (f : Fin (windows c) → Fin (2^24) → α) : List α :=
  each fun x => (setOrder c).map fun w => f w x

variable (d : Table cs)

/-- Machine RAM and PC follow `cs/src/gkr_compiler/family_circuit.rs:229–239,531–552`.
The delegation uses the compiled access sets and virtual register in
`delegation_circuit.rs:156–169,197–212`. Apply the common ordinary mask
(`memory_like_grand_product.rs:744–756`) before appending any independent
window factors. The row counts and widths come from `factors` and `arity`.
For absolute row masks and enumerated access sets see the two files under
`prover/src/gkr/witness_gen/`, `family_circuits/memory.rs:203–208,341–346`
and `delegation_circuits/memory.rs:91–95,158–164`. -/
def component (i : Fin m) : List Pair :=
  (each fun r =>
    let c := d.cycle i r
    if c.execute then lanes c else []) ++ dense (cs i) (d.word i)

/-- `prover/src/definitions/mod.rs:357–441` visits the 32 registers and
then PC on each side. Boundary reads are final and writes are initial. -/
def walk : List Pair :=
  each (component d) ++ (List.ofFn d.reg ++ [d.pc])

/-- Position tags in walk order. The row proof is attached only in the
true branch. The word traversal is row-major, whereas `Occurrence` stores
the set index first. -/
def tags : List d.Occurrence :=
  (each fun i =>
    (each fun r =>
      if h : (d.cycle i r).execute = true then
        List.ofFn fun j => (Sum.inl (.inl ⟨i,⟨r,h⟩,j⟩) : d.Occurrence)
      else []) ++
    dense (cs i) (fun w x => .inl (.inr ⟨i,w,x⟩))) ++
  (List.ofFn (fun r => .inr (.inl r)) ++ [.inr (.inr ())])

private theorem map_each (g : α → β) (f : Fin n → List α) :
    (each f).map g = each (fun i => (f i).map g) := by
  rw [each,List.map_flatten,List.map_ofFn]
  rfl

private theorem map_dense (g : α → β) (c : Component)
    (f : Fin (windows c) → Fin (2^24) → α) :
    (dense c f).map g = dense c (fun w x => g (f w x)) := by
  simp only [dense,map_each,List.map_map,Function.comp_def]

theorem walk_tags : walk d = (tags d).map d.leaf := by
  simp only [walk,tags,List.map_append,map_each,List.map_ofFn,List.map_cons,
    List.map_nil,Function.comp_def,map_dense,Table.leaf]
  congr 1
  apply congrArg each
  funext i
  unfold component
  congr 1
  apply congrArg each
  funext r
  dsimp only
  by_cases h : (d.cycle i r).execute = true
  · rw [ite_eq_left h,dite_eq_left h,List.map_ofFn,lanes_order]
    rfl
  · rw [ite_eq_right h,dite_eq_right h,List.map_nil]

private theorem bag_flatten (xs : List (List α)) :
    (↑xs.flatten : Multiset α) = (xs.map fun l : List α => (↑l : Multiset α)).sum := by
  induction xs with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatten_cons,← Multiset.coe_add,ih,List.map_cons,List.sum_cons]

private theorem bag_each (f : Fin n → List α) :
    (↑(each f) : Multiset α) = ∑ i, (↑(f i) : Multiset α) := by
  rw [each,bag_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem bag_ofFn (f : Fin n → α) :
    (↑(List.ofFn f) : Multiset α) = ∑ i, ({f i} : Multiset α) := by
  rw [← Multiset.sum_map_singleton (↑(List.ofFn f) : Multiset α),
    Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem bag_dense (c : Component) (f : Fin (windows c) → Fin (2^24) → α) :
    (↑(dense c f) : Multiset α) = ∑ w, ∑ x, ({f w x} : Multiset α) := by
  simp only [dense,bag_each,set_order,← List.ofFn_eq_map,bag_ofFn]
  exact sum_comm

private theorem bag_active {k : Nat} (p : Fin n → Prop) [DecidablePred p]
    (f : Subtype p → Fin k → α) :
    (∑ i, (↑(if h : p i then List.ofFn (f ⟨i,h⟩) else []) : Multiset α)) =
      ∑ r : Subtype p, ∑ j, ({f r j} : Multiset α) := by
  let g (i : Fin n) := if h : p i then List.ofFn (f ⟨i,h⟩) else []
  have split := Fintype.sum_subtype_add_sum_subtype p (fun i => (↑(g i) : Multiset α))
  rw [← split]
  have zero : (∑ r : {i // ¬ p i}, (↑(g r.val) : Multiset α)) = 0 := by
    apply sum_eq_zero
    intro r _
    unfold g
    rw [dite_eq_right r.property,Multiset.coe_nil]
  rw [zero,add_zero]
  apply sum_congr rfl
  intro r _
  unfold g
  rw [dite_eq_left r.property,bag_ofFn]

/-- The reindexing is on positions. Separate the interleaved component
blocks, restrict the execution loop to its active subtype and transpose
the two window coordinates. No row equality or distinctness is used. -/
theorem tags_exact :
    (↑(tags d) : Multiset d.Occurrence) = (univ : Finset d.Occurrence).val := by
  rw [← sum_multiset_singleton]
  unfold tags Table.Occurrence
  simp only [← Multiset.coe_add,bag_each,bag_dense,bag_ofFn,Multiset.coe_singleton,
    sum_add_distrib,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    Fintype.sum_unique]
  congr 2
  apply sum_congr rfl
  intro i _
  exact bag_active (fun r => (d.cycle i r).execute = true)
    (fun r j => (Sum.inl (.inl ⟨i,r,j⟩) : d.Occurrence))

/-- This holds even if two components, RAM lanes, padding words or
boundary entries carry exactly the same pair. -/
theorem projection (pick : Pair → α) :
    (↑((walk d).map pick) : Multiset α) = d.side pick := by
  rw [walk_tags,List.map_map,← Multiset.map_coe,tags_exact]
  rfl

theorem projections :
    (↑((walk d).map Pair.read) : Multiset _) = d.side Pair.read ∧
    (↑((walk d).map Pair.write) : Multiset _) = d.side Pair.write :=
  ⟨projection d Pair.read,projection d Pair.write⟩

theorem multiplicity [DecidableEq α] (pick : Pair → α) (x : α) :
    (↑((walk d).map pick) : Multiset α).count x =
      ((univ : Finset d.Occurrence).filter fun o => x = pick (d.leaf o)).card := by
  rw [projection,d.multiplicity]

theorem walk_length :
    (walk d).length =
      (∑ i, (Fintype.card (d.Active i) * arity (cs i).kind (d.machineRAM i) +
        windows (cs i) * 2^24)) + 33 := by
  rw [← d.side_card Pair.read,← projection,Multiset.coe_card,List.length_map]

/-- Construct both fields from the same sequential list. Only the proof
that the resulting trace fits the ambient `Memory.cap` uses the size
condition of the existing `Table.trace` constructor. -/
def trace (small : m ≤ 2^13 + 8) : Memory.Trace :=
  ⟨(walk d).map Pair.read,(walk d).map Pair.write,
    by rw [projection]; exact (d.trace small).r,
    by rw [projection]; exact (d.trace small).w⟩

theorem decodes (small : m ≤ 2^13 + 8) : d.Decodes (trace d small) :=
  projections d

variable {J K : Type}

/-- Supply tables only for keys issued by this launch. Rechecks retain
their keys. The prefixes can end at failure or abandonment, with no
winner, publication, or completed receipt. -/
theorem launch_geometry (l : CPU.Launch J) (caps : CPU.Caps α) (leading : Nat)
    (count : caps.count = l.components) (small : l.components ≤ 2^13 + 8)
    (tables : ∀ j ∈ l.job.keys, Table (inventory caps.bins leading)) :
    ∀ j (hj : j ∈ l.job.keys),
      Geometry (trace (tables j hj) (by rw [← CPU.cap_count,count]; exact small))
        l.components := by
  intro j hj
  exact Emission.geometry caps leading (tables j hj) count (decodes _ _)

/-! An optional interface for a separately recorded stream, for example
a concatenation of worker chunks. The producer can report occurrences in
another order. The following tests of coverage concern only the tags.
The canonical walk provides their proofs unconditionally. -/

structure Indexed (xs : List Pair) (os : List d.Occurrence) : Prop where
  once : os.Nodup
  covers : ∀ o, o ∈ os
  values : List.Forall₂ (fun p o => p = d.leaf o) xs os

theorem indexed_walk : Indexed d (walk d) (tags d) := by
  constructor
  · rw [← Multiset.coe_nodup,tags_exact]
    exact Finset.nodup _
  · intro o
    rw [← Multiset.mem_coe,tags_exact,Finset.mem_val]
    exact mem_univ o
  · rw [← List.forall₂_map_right_iff (R := Eq) (f := d.leaf),List.forall₂_eq_eq_eq]
    exact walk_tags d

theorem reindex {xs : List Pair} {os : List d.Occurrence} (h : Indexed d xs os) :
    xs.Perm (walk d) := by
  have ref := indexed_walk d
  have order : os.Perm (tags d) :=
    (List.perm_ext_iff_of_nodup h.once ref.once).mpr fun o =>
      iff_of_true (h.covers o) (ref.covers o)
  have values := h.values
  rw [← List.forall₂_map_right_iff (R := Eq) (f := d.leaf),List.forall₂_eq_eq_eq] at values
  rw [values,walk_tags]
  exact order.map d.leaf

/-- Ingest a raw stream independently of a table. Return no trace on
overflow. In particular this does not silently truncate the last run. -/
def collect (xs : List Pair) : Option Memory.Trace :=
  if h : xs.length ≤ Memory.cap then
    some ⟨xs.map Pair.read,xs.map Pair.write,
      by rw [Multiset.coe_card,List.length_map]; exact h,
      by rw [Multiset.coe_card,List.length_map]; exact h⟩
  else none

theorem collect_walk (small : m ≤ 2^13 + 8) :
    collect (walk d) = some (trace d small) := by
  have fits : (walk d).length ≤ Memory.cap := by
    have h := (d.trace small).r
    change (d.side Pair.read).card ≤ Memory.cap at h
    rwa [← projection,Multiset.coe_card,List.length_map] at h
  rw [collect,dite_eq_left fits]
  rfl

/-- For an existing trace, require its raw stream and the indexing evidence
for that stream. Obtain both projections from the same occurrences. -/
theorem decodes_collected {xs : List Pair} {os : List d.Occurrence} {t : Memory.Trace}
    (h : Indexed d xs os) (source : collect xs = some t) : d.Decodes t := by
  have perm := reindex d h
  unfold collect at source
  split at source
  · cases Option.some.inj source
    exact ⟨(Multiset.coe_eq_coe.mpr (perm.map Pair.read)).trans (projection d Pair.read),
      (Multiset.coe_eq_coe.mpr (perm.map Pair.write)).trans (projection d Pair.write)⟩
  · contradiction

/-- External trace version. Extract at issued candidates only. The existing
launch lemma carries the result through all recorded rechecks, including
when the launch has no successful worker. -/
theorem launch_collected (tr : J → Memory.Trace) (l : CPU.Launch J)
    (caps : CPU.Caps α) (leading : Nat) (count : caps.count = l.components)
    (issued : ∀ i ∈ NativeWorkSchedule.candidates l.job.prefixes,
      ∃ (table : Table (inventory caps.bins leading)) (xs : List Pair)
        (os : List table.Occurrence),
        Indexed table xs os ∧ collect xs = some (tr (l.job.key i))) :
    ∀ j ∈ l.job.keys, Geometry (tr j) l.components := by
  apply Emission.launch_geometry tr l caps leading count
  intro i hi
  obtain ⟨table,xs,os,h,source⟩ := issued i hi
  exact ⟨table,decodes_collected table h source⟩

/-- Use the original scenario and action at this key. The input stream
must be the one that produced its trace. Neither this bridge nor the
walk needs an outcome, an accepted receipt or a separate row bound. -/
theorem memory_bound (s : Blocks.Concrete.Scenario J K) {hdr : CPU.Bridge.Header J}
    (slot : hdr.slot = .memory) (i : Nat) (caps : CPU.Caps α) (leading : Nat)
    (count : caps.count = hdr.components) (table : Table (inventory caps.bins leading))
    {xs : List Pair} {os : List table.Occurrence} (h : Indexed table xs os)
    (source : collect xs = some (s.trace (hdr.key i)))
    (action : s.test (hdr.key i) = NativeMemoryTrials.action (s.trace (hdr.key i))) :
    hdr.bound s i :=
  CPU.Bridge.Header.memory_bound s slot i caps leading count table
    (decodes_collected table h source) action

#print axioms inventory_order
#print axioms lanes_order
#print axioms set_order
#print axioms walk_tags
#print axioms tags_exact
#print axioms projection
#print axioms projections
#print axioms multiplicity
#print axioms walk_length
#print axioms decodes
#print axioms launch_geometry
#print axioms indexed_walk
#print axioms reindex
#print axioms collect_walk
#print axioms decodes_collected
#print axioms launch_collected
#print axioms memory_bound
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.Rows
end
