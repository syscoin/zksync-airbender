import NativeWorkDispatch
import NativeWorkLayers

/-!
FF09 memory factors for one tested launch. Use the sequence enumeration of
`CPU.Caps` before proof dispatch. A component index is an occurrence, even
if the kind, cap bytes or emitted rows repeat. Only ordinary cycles use
the execution mask. Windows and program boundaries have separate products.

The Rust correspondence left to establish is the extraction of these
tables from the tested computation and its exact two multiset projections.
A cap inventory, a winning nonce or a decoded receipt alone cannot do this.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission
open Finset NativeSampler NativeChain Positions
open Syscoin.BabyBear6.E39610A6 (L)

/-- `proof_artifacts.rs` counts sequences once across cosets. Use the
family-local sequence number to skip the dummy Unified prefix. A real
window can also have a zero top word. -/
def inventory (bins : List (Kind × Nat)) (leading : Nat)
    (i : Fin (CPU.indices bins).length) : Component :=
  let slot := (CPU.indices bins).get i
  ⟨slot.1, match slot.1 with
    | .unified_reduced_machine => decide (leading ≤ slot.2)
    | _ => false⟩

/-- `family_circuit.rs` uses fewer than four RAM queries plus one PC.
For delegations, `native_spans.py` checks the width against one virtual
register plus all compiled access sets. Standalone width is zero. -/
def arity (k : Kind) (machineRAM : Fin 4) : Nat :=
  match k with
  | .add_sub_lui_auipc_mop | .jump_branch_slt | .shift_binop | .unsigned_mul_div
  | .mem_word_only | .mem_subword_only | .unified_reduced_machine => machineRAM.val + 1
  | _ => (factors k).2

private theorem arity_le (k : Kind) (a : Fin 4) : arity k a ≤ (factors k).2 := by
  cases k <;> first | exact Nat.le_refl _ | exact a.isLt

/-- Decoded factor leaves before aggregation. Boundary reads are final
states and boundary writes are initial states. -/
structure Pair where
  read : Memory.Row L
  write : Memory.Row L

/-- The paired chunks and possible odd remainder in
`memory_like_grand_product.rs` enumerate the RAM queries in order.
The last leaf is the cycle PC or the virtual register supplied by
`delegation_circuit.rs`. A zero-width circuit needs neither leaf. -/
structure Cycle (width : Nat) where
  execute : Bool
  ram : Fin (width - 1) → Pair
  last : 0 < width → Pair

def Cycle.atLane {width : Nat} (c : Cycle width) (j : Fin width) : Pair :=
  if h : j.val < width - 1 then c.ram ⟨j.val,h⟩
  else c.last (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)

variable {m : Nat} {cs : Fin m → Component}

/-- One mask per cycle and one compiled machine query count per component.
The window index is local to the component, including both trailing
Unified windows or all eight standalone windows when applicable. -/
structure Table (cs : Fin m → Component) where
  machineRAM : Fin m → Fin 4
  cycle : ∀ i, Fin (factors (cs i).kind).1 → Cycle (arity (cs i).kind (machineRAM i))
  word : ∀ i, Fin (windows (cs i)) → Fin (2^24) → Pair
  reg : Fin 32 → Pair
  pc : Pair

namespace Table
variable (d : Table cs)

abbrev Active (i : Fin m) := {r : Fin (factors (cs i).kind).1 // (d.cycle i r).execute = true}

/-- One index per actual factor, before projecting either side. Pairing
two leaves, copying a remainder and masking a product add no indices. -/
abbrev Occurrence :=
  ((Σ i, d.Active i × Fin (arity (cs i).kind (d.machineRAM i))) ⊕
    (Σ i, Fin (windows (cs i)) × Fin (2^24))) ⊕ (Fin 32 ⊕ Unit)

def leaf : d.Occurrence → Pair
  | .inl (.inl ⟨i,r,j⟩) => (d.cycle i r.val).atLane j
  | .inl (.inr ⟨i,w,j⟩) => d.word i w j
  | .inr (.inl r) => d.reg r
  | .inr (.inr _) => d.pc

/-- Forget only the mask proof and widen each local lane to the checked
family capacity. Regroup the two window indices without erasing either. -/
def position : d.Occurrence ↪ Source cs :=
  let normal : (Σ i, d.Active i × Fin (arity (cs i).kind (d.machineRAM i))) ↪
      (Σ i, Fin (factors (cs i).kind).1 × Fin (factors (cs i).kind).2) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl (Fin m)) fun i =>
      (Function.Embedding.subtype (fun r => (d.cycle i r).execute = true)).prodMap
        (Fin.castLEEmb (arity_le (cs i).kind (d.machineRAM i)))
  let words := (Equiv.sigmaProdDistrib (fun i => Fin (windows (cs i))) (Fin (2^24))).symm
  (normal.sumMap words.toEmbedding).sumMap (Function.Embedding.refl _)

variable {α : Type}

/-- Map a multiset of occurrences. No equality test on row values. -/
def side (pick : Pair → α) : Multiset α :=
  (univ : Finset d.Occurrence).val.map (pick ∘ d.leaf)

theorem multiplicity [DecidableEq α] (pick : Pair → α) (x : α) :
    (d.side pick).count x =
      ((univ : Finset d.Occurrence).filter fun o => x = pick (d.leaf o)).card := by
  rw [side,Multiset.count_map,← Finset.card_val,Finset.filter_val]
  rfl

/-- Extend the value function off the occupied positions only. Such
values are never visited. Distinct positions may emit equal values. -/
theorem emits (pick : Pair → α) : Emits cs (d.side pick) := by
  let emit := Function.extend d.position (pick ∘ d.leaf) (fun _ => pick d.pc)
  refine ⟨univ.map d.position,emit,?_⟩
  rw [side,Finset.map_val,Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro o _
  exact (d.position.injective.extend_apply (pick ∘ d.leaf) (fun _ => pick d.pc) o).symm

/-- The two exact projections required of a Rust trace decoder. No
equality between reads and writes, or successful search, is required. -/
def Decodes (t : Memory.Trace) : Prop :=
  t.reads = d.side Pair.read ∧ t.writes = d.side Pair.write

theorem both {t : Memory.Trace} (ht : d.Decodes t) : Both cs t := by
  unfold Both
  rw [ht.1,ht.2]
  exact ⟨d.emits Pair.read,d.emits Pair.write⟩

/-- A cycle contributes its actual arity on each side. Every attached
window contributes all its words, independently of the cycle mask. -/
theorem side_card (pick : Pair → α) :
    (d.side pick).card =
      (∑ i, (Fintype.card (d.Active i) * arity (cs i).kind (d.machineRAM i) +
        windows (cs i) * 2^24)) + 33 := by
  rw [side,Multiset.card_map,card_val,card_univ]
  unfold Occurrence
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,
    Fintype.card_sum]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,sum_add_distrib]

private theorem within_cap (pick : Pair → α) (small : m ≤ 2^13 + 8) :
    (d.side pick).card ≤ Memory.cap := by
  rw [d.side_card]
  have bound (i : Fin m) :
      Fintype.card (d.Active i) * arity (cs i).kind (d.machineRAM i) +
        windows (cs i) * 2^24 ≤ 2^27 := by
    have active := Fintype.card_le_of_injective (fun r : d.Active i => r.val)
      Subtype.val_injective
    rw [Fintype.card_fin] at active
    exact (Nat.add_le_add_right (Nat.mul_le_mul active (arity_le _ _)) _).trans
      (component_limit (cs i))
  refine (Nat.add_le_add_right (sum_le_sum fun i _ => bound i) 33).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (2^27) small) 33).trans_eq
    (by decide +kernel)

/-- Build the charged trace from scratch. The optional size condition
comes from (2^40 + 2^30) / 2^27. Only this constructor needs it. -/
def trace (small : m ≤ 2^13 + 8) : Memory.Trace :=
  ⟨d.side Pair.read,d.side Pair.write,d.within_cap Pair.read small,d.within_cap Pair.write small⟩

theorem decodes_trace (small : m ≤ 2^13 + 8) : d.Decodes (d.trace small) :=
  ⟨rfl,rfl⟩

theorem trace_geometry (small : m ≤ 2^13 + 8) : Geometry (d.trace small) m :=
  ⟨m,cs,Nat.le_refl _,d.both (d.decodes_trace small)⟩

end Table

variable {α : Type} {t : NativeSampler.Memory.Trace} {n : Nat}

/-- The count at the search site is the fold over cap sequences. Its
agreement with the recorded launch size is independent of any receipt. -/
theorem geometry (caps : CPU.Caps α) (leading : Nat)
    (d : Table (inventory caps.bins leading)) (hc : caps.count = n)
    (ht : d.Decodes t) : Geometry t n :=
  ⟨_,inventory caps.bins leading,((CPU.cap_count caps).symm.trans hc).le,d.both ht⟩

/-- All tested keys in a prefix, including rechecks. This works without
a winner, a completed worker report, a receipt or an accepted chain. -/
theorem launch_geometry {J : Type} (trace : J → Memory.Trace) (l : CPU.Launch J)
    (caps : CPU.Caps α) (leading : Nat) (hc : caps.count = l.components)
    (decoded : ∀ i ∈ NativeWorkSchedule.candidates l.job.prefixes,
      ∃ d : Table (inventory caps.bins leading), d.Decodes (trace (l.job.key i))) :
    ∀ j ∈ l.job.keys, Geometry (trace j) l.components := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨d,ht⟩ := decoded i ((List.mem_append.mp hi).elim id (l.job.repeated i))
  exact geometry caps leading d hc ht

/-- Direct adapter for the memory branch of `CPU.Launch.Realizes`.
The cap sequence inventory belongs to this launch. Supply a decoding
for every issued candidate, including losers and discarded work. -/
theorem realizes {J : Type} (test : J → NativeAttempts.Action NativeMemoryTrials.space)
    (trace : J → Memory.Trace) (f : J → QueryOracle.Answer NativeMemoryTrials.space)
    {width : Nat} (l : CPU.Launch J) (slot : l.job.slot = .memory)
    (recorded : NativeWorkSchedule.Recorded (okAt test f ∘ l.job.key) l.job.prefixes l.found)
    (workers : l.job.prefixes.length ≤ width)
    (caps : CPU.Caps α) (leading : Nat) (hc : caps.count = l.components)
    (tested : ∀ n ∈ NativeWorkSchedule.candidates l.job.prefixes,
      test (l.job.key n) = NativeMemoryTrials.action (trace (l.job.key n)) ∧
      ∃ d : Table (inventory caps.bins leading), d.Decodes (trace (l.job.key n))) :
    l.Realizes test trace f width := by
  refine ⟨recorded,?_⟩
  rw [slot]
  refine ⟨workers,?_⟩
  intro n hn
  obtain ⟨action,d,ht⟩ := tested n hn
  exact ⟨action,geometry caps leading d hc ht⟩

private theorem inventory_order (bins : List (Kind × Nat)) (leading : Nat) :
    List.ofFn (fun i => (inventory bins leading i).kind) = expand bins := by
  change List.ofFn (Prod.fst ∘ (CPU.indices bins).get) = _
  rw [← List.map_ofFn,List.ofFn_get]
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    simp [CPU.indices,expand,Function.comp_def] at ih ⊢
    exact ih

/-- In layer order, the same construction discharges the occurrence
and ordering clauses. The top-word scan is a separate input. Using
`layer_geometry` further requires a non-application shape and membership. -/
theorem layer (l : Layer) (leading : Nat) (d : Table (inventory l.bins leading))
    (ht : d.Decodes t) (top : Window (inventory l.bins leading) → BitVec 32)
    (ok : scan (inventory l.bins leading) top 0 (order (inventory l.bins leading)) = true) :
    LayerGeometry t l :=
  ⟨_,inventory l.bins leading,top,inventory_order _ _,d.both ht,ok⟩

#print axioms Table.multiplicity
#print axioms Table.emits
#print axioms Table.both
#print axioms Table.side_card
#print axioms Table.decodes_trace
#print axioms Table.trace_geometry
#print axioms geometry
#print axioms launch_geometry
#print axioms realizes
#print axioms layer
end Ledger.NativeAdaptiveOracle.WorkStops.Emission
end
