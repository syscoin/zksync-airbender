import NativeWorkAppWitness

/-!
A cap comparison alone does not give the data below. The CPU diagnostic
compares raw column-major words and also streams the original 1991 packets.
These theorems specify what agreement at the actual comparison sites entails.
The connection to the executed Rust loops remains an external obligation.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 800000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Cells

open NC4.Sidecar (Word Words)
open NC4.Sparse (quad)
open MemoryCells (Flat load factor octet)
open DelegationCells (rowOK ordinary leaf tree fromCache)
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

abbrev Slot := Witness.Index
def rows (i : Slot) := (Positions.factors (App.layout i).kind).1
abbrev CellPos (i : Slot) := Fin (Witness.width i) × Fin (rows i)
abbrev Columns := (i : Slot) → CellPos i → Word

/-- A failed column comparison reports the first differing row.
The option is local to its job and column, even when dimensions coincide. -/
def difference (m w : Columns) (i : Slot) (c : Fin (Witness.width i)) :=
  (List.finRange (rows i)).find? fun r => m i (c,r) != w i (c,r)

def Agree (m w : Columns) : Prop := ∀ i c, difference m w i c = none

theorem compare_exact (m w : Columns) : Agree m w ↔ m = w := by
  constructor
  · intro h
    funext i p
    have a := h i p.1
    rw [difference,List.find?_eq_none] at a
    have eq := a p.2 (List.mem_finRange _)
    simpa using eq
  · rintro rfl i c
    simp [difference,List.find?_eq_none]

theorem comparison_count :
    Fintype.card (Σ i : Slot, CellPos i) = 4233101312 := by
  rw [Fintype.card_sigma]
  simp only [CellPos,Fintype.card_prod,Fintype.card_fin,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

def row (w : Columns) (r : Fin 1048576) : Flat :=
  Array.ofFn fun c : Fin 225 => w 7 (c,r)

/-- Direct indexing of the 256 payload blocks, after checking their headers.
Read from the saved file in order, decoding the LE32 words separately. -/
def packetWord (a : ChunkEvidence.Piece) (i : Fin 235929600) : Word :=
  let b := a.tape.chunk (i.val / 921600)
  let j := 4 * (i.val % 921600)
  quad (octet b j) (octet b (j+1)) (octet b (j+2)) (octet b (j+3))

def Matches (a : ChunkEvidence.Piece) (w : Columns) : Prop :=
  ∀ i, w 7 (Recommit.restore i) = packetWord a i

variable {a : ChunkEvidence.Piece} {m w : Columns}

theorem packet_address (a : ChunkEvidence.Piece) (p : Recommit.Coord) :
    packetWord a (Recommit.offset p) =
      (a.tape.row false p.2.val)[p.1.val]?.getD 0 := by
  have block : (Recommit.offset p).val / 921600 = p.2.val / 4096 := by
    unfold Recommit.offset; dsimp only; omega
  have withinBlock : (Recommit.offset p).val % 921600 =
      p.1.val * 4096 + p.2.val % 4096 := by
    unfold Recommit.offset; dsimp only; omega
  simp only [packetWord,block,withinBlock,DelegationCells.Tape.row,
    DelegationCells.unpack,DelegationCells.width,Bool.false_eq_true,↓reduceIte,
    DelegationCells.height,Array.getElem?_ofFn,p.1.isLt,↓reduceDIte,Option.getD_some]

theorem recover_rows (h : Matches a w) (r : Fin 1048576) :
    row w r = a.tape.row false r.val := by
  unfold row DelegationCells.Tape.row DelegationCells.unpack
  change Array.ofFn (fun c : Fin 225 => w 7 (c,r)) =
    Array.ofFn (fun c : Fin 225 =>
      let b := a.tape.chunk (r.val / 4096)
      let j := 4 * (c.val * 4096 + r.val % 4096)
      quad (octet b j) (octet b (j+1)) (octet b (j+2)) (octet b (j+3)))
  apply congrArg Array.ofFn
  funext c
  have eq := h (Recommit.offset (c,r))
  rw [Recommit.column_roundtrip] at eq
  rw [packet_address] at eq
  simp only [DelegationCells.Tape.row,DelegationCells.unpack,DelegationCells.width,
    Bool.false_eq_true,↓reduceIte,DelegationCells.height,
    Array.getElem?_ofFn,c.isLt,↓reduceDIte,Option.getD_some] at eq
  exact eq

variable {ps : List ChunkEvidence.Packet} {cap : Words} {v : View}
    (rd : Recommit.read ps cap v = some a) (scan : a.tape.check false = true)
    (same : Agree m w) (saved : Matches a w)
include rd scan same saved

theorem transfer (r : Fin 1048576) :
    row m r = a.tape.row false r.val ∧ row w r = row m r ∧
      rowOK (row w r) (decide (r.val < 4090)) = true := by
  have used := (Recommit.original rd).2.1
  have ok := (DelegationCells.row_at scan ⟨r.val,r.isLt⟩).2
  rw [used] at ok
  rw [(compare_exact m w).mp same,recover_rows saved]
  exact ⟨rfl,rfl,ok⟩

theorem factor_replay (r : Fin 1048576) (e : Words) (wr : Bool) :
    let cells := row w r
    let xs := tree 6 (if wr then 2 else 1)
    let z := (xs.map (fromCache e cells)).prod
    ordinary cells =
      (if r.val < 4090 then List.ofFn fun j : Fin 44 => leaf (row m r) j.val else []) ∧
    (z - 1) * Native.liftWord (load cells 222).val + 1 =
      ((ordinary (row m r)).map fun x => factor e (DelegationCells.pick wr x)).prod := by
  obtain ⟨_,eq,ok⟩ := transfer rd scan same saved r
  dsimp only
  rw [← eq]
  exact ⟨by simpa using DelegationCells.execute ok,DelegationCells.products e ok wr⟩

theorem active (r : Fin 1048576) :
    (ordinary (row w r)).length = if r.val < 4090 then 44 else 0 := by
  rw [(factor_replay rd scan same saved r [] false).1]
  split <;> simp

abbrev Occurrences (w : Columns) :=
  {p : Fin 1048576 × Fin 44 // p.2.val < (ordinary (row w p.1)).length}

theorem lane (r : Fin 1048576) (j : Fin 44) :
    j.val < (ordinary (row w r)).length ↔ r.val < 4090 := by
  rw [active rd scan same saved r]
  split <;> omega

/-- Count positions per side without identifying equal factor values. -/
def positions (rd : Recommit.read ps cap v = some a) (scan : a.tape.check false = true)
    (same : Agree m w) (saved : Matches a w) : Occurrences w ≃ Fin 4090 × Fin 44 where
  toFun p := (⟨p.val.1.val,(lane rd scan same saved _ _).mp p.property⟩,p.val.2)
  invFun p :=
    ⟨(⟨p.1.val,by omega⟩,p.2),(lane rd scan same saved _ _).mpr p.1.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem occurrences : Fintype.card (Occurrences w) = 179960 := by
  rw [Fintype.card_congr (positions rd scan same saved),Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

theorem occurrence_value (p : Occurrences w) :
    (ordinary (row w p.val.1))[p.val.2.val]? =
      some (leaf (row m p.val.1) p.val.2.val) := by
  have on := (lane rd scan same saved _ _).mp p.property
  rw [(factor_replay rd scan same saved p.val.1 [] false).1,ite_eq_left on]
  simp only [List.getElem?_ofFn,p.val.2.isLt,↓reduceDIte]

section
omit rd scan same saved

noncomputable def cycle (w : Columns) (r : Fin 1048576) : Cycle 44 where
  execute := MemoryCells.bit (row w r) 222
  ram j := LayoutRead.decode (leaf (row w r) j.val)
  last _ := LayoutRead.decode (DelegationCells.port (row w r))

/-- Replace only the 1991 component. All other inputs, including
registers, PC, standalone windows and the ten other families, are external. -/
noncomputable def fill (d : Emission.Table App.layout) (w : Columns) :
    Emission.Table App.layout :=
  { d with cycle := Function.update d.cycle 7 (fun r => cycle w r) }

variable (d : Emission.Table App.layout)

theorem unchanged (i : Slot) (other : i ≠ 7) :
    (fill d w).cycle i = d.cycle i := by
  exact Function.update_of_ne other _ _

theorem filled (r : Fin 1048576) :
    (fill d w).cycle 7 r = cycle w r := by
  rfl

theorem at_lane (r : Fin 1048576) (j : Fin 44) :
    ((fill d w).cycle 7 r).atLane j = LayoutRead.decode (leaf (row w r) j.val) := by
  rw [filled]
  change (cycle w r).atLane j = _
  rw [Cycle.atLane]
  split
  · rfl
  · have e : j.val = 43 := by omega
    rw [e]
    rfl
end

variable (d : Emission.Table App.layout)

theorem selected (r : Fin 1048576) :
    ((fill d w).cycle 7 r).execute = true ↔ r.val < 4090 := by
  rw [filled]
  change MemoryCells.bit (row w r) 222 = true ↔ _
  rw [(DelegationCells.checked (transfer rd scan same saved r).2.2).2.2.2.1,decide_eq_true_eq]

/-- The actual active sub-index of the filled table. No inactive lane
survives, and identical values at different indices stay distinct. -/
noncomputable def subindex (rd : Recommit.read ps cap v = some a)
    (scan : a.tape.check false = true) (same : Agree m w) (saved : Matches a w)
    (d : Emission.Table App.layout) :
    (fill d w).Active 7 × Fin 44 ≃ Occurrences w where
  toFun p := ⟨(p.1.val,p.2),(lane rd scan same saved _ _).mpr
    ((selected rd scan same saved d _).mp p.1.property)⟩
  invFun p := (⟨p.val.1,(selected rd scan same saved d _).mpr
    ((lane rd scan same saved _ _).mp p.property)⟩,p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_in_table :
    Fintype.card ((fill d w).Active 7 × Fin 44) = 179960 := by
  rw [Fintype.card_congr (subindex rd scan same saved d),occurrences rd scan same saved]

theorem table_entry (r : (fill d w).Active 7) (j : Fin 44) :
    (fill d w).leaf (.inl (.inl ⟨7,r,j⟩)) =
      LayoutRead.decode (leaf (row m r.val) j.val) ∧
    (ordinary (row w r.val))[j.val]? = some (leaf (row m r.val) j.val) := by
  constructor
  · change ((fill d w).cycle 7 r.val).atLane j = _
    exact (at_lane (w := w) d r.val j).trans (congrArg (fun x => LayoutRead.decode (leaf x j.val))
      (transfer rd scan same saved r.val).2.1)
  · exact occurrence_value rd scan same saved (subindex rd scan same saved d (r,j))

section
omit rd scan same saved
open Positions

def allowance (i : Slot) :=
  (if i = 7 then 179960 else Positions.ordinary (App.layout i).kind) +
    windows (App.layout i) * 2^24

theorem sum_allowance : (∑ i, allowance i) + 33 = 692240153 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

private theorem room (kind : Ledger.Kind) (ram : Fin 4) :
    arity kind ram ≤ (factors kind).2 := by
  cases kind <;> first | exact Nat.le_refl _ | exact ram.isLt
end

/-- Only the 1991 contribution uses the checked mask. All other jobs
still pay their full layout capacities. This is a fixture bound only. -/
theorem side_limit {α : Type} (pickSide : Emission.Pair → α) :
    ((fill d w).side pickSide).card ≤ 692240153 := by
  rw [Table.side_card,← sum_allowance]
  refine Nat.add_le_add_right ?_ 33
  apply Finset.sum_le_sum
  intro i _
  unfold allowance
  apply Nat.add_le_add_right
  split
  next eq =>
    subst i
    have n := count_in_table rd scan same saved d
    rw [Fintype.card_prod,Fintype.card_fin] at n
    exact le_of_eq n
  next =>
    have h := Fintype.card_le_of_injective
      (fun r : (fill d w).Active i => r.val) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact Nat.mul_le_mul h (room _ _)

theorem trace_limit :
    Ledger.NativeAdaptiveOracle.WorkStops.rows (trace11 (fill d w)) ≤ 692240153 := by
  have h := Rows.decodes (fill d w) (by decide)
  change (trace11 (fill d w)).reads = _ ∧ (trace11 (fill d w)).writes = _ at h
  rw [Ledger.NativeAdaptiveOracle.WorkStops.rows,h.1,h.2]
  exact max_le (side_limit rd scan same saved d _) (side_limit rd scan same saved d _)

open CPU.Bridge.Sequence.Observed (Observation)
open CPU.Bridge.Worker.RecordedRun (scheduler)
open CPU.Bridge.Worker.Events (plan)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

/-- Join the component recovered from the raw inputs to the original
worker replay. The ten remaining components are still supplied by d. -/
theorem registered {K : Type} (b : Blocks.Concrete.Scenario Blocks.Request K)
    {ws owner out : Words} {r : Run} {st ev : List NC4.Sparse.Byte}
    {obs : List Observation} (ok : Witness.check owner ws = true)
    (dec : App.decode owner = some v) (work : replay (seed v) r st ev out obs = true) :
    let s := Blake.hashes.hash (Witness.fresh (Witness.flat ws) v.tops)
    let t := fill d w
    Witness.flat ws 7 = cap ∧
    Ledger.NativeAdaptiveOracle.WorkStops.rows (trace11 t) ≤ 692240153 ∧
    out = Statement.challenges (Statement.workSeed s r.lo r.hi) ∧
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      CPU.Bridge.Sequence.Observed.scan 0 0 1 [] os = some xs ∧
      history s r xs = Blocks.Concrete.fixed (application (forTable b t) s xs) ∧
      ∀ f, CPU.Bridge.Simulates (application (forTable b t) s xs)
        CPU.workers f (plan (config s) (scheduler xs)) := by
  obtain ⟨os,xs,observations,sc,_,fixed,_,draw,all⟩ :=
    Witness.caller b (fill d w) ok dec work
  exact ⟨Witness.original_piece ok dec rd,trace_limit rd scan same saved d,draw,
    os,xs,observations,sc,fixed,all⟩

#print axioms registered
#print axioms trace_limit
#print axioms side_limit
#print axioms sum_allowance
#print axioms table_entry
#print axioms count_in_table
#print axioms subindex
#print axioms selected
#print axioms at_lane
#print axioms filled
#print axioms unchanged
#print axioms occurrence_value
#print axioms positions
#print axioms lane
#print axioms factor_replay
#print axioms transfer
#print axioms recover_rows
#print axioms packet_address
#print axioms active
#print axioms occurrences
#print axioms compare_exact
#print axioms comparison_count
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Cells
