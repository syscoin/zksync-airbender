import SHA4Replay

/-!
One full compression, supplied as sixteen 440-byte replay records and
sixteen rows of canonical (non-Montgomery) BabyBear words. Each field row
contains M0..M158 followed by W0..W647. The three global multiplicities
are absent. This checks the selector and pointer gates plus the semantic
transition. It does not check the rest of the circuit, its global history
or the provenance of either byte stream.
-/
set_option autoImplicit false
namespace V33.Group4.Fields
open Columns Ports SHA4.Worker
open Syscoin.BabyBear6.E39610A6
local instance bbPrime : Fact p.Prime := ⟨prime_p⟩

def raw (bytes : ByteArray) (g : Fin 16) (i : Nat) :=
  Replay.le32 bytes (3228*g.val + 4*i)

def canonical (bytes : ByteArray) (g : Fin 16) : Bool :=
  (List.range 807).all fun i => decide (raw bytes g i < p)

def row (bytes : ByteArray) (g : Fin 16) : RowData where
  m i := if i < 159 then (raw bytes g i : Fp) else 0
  w i := if i < 648 then (raw bytes g (159+i) : Fp) else 0

theorem row_bounds (g : Fin 16) {i : Nat} (h : i < 807) :
    3228*g.val + 4*i + 4 ≤ 51648 := by omega

/-- Casting to the field changes none of the 807 supplied integers. -/
theorem exact_words {bytes : ByteArray} {g : Fin 16} (h : canonical bytes g) :
    (∀ i < 159, ((row bytes g).m i).val = raw bytes g i) ∧
    (∀ i < 648, ((row bytes g).w i).val = raw bytes g (159+i)) := by
  have small (i : Nat) (lt : i < 807) : raw bytes g i < p :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr lt))
  constructor <;> intro i hi <;>
    simp only [row, ite_eq_left hi, ZMod.val_natCast] <;>
    exact Nat.mod_eq_of_lt (small _ (by omega))

def limbOK (d : RowData) (j : Nat) : Bool :=
  decide ((d.m j).val < 65536 ∧ (d.m (j+1)).val < 65536)

def rangesOK (d : RowData) : Bool :=
  limbOK d 2 && limbOK d 54 &&
  (List.finRange 24).all (fun i => limbOK d (base i+2) && limbOK d (base i+4))

theorem ranges {d : RowData} (h : rangesOK d) : DataRanges d := by
  simp only [rangesOK, limbOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun i => (h.2 i (List.mem_finRange i)).1,
    fun i => (h.2 i (List.mem_finRange i)).2⟩

def bitsOK (d : RowData) (start : Nat) : Bool :=
  (List.range 16).all fun i => decide (d.w (start+i) * d.w (start+i) - d.w (start+i) = 0)

theorem bits {d : RowData} {j : Nat} (h : bitsOK d j) : Guards.Bits d.w j 16 :=
  fun i lt => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr lt))

def selectorOK (d : RowData) : Bool :=
  decide (d.m 155 = 0 ∧ linear d.w Syscoin.SHA256Group4.E39610A6.ones 16 - 1 = 0 ∧
    linear d.w id 16 - d.m 154 = 0) && bitsOK d 0

theorem selector_gates {d : RowData} (h : selectorOK d) : SelectorGates d := by
  simp only [selectorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,fun i lt => by simpa only [zero_add] using bits h.2 i lt⟩

/-- Membership in each of the four range sets is checked directly. -/
def pointerOK (d : RowData) : Bool :=
  bitsOK d 18 && bitsOK d 34 && decide (
    d.m 156 = 1 ∧
    d.m 156 * d.m 3 - 64 * d.m 156 - d.w 16 = 0 ∧
    d.m 156 * d.m 55 - 64 * d.m 156 - d.w 17 = 0 ∧
    (d.w 16).val < 2^16 ∧ (d.w 17).val < 2^16 ∧
    ((32 : Fp)⁻¹ * d.m 2).val < 2^19 ∧ ((64 : Fp)⁻¹ * d.m 54).val < 2^19 ∧
    Guards.pack d.w 18 16 - d.m 2 = 0 ∧ Guards.pack d.w 34 16 - d.m 54 = 0 ∧
    (1024*d.m 55 + Guards.pack d.w 40 10) -
      (1024*d.m 3 + Guards.pack d.w 24 10) - d.w 50 = 0 ∧
    d.w 50 * d.w 51 + d.w 52 - 1 = 0 ∧ d.m 156 * d.w 52 = 0)

theorem pointer_gates {d : RowData} (h : pointerOK d) : PointerGates d := by
  have mem {n : Nat} {x : Fp} (b : x.val < 2^n) : Guards.Range n x :=
    ⟨x.val,b,(ZMod.natCast_zmod_val x).symm⟩
  simp only [pointerOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨b,c⟩,a,f,g,r,s,t,u,v,w,x,y,z⟩ := h
  exact ⟨a,f,g,mem r,mem s,mem t,mem u,bits b,bits c,v,w,x,y,z⟩

def same (a b : PortRow) : Bool :=
  decide (a.x10 = b.x10 ∧ a.x11 = b.x11 ∧ a.x12 = b.x12) &&
  Replay.equalWords a.reads b.reads && Replay.equalWords a.writes b.writes

theorem same_iff (a b : PortRow) : same a b ↔ a = b := by
  cases a
  cases b
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, Replay.equalWords_iff,
    PortRow.mk.injEq, and_assoc]

/-- Timestamp limbs use base 2^19, unlike the 16-bit data limbs. -/
def stamp (d : RowData) (j t : Nat) : Bool :=
  decide ((d.m j).val = t % 524288 ∧ (d.m (j+1)).val = t / 524288 ∧ t < 2^38)

def times (d : RowData) (r : Replay.Record) : Bool :=
  stamp d 157 r.invocation && stamp d 0 (r.regs 0).stamp &&
  stamp d 52 (r.regs 1).stamp && stamp d 152 (r.regs 2).stamp &&
  (List.finRange 24).all (fun i => stamp d (base i) (r.ram i).stamp)

theorem stamp_exact {d : RowData} {j t : Nat} (h : stamp d j t) :
    (d.m j).val + 524288*(d.m (j+1)).val = t ∧
    (d.m j).val < 2^19 ∧ (d.m (j+1)).val < 2^19 := by
  obtain ⟨lo,hi,cap⟩ := of_decide_eq_true h
  rw [lo,hi,Nat.mod_add_div]
  omega

def checks (d : RowData) (r : Replay.Record) : Bool :=
  rangesOK d && selectorOK d && pointerOK d && same (project d) r.port && times d r

def accepts (sem bytes : ByteArray) : Bool :=
  decide (sem.size = 7040 ∧ bytes.size = 51648) && Replay.accepts sem &&
  (List.finRange 16).all (fun g =>
    canonical bytes g && checks (row bytes g) (Replay.blockAt sem 0 g))

def AllWords (d : RowData) (r : PortRow) : Prop :=
  Encodes d.m 2 r.x10 ∧ Encodes d.m 54 r.x11 ∧ Encodes d.m 154 r.x12 ∧
  ∀ i : Fin 24, Encodes d.m (base i+2) (r.reads i) ∧ Encodes d.m (base i+4) (r.writes i)

structure Checked (d : RowData) (r : Replay.Record) : Prop where
  bounds : DataRanges d
  gate : SelectorGates d
  pointer : PointerGates d
  equal : project d = r.port
  stamps : times d r
  words : AllWords d r.port
  active : SHA4.Worker.Active (selector d) (project d).reads (project d).writes

theorem accepted {sem bytes : ByteArray} (ok : accepts sem bytes) (g : Fin 16) :
    canonical bytes g ∧ Checked (row bytes g) (Replay.blockAt sem 0 g) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨sz,_⟩,replay⟩,all⟩ := ok
  obtain ⟨canon,h⟩ := all g (List.mem_finRange g)
  simp only [checks, Bool.and_eq_true, same_iff] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,eq⟩,ts⟩ := h
  have sel := selector_gates b
  have bounds := ranges a
  refine ⟨canon,bounds,sel,pointer_gates c,eq,ts,?_,
    Replay.accepted_active replay 0 (by rw [sz]; decide) g sel eq⟩
  rw [← eq]
  exact data_ports bounds sel

open Airbender Airbender.Trace

/-- The checked RAM ceiling comes from this 1 GiB replay profile. An actual
27-port history and instruction fetch still have to be supplied. -/
theorem linked_step {sem bytes : ByteArray} (ok : accepts sem bytes) (g : Fin 16)
    {s t : RV.State} {cells : List Cell} {es : List MemoryAccess}
    (hist : RVHistory cells es s t)
    (ports : es.Perm ((Replay.blockAt sem 0 g).port.events
      ((Replay.blockAt sem 0 g).invocation + 2)))
    (fetch : hit full s s.pc) : Execution.step (2^30) s = some t.nextInstr := by
  have c := (accepted ok g).2
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  have sz := ok.1.1.1
  have v := (Replay.checked (Replay.accepted_row ok.1.2 0 (by rw [sz]; decide) g)).1
  rw [← c.equal] at ports v
  refine (Columns.step_iff c.bounds c.pointer c.gate (by decide) ?_ ?_ hist ports fetch).mpr c.active
  · exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 32)) v.e10
  · exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 64)) v.e11

#print axioms row_bounds
#print axioms exact_words
#print axioms ranges
#print axioms bits
#print axioms selector_gates
#print axioms pointer_gates
#print axioms same_iff
#print axioms stamp_exact
#print axioms accepted
#print axioms linked_step
end V33.Group4.Fields
