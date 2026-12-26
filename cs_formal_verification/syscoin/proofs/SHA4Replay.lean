import SHA4Columns

/-!
Semantic rows of the SHA-256 group4 delegation at 14273e06. The exported
record contains register and RAM accesses. It contains neither the decoded
field columns nor a global history. The same output test works on a projected
row, conditional on the selector gates. File IO is separate from this model.
-/
set_option autoImplicit false
namespace V33.Group4.Replay
open Airbender Airbender.Trace Ports
open SHA4 SHA4.Selected SHA4.Caller
open Syscoin.SHA256Group4.E39610A6

structure Access where
  old : W
  new : W
  stamp : Nat

structure Record where
  invocation : Nat
  regs : Fin 3 → Access
  ram : Fin 24 → Access

def Record.port (r : Record) : PortRow where
  x10 := (r.regs 0).old
  x11 := (r.regs 1).old
  x12 := (r.regs 2).old
  reads i := (r.ram i).old
  writes i := (r.ram i).new

def equalWords (lhs rhs : Words) : Bool := decide (List.ofFn lhs = List.ofFn rhs)

theorem equalWords_iff (lhs rhs : Words) : equalWords lhs rhs ↔ lhs = rhs := by
  rw [equalWords, decide_eq_true_eq, List.ofFn_inj]

/-- Compare all eight working registers and all sixteen schedule words. -/
def outputOK (p : PortRow) : Bool :=
  equalWords p.writes (encode (group4 constants p.x12.toNat (Caller.decode p.reads)))

theorem output_iff {p : PortRow} {sel : Nat → Bool}
    (hr : Worker.Select sel (p.x12.toNat % 65536) (p.x12.toNat / 65536)) :
    outputOK p ↔ Worker.Active sel p.reads p.writes := by
  have row := (Worker.select_iff _ _ _).mp hr
  have zero := (selectedWords row).1
  have lo : p.x12.toNat % 65536 = p.x12.toNat := by omega
  rw [outputOK, equalWords_iff, Worker.active_iff, Carried.four_iff, rowStep_eq row, lo]
  exact ⟨fun eq => by rw [eq, read_back], fun eq => by rw [← eq, write_back]⟩

/-- This specialization uses the actual selector if a field row is supplied. -/
theorem projected_iff {d : Columns.RowData} (g : Columns.SelectorGates d) :
    outputOK (Columns.project d) ↔ Worker.Active (Columns.selector d)
      (Columns.project d).reads (Columns.project d).writes :=
  output_iff (Columns.select g)

def bases (p : PortRow) : Bool :=
  let x := p.x10.toNat
  let y := p.x11.toNat
  decide (x % 32 = 0 ∧ y % 64 = 0 ∧ RV.ROM_END ≤ x ∧ RV.ROM_END ≤ y ∧
    x+32 ≤ 2^30 ∧ y+64 ≤ 2^30 ∧ (x+32 ≤ y ∨ y+64 ≤ x))

theorem valid {p : PortRow} (ok : bases p) : Valid p.layout RV.ROM_END (2^30) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := of_decide_eq_true ok
  exact ⟨a,b,c,d,by simpa only [Ports.PortRow.layout,min_self] using e,by simpa only [Ports.PortRow.layout,min_self] using f,h⟩

/-- The invocation timestamp is tick + 1. RAM writes are at invocation + 2.
These replay fixtures additionally have older register and RAM reads. -/
def metadata (r : Record) : Bool :=
  decide (5 ≤ r.invocation ∧ r.invocation % 4 = 1 ∧ r.invocation + 2 < 2^38) &&
  (List.finRange 3).all (fun i =>
    decide ((r.regs i).old = (r.regs i).new ∧ (r.regs i).stamp < r.invocation)) &&
  (List.finRange 24).all (fun i => decide ((r.ram i).stamp < r.invocation))

def rowOK (r : Record) (g : Fin 16) : Bool :=
  metadata r && bases r.port && decide (r.port.x12.toNat = g.val) && outputOK r.port

theorem checked {r : Record} {g : Fin 16} (ok : rowOK r g) :
    Valid r.port.layout RV.ROM_END (2^30) ∧ r.port.x12.toNat = g.val ∧
    Worker.Select (canonical g) (r.port.x12.toNat % 65536) (r.port.x12.toNat / 65536) ∧
    Worker.Active (canonical g) r.port.reads r.port.writes := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,b⟩,id⟩,o⟩ := ok
  have s : Worker.Select (canonical g) (r.port.x12.toNat % 65536)
      (r.port.x12.toNat / 65536) := by
    have small : g.val < 65536 := by omega
    rw [id, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, Worker.select_iff]
    exact attainable g
  exact ⟨valid b,id,s,(output_iff s).mp o⟩

/-- The clock on a matching port history includes one initialization tick. -/
theorem step {r : Record} {g : Fin 16} {s t : RV.State} {cells : List Airbender.Trace.Cell}
    {es : List MemoryAccess} (ok : rowOK r g)
    (hist : RVHistory cells es s t)
    (ports : es.Perm (r.port.events (r.invocation+2)))
    (fetch : hit full s s.pc) :
    Execution.step (2^30) s = some t.nextInstr := by
  obtain ⟨v,_,sel,out⟩ := checked ok
  exact Ports.projected_step v hist ports fetch sel out

def follows (a b : Record) : Bool :=
  decide (a.invocation < b.invocation ∧ a.port.x10 = b.port.x10 ∧ a.port.x11 = b.port.x11) &&
  (List.finRange 24).all (fun i => decide ((b.ram i).stamp = a.invocation+2)) &&
  equalWords a.port.writes b.port.reads

abbrev BlockRows := Fin 16 → Record

def blockOK (rs : BlockRows) : Bool :=
  (List.finRange 16).all fun g => rowOK (rs g) g &&
    if h : g.val+1 < 16 then follows (rs g) (rs ⟨g.val+1,h⟩) else true

/-- State before each group, then the last group's actual outputs. -/
def path (rs : BlockRows) : Path := fun j =>
  if h : j.val < 16 then Caller.decode (rs ⟨j.val,h⟩).port.reads
  else Caller.decode (rs 15).port.writes

theorem checked_block {rs : BlockRows} (ok : blockOK rs) :
    Worker.Trace (path rs 0).2 (path rs 0).1 (path rs) := by
  refine ⟨rfl, ?_⟩
  intro g
  have h := (List.all_eq_true.mp ok) g (List.mem_finRange g)
  obtain ⟨row,next⟩ := Bool.and_eq_true _ _ |>.mp h
  have old : path rs g.castSucc = Caller.decode (rs g).port.reads := by
    rw [path, dite_eq_left (show g.castSucc.val < 16 from g.isLt)]
    rfl
  have new : path rs g.succ = Caller.decode (rs g).port.writes := by
    by_cases lt : g.val+1 < 16
    · rw [dite_eq_left lt] at next
      rw [path, dite_eq_left (show g.succ.val < 16 from lt)]
      exact congrArg Caller.decode ((equalWords_iff _ _).mp (Bool.and_eq_true _ _ |>.mp next).2).symm
    · rw [path, dite_eq_right (show ¬g.succ.val < 16 from lt)]
      rw [show g = 15 by omega]
  obtain ⟨_,_,_,act⟩ := checked row
  refine ⟨canonical g,g.val,0,(Worker.select_iff _ _ _).mpr (attainable g),by simp,?_⟩
  rw [old,new,write_back,write_back]
  exact act

theorem compression {rs : BlockRows} (ok : blockOK rs) :
    let start := path rs 0
    let last := path rs 16
    (feed start.1 last.1,last.2) =
      (compress constants start.2 start.1, fun i => expanded start.2 (64+i.val)) :=
  Worker.result (checked_block ok)

/-- Headerless little-endian records. A complete compression is 16 × 440 bytes.
A single component reserves at least one slot for padding. -/
def shape (bytes : ByteArray) : Bool :=
  decide (0 < bytes.size ∧ bytes.size % 7040 = 0 ∧ bytes.size / 440 < 2^20)

def le32 (bytes : ByteArray) (i : Nat) : Nat :=
  (bytes.get! i).toNat + 256 * ((bytes.get! (i+1)).toNat +
    256 * ((bytes.get! (i+2)).toNat + 256 * (bytes.get! (i+3)).toNat))

def le64 (bytes : ByteArray) (i : Nat) : Nat :=
  le32 bytes i + 4294967296 * le32 bytes (i+4)

def readAccess (bytes : ByteArray) (i : Nat) : Access :=
  ⟨BitVec.ofNat 32 (le32 bytes i), BitVec.ofNat 32 (le32 bytes (i+4)), le64 bytes (i+8)⟩

def readRow (bytes : ByteArray) (i : Nat) : Record :=
  let regs := Vector.ofFn fun j : Fin 3 => readAccess bytes (i + 8 + j.val*16)
  let ram := Vector.ofFn fun j : Fin 24 => readAccess bytes (i + 56 + j.val*16)
  ⟨le64 bytes i, regs.get, ram.get⟩

def blockAt (bytes : ByteArray) (b : Nat) : BlockRows :=
  let rows := Vector.ofFn fun g : Fin 16 => readRow bytes (7040*b + 440*g.val)
  rows.get

/-- The clock increases between blocks. Buffers need not be reused. -/
def accepts (bytes : ByteArray) : Bool :=
  shape bytes && (List.range (bytes.size / 7040)).all fun b =>
    (b == 0 || decide (le64 bytes (7040*b - 440) < le64 bytes (7040*b))) &&
    blockOK (blockAt bytes b)

theorem complete {bytes : ByteArray} (ok : accepts bytes) (b : Nat)
    (bound : b < bytes.size / 7040) : blockOK (blockAt bytes b) := by
  obtain ⟨_,all⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp all b (List.mem_range.mpr bound))).2

/-- Even the final access of each checked row lies in the file. -/
theorem row_end {bytes : ByteArray} (b : Nat) (bound : b < bytes.size / 7040)
    (g : Fin 16) : 7040*b + 440*g.val + 56 + 24*16 ≤ bytes.size := by omega

theorem accepted_row {bytes : ByteArray} (ok : accepts bytes)
    (b : Nat) (bound : b < bytes.size / 7040) (g : Fin 16) :
    rowOK (blockAt bytes b g) g :=
  (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp (complete ok b bound) g (List.mem_finRange g))).1

/-- For any decoded columns that actually match this record, the worker
relation follows for their own selector. The file cannot establish the match. -/
theorem accepted_active {bytes : ByteArray} (ok : accepts bytes)
    (b : Nat) (bound : b < bytes.size / 7040) (g : Fin 16)
    {d : Columns.RowData} (gate : Columns.SelectorGates d)
    (same : Columns.project d = (blockAt bytes b g).port) :
    Worker.Active (Columns.selector d) (Columns.project d).reads (Columns.project d).writes := by
  apply (projected_iff gate).mp
  rw [same]
  exact (Bool.and_eq_true _ _ |>.mp (accepted_row ok b bound g)).2

theorem accepted_compression {bytes : ByteArray} (ok : accepts bytes)
    (b : Nat) (bound : b < bytes.size / 7040) :
    let t := path (blockAt bytes b)
    (feed (t 0).1 (t 16).1,(t 16).2) =
      (compress constants (t 0).2 (t 0).1, fun i => expanded (t 0).2 (64+i.val)) :=
  compression (complete ok b bound)

#print axioms equalWords_iff
#print axioms output_iff
#print axioms projected_iff
#print axioms valid
#print axioms checked
#print axioms step
#print axioms checked_block
#print axioms compression
#print axioms complete
#print axioms row_end
#print axioms accepted_row
#print axioms accepted_active
#print axioms accepted_compression
end V33.Group4.Replay
