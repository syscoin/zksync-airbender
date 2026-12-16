import SHA4Guest
import Proven.Trace.RVPooledRow
import Proven.Delegation.RVCallHistory

/-!
SYSCOIN. Start with independently supplied register reads and RAM reads/writes.
A realized RVHistory of the 27 events determines the affected words and the
unchanged part of the byte state. Equal-clock ports may be permuted. The
history does not itself verify the clock, extract the worker constraints, or
show that the projected events came from an accepted row.
-/
set_option autoImplicit false

namespace V33.Group4.Ports

open Airbender Airbender.Trace Airbender.Trace.Proofs
open Execution

structure PortRow where
  x10 : RV.Word
  x11 : RV.Word
  x12 : RV.Word
  reads : SHA4.Caller.Words
  writes : SHA4.Caller.Words

inductive Port where
  | x10 | x11 | x12 | ram (i : Fin 24)
  deriving DecidableEq

/-- Physical order before reversing for the history convention. -/
def physical : List Port :=
  [.x10, .ram 0, .ram 1, .ram 2, .ram 3, .ram 4, .ram 5, .ram 6, .ram 7,
   .x11, .ram 8, .ram 9, .ram 10, .ram 11, .ram 12, .ram 13, .ram 14, .ram 15,
   .ram 16, .ram 17, .ram 18, .ram 19, .ram 20, .ram 21, .ram 22, .ram 23, .x12]

theorem complete (k : Port) : k ∈ physical := by
  cases k with
  | ram i => exact (by decide : ∀ j : Fin 24, Port.ram j ∈ physical) i
  | _ => decide

theorem once : physical.Nodup := by decide

namespace PortRow

def layout (r : PortRow) : SHA4.Caller.Layout := ⟨r.x10.toNat, r.x11.toNat⟩

def cell (r : PortRow) : Port → Cell
  | .x10 => .register 10
  | .x11 => .register 11
  | .x12 => .register 12
  | .ram i => History.ramCell r.layout i

def old (r : PortRow) : Port → RV.Word
  | .x10 => r.x10
  | .x11 => r.x11
  | .x12 => r.x12
  | .ram i => r.reads i

/-- Each register port is read-only. An unchanged RAM word still has an event. -/
def new (r : PortRow) : Port → RV.Word
  | .ram i => r.writes i
  | .x10 => r.old .x10
  | .x11 => r.old .x11
  | .x12 => r.old .x12

def event (r : PortRow) (time : Nat) (k : Port) : MemoryAccess :=
  (time + 1, (r.cell k).addressCode, History.pack (r.old k), History.pack (r.new k))

def cells (r : PortRow) := physical.map r.cell

def events (r : PortRow) (time : Nat) := physical.reverse.map (r.event time)

end PortRow

variable {r : PortRow} {limit time : Nat} {s t : RV.State}
  {cells : List Cell} {es : List MemoryAccess}

theorem size (row : PortRow) (time : Nat) : (row.events time).length = 27 := by
  rw [PortRow.events, List.length_map, List.length_reverse]
  rfl

theorem cell_inj (v : SHA4.Caller.Valid r.layout RV.ROM_END limit) :
    Function.Injective r.cell := by
  intro i j h
  cases i <;> cases j <;> simp [PortRow.cell, History.ramCell] at h ⊢
  apply SHA4.Caller.distinct v
  simpa only [ptr_exact v] using congrArg BitVec.toNat h

theorem unique (v : SHA4.Caller.Valid r.layout RV.ROM_END limit) (time : Nat) :
    ((r.events time).map fun e => e.2.1).Nodup := by
  rw [PortRow.events, List.map_map]
  exact List.Nodup.map (fun _ _ h => cell_inj v (cell_address_injective h))
    (List.nodup_reverse.mpr once)

private theorem aligned (v : SHA4.Caller.Valid r.layout RV.ROM_END limit) :
    ∀ c ∈ r.cells, c.Aligned := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  cases k with
  | ram i =>
    change (ptr r.layout i).toNat % 4 = 0
    rw [ptr_exact v]
    exact (SHA4.Caller.in_ram v i).1
  | _ => trivial

private theorem readable (v : SHA4.Caller.Valid r.layout RV.ROM_END limit) (i : Fin 24) :
    RV.readable (ptr r.layout i) 4 := by
  unfold RV.readable RV.RAM_END
  rw [ptr_exact v]
  have := (SHA4.Caller.in_ram v i).2.2.2
  omega

private theorem noZero (r : PortRow) (k : Port) :
    (r.cell k).addressCode ≠ (Cell.register 0).addressCode := by
  intro h
  have e := cell_address_injective h
  cases k <;> simp [PortRow.cell, History.ramCell] at e

private theorem occurs (ports : es.Perm (r.events time)) (k : Port) : r.event time k ∈ es :=
  ports.mem_iff.mpr (List.mem_map.mpr ⟨k, List.mem_reverse.mpr (complete k), rfl⟩)

/-- Restrict the potentially global cell domain to the physical ports. -/
private theorem restrict (hist : RVHistory cells es s t)
    (sub : ∀ e ∈ es, e ∈ r.events time) : RVHistory r.cells es s t := by
  induction hist with
  | nil => exact .nil _
  | @cons e rest before middle after past c member code read write ih =>
    refine .cons (ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))) c ?_ code read write
    obtain ⟨k, _, hk⟩ := List.mem_map.mp (sub e List.mem_cons_self)
    subst e
    exact List.mem_map.mpr ⟨k, complete k, (cell_address_injective code).symm⟩

theorem observations (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time)) (k : Port) :
    (r.cell k).readRV s = some (r.old k) ∧ (r.cell k).readRV t = some (r.new k) := by
  have nz : ∀ e ∈ es, e.2.1 ≠ (Cell.register 0).addressCode := by
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (ports.mem_iff.mp he)
    exact noZero r i
  have nd := (ports.map (fun e => e.2.1)).nodup_iff.mpr (unique v time)
  obtain ⟨c, _, code, read, write⟩ := Airbender.Delegation.Proofs.rv_atomic_observations
    (restrict hist (fun _ => ports.mem_iff.mp)) (aligned v) nz nd _ (occurs ports k)
  have eq : c = r.cell k := cell_address_injective code
  subst c
  simp only [PortRow.event, History.unpack] at read write
  exact ⟨read, write⟩

theorem arguments (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time)) :
    s.getReg 10 = r.x10 ∧ s.getReg 11 = r.x11 ∧ s.getReg 12 = r.x12 := by
  exact ⟨Option.some.inj (observations v hist ports .x10).1,
    Option.some.inj (observations v hist ports .x11).1,
    Option.some.inj (observations v hist ports .x12).1⟩

theorem parameters (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time)) :
    layout s = r.layout ∧ groupId s = r.x12.toNat := by
  obtain ⟨h10,h11,h12⟩ := arguments v hist ports
  simp only [layout, PortRow.layout, groupId, h10, h11, h12, and_self]

theorem buffers (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time)) :
    words (layout s) s = r.reads ∧ words (layout s) t = r.writes := by
  rw [(parameters v hist ports).1]
  have both (i : Fin 24) : words r.layout s i = r.reads i ∧ words r.layout t i = r.writes i := by
    have o := observations v hist ports (.ram i)
    rw [PortRow.cell, History.ramCell, readRV_ram s (readable v i), readRV_ram t (readable v i),
      Option.some.injEq, Option.some.injEq] at o
    exact o
  exact ⟨funext fun i => (both i).1, funext fun i => (both i).2⟩

private theorem unchanged (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (sub : ∀ e ∈ es, e ∈ r.events time) :
    t.pc = s.pc ∧ t.regFile = s.regFile ∧ t.rom = s.rom ∧ t.input = s.input ∧
    ∀ b, OutsideBytes r.layout b → t.mem b = s.mem b := by
  induction hist with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | @cons e rest before middle after past c member code read write ih =>
    have prev := ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
    obtain ⟨k, _, hk⟩ := List.mem_map.mp (sub e List.mem_cons_self)
    subst e
    have hc : c = r.cell k := cell_address_injective code
    subst c
    simp only [PortRow.event, History.unpack] at read write
    cases k with
    | x10 | x11 | x12 =>
      rw [PortRow.new, Cell.applyRV, ite_eq_left read] at write
      cases Option.some.inj write
      exact prev
    | ram i =>
      rw [PortRow.cell, History.ramCell, History.apply_word (readable v i)] at write
      cases Option.some.inj write
      obtain ⟨pc, reg, rom, input, outside⟩ := prev
      refine ⟨pc, reg, rom, input, fun b hb => ?_⟩
      refine Eq.trans (RV.write_outside _ (ptr r.layout i) _ b 4 ?_ ?_) (outside b hb)
      · rw [ptr_exact v]; exact hb i
      · rw [ptr_exact v]; have := (SHA4.Caller.in_ram v i).2.2.2; omega

theorem frame (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time)) :
    Frame s t.nextInstr := by
  obtain ⟨pc, reg, rom, input, outside⟩ := unchanged v hist (fun _ => ports.mem_iff.mp)
  rw [(parameters v hist ports).1.symm] at outside
  exact ⟨congrArg (fun a : RV.Word => a + 4) pc, reg, rom, input, outside⟩

variable {sel : Nat → Bool}

theorem admissible (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time))
    (hr : SHA4.Worker.Select sel (r.x12.toNat % 65536) (r.x12.toNat / 65536)) :
    allowed s limit := by
  obtain ⟨hl,hg⟩ := parameters v hist ports
  obtain ⟨hi,lo,_⟩ := SHA4.Selected.selectedWords ((SHA4.Worker.select_iff _ _ _).mp hr)
  unfold allowed
  rw [hl, hg]
  exact ⟨by omega, v⟩

/-- For this independently realized slice the worker relation is necessary
and sufficient for the supplied post-state, with the PC increment explicit. -/
theorem projected_iff (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time))
    (hh : hit full s s.pc)
    (hr : SHA4.Worker.Select sel (r.x12.toNat % 65536) (r.x12.toNat / 65536)) :
    step limit s = some t.nextInstr ↔ SHA4.Worker.Active sel r.reads r.writes := by
  have id := (Nat.mod_add_div r.x12.toNat 65536).trans (parameters v hist ports).2.symm
  obtain ⟨old, new⟩ := buffers v hist ports
  change words (layout s) t.nextInstr = r.writes at new
  rw [step_iff hh (admissible v hist ports hr) hr id, old, new, and_iff_right (frame v hist ports)]

theorem projected_step (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells es s t) (ports : es.Perm (r.events time))
    (hh : hit full s s.pc)
    (hr : SHA4.Worker.Select sel (r.x12.toNat % 65536) (r.x12.toNat / 65536))
    (active : SHA4.Worker.Active sel r.reads r.writes) :
    step limit s = some t.nextInstr :=
  (projected_iff v hist ports hh hr).mpr active

/-- In a larger reverse-chronological data history the CPU supplies the PC.
Extract the two actual boundary states. Their register and byte memories
are retained exactly when setting that PC. -/
theorem slice {earlier later : List MemoryAccess} {pc : PC}
    (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells (later ++ es ++ earlier) s t) (ports : es.Perm (r.events time))
    (hh : hit full s pc)
    (hr : SHA4.Worker.Select sel (r.x12.toNat % 65536) (r.x12.toNat / 65536)) :
    ∃ b a, RVHistory cells earlier s b ∧ RVHistory cells es b a ∧ RVHistory cells later a t ∧
      (step limit { b with pc := pc } = some ({ a with pc := pc } : RV.State).nextInstr ↔
        SHA4.Worker.Active sel r.reads r.writes) := by
  obtain ⟨b, past, rest⟩ := rv_history_append.mp hist
  obtain ⟨a, segment, future⟩ := rv_history_append.mp rest
  have fetch : hit full { b with pc := pc } pc := by
    change hit full b pc = true
    unfold hit
    rw [rvWriteHistory_rom past.writes]
    exact hh
  exact ⟨b, a, past, segment, future, projected_iff v (rv_history_with_pc segment pc) ports fetch hr⟩

/-- Static site membership supplies the fetch condition for a loaded guest.
Dynamic row selection and the contiguous history slice remain premises. -/
theorem guest_slice {earlier later : List MemoryAccess} {pc : PC} {bin text : ByteArray}
    (ok : Guest.accepts bin text) (loaded : s.rom = Guest.rom bin) (member : pc ∈ sites)
    (v : SHA4.Caller.Valid r.layout RV.ROM_END limit)
    (hist : RVHistory cells (later ++ es ++ earlier) s t) (ports : es.Perm (r.events time))
    (hr : SHA4.Worker.Select sel (r.x12.toNat % 65536) (r.x12.toNat / 65536))
    (active : SHA4.Worker.Active sel r.reads r.writes) :
    ∃ b a, RVHistory cells earlier s b ∧ RVHistory cells es b a ∧ RVHistory cells later a t ∧
      step limit { b with pc := pc } = some ({ a with pc := pc } : RV.State).nextInstr := by
  rw [← Guest.inventory ok loaded] at member
  obtain ⟨b,a,past,segment,future,eq⟩ := slice v hist ports (List.mem_filter.mp member).2 hr
  exact ⟨b,a,past,segment,future,eq.mpr active⟩

#print axioms complete
#print axioms once
#print axioms size
#print axioms cell_inj
#print axioms unique
#print axioms observations
#print axioms arguments
#print axioms parameters
#print axioms buffers
#print axioms frame
#print axioms admissible
#print axioms projected_iff
#print axioms projected_step
#print axioms slice
#print axioms guest_slice

end V33.Group4.Ports
