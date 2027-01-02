import NativeWorkSampleCrosscheck
import NativeWorkGuestCycles
import NativeWorkMemoryCells

/-!
Registered 5757 single-block sample. Compare the independent VM's full
register and PC dump before masking, including every timestamp limb.
The suffix clock model covers only the decoded exit code. The starting
clock comes from the measured elapsed count, checked against GuestCycles.
This is not a capture from a CPU proof or a proof of compiler equivalence.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.RegisterTrace
open V33.Guest
open NC4.Sidecar (Word Words)
open NC4.Sparse (wordsOf bytesOf)
open GuestRun (Code Machine view start)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open RetainedEpilogue.Unified
attribute [local irreducible] GuestRun.step GuestRun.compile GuestRun.outputOK
  V33.Group4.Guest.accepts GuestSample.check SampleCrosscheck.check

/-- Elapsed guest cycles, including the stationary instruction. The Rust
VM starts at 4 and charges 4 per elapsed cycle. Grouped operations need
not count as one Rust outer iteration per elapsed cycle. -/
def cycles : Nat := 677131
def before : Nat := cycles - 32
def tick (n : Nat) := 4 + 4*n

/-- Register touches in the success suffix only, in issue order. An LW
also reads RAM at phase 1. ADDI reads x0 twice. JAL reads x0 at phase 1
and writes x0 at phase 2. See riscv_transpiler/src/vm/instructions,
memory, add_sub_family and jump_branch_slt_family. -/
def touches : Option RV.Instr → List (RV.Reg × Nat)
  | some (.load 4 true d b _) => [(b,0),(d,2)]
  | some (.opImm .add d 0 0) => [(0,0),(0,1),(d,2)]
  | some (.jal 0 0) => [(0,1),(0,2)]
  | _ => []

/-- Carry the latest touched timestamp, including source reads. -/
def latest (r : RV.Reg) : List (Option RV.Instr) → Nat → Option Nat → Option Nat
  | [], _, old => old
  | op :: ops, t, old =>
    latest r ops (t+4) ((touches op).foldl
      (fun acc e => if e.1 = r then some (t ||| e.2) else acc) old)

def slot (i : Fin 32) : Nat :=
  if i.val = 0 then 31 else if i.val < 10 then i.val + 19
  else if i.val < 30 then i.val - 10 else i.val - 1

def stamp (i : Fin 32) := tick (before + slot i) + 2

private theorem overwrite (r : RV.Reg) (ops : List (Option RV.Instr)) (t : Nat)
    (old : Option Nat) :
    latest r ops t old = (latest r ops t none).or old := by
  induction ops generalizing t old with
  | nil => rfl
  | cons op ops ih =>
    rw [latest,latest,ih,ih (t+4) ((touches op).foldl _ none)]
    have fold (xs : List (RV.Reg × Nat)) (a b : Option Nat) :
        xs.foldl (fun v e => if e.1 = r then some (t ||| e.2) else v) (a.or b) =
        (xs.foldl (fun v e => if e.1 = r then some (t ||| e.2) else v) a).or b := by
      induction xs generalizing a with
      | nil => rfl
      | cons x xs h =>
        simp only [List.foldl_cons]
        split
        · exact h (some _)
        · exact h a
    have step := fold (touches op) none old
    rw [show (none : Option Nat).or old = old by rfl] at step
    rw [step]
    cases latest r ops (t+4) none <;> rfl

/-- The decoded block overwrites every timestamp. The alignment and
phase-2 calculation are checked on all 32 concrete clock values. -/
theorem last_access (i : Fin 32) (old : Option Nat) :
    latest (BitVec.ofNat 5 i.val) (Exit.code.map RV.decode) (tick before) old =
      some (stamp i) := by
  have table : ∀ j : Fin 32,
      latest (BitVec.ofNat 5 j.val) (Exit.decoded Exit.moves) (tick before) none =
        some (stamp j) := by decide +kernel
  rw [Exit.exact_decode,overwrite,table]
  rfl

theorem boundary :
    tick before = 2708400 ∧ stamp 0 = 2708526 ∧
    tick cycles = 2708528 ∧ Exit.halt.toNat = 1165380 := by decide +kernel

/-- Raw LE u32s from ff09_registers.rs, registers.le32
5d8db96ed1436b1317d1e37556ca2b560bd3c1b8adcd8929aa004535f8cdc273.
This literal is independent of the derived schedule and the R8 CLI. -/
def observed : Words := [
  0x00000000, 87086, 5,  0x00000000, 87042, 5,  0x00000000, 87046, 5,
  0x00000000, 87050, 5,  0x00000000, 87054, 5,  0x00000000, 87058, 5,
  0x00000000, 87062, 5,  0x00000000, 87066, 5,  0x00000000, 87070, 5,
  0x00000000, 87074, 5,  0x86bd61c0, 86962, 5,  0xd5f69838, 86966, 5,
  0x5b742d34, 86970, 5,  0x39661fb8, 86974, 5,  0x3de83142, 86978, 5,
  0x9c2b836b, 86982, 5,  0x5aacd7e7, 86986, 5,  0x1140ee0a, 86990, 5,
  0x00000000, 86994, 5,  0x00000000, 86998, 5,  0x00000000, 87002, 5,
  0x00000000, 87006, 5,  0x00000000, 87010, 5,  0x00000000, 87014, 5,
  0x00000000, 87018, 5,  0x00000000, 87022, 5,  0x00000000, 87026, 5,
  0x00000000, 87030, 5,  0x00000000, 87034, 5,  0x00000000, 87038, 5,
  0x00000000, 87078, 5,  0x00000000, 87082, 5,  0x0011c844, 87088, 5]

/-- Only x10 through x25 come from the ABI. In particular the four
x6 loads must be accounted for separately in the execution proof. -/
def expected (i : Fin 32) : Word :=
  if 10 ≤ i.val ∧ i.val < 26 then SampleCrosscheck.cli[i.val-10]?.getD 0 else 0

/-- split_timestamp takes the entire quotient for the upper word. -/
def splitCell (v : Word) (t : Nat) : Statement.Cell :=
  ⟨v,BitVec.ofNat 32 (t % 524288),BitVec.ofNat 32 (t / 524288)⟩

def tripleWords (cell : Statement.Cell) : Words := [cell.word,cell.low,cell.high]

def flatten (v : Fin 32 → Word) (ts : Fin 32 → Nat) (pc : Word) (endTime : Nat) : Words :=
  (List.finRange 32).flatMap (fun i => tripleWords (splitCell (v i) (ts i))) ++
    tripleWords (splitCell pc endTime)

def timeOf (c : Statement.Cell) : Nat := c.low.toNat + 524288 * c.high.toNat

def canonical (c : Statement.Cell) (n : Nat) : Prop :=
  c.low.toNat < 524288 ∧ c.high.toNat < 524288 ∧ timeOf c = n

/-- Full equality before the PC timestamp is cleared for end parameters. -/
theorem buffer :
    observed = flatten expected stamp Exit.halt (tick cycles) ∧
    MemoryCells.tailOK observed = true ∧ (bytesOf observed).length = 396 ∧
    observed.drop 96 ++ List.replicate 13 0 =
      [1165380,87088,5,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

private theorem same_cell (x y : Statement.Cell)
    (h : tripleWords x = tripleWords y) : x = y := by
  cases x; cases y
  simp only [tripleWords,List.cons.injEq] at h
  obtain ⟨rfl,rfl,rfl,_⟩ := h
  rfl

theorem register (i : Fin 32) :
    MemoryCells.triple observed i.val = splitCell (expected i) (stamp i) ∧
    canonical (MemoryCells.triple observed i.val) (stamp i) := by
  have rows : ∀ j : Fin 32,
      tripleWords (MemoryCells.triple observed j.val) =
        tripleWords (splitCell (expected j) (stamp j)) ∧
      (MemoryCells.triple observed j.val).low.toNat < 524288 ∧
      (MemoryCells.triple observed j.val).high.toNat < 524288 ∧
      timeOf (MemoryCells.triple observed j.val) = stamp j := by decide +kernel
  exact ⟨same_cell _ _ (rows i).1,(rows i).2⟩

theorem pc :
    MemoryCells.triple observed 32 = splitCell Exit.halt (tick cycles) ∧
    canonical (MemoryCells.triple observed 32) (tick cycles) :=
  ⟨by rfl,by unfold canonical; decide +kernel⟩

/-- Exact file comparison includes both halves, even when adding one
radix to the low limb and subtracting one from the high preserves time. -/
def accepts (raw : Buf) : Bool := decide (wordsOf raw = some observed)

theorem accepts_iff {raw : Buf} : accepts raw = true ↔ raw = bytesOf observed := by
  rw [accepts,decide_eq_true_eq]
  exact ⟨fun h => (NC4.Sparse.bytes_words h).symm,fun h => h ▸ NC4.Sparse.words_bytes _⟩

/-- For the proof hook use the prefix of flatten_for_verification,
after any setup caps. Do not impose a size on the remaining proof. -/
def prefixOK (flat : Words) (raw : Buf) := decide (bytesOf (flat.take 99) = raw)

theorem prefix_iff {raw : Buf} (h : accepts raw = true) (flat : Words) :
    prefixOK flat raw = true ↔ ∃ suffix, flat = observed ++ suffix := by
  rw [prefixOK,decide_eq_true_eq,accepts_iff.mp h]
  constructor
  · intro eq
    have same := congrArg wordsOf eq
    rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at same
    exact ⟨flat.drop 99,by rw [← same,List.take_append_drop]⟩
  · rintro ⟨suffix,rfl⟩
    rw [show 99 = observed.length by rfl,List.take_left]

/-- For the existing 271-word Unified header only. Its setup occupies
128 words. No such offset is assumed for an unrolled multi-family stream. -/
def headerOK (hdr : Words) (raw : Buf) :=
  hdr.length == 271 && prefixOK (hdr.drop 128) raw

theorem header_cells {hdr : Words} {raw : Buf}
    (h : accepts raw = true) (ok : headerOK hdr raw = true) (i : Fin 32) :
    Statement.register hdr i.val = splitCell (expected i) (stamp i) ∧
    Statement.finalPC hdr = splitCell Exit.halt (tick cycles) := by
  obtain ⟨size,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,r,p⟩ := MemoryCells.header hdr (beq_iff_eq.mp size) i
  obtain ⟨suffix,eq⟩ := (prefix_iff h _).mp hit
  have cut : (hdr.drop 128).take 99 = observed := by
    rw [eq,show 99 = observed.length by rfl,List.take_left]
  rw [← r,← p,cut]
  exact ⟨(register i).1,pc.1⟩

/-- Only the pre-exit state is read. The x6 block is not covered by
Guest.Exit.fullOutput. Locations are byte offsets from the two pointers. -/
def source (s : RV.State) (i : Fin 32) : Word :=
  if 10 ≤ i.val ∧ i.val < 26 then Exit.readAt s 5 (BitVec.ofNat 32 (4*(i.val-10)))
  else if 26 ≤ i.val ∧ i.val < 30 then Exit.readAt s 6 (BitVec.ofNat 32 (4*(i.val-26)))
  else 0

def values (s : RV.State) (i : Fin 32) := s.getReg (BitVec.ofNat 5 i.val)

theorem source_plan (s : RV.State) (i : Fin 32) :
    values (Exit.advance Exit.moves s) i = source s i := by
  fin_cases i <;> unfold values <;> rw [Exit.readPlan _ _ _ (by rfl)] <;> rfl

/-- The zero at x0 is architectural. The register file need not preserve
a discarded link address. The terminal instruction changes its clock. -/
theorem exit_state {s t : RV.State} (entry : s.pc = Exit.enter)
    (rom : Exit.atPC s.rom Exit.enter 32 = Exit.code) (ran : Exit.run 32 s = some t) :
    Exit.stopped t ∧ values t = source s := by
  have decode : (Exit.atPC s.rom s.pc (Exit.moves.length+1)).map RV.decode =
      Exit.decoded Exit.moves := by
    rw [entry,show Exit.moves.length+1 = 32 by rfl,rom,Exit.exact_decode]
  rw [show 32 = 31+1 by rfl,Exit.run_append,Option.bind_eq_some_iff] at ran
  obtain ⟨u,pre,jump⟩ := ran
  obtain ⟨eq,loop⟩ := Exit.dispatch Exit.moves decode pre
  subst u
  have stop : Exit.stopped (Exit.advance Exit.moves s) := ⟨Exit.location s entry,loop⟩
  obtain ⟨loc,regsEq,romEq,_,_⟩ := Exit.hold stop 1 jump
  refine ⟨by unfold Exit.stopped; rw [loc,romEq]; exact stop,?_⟩
  exact funext fun i => (regsEq _).trans (source_plan s i)

/-- Pointwise schedule on the actual block read from the entry ROM. -/
def clocks (s : RV.State) (prior : Fin 32 → Nat) (i : Fin 32) :=
  (latest (BitVec.ofNat 5 i.val) ((Exit.atPC s.rom s.pc 32).map RV.decode)
    (tick before) (some (prior i))).getD (prior i)

theorem from_exit {s t : RV.State} (entry : s.pc = Exit.enter)
    (rom : Exit.atPC s.rom Exit.enter 32 = Exit.code) (ran : Exit.run 32 s = some t)
    (loads : ∀ i, source s i = expected i) :
    values t = expected ∧ Exit.fullOutput t SampleCrosscheck.batch ∧
    ∀ prior, flatten (values t) (clocks s prior) t.pc (tick cycles) = observed := by
  obtain ⟨stop,rs⟩ := exit_state entry rom ran
  have v := rs.trans (funext loads)
  refine ⟨v,⟨stop,?_,?_⟩,?_⟩
  · rw [SampleCrosscheck.statement_eq]
    funext i
    have h : ∀ j : Fin 8, expected ⟨10+j.val,by omega⟩ = regs SampleCrosscheck.statement j :=
      by decide +kernel
    exact (congrFun v ⟨10+i.val,by omega⟩).trans (h i)
  · funext i
    have h : ∀ j : Fin 8, expected ⟨18+j.val,by omega⟩ = 0 := by decide +kernel
    exact (congrFun v ⟨18+i.val,by omega⟩).trans (h i)
  · intro prior
    have ts : clocks s prior = stamp := by
      funext i
      rw [clocks,entry,rom,last_access]
      rfl
    rw [v,ts,stop.1,← buffer.1]

/-- Supply all of the R8 base-read premises, including every position
on both banks. No projected read is taken on an incomplete file. -/
theorem guest_binding {t : RV.State} (v : values t = expected)
    (out : Exit.fullOutput t SampleCrosscheck.batch) :
    SampleCrosscheck.baseRead (observed.take 96) = some (regs SampleCrosscheck.statement) ∧
    Exit.checkOutput SampleCrosscheck.job t = true ∧
    HistoryProjection.registerId t = SampleCrosscheck.expectedId := by
  apply SampleCrosscheck.of_execution out (by rfl) (by rfl)
  intro i
  have banks : ∀ j : Fin 8,
      (observed.take 96)[(10+j.val)*3]? = some (expected ⟨10+j.val,by omega⟩) ∧
      (observed.take 96)[(18+j.val)*3]? = some (expected ⟨18+j.val,by omega⟩) :=
    by decide +kernel
  rw [← v] at banks
  exact banks i

/-- Retain the state at the exit entry, rejecting any earlier stationary PC. -/
def walk (c : Code) : Nat → Machine → Option Machine
  | 0, s => some s
  | n+1, s =>
    match GuestRun.step c s with
    | none => none
    | some t => if t.pc = s.pc then none else walk c n t

variable {c : Code} {s t : Machine} {text : ByteArray} {a : GuestSample.Input}
  {log raw : Buf}

private theorem join_walk {p : Machine} {n k : Nat}
    (h : walk c n p = some s) (stop : GuestCycles.Stopped c s k t) :
    GuestRun.run c n p = some s ∧ GuestCycles.Stopped c p (n+k) t := by
  induction n generalizing p with
  | zero =>
    rw [walk,Option.some.injEq] at h
    subst p
    exact ⟨rfl,by rw [Nat.zero_add]; exact stop⟩
  | succ n ih =>
    rw [walk] at h
    split at h
    · contradiction
    · rename_i u e
      split at h
      · contradiction
      · rename_i moved
        obtain ⟨r,b⟩ := ih h
        rw [GuestRun.run,e,Nat.succ_add]
        exact ⟨r,.next e moved b⟩

private theorem stopped_scan {p : Machine} {n : Nat}
    (h : GuestCycles.Stopped c p n t) (i : Nat) :
    GuestCycles.scan c n i p = some (i+n,t) := by
  induction h generalizing i with
  | last e same => rw [GuestCycles.scan,e]; simp only [same,ite_true]
  | @next p u v n e moved tail ih =>
    rw [GuestCycles.scan,e]
    simp only [moved,ite_false,ih,Nat.succ_add,Nat.add_succ]

/-- Runtime recomputation uses the actual final state and the entry
ROM. Zero initialization here is immaterial by last_access. -/
def compareRun (u v : RV.State) (bs : Buf) : Bool :=
  decide (bs = bytesOf (flatten (values v) (clocks u (fun _ => 0)) v.pc (tick cycles)))

/-- One pass. Check the source memory before any pointers are cleared.
The test never requests the expected final state as an input. -/
def check (c : Code) (text : ByteArray) (a : GuestSample.Input) (log raw : Buf) :
    Option (Machine × Machine) := do
  let _ ← SampleCrosscheck.check c.image text a log
  let ws ← wordsOf a.tape
  let u ← walk c before (start ws)
  let (n,v) ← GuestCycles.scan c 32 0 u
  if u.pc = Exit.enter ∧ n = 32 ∧ v.tape.isEmpty = true ∧
      (∀ i, source (view c.image u) i = expected i) ∧
      compareRun (view c.image u) (view c.image v) raw = true
    then some (u,v) else none

attribute [local irreducible] walk GuestCycles.scan GuestRun.run Exit.run

/-- Trace from boot to the exact pre-exit state, then through the
stationary jump. The final output and all 99 raw words are conclusions. -/
theorem verified (ok : check c text a log raw = some (s,t)) :
    ∃ ws report, wordsOf a.tape = some ws ∧ ws.length = 3886 ∧
    GuestCycles.execute c text cycles a = some (cycles,report) ∧ report.b = SampleCrosscheck.batch ∧
    GuestCycles.Stopped c (start ws) cycles t ∧ t.tape = [] ∧
    Exit.run before (Exit.boot c.image ws) = some (view c.image s) ∧
    s.pc = Exit.enter ∧ source (view c.image s) = expected ∧
    Exit.run 32 (view c.image s) = some (view c.image t) ∧
    values (view c.image t) = expected ∧ Exit.fullOutput (view c.image t) SampleCrosscheck.batch ∧
    raw = bytesOf observed ∧
    ∀ prior, flatten (values (view c.image t)) (clocks (view c.image s) prior)
      t.pc (tick cycles) = observed := by
  unfold check at ok
  obtain ⟨⟨f,rest⟩,sample,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ws,tape,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,prefixRun,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n,v⟩,hit,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨⟨entry,rfl,empty,loads,cmp⟩,eq⟩ := h
  cases eq
  have inv := SampleCrosscheck.evidence sample
  have imageOK := (HistoryProjection.inspect_sound inv.2.2.2.2.1).1
  simp only [HistoryProjection.imageOK,Bool.and_eq_true,beq_iff_eq] at imageOK
  have size := SampleCrosscheck.tape_fields sample
  dsimp only at size
  have len : ws.length = 3886 := by rw [Option.some.inj (tape.symm.trans size.1)]; exact size.2.1
  have stop : GuestCycles.Stopped c s 32 t := (GuestCycles.scanned hit).2.2
  obtain ⟨first,full⟩ := join_walk prefixRun stop
  rw [show before + 32 = cycles by rfl] at full
  have pre : Exit.run before (Exit.boot c.image ws) = some (view c.image s) := by
    rw [← GuestRun.from_boot c,first]; rfl
  have last : Exit.run 32 (view c.image s) = some (view c.image t) := by
    rw [← GuestRun.run_exact,GuestCycles.stopped_run stop]; rfl
  obtain ⟨valuesEq,out,flat⟩ := from_exit entry imageOK.2 last loads
  have fields := SampleCrosscheck.sample sample
  have exec : GuestCycles.execute c text cycles a =
      some (cycles,⟨SampleCrosscheck.batch,f,rest⟩) := by
    rw [GuestCycles.execute,ite_eq_left inv.1,fields.1]
    simp only [Option.bind_eq_bind,Option.bind_some,tape,stopped_scan full,Nat.zero_add,
      empty,fields.2.1,GuestRun.output_iff.mpr out,Bool.true_and,ite_true]
  have bytes := of_decide_eq_true cmp
  change raw = bytesOf (flatten _ (clocks (view c.image s) _) _ _) at bytes
  rw [flat] at bytes
  exact ⟨ws,_,tape,len,exec,rfl,full,List.isEmpty_iff.mp empty,pre,entry,funext loads,
    last,valuesEq,out,bytes,flat⟩

/-- Also work backwards from the recorded PC clock. There is no need to
infer an unobserved prefix clock from the behavior of other opcodes. -/
theorem measured (i : Fin 32) (old : Nat) :
    let finish := timeOf (MemoryCells.triple observed 32)
    let touch := timeOf (MemoryCells.triple observed i.val)
    (finish - 4) / 4 = cycles ∧ finish - 4*32 = tick before ∧
    latest (BitVec.ofNat 5 i.val) (Exit.code.map RV.decode) (finish - 4*32) (some old) =
      some touch := by
  dsimp only
  rw [pc.2.2.2,(register i).2.2.2]
  exact ⟨rfl,rfl,last_access _ _⟩

/-- An actual proof-side prefix comparison is the extra input to this
join. It is not implied by the independent register dump. -/
theorem proof_join (ok : check c text a log raw = some (s,t)) {flat : Words}
    (hook : prefixOK flat raw = true) :
    SampleCrosscheck.baseRead (flat.take 96) = some (regs SampleCrosscheck.statement) ∧
    Exit.checkOutput SampleCrosscheck.job (view c.image t) = true ∧
    HistoryProjection.registerId (view c.image t) = SampleCrosscheck.expectedId ∧
    ∀ prior, flat.take 99 = flatten (values (view c.image t))
      (clocks (view c.image s) prior) t.pc (tick cycles) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v,out,bytes,all⟩ := verified ok
  obtain ⟨suffix,rfl⟩ := (prefix_iff (accepts_iff.mpr bytes) flat).mp hook
  obtain ⟨read,job,idEq⟩ := guest_binding v out
  have cut : (observed ++ suffix).take 99 = observed := by
    rw [show 99 = observed.length by rfl,List.take_left]
  have first : (observed ++ suffix).take 96 = observed.take 96 := by
    have eq := congrArg (List.take 96) cut
    rw [List.take_take,show min 96 99 = 96 by rfl] at eq
    exact eq
  rw [first,cut]
  exact ⟨read,job,idEq,fun prior => (all prior).symm⟩

theorem reject_other (bad : raw ≠ bytesOf observed) : check c text a log raw = none := by
  cases h : check c text a log raw with
  | none => rfl
  | some pair =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,bytes,_⟩ := verified h
    exact False.elim (bad bytes)

/-- A noncanonical split with the same recombined x0 time, and a
mistaken use of the end-parameter mask in the raw PC record. -/
theorem controls :
    let shifted := (observed.set 1 (87086+524288)).set 2 4
    let masked := (observed.set 97 0).set 98 0
    timeOf (MemoryCells.triple shifted 0) = stamp 0 ∧
    prefixOK shifted (bytesOf observed) = false ∧
    prefixOK masked (bytesOf observed) = false ∧
    prefixOK (observed.take 98) (bytesOf observed) = false ∧
    prefixOK (observed ++ [7]) (bytesOf observed) = true := by decide +kernel

private def readBytes (file : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec

/-- Read-only client. Pin the registered image and text with the
supplemental check.py hashes. In a client importing this module use
  open Ledger.NativeAdaptiveOracle.Blocks.Concrete.RegisterTrace
  #eval regress "round11/distribution/app.bin" "round11/distribution/app.text"
    "round11/fields" "round11/logs/cli-run.log" "round14/registers.le32"
Run at the capture root with lean -j1 -s524288 -DwarningAsError=true.
Repeat the byte comparison on every single-byte position (one bit
flipped at a time), a short dump, a long dump and a noncanonical split.
The VM is executed only once. -/
def regress (image text dir cliLog capture : System.FilePath) : IO Bool := do
  let img ← IO.FS.readBinFile image
  let code ← IO.FS.readBinFile text
  let input ← SampleCrosscheck.load dir
  let resultLog ← readBytes cliLog
  let bs ← readBytes capture
  let c := GuestRun.compile img
  let some (u,v) := check c code input resultLog bs | return false
  let some flat := wordsOf bs | return false
  let same := compareRun (view c.image u) (view c.image v)
  unless accepts bs && prefixOK flat bs && bs.length == 396 do return false
  unless v.pc == Exit.halt && v.tape.isEmpty && GuestRun.outputOK c v input.host do return false
  for (b,i) in bs.zipIdx do
    let wrong := bs.set i (b ^^^ 1)
    if same wrong || accepts wrong then return false
  let shifted := (flat.set 1 (87086+524288)).set 2 4
  for wrong in [bs.take 395,bs ++ [0],bytesOf shifted] do
    if same wrong || accepts wrong then return false
  return !prefixOK shifted bs && !prefixOK ((flat.set 97 0).set 98 0) bs &&
    !prefixOK (flat.take 98) bs && prefixOK (flat ++ [7]) bs

#print axioms cycles
#print axioms before
#print axioms tick
#print axioms touches
#print axioms latest
#print axioms slot
#print axioms stamp
#print axioms last_access
#print axioms boundary
#print axioms observed
#print axioms expected
#print axioms splitCell
#print axioms tripleWords
#print axioms flatten
#print axioms timeOf
#print axioms canonical
#print axioms buffer
#print axioms register
#print axioms pc
#print axioms accepts
#print axioms accepts_iff
#print axioms prefixOK
#print axioms prefix_iff
#print axioms headerOK
#print axioms header_cells
#print axioms source
#print axioms values
#print axioms source_plan
#print axioms exit_state
#print axioms clocks
#print axioms from_exit
#print axioms guest_binding
#print axioms walk
#print axioms compareRun
#print axioms check
#print axioms verified
#print axioms measured
#print axioms proof_join
#print axioms reject_other
#print axioms controls
#print axioms regress
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.RegisterTrace
