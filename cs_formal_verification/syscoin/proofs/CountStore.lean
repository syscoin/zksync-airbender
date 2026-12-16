import CountFinish
import Proven.ISA.RV.Step

/-!
SYSCOIN. The next four instructions read independent words, then `sw`
writes x10 to the slot that held the unpacked milestone. The first load of
the finish window already requires this word to be aligned and readable.
Only the lower RAM bound remains for the write. No separation is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace V33.Counter.Image.Program
open RV Block
open Guest.Exit (atPC)

def destination (p : Program) (s : State) := s.getReg p.source + (p.offset + 12)

def storeWords : Program → List Word
  | .unified => [0x030ba583,0x034ba683,0x038ba703,0x03cba783,0x04abae23]
  | .bridge  => [0x450e2583,0x454e2683,0x458e2703,0x45ce2783,0x46ae2e23]

def storeLoaded (p : Program) (rom : Word → BitVec 8) : Bool :=
  atPC rom p.stop 5 == p.storeWords

private def four (p : Program) : List Move :=
  let a := p.offset - 32
  [.load 11 p.source a, .load 13 p.source (a+4),
   .load 14 p.source (a+8), .load 15 p.source (a+12)]

private def sw (p : Program) : Instr := .store 4 10 p.source (p.offset + 12)

theorem decodedStore (p : Program) :
    p.storeWords.map RV.decode =
      (four p).map (fun m => some m.instr) ++ [some (sw p)] := by cases p <;> rfl

private theorem preserved (p : Program) (s : State) :
    (result p.ops s).getReg p.source = s.getReg p.source := by
  cases p <;> simp (config := { decide := true }) only
    [source,ops,↓reduceIte,List.nil_append,List.cons_append,
     Block.result.eq_1,Block.result.eq_2,Move.act,next_r,r_set]

private theorem access {x a b : Word}
    (h : aligned (x + a) 4) (ha : aligned a 4) (hb : aligned b 4) :
    aligned (x + b) 4 ∧ readable (x + b) 4 := by
  unfold aligned readable RAM_END at *
  rw [BitVec.toNat_add] at h
  rw [BitVec.toNat_add]
  omega

private theorem passFour (p : Program) (s : State) (h : aligned (p.destination s) 4) :
    pass (four p) s = true := by
  unfold destination at h
  cases p <;>
    simp (config := { decide := true }) only
      [four,source,Block.pass.eq_1,Block.pass.eq_2,Move.ok,Move.act,next_r,r_set,
       Bool.and_eq_true,decide_eq_true_eq,and_true]
  all_goals
    refine ⟨access h ?_ ?_,access h ?_ ?_,access h ?_ ?_,access h ?_ ?_⟩ <;> decide +kernel

private theorem fetch {p : Program} {s : State}
    (pc : s.pc = p.stop) (image : p.storeLoaded s.rom = true) :
    code s.rom s.pc (four p) ∧ RV.decode (read s.rom (p.stop + 16) 4) = some (sw p) := by
  have d := congrArg (List.map RV.decode) (eq_of_beq image)
  rw [decodedStore] at d
  rw [pc]
  cases p <;>
    simp only [code, four, List.length_cons, List.length_nil, atPC, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true] at d ⊢
  all_goals exact ⟨⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1⟩,d.2.2.2.2⟩

private def saved (p : Program) (s : State) : State :=
  ((result (four p) s).store (p.destination s) (s.getReg 10) 4).nextInstr

private theorem storeStep (p : Program) (s : State)
    (pc : s.pc = p.stop) (image : p.loaded s.rom = true)
    (tail : p.storeLoaded s.rom = true) (al : aligned (p.destination s) 4)
    (bound : readable (p.destination s) 4) :
    RV.run 5 s = if ROM_END ≤ (p.destination s).toNat then some (saved p s) else none := by
  obtain ⟨f,g⟩ := fetch pc tail
  have valid : Block.valid p.bad (four p) s.pc = true := by
    rw [pc]; cases p <;> decide +kernel
  have trap : RV.decode (read s.rom p.bad 4) = none := by
    simp only [loaded, Bool.and_eq_true, beq_iff_eq] at image
    rw [image.2]; rfl
  let t := result (four p) s
  have first : RV.run 4 s = some t := by
    have h := Block.correct _ _ _ valid f trap
    rw [passFour p s al, ite_eq_left rfl] at h
    exact h
  have flags : t.pc = p.stop + 16 ∧ t.rom = s.rom ∧ t.getReg p.source = s.getReg p.source ∧
      t.getReg 10 = s.getReg 10 := by
    dsimp [t]
    cases p <;> simp (config := {decide := true}) only
      [four, source, result.eq_1, result.eq_2, Move.act, next_r, r_set, next_pc, set_pc,
       next_rom, set_rom, pc, ↓reduceIte, and_true]
  have validPC : t.pc.toNat % 4 = 0 ∧ t.pc.toNat + 4 ≤ ROM_END := by
    rw [flags.1]; cases p <;> decide +kernel
  rw [show 5 = 4 + 1 from rfl,run_add,first,Option.bind_some,run,step,
      ite_eq_left validPC,flags.1,flags.2.1,g,Option.bind_some]
  unfold sw
  rw [exec,flags.2.2.1,flags.2.2.2]
  change (if aligned (p.destination s) 4 ∧ writable (p.destination s) 4 then
    some (saved p s) else none).bind (RV.run 0) = _
  have guard : (aligned (p.destination s) 4 ∧ writable (p.destination s) 4) ↔
      ROM_END ≤ (p.destination s).toNat := ⟨fun h => h.2.1,fun h => ⟨al,h,bound⟩⟩
  by_cases lo : ROM_END ≤ (p.destination s).toNat
  · rw [ite_eq_left (guard.mpr lo),ite_eq_left lo]; rfl
  · rw [ite_eq_right (mt guard.mp lo),ite_eq_right lo]; rfl

private theorem prefixReady {p : Program} {s t : State} (entry : s.pc = p.start)
    (image : p.loaded s.rom = true) (ok : RV.run p.ops.length s = some t) :
    p.destination t = p.destination s ∧ aligned (p.destination s) 4 ∧
      readable (p.destination s) 4 := by
  rw [p.execute entry image,branches] at ok
  split at ok
  · rename_i h
    cases ok
    have first := (Bool.and_eq_true_iff.mp h).1
    simp only [loads, Bool.and_eq_true, and_assoc] at first
    have accessible : ready s p.source (p.offset+12) = true := first.1
    rw [ready,decide_eq_true_eq] at accessible
    exact ⟨by rw [destination,destination,preserved],accessible⟩
  contradiction

/-- The RAM check is necessary even for a successful counter finish. A
load from ROM can supply the input word but a store to ROM has no successor. -/
theorem storeAfter (p : Program) {s t : State} (entry : s.pc = p.start)
    (image : p.loaded s.rom = true) (tail : p.storeLoaded s.rom = true)
    (ok : RV.run p.ops.length s = some t) :
    if ROM_END ≤ (p.destination s).toNat then
      ∃ u, RV.run (p.ops.length + 5) s = some u ∧ u.pc = p.stop + 20 ∧
        u.rom = s.rom ∧ u.input = s.input ∧
        u.mem = write s.mem (p.destination s) (t.getReg 10) 4 ∧
        read u.loadView (p.destination s) 4 = t.getReg 10
    else RV.run (p.ops.length + 5) s = none := by
  obtain ⟨loc,al,bound⟩ := prefixReady entry image ok
  obtain ⟨pc,mem,input,rom⟩ := p.exits entry image ok
  have last := storeStep p t pc (rom ▸ image) (rom ▸ tail) (loc ▸ al) (loc ▸ bound)
  rw [loc] at last
  rw [run_add,ok,Option.bind_some,last]
  split
  · rename_i lo
    let u := saved p t
    have eq : u.mem = write s.mem (p.destination s) (t.getReg 10) 4 := by
      rw [← loc,← mem]; rfl
    refine ⟨u,rfl,?_,rom,input,eq,?_⟩
    · simp only [u,saved,four,result.eq_1,result.eq_2,Move.act,next_pc,set_pc,store_pc,
        pc,BitVec.add_assoc]
      rfl
    · rw [read_loadView_ram u _ 4 lo bound,eq,read_write_same4]
  · rfl

theorem storeReadback (p : Program) {s : State} (entry : s.pc = p.start)
    (image : p.loaded s.rom = true) (tail : p.storeLoaded s.rom = true) :
    (RV.run (p.ops.length + 5) s).map (fun u => read u.loadView (p.destination s) 4) =
      if ROM_END ≤ (p.destination s).toNat then
        (RV.run p.ops.length s).map (fun t => t.getReg 10)
      else none := by
  cases ok : RV.run p.ops.length s with
  | none => rw [run_add,ok]; simp
  | some t =>
    have done := p.storeAfter entry image tail ok
    split at done
    · rename_i lo
      obtain ⟨u,h,_,_,_,_,value⟩ := done
      rw [h,ite_eq_left lo,Option.map_some,Option.map_some,value]
    · rename_i hi
      rw [done,ite_eq_right hi]; rfl

#print axioms decodedStore
#print axioms storeAfter
#print axioms storeReadback
end V33.Counter.Image.Program
