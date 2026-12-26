import GuestData

/-!
SYSCOIN. A concrete boundary inside the selected guest. The instruction
and size checks select the execution slice. External file hashes select
the release artifact, not the arbitrary input tape.
-/
set_option autoImplicit false
set_option maxRecDepth 6144
set_option maxHeartbeats 1000000
namespace V33.Guest.Boot
open RV V33.Guest.Exit NativeChain NativeChain.Boundary

def layoutOK (image : ByteArray) : Bool :=
  let rom := Group4.Guest.rom image
  image.size == baseROM + 4*dataWords &&
    loaded rom startup && loaded rom bulk && loaded rom remainder

abbrev initSteps : Nat := 75698

def initialized (image : ByteArray) (tape : List Word) : State :=
  (Exit.run initSteps (boot image tape)).getD (boot image tape)

/-- The endpoint precedes the restore of the memcpy stack frame. -/
structure Initialized (image : ByteArray) (tape : List Word) (s : State) : Prop where
  pc : s.pc = 0x11d0bc
  copied : Copied image tape dataWords s

variable {image : ByteArray} {tape : List Word}
theorem relocate_all (ok : layoutOK image) (tape : List Word) :
    Exit.run initSteps (boot image tape) = some (initialized image tape) ∧
    Initialized image tape (initialized image tape) := by
  simp only [layoutOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,p⟩,q⟩,r⟩ := ok
  obtain ⟨s,complete,mark⟩ := bulk_copy q tape 2100 (by decide)
  have m : Mark image tape 33600 0x11c9e4 s := mark
  have tail := residual_done s image
  rw [setup_eq m] at tail
  have matchPC : loaded s.rom remainder := by rw [m.copied.rom]; exact r
  have total : Exit.run initSteps (boot image tape) = some (residual s image) :=
    run_join (start image tape p) (run_join complete (replay_run matchPC tail))
  have atEnd : initialized image tape = residual s image := by rw [initialized,total]; rfl
  rw [atEnd]
  have pc := residual_pc s image
  have rom := (run_rom (replay_run matchPC tail)).trans m.copied.rom
  have tapeEq := residual_input s image
  have states := installed m.copied 14 (by decide)
  have done : Copied image tape dataWords (residual s image) := by
    apply states.transfer _ _ (residual_memory s image)
    · rw [states.rom,rom]
    · rw [states.input,tapeEq,m.copied.input]
  exact ⟨total,pc,done⟩

theorem bytes (ok : layoutOK image) {j : Nat} (index : j < 134456) :
    let s := initialized image tape
    ∃ valid : baseROM+j < image.size,
      s.mem (BitVec.ofNat 32 (baseRAM+j)) = image[baseROM+j].toBitVec := by
  have mem := (relocate_all ok tape).2.copied.byte (j := j) index
  have eq : image.size = baseROM + 4*dataWords :=
    eq_of_beq ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1).1
  have bound : baseROM+j < image.size := by rw [eq]; unfold dataWords; omega
  refine ⟨bound,?_⟩
  rw [mem,Group4.Guest.rom]
  have addr : (BitVec.ofNat 32 (baseROM+j)).toNat = baseROM+j := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; unfold baseROM; omega
  simp only [addr,dite_eq_left bound]

theorem carrier (ok : layoutOK image) {raw : Buf}
    (parsed : NC4.Sparse.wordsOf raw = some tape) :
    let s := initialized image tape
    NC4.Sparse.bytesOf s.input = raw ∧
      (∀ other, NC4.Sparse.bytesOf other = raw → other = s.input) := by
  dsimp only
  rw [(relocate_all ok tape).2.copied.input]
  refine ⟨NC4.Sparse.bytes_words parsed,?_⟩
  intro other same
  rw [← same,NC4.Sparse.words_bytes,Option.some.injEq] at parsed
  exact parsed

/-- The still unproved execution obligation starts at this specific machine
state after relocation. The middle cannot select a different initialized
state, memory or tape. The budget includes initialization and the exit tail. -/
def Middle (c : Checks) (app : Digest) (image : ByteArray) (budget : Nat) : Prop :=
  ∀ (l : Layer) (x : Hash), l.program = app → shape .app l →
    c.verified .app l none (regs x) →
    ∃ tape steps s, initSteps + steps + 31 ≤ budget ∧
      Exit.run steps (initialized image tape) = some s ∧ s.pc = enter ∧
      (s.getReg 5).toNat % 4 = 0 ∧ (s.getReg 6).toNat % 4 = 0 ∧
      bytesAt s 0 = x ∧ bytesAt s 32 = (fun _ => 0)

theorem after_init {c : Checks} {app : Digest} {budget : Nat}
    (ok : layoutOK image) (h : Middle c app image budget) :
    ExtractPrefix c app image budget := by
  intro l x selected shapeOf valid
  obtain ⟨tape,n,s,bound,steps,pc,h5,h6,data,pad⟩ := h l x selected shapeOf valid
  exact ⟨⟨tape,initSteps+n,s,run_join (relocate_all ok tape).1 steps,pc,h5,h6,data,pad⟩,bound⟩

#print axioms relocate_all
#print axioms bytes
#print axioms carrier
#print axioms after_init
end V33.Guest.Boot
