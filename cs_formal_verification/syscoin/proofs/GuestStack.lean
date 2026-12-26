import GuestInit
import Proven.KernelRfl

/-!
SYSCOIN. Extend the existing relocation cut. Every RAM read in the
return path either sees the verified startup stack or follows an
intervening store. Leave the copied data and every other register intact.
-/
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 1200000

namespace V33.Guest.Boot
open RV V33.Guest.Exit

def normalize (s : State) : State := { s with
  pc := 0x11d0bc
  regFile := fun i => if i = 2 then 0x23fffc0 else s.regFile i
  mem := fun a => if a.toNat < baseRAM then ready.mem a else s.mem a }

theorem residual_sp (s : State) (image : ByteArray) :
    (residual s image).getReg 2 = s.getReg 2 := by kernel_rfl

variable {image : ByteArray}
theorem init_sp (ok : layoutOK image) (tape : List Word) :
    (initialized image tape).getReg 2 = 0x23fffc0 := by
  simp only [layoutOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,p⟩,q⟩,r⟩ := ok
  obtain ⟨s,complete,mark⟩ := bulk_copy q tape 2100 (by decide)
  have m : Mark image tape 33600 0x11c9e4 s := mark
  have tail := residual_done s image
  rw [setup_eq m] at tail
  have matchPC : loaded s.rom remainder := by rw [m.copied.rom]; exact r
  have total : Exit.run initSteps (boot image tape) = some (residual s image) :=
    run_join (start image tape p) (run_join complete (replay_run matchPC tail))
  rw [initialized,total,Option.getD_some,residual_sp,m.saved.sp]

theorem normalize_eq (ok : layoutOK image) (tape : List Word) :
    normalize (initialized image tape) = initialized image tape := by
  let s := initialized image tape
  have complete := (relocate_all ok tape).2
  have hr : (normalize s).regFile = s.regFile := by
    funext i
    simp only [normalize]
    split
    · subst i; exact (init_sp ok tape).symm
    · rfl
  have hm : (normalize s).mem = s.mem := by
    funext a
    simp only [normalize]
    split
    · rename_i cond; exact (complete.copied.outside a (.inl cond)).symm
    · rfl
  change { s with
    pc := 0x11d0bc, regFile := (normalize s).regFile, mem := (normalize s).mem } = s
  rw [hr,hm,← complete.pc]

/-- Count the input instructions independently of the length of the
remaining input. The CSR write instructions consume no input words. -/
def inputCost : Program → Nat
  | [] => 0
  | (_,w)::rest =>
    let k := ((RV.decode w).map (fun i => i.readsInput.toNat)).getD 0
    k + inputCost rest

theorem stores_input (s : State) (ws : List (Word × Word)) :
    (s.storeAll ws).input = s.input := by
  induction ws generalizing s with
  | nil => rfl
  | cons item ws ih => rw [State.storeAll,ih]; rfl

theorem instruction_input {s u : State} {i : Instr} (exe : RV.exec s i = some u) :
    u.input = s.input.drop i.readsInput.toNat := by
  cases i <;> simp only [RV.exec,State.jumpAligned,Instr.readsInput] at *
  all_goals try split at exe
  all_goals try split at exe
  all_goals try simp only [Option.map_some,Option.map_none] at exe
  all_goals first | contradiction | (rw [← Option.some.inj exe]; rfl) |
    (rename_i h; rw [← Option.some.inj exe,h]; rfl) |
    (obtain ⟨effect,_,h⟩ := Option.bind_eq_some_iff.mp exe
     unfold State.applyEffect at h
     split at h
     · rw [← Option.some.inj h]
       exact stores_input s effect.writes
     · contradiction)

theorem remaining_input {p : Program} {s t : State}
    (trace : replay p s = some t) : t.input = s.input.drop (inputCost p) := by
  induction p generalizing s with
  | nil => rw [replay,Option.some.injEq] at trace; rw [trace]; rfl
  | cons pair rest ih =>
    obtain ⟨pc,w⟩ := pair
    rw [replay] at trace
    split at trace
    · obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp trace
      obtain ⟨i,decode,exe⟩ := Option.bind_eq_some_iff.mp one
      rw [ih more,instruction_input exe,List.drop_drop,inputCost,decode]
      rfl
    · contradiction

def silent (p : Program) := inputCost p == 0

theorem unchanged_input {p : Program} {s t : State} (ok : silent p)
    (trace : replay p s = some t) : t.input = s.input := by
  rw [remaining_input trace,eq_of_beq (show inputCost p == 0 from ok)]
  rfl

#print axioms residual_sp
#print axioms init_sp
#print axioms normalize_eq
#print axioms stores_input
#print axioms instruction_input
#print axioms remaining_input
#print axioms unchanged_input
end V33.Guest.Boot
