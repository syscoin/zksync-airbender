import GuestBulk
import Proven.KernelRfl

/-!
SYSCOIN. The release carries 134,456 bytes of read-only data. After 2,100
complete iterations the specialized path copies 32, 16 and 8 more bytes.
-/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000
namespace V33.Guest.Boot
open RV V33.Guest.Exit
def remainder : Program :=
  block 0x11c9e4 [
    0x6a80006f] ++
  block 0x11d08c [
    0x02000713, 0x02e67e63] ++
  block 0x11d0cc [
    0x0005a703, 0x00e6a023, 0x0045a703, 0x00e6a223, 0x0085a703,
    0x00e6a423, 0x00c5a703, 0x00e6a623, 0x0105a703, 0x00e6a823,
    0x0145a703, 0x00e6aa23, 0x0185a703, 0x00e6ac23, 0x01c5a703,
    0x02058593, 0x00e6ae23, 0x02068693, 0x01067713, 0xf80702e3,
    0x0005a703, 0x00e6a023, 0x0045a703, 0x00e6a223, 0x0085a703,
    0x00e6a423, 0x00c5a703, 0x01058593, 0x00e6a623, 0x01068693,
    0x00867713, 0xf4070ee3, 0x0005a703, 0x00e6a023, 0x0045a703,
    0x00858593, 0x00e6a223, 0x00868693, 0x00467713, 0xf40702e3] ++
  block 0x11d0ac [
    0x00267713, 0x0c071a63, 0x00167613, 0x0e061263]

variable {image : ByteArray} {tape : List Word} {s : State}

def setup (s : State) (image : ByteArray) :=
  { s with
    pc := 0x11c9e4
    rom := Group4.Guest.rom image
    regFile := fun i => if i = 11 then src 33600 else if i = 12 then count 33600
      else if i = 13 then dst 33600 else s.regFile i }

theorem setup_eq (st : Mark image tape 33600 0x11c9e4 s) : setup s image = s := by
  have eq : (setup s image).regFile = s.regFile := by
    funext i
    simp only [setup]
    split_ifs with a b c
    · subst i; exact st.source.symm
    · subst i; exact st.left.symm
    · subst i; exact st.dest.symm
    · rfl
  change { s with
    pc := 0x11c9e4
    rom := Group4.Guest.rom image
    regFile := (setup s image).regFile } = _
  rw [eq,← st.addr,← st.copied.rom]

def residual (s : State) (image : ByteArray) : State :=
  (replay remainder (setup s image)).getD s

def install (s : State) (image : ByteArray) : Nat → State
  | 0 => s
  | j+1 => (install s image j).store (dst (33600+j)) (((datum image (33600+j)).setWidth 32).signExtend 32) 4

theorem installed (p : Copied image tape 33600 s) (j : Nat) (h : j ≤ 14) :
    Copied image tape (33600+j) (install s image j) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    apply (ih (by omega)).write (t := install s image (j+1)) _ rfl rfl
    · simp only [install,State.store,BitVec.setWidth_eq,BitVec.signExtend_eq]
    · unfold dataWords; omega

theorem residual_done (s : State) (image : ByteArray) :
    replay remainder (setup s image) = some (residual s image) := by kernel_rfl

theorem residual_pc (s : State) (image : ByteArray) :
    (residual s image).pc = 0x11d0bc := by kernel_rfl

def copyOp : Instr → Bool
  | .branch .. | .load .. | .store .. | .opImm .. | .jal .. => true
  | _ => false

def onlyCopy (prog : Program) : Bool :=
  prog.all fun (_,w) => ((RV.decode w).map copyOp).getD false

theorem replay_input {p : Program} {t : State} (ok : onlyCopy p)
    (trace : replay p s = some t) : t.input = s.input := by
  induction p generalizing s with
  | nil => rw [replay,Option.some.injEq] at trace; rw [trace]
  | cons pair rest ih =>
    obtain ⟨pc,w⟩ := pair
    rw [replay] at trace
    split at trace
    · obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp trace
      obtain ⟨i,decode,exe⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨op,others⟩ : copyOp i ∧ onlyCopy rest := by
        simpa only [onlyCopy,List.all_cons,Bool.and_eq_true,decode,Option.map_some,Option.getD_some] using ok
      rw [ih others more]
      cases i <;> simp only [copyOp] at op <;> try contradiction
      all_goals simp only [RV.exec, State.jumpAligned] at exe
      all_goals try split_ifs at exe
      all_goals simp only [Option.map_some,Option.map_none,Option.some.injEq] at exe
      all_goals first | contradiction | (subst u; rfl)
    · contradiction

theorem residual_input (s : State) (image : ByteArray) :
    (residual s image).input = s.input :=
  replay_input (s := setup s image) (p := remainder) (by decide +kernel) (residual_done s image)

theorem residual_memory (s : State) (image : ByteArray) :
    (residual s image).mem = (install s image 14).mem := by kernel_rfl
#print axioms residual_memory
#print axioms replay_input
#print axioms setup_eq
#print axioms installed
#print axioms residual_done
#print axioms residual_pc
#print axioms residual_input
end V33.Guest.Boot
