import GuestBoot

/-!
SYSCOIN. Model the registered guest's relocation of its read-only data
from the physical image to RAM. Writes preserve the entire prior stack and
the word tape. Offsets in this module count 32-bit words.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace V33.Guest.Boot
open RV V33.Guest.Exit

abbrev baseROM : Nat := 0x12f660
abbrev baseRAM : Nat := 0x2400000
abbrev dataWords : Nat := 33614

def src (n : Nat) := BitVec.ofNat 32 (baseROM + 4*n)
def dst (n : Nat) := BitVec.ofNat 32 (baseRAM + 4*n)

variable {image : ByteArray} {tape : List Word} {s t : State} {i n : Nat}

theorem addresses (bound : n ≤ dataWords) :
    (src n).toNat = baseROM + 4*n ∧ (dst n).toNat = baseRAM + 4*n := by
  unfold src dst baseROM baseRAM dataWords at *
  simp only [BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem offset (n i : Nat) :
    src n + BitVec.ofNat 32 (4*i) = src (n+i) ∧
    dst n + BitVec.ofNat 32 (4*i) = dst (n+i) := by
  unfold src dst
  simp only [← BitVec.ofNat_add, Nat.mul_add, Nat.add_assoc]
  exact ⟨trivial,trivial⟩

def datum (image : ByteArray) (i : Nat) : Word :=
  read (Group4.Guest.rom image) (src i) 4

theorem source (bound : i < dataWords) (rom : s.rom = Group4.Guest.rom image) :
    aligned (src i) 4 ∧ readable (src i) 4 ∧ read s.loadView (src i) 4 = datum image i := by
  have eq := (addresses bound.le).1
  unfold dataWords at bound
  unfold baseROM at eq
  unfold aligned readable RAM_END
  refine ⟨by rw [eq]; omega,by rw [eq]; omega,?_⟩
  apply read_congr
  intro j hj
  have inROM : (src i + BitVec.ofNat 32 j).toNat < ROM_END := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,eq]
    unfold ROM_END
    omega
  rw [State.loadView,ite_eq_left inROM,rom]

theorem destination (bound : i < dataWords) :
    aligned (dst i) 4 ∧ writable (dst i) 4 ∧ (dst i).toNat + 4 ≤ 2^30 := by
  unfold aligned writable RAM_END ROM_END
  rw [(addresses bound.le).2]
  unfold dataWords at bound
  unfold baseRAM
  omega

/-- Both input and code are preserved, as are all bytes outside the
completed words. This includes the saved return address below the buffer. -/
structure Copied (image : ByteArray) (tape : List Word) (n : Nat) (s : State) : Prop where
  rom : s.rom = Group4.Guest.rom image
  input : s.input = tape
  words : ∀ j < n, read s.mem (dst j) 4 = datum image j
  outside : ∀ a : Word, a.toNat < baseRAM ∨ baseRAM + 4*n ≤ a.toNat → s.mem a = ready.mem a

theorem initial (image : ByteArray) (tape : List Word) :
    Copied image tape 0 (first image tape) := by
  exact ⟨rfl,rfl,fun _ h => absurd h (by omega),fun _ _ => rfl⟩

theorem Copied.transfer (p : Copied image tape n s) (rom : t.rom = s.rom)
    (input : t.input = s.input) (mem : t.mem = s.mem) : Copied image tape n t := by
  refine ⟨rom.trans p.rom,input.trans p.input,?_,?_⟩
  · rw [mem]; exact p.words
  · rw [mem]; exact p.outside

theorem Copied.write (p : Copied image tape i s) (bound : i < dataWords)
    (rom : t.rom = s.rom) (input : t.input = s.input)
    (mem : t.mem = RV.write s.mem (dst i) (datum image i) 4) : Copied image tape (i+1) t := by
  have di := (addresses bound.le).2
  have endi := (destination bound).2.2
  refine ⟨rom.trans p.rom,input.trans p.input,?_,?_⟩
  · intro j hj
    rw [mem]
    by_cases last : j = i
    · rw [last,read_write_same4]
    · have dj := (addresses (show j ≤ dataWords by omega)).2
      rw [read_write_disjoint _ _ _ _ _ _ (by omega) (by omega) (by omega)]
      exact p.words j (by omega)
  · intro a ha
    rw [mem,write_outside _ _ _ _ _ (by omega) (by omega)]
    exact p.outside a (by omega)

theorem Copied.byte (p : Copied image tape n s) {j : Nat} (offset : j < 4*n)
    :
    s.mem (BitVec.ofNat 32 (baseRAM+j)) = Group4.Guest.rom image (BitVec.ofNat 32 (baseROM+j)) := by
  have h : j/4 < n := by omega
  have eq := congrArg (fun w : Word => (w >>> (8*(j%4))).setWidth 8) (p.words (j/4) h)
  dsimp only [datum] at eq
  rw [read_byte _ _ 4 (j%4) (by omega) (by omega),read_byte _ _ 4 (j%4) (by omega) (by omega)] at eq
  unfold dst src at eq
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.add_assoc,Nat.add_assoc,
      show 4*(j/4) + j%4 = j by omega] at eq
  exact eq

#print axioms addresses
#print axioms offset
#print axioms source
#print axioms destination
#print axioms initial
#print axioms Copied.transfer
#print axioms Copied.write
#print axioms Copied.byte
end V33.Guest.Boot
