import GuestLoad

/-! SYSCOIN. Decode the actual load/store instructions in the bulk copy
and relate a complete iteration to the byte-accurate memory invariant. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
namespace V33.Guest.Boot
open RV V33.Guest.Exit

variable {image : ByteArray} {tape : List Word} {s t : State} {pc w : Word} {op : Instr}

structure Fetch (image : ByteArray) (pc : Word) (op : Instr) : Prop where
  valid : pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ ROM_END
  code : RV.decode (read (Group4.Guest.rom image) pc 4) = some op

theorem fetch {program : Program}
    (ok : loaded (Group4.Guest.rom image) program) (word : Word)
    (location : (pc,word) ∈ program ∧ pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ ROM_END)
    (decode : RV.decode word = some op) : Fetch image pc op := by
  have same : read (Group4.Guest.rom image) pc 4 = word :=
    eq_of_beq (List.all_eq_true.mp ok (pc,word) location.1)
  exact ⟨location.2,by rw [same,decode]⟩

theorem Fetch.step (f : Fetch image pc op) (loaded : s.rom = Group4.Guest.rom image)
    (address : s.pc = pc) (effect : RV.exec s op = some t) :
    Group4.Execution.step (2^30) s = some t := by
  apply Group4.Execution.unchanged
  rw [RV.step,address,ite_eq_left f.valid,loaded,f.code,Option.bind_some]
  exact effect

def loadWord (s : State) (r : Reg) (image : ByteArray) (i : Nat) : State :=
  (s.setReg r (datum image i)).nextInstr

def storeWord (s : State) (image : ByteArray) (i : Nat) : State :=
  (s.store (dst i) (datum image i) 4).nextInstr

variable {n i j base : Nat} {r : Reg}

theorem lw (f : Fetch image pc (.load 4 true r 11 w))
    (rom : s.rom = Group4.Guest.rom image) (address : s.pc = pc) (use : r ≠ 0)
    (fromROM : s.getReg 11 + w = src i) (bound : i < dataWords) :
    Group4.Execution.step (2^30) s = some (loadWord s r image i) := by
  obtain ⟨al,valid,read⟩ := source bound rom
  apply f.step rom address
  simp only [RV.exec,fromROM,read,use,ite_false,ite_true,BitVec.setWidth_eq,
    BitVec.signExtend_eq,ite_eq_left (And.intro al valid),loadWord]

theorem sw (f : Fetch image pc (.store 4 r 13 w))
    (rom : s.rom = Group4.Guest.rom image) (address : s.pc = pc)
    (intoRAM : s.getReg 13 + w = dst i) (value : s.getReg r = datum image i)
    (bound : i < dataWords) :
    Group4.Execution.step (2^30) s = some (storeWord s image i) := by
  obtain ⟨al,valid,_⟩ := destination bound
  apply f.step rom address
  simp only [RV.exec,intoRAM,value,ite_eq_left (And.intro al valid),storeWord]

/-- The registers needed to return from memcpy. -/
structure Saved (s : State) : Prop where
  ra : s.getReg 1 = 0x11c8a0
  sp : s.getReg 2 = 0x23fffc0
  gp : s.getReg 3 = 0x2421800
  fp : s.getReg 8 = 0x23fffd0
  base : s.getReg 10 = 0x2400000

def count (n : Nat) := BitVec.ofNat 32 (134456 - 4*n)
def here (j : Nat) := BitVec.ofNat 32 (0x11c954+8*j)
def off (j : Nat) := BitVec.ofNat 32 (4*j)

structure Loop (image : ByteArray) (tape : List Word) (n j : Nat) (s : State) : Prop where
  copied : Copied image tape (n+j) s
  saved : Saved s
  pc : s.pc = here j
  source : s.getReg 11 = src n
  left : s.getReg 12 = count n
  dest : s.getReg 13 = dst n
  guard : s.getReg 14 = 63

theorem pair (st : Loop image tape n j s) (bound : n+j < dataWords)
    (load : Fetch image (here j) (.load 4 true 15 11 (off j)))
    (store : Fetch image (here j + 4) (.store 4 15 13 (off j))) :
    ∃ u, Exit.run 2 s = some u ∧ Loop image tape n (j+1) u := by
  let t := loadWord s 15 image (n+j)
  let u := storeWord t image (n+j)
  have a : Group4.Execution.step (2^30) s = some t :=
    lw load st.copied.rom st.pc (by decide) (by rw [st.source]; exact (offset n j).1) bound
  have b : Group4.Execution.step (2^30) t = some u := by
    have target : t.getReg 13 = dst n := st.dest
    exact sw store st.copied.rom (congrArg (· + 4) st.pc)
      (by rw [target]; exact (offset n j).2) rfl bound
  refine ⟨u,by rw [Exit.run,a,Option.bind_some,Exit.run,b,Option.bind_some,Exit.run],
    st.copied.write bound rfl rfl rfl,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨st.saved.ra,st.saved.sp,st.saved.gp,st.saved.fp,st.saved.base⟩
  · change s.pc + 4 + 4 = here (j+1)
    rw [st.pc]
    unfold here
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.add_assoc]
    change _ + BitVec.ofNat 32 8 = _
    rw [← BitVec.ofNat_add]
  · exact st.source
  · exact st.left
  · exact st.dest
  · exact st.guard

def bulk : Program :=
  block 0x11c954 [
    0x0005a783, 0x00f6a023, 0x0045a783, 0x00f6a223, 0x0085a783,
    0x00f6a423, 0x00c5a783, 0x00f6a623, 0x0105a783, 0x00f6a823,
    0x0145a783, 0x00f6aa23, 0x0185a783, 0x00f6ac23, 0x01c5a783,
    0x00f6ae23, 0x0205a783, 0x02f6a023, 0x0245a783, 0x02f6a223,
    0x0285a783, 0x02f6a423, 0x02c5a783, 0x02f6a623, 0x0305a783,
    0x02f6a823, 0x0345a783, 0x02f6aa23, 0x0385a783, 0x02f6ac23,
    0x03c5a783, 0xfc060613, 0x02f6ae23, 0x04058593, 0x04068693,
    0xf6c76ae3]

theorem bulk_pair (ok : loaded (Group4.Guest.rom image) bulk) (h : j < 15) :
    Fetch image (here j) (.load 4 true 15 11 (off j)) ∧
    Fetch image (here j + 4) (.store 4 15 13 (off j)) := by
  let go (k : Fin 15) :
      Fetch image (here k.val) (.load 4 true 15 11 (off k.val)) ∧
      Fetch image (here k.val + 4) (.store 4 15 13 (off k.val)) := by
    have pieces : ∀ l : Fin 15,
      (here l.val,(bulk[2*l.val]?.getD (0,0)).2) ∈ bulk ∧
      (here l.val).toNat % 4 = 0 ∧ (here l.val).toNat + 4 ≤ ROM_END := by decide +kernel
    have next : ∀ l : Fin 15,
      (here l.val+4,(bulk[2*l.val+1]?.getD (0,0)).2) ∈ bulk ∧
      (here l.val+4).toNat % 4 = 0 ∧ (here l.val+4).toNat + 4 ≤ ROM_END := by decide +kernel
    exact ⟨fetch ok _ (pieces k) (by fin_cases k <;> rfl),
           fetch ok _ (next k) (by fin_cases k <;> rfl)⟩
  exact go ⟨j,h⟩

theorem part (ok : loaded (Group4.Guest.rom image) bulk) (bound : n+16 ≤ dataWords)
    (st : Loop image tape n 0 s) (hj : j ≤ 15) :
    ∃ t, Exit.run (2*j) s = some t ∧ Loop image tape n j t := by
  induction j with
  | zero => exact ⟨s,rfl,st⟩
  | succ j ih =>
    obtain ⟨t,r,p⟩ := ih (by omega)
    obtain ⟨load,store⟩ := bulk_pair ok (show j < 15 by omega)
    obtain ⟨u,q,g⟩ := pair p (by omega) load store
    exact ⟨u,by rw [Nat.mul_succ]; exact run_join r q,g⟩

#print axioms part
#print axioms fetch
#print axioms Fetch.step
#print axioms lw
#print axioms sw
#print axioms pair
#print axioms bulk_pair
end V33.Guest.Boot
