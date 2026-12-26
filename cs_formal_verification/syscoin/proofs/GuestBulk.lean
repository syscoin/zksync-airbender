import GuestRelocate

/-! SYSCOIN. The last load is separated from its store by decrementing x12.
The backward branch uses the new remaining count. -/
set_option autoImplicit false
set_option maxRecDepth 6144
set_option maxHeartbeats 2000000
namespace V33.Guest.Boot
open RV V33.Guest.Exit

variable {image : ByteArray} {tape : List Word} {s : State}
variable {n : Nat} {pc w v : Word} {r : Reg}

theorem addi (f : Fetch image pc (.opImm .add r r w))
    (rom : s.rom = Group4.Guest.rom image) (address : s.pc = pc)
    (sum : s.getReg r + w = v) :
    Group4.Execution.step (2^30) s = some (s.setReg r v).nextInstr := by
  apply f.step rom address
  rw [RV.exec,alu,sum]

theorem decrease (bound : n+16 ≤ dataWords) : count n + 0xffffffc0 = count (n+16) := by
  unfold count
  rw [show (0xffffffc0 : Word) = BitVec.ofNat 32 4294967232 from rfl,← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  unfold dataWords at bound
  omega

structure Mark (image : ByteArray) (tape : List Word) (n : Nat) (pc : Word) (s : State) : Prop where
  copied : Copied image tape n s
  saved : Saved s
  addr : s.pc = pc
  source : s.getReg 11 = src n
  left : s.getReg 12 = count n
  dest : s.getReg 13 = dst n
  guard : s.getReg 14 = 63

theorem start_mark (image : ByteArray) (tape : List Word) :
    Mark image tape 0 0x11c954 (first image tape) := by
  obtain ⟨ra,sp,gp,fp,base,a,b,c,d,_,_⟩ := first_state image tape
  exact ⟨initial image tape,⟨ra,sp,gp,fp,base⟩,first_pc image tape,a,b,c,d⟩

theorem finish (ok : loaded (Group4.Guest.rom image) bulk)
    (bound : n+16 ≤ dataWords) (st : Loop image tape n 15 s) :
    ∃ t, Exit.run 5 s = some t ∧ Mark image tape (n+16) 0x11c9e0 t := by
  let a := loadWord s 15 image (n+15)
  let b := (a.setReg 12 (count (n+16))).nextInstr
  let c := storeWord b image (n+15)
  let d := (c.setReg 11 (src (n+16))).nextInstr
  let e := (d.setReg 13 (dst (n+16))).nextInstr
  have e0 : Group4.Execution.step (2^30) s = some a :=
    lw (pc := 0x11c9cc) (w := 60) (fetch ok 0x03c5a783 (by decide +kernel) rfl)
      st.copied.rom st.pc (by decide) (by rw [st.source]; exact (offset n 15).1) (by omega)
  have e1 : Group4.Execution.step (2^30) a = some b :=
    addi (pc := 0x11c9d0) (w := 0xffffffc0) (fetch ok 0xfc060613 (by decide +kernel) rfl)
      st.copied.rom (congrArg (· + 4) st.pc)
      (by change s.getReg 12 + _ = _; rw [st.left,decrease bound])
  have e2 : Group4.Execution.step (2^30) b = some c :=
    sw (pc := 0x11c9d4) (r := 15) (w := 60) (fetch ok 0x02f6ae23 (by decide +kernel) rfl)
      st.copied.rom (congrArg (· + 4 + 4) st.pc)
      (by change s.getReg 13 + _ = _; rw [st.dest]; exact (offset n 15).2) rfl (by omega)
  have e3 : Group4.Execution.step (2^30) c = some d :=
    addi (pc := 0x11c9d8) (w := 64) (fetch ok 0x04058593 (by decide +kernel) rfl)
      st.copied.rom (congrArg (· + 4 + 4 + 4) st.pc)
      (by change s.getReg 11 + _ = _; rw [st.source]; exact (offset n 16).1)
  have e4 : Group4.Execution.step (2^30) d = some e :=
    addi (pc := 0x11c9dc) (w := 64) (fetch ok 0x04068693 (by decide +kernel) rfl)
      st.copied.rom (congrArg (· + 4 + 4 + 4 + 4) st.pc)
      (by change s.getReg 13 + _ = _; rw [st.dest]; exact (offset n 16).2)
  refine ⟨e,?_,st.copied.write (by omega) rfl rfl rfl,?_,?_,rfl,rfl,rfl,st.guard⟩
  · rw [Exit.run,e0,Option.bind_some,Exit.run,e1,Option.bind_some,Exit.run,e2,Option.bind_some,
        Exit.run,e3,Option.bind_some,Exit.run,e4,Option.bind_some,Exit.run]
  · exact ⟨st.saved.ra,st.saved.sp,st.saved.gp,st.saved.fp,st.saved.base⟩
  · exact congrArg (· + 4 + 4 + 4 + 4 + 4) st.pc

def nextPC (n : Nat) : Word := if n < 33600 then 0x11c954 else 0x11c9e4

theorem branch (ok : loaded (Group4.Guest.rom image) bulk) (bound : n ≤ dataWords)
    (cycle : n % 16 = 0) (st : Mark image tape n 0x11c9e0 s) :
    ∃ t, Exit.run 1 s = some t ∧ Mark image tape n (nextPC n) t := by
  have f : Fetch image 0x11c9e0 (.branch .ltu 14 12 0xffffff74) :=
    fetch ok 0xf6c76ae3 (by decide +kernel) rfl
  let t := s.setPC (nextPC n)
  have one : Group4.Execution.step (2^30) s = some t := by
    apply f.step st.copied.rom st.addr
    have eq : (63 : Word).ult (count n) = true ↔ n < 33600 := by
      simp only [BitVec.ult,decide_eq_true_eq,count,BitVec.toNat_ofNat,show (63 : Word).toNat = 63 by rfl]
      unfold dataWords at bound
      omega
    rw [RV.exec,Cond.holds,st.guard,st.left]
    by_cases h : n < 33600
    · rw [ite_eq_left (eq.mpr h),st.addr]
      simp only [t,nextPC,ite_eq_left h]
      rfl
    · rw [ite_eq_right (mt eq.mp h)]
      simp only [t,nextPC,ite_eq_right h,State.nextInstr,st.addr,State.setPC]
      rfl
  refine ⟨t,by rw [Exit.run,one,Option.bind_some,Exit.run],
      st.copied.transfer rfl rfl rfl,?_,rfl,st.source,st.left,st.dest,st.guard⟩
  exact ⟨st.saved.ra,st.saved.sp,st.saved.gp,st.saved.fp,st.saved.base⟩

theorem bulk_copy (ok : loaded (Group4.Guest.rom image) bulk)
    (tape : List Word) (k : Nat) (bound : k ≤ 2100) :
    ∃ t, Exit.run (36*k) (first image tape) = some t ∧
      Mark image tape (16*k) (nextPC (16*k)) t := by
  induction k with
  | zero => exact ⟨_,rfl,start_mark image tape⟩
  | succ k ih =>
    obtain ⟨s,r,p⟩ := ih (by omega)
    rw [nextPC,ite_eq_left (show 16*k < 33600 by omega)] at p
    have h : 16*k+16 ≤ dataWords := by unfold dataWords; omega
    have init : Loop image tape (16*k) 0 s :=
      ⟨p.copied,p.saved,p.addr,p.source,p.left,p.dest,p.guard⟩
    obtain ⟨t,x,q⟩ := part ok h init (show 15 ≤ 15 by omega)
    obtain ⟨u,y,last⟩ := finish ok h q
    obtain ⟨v,z,endmark⟩ := branch ok h (by omega) last
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ⟨v,run_join r (run_join x (run_join y z)),endmark⟩

#print axioms addi
#print axioms decrease
#print axioms start_mark
#print axioms finish
#print axioms branch
#print axioms bulk_copy
end V33.Guest.Boot
