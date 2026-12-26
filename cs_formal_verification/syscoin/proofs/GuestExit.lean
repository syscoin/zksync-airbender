import GuestKeccak
import SHA4Guest

/-!
SYSCOIN. A source-independent predicate over the RV image and application
claim. Specialize to the exact fe795895 success tail, including the extension
for four-round SHA. The preceding execution remains a proof obligation.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
namespace V33.Guest.Exit
open RV NativeChain NativeChain.Boundary

def enter : Word := 0x11c7c8
def halt : Word := 0x11c844

def code : List Word := [
  0x0002a503, 0x0042a583, 0x0082a603, 0x00c2a683,
  0x0102a703, 0x0142a783, 0x0182a803, 0x01c2a883,
  0x0202a903, 0x0242a983, 0x0282aa03, 0x02c2aa83,
  0x0302ab03, 0x0342ab83, 0x0382ac03, 0x03c2ac83,
  0x00032d03, 0x00432d83, 0x00832e03, 0x00c32e83,
  0x00000093, 0x00000113, 0x00000193, 0x00000213,
  0x00000293, 0x00000313, 0x00000393, 0x00000413,
  0x00000493, 0x00000f13, 0x00000f93, 0x0000006f]

/-- Start in the ROM with the prover-supplied words on the input tape. -/
def boot (image : ByteArray) (tape : List Word) : State :=
  { pc := 0, regFile := fun _ => 0, rom := Group4.Guest.rom image,
    mem := fun _ => 0, input := tape }

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (Group4.Execution.step (2^30) s).bind (run n)

def atPC (rom : Word → BitVec 8) (pc : Word) : Nat → List Word
  | 0 => []
  | n+1 => read rom pc 4 :: atPC rom (pc+4) n

inductive Move
  | load (dst base : Reg) (offset : Word)
  | clear (dst : Reg)

def Move.asInstr : Move → Instr
  | .load d b off => .load 4 true d b off
  | .clear d => .opImm .add d 0 0

def readAt (s : State) (base : Reg) (off : Word) := read s.loadView (s.getReg base + off) 4

def Move.act (s : State) : Move → State
  | .load d b off => if d = 0 then s.nextInstr else (s.setReg d (readAt s b off)).nextInstr
  | .clear d => (s.setReg d 0).nextInstr

open Move in
def moves : List Move := [
  load 10 5 0, load 11 5 4, load 12 5 8, load 13 5 12,
  load 14 5 16, load 15 5 20, load 16 5 24, load 17 5 28,
  load 18 5 32, load 19 5 36, load 20 5 40, load 21 5 44,
  load 22 5 48, load 23 5 52, load 24 5 56, load 25 5 60,
  load 26 6 0, load 27 6 4, load 28 6 8, load 29 6 12,
  clear 1, clear 2, clear 3, clear 4, clear 5, clear 6,
  clear 7, clear 8, clear 9, clear 30, clear 31]

def decoded (ms : List Move) := ms.map (fun m => some m.asInstr) ++ [some (.jal 0 0)]

theorem exact_decode : code.map RV.decode = decoded moves := by rfl

def advance : List Move → State → State
  | [], s => s
  | m :: ms, s => advance ms (m.act s)

theorem inherited {s t : State} {i : Instr}
    (d : RV.decode (read s.rom s.pc 4) = some i)
    (h : Group4.Execution.step (2^30) s = some t) : RV.exec s i = some t := by
  rw [Group4.Execution.dispatch] at h
  split at h
  · rename_i hit
    have hw := (of_decide_eq_true hit).2.2
    rw [hw, Group4.upstream_none] at d
    contradiction
  · unfold RV.step at h
    rw [d] at h
    split at h
    · exact h
    · contradiction

theorem one {s t : State} {m : Move}
    (h : RV.exec s m.asInstr = some t) : t = m.act s := by
  cases m with
  | clear d => exact (Option.some.inj h).symm
  | load d b off =>
    simp only [Move.asInstr,RV.exec,ite_true,BitVec.setWidth_eq,BitVec.signExtend_eq] at h
    split at h
    · rename_i eq
      subst d
      exact (Option.some.inj h).symm
    · rename_i hd
      simp only [Move.act, hd, ite_false]
      split at h
      · exact (Option.some.inj h).symm
      · contradiction

theorem nextPC (s : State) (m : Move) : (m.act s).pc = s.pc + 4 ∧ (m.act s).rom = s.rom := by
  cases m <;> simp only [Move.act]
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem dispatch {s t : State} (ms : List Move)
    (h : (atPC s.rom s.pc (ms.length+1)).map RV.decode = decoded ms)
    (ok : run ms.length s = some t) :
    t = advance ms s ∧ RV.decode (read t.rom t.pc 4) = some (.jal 0 0) := by
  induction ms generalizing s with
  | nil =>
    simp only [List.length_nil, run, Option.some.injEq] at ok
    subst t
    exact ⟨rfl,(List.cons.inj h).1⟩
  | cons m ms ih =>
    rw [List.length_cons, run, Option.bind_eq_some_iff] at ok
    obtain ⟨u,st,r⟩ := ok
    simp only [List.length_cons, atPC, List.map_cons, decoded,
      List.cons_append, List.cons.injEq] at h
    have hu := one (m := m) (inherited h.1 st)
    subst u
    apply ih (s := m.act s) _ r
    rw [(nextPC s m).1, (nextPC s m).2]
    exact h.2

def result (s : State) (base : Nat) : Digest :=
  fun i => s.getReg (BitVec.ofNat 5 (base + i.val))

def blockAt (s : State) (base : Reg) (off : Nat) : Digest :=
  fun i => readAt s base (BitVec.ofNat 32 (off + 4*i.val))

def Move.dst : Move → Reg
  | .load d _ _ | .clear d => d

def Move.value (s : State) : Move → Word
  | .load _ b k => readAt s b k
  | .clear _ => 0

def Move.noRead (r : Reg) : Move → Bool
  | .load _ b _ => r != b
  | .clear _ => true

theorem readReg (s : State) (m : Move) (r : Reg) :
    (m.act s).getReg r = if r = m.dst ∧ r ≠ 0 then m.value s else s.getReg r := by
  cases m <;> simp only [Move.act,Move.dst,Move.value,State.getReg,State.nextInstr,State.setReg]
  all_goals split_ifs <;> first | rfl | grind [readAt, State.getReg]

theorem noRead (s : State) (m n : Move) (h : n.noRead m.dst) :
    n.value (m.act s) = n.value s := by
  cases n with
  | clear => rfl
  | load d b k =>
    have h' : b ≠ m.dst := Ne.symm (bne_iff_ne.mp h)
    have same : (m.act s).loadView = s.loadView := by
      cases m <;> simp only [Move.act]
      · split <;> rfl
      · rfl
    simp only [Move.value,readAt,same,readReg,h',false_and,ite_false]

/-- Last writer, or no write. Flag whether that writer depends on a
pointer register changed earlier in this particular sequence. -/
def plan (r : Reg) : List Move → Bool × Option Move
  | [] => (true,none)
  | m::ms =>
    match plan r ms with
    | (ok, some n) => (ok && n.noRead m.dst,some n)
    | (ok, none) => (ok,if r = m.dst ∧ r ≠ 0 then some m else none)

theorem readPlan (s : State) (ms : List Move) (r : Reg) (h : (plan r ms).1) :
    (advance ms s).getReg r =
      ((plan r ms).2.map (Move.value s)).getD (s.getReg r) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [advance]
    rw [plan] at h ⊢
    cases hp : plan r ms with
    | mk ok n =>
      cases n with
      | none =>
        simp only [hp] at h ⊢
        rw [ih _ (by rw [hp]; exact h),hp]
        simp only [Option.map_none,Option.getD_none,readReg]
        split <;> rfl
      | some n =>
        simp only [hp, Bool.and_eq_true] at h ⊢
        rw [ih _ (by rw [hp]; exact h.1),hp]
        exact noRead s m n h.2

theorem projection (s : State) :
    result (advance moves s) 10 = blockAt s 5 0 ∧
    result (advance moves s) 18 = blockAt s 5 32 := by
  constructor <;> funext i <;> fin_cases i <;> unfold result <;>
    rw [readPlan _ _ _ (by rfl)] <;> rfl

theorem location (s : State) (h : s.pc = enter) : (advance moves s).pc = halt := by
  have aux (ms : List Move) (v : State) :
      (advance ms v).pc = v.pc + BitVec.ofNat 32 (ms.length * 4) := by
    induction ms generalizing v with
    | nil => simp [advance]
    | cons m ms ih =>
      rw [advance,ih,(nextPC v m).1,List.length_cons,Nat.add_mul, Nat.one_mul,
        BitVec.ofNat_add, BitVec.add_assoc]
      congr 1
      exact BitVec.add_comm _ _
  rw [aux,h]
  rfl

#print axioms exact_decode
#print axioms inherited
#print axioms one
#print axioms nextPC
#print axioms dispatch
#print axioms readReg
#print axioms noRead
#print axioms readPlan
#print axioms projection
#print axioms location
end V33.Guest.Exit
