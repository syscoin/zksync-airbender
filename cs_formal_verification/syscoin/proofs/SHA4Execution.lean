import AppDecoder
import SHA4Worker
import Proven.Deleg.Effect
import Proven.ISA.RV.MemSubword

/-!
SYSCOIN. Give the additional full-machine descriptor a one-instruction
semantics on the upstream byte-addressed state. This is a conservative
extension, local to the 0x7d2 call. It does not change upstream RV.Instr.
The RAM limit is supplied by the caller. The clock and prior word stamps
are separate since RV.State does not store execution times.
-/
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace V33.Group4.Execution

open Airbender.Trace SHA4.Caller
open Syscoin.SHA256Group4.E39610A6

def layout (s : RV.State) : Layout :=
  ⟨(s.getReg 10).toNat, (s.getReg 11).toNat⟩

def groupId (s : RV.State) := (s.getReg 12).toNat

def ptr (p : Layout) (i : Fin 24) : RV.Word := BitVec.ofNat 32 (addr p i)

def words (p : Layout) (s : RV.State) : Words :=
  fun i => RV.read s.delegationRAM (ptr p i) 4

def view (s : RV.State) (stamp : Nat → Nat) : RAM :=
  fun a => ⟨RV.read s.delegationRAM (BitVec.ofNat 32 a) 4, stamp a⟩

/-- Snapshots see earlier writes but cannot see later ones. -/
def prefixState (p : Layout) (w : Words) (s : RV.State) : Nat → RV.State
  | 0 => s
  | n + 1 =>
    let prev := prefixState p w s n
    if h : n < 24 then prev.store (ptr p ⟨n,h⟩) (w ⟨n,h⟩) 4 else prev

variable {p : Layout} {rom ram : Nat}

theorem ptr_exact (v : Valid p rom ram) (i : Fin 24) : (ptr p i).toNat = addr p i := by
  have h := (in_ram v i).2.2.2
  exact Nat.mod_eq_of_lt (by omega)

theorem prefix_word (v : Valid p rom ram) (w : Words) (s : RV.State)
    (stamp : Nat → Nat) (t n : Nat) (j : Fin 24) :
    words p (prefixState p w s n) j = (written p (view s stamp) w t n (addr p j)).value := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixState, written]
    split
    case isFalse hn => exact ih
    case isTrue hn =>
      let i : Fin 24 := ⟨n, hn⟩
      by_cases eq : j = i
      · subst j
        simp only [i, words, RV.State.store, RV.State.delegationRAM, RV.read_write_same4,
          ite_true]
      · have diff : addr p j ≠ addr p i := fun e => eq (distinct v e)
        dsimp only
        rw [ite_eq_right diff, ← ih]
        exact RV.read_write_disjoint _ (ptr p i) (w i) (ptr p j) 4 4
          (by rw [ptr_exact v, ptr_exact v]; exact words_disjoint v i j (Ne.symm eq))
          (by rw [ptr_exact v]; have := (in_ram v i).2.2.2; omega)
          (by rw [ptr_exact v]; have := (in_ram v j).2.2.2; omega)

def OutsideBytes (p : Layout) (b : RV.Word) : Prop :=
  ∀ j, b.toNat < addr p j ∨ addr p j + 4 ≤ b.toNat

theorem byte_frame (v : Valid p rom ram) (w : Words) (s : RV.State) (n : Nat)
    (b : RV.Word) (h : OutsideBytes p b) : (prefixState p w s n).mem b = s.mem b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixState]
    split
    case isFalse => exact ih
    case isTrue hn =>
      let i : Fin 24 := ⟨n, hn⟩
      refine Eq.trans (RV.write_outside _ (ptr p i) _ _ 4 ?_ ?_) ih
      · rw [ptr_exact v]; exact h i
      · rw [ptr_exact v]; have := (in_ram v i).2.2.2; omega

theorem state_frame (p : Layout) (w : Words) (s : RV.State) (n : Nat) :
    let m := prefixState p w s n
    m.pc = s.pc ∧ m.regFile = s.regFile ∧ m.rom = s.rom ∧ m.input = s.input := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [prefixState]
    dsimp only
    split <;> exact ih

def updates (s : RV.State) : Words :=
  encode (apply4 (groupId s) (SHA4.Caller.decode (words (layout s) s)))

def post (s : RV.State) := (prefixState (layout s) (updates s) s 24).nextInstr

/-- The modeled call requires both spans, alignment, disjointness and the full group register. -/
def allowed (s : RV.State) (limit : Nat) : Prop :=
  groupId s < 16 ∧ Valid (layout s) RV.ROM_END limit

instance (s : RV.State) (limit : Nat) : Decidable (allowed s limit) := by
  let p := layout s
  exact decidable_of_iff
    (groupId s < 16 ∧ p.x10 % 32 = 0 ∧ p.x11 % 64 = 0 ∧
      RV.ROM_END ≤ p.x10 ∧ RV.ROM_END ≤ p.x11 ∧
      p.x10 + 32 ≤ min limit (2^30) ∧ p.x11 + 64 ≤ min limit (2^30) ∧
      (p.x10 + 32 ≤ p.x11 ∨ p.x11 + 64 ≤ p.x10))
    ⟨fun ⟨g,a,b,c,d,e,f,j⟩ => ⟨g,a,b,c,d,e,f,j⟩,
     fun ⟨g,h⟩ => ⟨g,h.a10,h.a11,h.r10,h.r11,h.e10,h.e11,h.apart⟩⟩

def exec (limit : Nat) (s : RV.State) : Descriptor → Option RV.State
  | .inherited i => RV.exec s i
  | .sha256Group4 => if allowed s limit then some (post s) else none

def step (limit : Nat) (s : RV.State) : Option RV.State :=
  if rvProgramFetchAllowed s.pc then
    (Group4.decode full (RV.read s.rom s.pc 4)).bind (exec limit s)
  else none

theorem fetch_ok (pc : PC) :
    rvProgramFetchAllowed pc ↔ pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ RV.ROM_END := by
  unfold rvProgramFetchAllowed RV.ROM_END
  omega

theorem dispatch (limit : Nat) (s : RV.State) :
    step limit s = if hit full s s.pc then exec limit s .sha256Group4 else RV.step s := by
  unfold step hit Group4.decode RV.step
  simp only [decide_eq_true_eq, true_and, ← fetch_ok]
  by_cases hf : rvProgramFetchAllowed s.pc
  · by_cases hw : RV.read s.rom s.pc 4 = bits
    · simp only [hf, hw, true_and, ite_true, Option.bind_some]
    · simp only [hf, hw, true_and, ite_true, ite_false]
      cases RV.decode (RV.read s.rom s.pc 4) <;> rfl
  · simp only [hf, false_and, ite_false]

theorem unchanged (limit : Nat) {s u : RV.State} (h : RV.step s = some u) :
    step limit s = some u := by
  rw [dispatch]
  split
  case isFalse => exact h
  case isTrue hh =>
    have hw := (of_decide_eq_true hh).2.2
    unfold RV.step at h
    rw [hw, upstream_none] at h
    split at h <;> contradiction

theorem outcome {s : RV.State} (hh : hit full s s.pc) (limit : Nat) :
    step limit s = if allowed s limit then some (post s) else none := by
  rw [dispatch, ite_eq_left hh]
  rfl

theorem next_frame (v : Valid p rom ram) (w : Words) (s : RV.State) (n : Nat) :
    let u := (prefixState p w s n).nextInstr
    u.pc = s.pc + 4 ∧ u.regFile = s.regFile ∧ u.rom = s.rom ∧ u.input = s.input ∧
    ∀ b, OutsideBytes p b → u.mem b = s.mem b := by
  obtain ⟨pc, regs, kept, input⟩ := state_frame p w s n
  exact ⟨congrArg (fun a : RV.Word => a + 4) pc, regs, kept, input, byte_frame v w s n⟩

theorem post_frame {s : RV.State} (h : allowed s ram) :
    (post s).pc = s.pc + 4 ∧ (post s).regFile = s.regFile ∧ (post s).rom = s.rom ∧
    (post s).input = s.input ∧ ∀ b, OutsideBytes (layout s) b → (post s).mem b = s.mem b :=
  next_frame h.2 (updates s) s 24

theorem post_word {s : RV.State} (h : allowed s ram) (i : Fin 24) :
    words (layout s) (post s) i = updates s i := by
  have eq := prefix_word h.2 (updates s) s (fun _ => 0) 0 24 i
  rw [prefix_ram h.2, ite_eq_left i.isLt] at eq
  exact eq

/-- At each destructive write, read its old word from the intermediate byte RAM.
The stamp is the previous stamp, including when old and new data agree. -/
theorem slot {s : RV.State} (h : allowed s ram) (stamp : Nat → Nat) (tick : Nat)
    (aligned : tick % 4 = 0) (j : Fin 24) (fits : stamp (addr (layout s) j) < 2^48) :
    let p := layout s
    let r := view s stamp
    let entry := replaySlot p (groupId s) tick r j
    let before := prefixState p (updates s) s j.val
    let after := prefixState p (updates s) s (j.val + 1)
    words p before j = entry.old ∧ stampValue entry.prev = stamp (addr p j) ∧
    words p after j = entry.new ∧ words p (post s) j = entry.new ∧
    (invoke p (groupId s) tick r (addr p j)).stamp = (tick ||| 1) + 2 := by
  let p := layout s
  let r := view s stamp
  let g : Fin 16 := ⟨groupId s,h.1⟩
  have hh := replay_slot h.2 r g tick j aligned fits
  have hx : updates s j = (replaySlot p (groupId s) tick r j).new := by
    unfold replaySlot
    rw [replay_load h.2]
    rfl
  refine ⟨?_, (congrArg Cell.stamp hh.1).symm, ?_, (post_word h j).trans hx,
    congrArg Cell.stamp hh.2⟩
  · rw [prefix_word h.2 _ _ stamp (tick ||| 3), snapshot_old h.2]
    exact (congrArg Cell.value (snapshot_old h.2 r (updates s) (tick ||| 3) j)).symm
  · rw [prefix_word h.2 _ _ stamp (tick ||| 3), prefix_ram h.2, ite_eq_left (Nat.lt_succ_self _)]
    exact hx

/-- Both directions use the same pre-state. The output of the active equations
has no independent degrees of freedom once the selector and reads are fixed. -/
theorem active_iff {s : RV.State} (h : allowed s ram) {sel : Nat → Bool} {lo hi : Nat}
    (hr : SHA4.Worker.Select sel lo hi) (id : lo + 65536*hi = groupId s) (w : Words) :
    SHA4.Worker.Active sel (words (layout s) s) w ↔ w = words (layout s) (post s) := by
  let p := layout s
  let r := view s (fun _ => 0)
  let g : Fin 16 := ⟨groupId s,h.1⟩
  have eq := SHA4.Worker.replay h.2 r 0 g hr id w
  have old : (fun j => (replaySlot p g.val 0 r j).old) = words p s := by
    funext j
    exact congrArg Cell.value (snapshot_old h.2 r (updates s) (0 ||| 3) j)
  have new : (fun j => (replaySlot p g.val 0 r j).new) = words p (post s) := by
    funext j
    rw [post_word h]
    unfold replaySlot
    rw [replay_load h.2]
    rfl
  rw [old, new] at eq
  exact eq

/-- Link the public decoder row, register-selected group, byte transition
and worker relation for a fetched instruction in this machine image. -/
theorem checked_call {s : RV.State} (pcs : List PC) (hm : s.pc ∈ pcs)
    (hh : hit full s s.pc) (h : allowed s ram) :
    let g : Fin 16 := ⟨groupId s, h.1⟩
    Checked.Successful s pcs s.pc (Checked.expected s.pc) ∧
    step ram s = some (post s) ∧
    SHA4.Worker.Select (canonical g) (groupId s) 0 ∧
    ∀ w, SHA4.Worker.Active (canonical g) (words (layout s) s) w ↔
      w = words (layout s) (post s) := by
  let g : Fin 16 := ⟨groupId s,h.1⟩
  have chosen := (SHA4.Worker.select_iff _ _ _).mpr (attainable g)
  exact ⟨Checked.individual s pcs s.pc hm hh, (outcome hh ram).trans (ite_eq_left h),
    chosen, active_iff h chosen (by simp [g])⟩

/-- The byte effects are fixed even for an arbitrary proposed post-state. -/
def Frame (s u : RV.State) : Prop :=
  u.pc = s.pc + 4 ∧ u.regFile = s.regFile ∧ u.rom = s.rom ∧
  u.input = s.input ∧ ∀ b, OutsideBytes (layout s) b → u.mem b = s.mem b

theorem ram_ext (v : Valid p rom ram) {u t : RV.State}
    (same : words p u = words p t)
    (outside : ∀ b, OutsideBytes p b → u.mem b = t.mem b) : u.mem = t.mem := by
  funext b
  by_cases h : OutsideBytes p b
  · exact outside b h
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    let k := b.toNat - addr p i
    have hk : k < 4 := by omega
    have hb : ptr p i + BitVec.ofNat 32 k = b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ptr_exact v, BitVec.toNat_ofNat]
      omega
    have byte := congrArg (fun w : RV.Word => (w >>> (8*k)).setWidth 8) (congrFun same i)
    simp only [words, RV.State.delegationRAM, RV.read_byte _ _ 4 k hk (Nat.le_refl _), hb] at byte
    exact byte

theorem frame_ext {s u t : RV.State} (h : allowed s ram)
    (fu : Frame s u) (ft : Frame s t) (same : words (layout s) u = words (layout s) t) :
    u = t := by
  obtain ⟨pcu,regu,romu,inu,outsideU⟩ := fu
  obtain ⟨pct,regt,romt,int',outsideT⟩ := ft
  have me := ram_ext h.2 same fun b e => (outsideU b e).trans (outsideT b e).symm
  cases u
  cases t
  rw [RV.State.mk.injEq]
  exact ⟨pcu.trans pct.symm, regu.trans regt.symm, romu.trans romt.symm, me, inu.trans int'.symm⟩

theorem step_iff {s : RV.State} (hh : hit full s s.pc) (h : allowed s ram)
    {sel : Nat → Bool} {lo hi : Nat} (hr : SHA4.Worker.Select sel lo hi)
    (id : lo + 65536*hi = groupId s) (u : RV.State) :
    step ram s = some u ↔
      Frame s u ∧ SHA4.Worker.Active sel (words (layout s) s) (words (layout s) u) := by
  rw [outcome hh, ite_eq_left h, Option.some.injEq, active_iff h hr id]
  constructor
  · rintro rfl
    exact ⟨post_frame h,rfl⟩
  · rintro ⟨frame, same⟩
    exact (frame_ext h frame (post_frame h) same).symm

#print axioms ram_ext
#print axioms frame_ext
#print axioms step_iff
#print axioms ptr_exact
#print axioms prefix_word
#print axioms byte_frame
#print axioms state_frame
#print axioms fetch_ok
#print axioms dispatch
#print axioms unchanged
#print axioms outcome
#print axioms next_frame
#print axioms post_frame
#print axioms post_word
#print axioms slot
#print axioms active_iff
#print axioms checked_call
end V33.Group4.Execution
