import GuestExit

/-!
SYSCOIN. Existence of the terminal execution given aligned input buffers.
ValidExecution below is a separate execution target, with no calls to the
verifier, to the recursive proof parser or to an acceptance predicate.
-/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
namespace V33.Guest.Exit
open RV NativeChain NativeChain.Boundary

def Move.aligned (s : State) : Move → Prop
  | .load _ b k => (s.getReg b + k).toNat % 4 = 0
  | .clear _ => True

def Move.supported : Move → Bool
  | .load _ b k => (b == 5 || b == 6) && k.toNat % 4 == 0
  | .clear _ => true

theorem pointers {s : State} (h5 : (s.getReg 5).toNat % 4 = 0)
    (h6 : (s.getReg 6).toNat % 4 = 0) : ∀ m ∈ moves, m.aligned s := by
  have h : moves.all Move.supported = true := by rfl
  intro m hm
  have p := List.all_eq_true.mp h _ hm
  cases m with
  | clear => trivial
  | load d b k =>
    simp only [Move.supported,Bool.and_eq_true,Bool.or_eq_true, beq_iff_eq] at p
    rw [Move.aligned, BitVec.toNat_add]
    rcases p with ⟨e|e,f⟩ <;> subst b <;> omega

theorem move_preserves {s : State} {m n : Move} (h : n.noRead m.dst)
    (align : n.aligned s) : n.aligned (m.act s) := by
  cases n with
  | clear => trivial
  | load d b k =>
    have ne : b ≠ m.dst := Ne.symm (bne_iff_ne.mp h)
    rw [Move.aligned,readReg, ite_eq_right (fun j => ne j.1)]
    exact align

theorem move_step {s : State} {m : Move}
    (h : RV.decode (read s.rom s.pc 4) = some m.asInstr)
    (hp : s.pc.toNat % 4 = 0) (hr : s.pc.toNat + 4 ≤ ROM_END) (ok : m.aligned s) :
    Group4.Execution.step (2^30) s = some (m.act s) := by
  apply Group4.Execution.unchanged
  rw [RV.step, ite_eq_left ⟨hp,hr⟩, h,Option.bind_some]
  cases m with
  | clear => rfl
  | load d b k =>
    have can : readable (s.getReg b + k) 4 := by
      rw [Move.aligned] at ok
      have hlt := (s.getReg b + k).isLt
      unfold readable RAM_END
      omega
    simp only [Move.asInstr,RV.exec,ite_true,BitVec.setWidth_eq,BitVec.signExtend_eq,
      Move.act,readAt,ite_eq_left (And.intro (show aligned (s.getReg b + k) 4 from ok) can)]
    split <;> rfl

theorem steps {s : State} {ms : List Move}
    (h : (atPC s.rom s.pc (ms.length+1)).map RV.decode = decoded ms)
    (hp : s.pc.toNat % 4 = 0) (hr : s.pc.toNat + 4*(ms.length+1) ≤ ROM_END)
    (ok : ∀ m ∈ ms, m.aligned s)
    (free : ms.Pairwise (fun a b => b.noRead a.dst = true)) :
    run ms.length s = some (advance ms s) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.length_cons, atPC, List.map_cons, decoded,
      List.cons_append, List.cons.injEq] at h
    rw [List.length_cons] at hr
    rw [List.pairwise_cons] at free
    have pc : (m.act s).pc.toNat = s.pc.toNat + 4 := by
      rw [(nextPC s m).1, BitVec.toNat_add]
      unfold ROM_END at hr
      change (s.pc.toNat + 4) % 2^32 = s.pc.toNat + 4
      omega
    rw [List.length_cons, run, move_step h.1 hp (by omega) (ok _ (by simp)),
      Option.bind_some, advance]
    apply ih _ (by rw [pc]; omega) (by rw [pc]; omega) _ free.2
    · rw [(nextPC s m).1,(nextPC s m).2]
      exact h.2
    · exact fun n hn => move_preserves (free.1 _ hn) (ok _ (by simp [hn]))

def stopped (s : State) :=
  s.pc = halt ∧ RV.decode (read s.rom s.pc 4) = some (.jal 0 0)

/-- The block at x5 is 16 words, the first eight are the application output.
No assumption is required about the values initially in the result registers. -/
theorem success_tail (s : State) (pc : s.pc = enter)
    (words : atPC s.rom enter 32 = code)
    (h5 : (s.getReg 5).toNat % 4 = 0) (h6 : (s.getReg 6).toNat % 4 = 0) :
    ∃ t, run 31 s = some t ∧ stopped t ∧ result t 10 = blockAt s 5 0 ∧
      result t 18 = blockAt s 5 32 ∧ t.rom = s.rom ∧ t.mem = s.mem ∧ t.input = s.input := by
  have p : (atPC s.rom s.pc (moves.length+1)).map RV.decode = decoded moves := by
    rw [pc, show moves.length+1 = 32 by rfl, words, exact_decode]
  have v := steps p (by rw [pc]; decide) (by rw [pc]; decide) (pointers h5 h6) (by decide)
  obtain ⟨_,loop⟩ := dispatch moves p v
  refine ⟨_,v, ⟨location s pc,loop⟩,(projection s).1,(projection s).2,?_⟩
  suffices ∀ (ms : List Move) (s : State), (advance ms s).rom = s.rom ∧
      (advance ms s).mem = s.mem ∧ (advance ms s).input = s.input from this moves s
  intro ms u
  induction ms generalizing u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons m ms ih =>
    rw [advance]
    obtain ⟨r,w,i⟩ := ih (m.act u)
    rw [r,w,i]
    cases m <;> simp only [Move.act]
    · split <;> exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩

theorem stutter (s : State) (hs : stopped s) :
    ∃ t, Group4.Execution.step (2^30) s = some t ∧ Same t s := by
  refine ⟨(s.setPC s.pc).setReg 0 (s.pc+4), Group4.Execution.unchanged _ ?_, ?_⟩
  · have g : s.pc.toNat % 4 = 0 ∧ s.pc.toNat + 4 ≤ ROM_END := by rw [hs.1]; decide
    rw [RV.step,ite_eq_left g,hs.2,Option.bind_some,RV.exec,show s.pc + 0 = s.pc by simp,
      State.jumpAligned,ite_eq_left g.1]
    rfl
  · refine ⟨rfl, ?_,rfl,rfl,rfl⟩
    intro i
    simp [State.getReg,State.setReg,State.setPC]
    split <;> simp_all

def bytesAt (s : State) (off : Nat) : Hash :=
  fun i => s.loadView (s.getReg 5 + BitVec.ofNat 32 (off+i.val))

theorem bytePack (a b c d : BitVec 8) :
    (a.zeroExtend 32 ||| ((b.zeroExtend 32 ||| ((c.zeroExtend 32 |||
       ((d.zeroExtend 32 ||| ((0 : Word) <<< 8)) <<< 8)) <<< 8)) <<< 8)) =
      NC4.Sparse.quad a b c d := by
  unfold NC4.Sparse.quad
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

theorem read_bytes (s : State) (off : Nat) : blockAt s 5 off = regs (bytesAt s off) := by
  funext i
  simp only [blockAt, readAt, RV.read, bytePack, bytesAt, regs, ← Nat.add_assoc,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem run_append (a b : Nat) (s : State) :
    run (a+b) s = (run a s).bind (run b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add,run,run,Option.bind_assoc]
    congr 1
    exact funext ih

theorem run_join {a b : Nat} {s u t : State} (h : run a s = some u)
    (v : run b u = some t) : run (a+b) s = some t := by
  rw [run_append,h,Option.bind_some]
  exact v

theorem stores_rom (s : State) (ws : List (Word × Word)) :
    (s.storeAll ws).rom = s.rom := by
  induction ws generalizing s with
  | nil => rfl
  | cons item ws ih => rw [State.storeAll, ih]; rfl

theorem instruction_rom {s t : State} {i : Instr} (ok : RV.exec s i = some t) :
    t.rom = s.rom := by
  cases i <;> simp only [RV.exec, State.jumpAligned] at ok
  all_goals try split at ok
  all_goals try split at ok
  all_goals try simp only [Option.map_some,Option.map_none] at ok
  all_goals first | contradiction | (exact (Option.some.inj ok).symm ▸ rfl) |
    (obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp ok
     unfold State.applyEffect at h
     split at h
     · rw [← Option.some.inj h]
       exact stores_rom s e.writes
     · contradiction)

theorem step_rom {s t : State} (ok : Group4.Execution.step (2^30) s = some t) :
    t.rom = s.rom := by
  rw [Group4.Execution.dispatch] at ok
  split at ok
  · rw [Group4.Execution.exec] at ok
    split at ok
    · rename_i allowed
      rw [← Option.some.inj ok]
      exact (Group4.Execution.post_frame allowed).2.2.1
    · contradiction
  · unfold RV.step at ok
    split at ok
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
      exact instruction_rom h
    · contradiction

theorem run_rom {s t : State} {n : Nat} (ok : run n s = some t) : t.rom = s.rom := by
  induction n generalizing s with
  | zero => rw [← Option.some.inj ok]
  | succ n ih =>
    rw [run] at ok
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact (ih rest).trans (step_rom first)

/-- The app program itself returns its statement in x10..x17, with x18..x25
zero. Only later recursion layers carry the recursion hash in x18..x25. -/
def fullOutput (s : State) (b : Batch) : Prop :=
  stopped s ∧ result s 10 = regs (outputStatement b) ∧ result s 18 = blank

/-- A bounded execution with an arbitrary word tape. Extra unused words are
permitted. The specific source image must be supplied by a trusted profile. -/
def ValidExecution (image text : ByteArray) (budget : Nat) (b : Batch) : Prop :=
  Group4.Guest.accepts image text = true ∧
  ∃ (tape : List Word) (n : Nat) (t : State), n ≤ budget ∧
    run n (boot image tape) = some t ∧ fullOutput t b

/-- Prove this prefix separately. No premise asserts public output registers,
the acceptance of a proof, a receipt, or the existence of a full run. -/
structure Prefix (image : ByteArray) (digest : Hash) where
  tape : List Word
  steps : Nat
  s : State
  reaches : run steps (boot image tape) = some s
  pc : s.pc = enter
  aligned5 : (s.getReg 5).toNat % 4 = 0
  aligned6 : (s.getReg 6).toNat % 4 = 0
  buffer : bytesAt s 0 = digest
  padding : bytesAt s 32 = (fun _ => 0)

theorem prefix_suffices {image text : ByteArray} {b : Batch}
    (inventory : Group4.Guest.accepts image text = true)
    (words : atPC (Group4.Guest.rom image) enter 32 = code)
    (p : Prefix image (outputStatement b)) : ValidExecution image text (p.steps + 31) b := by
  obtain ⟨t,run31,stop,h₁,h₂,_⟩ :=
    success_tail p.s p.pc ((congrArg (fun f => atPC f enter 32) (run_rom p.reaches)).trans words) p.aligned5 p.aligned6
  refine ⟨inventory,p.tape,p.steps + 31,t, le_rfl,?_,stop,?_,?_⟩
  · exact run_join p.reaches run31
  · exact h₁.trans ((read_bytes p.s 0).trans (congrArg regs p.buffer))
  · have hz : regs (fun _ => 0) = blank := by funext i; fin_cases i <;> rfl
    exact h₂.trans ((read_bytes p.s 32).trans ((congrArg regs p.padding).trans hz))

theorem hold {s t : State} (h : stopped s) (n : Nat) (ok : run n s = some t) :
    Same t s := by
  induction n generalizing s with
  | zero =>
    rw [run,Option.some.injEq] at ok
    subst t
    exact ⟨rfl,fun _ => rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,step,c,rs,rom,mem,tape⟩ := stutter s h
    rw [run,step,Option.bind_some] at ok
    have hu : stopped u := by unfold stopped; rw [c,rom]; exact h
    obtain ⟨p,r,o,m,t⟩ := ih hu ok
    exact ⟨p.trans c,fun i => (r i).trans (rs i),o.trans rom,m.trans mem,t.trans tape⟩

theorem later {s t u : State} {i j : Nat}
    (r : run i s = some t) (done : stopped t) (v : run j s = some u) (l : i ≤ j) :
    result u 10 = result t 10 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [run_append,r,Option.bind_some] at v
  exact funext (fun _ => (hold done k v).2.1 _)

/-- The same ROM and input tape cannot change the represented batch just
by stuttering at the success PC, except through an explicit collision. -/
theorem one_output {s t u : State} {i j : Nat} {a b : Batch}
    (r : run i s = some t) (ha : fullOutput t a)
    (v : run j s = some u) (hb : fullOutput u b) :
    a = b ∨ Clash keccak (preimage keccak a) (preimage keccak b) ∨
      Clash keccak (out a) (out b) := by
  have eq : result t 10 = result u 10 := by
    rcases le_total i j with ij | ji
    · exact (later r ha.1 v ij).symm
    · exact later v hb.1 r ji
  exact binding keccak a b (ha.2.1.symm.trans (eq.trans hb.2.1))

#print axioms pointers
#print axioms move_preserves
#print axioms move_step
#print axioms steps
#print axioms success_tail
#print axioms stutter
#print axioms bytePack
#print axioms read_bytes
#print axioms run_append
#print axioms run_join
#print axioms stores_rom
#print axioms instruction_rom
#print axioms step_rom
#print axioms run_rom
#print axioms prefix_suffices
#print axioms hold
#print axioms later
#print axioms one_output
end V33.Guest.Exit
