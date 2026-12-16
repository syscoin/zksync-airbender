import GuestMetadataQuery
import Proven.KernelRfl

/-!
SYSCOIN. Read the metadata length, three U256 prices, four u64s and a
zero-padded B160 in the precise BlockMetadataFromOracle::from_iter order at
fe795895. The length is an input value. This lemma does not assume
the remaining 2,064 words exist or that later payload checks pass.
-/
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000

namespace V33.Guest.Metadata
open RV V33.Guest.Exit V33.Guest.Boot

abbrev Fields := Fin 37 → Word

def reply (f : Fields) (rest : List Word) : List Word := 2102 :: (List.ofFn f ++ 0 :: rest)

def firstFields : Program :=
  block 0x02ee8c [
    0x7c051073, 0x7c099073, 0x7c0014f3, 0x00049463] ++
  block 0x02eea0 [
    0x7c0010f3, 0x01249463] ++
  block 0x02eeac [
    0x7c001b73, 0x00200513, 0x00a49463] ++
  block 0x02eebc [
    0x7c001bf3, 0x00300513, 0x00a49463] ++
  block 0x02eecc [
    0x7c001a73, 0x00400513, 0x00a49463] ++
  block 0x02eedc [
    0x7c001af3, 0x00500513, 0x00a49463] ++
  block 0x02eeec [
    0x7c001ff3, 0x00600513, 0x00a49463] ++
  block 0x02eefc [
    0x7c001973, 0x00700513, 0x00a49463] ++
  block 0x02ef0c [
    0x7c001ef3, 0x00800513, 0x00a49463] ++
  block 0x02ef1c [
    0x7c001f73, 0x00900513, 0x00a49463] ++
  block 0x02ef2c [
    0x7c0013f3, 0x00a00513, 0x00a49463] ++
  block 0x02ef3c [
    0x7c001e73, 0x00b00513, 0x00a49463] ++
  block 0x02ef4c [
    0x7c0012f3, 0x00c00513, 0x00a49463] ++
  block 0x02ef5c [
    0x7c001673, 0x00d00513, 0x00a49463] ++
  block 0x02ef6c [
    0x7c0016f3, 0x00e00513, 0x00a49463] ++
  block 0x02ef7c [
    0x7c001773, 0x00f00513, 0x00a49463] ++
  block 0x02ef8c [
    0x7c0017f3, 0x01000513, 0x00a49463] ++
  block 0x02ef9c [
    0x7c001873, 0x01100513, 0x00a49463] ++
  block 0x02efac [
    0x7c0018f3, 0x01200513, 0x00a49463] ++
  block 0x02efbc [
    0x1e512623, 0x7c0012f3, 0x01300513, 0x00a49463] ++
  block 0x02efd0 [
    0x7c001373, 0x01400513, 0x00a49463] ++
  block 0x02efe0 [
    0x1fc12223, 0x1e712423, 0x7c0013f3, 0x01500513, 0x00a49463] ++
  block 0x02eff8 [
    0x7c001e73, 0x01600513, 0x00a49463] ++
  block 0x02f008 [
    0x1de12e23, 0x1fd12023, 0x7c001ef3, 0x01700513, 0x00a49463] ++
  block 0x02f020 [
    0x7c001f73, 0x01800513, 0x00a49463] ++
  block 0x02f030 [
    0x1d212a23, 0x1df12c23, 0x7c001ff3, 0x01900513, 0x00a49463] ++
  block 0x02f048 [
    0x7c001973, 0x01a00513, 0x00a49463] ++
  block 0x02f058 [
    0x1d512623, 0x1d412823, 0x7c001a73, 0x01b00513, 0x00a49463] ++
  block 0x02f070 [
    0x7c001af3, 0x01c00513, 0x00a49463] ++
  block 0x02f080 [
    0x7c001573, 0x1ea12a23, 0x01d00513, 0x00a49463] ++
  block 0x02f094 [
    0x1d712223, 0x1d612423, 0x01e00513, 0x7c001b73, 0x00a49463] ++
  block 0x02f0ac [
    0x01f00513, 0x7c001bf3, 0x00a49463] ++
  block 0x02f0bc [
    0x02600513, 0x7c001c73, 0x1d812023, 0x00a4f463] ++
  block 0x02f0d0 [
    0x7c001573, 0x1aa12e23, 0x7c001573, 0x1aa12623, 0x7c001573,
    0x1aa12a23, 0x7c001573, 0x1aa12823, 0x7c001573, 0x1aa12c23,
    0x7c001573, 0x00050463] ++
  block 0x02f104 [
    0x16112023, 0x17712223, 0x1f612c23, 0x17512423, 0x17412623,
    0x17212823, 0x17f12a23, 0x17e12c23, 0x17d12e23, 0x19c12023,
    0x18712223, 0x18612423, 0x18512623, 0x19112823, 0x19012a23,
    0x18f12c23, 0x18e12e23, 0x1ad12023, 0x1ac12223, 0x1ab12423]

def metadataOK (image : ByteArray) : Bool :=
  queryOK image && loaded (Group4.Guest.rom image) firstFields

/-- Check the two outgoing CSR instructions separately from the replay
of the reply. The ISA has no externally observable query log. -/
theorem request_words :
    (firstFields.take 2).map (fun p => (p.1, RV.decode p.2)) =
    [(0x2ee8c,some (.inputWrite 10)), (0x2ee90,some (.inputWrite 19))] := by kernel_rfl

def setup (s : State) (f : Fields) (rest : List Word) : State :=
  { s with
    pc := 0x2ee8c
    input := reply f rest
    regFile := fun i => if i = 2 then 0x22f8c00 else if i = 18 then 1 else s.regFile i }

theorem setup_eq {s : State} {f : Fields} {rest : List Word}
    (h : query s) (src : s.input = reply f rest) : setup s f rest = s := by
  simp only [query,Bool.and_eq_true,beq_iff_eq] at h
  have reg : (setup s f rest).regFile = s.regFile := by
    funext i
    simp only [setup]
    split_ifs
    · subst i; exact h.1.1.1.2.symm
    · subst i; exact h.2.symm
    · rfl
  change { s with
    pc := 0x2ee8c, input := reply f rest, regFile := (setup s f rest).regFile } = s
  rw [reg,← src,← h.1.1.1.1]

def observe (s : State) : List Word :=
  let m := fun a => read s.mem a 4
  [m 0x22f8d60,m 0x22f8dc8,m 0x22f8dc4,m 0x22f8dd0,m 0x22f8dcc,m 0x22f8dd8,m 0x22f8dd4,m 0x22f8de0,
   m 0x22f8ddc,m 0x22f8de8,m 0x22f8de4,m 0x22f8dec,m 0x22f8da4,m 0x22f8da0,m 0x22f8d9c,m 0x22f8d98,
   m 0x22f8d94,m 0x22f8d90,m 0x22f8d8c,m 0x22f8d88,m 0x22f8d84,m 0x22f8d80,m 0x22f8d7c,m 0x22f8d78,
   m 0x22f8d74,m 0x22f8d70,m 0x22f8d6c,m 0x22f8d68,m 0x22f8df4,m 0x22f8df8,m 0x22f8d64,m 0x22f8dc0,
   m 0x22f8dbc,m 0x22f8dac,m 0x22f8db4,m 0x22f8db0,m 0x22f8db8]

def restored (w : Word) : Word := read (write (fun _ => 0) 0 w 4) 0 4

theorem restored_eq (w : Word) : restored w = w := read_write_same4 _ _ _

def readFields (s : State) := (s.pc,s.getReg 9,s.getReg 10,observe s)

theorem fields_trace (s : State) (f : Fields) (rest : List Word) :
    (replay firstFields (setup s f rest)).map readFields =
      some (0x2f154,2102,0,List.ofFn f) := by
  have q : (replay firstFields (setup s f rest)).map readFields = some
      (0x2f154,2102,0,(List.ofFn f).map restored) := by kernel_rfl
  have id : restored = _root_.id := funext restored_eq
  rw [id,List.map_id] at q
  exact q

theorem fields_cost : inputCost firstFields = 39 := by decide +kernel

def afterFields (image : ByteArray) (f : Fields) (rest : List Word) : State :=
  let s := afterHeader image (reply f rest)
  (Exit.run 462 s).getD s

theorem read_metadata {image : ByteArray} (ok : metadataOK image) (f : Fields) (rest : List Word) :
    Exit.run 462 (afterHeader image (reply f rest)) = some (afterFields image f rest) ∧
    (afterFields image f rest).input = rest ∧
    readFields (afterFields image f rest) = (0x2f154,2102,0,List.ofFn f) := by
  obtain ⟨pr,fields⟩ := Bool.and_eq_true_iff.mp ok
  have head := (read_config (Bool.and_eq_true_iff.mp pr).1 (reply f rest)).1
  obtain ⟨queryRun,src,checked⟩ := to_query pr (reply f rest)
  let s := beforeQuery image (reply f rest)
  have trace := fields_trace s f rest
  rw [setup_eq checked src] at trace
  cases step : replay firstFields s with
  | none => simp [step,s] at trace
  | some t =>
    rw [step,Option.map_some,Option.some.injEq] at trace
    have localCode : loaded s.rom firstFields := by
      rw [show s.rom = Group4.Guest.rom image from run_rom (run_join head queryRun)]
      exact fields
    have total := run_join queryRun (replay_run localCode step)
    rw [show 318 + firstFields.length = 462 by decide +kernel] at total
    have endEq : afterFields image f rest = t := by
      simp only [afterFields,total,Option.getD_some]
    rw [endEq]
    refine ⟨total,?_,trace⟩
    rw [remaining_input step,fields_cost,src,reply,List.drop_succ_cons]
    rw [show 38 = (List.ofFn f).length + 1 by rw [List.length_ofFn],
        ← List.drop_drop,List.drop_left]
    rfl

theorem from_boot {image : ByteArray} (ok : metadataOK image) (f : Fields) (rest : List Word) :
    Exit.run 76538 (boot image (batchHeader ++ reply f rest)) = some (afterFields image f rest) :=
  run_join (read_config (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 _).1
    (read_metadata ok f rest).1

#print axioms request_words
#print axioms setup_eq
#print axioms restored_eq
#print axioms fields_trace
#print axioms fields_cost
#print axioms read_metadata
#print axioms from_boot
end V33.Guest.Metadata
