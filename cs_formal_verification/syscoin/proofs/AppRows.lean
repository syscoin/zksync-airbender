import AppDecoder

/-! SYSCOIN: Project the augmented instruction table to all six public
    decoder families. The program prefix can be shorter than the ROM. -/
open Airbender Airbender.Trace Airbender.Compiler
namespace V33.Group4
open NativePublicSetup NativeArithmetic

/-- Decoder domain selected by the text prefix, independently of the larger load image. -/
def prefixPCs (n : Nat) := (List.range n).map (fun k => BitVec.ofNat 32 (4*k))

def prefixEntries (s : RV.State) (n : Nat) := (prefixPCs n).filterMap (entry full s)

def prefixSlot (s : RV.State) (n i : Nat) :=
  if i < n then entry full s (BitVec.ofNat 32 (4*i)) else none

theorem prefix_index (s : RV.State) (n i : Nat) (hn : n ≤ decoderCapacity) (hi : i < decoderCapacity) :
    rvMachineProgramSlot (prefixEntries s n) i = prefixSlot s n i := by
  unfold decoderCapacity at hn hi
  have loc : ∀ p e, entry full s p = some e → e.pc = p := by
    intro p e h
    unfold entry at h
    split at h
    · contradiction
    · obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hd
      cases he
      rfl
  let p := BitVec.ofNat 32 (4*i)
  have hp : p.toNat = 4*i := by
    change 4*i % 2^32 = 4*i
    exact Nat.mod_eq_of_lt (by omega)
  have hm : p ∈ prefixPCs n ↔ i < n := by
    simp only [prefixPCs, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, eq⟩
      have he : (BitVec.ofNat 32 (4*k)).toNat = 4*k := Nat.mod_eq_of_lt (by omega)
      rw [eq,hp] at he
      omega
    · intro h
      exact ⟨i,h,rfl⟩
  have h := index_reads _ loc (prefixPCs n) p
  rw [hp,if_congr hm rfl rfl] at h
  exact h

noncomputable def projected (f : RVMachineDecoderFamily) (slot : Option Entry) : List F :=
  let width := (NativeLookups.circuitFor f).generic_lookup_tables_width
  let absent : List F := List.replicate (width - if tagged f then 1 else 0) (-1)
  let body := match slot with
    | none => absent
    | some e => if e.data.family = f then maskRow f ((e.data.row e.pc).map (fun (n : Nat) => (n : F))) else absent
  if tagged f then body ++ [46] else body

/-- Actual native public row at the compiled decoder offset, for every family and slot. -/
theorem public_prefix_row (f : RVMachineDecoderFamily) (s : RV.State) (n i : Nat)
    (hn : n ≤ decoderCapacity) (hi : i < decoderCapacity) :
    genericRow f s (prefixEntries s n) ((NativeLookups.circuitFor f).offset_for_decoder_table + i) =
      projected f (prefixSlot s n i) := by
  unfold genericRow
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ i), ite_false, Nat.add_sub_cancel_left, hi, ite_true]
  unfold decoderRow
  rw [prefix_index s n i hn hi]
  cases prefixSlot s n i <;> rfl

theorem word_load (s : RV.State) (p : List Entry) (k : Nat) (hk : k < 1048576) :
    genericRow (.pooled .wordMemory) s p (k+1) =
      (NativeFixedRows.wordMemory (ROM.wordsRV s) (Fin.ofNat 1048577 (k+1))).toList.map
        (fun (n : Nat) => (n : F)) := by
  have h : k+1 < (NativeLookups.circuitFor (.pooled .wordMemory)).offset_for_decoder_table := by
    change k+1 < 1048577
    omega
  unfold genericRow
  rw [ite_eq_left h]
  rfl

theorem subword_load (s : RV.State) (p : List Entry) (k : Nat) (hk : k < 13238273) :
    genericRow (.pooled .subwordMemory) s p k =
      (Verification.subwordRow (ROM.wordsRV s) (Fin.ofNat 13238273 k)).toList.map
        (fun (n : Nat) => (n : F)) := by
  have h : k < (NativeLookups.circuitFor (.pooled .subwordMemory)).offset_for_decoder_table := hk
  unfold genericRow
  rw [ite_eq_left h]
  rfl

end V33.Group4
#print axioms V33.Group4.prefix_index
#print axioms V33.Group4.public_prefix_row
#print axioms V33.Group4.word_load
#print axioms V33.Group4.subword_load
