import Human.Compiler.NativePublicSetup
import Std.Data.TreeMap.Lemmas

/-! A conservative extension of the decoder image only. The upstream RV ISA,
    execution semantics, compilation target and all theorem premises are unchanged. -/
open Airbender Airbender.Trace Airbender.Compiler
namespace V33.Group4
abbrev PC := BitVec 32
abbrev Entry := RVMachineProgramEntry
abbrev Config := RVMachineConfig
abbrev full : Config := .unrolledFullUnsigned
abbrev bits : RV.Word := 0x7d201073
abbrev csr : BitVec 12 := 0x7d2
abbrev addSub : RVMachineDecoderFamily := .pooled .addSub

theorem bit_fields :
    bits.extractLsb' 0 7 = 0x73 ∧ bits.extractLsb' 7 5 = 0 ∧
    bits.extractLsb' 12 3 = 1 ∧ bits.extractLsb' 15 5 = 0 ∧
    bits.extractLsb' 20 12 = csr := by decide

theorem upstream_none : RV.decode bits = none := by rfl
theorem csr_absent : RV.DelegationKind.ofCsr csr = none := by rfl

/-- The new descriptor has no RV.Instr execution interpretation. -/
inductive Descriptor where
  | inherited (instruction : RV.Instr)
  | sha256Group4

def decode (cfg : Config) (w : RV.Word) : Option Descriptor :=
  if cfg = full ∧ w = bits then some .sha256Group4
  else (RV.decode w).map .inherited

theorem typed_iff (cfg : Config) (w : RV.Word) :
    decode cfg w = some .sha256Group4 ↔ cfg = full ∧ w = bits := by
  unfold decode
  split
  · simp_all
  · cases RV.decode w <;> simp_all

theorem preserves_decode (cfg : Config) (w : RV.Word) (i : RV.Instr)
    (h : RV.decode w = some i) : decode cfg w = some (.inherited i) := by
  have hw : w ≠ bits := by
    rintro rfl
    rw [upstream_none] at h
    contradiction
  unfold decode
  rw [ite_eq_right (fun e => hw e.2), h]
  rfl

/-- Same field layout as the imported AddSub delegation projection. -/
def addSubFields (request : BitVec 12) : RVMachineDecoderData :=
  ⟨addSub, 0, request.toNat, 0, ⟨0, 0⟩, 128, 0⟩

theorem delegation_layout (kind : RV.DelegationKind) (h : full.admitsDelegation kind = true) :
    rvMachineDecoderFields full (.delegate kind) = some (addSubFields kind.csr) := by
  unfold rvMachineDecoderFields
  rw [rvMachineExtraFields, ite_eq_left h]
  rfl

def metadata (cfg : Config) : Descriptor → Option RVMachineDecoderData
  | .inherited i => rvMachineDecoderFields cfg i
  | .sha256Group4 => if cfg = full then some (addSubFields csr) else none

theorem full_group4 : (decode full bits).bind (metadata full) = some (addSubFields csr) := by rfl

def groupEntry (pc : PC) : Entry := ⟨pc, bits, addSubFields csr⟩

theorem addSub_row (pc : PC) :
    (groupEntry pc).data.family = addSub ∧
    (groupEntry pc).data.row pc =
      #v[pc.toNat % 65536, pc.toNat / 65536, 0, 0x7d2, 0, 0, 0, 0, 128] := by
  exact ⟨rfl, rfl⟩

def entry (cfg : Config) (s : RV.State) (pc : PC) : Option Entry := do
  if ¬rvProgramFetchAllowed pc then none else
  let w := RV.read s.rom pc 4
  let desc ← decode cfg w
  let data ← metadata cfg desc
  pure ⟨pc, w, data⟩

def hit (cfg : Config) (s : RV.State) (pc : PC) : Bool :=
  decide (cfg = full ∧ rvProgramFetchAllowed pc ∧ RV.read s.rom pc 4 = bits)

theorem upstream_at_group4 (cfg : Config) (s : RV.State) (pc : PC)
    (hw : RV.read s.rom pc 4 = bits) : rvMachineProgramEntryWith cfg s pc = none := by
  simp only [rvMachineProgramEntryWith, hw, upstream_none]
  split <;> rfl

theorem entry_cases (cfg : Config) (s : RV.State) (pc : PC) :
    entry cfg s pc = if hit cfg s pc then some (groupEntry pc)
      else rvMachineProgramEntryWith cfg s pc := by
  by_cases hf : rvProgramFetchAllowed pc
  · by_cases h : cfg = full ∧ RV.read s.rom pc 4 = bits
    · obtain ⟨rfl, hw⟩ := h
      simp only [entry, hit, hw, hf]
      rfl
    · have hn : ¬(cfg = full ∧ rvProgramFetchAllowed pc ∧ RV.read s.rom pc 4 = bits) :=
        fun e => h ⟨e.1, e.2.2⟩
      simp only [hit, hn, decide_false, Bool.false_eq_true, ite_false]
      simp only [entry, ite_false,
        rvMachineProgramEntryWith, hf, not_true_eq_false, decode, h]
      cases RV.decode (RV.read s.rom pc 4) <;> rfl
  · simp [entry, hit, hf, rvMachineProgramEntryWith]

theorem entry_preserves (cfg : Config) (s : RV.State) (pc : PC) (e : Entry)
    (h : rvMachineProgramEntryWith cfg s pc = some e) : entry cfg s pc = some e := by
  rw [entry_cases, h]
  split
  · rename_i hh
    have hw := (of_decide_eq_true hh).2.2
    rw [upstream_at_group4 cfg s pc hw] at h
    contradiction
  · rfl

theorem upstream_location (cfg : Config) (s : RV.State) (pc : PC) (e : Entry)
    (h : rvMachineProgramEntryWith cfg s pc = some e) :
    e.pc = pc ∧ e.bits = RV.read s.rom pc 4 ∧ e.bits ≠ bits := by
  have hn : RV.read s.rom pc 4 ≠ bits := by
    intro he
    rw [upstream_at_group4 cfg s pc he] at h
    contradiction
  unfold rvMachineProgramEntryWith at h
  split at h
  · contradiction
  · obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hd
    cases he
    exact ⟨rfl, rfl, hn⟩

theorem entry_pc (cfg : Config) (s : RV.State) (pc : PC) (e : Entry)
    (h : entry cfg s pc = some e) : e.pc = pc := by
  rw [entry_cases] at h
  split at h
  · cases h
    rfl
  · exact (upstream_location cfg s pc e h).1

def image (cfg : Config) (s : RV.State) (pcs : List PC) : List Entry :=
  pcs.filterMap (entry cfg s)

/-- Erasing the supplemental rows recovers the entire original program, including order. -/
theorem conservative_image (cfg : Config) (s : RV.State) (pcs : List PC) :
    some ((image cfg s pcs).filter (fun e => decide (e.bits ≠ bits))) =
      rvMachineProgramImage cfg s pcs := by
  unfold image rvMachineProgramImage
  rw [List.filter_filterMap]
  apply congrArg some
  apply List.filterMap_congr
  intro pc _
  rw [entry_cases]
  split
  · rename_i h
    rw [upstream_at_group4 cfg s pc (of_decide_eq_true h).2.2]
    rfl
  · cases h : rvMachineProgramEntryWith cfg s pc with
    | none => rfl
    | some e =>
      have hn := (upstream_location cfg s pc e h).2.2
      simp only [Option.filter]
      rw [ite_eq_left (decide_eq_true hn)]

/-- Exactly the selected aligned words occur as supplemental entries, in order. -/
theorem additional_image (cfg : Config) (s : RV.State) (pcs : List PC) :
    (image cfg s pcs).filter (fun e => decide (e.bits = bits)) =
      (pcs.filter (hit cfg s)).map groupEntry := by
  unfold image
  rw [List.filter_filterMap, ← List.filterMap_eq_map, List.filterMap_filter]
  apply List.filterMap_congr
  intro pc _
  rw [entry_cases]
  split
  · rfl
  · cases h : rvMachineProgramEntryWith cfg s pc with
    | none => rfl
    | some e =>
      have hn := (upstream_location cfg s pc e h).2.2
      simp only [Option.filter, hn, decide_false]
      rfl

theorem index_reads (f : PC → Option Entry)
    (loc : ∀ pc e, f pc = some e → e.pc = pc)
    (pcs : List PC) (pc : PC) :
    (rvMachineProgramIndex (pcs.filterMap f))[pc.toNat]? =
      if pc ∈ pcs then f pc else none := by
  induction pcs with
  | nil => simp [rvMachineProgramIndex]
  | cons head tail ih =>
    rw [List.filterMap_cons]
    cases hh : f head with
    | none =>
      by_cases h : head = pc
      · subst head
        simp only [ih, hh, ite_self]
      · simp only [ih, List.mem_cons, Ne.symm h, false_or]
    | some e =>
      change ((rvMachineProgramIndex (tail.filterMap f)).insert e.pc.toNat e)[pc.toNat]? = _
      simp only [Std.TreeMap.getElem?_insert, loc _ _ hh, compare_eq_iff_eq, BitVec.toNat_inj]
      by_cases h : head = pc
      · subst head
        simp [hh]
      · simp only [h, ite_false, ih, List.mem_cons, Ne.symm h, false_or]

def inheritedImage (cfg : Config) (s : RV.State) (pcs : List PC) : List Entry :=
  pcs.filterMap (rvMachineProgramEntryWith cfg s)

theorem original_image (cfg : Config) (s : RV.State) (pcs : List PC) :
    rvMachineProgramImage cfg s pcs = some (inheritedImage cfg s pcs) := rfl

theorem slot_change (cfg : Config) (s : RV.State) (pcs : List PC)
    (pc : PC) (ha : pc.toNat % 4 = 0) :
    rvMachineProgramSlot (image cfg s pcs) (pc.toNat / 4) =
      if pc ∈ pcs ∧ hit cfg s pc then some (groupEntry pc)
      else rvMachineProgramSlot (inheritedImage cfg s pcs) (pc.toNat / 4) := by
  have halign : 4 * (pc.toNat / 4) = pc.toNat := by omega
  have hloc : ∀ p e, rvMachineProgramEntryWith cfg s p = some e → e.pc = p :=
    fun p e h => (upstream_location cfg s p e h).1
  simp only [rvMachineProgramSlot, image, inheritedImage, halign,
    index_reads _ hloc, index_reads _ (entry_pc cfg s)]
  rw [entry_cases]
  by_cases h : pc ∈ pcs <;> simp only [h, true_and, false_and, ite_true, ite_false]

theorem at_hit (cfg : Config) (s : RV.State) (pcs : List PC) (pc : PC)
    (hm : pc ∈ pcs) (hh : hit cfg s pc) :
    rvMachineProgramSlot (inheritedImage cfg s pcs) (pc.toNat / 4) = none ∧
    rvMachineProgramSlot (image cfg s pcs) (pc.toNat / 4) = some (groupEntry pc) := by
  have hv := of_decide_eq_true hh
  have halign : 4 * (pc.toNat / 4) = pc.toNat := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv.2.1.2)
  have hloc : ∀ p e, rvMachineProgramEntryWith cfg s p = some e → e.pc = p :=
    fun p e h => (upstream_location cfg s p e h).1
  constructor
  · simp only [rvMachineProgramSlot, inheritedImage, halign, index_reads _ hloc,
      hm, ite_true, upstream_at_group4 cfg s pc hv.2.2]
  · rw [slot_change cfg s pcs pc hv.2.1.2, ite_eq_left ⟨hm, hh⟩]

theorem public_projection (cfg : Config) (s : RV.State) (pcs : List PC) (pc : PC)
    (hm : pc ∈ pcs) (hh : hit cfg s pc) :
    NativePublicSetup.decoderRow addSub (image cfg s pcs) (pc.toNat / 4) =
      NativePublicSetup.maskRow addSub
        (#v[pc.toNat % 65536, pc.toNat / 65536, 0, 0x7d2, 0, 0, 0, 0, 128].map
          (fun n : Nat => (n : NativeArithmetic.F))) := by
  unfold NativePublicSetup.decoderRow
  rw [(at_hit cfg s pcs pc hm hh).2]
  rfl

/-- The 64 aligned addresses in the checked fe795895 app.text inventory. -/
def sites : List PC :=
  [0x117250, 0x117260, 0x117270, 0x117280, 0x117290, 0x1172a0, 0x1172b0, 0x1172c0,
   0x1172d0, 0x1172e0, 0x1172f0, 0x117300, 0x117310, 0x117320, 0x117330, 0x117340,
   0x117880, 0x117890, 0x1178a0, 0x1178b0, 0x1178c0, 0x1178d0, 0x1178e0, 0x1178f0,
   0x117900, 0x117910, 0x117920, 0x117930, 0x117940, 0x117950, 0x117960, 0x117970,
   0x117d88, 0x117d98, 0x117da8, 0x117db8, 0x117dc8, 0x117dd8, 0x117de8, 0x117df8,
   0x117e08, 0x117e18, 0x117e28, 0x117e38, 0x117e48, 0x117e58, 0x117e68, 0x117e78,
   0x1181a4, 0x1181b4, 0x1181c4, 0x1181d4, 0x1181e4, 0x1181f4, 0x118204, 0x118214,
   0x118224, 0x118234, 0x118244, 0x118254, 0x118264, 0x118274, 0x118284, 0x118294]

theorem site_count : sites.length = 64 := by rfl

theorem site_nodup : sites.Nodup := by
  have h : sites.IsChain (· < ·) := by decide
  exact h.pairwise.nodup

theorem site_bounds : ∀ pc ∈ sites, rvProgramFetchAllowed pc ∧
    pc.toNat + 4 ≤ 1242704 ∧ pc.toNat / 4 < NativePublicSetup.decoderCapacity := by
  have h : sites.all (fun pc => decide (pc.toNat % 4 = 0 ∧ pc.toNat + 4 ≤ 1242704)) := by
    decide +kernel
  intro pc hm
  have hb := of_decide_eq_true (List.all_eq_true.mp h pc hm)
  unfold rvProgramFetchAllowed RV.ROM_END NativePublicSetup.decoderCapacity
  omega

/-- Byte provenance of the extracted words, separated from the interpretation of those bytes. -/
def HasBytes (s : RV.State) (pc : PC) : Prop :=
  s.rom pc = 0x73 ∧ s.rom (pc+1) = 0x10 ∧
  s.rom (pc+1+1) = 0x20 ∧ s.rom (pc+1+1+1) = 0x7d

theorem reads_word (s : RV.State) (pc : PC) (h : HasBytes s pc) :
    RV.read s.rom pc 4 = bits := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [RV.read, h0, h1, h2, h3]
  rfl

theorem observed_entries (s : RV.State) (h : ∀ pc ∈ sites, HasBytes s pc) :
    rvMachineProgramImage full s sites = some [] ∧ image full s sites = sites.map groupEntry := by
  have hidden : ∀ pc ∈ sites, rvMachineProgramEntryWith full s pc = none :=
    fun pc hm => upstream_at_group4 _ _ _ (reads_word s pc (h pc hm))
  have present : ∀ pc ∈ sites, entry full s pc = some (groupEntry pc) := by
    intro pc hm
    have hh : hit full s pc := decide_eq_true ⟨rfl, (site_bounds pc hm).1, reads_word s pc (h pc hm)⟩
    rw [entry_cases, ite_eq_left hh]
  constructor
  · unfold rvMachineProgramImage
    rw [List.filterMap_congr (g := fun _ => none) hidden]
    simp
  · unfold image
    rw [← List.filterMap_eq_map]
    exact List.filterMap_congr present

theorem exact_image (s : RV.State) (pcs : List PC)
    (inventory : pcs.filter (hit full s) = sites) :
    ((image full s pcs).filter (fun e => decide (e.bits = bits))) = sites.map groupEntry ∧
    some ((image full s pcs).filter (fun e => decide (e.bits ≠ bits))) =
      rvMachineProgramImage full s pcs ∧
    ∀ pc ∈ sites, rvMachineProgramSlot (inheritedImage full s pcs) (pc.toNat / 4) = none ∧
      rvMachineProgramSlot (image full s pcs) (pc.toNat / 4) = some (groupEntry pc) := by
  refine ⟨?_, conservative_image _ _ _, ?_⟩
  · rw [additional_image, inventory]
  · intro pc hm
    rw [← inventory] at hm
    obtain ⟨hp, hh⟩ := List.mem_filter.mp hm
    exact at_hit full s pcs pc hp hh

theorem addSub_columns :
    (NativeLookups.circuitFor addSub).decode_table_columns_mask =
      #[true,true,true,true,true,true,true,false,true] := by rfl

theorem addSub_width :
    (NativeLookups.circuitFor addSub).generic_lookup_tables_width = 8 := by rfl

theorem addSub_offset :
    (NativeLookups.circuitFor addSub).offset_for_decoder_table = 0 := by rfl

theorem new_mask_legal (pc : PC) :
    0 < (groupEntry pc).data.mask ∧ (groupEntry pc).data.mask < babyBearModulus := by
  change 0 < 128 ∧ 128 < babyBearModulus
  decide

theorem omitted_zero (pc : PC) (i : Fin 9)
    (h : (NativeLookups.circuitFor (groupEntry pc).data.family).decode_table_columns_mask[i.val]?.getD
        false = false) : ((groupEntry pc).data.row pc)[i] = 0 := by
  change (NativeLookups.circuitFor addSub).decode_table_columns_mask[i.val]?.getD false = false at h
  rw [addSub_columns] at h
  fin_cases i <;> first | rfl | contradiction

open NativeArithmetic in
theorem eight_columns (s : RV.State) (pcs : List PC) (pc : PC)
    (hm : pc ∈ pcs) (hh : hit full s pc) :
    NativePublicSetup.decoderRow addSub (inheritedImage full s pcs) (pc.toNat / 4) =
        List.replicate 8 (-1 : F) ∧
    NativePublicSetup.decoderRow addSub (image full s pcs) (pc.toNat / 4) =
      ([pc.toNat % 65536, pc.toNat / 65536, 0, 0x7d2, 0, 0, 0, 128] : List Nat).map
        (fun n : Nat => (n : F)) := by
  constructor
  · unfold NativePublicSetup.decoderRow
    rw [(at_hit full s pcs pc hm hh).1]
    rfl
  · rw [public_projection full s pcs pc hm hh]
    unfold NativePublicSetup.maskRow
    rw [addSub_columns]
    simp

/-- This discharges metadata and size preservation only. The actual lookup row equality
    for the new program is intentionally a premise, never inferred from the old setup. -/
theorem updated_bound (s : RV.State) (pcs : List PC) (oldTables actual : ProgramLookupRows)
    (prior : NativePublicSetup.Bound s (inheritedImage full s pcs) oldTables)
    (cap : pcs.length ≤ NativePublicSetup.decoderCapacity)
    (binding : actual = NativePublicSetup.rows s (image full s pcs)) :
    NativePublicSetup.Bound s (image full s pcs) actual := by
  have split_mem : ∀ e ∈ image full s pcs, e ∈ inheritedImage full s pcs ∨ e = groupEntry e.pc := by
    intro e he
    obtain ⟨pc, hp, hf⟩ := List.mem_filterMap.mp he
    rw [entry_cases] at hf
    split at hf
    · cases hf
      exact Or.inr rfl
    · exact Or.inl (List.mem_filterMap.mpr ⟨pc, hp, hf⟩)
  refine ⟨binding, le_trans (List.length_filterMap_le _ _) cap, ?_, ?_⟩
  · intro e he
    rcases split_mem e he with h | h
    · exact prior.mask e h
    · rw [h]
      exact Or.inl (new_mask_legal _)
  · intro e he
    rcases split_mem e he with h | h
    · exact prior.omitted e h
    · rw [h]
      exact omitted_zero _

/-- A sparse witness consists only of the recorded 64 words. Zero outside the sample
    is a placeholder and makes no assertion about the other application words. -/
def sample : RV.State where
  pc := 0
  regFile := fun _ => 0
  mem := fun _ => 0
  rom := fun p =>
    if sites.contains (BitVec.ofNat 32 (4 * (p.toNat / 4))) then
      match p.toNat % 4 with
      | 0 => 0x73
      | 1 => 0x10
      | 2 => 0x20
      | _ => 0x7d
    else 0

theorem sample_bytes : ∀ pc ∈ sites, HasBytes sample pc := by
  have h : sites.all (fun pc =>
      sample.rom pc == 0x73 && sample.rom (pc+1) == 0x10 &&
      sample.rom (pc+1+1) == 0x20 && sample.rom (pc+1+1+1) == 0x7d) := by
    decide +kernel
  intro pc hp
  have hv := List.all_eq_true.mp h pc hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩

theorem witnessed_image :
    rvMachineProgramImage full sample sites = some [] ∧
    image full sample sites = sites.map groupEntry ∧
    (image full sample sites).length = 64 := by
  have h := observed_entries sample sample_bytes
  refine ⟨h.1, h.2, ?_⟩
  rw [h.2, List.length_map, site_count]

open NativeArithmetic in
theorem sample_rows : ∀ pc ∈ sites,
    rvMachineProgramSlot (inheritedImage full sample sites) (pc.toNat / 4) = none ∧
    rvMachineProgramSlot (image full sample sites) (pc.toNat / 4) = some (groupEntry pc) ∧
    NativePublicSetup.decoderRow addSub (inheritedImage full sample sites) (pc.toNat / 4) =
      List.replicate 8 (-1 : F) ∧
    NativePublicSetup.decoderRow addSub (image full sample sites) (pc.toNat / 4) =
      ([pc.toNat % 65536, pc.toNat / 65536, 0, 0x7d2, 0, 0, 0, 128] : List Nat).map
        (fun n : Nat => (n : F)) := by
  intro pc hm
  have hh : hit full sample pc :=
    decide_eq_true ⟨rfl, (site_bounds pc hm).1, reads_word sample pc (sample_bytes pc hm)⟩
  have hr := at_hit full sample sites pc hm hh
  exact ⟨hr.1, hr.2, eight_columns sample sites pc hm hh⟩

theorem hit_mem (cfg : Config) (s : RV.State) (pcs : List PC) (pc : PC)
    (hm : pc ∈ pcs) (hh : hit cfg s pc) : groupEntry pc ∈ image cfg s pcs := by
  refine List.mem_filterMap.mpr ⟨pc, hm, ?_⟩
  rw [entry_cases, ite_eq_left hh]

/-- This is the original query-membership predicate. No CPU witness is presumed. -/
theorem addSub_membership (s : RV.State) (pcs : List PC) (pc : PC)
    (hm : pc ∈ pcs) (hh : hit full s pc) :
    Machine.Decoded (p := babyBearModulus) addSub
      (#v[pc.toNat % 65536, pc.toNat / 65536, 0, 0x7d2, 0, 0, 0, 0, 128].map
        (fun n : Nat => (n : ZMod babyBearModulus))) (image full s pcs) :=
  ⟨groupEntry pc, hit_mem full s pcs pc hm hh, rfl, rfl⟩

theorem special5_unchanged (cfg : Config) (s : RV.State) (pcs : List PC) :
    Machine.NoSpecial5 (image cfg s pcs) ↔ Machine.NoSpecial5 (inheritedImage cfg s pcs) := by
  constructor
  · intro h e he
    obtain ⟨pc, hp, hentry⟩ := List.mem_filterMap.mp he
    exact h e (List.mem_filterMap.mpr ⟨pc, hp, entry_preserves cfg s pc e hentry⟩)
  · intro h e he
    obtain ⟨pc, hp, hentry⟩ := List.mem_filterMap.mp he
    rw [entry_cases] at hentry
    split at hentry
    · cases hentry
      change RV.decode bits ≠ some _
      rw [upstream_none]
      exact nofun
    · exact h e (List.mem_filterMap.mpr ⟨pc, hp, hentry⟩)

/-- The original BootInputs.programImage cannot certify this extended image by
    choosing different addresses. Its unmodified hypothesis must be respected. -/
theorem requires_lift (s : RV.State) (pcs : List PC) (pc : PC)
    (hm : pc ∈ pcs) (hh : hit full s pc) :
    ¬ ∃ addresses, rvMachineProgramImage full s addresses = some (image full s pcs) := by
  rintro ⟨addresses, he⟩
  have h := hit_mem full s pcs pc hm hh
  unfold rvMachineProgramImage at he
  rw [← Option.some.inj he] at h
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h
  exact (upstream_location full s p (groupEntry pc) hp).2.2 rfl

theorem count_delta (cfg : Config) (s : RV.State) (pcs : List PC) :
    (image cfg s pcs).length =
      (inheritedImage cfg s pcs).length + (pcs.filter (hit cfg s)).length := by
  unfold image inheritedImage
  induction pcs with
  | nil => rfl
  | cons pc rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, List.filter_cons, entry_cases]
    by_cases h : hit cfg s pc
    · rw [ite_eq_left h, ite_eq_left h, upstream_at_group4 cfg s pc (of_decide_eq_true h).2.2]
      simp only [List.length_cons, ih]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
      cases rvMachineProgramEntryWith cfg s pc <;> simp only [List.length_cons, ih]
      omega

theorem exact_count (s : RV.State) (pcs : List PC)
    (inventory : pcs.filter (hit full s) = sites) :
    (image full s pcs).length = (inheritedImage full s pcs).length + 64 := by
  rw [count_delta, inventory, site_count]

end V33.Group4

#print axioms V33.Group4.bit_fields
#print axioms V33.Group4.upstream_none
#print axioms V33.Group4.csr_absent
#print axioms V33.Group4.typed_iff
#print axioms V33.Group4.preserves_decode
#print axioms V33.Group4.delegation_layout
#print axioms V33.Group4.full_group4
#print axioms V33.Group4.addSub_row
#print axioms V33.Group4.upstream_at_group4
#print axioms V33.Group4.entry_cases
#print axioms V33.Group4.entry_preserves
#print axioms V33.Group4.upstream_location
#print axioms V33.Group4.entry_pc
#print axioms V33.Group4.conservative_image
#print axioms V33.Group4.additional_image
#print axioms V33.Group4.index_reads
#print axioms V33.Group4.original_image
#print axioms V33.Group4.slot_change
#print axioms V33.Group4.at_hit
#print axioms V33.Group4.public_projection
#print axioms V33.Group4.site_count
#print axioms V33.Group4.site_nodup
#print axioms V33.Group4.site_bounds
#print axioms V33.Group4.reads_word
#print axioms V33.Group4.observed_entries
#print axioms V33.Group4.exact_image
#print axioms V33.Group4.addSub_columns
#print axioms V33.Group4.addSub_width
#print axioms V33.Group4.addSub_offset
#print axioms V33.Group4.new_mask_legal
#print axioms V33.Group4.omitted_zero
#print axioms V33.Group4.eight_columns
#print axioms V33.Group4.updated_bound
#print axioms V33.Group4.sample_bytes
#print axioms V33.Group4.witnessed_image
#print axioms V33.Group4.sample_rows
#print axioms V33.Group4.hit_mem
#print axioms V33.Group4.addSub_membership
#print axioms V33.Group4.special5_unchanged
#print axioms V33.Group4.requires_lift
#print axioms V33.Group4.count_delta
#print axioms V33.Group4.exact_count

/- These records are the Rust driver's output for the complete padded AddSub
   decoder region. Only the 64 group4 rows are carried into this Lean file. -/
namespace V33.Group4.Checked
open Airbender Airbender.Trace Airbender.Compiler NativeArithmetic

structure Record where
  slot : Nat
  pc : Nat
  word : Nat
  family : Nat
  nine : List Nat
  eight : List Nat
  raw : List Nat
  deriving DecidableEq

def records : List Record := [
  ⟨285844, 1143376, 2099253363, 1, [29264, 17, 0, 2002, 0, 0, 0, 0, 128], [29264, 17, 0, 2002, 0, 0, 0, 128], [1744768035, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285848, 1143392, 2099253363, 1, [29280, 17, 0, 2002, 0, 0, 0, 0, 128], [29280, 17, 0, 2002, 0, 0, 0, 128], [2013203457, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285852, 1143408, 2099253363, 1, [29296, 17, 0, 2002, 0, 0, 0, 0, 128], [29296, 17, 0, 2002, 0, 0, 0, 128], [268372958, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285856, 1143424, 2099253363, 1, [29312, 17, 0, 2002, 0, 0, 0, 0, 128], [29312, 17, 0, 2002, 0, 0, 0, 128], [536808380, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285860, 1143440, 2099253363, 1, [29328, 17, 0, 2002, 0, 0, 0, 0, 128], [29328, 17, 0, 2002, 0, 0, 0, 128], [805243802, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285864, 1143456, 2099253363, 1, [29344, 17, 0, 2002, 0, 0, 0, 0, 128], [29344, 17, 0, 2002, 0, 0, 0, 128], [1073679224, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285868, 1143472, 2099253363, 1, [29360, 17, 0, 2002, 0, 0, 0, 0, 128], [29360, 17, 0, 2002, 0, 0, 0, 128], [1342114646, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285872, 1143488, 2099253363, 1, [29376, 17, 0, 2002, 0, 0, 0, 0, 128], [29376, 17, 0, 2002, 0, 0, 0, 128], [1610550068, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285876, 1143504, 2099253363, 1, [29392, 17, 0, 2002, 0, 0, 0, 0, 128], [29392, 17, 0, 2002, 0, 0, 0, 128], [1878985490, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285880, 1143520, 2099253363, 1, [29408, 17, 0, 2002, 0, 0, 0, 0, 128], [29408, 17, 0, 2002, 0, 0, 0, 128], [134154991, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285884, 1143536, 2099253363, 1, [29424, 17, 0, 2002, 0, 0, 0, 0, 128], [29424, 17, 0, 2002, 0, 0, 0, 128], [402590413, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285888, 1143552, 2099253363, 1, [29440, 17, 0, 2002, 0, 0, 0, 0, 128], [29440, 17, 0, 2002, 0, 0, 0, 128], [671025835, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285892, 1143568, 2099253363, 1, [29456, 17, 0, 2002, 0, 0, 0, 0, 128], [29456, 17, 0, 2002, 0, 0, 0, 128], [939461257, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285896, 1143584, 2099253363, 1, [29472, 17, 0, 2002, 0, 0, 0, 0, 128], [29472, 17, 0, 2002, 0, 0, 0, 128], [1207896679, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285900, 1143600, 2099253363, 1, [29488, 17, 0, 2002, 0, 0, 0, 0, 128], [29488, 17, 0, 2002, 0, 0, 0, 128], [1476332101, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨285904, 1143616, 2099253363, 1, [29504, 17, 0, 2002, 0, 0, 0, 0, 128], [29504, 17, 0, 2002, 0, 0, 0, 128], [1744767523, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286240, 1144960, 2099253363, 1, [30848, 17, 0, 2002, 0, 0, 0, 0, 128], [30848, 17, 0, 2002, 0, 0, 0, 128], [134151919, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286244, 1144976, 2099253363, 1, [30864, 17, 0, 2002, 0, 0, 0, 0, 128], [30864, 17, 0, 2002, 0, 0, 0, 128], [402587341, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286248, 1144992, 2099253363, 1, [30880, 17, 0, 2002, 0, 0, 0, 0, 128], [30880, 17, 0, 2002, 0, 0, 0, 128], [671022763, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286252, 1145008, 2099253363, 1, [30896, 17, 0, 2002, 0, 0, 0, 0, 128], [30896, 17, 0, 2002, 0, 0, 0, 128], [939458185, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286256, 1145024, 2099253363, 1, [30912, 17, 0, 2002, 0, 0, 0, 0, 128], [30912, 17, 0, 2002, 0, 0, 0, 128], [1207893607, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286260, 1145040, 2099253363, 1, [30928, 17, 0, 2002, 0, 0, 0, 0, 128], [30928, 17, 0, 2002, 0, 0, 0, 128], [1476329029, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286264, 1145056, 2099253363, 1, [30944, 17, 0, 2002, 0, 0, 0, 0, 128], [30944, 17, 0, 2002, 0, 0, 0, 128], [1744764451, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286268, 1145072, 2099253363, 1, [30960, 17, 0, 2002, 0, 0, 0, 0, 128], [30960, 17, 0, 2002, 0, 0, 0, 128], [2013199873, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286272, 1145088, 2099253363, 1, [30976, 17, 0, 2002, 0, 0, 0, 0, 128], [30976, 17, 0, 2002, 0, 0, 0, 128], [268369374, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286276, 1145104, 2099253363, 1, [30992, 17, 0, 2002, 0, 0, 0, 0, 128], [30992, 17, 0, 2002, 0, 0, 0, 128], [536804796, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286280, 1145120, 2099253363, 1, [31008, 17, 0, 2002, 0, 0, 0, 0, 128], [31008, 17, 0, 2002, 0, 0, 0, 128], [805240218, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286284, 1145136, 2099253363, 1, [31024, 17, 0, 2002, 0, 0, 0, 0, 128], [31024, 17, 0, 2002, 0, 0, 0, 128], [1073675640, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286288, 1145152, 2099253363, 1, [31040, 17, 0, 2002, 0, 0, 0, 0, 128], [31040, 17, 0, 2002, 0, 0, 0, 128], [1342111062, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286292, 1145168, 2099253363, 1, [31056, 17, 0, 2002, 0, 0, 0, 0, 128], [31056, 17, 0, 2002, 0, 0, 0, 128], [1610546484, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286296, 1145184, 2099253363, 1, [31072, 17, 0, 2002, 0, 0, 0, 0, 128], [31072, 17, 0, 2002, 0, 0, 0, 128], [1878981906, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286300, 1145200, 2099253363, 1, [31088, 17, 0, 2002, 0, 0, 0, 0, 128], [31088, 17, 0, 2002, 0, 0, 0, 128], [134151407, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286562, 1146248, 2099253363, 1, [32136, 17, 0, 2002, 0, 0, 0, 0, 128], [32136, 17, 0, 2002, 0, 0, 0, 128], [1610544180, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286566, 1146264, 2099253363, 1, [32152, 17, 0, 2002, 0, 0, 0, 0, 128], [32152, 17, 0, 2002, 0, 0, 0, 128], [1878979602, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286570, 1146280, 2099253363, 1, [32168, 17, 0, 2002, 0, 0, 0, 0, 128], [32168, 17, 0, 2002, 0, 0, 0, 128], [134149103, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286574, 1146296, 2099253363, 1, [32184, 17, 0, 2002, 0, 0, 0, 0, 128], [32184, 17, 0, 2002, 0, 0, 0, 128], [402584525, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286578, 1146312, 2099253363, 1, [32200, 17, 0, 2002, 0, 0, 0, 0, 128], [32200, 17, 0, 2002, 0, 0, 0, 128], [671019947, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286582, 1146328, 2099253363, 1, [32216, 17, 0, 2002, 0, 0, 0, 0, 128], [32216, 17, 0, 2002, 0, 0, 0, 128], [939455369, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286586, 1146344, 2099253363, 1, [32232, 17, 0, 2002, 0, 0, 0, 0, 128], [32232, 17, 0, 2002, 0, 0, 0, 128], [1207890791, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286590, 1146360, 2099253363, 1, [32248, 17, 0, 2002, 0, 0, 0, 0, 128], [32248, 17, 0, 2002, 0, 0, 0, 128], [1476326213, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286594, 1146376, 2099253363, 1, [32264, 17, 0, 2002, 0, 0, 0, 0, 128], [32264, 17, 0, 2002, 0, 0, 0, 128], [1744761635, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286598, 1146392, 2099253363, 1, [32280, 17, 0, 2002, 0, 0, 0, 0, 128], [32280, 17, 0, 2002, 0, 0, 0, 128], [2013197057, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286602, 1146408, 2099253363, 1, [32296, 17, 0, 2002, 0, 0, 0, 0, 128], [32296, 17, 0, 2002, 0, 0, 0, 128], [268366558, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286606, 1146424, 2099253363, 1, [32312, 17, 0, 2002, 0, 0, 0, 0, 128], [32312, 17, 0, 2002, 0, 0, 0, 128], [536801980, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286610, 1146440, 2099253363, 1, [32328, 17, 0, 2002, 0, 0, 0, 0, 128], [32328, 17, 0, 2002, 0, 0, 0, 128], [805237402, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286614, 1146456, 2099253363, 1, [32344, 17, 0, 2002, 0, 0, 0, 0, 128], [32344, 17, 0, 2002, 0, 0, 0, 128], [1073672824, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286618, 1146472, 2099253363, 1, [32360, 17, 0, 2002, 0, 0, 0, 0, 128], [32360, 17, 0, 2002, 0, 0, 0, 128], [1342108246, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286622, 1146488, 2099253363, 1, [32376, 17, 0, 2002, 0, 0, 0, 0, 128], [32376, 17, 0, 2002, 0, 0, 0, 128], [1610543668, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286825, 1147300, 2099253363, 1, [33188, 17, 0, 2002, 0, 0, 0, 0, 128], [33188, 17, 0, 2002, 0, 0, 0, 128], [134146927, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286829, 1147316, 2099253363, 1, [33204, 17, 0, 2002, 0, 0, 0, 0, 128], [33204, 17, 0, 2002, 0, 0, 0, 128], [402582349, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286833, 1147332, 2099253363, 1, [33220, 17, 0, 2002, 0, 0, 0, 0, 128], [33220, 17, 0, 2002, 0, 0, 0, 128], [671017771, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286837, 1147348, 2099253363, 1, [33236, 17, 0, 2002, 0, 0, 0, 0, 128], [33236, 17, 0, 2002, 0, 0, 0, 128], [939453193, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286841, 1147364, 2099253363, 1, [33252, 17, 0, 2002, 0, 0, 0, 0, 128], [33252, 17, 0, 2002, 0, 0, 0, 128], [1207888615, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286845, 1147380, 2099253363, 1, [33268, 17, 0, 2002, 0, 0, 0, 0, 128], [33268, 17, 0, 2002, 0, 0, 0, 128], [1476324037, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286849, 1147396, 2099253363, 1, [33284, 17, 0, 2002, 0, 0, 0, 0, 128], [33284, 17, 0, 2002, 0, 0, 0, 128], [1744759459, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286853, 1147412, 2099253363, 1, [33300, 17, 0, 2002, 0, 0, 0, 0, 128], [33300, 17, 0, 2002, 0, 0, 0, 128], [2013194881, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286857, 1147428, 2099253363, 1, [33316, 17, 0, 2002, 0, 0, 0, 0, 128], [33316, 17, 0, 2002, 0, 0, 0, 128], [268364382, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286861, 1147444, 2099253363, 1, [33332, 17, 0, 2002, 0, 0, 0, 0, 128], [33332, 17, 0, 2002, 0, 0, 0, 128], [536799804, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286865, 1147460, 2099253363, 1, [33348, 17, 0, 2002, 0, 0, 0, 0, 128], [33348, 17, 0, 2002, 0, 0, 0, 128], [805235226, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286869, 1147476, 2099253363, 1, [33364, 17, 0, 2002, 0, 0, 0, 0, 128], [33364, 17, 0, 2002, 0, 0, 0, 128], [1073670648, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286873, 1147492, 2099253363, 1, [33380, 17, 0, 2002, 0, 0, 0, 0, 128], [33380, 17, 0, 2002, 0, 0, 0, 128], [1342106070, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286877, 1147508, 2099253363, 1, [33396, 17, 0, 2002, 0, 0, 0, 0, 128], [33396, 17, 0, 2002, 0, 0, 0, 128], [1610541492, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286881, 1147524, 2099253363, 1, [33412, 17, 0, 2002, 0, 0, 0, 0, 128], [33412, 17, 0, 2002, 0, 0, 0, 128], [1878976914, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩,
  ⟨286885, 1147540, 2099253363, 1, [33428, 17, 0, 2002, 0, 0, 0, 0, 128], [33428, 17, 0, 2002, 0, 0, 0, 128], [134146415, 536870876, 0, 1879043922, 0, 0, 0, 134217455]⟩]

def expected (p : PC) : Record :=
  let v := [p.toNat % 65536, p.toNat / 65536, 0, 0x7d2, 0, 0, 0, 128]
  ⟨p.toNat / 4, p.toNat, bits.toNat, 1,
   ((groupEntry p).data.row p).toList, v,
   v.map (fun n => n * 2^32 % babyBearModulus)⟩

/-- Ordered equality checks every exported cell, including the Montgomery residue. -/
theorem ordered : records = sites.map expected := by
  decide +kernel

theorem count : records.length = 64 := by
  rw [ordered, List.length_map, site_count]

def asField (r : Record) : List F := r.eight.map (fun n : Nat => (n : F))

theorem distinguished (p : PC) :
    asField (expected p) ≠ List.replicate 8 0 ∧
    asField (expected p) ≠ List.replicate 8 (-1) := by
  have idx : (asField (expected p))[3]? = some ((2002 : Nat) : F) := by rfl
  have nz : ((2002 : Nat) : F) ≠ 0 := by decide +kernel
  have ns : ((2002 : Nat) : F) ≠ -1 := by decide +kernel
  constructor
  · intro h
    rw [h] at idx
    exact nz (Option.some.inj idx.symm)
  · intro h
    rw [h] at idx
    exact ns (Option.some.inj idx.symm)

def Successful (s : RV.State) (pcs : List PC) (p : PC) (r : Record) : Prop :=
  r.slot = p.toNat / 4 ∧ r.pc = p.toNat ∧ r.word = bits.toNat ∧ r.family = 1 ∧
  r.nine = ((groupEntry p).data.row p).toList ∧
  rvMachineProgramSlot (image full s pcs) r.slot = some (groupEntry p) ∧
  Machine.Decoded (p := babyBearModulus) addSub
    (((groupEntry p).data.row p).map (fun n : Nat => (n : F))) (image full s pcs) ∧
  NativePublicSetup.decoderRow addSub (image full s pcs) r.slot = asField r ∧
  asField r ≠ List.replicate 8 0 ∧ asField r ≠ List.replicate 8 (-1)

theorem individual (s : RV.State) (pcs : List PC) (p : PC) (hm : p ∈ pcs)
    (hh : hit full s p) : Successful s pcs p (expected p) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, (at_hit full s pcs p hm hh).2,
    addSub_membership s pcs p hm hh, (eight_columns s pcs p hm hh).2, distinguished p⟩

/-- Closed statement about all 64 records on the byte-for-byte sparse witness. -/
theorem checked_samples : ∀ p ∈ sites, ∃ r ∈ records, Successful sample sites p r := by
  intro p hp
  have hh : hit full sample p :=
    decide_eq_true ⟨rfl, (site_bounds p hp).1, reads_word sample p (sample_bytes p hp)⟩
  refine ⟨expected p, ?_, individual sample sites p hp hh⟩
  rw [ordered]
  exact List.mem_map_of_mem hp

/-- The full ROM statement keeps the external byte-inventory premise visible. -/
theorem checked_program (s : RV.State) (pcs : List PC)
    (inventory : pcs.filter (hit full s) = sites) :
    ∀ p ∈ sites, ∃ r ∈ records, Successful s pcs p r := by
  intro p hp
  have hh := hp
  rw [← inventory] at hh
  obtain ⟨hm, hhit⟩ := List.mem_filter.mp hh
  refine ⟨expected p, ?_, individual s pcs p hm hhit⟩
  rw [ordered]
  exact List.mem_map_of_mem hp

end V33.Group4.Checked
#print axioms V33.Group4.Checked.ordered
#print axioms V33.Group4.Checked.count
#print axioms V33.Group4.Checked.distinguished
#print axioms V33.Group4.Checked.individual
#print axioms V33.Group4.Checked.checked_samples
#print axioms V33.Group4.Checked.checked_program
