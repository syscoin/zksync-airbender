import GuestJobSegment

/-!
SYSCOIN. Bind one serialized payload to the execution segment and its
terminal job. The receipt identifies output. A job-specific input binding
requires the exact decoded payload and a separate release header check.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V33.Guest.JobTape
open V33.Guest.Exit V33.Guest.Boot
open V33.NativeRoute
open V33.NativeRoute.Execution (Segment)
open NC4.Sparse (bytesOf wordsOf words_bytes)
open NativeChain NativeChain.Boundary

variable {image text : ByteArray} {raw : Buf} {budget : Nat} {j : Job} {tr : Receipt}

/-- No arbitrary choice of initialization tape is allowed here. -/
def selected (image : ByteArray) (j : Job) (raw : Buf) (budget : Nat) : Prop :=
  hasHeader raw ∧ ∃ x : Segment image j,
    bytesOf x.tape = raw ∧ initSteps + x.n + 31 ≤ budget

/-- This obligation begins after the 5757 configuration, ends before
the exit code and includes both portions in the overall step count. -/
def body (image : ByteArray) (j : Job) (raw : Buf) (budget : Nat) : Prop :=
  ∃ rest n s, splitInput raw = some rest ∧ 76076+n+31 ≤ budget ∧
    Exit.run n (afterHeader image rest) = some s ∧ s.pc = enter ∧
    (s.getReg 5).toNat % 4 = 0 ∧ (s.getReg 6).toNat % 4 = 0 ∧
    bytesAt s 0 = outputStatement j.batch ∧ bytesAt s 32 = fun _ => 0

/-- For a given segment this is the exact input requirement. Both the
bytes and the header are checked. The selected tape, terminal state
and exact number of steps all survive the change of checkpoint. -/
theorem same_segment_iff (p : Execution.Program image text) (ok : headerOK image)
    (x : Segment image j) :
    (bytesOf x.tape = raw ∧ hasHeader raw = true) ↔
    ∃ rest k, splitInput raw = some rest ∧ x.tape = batchHeader ++ rest ∧
      x.n = 378 + k ∧ Exit.run k (afterHeader image rest) = some x.s := by
  constructor
  · rintro ⟨bytes,header⟩
    obtain ⟨same,split,_⟩ := same_split bytes header
    obtain ⟨k,elapsed,steps⟩ := factor p ok x same
    exact ⟨_,k,split,same,elapsed,steps⟩
  · rintro ⟨rest,_,split,same,_⟩
    rw [same,same_iff,← split_iff.mp split,words_bytes]
    exact ⟨rfl,List.take_left (l₁ := batchHeader) (l₂ := rest)⟩

theorem selected_iff (p : Execution.Program image text) (ok : headerOK image) :
    selected image j raw budget ↔ body image j raw budget := by
  constructor
  · rintro ⟨header,x,bytes,limit⟩
    obtain ⟨_,n,split,_,elapsed,steps⟩ := (same_segment_iff p ok x).mp ⟨bytes,header⟩
    exact ⟨_,n,x.s,split,by unfold initSteps at limit; omega,steps,
      x.pc,x.aligned5,x.aligned6,x.digest,x.padding⟩
  · rintro ⟨rest,n,s,split,limit,steps,pc,h5,h6,digest,padding⟩
    have bytes := split_iff.mp split
    have header : hasHeader raw := by
      have prefixEq : (batchHeader ++ rest).take 10 = batchHeader :=
        List.take_left (l₁ := batchHeader) (l₂ := rest)
      exact (same_iff.mpr ⟨by rw [← bytes,words_bytes],prefixEq⟩).2
    have first : Exit.run 378 (initialized image (batchHeader ++ rest)) =
        some (afterHeader image rest) :=
      (cut p.layout (batchHeader ++ rest) 378).symm.trans (read_config ok rest).1
    refine ⟨header,⟨batchHeader ++ rest,378+n,s,run_join first steps,pc,h5,h6,digest,padding⟩,
      bytes,?_⟩
    change initSteps+(378+n)+31 ≤ budget
    unfold initSteps
    omega

/-- The executable full-job check uses exactly this input and its header.
Separate receipt checks cannot supply these bytes. -/
def check (image text : ByteArray) (budget : Nat) (raw : Buf) (j : Job) : Bool :=
  hasHeader raw && ((wordsOf raw).map (fun tape => checkJob image text budget tape j)).getD false

theorem check_iff :
    check image text budget raw j = true ↔
    hasHeader raw ∧ InputExecution image text budget raw j.batch ∧ j.matches := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨header,h⟩
    cases parse : wordsOf raw with
    | none => simp [parse] at h
    | some tape =>
      rw [parse,Option.map_some,Option.getD_some,checkJob,Bool.and_eq_true] at h
      cases run : Exit.run budget (boot image tape) with
      | none => simp [run] at h
      | some t =>
        rw [run] at h
        obtain ⟨post,matched⟩ := (checkOutput_iff j t).mp h.2
        exact ⟨header,⟨h.1,tape,budget,t,NC4.Sparse.bytes_words parse,le_rfl,run,post⟩,matched⟩
  · rintro ⟨header,⟨inv,tape,n,s,bytes,le,ran,post⟩,matched⟩
    obtain ⟨k,limit⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨t,tail,done⟩ := extend_output post k
    refine ⟨header,?_⟩
    rw [← bytes,words_bytes,Option.map_some,Option.getD_some,checkJob,Bool.and_eq_true,
      limit,run_join ran tail]
    exact ⟨inv,(checkOutput_iff j t).mpr ⟨done,matched⟩⟩

/-- The split witnesses the same complete tape as the job. In particular
the entire serialized suffix survives the 76,076 checked instructions. -/
theorem header_result {b : Batch} (ok : headerOK image) (header : hasHeader raw)
    (execution : InputExecution image text budget raw b) :
    ∃ rest n t, splitInput raw = some rest ∧
      bytesOf (afterHeader image rest).input = raw.drop 40 ∧
      machineConfig (afterHeader image rest) = V33.Guest.config ∧
      76076+n ≤ budget ∧ Exit.run n (afterHeader image rest) = some t ∧ fullOutput t b := by
  obtain ⟨rest,split⟩ := aligned_split execution header
  obtain ⟨_,tape,fields⟩ := read_config ok rest
  have same := split_iff.mp split
  rw [← same] at execution
  obtain ⟨_,n,t,limit,steps,done⟩ := (input_header_iff ok rest).mp execution
  refine ⟨rest,n,t,split,?_,config_bytes fields,limit,steps,done⟩
  rw [tape,← same,bytes_append,front_words]
  exact (List.drop_left (l₁ := front) (l₂ := bytesOf rest)).symm

theorem exact_job (id : tr.digest = regs key)
    (statement : tr.statement = regs (outputStatement j.batch))
    (p : Execution.Program image text) (ok : headerOK image)
    (work : body image j raw budget) :
    ValidExecution image text budget j.batch ∧ InputExecution image text budget raw j.batch ∧
    (check image text budget raw j = true ↔ observed j tr) ∧
    (resume image text (budget-initSteps) raw j = true ↔ observed j tr) := by
  obtain ⟨header,x,same,limit⟩ := (selected_iff p ok).mpr work
  have run := Execution.joined p x limit
  rw [same] at run
  refine ⟨erase_input run,run,?_,?_⟩
  · rw [check_iff,observed_iff id statement,and_iff_right header,and_iff_right run]
  · rw [resume_iff p.layout,observed_iff id statement,Nat.add_sub_of_le (by omega : initSteps ≤ budget)]
    exact and_iff_right run

#print axioms same_segment_iff
#print axioms selected_iff
#print axioms check_iff
#print axioms header_result
#print axioms exact_job
end V33.Guest.JobTape
