import GuestInit

/-!
SYSCOIN. Keep one serialized prover input fixed through the cut after
relocation. The remaining computation can be checked without choosing
a new tape, a new machine state, or a particular halt time.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace V33.Guest.Boot
open RV V33.Guest.Exit

/-- The bytes are the decoded prover_input, excluding its JSON wrapper. -/
def InputExecution (image text : ByteArray) (budget : Nat) (raw : Buf) (b : Batch) : Prop :=
  Group4.Guest.accepts image text = true ∧
  ∃ (tape : List Word) (n : Nat) (t : State), NC4.Sparse.bytesOf tape = raw ∧
    n ≤ budget ∧ Exit.run n (boot image tape) = some t ∧ fullOutput t b

def resume (image text : ByteArray) (extra : Nat) (raw : Buf) (j : Job) : Bool :=
  Group4.Guest.accepts image text &&
    (((NC4.Sparse.wordsOf raw).bind fun tape =>
      Exit.run extra (initialized image tape)).map (checkOutput j)).getD false

variable {image text : ByteArray} {raw : Buf} {budget extra : Nat} {j : Job}

theorem erase_input {b : Batch} (run : InputExecution image text budget raw b) :
    ValidExecution image text budget b := by
  obtain ⟨inv,tape,n,t,_,le,r,post⟩ := run
  exact ⟨inv,tape,n,t,le,r,post⟩

theorem cut (ok : layoutOK image) (tape : List Word) (n : Nat) :
    Exit.run (initSteps+n) (boot image tape) = Exit.run n (initialized image tape) := by
  rw [run_append,(relocate_all ok tape).1,Option.bind_some]

theorem resume_iff (ok : layoutOK image) :
    resume image text extra raw j = true ↔
    InputExecution image text (initSteps+extra) raw j.batch ∧ j.matches := by
  rw [resume,Bool.and_eq_true]
  constructor
  · intro h
    cases parse : NC4.Sparse.wordsOf raw with
    | none => rw [parse] at h; exact absurd h.2 (by simp)
    | some tape =>
      rw [parse,Option.bind_some] at h
      cases ran : Exit.run extra (initialized image tape) with
      | none => rw [ran] at h; exact absurd h.2 (by simp)
      | some t =>
        rw [ran] at h
        obtain ⟨post,matched⟩ := (checkOutput_iff j t).mp h.2
        exact ⟨⟨h.1,tape,initSteps+extra,t,NC4.Sparse.bytes_words parse,
          le_rfl,(cut ok tape extra).trans ran,post⟩,matched⟩
  · rintro ⟨⟨inv,tape,n,s,bytes,le,r,post⟩,matched⟩
    obtain ⟨k,limit⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨t,tail,done⟩ := extend_output post k
    have completed := run_join r tail
    rw [← limit,cut ok tape] at completed
    rw [← bytes,NC4.Sparse.words_bytes,Option.bind_some,completed]
    exact ⟨inv,(checkOutput_iff j t).mpr ⟨done,matched⟩⟩

/-- A fixed image and payload determine the public bytes, saved CPU
registers and typed receipt, independently of each selected step budget. -/
theorem same_output {other : Job} {more : Nat} (ok : layoutOK image)
    (a : resume image text extra raw j)
    (b : resume image text more raw other) :
    j.statement = other.statement ∧ j.cpu = other.cpu ∧ j.receipt = other.receipt := by
  obtain ⟨⟨_,xs,n,s,eq,_,r,hs⟩,h1,h2,h3⟩ := (resume_iff ok).mp a
  obtain ⟨⟨_,ys,m,t,eq',_,v,ht⟩,k1,k2,k3⟩ := (resume_iff ok).mp b
  have tapes := congrArg NC4.Sparse.wordsOf (eq.trans eq'.symm)
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at tapes
  subst ys
  have resultEq : result s 10 = result t 10 := by
    rcases le_total n m with nm | mn
    · exact (later r hs.1 v nm).symm
    · exact later v ht.1 r mn
  have same := regs_inj (hs.2.1.symm.trans (resultEq.trans ht.2.1))
  rw [h1,k1,h2,k2,h3,k3,receiptId,receiptId,queryBytes,queryBytes,same]
  exact ⟨rfl,rfl,rfl⟩

#print axioms erase_input
#print axioms cut
#print axioms resume_iff
#print axioms same_output
end V33.Guest.Boot
