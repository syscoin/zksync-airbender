import GuestCarrier
import GuestConfig

/-!
SYSCOIN. An execution producing the independent machine output must
pass through the block count read. The complete header cut applies only
when the caller supplies the registered input format and values.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace V33.Guest.Boot
open RV V33.Guest.Exit

variable {s t u : State} {a n : Nat} {b : Batch}
variable {image text : ByteArray} {tape : List Word} {budget : Nat}

/-- A run that ends in the terminal loop cannot have been there
already at an earlier, independently reached nonterminal PC. -/
theorem past_cut (reached : Exit.run a s = some t) (active : t.pc ≠ halt)
    (ran : Exit.run n s = some u) (outcome : fullOutput u b) :
    ∃ k, n = a+k ∧ Exit.run k t = some u := by
  by_cases h : a ≤ n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,run_append,reached,Option.bind_some] at ran
    exact ⟨k,hk,ran⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n ≤ a by omega)
  rw [hk,run_append,ran,Option.bind_some] at reached
  exact False.elim (active ((hold outcome.1 k reached).1.trans outcome.1.1))

theorem count_split (ok : countOK image)
    (ran : Exit.run n (boot image tape) = some t) (outcome : fullOutput t b) :
    ∃ w rest k, tape = w::rest ∧ n = 76026+k ∧
      Exit.run k (afterStore image w rest) = some t := by
  cases tape with
  | nil =>
    simp only [countOK,Bool.and_eq_true] at ok
    obtain ⟨r,wait⟩ := before ok.1.1 ok.1.2 []
    have ne : (atRead image []).pc ≠ halt := by rw [wait.pc]; decide
    obtain ⟨k,_,tail⟩ := past_cut r ne ran outcome
    cases k with
    | zero =>
      rw [Exit.run,Option.some.injEq] at tail
      exact False.elim (ne ((congrArg State.pc tail).trans outcome.1.1))
    | succ k =>
      rw [Exit.run] at tail
      obtain ⟨v,step,_⟩ := Option.bind_eq_some_iff.mp tail
      have f : Fetch image 0x2eb4c (.inputRead 12) := fetch ok.2 0x7c001673 (by decide +kernel) rfl
      have op := inherited (i := .inputRead 12) (by rw [wait.pc,wait.rom]; exact f.code) step
      rw [RV.exec,wait.input] at op
      contradiction
  | cons w rest =>
    obtain ⟨r,pc,_⟩ := count_saved ok w rest
    have ne : (afterStore image w rest).pc ≠ halt := by rw [pc]; decide
    obtain ⟨k,hk,tail⟩ := past_cut r ne ran outcome
    exact ⟨w,rest,k,rfl,hk,tail⟩

/-- This cut applies to the original quantified input target. Neither
the count nor the form of subsequent words is predetermined here. -/
theorem valid_count_iff (ok : countOK image) :
    ValidExecution image text budget b ↔
    Group4.Guest.accepts image text = true ∧
      ∃ w rest n t, 76026 + n ≤ budget ∧
        Exit.run n (afterStore image w rest) = some t ∧ fullOutput t b := by
  constructor
  · rintro ⟨inv,tape,k,u,le,ran,post⟩
    obtain ⟨w,rest,n,_,eq,steps⟩ := count_split ok ran post
    exact ⟨inv,w,rest,n,u,eq ▸ le,steps,post⟩
  · rintro ⟨inv,w,rest,n,t,le,steps,post⟩
    exact ⟨inv,w::rest,76026+n,t,le,run_join (count_saved ok w rest).1 steps,post⟩

theorem input_header_iff (ok : headerOK image) (rest : List Word) :
    InputExecution image text budget (NC4.Sparse.bytesOf (batchHeader ++ rest)) b ↔
    Group4.Guest.accepts image text = true ∧
      ∃ n t, 76076 + n ≤ budget ∧
        Exit.run n (afterHeader image rest) = some t ∧ fullOutput t b := by
  obtain ⟨r,_,fields⟩ := read_config ok rest
  constructor
  · rintro ⟨inv,tape,k,u,bytes,le,ran,post⟩
    have same := congrArg NC4.Sparse.wordsOf bytes
    rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at same
    subst tape
    have ne : (afterHeader image rest).pc ≠ halt := by
      simp only [decodedHeader,Bool.and_eq_true,beq_iff_eq] at fields
      rw [fields.1.1.1.1.1.1.1.1.1]
      decide
    obtain ⟨n,eq,steps⟩ := past_cut r ne ran post
    exact ⟨inv,n,u,eq ▸ le,steps,post⟩
  · rintro ⟨inv,n,t,le,steps,post⟩
    exact ⟨inv,batchHeader ++ rest,76076+n,t,rfl,le,run_join r steps,post⟩

#print axioms past_cut
#print axioms count_split
#print axioms valid_count_iff
#print axioms input_header_iff
end V33.Guest.Boot
