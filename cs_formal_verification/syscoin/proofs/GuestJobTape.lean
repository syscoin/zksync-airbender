import GuestInputCut

/-!
SYSCOIN. Decode one concrete worker payload. The first forty bytes
are common to both registered 5757 jobs. Header equality alone never
identifies which serialized input was used by a machine execution.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace V33.Guest.JobTape
open NC4.Sparse V33.Guest.Boot

/-- Bytes after base64 decoding the prover_input field. -/
def front : Buf := [
  1,0,0,0,8,0,0,0,
  125,22,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0]

def hasHeader (raw : Buf) := raw.take 40 == front

def splitInput (raw : Buf) : Option (List Word) :=
  if hasHeader raw then wordsOf (raw.drop 40) else none

theorem front_words : bytesOf batchHeader = front := by decide +kernel

theorem take_bytes (k : Nat) (ws : List Word) :
    (bytesOf ws).take (4*k) = bytesOf (ws.take k) := by
  induction k generalizing ws with
  | zero => simp [bytesOf]
  | succ k ih =>
    cases ws with
    | nil => simp [bytesOf]
    | cons w ws =>
      change ((le w ++ bytesOf ws).take (4*(k+1))) = (le w ++ bytesOf (ws.take k))
      rw [Nat.mul_succ]
      simp only [le,List.cons_append,List.nil_append,List.take_succ_cons,ih]

variable {raw : Buf} {tape rest : List Word}

theorem same_iff : (bytesOf tape = raw ∧ hasHeader raw = true) ↔
    (wordsOf raw = some tape ∧ tape.take 10 = batchHeader) := by
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨words_bytes tape,?_⟩
    have eq : (bytesOf tape).take (4*10) = bytesOf batchHeader :=
      (eq_of_beq h).trans front_words.symm
    rw [take_bytes] at eq
    have aligned := congrArg wordsOf eq
    rwa [words_bytes,words_bytes,Option.some.injEq] at aligned
  · rintro ⟨parsed,e⟩
    refine ⟨bytes_words parsed,?_⟩
    rw [hasHeader,← bytes_words parsed,beq_iff_eq]
    exact (take_bytes 10 tape).trans ((congrArg bytesOf e).trans front_words)

theorem bytes_append (xs ys : List Word) : bytesOf (xs ++ ys) = bytesOf xs ++ bytesOf ys :=
  List.flatMap_append

theorem split_iff : splitInput raw = some rest ↔ bytesOf (batchHeader ++ rest) = raw := by
  rw [splitInput,bytes_append,front_words]
  constructor
  · intro h
    split at h
    · rename_i headOK
      rw [← eq_of_beq (show raw.take 40 == front from headOK),bytes_words h,List.take_append_drop]
    · contradiction
  · intro h
    subst raw
    change (if (front ++ bytesOf rest).take front.length == front then
      wordsOf ((front ++ bytesOf rest).drop front.length) else none) = _
    rw [List.take_left,List.drop_left,words_bytes,beq_self_eq_true]
    rfl

theorem same_split (bytes : bytesOf tape = raw) (header : hasHeader raw) :
    tape = batchHeader ++ tape.drop 10 ∧ splitInput raw = some (tape.drop 10) ∧
      bytesOf (tape.drop 10) = raw.drop 40 := by
  have eq := (same_iff.mp ⟨bytes,header⟩).2
  have allWords := List.take_append_drop 10 tape
  rw [eq] at allWords
  refine ⟨allWords.symm,split_iff.mpr (by rw [allWords,bytes]),?_⟩
  have rawEq := (congrArg bytesOf allWords).trans bytes
  rw [bytes_append,front_words] at rawEq
  rw [← rawEq]
  exact (List.drop_left (l₁ := front) (l₂ := bytesOf (tape.drop 10))).symm

theorem aligned_split {image text : ByteArray} {b : Batch} {budget : Nat}
    (run : InputExecution image text budget raw b) (header : hasHeader raw) :
    ∃ rest, splitInput raw = some rest := by
  obtain ⟨_,tape,_,_,bytes,_⟩ := run
  exact ⟨_,(same_split bytes header).2.1⟩

#print axioms front_words
#print axioms take_bytes
#print axioms same_iff
#print axioms bytes_append
#print axioms split_iff
#print axioms same_split
#print axioms aligned_split
end V33.Guest.JobTape
