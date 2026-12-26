import NC1Word

/-!
SYSCOIN. NC1 is returned in x26–x29. Incoming registers are arbitrary
u32 values. Only the private running total uses a reachability invariant.
The two sides of each equality agree on assertion failure as well as success.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace NC1.U32

def tag : Word := 0xe6010000

def lower (s : State) := {s with word := s.word &&& 15}

def count (w : Word) := (w >>> 4) &&& 0xfff

def decode (s : State) : Option (State × Word) := do
  if s.word &&& 0xffff0000 ≠ tag then none else
    let n := count s.word
    let m ← programs (lower s)
    if n ≥ m ∧ n ≤ 4095 then some (lower s,n) else none

def restore (n : Word) (s : State) : Option (State × Word) := do
  let (state,previous) ← decode s
  let total ← add 4095 n previous
  return (state,total)

def encoded (s : State) (n : Word) :=
  {s with word := s.word ||| (tag ||| (n <<< 4))}

def finish (n : Word) (s : State) : Option State := do
  let m ← programs s
  if n ≥ m then some (encoded s n) else none

theorem header (w : Word) : w &&& 0xffff0000 = tag ↔ tagged w.toNat := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and,tagged]
  exact (and_iff_right w.isLt).symm

theorem low (s : State) :
    view (lower s) = {view s with word := (unpack s.word.toNat).1} := by
  simp only [view,lower,unpack,BitVec.toNat_and]
  rfl

theorem field (w : Word) : (count w).toNat = (unpack w.toNat).2 := by
  rw [count,BitVec.toNat_and,BitVec.toNat_ushiftRight]
  rfl

theorem decode_all (s : State) :
    (decode s).map pair = NC1.decode (view s) := by
  have mil := program_count (lower s)
  have lo := low s
  rw [decode,NC1.decode]
  change _ = if tagged s.word.toNat ∧
    admissible {view s with word := (unpack s.word.toNat).1} (unpack s.word.toNat).2 ∧
    (unpack s.word.toNat).2 ≤ 4095 then some (_,_) else none
  rw [← lo,← field]
  simp only [admissible,← mil,Ne,header]
  cases hm : programs (lower s) with
  | none => simp
  | some m =>
    simp only [Option.map_some,Option.any,Bind.bind,Option.bind,
      decide_eq_true_eq,ge_iff_le,BitVec.le_def]
    change (if ¬ tagged s.word.toNat then none else
      if m.toNat ≤ (count s.word).toNat ∧ (count s.word).toNat ≤ 4095
      then some (lower s,count s.word) else none).map pair = _
    have eq : ∀ (p q : Prop) [Decidable p] [Decidable q] [Decidable (¬p)]
          [Decidable (p ∧ q)],
        (if ¬p then none else if q then some (lower s,count s.word) else none).map pair =
        if p ∧ q then some (view (lower s),(count s.word).toNat) else none := by
      intro p q _ _ _ _
      by_cases a : p <;> by_cases b : q <;> simp [a,b,pair]
    have res := eq (tagged s.word.toNat)
      (m.toNat ≤ (count s.word).toNat ∧ (count s.word).toNat ≤ 4095)
    conv at res =>
      rhs
      arg 2
      rw [lo,field]
    exact res

theorem restore_all {n : Word} (ok : n ≤ 4095) (s : State) :
    (restore n s).map pair = NC1.inherit n.toNat (view s) := by
  rw [restore,inherit,← decode_all]
  cases h : decode s with
  | none => rfl
  | some z =>
    rcases z with ⟨p,c⟩
    have step := added 4095 n c ok
    change _ = charge 4095 _ _ at step
    simp only [Option.map_some,pair,Bind.bind,Option.bind,← step]
    cases add 4095 n c <;> rfl

theorem packed (s : State) {n : Word} (ok : n ≤ 4095) :
    view (encoded s n) = NC1.encoded (view s) n.toNat := by
  have le := BitVec.le_def.mp ok
  change n.toNat ≤ 4095 at le
  have fits : n.toNat <<< 4 < 2^32 := by
    rw [Nat.shiftLeft_eq]
    omega
  simp only [view,encoded,NC1.encoded,pack,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt fits]
  rw [Nat.or_comm s.word.toNat]
  rfl

theorem finish_all {n : Word} (ok : n ≤ 4095) (s : State) :
    (finish n s).map view = NC1.finish (view s) n.toNat := by
  rw [finish,NC1.finish]
  simp only [admissible,← program_count]
  cases h : programs s with
  | none => simp
  | some m =>
    simp only [Option.map_some,Option.any,Bind.bind,Option.bind,
      decide_eq_true_eq,ge_iff_le,BitVec.le_def]
    split
    · exact congrArg some (packed s ok)
    rfl

#print axioms header
#print axioms low
#print axioms field
#print axioms decode_all
#print axioms restore_all
#print axioms packed
#print axioms finish_all
end NC1.U32
