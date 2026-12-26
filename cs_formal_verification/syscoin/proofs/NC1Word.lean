import NC1

/-! SYSCOIN. Word-level semantics of native_count.rs. Each failed assertion
or failed milestone lookup returns none. The input word type is fixed at
32 bits, including at the limits of the add and program loops. The private
count starts at zero. The no-wrap invariant is proved at each update.
This does not model the Rust compiler, panic handling or the guest VM. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

namespace NC1.U32

abbrev Word := BitVec 32

structure State where
  unrolled : Word
  unified : Word
  compression : Word
  word : Word

def view (s : State) : Regs :=
  ⟨s.unrolled.toNat,s.unified.toNat,s.compression.toNat,s.word.toNat⟩

def pair (s : State × Word) := (view s.1,s.2.toNat)

def add (limit n amount : Word) : Option Word :=
  if amount ≤ limit - n then some (n + amount) else none

def consume (limit : Word) (n : Word) : List Word → Option Word
  | [] => some n
  | x :: rest => do consume limit (← add limit n x) rest

def milestones : List Word := [0,1,2,3,6,7,14,15]

def programs (s : State) : Option Word :=
  if s.word ∈ milestones then
    consume 10 (1 + s.word.cpop) [s.unrolled,s.unified,s.compression]
  else none

theorem added (limit n amount : Word) (h : n ≤ limit) :
    (add limit n amount).map BitVec.toNat = charge limit.toNat n.toNat amount.toNat := by
  have l := limit.isLt
  rw [BitVec.le_def] at h
  have sub : (limit - n).toNat = limit.toNat - n.toNat := by
    rw [BitVec.toNat_sub]
    omega
  simp only [add,charge,BitVec.le_def,sub]
  split
  · simp only [Option.map_some,BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem valid_add {limit n amount out : Word} (h : n ≤ limit)
    (ok : add limit n amount = some out) :
    out.toNat = n.toNat + amount.toNat ∧ out ≤ limit := by
  have e := added limit n amount h
  rw [ok,Option.map_some,charge] at e
  split at e
  · exact ⟨Option.some.inj e,BitVec.le_def.mpr (by
      have := Option.some.inj e; rw [BitVec.le_def] at h; omega)⟩
  contradiction

theorem consumed (limit n : Word) (xs : List Word) (h : n ≤ limit) :
    (consume limit n xs).map BitVec.toNat =
      scan limit.toNat n.toNat (xs.map BitVec.toNat) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [consume,List.map_cons,scan,← added limit n a h]
    cases hx : add limit n a with
    | none => rfl
    | some m => exact ih m (valid_add h hx).2

theorem legal (w : Word) : w ∈ milestones ↔ allowed w.toNat := by
  simp only [milestones, List.mem_cons, List.not_mem_nil, or_false, allowed,
    ← BitVec.toNat_inj]
  rfl

theorem population (w : Word) (ok : w ∈ milestones) :
    (1 + w.cpop).toNat = 1 + bits w.toNat := by
  simp only [milestones,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem program_count (s : State) :
    (programs s).map BitVec.toNat = NC1.programs (view s) := by
  simp only [programs,NC1.programs,view]
  split
  · rename_i h
    simp only [(legal s.word).mp h, ↓reduceIte]
    have cap : 1 + s.word.cpop ≤ (10 : Word) := by
      rw [BitVec.le_def,population _ h]
      change _ ≤ 10
      unfold bits
      omega
    rw [consumed _ _ _ cap,population _ h]
    rfl
  · rename_i h
    have no : ¬ allowed s.word.toNat := fun e => h ((legal s.word).mpr e)
    simp only [no, ↓reduceIte,Option.map_none]

#print axioms added
#print axioms valid_add
#print axioms consumed
#print axioms legal
#print axioms population
#print axioms program_count
end NC1.U32
