import NativeWorkQuantumBlockStar

/-!
FF09 at 17aecfe. Concrete evaluation of the two work inputs.

The intermediate state has two eight-word halves. We use the actual
sigma array and mix function from NativeUnifiedHash. Only the external
construction response is supplied to the work gate. All statements
below are deterministic equalities or array size invariants.
-/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteGate
open RetainedEpilogue.Unified
open ReceiptPort (W D Cell feed lastHalf zword)
open BlockStar (Query Message slot message bytes Registers workGate)

abbrev State := Array UInt32
abbrev Reader := Nat → UInt32

def at32 (a : State) (i : Nat) : UInt32 := a[i]?.getD 0

def encode32 (x : UInt32) : W := Statement.encode x.toBitVec
def decode32 (x : W) : UInt32 := (Statement.asWord x).toNat.toUInt32

theorem decode_encode (x : UInt32) : decode32 (encode32 x) = x := by
  change x.toBitVec.toNat.toUInt32 = x
  simp

/-- The counter modifies global lane 12. The final-block flag modifies
lane 14. The other two control lanes remain unchanged. -/
def prepare (h : State) (count : Nat) (last : Bool) : State :=
  let a := h ++ Blake.iv
  let b := a.setIfInBounds 12 (at32 a 12 ^^^ count.toUInt32)
  if last then b.setIfInBounds 14 (~~~ (at32 b 14)) else b

/-- The first four mixes are the columns, the next four the diagonals.
The message reader is total, just as in Blake.compress. -/
def roundStep (r : Reader) (a : State) (s : Array Nat) : State :=
  let word := fun j : Nat => r (s[j]?.getD 0)
  let v := Blake.mix a 0 4 8 12 (word 0) (word 1)
  let v := Blake.mix v 1 5 9 13 (word 2) (word 3)
  let v := Blake.mix v 2 6 10 14 (word 4) (word 5)
  let v := Blake.mix v 3 7 11 15 (word 6) (word 7)
  let v := Blake.mix v 0 5 10 15 (word 8) (word 9)
  let v := Blake.mix v 1 6 11 12 (word 10) (word 11)
  let v := Blake.mix v 2 7 8 13 (word 12) (word 13)
  Blake.mix v 3 4 9 14 (word 14) (word 15)

def ten (r : Reader) (a : State) : State :=
  Blake.sigma.foldl (roundStep r) a

def finalState (h m : State) (count : Nat) (last : Bool) : State :=
  ten (at32 m) (prepare h count last)

def emit (h v : State) : State :=
  Array.ofFn fun i : Fin 8 =>
    (at32 h i.val ^^^ at32 v i.val) ^^^ at32 v (i.val + 8)

/-- Factor the pinned loop before any choice of input length or IV. -/
theorem compress_factor (h m : State) (count : Nat) (last : Bool) :
    Blake.compress h m count last = emit h (finalState h m count last) := by
  cases last <;> simp only [Blake.compress,Array.forIn_pure_yield_eq_foldl] <;> rfl

theorem schedule_size : Blake.sigma.size = 10 := by rfl

theorem mix_size (a : State) (i j k l : Nat) (x y : UInt32) :
    (Blake.mix a i j k l x y).size = a.size := by
  simp only [Blake.mix,Array.size_setIfInBounds]

theorem round_size (r : Reader) (v : State) (s : Array Nat) :
    (roundStep r v s).size = v.size := by
  simp only [roundStep,mix_size]

theorem ten_size (r : Reader) (v : State) : (ten r v).size = v.size := by
  refine Array.foldl_induction (as := Blake.sigma) (init := v) (f := roundStep r)
    (fun _ a => a.size = v.size) rfl ?_
  intro i a h
  exact (round_size r a (Blake.sigma[i])).trans h

/-! State representation, with a lossless round trip at the actual width. -/

def halves (v : State) : Cell :=
  (fun i => encode32 (at32 v i.val),fun i => encode32 (at32 v (i.val + 8)))

def stateOf (x : Cell) : State :=
  Array.ofFn fun i : Fin 16 =>
    if h : i.val < 8 then decode32 (x.1 ⟨i.val,h⟩)
    else decode32 (x.2 ⟨i.val - 8,by omega⟩)

theorem stateOf_size (x : Cell) : (stateOf x).size = 16 := by
  rw [stateOf,Array.size_ofFn]

theorem state_roundtrip (v : State) (sz : v.size = 16) :
    stateOf (halves v) = v := by
  apply Array.ext
  · rw [stateOf_size,sz]
  intro i _ hi
  simp only [stateOf,Array.getElem_ofFn]
  by_cases low : i < 8
  · rw [dite_eq_left low]
    change decode32 (encode32 (at32 v i)) = v[i]
    rw [decode_encode,at32,Array.getElem?_eq_getElem hi,Option.getD_some]
  · rw [dite_eq_right low]
    change decode32 (encode32 (at32 v (i - 8 + 8))) = v[i]
    rw [decode_encode,Nat.sub_add_cancel (Nat.le_of_not_gt low),at32,
      Array.getElem?_eq_getElem hi,Option.getD_some]

theorem prepared_size (count : Nat) :
    (prepare WorkQuantum.initial count true).size = 16 := by
  have h : (WorkQuantum.initial ++ Blake.iv).size = 16 := by rfl
  simp only [prepare,↓reduceIte,Array.size_setIfInBounds,h]

theorem low_lane (count : Nat) (i : Fin 8) :
    at32 (prepare WorkQuantum.initial count true) i.val =
      at32 WorkQuantum.initial i.val := by
  fin_cases i <;> simp only [at32,prepare,↓reduceIte,Array.getElem?_setIfInBounds] <;> rfl

/-- Right lanes 4,5,6,7 carry the low counter, zero high counter,
all-ones final mask and zero second flag respectively, XORed into IV. -/
theorem high_lane (count : Nat) (i : Fin 8) :
    at32 (prepare WorkQuantum.initial count true) (i.val + 8) =
      let w := at32 Blake.iv i.val
      if i.val = 4 then w ^^^ count.toUInt32
      else if i.val = 6 then ~~~w else w := by
  fin_cases i <;> simp only [at32,prepare,↓reduceIte,Array.getElem?_setIfInBounds] <;> rfl

theorem initial_lane (i : Fin 8) :
    encode32 (at32 WorkQuantum.initial i.val) = ReceiptPort.initial i := rfl

theorem prepared_halves (count : Nat) :
    halves (prepare WorkQuantum.initial count true) =
      (ReceiptPort.initial,lastHalf count.toUInt32) := by
  apply Prod.ext
  · funext i
    exact (congrArg encode32 (low_lane count i)).trans (initial_lane i)
  · funext i
    exact congrArg encode32 (high_lane count i)

theorem start_words (j : Query) :
    stateOf (BlockStar.start j) = prepare WorkQuantum.initial (bytes j).val true := by
  rw [BlockStar.start,← prepared_halves]
  exact state_roundtrip _ (prepared_size _)

/-! The physical array is short. Its total word reader agrees everywhere
with the zero extension of the sixteen-word message. -/

def messageReader (m : Message) (i : Nat) : UInt32 :=
  if h : i < 16 then decode32 (m ⟨i,h⟩) else 0

theorem words_read (xs : List W) (i : Nat) :
    at32 (words xs) i = decode32 (xs[i]?.getD zword) := by
  simp only [at32,words,List.getElem?_toArray,List.getElem?_map]
  cases xs[i]? <;> rfl

theorem pad_reader (xs : List W) (bound : xs.length ≤ 16) :
    at32 (words xs) = messageReader (pad xs) := by
  funext i
  rw [words_read,messageReader]
  split
  · rfl
  · rename_i large
    have miss : xs.length ≤ i := bound.trans (Nat.le_of_not_gt large)
    rw [List.getElem?_eq_none miss,Option.getD_none,show decode32 zword = 0 from rfl]

theorem padded_reader (m : Message) :
    at32 (words (List.ofFn m)) = messageReader m := by
  have h : pad (List.ofFn m) = m := by
    funext i
    simp only [pad,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]
  rw [pad_reader (List.ofFn m) (by simp),h]

theorem active_message (j : Query) :
    pad (active (addr (slot j))) = message j := by
  rw [readback]
  exact congrArg (fun a : Address => a.2.1) (BlockStar.address j)

theorem active_count (j : Query) :
    (addr (slot j)).2.2 = (bytes j,true) :=
  congrArg (fun a : Address => a.2.2) (BlockStar.address j)

theorem work_reader (j : Query) :
    at32 (words (active (addr (slot j)))) = messageReader (message j) := by
  have bound : (active (addr (slot j))).length ≤ 16 := by
    rw [readback]
    exact (WorkQuantum.size _).trans (by decide)
  rw [pad_reader _ bound,active_message]

/-! The concrete evaluator is a function of the message and full input
cell. Its definition uses neither a hash output nor a sampled family. -/

def evaluate (m : Message) (x : Cell) : Cell :=
  halves (ten (messageReader m) (stateOf x))

def full (j : Query) : Cell := evaluate (message j) (BlockStar.start j)

def workState (j : Query) : State :=
  finalState WorkQuantum.initial (words (active (addr (slot j))))
    (addr (slot j)).2.2.1.val true

theorem work_state (j : Query) :
    ten (messageReader (message j)) (stateOf (BlockStar.start j)) = workState j := by
  rw [workState,finalState,work_reader,start_words,active_count]

/-- Feeding all sixteen padded words leaves the entire internal state
unchanged when the byte count remains that of the short message. -/
theorem padded_state (j : Query) :
    workState j = finalState WorkQuantum.initial (words (List.ofFn (message j)))
      (bytes j).val true := by
  rw [← work_state,start_words,finalState,padded_reader]

theorem padded_compression (j : Query) :
    Blake.compress WorkQuantum.initial (words (active (addr (slot j))))
      (addr (slot j)).2.2.1.val true =
    Blake.compress WorkQuantum.initial (words (List.ofFn (message j)))
      (bytes j).val true := by
  rw [compress_factor,compress_factor]
  exact congrArg (emit WorkQuantum.initial) (padded_state j)

theorem work_size (j : Query) : (workState j).size = 16 := by
  rw [← work_state,ten_size,stateOf_size]

theorem full_eq (j : Query) : full j = halves (workState j) :=
  congrArg halves (work_state j)

theorem full_state (j : Query) : stateOf (full j) = workState j := by
  rw [full_eq]
  exact state_roundtrip _ (work_size j)

/-! The native output expression associates to the left, XORing the
low half first. ReceiptPort.feed uses the high half first and retains it. -/

def digestOf (a : State) : D :=
  Statement.digest ⟨a.map UInt32.toBitVec⟩

theorem digest_lane (f : Fin 8 → UInt32) (i : Fin 8) :
    digestOf (Array.ofFn f) i = encode32 (f i) := by
  have hi : i.val < ((Array.ofFn f).map UInt32.toBitVec).size := by
    rw [Array.size_map,Array.size_ofFn]
    exact i.isLt
  change Statement.encode (((Array.ofFn f).map UInt32.toBitVec)[i.val]?.getD 0) =
    Statement.encode ((f i).toBitVec)
  rw [Array.getElem?_eq_getElem hi,Option.getD_some,Array.getElem_map,Array.getElem_ofFn]

theorem xor_order (h lo hi : UInt32) :
    encode32 ((h ^^^ lo) ^^^ hi) =
      Statement.encode ((Statement.asWord (encode32 h) ^^^ Statement.asWord (encode32 hi)) ^^^
        Statement.asWord (encode32 lo)) := by
  change Statement.encode ((h.toBitVec ^^^ lo.toBitVec) ^^^ hi.toBitVec) =
    Statement.encode ((h.toBitVec ^^^ hi.toBitVec) ^^^ lo.toBitVec)
  rw [BitVec.xor_assoc,BitVec.xor_comm lo.toBitVec hi.toBitVec,← BitVec.xor_assoc]

theorem emit_feed (v : State) :
    digestOf (emit WorkQuantum.initial v) = (feed (halves v)).1 := by
  funext i
  rw [emit,digest_lane]
  exact xor_order (at32 WorkQuantum.initial i.val) (at32 v i.val) (at32 v (i.val + 8))

theorem compress_feed (m : State) (count : Nat) :
    digestOf (Blake.compress WorkQuantum.initial m count true) =
      (feed (halves (finalState WorkQuantum.initial m count true))).1 := by
  rw [compress_factor,emit_feed]

def response (j : Query) : D := (feed (full j)).1

theorem response_block (j : Query) : response j = finalBlock (addr (slot j)) := by
  rw [response,full_eq]
  exact (compress_feed (words (active (addr (slot j)))) (addr (slot j)).2.2.1.val).symm

/-- This last step reuses the single-block theorem of NativeWorkQuantum. -/
theorem response_eq (j : Query) :
    response j = pin 0 Statement.hash (slot j) :=
  (response_block j).trans (WorkQuantum.concrete (slot j))

theorem feed_full (j : Query) :
    feed (full j) = (pin 0 Statement.hash (slot j),(full j).2) :=
  Prod.ext (response_eq j) rfl

theorem table_eq : response = fun j => pin 0 Statement.hash (slot j) :=
  funext response_eq

/-! Equality of the entire coherent work-only operator. -/

/-- Both evaluations use this same port. Its type imposes no permutation
or sampling property on the supplied function. -/
def fromEvaluator (run : Message → Cell → Cell) (j : Query) : D :=
  (feed (run (message j) (BlockStar.start j))).1

theorem family_response (E : BlockStar.Family) :
    fromEvaluator (fun m => (E m).val) = BlockStar.answer E := rfl

theorem fixed_response : fromEvaluator evaluate = response := rfl

def evaluatorGate {Z S : Type} (run : Message → Cell → Cell) :
    (Registers Z → S) → (Registers Z → S) :=
  workGate (fromEvaluator run)

theorem family_gate {Z S : Type} (E : BlockStar.Family) :
    evaluatorGate (Z := Z) (S := S) (fun m => (E m).val) =
      workGate (BlockStar.answer E) := by
  rw [evaluatorGate,family_response]

def fixedGate {Z S : Type} : (Registers Z → S) → (Registers Z → S) :=
  evaluatorGate evaluate

theorem fixed_gate_response {Z S : Type} :
    fixedGate (Z := Z) (S := S) = workGate response := by
  rw [fixedGate,evaluatorGate,fixed_response]

theorem gate_eq {Z S : Type} :
    fixedGate (Z := Z) (S := S) = workGate (fun j => pin 0 Statement.hash (slot j)) := by
  rw [fixed_gate_response,table_eq]

theorem gate_pull {Z S : Type} :
    fixedGate (Z := Z) (S := S) =
      BlockStar.pull (Restricted.gate (pin 0 Statement.hash)) := by
  rw [gate_eq,BlockStar.pull_gate]

theorem gate_action {Z S : Type} (ψ : Restricted.Register Z → S) (b : Registers Z) :
    Restricted.gate (pin 0 Statement.hash) ψ (slot b.1,b.2) =
      fixedGate (fun z => ψ (slot z.1,z.2)) b := by
  refine (BlockStar.restrict_action (pin 0 Statement.hash) ψ b).trans ?_
  rw [gate_eq]

theorem statistic {Z S B : Type}
    (score : ((Registers Z → S) → (Registers Z → S)) → B) :
    score fixedGate = score (workGate (fun j => pin 0 Statement.hash (slot j))) :=
  congrArg score gate_eq

theorem statistic_pull {Z S B : Type}
    (score : ((Registers Z → S) → (Registers Z → S)) → B) :
    score fixedGate = score (BlockStar.pull (Restricted.gate (pin 0 Statement.hash))) :=
  congrArg score gate_pull

#print axioms at32
#print axioms encode32
#print axioms decode32
#print axioms decode_encode
#print axioms prepare
#print axioms roundStep
#print axioms ten
#print axioms finalState
#print axioms emit
#print axioms compress_factor
#print axioms schedule_size
#print axioms mix_size
#print axioms round_size
#print axioms ten_size
#print axioms halves
#print axioms stateOf
#print axioms stateOf_size
#print axioms state_roundtrip
#print axioms prepared_size
#print axioms low_lane
#print axioms high_lane
#print axioms initial_lane
#print axioms prepared_halves
#print axioms start_words
#print axioms messageReader
#print axioms words_read
#print axioms pad_reader
#print axioms padded_reader
#print axioms active_message
#print axioms active_count
#print axioms work_reader
#print axioms evaluate
#print axioms full
#print axioms workState
#print axioms work_state
#print axioms padded_state
#print axioms padded_compression
#print axioms work_size
#print axioms full_eq
#print axioms full_state
#print axioms digestOf
#print axioms digest_lane
#print axioms xor_order
#print axioms emit_feed
#print axioms compress_feed
#print axioms response
#print axioms response_block
#print axioms response_eq
#print axioms feed_full
#print axioms table_eq
#print axioms fromEvaluator
#print axioms family_response
#print axioms fixed_response
#print axioms evaluatorGate
#print axioms family_gate
#print axioms fixedGate
#print axioms fixed_gate_response
#print axioms gate_eq
#print axioms gate_pull
#print axioms gate_action
#print axioms statistic
#print axioms statistic_pull

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteGate
