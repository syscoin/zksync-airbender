import Lean.Elab.Term
import NC4Bitmap

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace NC4.Sparse.Pilot

/- One function grammar. The elaborator proposes a translation. The checked
   rendering below must reproduce every byte, including operators and comments. -/
def source : String := include_str "classify.rs"

structure Program where
  bitsInit : Nat
  occInit : Nat
  wordTest : Nat
  shift : Nat
  highTest : Nat
  occTest : Nat
  zeroTag : Nat
  cost : Nat
  limit : Nat
  sparseTag : Nat
  lowTag : Nat
  denseTag : Nat
  deriving Lean.ToExpr

def render (p : Program) : String :=
  "fn classify(group: &[u32; 32]) -> (u8, u32) {\n" ++
  "    let mut bits = " ++ toString p.bitsInit ++ ";\n" ++
  "    let mut occupied = " ++ toString p.occInit ++ ";\n" ++
  "    for (j, &word) in group.iter().enumerate() {\n" ++
  "        bits |= word;\n" ++
  "        occupied |= u32::from(word != " ++ toString p.wordTest ++ ") << j;\n" ++
  "    }\n" ++
  "    // A bitmap costs one word. Ties use the dense representation.\n" ++
  "    let low = bits >> " ++ toString p.shift ++ " == " ++ toString p.highTest ++ ";\n" ++
  "    let mode = if occupied == " ++ toString p.occTest ++ " {\n" ++
  "        " ++ toString p.zeroTag ++ "\n" ++
  "    } else if occupied.count_ones() + " ++ toString p.cost ++
  " + u32::from(low) < " ++ toString p.limit ++ " {\n" ++
  "        " ++ toString p.sparseTag ++ "\n" ++
  "    } else if low {\n" ++
  "        " ++ toString p.lowTag ++ "\n" ++
  "    } else {\n" ++
  "        " ++ toString p.denseTag ++ "\n" ++
  "    };\n" ++
  "    (mode, occupied)\n}\n"

def propose (s : String) : Option Program := do
  let nums := (s.splitToList fun c => !c.isDigit).filterMap String.toNat?
  let [32,32,8,32,b,o,32,w,j,h,z,t,c,32,l,sparse,lo,d] := nums | none
  let p : Program := ⟨b,o,w,j,h,z,t,c,l,sparse,lo,d⟩
  guard (render p == s)
  pure p

elab "classifyProgram" : term => do
  let some p := propose source | throwError "unsupported classify syntax"
  return Lean.toExpr p

def program : Program := classifyProgram
theorem matched : render program = source := by decide +kernel

/- Restricted Rust semantics. A fixed-length array is represented by a list
   with a length check. The two u32 accumulators advance in a single loop.
   We return none on an out-of-range shift, literal, or u32 addition. -/
def valid (p : Program) : Bool :=
  p.shift < 32 &&
  [p.bitsInit,p.occInit,p.wordTest,p.highTest,p.occTest,p.cost,p.limit].all (· < 2^32) &&
  [p.zeroTag,p.sparseTag,p.lowTag,p.denseTag].all (· < 2^8)

def step (p : Program) (g : List Word) (st : Word × Word) (j : Nat) : Word × Word :=
  let w := atSlot g j
  let marker := (BitVec.ofBool (decide (w ≠ BitVec.ofNat 32 p.wordTest))).setWidth 32
  (st.1 ||| w, st.2 ||| (marker <<< j))

def runLoop (p : Program) (g : List Word) :=
  (List.range 32).foldl (step p g) (BitVec.ofNat 32 p.bitsInit, BitVec.ofNat 32 p.occInit)

def finish (p : Program) (b m : Word) : Option (Byte × Word) :=
  let lo := decide ((b >>> p.shift) = BitVec.ofNat 32 p.highTest)
  let n := m.cpop.toNat + p.cost + lo.toNat
  if m = BitVec.ofNat 32 p.occTest then some (BitVec.ofNat 8 p.zeroTag,m)
  else if n < 2^32 then
    let t := if n < p.limit then p.sparseTag else if lo then p.lowTag else p.denseTag
    some (BitVec.ofNat 8 t,m)
  else none

def run (p : Program) (g : List Word) : Option (Byte × Word) :=
  if valid p ∧ g.length = 32 then
    let out := runLoop p g
    finish p out.1 out.2
  else none

theorem index_safe {g : List Word} (size : g.length = 32) {j : Nat}
    (h : j ∈ List.range 32) : j < 32 ∧ j < g.length := by
  rw [size]
  exact ⟨List.mem_range.mp h,List.mem_range.mp h⟩

private theorem split_loop (g : List Word) (ids : List Nat) (st : Word × Word) :
    ids.foldl (step program g) st =
    ((ids.map (atSlot g)).foldl (· ||| ·) st.1,
     ids.foldl (insert (fun i => nz (atSlot g i))) st.2) := by
  induction ids generalizing st with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.foldl_cons,List.foldl_cons]
    rfl

theorem loop_exact {g : List Word} (size : g.length = 32) :
    runLoop program g = (g.foldl (· ||| ·) 0#32, occupied g) := by
  have slots : (List.range 32).map (atSlot g) = g := by
    apply List.ext_getElem (by simp [size])
    intro i _ h
    rw [List.getElem_map,List.getElem_range,atSlot,List.getElem?_eq_getElem h]
    rfl
  rw [runLoop,split_loop,slots,← occupied_fold size]
  rfl

theorem addition_safe {g : List Word} (size : g.length = 32) :
    (occupied g).cpop.toNat + 1 + (low g).toNat ≤ 34 := by
  rw [count_occupied size]
  have h : (live g).length ≤ g.length := List.length_filter_le nz g
  cases low g <;> simp <;> omega

theorem correct {g : List Word} (size : g.length = 32) :
    run program g = some ((code (classify g)).setWidth 8, occupied g) := by
  have lo : decide ((g.foldl (· ||| ·) 0#32 >>> 31) = 0#32) = low g := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact (source_low g).symm
  have bound : (occupied g).cpop.toNat + 1 + (low g).toNat < 2^32 := by
    have h := addition_safe size
    omega
  rw [run,ite_eq_left ⟨by decide +kernel,size⟩,loop_exact size]
  simp +instances only [finish, program, classify]
  erw [lo,ite_eq_left bound]
  by_cases z : occupied g = 0#32
  · erw [ite_eq_left z,ite_eq_left z]
    rfl
  erw [ite_eq_right z,ite_eq_right z]
  by_cases small : (occupied g).cpop.toNat + 1 + (low g).toNat < 32
  · erw [ite_eq_left small,ite_eq_left small]
    rfl
  erw [ite_eq_right small,ite_eq_right small]
  cases low g <;> rfl

/- The certificate generator is outside the proof. The kernel checks that
   the certificate parses the captured text and that evaluation is defined. -/
def checked (text : String) (p : Program) : Option Program :=
  if render p = text ∧ valid p then some p else none

theorem correspondence {g : List Word} (size : g.length = 32) :
    (checked source program).bind (fun p => run p g) =
    some ((code (classify g)).setWidth 8, occupied g) := by
  rw [checked,ite_eq_left ⟨matched,by decide +kernel⟩]
  exact correct size

/- Zero, both sides of both strict cost ties, and a high bit in the last slot. -/
def sample (n : Nat) (w : Word) := List.replicate n w ++ List.replicate (32 - n) 0#32

theorem boundary_cases :
    run program (sample 0 1) = some (3,0) ∧
    run program (sample 29 1) = some (2,0x1fffffff) ∧
    run program (sample 30 1) = some (1,0x3fffffff) ∧
    run program (sample 30 0x80000000) = some (2,0x3fffffff) ∧
    run program (sample 31 0x80000000) = some (0,0x7fffffff) ∧
    run program (List.replicate 31 0 ++ [0x80000000]) = some (2,0x80000000) := by
  decide +kernel

#print axioms matched
#print axioms correspondence
#print axioms boundary_cases
end NC4.Sparse.Pilot
