import NativeProgram

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace V33.Pinned
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NativeChain

structure Block where
  data : Array UInt32
  count : Nat
  last : Bool
  deriving DecidableEq

def initial : Array UInt32 := Blake.iv.setIfInBounds 0 (0x6A09E667 ^^^ 0x01010000 ^^^ 32)

def forward (h : Array UInt32) (b : Block) : Array UInt32 :=
  Blake.compress h b.data b.count b.last

def chunks (ws : Words) : List Block :=
  let m := (ws.map fun w => w.toNat.toUInt32).toArray
  let n := max 1 ((m.size + 15)/16)
  (List.range n).map fun j =>
    let stop := min (16*(j+1)) m.size
    ⟨m.extract (16*j) stop, 4*stop, j+1 == n⟩

def result (h : Array UInt32) : Digest := (Seed.mk (h.map UInt32.toBitVec)).get

theorem fold_digest (ws : Words) :
    digest ws = result ((chunks ws).foldl forward initial) := by
  simp only [digest, Blake.hashes, Blake.absorb, chunks, result, initial, forward,
    List.foldl_map, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel, List.range_eq_range']
  rfl

def linear : Nat → Nat → List UInt32 → List Block
  | 0, _, _ => []
  | k+1, start, xs =>
    ⟨(xs.take 16).toArray, 64*(start+1), k == 0⟩ :: linear k (start+1) (xs.drop 16)

private theorem atIndex (m : Array UInt32) (k start n : Nat) (count : start+k = n)
    (size : m.size = 16*n) :
    ((List.range' start k).map fun j =>
      let stop := min (16*(j+1)) m.size
      Block.mk (m.extract (16*j) stop) (4*stop) (j+1 == n)) =
      linear k start (m.toList.drop (16*start)) := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    have fits : 16*(start+1) ≤ m.size := by omega
    have stop : (start+1 == n) = (k == 0) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
      omega
    rw [List.range'_succ, List.map_cons, linear, List.drop_drop, ih (start+1) (by omega)]
    simp only [Nat.min_eq_left fits, stop, show 4 * (16 * (start+1)) = 64 * (start+1) by omega]
    rw [show 16 * (start+1) = 16 * start + 16 by omega]
    have same : m.extract (16*start) (16*start + 16) =
        ((m.toList.drop (16 * start)).take 16).toArray := by
      apply Array.toList_inj.mp
      simp [Array.toList_extract, List.extract_eq_take_drop]
    rw [same]

/-- With full input blocks this equivalent view avoids normalizing a fresh
full-array slice for each compression in the kernel. -/
theorem full_blocks (ws : Words) (n : Nat) (len : ws.length = n*16) (pos : 0 < n) :
    chunks ws = linear n 0 (ws.map fun w => w.toNat.toUInt32) := by
  let m := (ws.map fun w => w.toNat.toUInt32).toArray
  have size : m.size = 16*n := by simp [m,len,Nat.mul_comm]
  have blocks : max 1 ((m.size+15)/16) = n := by omega
  unfold chunks
  dsimp only
  rw [blocks,List.range_eq_range',atIndex m n 0 n (by omega) size]
  simp [m]

def material (bs : List Block) : List UInt32 := bs.flatMap fun b => b.data.toList

def input (bs : List Block) : Words := (material bs).map UInt32.toBitVec

def valid : Nat → List Block → Bool
  | _, [] => true
  | j, b :: more => b.data.size == 16 && b.count == 64*(j+1) &&
      b.last == more.isEmpty && valid (j+1) more

private theorem recover {blocks : List Block} {j : Nat} (ok : valid j blocks = true) :
    (material blocks).length = blocks.length * 16 ∧
      linear blocks.length j (material blocks) = blocks := by
  induction blocks generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨sz,count⟩,last⟩,tail⟩ := ok
    obtain ⟨len,recov⟩ := ih tail
    have front : material (b :: bs) = b.data.toList ++ material bs := by
      simp [material]
    have width : b.data.toList.length = 16 := by simpa using sz
    constructor
    · rw [front,List.length_append,len,width,List.length_cons]; omega
    · have bit : (bs.length == 0) = bs.isEmpty := by cases bs <;> rfl
      have advance : ((b.data.toList ++ material bs).drop 16) = material bs := by
        rw [← width,List.drop_left]
      have here : ((b.data.toList ++ material bs).take 16) = b.data.toList := by
        rw [← width,List.take_left]
      rw [List.length_cons,linear,front,advance,here,recov,Array.toArray_toList,bit,← last,← count]

theorem chunks_input {blocks : List Block} (pos : 0 < blocks.length)
    (ok : valid 0 blocks = true) : chunks (input blocks) = blocks := by
  obtain ⟨len,recov⟩ := recover ok
  rw [full_blocks _ _ (by simpa [input] using len) pos]
  have cast : (fun w : UInt32 => w.toBitVec.toNat.toUInt32) = id := by
    funext w
    simp
  simpa only [input,List.map_map,Function.comp_def,cast,List.map_id_fun,id_eq] using recov

/-- Pack one bounded compression at a time. Intermediate chaining values
are untrusted witnesses, including the terminal value. -/
inductive Trace : Array UInt32 → List Block → Array UInt32 → Prop where
  | done (a : Array UInt32) : Trace a [] a
  | step {a x z : Array UInt32} {b : Block} {bs : List Block}
      (here : forward a b = x) (tail : Trace x bs z) : Trace a (b :: bs) z

theorem Trace.replay {a z : Array UInt32} {blocks : List Block}
    (steps : Trace a blocks z) : blocks.foldl forward a = z := by
  induction steps with
  | done => rfl
  | step here _ ih => rw [List.foldl_cons, here, ih]

theorem bound {ws : Words} {blocks : List Block} {z : Array UInt32} {expected : Digest}
    (sequence : chunks ws = blocks)
    (steps : Trace initial blocks z)
    (endpoint : List.ofFn (result z) = List.ofFn expected) :
    digest ws = expected := by
  rw [fold_digest,sequence,steps.replay]
  exact NC4.Sidecar.Setup.digest_injective endpoint

#print axioms chunks_input
#print axioms full_blocks
#print axioms Trace.replay
#print axioms bound
#print axioms fold_digest
end V33.Pinned
