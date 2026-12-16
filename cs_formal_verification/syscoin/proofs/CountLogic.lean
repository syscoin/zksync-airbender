import CountImage

/-!
SYSCOIN. The software bit count, milestone mask and unsigned guards
used in both recursion programs. All four input registers are arbitrary.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace V33.Counter.Image
open RV
abbrev Frame := NC1.U32.State

def tests (w : Word) :=
  !(15 : Word).ult w && !((((0xc0cf : Word) >>> (w.setWidth 5).toNat) &&& 1) == 0)

def population (w : Word) :=
  let a := w - ((w >>> 1) &&& 0x55555555)
  let b := (a &&& 0x33333333) + ((a >>> 2) &&& 0x33333333)
  let c := (b + (b >>> 4)) &&& 0x0f0f0f0f
  let d := c + (c <<< 8)
  (d + (d <<< 16)) >>> 24

/-- The three subtractions on the path to the ten-program cap. -/
def enough (x : Frame) (total : Word) :=
  let n := population x.word
  let t := x.unrolled + n
  let u := (t + 1) + x.unified
  tests x.word && !(9 - n).ult x.unrolled && !(9 - t).ult x.unified &&
    !(10 - u).ult x.compression && !total.ult (u + x.compression)

def output (w n : Word) := ((n <<< 4) ||| w) ||| 0xe6010000

theorem masks (w : Word) : tests w = true ↔ w ∈ NC1.U32.milestones := by
  by_cases h : w.toNat < 16
  · have small : ∀ i : Fin 16, tests (BitVec.ofNat 32 i.val) = true ↔
        BitVec.ofNat 32 i.val ∈ NC1.U32.milestones := by decide +kernel
    simpa using small ⟨w.toNat,h⟩
  · have gt : (15 : Word).ult w = true := by
      rw [BitVec.ult_eq_decide,decide_eq_true_eq]
      change 15 < w.toNat
      omega
    simp only [tests,gt,Bool.not_true,Bool.false_and,Bool.false_eq_true,NC1.U32.legal]
    simp only [false_iff, NC1.allowed]
    omega

theorem pop (w : Word) (valid : w ∈ NC1.U32.milestones) :
    population w = w.cpop := by
  simp only [NC1.U32.milestones,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem ok (a b : Word) : (!a.ult b) = true ↔ b ≤ a := by
  simp [BitVec.ult_eq_decide,BitVec.le_def]

theorem checked (x : Frame) (total : Word) :
    (if enough x total then some (output x.word total) else none) =
      (NC1.U32.finish total x).map NC1.U32.State.word := by
  simp only [enough,Bool.and_eq_true,ok,masks,NC1.U32.finish,NC1.U32.programs]
  by_cases h : x.word ∈ NC1.U32.milestones
  · have one : (10 : Word) - 1 = 9 := by decide +kernel
    have sum : x.unrolled + x.word.cpop + 1 = 1 + x.word.cpop + x.unrolled := by
      rw [BitVec.add_comm _ 1, BitVec.add_comm x.unrolled, ← BitVec.add_assoc]
    have sub : (9 : Word) - (x.unrolled + x.word.cpop) =
        10 - (1 + x.word.cpop + x.unrolled) := by
      rw [BitVec.add_comm x.unrolled,← one,BitVec.sub_sub,← BitVec.add_assoc]
    have first : (9 : Word) - x.word.cpop = 10 - (1 + x.word.cpop) := by
      rw [← BitVec.sub_sub,one]
    have packed : output x.word total = (NC1.U32.encoded x total).word := by
      unfold output NC1.U32.encoded NC1.U32.tag
      rw [BitVec.or_comm (total <<< 4) x.word,BitVec.or_assoc,BitVec.or_comm (total <<< 4)]
    rw [pop _ h,sub,first,sum,packed]
    simp only [h,ite_true,true_and,NC1.U32.consume,NC1.U32.add,ge_iff_le]
    by_cases a : x.unrolled ≤ 10 - (1 + x.word.cpop)
    · by_cases b : x.unified ≤ 10 - (1 + x.word.cpop + x.unrolled)
      · by_cases c : x.compression ≤ 10 - (1 + x.word.cpop + x.unrolled + x.unified)
        · simp only [a,b,c,true_and,ite_true,Bind.bind,Option.bind]
          split <;> rfl
        · simp only [a,b,c,true_and,false_and,ite_true,ite_false,Bind.bind,
            Option.bind,Option.map_none]
      · simp only [a,b,true_and,false_and,ite_true,ite_false,Bind.bind,
          Option.bind,Option.map_none]
    · simp only [a,false_and,ite_false,Bind.bind,Option.bind,Option.map_none]
  · simp [h]

#print axioms masks
#print axioms pop
#print axioms checked
end V33.Counter.Image
