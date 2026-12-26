import NC1Decode
import NativePublication

/-!
SYSCOIN. Join the word-level operations to the selected receipt.
The counter added at the last step comes from the parsed parent
header. The inherited portion is read from x26–x29 of that same input.
The program count equals three plus the terminal repeat count.
-/
set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace NC1.U32
def narrow (s : Regs) : State :=
  ⟨BitVec.ofNat 32 s.unrolled,BitVec.ofNat 32 s.unified,
   BitVec.ofNat 32 s.compression,BitVec.ofNat 32 s.word⟩

variable {s w : Regs} {n : Nat}

theorem fits (h : NC1.decode w = some (s,n)) :
    view (narrow w) = w ∧ view (narrow s) = s := by
  obtain ⟨rfl,a,d,_,c⟩ := (decode_spec ..).mp h
  have lo : s.word < 16 := by unfold allowed at a; omega
  have hi : pack s.word n < 2^32 := by rw [pack_eq lo c]; omega
  unfold depth at d
  simp only [view,narrow,NC1.encoded,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : s.word < 2^32),
    Nat.mod_eq_of_lt (by omega : s.unrolled < 2^32),
    Nat.mod_eq_of_lt (by omega : s.unified < 2^32),
    Nat.mod_eq_of_lt (by omega : s.compression < 2^32)]
  constructor <;> trivial

theorem backed (h : NC1.decode w = some (s,n)) :
    (decode (narrow w)).map pair = some (s,n) ∧
    (programs (narrow s)).map BitVec.toNat = some (depth s) ∧
    (finish (BitVec.ofNat 32 n) (narrow s)).map view = some w := by
  obtain ⟨wOk,sOk⟩ := fits h
  obtain ⟨_,a,d,_,c⟩ := (decode_spec ..).mp h
  have keep : (BitVec.ofNat 32 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have cap : BitVec.ofNat 32 n ≤ (4095 : Word) := BitVec.le_def.mpr (by rw [keep];exact c)
  rw [decode_all,wOk,h,program_count,sOk,finish_all cap,sOk,keep]
  exact ⟨rfl,(programs_spec ..).mpr ⟨a,rfl,d⟩,(finish_spec c).mpr h⟩

theorem restored {k amount : Nat} (h : NC1.decode w = some (s,k)) (ok : k + amount ≤ 4095) :
    (restore (BitVec.ofNat 32 amount) (narrow w)).map pair = some (s,k+amount) := by
  have keep : (BitVec.ofNat 32 amount).toNat = amount := Nat.mod_eq_of_lt (by omega)
  have cap : BitVec.ofNat 32 amount ≤ (4095 : Word) := BitVec.le_def.mpr (by
    rw [keep]; change amount ≤ 4095; omega)
  rw [restore_all cap, keep, (fits h).1, NC1.inherit,h]
  simp [charge,show k ≤ 4095 - amount by omega,Nat.add_comm]

#print axioms fits
#print axioms backed
#print axioms restored
end NC1.U32

namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (CompleteSlice)
open NC1.U32 (narrow pair restore view programs)
open V33.Guest (Buf keccak)

theorem machine_counts {wire carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (src : checked Settlement.cache plan keccak wire carrier tr) :
    ∃ (s : CompleteSlice) (r n k : Nat),
      tr.events = s.events ∧ tr.retained = s.h ++ s.middle ++ s.last ∧
      coreProfile tr.answer r n ∧
      4 ≤ r + 3 ∧ r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n ≤ 4095 ∧
      n = k + (unified s.h + s.b.toNat) ∧
      (restore (BitVec.ofNat 32 (unified s.h + s.b.toNat)) (narrow (child s.h).wire)).map pair =
        some (⟨0,r-1,0,3⟩,n) ∧
      (NC1.U32.decode (narrow tr.answer.wire)).map pair = some (⟨0,r,0,3⟩,n) ∧
      (programs (narrow ⟨0,r,0,3⟩)).map BitVec.toNat = some (r+3) ∧
      (NC1.U32.finish (BitVec.ofNat 32 n) (narrow ⟨0,r,0,3⟩)).map view = some tr.answer.wire := by
  obtain ⟨s,r,n,k,_,events,kept,core,prior,total,_,cap,_⟩ :=
    Root.observedLink (FinalImage.to_checked src)
  obtain ⟨_,_,small,le,_⟩ := (NC1.decode_spec ..).mp core.2
  obtain ⟨decode,count,final⟩ := NC1.U32.backed core.2
  have atEnd : NC1.depth ⟨0,r,0,3⟩ = r + 3 := by simp [NC1.depth,NC1.bits];omega
  rw [atEnd] at small le count
  rw [Nat.add_assoc] at total
  have restored := NC1.U32.restored (amount:=unified s.h + s.b.toNat) prior
    (total ▸ cap)
  rw [← total] at restored
  exact ⟨s,r,n,k,events,kept,core,by have := core.1;omega,small,le,cap,total,
    restored,decode,count,final⟩

#print axioms machine_counts
end V33.NativeRoute.Release
