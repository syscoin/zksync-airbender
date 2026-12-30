import NativeWorkAppCommitment

/-!
One retained application delegation. Each callback contains a 4096-row
slice of every column. The offline Rust test rebuilds the columns and
writes a fresh flat cap. This checker joins that file to the recorded
cap and challenge. It does not formalize the Rust commitment algorithm.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Recommit
open ChunkEvidence
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte)
open DelegationCells (height width blocks)
open RetainedEpilogue.Unified
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

abbrev Coord := Fin 225 × Fin 1048576

/-- Offset in the concatenated cell payloads, excluding headers. -/
def offset (p : Coord) : Fin 235929600 :=
  ⟨p.2.val / 4096 * 921600 + p.1.val * 4096 + p.2.val % 4096, by omega⟩

def restore (i : Fin 235929600) : Coord :=
  (⟨i.val % 921600 / 4096,by omega⟩,
   ⟨i.val / 921600 * 4096 + i.val % 4096,by omega⟩)

theorem column_roundtrip (p : Coord) : restore (offset p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [restore,offset] <;> omega

theorem cell_roundtrip (i : Fin 235929600) : offset (restore i) = i := by
  apply Fin.ext
  simp only [restore,offset]
  omega

theorem unique (i : Fin 235929600) : ∃! p : Coord, offset p = i := by
  refine ⟨restore i,cell_roundtrip i,?_⟩
  intro p eq
  rw [← eq,column_roundtrip]

def plan : ChunkEvidence.Plan := ⟨batch,0,0,false,256⟩

def read (ps : List Packet) (flat : Words) (x : View) : Option Piece := do
  let a ← plan.read ps
  if decide (a.tape.used = 4090 ∧ a.cap = flat ∧ x.blake = splitCap false flat)
    then some a else none

variable {ps : List Packet} {flat : Words} {x : View} {a : Piece}

theorem original (h : read ps flat x = some a) :
    plan.read ps = some a ∧ a.tape.used = 4090 ∧ a.cap = flat ∧
    x.blake = splitCap false flat := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,decide_eq_true_eq,Option.some.injEq] at h
  obtain ⟨_,rd,ok,rfl⟩ := h
  exact ⟨rd,ok⟩

theorem flat_cap (h : read ps flat x = some a) :
    ps.length = 257 ∧ flat.length = 128 ∧
    ps[256]? = some (plan.last 4090 flat) ∧
    message x = beforeBlake x ++ flat ++ sectionWords others x.rest := by
  obtain ⟨rd,used,rfl,eq⟩ := original h
  obtain ⟨_,n,_,size⟩ := lengths rd
  refine ⟨n,size,?_,?_⟩
  · rw [← used]; exact returned rd
  · rw [message,eq,rejoin false a.cap size]

/-- At every exported payload index, restore the physical column and
global row. The active flag is checked even on the padding side. -/
theorem coordinate (h : read ps flat x = some a) (scan : a.tape.check false = true)
    (i : Fin 235929600) :
    let p := restore i
    let k := i.val / 921600
    let m := a.tape.row false p.2.val
    let d := a.tape.chunk k
    let j := 4 * (i.val % 921600)
    ps[k]? = some (plan.cell 4090 k d) ∧
    DelegationCells.accept false m (decide (p.2.val < 4090)) = true ∧
    ∃ w : Word, m[p.1.val]? = some w ∧ NC4.Raw.check w = true ∧
      (MemoryCells.load m p.1.val).val = w.toNat ∧
      ∃ z : j+3 < d.size, NC4.Sparse.le w =
        [(d[j]'(by omega)).toBitVec,(d[j+1]'(by omega)).toBitVec,
         (d[j+2]'(by omega)).toBitVec,(d[j+3]'z).toBitVec] := by
  obtain ⟨rd,used,_⟩ := original h
  have k : i.val / 921600 < 256 := by omega
  have ok := ((DelegationCells.tape_iff _ _).mp scan).2 _ k
  have c : (restore i).1.val < width false := (restore i).1.isLt
  have r : (restore i).2.val < blocks false * height := (restore i).2.isLt
  have pos : (restore i).2.val / height = i.val / 921600 := by
    simp only [restore,height]; omega
  have address : (restore i).1.val * height + (restore i).2.val % height =
      i.val % 921600 := by simp only [restore,height]; omega
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← used]; exact (cells rd _ k).1
  · rw [← used]; exact (DelegationCells.row_at scan ⟨_,r⟩).2
  · have b := DelegationCells.bytes_at ok
      ⟨(restore i).2.val % height,Nat.mod_lt _ (by decide)⟩ ⟨_,c⟩
    dsimp only at b
    simpa only [DelegationCells.Tape.row,pos,address] using b

/-- Replace only the recorded 1991 cap by the offline result. Both draws
and the work verification must still refer to this same seed. -/
def rebuilt (x : View) (flat : Words) :=
  Blake.hashes.hash (beforeBlake x ++ flat ++ sectionWords others x.rest)

theorem reproduced {row owner out : Words} {st ev : List Byte} {r : Run}
    (h : read ps flat x = some a) (ok : verify ps row owner st ev out = some (x,r)) :
    checkedDraw (rebuilt x flat) r st ev out = true ∧
    out = Statement.challenges (Statement.workSeed (rebuilt x flat) r.lo r.hi) := by
  have eq : seed x = rebuilt x flat := congrArg Blake.hashes.hash (flat_cap h).2.2.2
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,draw⟩,rfl,rfl⟩ := ok
  rw [← eq]
  exact ⟨draw,(of_decide_eq_true draw).2.2.2.2.2⟩

#print axioms reproduced
#print axioms column_roundtrip
#print axioms cell_roundtrip
#print axioms unique
#print axioms original
#print axioms flat_cap
#print axioms coordinate
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Recommit
