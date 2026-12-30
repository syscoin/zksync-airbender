import NativeWorkDeliveries

/-!
Check consecutive invocations on the same state and message buffers.
This is a local predicate for runs without intervening memory operations.
It is not a scheduling requirement for arbitrary delegation sequences.
The 43 ordinary accesses carry forward. The virtual port is paired with
the caller instead and is deliberately outside the range.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.DelegationCells.Consecutive
open NC4.Sidecar (Words)
open MemoryCells (Flat num)
open CommitmentBook CommitmentBook.Deliveries ChunkEvidence
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

def carries (left right : Flat) : Bool :=
  (List.range 43).all fun j => decide ((leaf left j).2 = (leaf right j).1)

def segment (a : Tape) (start len time : Nat) : Bool :=
  decide (0 < len ∧ start + len ≤ a.used ∧ a.used ≤ blocks false * height ∧
    a.chunks.size = blocks false) &&
  (List.range len).all (fun i =>
    let m := a.row false (start+i)
    (a.chunk ((start+i)/height)).size == 4 * (width false * height) &&
    rowOK m true && inv m == time + 4*i) &&
  (List.range (len-1)).all (fun i =>
    carries (a.row false (start+i)) (a.row false (start+i+1)))

variable {a : Tape} {start len time i : Nat}

theorem active (ok : segment a start len time = true) (hi : i < len) :
    start+i < a.used ∧ (start+i)/height < a.chunks.size ∧
    (a.chunk ((start+i)/height)).size = 4 * (width false * height) ∧
    rowOK (a.row false (start+i)) true = true ∧
    inv (a.row false (start+i)) = time + 4*i := by
  simp only [segment,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨_,l,b,c⟩,rows⟩,_⟩ := ok
  obtain ⟨⟨sz,r⟩,v⟩ := rows i hi
  refine ⟨by omega,?_,sz,r,v⟩
  rw [c,Nat.div_lt_iff_lt_mul (by decide : 0 < height)]
  omega

theorem transition (ok : segment a start len time = true)
    (hi : i+1 < len) (j : Fin 43) :
    let wr := (leaf (a.row false (start+i)) j.val).2
    let rd := (leaf (a.row false (start+i+1)) j.val).1
    wr = rd ∧ rd.timeLo = num ((time + 4*i + 2) % 524288) ∧
      rd.timeHi = num ((time + 4*i + 2) / 524288) := by
  obtain ⟨_,_,_,on,ts⟩ := active ok (show i < len by omega)
  have w := write_time on j
  rw [ts] at w
  simp only [segment,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    carries,decide_eq_true_eq] at ok
  have eq := ok.2 i (by omega) j.val j.isLt
  exact ⟨eq,by rw [← eq]; exact w⟩

/-- Equality at the two distinct generated cache locations holds for
every vector of challenges. No division by a memory factor is used. -/
theorem cache (ok : segment a start len time = true)
    (hi : i+1 < len) (j : Fin 43) (e : Words) :
    fromCache e (a.row false (start+i)) (338 + pos j.val true) =
      fromCache e (a.row false (start+i+1)) (338 + pos j.val false) := by
  let k : Fin 44 := ⟨j.val,by omega⟩
  change fromCache e _ (338 + pos k.val true) = fromCache e _ (338 + pos k.val false)
  rw [fromCache,fromCache,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    generated_factor e _ k true,generated_factor e _ k false]
  simp only [Option.getD_some,pick,↓reduceIte,Bool.false_eq_true]
  exact congrArg (MemoryCells.factor e) (transition ok hi j).1

/-- Bind the segment to the issued row, selecting only its own callbacks. -/
def readSegment (ps : List Packet) (ws : Words) (start len time : Nat) : Option Tape := do
  let r ← decode ws
  let d := r.receipt
  let piece ← d.plan.read (project d.id ps)
  if !d.plan.unified && segment piece.tape start len time then some piece.tape else none

theorem issued {n upper idx : Nat} {ps : List Packet} {raw : List Words}
    {s : Scope} {ws : Words} (good : Deliveries.checked upper n ps raw = some s)
    (atIndex : raw[idx]? = some ws) (h : readSegment ps ws start len time = some a) :
    segment a start len time = true ∧
    ∃ r : Deliveries.Row, ws = encode r ∧ r.issue = idx ∧ r.receipt.owner < upper ∧
      r.receipt.plan.unified = false ∧ s.jobs[r.receipt.id.toNat]? = some r.receipt ∧
      ∃ piece : Piece, piece.tape = a ∧ a.used = r.used ∧ r.receipt.flat = piece.cap ∧
        project r.receipt.id ps = r.receipt.plan.encode piece := by
  obtain ⟨l,b⟩ := owner_bound good
  obtain ⟨r,rd,w,id,_,slot,piece,rp,used,_,flat,packets⟩ := from_request l atIndex
  simp only [readSegment,rd,Option.bind_eq_bind,Option.bind_some,rp,
    Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨u,sg⟩,rfl⟩ := h
  exact ⟨sg,r,w,id,b _ (List.mem_of_getElem? slot),u,slot,piece,rfl,used,flat,packets⟩

#print axioms active
#print axioms transition
#print axioms cache
#print axioms issued

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.DelegationCells.Consecutive
