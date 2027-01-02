import NativeWorkConsecutive

/-!
The standalone RV32 fixture has no machine trace or teardown sequence.
Rebuild the F09C record using the last physical delegation writes for
x10, x11 and x12. The instruction also updates x0's timestamp. Other registers are zero and the tape
contains only delegation instructions. No program receipt is inferred.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.DelegationExit
open NC4.Sidecar (Word Words)
open ChunkEvidence DelegationCells
open MemoryCells (Flat std)
open RetainedEpilogue.Unified

def write (m : Flat) (j : Nat) : EndPoint :=
  let c := (leaf m j).2
  ⟨word (std c.valueLo + 65536 * std c.valueHi),std c.timeLo + 524288 * std c.timeHi⟩

def lastRow (a : Tape) := a.row false (a.used-1)

def state (a : Tape) (i : Nat) : EndPoint :=
  if i = 32 then ⟨word (4*a.used),4+4*a.used⟩
  else if a.used = 0 then ⟨0,0⟩
  else match i with
  -- ReplayerVM sets the timestamp even though x0 retains value zero.
  -- The invocation column is one tick past the last cycle's base.
  | 0 => ⟨0,(inv (lastRow a) - 1) ||| 2⟩
  | 10 => write (lastRow a) 0
  | 11 => write (lastRow a) 25
  | 12 => write (lastRow a) 42
  | _ => ⟨0,0⟩

def image (a : Tape) (batch : ChunkEvidence.Batch) (caps : List Words) : Words :=
  [0x43393046,batch.lo,batch.hi,0,0,0,1,0,0] ++
  (List.range 33).flatMap (fun i => Producer.raw (state a i)) ++
  [0,0,0,1,1991,1,8] ++ Producer.records 2 caps

def agrees (a : Tape) (d : Delivery) (ws : Words) : Bool :=
  ws.length == 251 && !d.plan.unified && d.plan.sequence == 0 &&
  d.cosets.length == 8 && d.cosets.all (fun c => c.length == 16) &&
  decide (ws = image a d.plan.batch d.cosets) &&
  (List.range 33).all (fun i => decide (Producer.endpoint ws i = some (state a i)))

variable {a : Tape} {d : Delivery} {ws : Words}

theorem exact_image (h : agrees a d ws = true) :
    ws.length = 251 ∧ d.plan.unified = false ∧ d.plan.sequence = 0 ∧
    d.cosets.length = 8 ∧ (∀ c ∈ d.cosets, c.length = 16) ∧
    ws = image a d.plan.batch d.cosets ∧
    ∀ i < 33, Producer.endpoint ws i = some (state a i) := by
  simp only [agrees,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨len,u⟩,seq⟩,n⟩,sz⟩,w⟩,es⟩ := h
  exact ⟨len,u,seq,n,sz,w,es⟩

/-- This snapshot cannot substitute for any terminal Unified owner. -/
theorem separate (h : agrees a d ws = true) (k : Nat) (batch binary : ChunkEvidence.Batch) :
    Producer.decode k batch binary ws = none := by
  cases e : Producer.decode k batch binary ws with
  | none => rfl
  | some x =>
    have len := (Producer.decoded e).1
    have short := (exact_image h).1
    omega

theorem final_registers (h : agrees a d ws = true) (used : a.used ≠ 0) :
    Producer.endpoint ws 10 = some (write (lastRow a) 0) ∧
    Producer.endpoint ws 11 = some (write (lastRow a) 25) ∧
    Producer.endpoint ws 12 = some (write (lastRow a) 42) ∧
    Producer.endpoint ws 32 = some ⟨word (4*a.used),4+4*a.used⟩ := by
  have f := (exact_image h).2.2.2.2.2.2
  rw [f 10 (by decide),f 11 (by decide),f 12 (by decide),f 32 (by decide)]
  simp [state,used]

/-- Exclude unintended carry between the two halves of a register. -/
def fits (m : Flat) (j : Nat) : Bool :=
  let c := (leaf m j).2
  decide (std c.valueLo < 65536 ∧ std c.valueHi < 65536 ∧
    std c.timeLo < 524288 ∧ std c.timeHi < 524288)

theorem exact_halves {m : Flat} {j : Nat} (h : fits m j = true) :
    let c := (leaf m j).2
    let w := write m j
    w.value.toNat % 65536 = std c.valueLo ∧ w.value.toNat / 65536 = std c.valueHi ∧
    w.time % 524288 = std c.timeLo ∧ w.time / 524288 = std c.timeHi := by
  simp only [fits,decide_eq_true_eq] at h
  simp only [write,word,BitVec.toNat_ofNat]
  omega

def recorded (ps : List Packet) (row snapshot : Words) : Option Tape := do
  let r ← Deliveries.decode row
  let d := r.receipt
  let piece ← d.plan.read (project d.id ps)
  let a := piece.tape
  if agrees a d snapshot && (a.used == 0 ||
       (Consecutive.segment a 0 a.used 5 &&
         [0,25,42].all (fits (lastRow a)))) then some a else none

theorem received {ps : List Packet} {row : Words} {s : Scope}
    {bound n i : Nat} {raw : List Words}
    (scope : Deliveries.checked bound n ps raw = some s) (atIndex : raw[i]? = some row)
    (h : recorded ps row ws = some a) :
    ∃ r : Deliveries.Row, row = Deliveries.encode r ∧ r.issue = i ∧ r.receipt.owner < bound ∧
      s.jobs[r.receipt.id.toNat]? = some r.receipt ∧ r.used = a.used ∧
      agrees a r.receipt ws = true ∧
      (0 < a.used → Consecutive.segment a 0 a.used 5 = true ∧
        ∀ j ∈ [0,25,42], fits (lastRow a) j = true) ∧
      ∃ piece : Piece, piece.tape = a ∧ piece.cap = r.receipt.flat ∧
        project r.receipt.id ps = r.receipt.plan.encode piece := by
  obtain ⟨l,b⟩ := Deliveries.owner_bound scope
  obtain ⟨r,rd,w,id,_,slot,piece,rp,used,_,flat,packets⟩ := Deliveries.from_request l atIndex
  simp only [recorded,rd,Option.bind_eq_bind,Option.bind_some,rp,
    Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨eq,valid⟩,rfl⟩ := h
  exact ⟨r,w,id,b _ (List.mem_of_getElem? slot),slot,used.symm,eq,
    fun gt => valid.resolve_left (by omega),piece,rfl,flat.symm,packets⟩

theorem zero_access (h : agrees a d ws = true)
    (valid : Consecutive.segment a 0 a.used 5 = true) (used : 0 < a.used) :
    Producer.endpoint ws 0 = some ⟨0,(4 * a.used) ||| 2⟩ := by
  have clk := (Consecutive.active valid (show a.used-1 < a.used by omega)).2.2.2.2
  rw [Nat.zero_add] at clk
  have t : inv (lastRow a) - 1 = 4*a.used := by unfold lastRow; omega
  rw [(exact_image h).2.2.2.2.2.2 0 (by decide)]
  simp [state,Nat.ne_of_gt used,t]

#print axioms zero_access
#print axioms received
#print axioms exact_halves
#print axioms exact_image
#print axioms separate
#print axioms final_registers

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.DelegationExit
