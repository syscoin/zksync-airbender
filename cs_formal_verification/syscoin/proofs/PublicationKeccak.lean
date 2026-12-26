import NativePublication
import PinnedRoot
import JointExperiment

/-! SYSCOIN. Keep the two actual 64-byte receipt inputs distinct in
the Keccak part of the common table. A concrete answer and a sampled
answer are compared explicitly on the queried addresses only. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section
namespace V33.NativeRoute.Release.Events
open Finset NativeSampler.Joint NativeChain NativeChain.Boundary
open V33.Guest (Buf regs keccak key outputStatement receiptId queryBytes)
open Ledger.QueryOracle
open scoped Classical
attribute [local irreducible] Fintype.card keccak

variable {extra cap : Nat}
abbrev Domain (cap : Nat) := NativeSampler.Joint.Bytes cap
abbrev Query (extra cap : Nat) := Address extra (Domain cap)
abbrev Oracle (extra cap : Nat) := Table extra (Domain cap)

def encode (xs : Buf) (size : xs.length ≤ cap) : Domain cap :=
  ⟨⟨xs.length,Nat.lt_succ_of_le size⟩,fun i => (xs.get i).toFin⟩

def recover (x : Domain cap) : Buf := List.ofFn fun i => BitVec.ofFin (x.2 i)

theorem exact_bytes (xs : Buf) (size : xs.length ≤ cap) : recover (encode xs size) = xs :=
  List.ofFn_get xs

def answer (xs : Buf) := toWords (regs (keccak xs))

theorem answer_eq (x y : Buf) : answer x = answer y ↔ keccak x = keccak y := by
  constructor
  · intro h
    apply Guest.regs_inj
    funext j
    exact BitVec.eq_of_toFin_eq (congrFun h j)
  · intro h
    rw [answer,answer,h]

def request (extra : Nat) (xs : Buf) (size : xs.length ≤ cap) : Query extra cap :=
  .inr (encode xs size)

variable (ask : Strategy256 extra (Domain cap)) (q : Nat) (f : Oracle extra cap)

def absent (xs : Buf) (size : xs.length ≤ cap) :=
  request extra xs size ∉ seen ask f q [] ∨ f (request extra xs size) ≠ answer xs

theorem absent_iff (xs : Buf) (size : xs.length ≤ cap) :
    absent ask q f xs size ↔
      (request extra xs size, answer xs) ∉ Ledger.QueryOracle.Joint.issued ask f q [] := by
  rw [absent,Ledger.QueryOracle.Joint.issued_pair,not_and_or]

theorem receipt_pair {x y : Buf} (hx : x.length ≤ cap) (hy : y.length ≤ cap)
    (ne : x ≠ y) (same : keccak x = keccak y)
    (outside : f ∉ Ledger.QueryOracle.Joint.firstHits ask q localDup) :
    absent ask q f x hx ∨ absent ask q f y hy := by
  by_contra no
  obtain ⟨noX,noY⟩ := not_or.mp no
  rw [absent_iff] at noX noY
  obtain ⟨sx,ax⟩ := (Ledger.QueryOracle.Joint.issued_pair ..).mp (not_not.mp noX)
  obtain ⟨sy,ay⟩ := (Ledger.QueryOracle.Joint.issued_pair ..).mp (not_not.mp noY)
  have distinct : request extra x hx ≠ request extra y hy := by
    intro eq
    have sameCode := congrArg recover (Sum.inr.inj eq)
    exact ne ((exact_bytes x hx).symm.trans (sameCode.trans (exact_bytes y hy)))
  have paid : f ∈ Ledger.QueryOracle.Joint.firstHits ask q
      (Ledger.QueryOracle.Joint.duplicate (secondDomain extra (Domain cap))) :=
    (Ledger.QueryOracle.Joint.collision_event ..).mpr
      ⟨_,mem_inter.mpr ⟨sx,by simp [secondDomain,request]⟩,
       _,mem_inter.mpr ⟨sy,by simp [secondDomain,request]⟩,distinct,
       ax.trans (((answer_eq _ _).mpr same).trans ay.symm)⟩
  obtain ⟨k,used,hit⟩ := (Ledger.QueryOracle.Joint.membership ..).mp paid
  exact outside ((Ledger.QueryOracle.Joint.membership ..).mpr ⟨k,used,Or.inr hit⟩)

variable (room : 64 ≤ cap)

def keccakGap (tr : Receipt) (b : Guest.Batch) : Prop :=
  let x := payload tr.digest tr.statement
  let y := queryBytes b
  x ≠ y ∧ keccak x = receiptId b ∧
  (absent ask q f x (by rw [(lengths _ _ key).1]; exact room) ∨
   absent ask q f y (by simp [y,Guest.queryBytes]; exact room))

theorem keccak_gap {tr : Receipt} {b : Guest.Batch}
    (diff : Different keccak tr (regs key) (regs (outputStatement b)))
    (outside : f ∉ Ledger.QueryOracle.Joint.firstHits ask q localDup) :
    keccakGap ask q f room tr b := by
  unfold Different at diff
  dsimp only at diff
  rw [Guest.abi_input] at diff
  exact ⟨diff.1,diff.2,receipt_pair ask q f _ _ diff.1 diff.2 outside⟩

#print axioms exact_bytes
#print axioms answer_eq
#print axioms absent_iff
#print axioms receipt_pair
#print axioms keccak_gap
end V33.NativeRoute.Release.Events
end
