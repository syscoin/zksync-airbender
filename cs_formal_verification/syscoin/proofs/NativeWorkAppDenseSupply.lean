import NativeWorkAppDenseShipment

/-!
Address the full path by the bit-reversed coset and internal leaf.
The individual paths, including siblings omitted from the shipped
stream, are checked through the cap. The check can run on the CPU
outputs without materializing a second copy of the tree in Lean.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSupply
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Query digest)
open DenseLeaf (Branch)
open DensePaths (Leaves sibling node)
attribute [local irreducible] digest node
local notation "dec6" => Host.Tower.decode

def climb : List Words → Nat → Words → Words
  | [],_,d => d
  | x::xs,i,d => climb xs (i/2) (digest (DensePaths.pair i d x))

def levels (f : Leaves) : Nat → Nat → Nat → List Words
  | 0,_,_ => []
  | n+1,l,i => node f l (sibling i) :: levels f n (l+1) (i/2)

def branch (f : Leaves) (q : Query) : Branch :=
  ⟨f q.tree,levels f 20 0 q.tree⟩

def valid (cap : Words) (q : Query) (b : Branch) :=
  b.path.length == 20 && b.path.all (fun v => v.length == 8) &&
    DenseAscent.atCap cap (q.tree/2^20) (climb b.path q.tree (digest b.data))

def check (cap : Words) : List Query → List Branch → Bool
  | [],[] => true
  | q::qs,b::bs => valid cap q b && check cap qs bs
  | _,_ => false

theorem dimensions (f : Leaves) (n l i : Nat) :
    (levels f n l i).length = n ∧ (levels f n l i).all (fun v => v.length == 8) = true := by
  induction n generalizing l i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨len,h⟩ := ih (l+1) (i/2)
    simp only [levels,List.length_cons,len,List.all_cons,DensePaths.size,beq_self_eq_true,
      h,Bool.and_self,and_self]

theorem to_cap (f : Leaves) (n l i : Nat) :
    climb (levels f n l i) i (node f l i) = node f (l+n) (i/2^n) := by
  induction n generalizing l i with
  | zero => simp [levels,climb]
  | succ n ih =>
    rw [levels,climb,DensePaths.ordered,ih,Nat.div_div_eq_div_mul,pow_succ',show l+1+n=l+(n+1) by omega]

variable {f : Leaves} {cap : Words} {q : Query} {qs : List Query} {bs : List Branch}

theorem full (bound : DensePaths.Bound f 20 cap) (small : q.tree < 2^24) :
    valid cap q (branch f q) = true := by
  obtain ⟨len,sz⟩ := dimensions f 20 0 q.tree
  have index : q.tree / 2^20 < 16 := by omega
  have h := to_cap f 20 0 q.tree
  rw [node] at h
  simp only [valid,branch,len,sz,beq_self_eq_true,Bool.and_self,Bool.true_and,
    DenseAscent.atCap,index,decide_true,bound _ index]
  exact beq_iff_eq.mpr h.symm

theorem all (bound : DensePaths.Bound f 20 cap) (small : ∀ x ∈ qs, x.tree < 2^24) :
    check cap qs (qs.map (branch f)) = true := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,check,full bound (small _ List.mem_cons_self)]
    exact ih fun _ h => small _ (List.mem_cons_of_mem _ h)

theorem ordered (bound : DensePaths.Bound f 20 cap) (p : DenseSqueeze.Packet) :
    check cap p.order (p.order.map (branch f)) = true :=
  all bound fun _ h => (DenseShuffle.indexed h).2.2.2.1

theorem every (ok : check cap qs bs = true) :
    List.Forall₂ (fun q b => valid cap q b = true) qs bs := by
  induction qs generalizing bs with
  | nil =>
    cases bs <;> first | exact .nil | contradiction
  | cons q qs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [check,Bool.and_eq_true] at ok
      exact .cons ok.1 (ih ok.2)

#print axioms dimensions
#print axioms to_cap
#print axioms full
#print axioms all
#print axioms ordered
#print axioms every

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSupply
