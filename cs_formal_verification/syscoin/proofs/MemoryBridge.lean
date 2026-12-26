import MemoryStatistic

/-!
SYSCOIN. Bind the six answers of the finite oracle walk to the
word iterator used by the existing DrawLayout memory model.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 900
noncomputable section
namespace NativeSampler.Memory
open DrawLayout DrawLayout.Paired Ledger Ledger.QueryOracle Ledger.QueryOracle.History Finset
open scoped Classical
attribute [local irreducible] limit support LookupWork.accepted
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

theorem advance (H : Hash) (d : Digest) (n : Nat) :
    chain H d (n+1) = chain H (H (List.ofFn d)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => H (List.ofFn x)) ih

variable {extra : Nat} (f : Key extra → Digest)
theorem follow (n : Nat) (k : Key extra) (i : Fin n) :
    Block.run f (link extra) n k i = chain (tableHash f) (f k) i.val := by
  have step (x : Digest) : tableHash f (List.ofFn x) = f (link extra x) := by
    rw [tableHash,dite_eq_left (by simp)]
    rfl
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [Block.run,Block.front,Fin.cons_succ,ih,Fin.val_succ,advance,step]

def received (s : Digest) (n : Nonce) : Batch :=
  Block.run f (link extra) 6 (root extra s n)

theorem stream_prefix (s : Digest) (n : Nonce) (i : Nat) (hi : i < 6) :
    extend (received f s n) i = stream (tableHash f) s n i := by
  rw [extend,received,follow,stream]
  have first : tableHash f (input s n) = f (root extra s n) :=
    (lookup_prefix f s n).1
  rw [first]
  exact congrArg _ (Nat.mod_eq_of_lt hi)

def challenges (d : Stream) : Challenges Lane :=
  (fun i => sample d i.val,sample d 6)

theorem fields (d : Stream) :
    memory d = (fun i => words ((challenges d).1 i), words (challenges d).2) := rfl

theorem head (s : Digest) (n : Nonce) :
    (view (received f s n)).1 = (work (stream (tableHash f) s n),
      challenges (stream (tableHash f) s n)) := by
  have chunk (i : Nat) (hi : i ≤ 6) :
      sample (extend (received f s n)) i = sample (stream (tableHash f) s n) i := by
    funext j
    rw [sample,sample,stream_prefix f s n _ (by simp only [position]; omega)]
  refine Prod.ext ?_ (Prod.ext (funext fun i => chunk i.val (by omega)) (chunk 6 (by decide)))
  change work (extend (received f s n)) = _
  rw [work,stream_prefix f s n _ (by decide)]
  rfl

theorem test (t : Trace) (s : Digest) (n : Nonce) :
    let d := stream (tableHash f) s n
    received f s n ∈ paid t ↔ work d ≤ (limit - 1) >>> 19 ∧ t.reads ≠ t.writes ∧
      accumulated (value Syscoin.BabyBear6.E39610A6.Native.encoding) (challenges d) t.reads =
      accumulated (value Syscoin.BabyBear6.E39610A6.Native.encoding) (challenges d) t.writes := by
  rw [paid,mem_filter,and_iff_right (mem_univ _),head,mem_product,mem_bad]
  rw [LookupWork.accepted,mem_filter,mem_range,Nat.shiftRight_eq_div_pow]
  exact and_congr (and_iff_right (stream (tableHash f) s n 0 0).isLt) Iff.rfl

#print axioms advance
#print axioms follow
#print axioms stream_prefix
#print axioms fields
#print axioms head
#print axioms test
end NativeSampler.Memory
end
