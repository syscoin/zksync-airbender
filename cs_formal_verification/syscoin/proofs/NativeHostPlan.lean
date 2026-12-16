import NativeHostRows
import NativeStatementFold

/-! SYSCOIN. The full statement partition provides all preconditions of
the scalar implementation. Replacing the register and PC computations
does not change the memory check, success or failure, for any validated
header or candidate terminal accumulator. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host
open NC4.Sidecar (Word Words)
open NC4.Sidecar.Setup (Cache)
open Ext (Elem)
open Statement (multiplyRows register initialPC finalPC initialProducts)
open Counted
attribute [local irreducible] Ext.mul

def products (h : Words) : Elem × Elem :=
  let ext := externalWords h
  let read := multiplyRows fun i => last ext i (register h i)
  let write := multiplyRows (first ext)
  (Ext.mul read (pc ext (finalPC h)),Ext.mul write (pc ext initialPC))

theorem fold_eq {f g : Nat → Elem} (same : ∀ i < 32, f i = g i) :
    multiplyRows f = multiplyRows g := by
  have loop (xs : List Nat) (h : ∀ i ∈ xs, i < 32) (z : Elem) :
      xs.foldl (fun a i => Ext.mul a (f i)) z = xs.foldl (fun a i => Ext.mul a (g i)) z := by
    induction xs generalizing z with
    | nil => rw [List.foldl_nil,List.foldl_nil]
    | cons i xs ih =>
      rw [List.foldl_cons,List.foldl_cons,same i (h i (List.mem_cons_self ..))]
      exact ih (fun k hk => h _ (List.mem_cons_of_mem _ hk)) _
  exact loop (List.range 32) (fun _ h => List.mem_range.mp h) _

theorem factors {h : Words} (len : h.length = 271) (ok : validHead h) :
    products h = initialProducts h := by
  have safe := safe_of_valid len ok
  have a : multiplyRows (fun i => last (externalWords h) i (register h i)) =
      Statement.readRegisters h := fold_eq fun _ hi => last_eq safe hi _
  have b : multiplyRows (first (externalWords h)) = Statement.writeRegisters h :=
      fold_eq fun _ hi => first_eq safe hi
  rw [products]
  rw [a,b,pc_eq safe,pc_eq safe]
  rfl

theorem check_eq {h : Words} (len : h.length = 271) (ok : validHead h)
    (a z : Statement.Totals) (b lo hi : Word) :
    Statement.memory Statement.challengeOK products h a b z lo hi =
    Statement.memory Statement.challengeOK initialProducts h a b z lo hi := by
  rw [Statement.memory,Statement.memory,factors len ok]

theorem applied {t : Cache} {sl : Statement.CompleteSlice}
    {us : List (Call Statement.Main)} {bs : List (Call Statement.Totals)}
    (q : Partition t Statement.iterations sl us bs) :
    products sl.h = initialProducts sl.h ∧
    Statement.memory Statement.challengeOK products sl.h sl.a.data sl.b sl.d sl.lo sl.hi ∧
    ∀ i, Ext.mul sl.d.read (products sl.h).1 i = Ext.mul sl.d.write (products sl.h).2 i := by
  have eq := factors q.matched.headlen q.matched.headOK
  exact ⟨eq,by rw [check_eq q.matched.headlen q.matched.headOK]; exact q.matched.memory,
    by rw [eq];exact (Statement.agreement false q).2.2⟩

#print axioms fold_eq
#print axioms factors
#print axioms check_eq
#print axioms applied
end RetainedEpilogue.Unified.Host
