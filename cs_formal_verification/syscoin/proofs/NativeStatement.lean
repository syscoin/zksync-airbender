import NativeBlakeValues

/-!
SYSCOIN. Reconstruct the complete memory message and products of the
standard Sec152 unified route. The two operations defined on that message
are separated so their transcript and initial-state equations can be
checked independently of the order in which calls contribute.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words)
open Ext (Elem)
open Delegation (permutationTerms kind)

structure Totals where
  message : Words
  read : Elem
  write : Elem

def header (h : Words) : Words :=
  (h.drop 128).take 96 ++ (h.drop 224).take 3 ++ List.replicate 13 0

def start (h : Words) : Totals := ⟨header h,Ext.one,Ext.one⟩

def machineTag (x : Initial) : Words :=
  [128,atWord x.tops 0,atWord x.tops 1] ++ List.replicate 13 0

def blakeTag : Words := BitVec.ofNat 32 kind :: List.replicate 15 0

def product (it : Bool) (z regular ending : Elem) : Elem :=
  let y := Ext.mul z regular
  if it then Ext.mul y ending else y

def contribute (tag : Words) (it : Bool) (z : Totals) (x : Initial) (o : Gkr.Output) : Totals :=
  ⟨z.message ++ tag ++ x.memory, product it z.read o.permRead o.itRead,
    product it z.write o.permWrite o.itWrite⟩

def unifiedStep (_ : Nat) (it : Bool) (z : Totals) (x : Initial) (o : Gkr.Output) : Totals :=
  contribute (machineTag x) it z x o

def beginBlake (_ : Words) (z : Totals) (b : Word) : Totals :=
  if b.toNat = 0 then z else { z with message := z.message ++ blakeTag }

def delegationStep (_ : Nat) (z : Totals) (x : Initial) (o : Gkr.Output) : Totals :=
  contribute [] false z x o

def terms (u b : Nat) := u * 2^24 * 4 + b * permutationTerms

def sameProduct (z : Totals) (pair : Elem × Elem) :=
  Ext.equal (Ext.mul z.read pair.1) (Ext.mul z.write pair.2)

abbrev Challenge := Words → Seed → Word → Word → Bool
abbrev Initials := Words → Elem × Elem

def memory (check : Challenge) (init : Initials) (h : Words) (_ : Totals) (b : Word)
    (z : Totals) (lo hi : Word) : Bool :=
  decide (terms (unified h) b.toNat < 2^40) &&
  check h (Blake.hashes.hash z.message) lo hi && sameProduct z (init h)

def residual (check : Challenge) (init : Initials) : Delegation.Gate.Residual Totals Totals where
  init := start
  update := unifiedStep
  initBlake := beginBlake
  blakeUpdate := delegationStep
  memory := memory check init

def values (check : Challenge) (init : Initials) := Delegation.Gate.values (residual check init)

theorem header_width {h : Words} (size : h.length = 271) : (header h).length = 112 := by
  simp [header,size]

theorem block_width (x : Initial) : (machineTag x).length = 16 ∧ blakeTag.length = 16 := by
  simp [machineTag,blakeTag]

theorem no_delegation (h : Words) (z : Totals) : beginBlake h z 0 = z := by
  rfl

theorem nonzero_delegation (h : Words) (z : Totals) (a b : Word)
    (ha : a.toNat ≠ 0) (hb : b.toNat ≠ 0) :
    beginBlake h z a = beginBlake h z b := by
  simp [beginBlake,ha,hb]

theorem it_products (j : Nat) (z : Totals) (x : Initial) (o : Gkr.Output) :
    (unifiedStep j true z x o).read = Ext.mul (Ext.mul z.read o.permRead) o.itRead ∧
    (unifiedStep j true z x o).write = Ext.mul (Ext.mul z.write o.permWrite) o.itWrite ∧
    (unifiedStep j false z x o).read = (delegationStep j z x o).read ∧
    (unifiedStep j false z x o).write = (delegationStep j z x o).write := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Four permutation terms for each of 2^24 cycles. The full-statement
permutation ceiling is a separate guard from the carried NC1 count. -/
theorem term_bound {u b : Nat} (cap : u + b ≤ 4095) : terms u b < 2^40 := by
  unfold terms permutationTerms
  omega

theorem local_limit {u b : Nat} (cap : u + b ≤ 6) : terms u b ≤ 402653184 := by
  unfold terms permutationTerms
  omega

theorem memory_iff (check : Challenge) (init : Initials) (h : Words) (a z : Totals)
    (b lo hi : Word) (cap : unified h + b.toNat ≤ 4095) :
    memory check init h a b z lo hi = true ↔
      check h (Blake.hashes.hash z.message) lo hi = true ∧
      (∀ i, Ext.mul z.read (init h).1 i = Ext.mul z.write (init h).2 i) := by
  rw [memory,decide_eq_true (term_bound cap),Bool.true_and,Bool.and_eq_true,sameProduct,Ext.equal,
    beq_iff_eq,List.ofFn_injective.eq_iff,funext_iff]

#print axioms header_width
#print axioms block_width
#print axioms no_delegation
#print axioms nonzero_delegation
#print axioms it_products
#print axioms term_bound
#print axioms local_limit
#print axioms memory_iff
end RetainedEpilogue.Unified.Statement
