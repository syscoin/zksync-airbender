import NativeWorkAppDenseClimb

/-!
For every physically bounded sorted list the guarded assembler
succeeds on the reference tree. Adjacent duplicates preserve the
stack and keep the expected digest until the last occurrence.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTotal
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Leaves)
open DenseFrontier (Pending Next Later)
open DenseWhir (Query digest)
open DenseSupply (branch)
open DenseLeaf (Cache)
open DenseGkr (fields)
open DenseSqueeze (Packet)
attribute [local irreducible] DensePaths.node digest DenseAscent.produce DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
def Prepared (f : Leaves) (near : Option Nat) (k : Cache) : Prop :=
  Next f 20 0 near k.saved ∧
  match near with
  | none => k.dup = none
  | some j => DenseLeaf.matchesCache k j (digest (f j)) = true

def After (i : Nat) (near : Option Nat) := ∀ j, near = some j → i ≤ j

def Valid (f : Leaves) := ∀ i, i < 2^24 → fields (f i) 64 = true

variable {f : Leaves} {cap : Words} {q : Query} {near : Option Nat} {k : Cache}

theorem ready (f : Leaves) (near : Option Nat) : Prepared f near {} := by
  cases near with
  | none => exact ⟨rfl,rfl⟩
  | some i => exact ⟨DenseFrontier.clear _ _ _ _,rfl⟩

theorem empty (h : Prepared f none k) : k.saved.isEmpty && k.dup.isNone := by
  obtain ⟨saved,dup⟩ := h
  change k.saved = [] at saved
  change k.dup = none at dup
  simp [saved,dup]

theorem current (h : Prepared f (some q.tree) k) :
    Pending f 20 0 q.tree k.saved ∧
    DenseLeaf.matchesCache k q.tree (digest (f q.tree)) = true := by
  obtain ⟨pending,dup⟩ := h
  simp only [Next,pow_zero,Nat.div_one] at pending
  exact ⟨pending,dup⟩

theorem later {i : Nat} (sorted : After i near) (different : (near == some i) = false) :
    Later 0 i near := by
  intro j eq
  subst near
  have le := sorted j rfl
  have ne : j ≠ i := by
    intro h
    subst j
    simp at different
  simp only [pow_zero,Nat.div_one]
  omega

theorem cleared (k : DensePaths.Saved) (ready' : Next f 20 0 near k) :
    Prepared f near ⟨k,none⟩ := by
  refine ⟨ready',?_⟩
  cases near <;> rfl

theorem step (bound : DensePaths.Bound f 20 cap) (valid : Valid f)
    (limit : q.tree < 2^24) (before : Prepared f (some q.tree) k)
    (sorted : After q.tree near) :
    ∃ r, DenseLeaf.produce cap q.tree near (branch f q) k = some r ∧ Prepared f near r.state := by
  obtain ⟨pend,dup⟩ := current (q := q) before
  have depth := (DenseSupply.dimensions f 20 0 q.tree).1
  simp only [DenseLeaf.produce,branch,valid q.tree limit,limit,decide_true,Bool.and_self,
    depth,beq_self_eq_true,dup,guard,↓reduceIte,Bind.bind,pure,Option.bind_some]
  cases eq : near == some q.tree with
  | true =>
    have h := beq_iff_eq.mp eq
    subst near
    refine ⟨⟨f q.tree,⟨k.saved,some (q.tree,digest (f q.tree))⟩⟩,rfl,?_,?_⟩
    · simp only [Next,pow_zero,Nat.div_one]
      exact pend
    · simp [DenseLeaf.matchesCache]
  | false =>
    obtain ⟨r,hit,post⟩ := DenseClimb.full bound limit pend (later sorted eq)
    refine ⟨⟨f q.tree ++ r.words,⟨r.saved,none⟩⟩,?_,cleared _ post⟩
    simp only [Bool.false_eq_true,↓reduceIte,hit,Option.bind_some]

def Order (qs : List Query) := qs.Pairwise (fun a b => a.tree ≤ b.tree)

theorem all {qs : List Query} (bound : DensePaths.Bound f 20 cap) (valid : Valid f)
    (small : ∀ q ∈ qs, q.tree < 2^24) (order : Order qs)
    (h : Prepared f (qs.head?.map Query.tree) k) :
    ∃ data, DenseShipment.assemble cap qs (qs.map (branch f)) k = some data := by
  induction qs generalizing k with
  | nil => exact ⟨[],by rw [List.map_nil,DenseShipment.assemble,ite_eq_left (empty h)]⟩
  | cons q qs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have sorted : After q.tree (qs.head?.map Query.tree) := by
      intro j eq
      cases qs with
      | nil => contradiction
      | cons x xs =>
        cases Option.some.inj (show some x.tree = some j from eq)
        exact first x List.mem_cons_self
    obtain ⟨r,one,post⟩ := step (q := q) bound valid (small q List.mem_cons_self) h sorted
    obtain ⟨rest,hit⟩ := ih (fun x m => small x (List.mem_cons_of_mem _ m)) tail post
    refine ⟨r.words ++ rest,?_⟩
    simp only [List.map_cons,DenseShipment.assemble,one,hit,Bind.bind,pure,Option.bind_some]

theorem packet_order (p : Packet) : Order p.order := by
  apply (DenseShuffle.sorted p.raw).imp
  intro x y h
  omega

theorem generated (bound : DensePaths.Bound f 20 cap) (valid : Valid f) (p : Packet) :
    ∃ data, DenseShipment.assemble cap p.order (p.order.map (branch f)) {} = some data :=
  all bound valid (fun _ mem => (DenseShuffle.indexed mem).2.2.2.1) (packet_order p) (ready ..)

#print axioms ready
#print axioms empty
#print axioms current
#print axioms later
#print axioms cleared
#print axioms step
#print axioms all
#print axioms packet_order
#print axioms generated

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseTotal
