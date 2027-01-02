import NativeWorkAppDenseStarter

/-!
A ten-word input which passes the 21-bit contest cannot be an
earlier rejected serial candidate. Cover all such earlier messages
by a short list of actual full replies.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOldWins
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseDomain (oracle)
open DenseEightLog (keep)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
open DenseDriver (Exposure partialKey)
open DensePrior (Log)
open DenseDispatch (key)
open DenseJournal (search)
open DenseSerial (EndAt)
open DenseSerial.Run (prefixOf ending)
open NativeWorkSchedule (limit)
open DensePaths (Leaves)
open DenseBranches (node forest)
open DenseVectors (Col)
attribute [local irreducible] DenseStages.stage DenseLaunch.gkr DenseProposal.produce DenseOutside.run
local notation "dec6" => Host.Tower.decode
def Pass (H : Oracle) (k : Words) := HashRead.passes (H k 0) 21 = true

def Valid (n : Nat) (H : Oracle) (xs : Log) :=
  ∃ ks : List Words, ks.length ≤ n ∧
    ∀ k ∈ xs.map partialKey, k.length = 10 → Pass H k →
      k ∈ ks ∧ Exposure.full k (H k) ∈ xs

def Bound {α : Type} (n : Nat) (q : Call α) := ∀ H, Valid n H (q H).log

variable {α β : Type} {m n : Nat} {p : Call α} {q : α → Call β}
  {H : Oracle} {c : DenseDriver.Spec} {k : Words}

theorem append {xs ys : Log} (h : Valid m H xs) (g : Valid n H ys) :
    Valid (m+n) H (xs ++ ys) := by
  obtain ⟨a,sx,l⟩ := h
  obtain ⟨b,sy,r⟩ := g
  refine ⟨a ++ b,by rw [List.length_append];exact Nat.add_le_add sx sy,?_⟩
  intro k mem len pass
  rw [List.map_append,List.mem_append] at mem
  rcases mem with left | right
  · obtain ⟨f,w⟩ := l _ left len pass
    exact ⟨List.mem_append_left _ f,List.mem_append_left _ w⟩
  · obtain ⟨f,w⟩ := r _ right len pass
    exact ⟨List.mem_append_right _ f,List.mem_append_right _ w⟩

theorem bind (h : Bound m p) (g : ∀ x, Bound n (q x)) :
    Bound (m+n) (nextCall p q) := fun H => append (h H) (g _ H)

theorem fixed (n : Nat) (x : α) : Bound n (DenseJournal.fixed x) := by
  intro H
  exact ⟨[],Nat.zero_le _,by simp [DenseJournal.fixed]⟩

theorem other (k : Words) (length : k.length ≠ 10) : Bound 0 (DenseJournal.read k) := by
  intro H
  exact ⟨[],le_rfl,by simp [DenseJournal.read,partialKey,length]⟩

theorem weaker (h : Pass H k) {bits : Nat} (short : bits ≤ 16) :
    HashRead.passes (H k 0) bits = true := by
  simp only [Pass,HashRead.passes,decide_eq_true_eq,Nat.shiftRight_eq_div_pow] at h ⊢
  exact h.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))

theorem discard {i r : Nat} {z : DenseDriver.Result} (endAt : EndAt H c n)
    (bits : c.bits ≤ 16) (le : i+r ≤ n)
    (mem : k ∈ (prefixOf H c 0 0 z i r).reads.map partialKey) (pass : Pass H k) :
    k ∈ z.reads.map partialKey := by
  induction r generalizing i with
  | zero => exact mem
  | succ r ih =>
    simp only [prefixOf,DenseSerial.Run.addPair,List.map_cons,partialKey,List.mem_cons] at mem
    rcases mem with eq | tail
    · subst k
      have bad := endAt.missed i (by omega)
      unfold DenseSerial.passes at bad
      rw [weaker pass bits] at bad
      contradiction
    · exact ih (i := i+1) (by omega) tail

theorem serial (c : DenseDriver.Spec) (bits : c.bits ≤ 16) : Bound 1 (search c) := by
  intro H
  obtain ⟨n,endAt,_⟩ := DenseSerial.endpoint H c
  rw [DenseLookup.serial c bits H endAt]
  have keepFull (z : DenseDriver.Result) (i r : Nat) (x : Exposure) (mem : x ∈ z.reads) :
      x ∈ (prefixOf H c 0 0 z i r).reads := by
    induction r generalizing i with
    | zero => exact mem
    | succ r ih => rw [prefixOf]; exact List.mem_cons_of_mem _ (ih _)
  refine ⟨[key c n],le_rfl,?_⟩
  intro k mem _ pass
  have last := discard (z := ending H c 0 0 n) (i := 0) (r := n) endAt bits (by omega) mem pass
  unfold ending at last
  split at last
  · rename_i lt
    simp only [DenseSerial.Run.addPair,DenseSerial.Run.success,List.map_cons,partialKey,
      List.map_nil,List.mem_cons,List.not_mem_nil,or_false,or_self] at last
    subst k
    refine ⟨List.mem_cons_self,keepFull (ending H c 0 0 n) 0 n _ ?_⟩
    rw [ending,ite_eq_left lt]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · cases last
#print axioms append
#print axioms bind
#print axioms fixed
#print axioms other
#print axioms weaker
#print axioms discard
#print axioms serial

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOldWins
