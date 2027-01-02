import NativeWorkAppDenseBaseComplete

/-!
Every sibling requested from a rebuilt coset belongs to a root
actually visited by that rebuild. This derives coverage of the
per-query reads without an assumption that both cosets were used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRegion
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseRevisit (Touched touched left right roots)
open DenseWhir (Query)
open DenseSqueeze (Packet)
open DensePaths (Leaves sibling)
open DenseDispatch (Oracle)
open DenseDriver (Fits)
open DenseBranches (node forest)
attribute [local irreducible] node forest DenseDepot.build DenseWhir.ordered DenseWhir.digest
local notation "dec6" => Host.Tower.decode
def Within (t : Touched) (n i : Nat) := i/2^n ∈ roots t

variable {t : Touched} {q : Query} {p : Packet} {n i : Nat} {f : Leaves} {H G : Oracle}

theorem left_mem (used : t.left = true) (small : i < 8) : i ∈ roots t := by
  rw [roots,ite_eq_left used]
  apply List.mem_append_left
  change i ∈ List.range 8
  exact List.mem_range.mpr small

theorem right_mem (used : t.right = true) (large : 8 ≤ i) (small : i < 16) : i ∈ roots t := by
  rw [roots,ite_eq_left used]
  apply List.mem_append_right
  simp only [DenseRevisit.right,List.mem_cons,List.not_mem_nil]
  omega

theorem region (t : Touched) (i j : Nat) (lt : i < 2^24)
    (rotate : i%2^23*2 + i/2^23 = j) (l : j%2=0 → t.left = true)
    (r : j%2=1 → t.right = true) : Within t 20 i := by
  have small : i/2^23 < 2 := by omega
  have side : j%2 = i/2^23 := by
    rw [← rotate,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  clear rotate
  unfold Within
  by_cases h : i/2^20 < 8
  · exact left_mem (l (by omega)) h
  · exact right_mem (r (by omega)) (by omega) (by omega)

theorem inside (mem : q ∈ p.order) : Within (touched p) 20 q.tree := by
  obtain ⟨lt,inv⟩ := (DenseShuffle.indexed mem).2.2.2
  apply region (touched p) q.tree q.index lt inv
  · intro hit
    simp only [touched,List.any_eq_true,beq_iff_eq]
    exact ⟨q,mem,hit⟩
  · intro hit
    simp only [touched,List.any_eq_true,beq_iff_eq]
    exact ⟨q,mem,hit⟩

theorem parent (h : Within t (n+1) i) : Within t n (i/2) := by
  rw [Within,Nat.div_div_eq_div_mul,← pow_succ']
  exact h

theorem other (h : Within t (n+1) i) : Within t (n+1) (sibling i) := by
  have eq : sibling i / 2 = i / 2 := by
    unfold sibling
    split <;> omega
  rw [Within,pow_succ',← Nat.div_div_eq_div_mul,eq]
  exact parent h

theorem reused (inside' : Within t n i)
    (fits : Fits G (forest f 20 (roots t) H).log)
    {l : Nat} (height : l+n = 20) :
    Fits G (node f l i H).log := by
  apply DenseDepot.below n
  rw [height]
  exact DenseDepot.part (j := i/2^n) inside' fits

theorem same {l : Nat} (height : l+n=20) (small : i < 16*2^n) (inside' : Within t n i)
    (width : ∀ j, (f j).length = 64) (fits : Fits G (forest f 20 (roots t) H).log) :
    DenseRetrieval.read (DenseDepot.build f H).value n l i =
      DenseRetrieval.read (DenseDepot.build f G).value n l i := by
  induction n generalizing l i with
  | zero => rfl
  | succ n ih =>
    have lt : i/2 < 16*2^n := by rw [pow_succ,← Nat.mul_assoc] at small; omega
    have hit := reused (f := f) (H := H) (G := G) (other inside') fits height
    have eq := (DenseDepot.certified (m := 54) width (by decide) l (sibling i)).replay H G hit
    rw [DenseRetrieval.read,DenseRetrieval.read,ih (by omega) lt (parent inside')]
    simp only [DenseDepot.build,DenseRetrieval.inside height small,↓reduceIte,eq]

theorem branches (width : ∀ j, (f j).length = 64)
    (fits : Fits G (forest f 20 (roots (touched p)) H).log) :
    p.order.map (DenseRetrieval.get f (DenseDepot.build f H).value) =
      p.order.map (DenseRetrieval.get f (DenseDepot.build f G).value) := by
  apply List.map_congr_left
  intro x mem
  have lt : x.tree < 16*2^20 := (DenseShuffle.indexed mem).2.2.2.1
  simp only [DenseRetrieval.get,same (f := f) (G := G) (H := H) (l := 0) rfl lt (inside mem) width fits]

#print axioms left_mem
#print axioms right_mem
#print axioms region
#print axioms inside
#print axioms parent
#print axioms other
#print axioms reused
#print axioms same
#print axioms branches

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRegion
