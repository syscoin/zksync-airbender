import NativeWorkAppDenseBaseReady

/-!
Specialize the two-offset query to the unpacked 32-column layout.
The argument here starts at the coset evaluations. No statement
about the FFT or raw witness extraction is needed for the indexing.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGather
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
open DenseShuffle (leaf)
open DenseWhir (Query)
open DenseGkr (fields)
open DenseSqueeze (Packet)
attribute [local irreducible] DenseWhir.ordered DenseWhir.digest DensePaths.node
local notation "dec6" => Host.Tower.decode
abbrev Columns := Nat → Nat → Nat → Word

def Canonical (c : Columns) :=
  ∀ a j x, a < 2 → j < 32 → x < 2^24 → canonical (c a j x) = true

def leafAt (c : Columns) : Leaves := fun t =>
  List.ofFn fun k : Fin 64 =>
    c (t/2^23) (k.val/2) ((k.val%2)*2^23 + t%2^23)

def raw (c : Columns) (i : Nat) : Words :=
  List.ofFn fun k : Fin 64 => c (i%2) (k.val%32) (k.val/32*2^23 + i/2)

def index (j : Nat) := (j%2)*32 + j/2

def pack (ws : Words) : Words :=
  List.ofFn fun k : Fin 64 => ws[index k.val]?.getD 0

def unpack (ws : Words) : Words :=
  List.ofFn fun k : Fin 64 => ws[2*(k.val%32)+k.val/32]?.getD 0

variable {c : Columns} {q : Query} {p : Packet}

theorem width (c : Columns) (t : Nat) : (leafAt c t).length = 64 := by
  rw [leafAt,List.length_ofFn]

theorem valid (ok : Canonical c) : DenseTotal.Valid (leafAt c) := by
  intro i small
  rw [fields,width,beq_self_eq_true,Bool.true_and,List.all_eq_true]
  intro w mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  have lt := j.isLt
  exact ok _ _ _ (by omega) (by omega) (by omega)

theorem address {i : Nat} (small : i < 2^24) :
    leaf i / 2^23 = i%2 ∧ leaf i % 2^23 = i/2 := by
  unfold leaf
  omega

theorem transpose (c : Columns) {i : Nat} (small : i < 2^24) :
    pack (raw c i) = leafAt c (leaf i) := by
  apply List.ext_getElem
  · simp only [pack,leafAt,List.length_ofFn]
  intro j lo _
  have hi : j < 64 := by simpa only [pack,List.length_ofFn] using lo
  have ix : index j < 64 := by unfold index; omega
  have get : index j < (raw c i).length := by simpa only [raw,List.length_ofFn]
  simp only [pack,leafAt,List.getElem_ofFn,List.getElem?_eq_getElem get,Option.getD_some,
    (address small).1,(address small).2]
  simp only [raw,List.getElem_ofFn]
  simp only [show index j % 32 = j/2 by unfold index; omega,
    show index j / 32 = j%2 by unfold index; omega]

theorem inverse {ws : Words} (len : ws.length = 64) : unpack (pack ws) = ws := by
  apply List.ext_getElem
  · simp only [unpack,List.length_ofFn,len]
  intro j _ hi
  have small : j < 64 := hi.trans_eq len
  have get : 2*(j%32)+j/32 < (pack ws).length := by
    rw [pack,List.length_ofFn]
    omega
  simp only [unpack,List.getElem_ofFn]
  simp only [List.getElem?_eq_getElem get,Option.getD_some]
  simp only [pack,List.getElem_ofFn]
  simp only [show index (2*(j%32)+j/32) = j by unfold index; omega,
    List.getElem?_eq_getElem hi,Option.getD_some]

theorem selected (c : Columns) (mem : q ∈ p.order) :
    pack (raw c q.index) = (DenseSupply.branch (leafAt c) q).data := by
  obtain ⟨_,eq,tree,_,_⟩ := DenseShuffle.indexed mem
  have lt : q.index < 2^24 := by
    rw [eq]
    exact DensePacking.indices p.raw
  rw [transpose c lt,DenseSupply.branch,tree]

#print axioms width
#print axioms valid
#print axioms address
#print axioms transpose
#print axioms inverse
#print axioms selected

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGather
