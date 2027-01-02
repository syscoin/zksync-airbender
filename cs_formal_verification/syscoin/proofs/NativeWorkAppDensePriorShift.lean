import NativeWorkAppDenseBeforeFresh

/-!
Use the supplied earlier journal and cap as an explicit prediction.
If the received polynomial differs, exhibit a missing or conflicting
full journal entry for a hash used by the checking path. Nothing in
these results assigns a probability or chooses the cutoff for a caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorShift
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Fold Round)
open DensePrior (Log)
open DenseWireShift (Recorded)
open DenseBaseError (Receipt)
open DenseShift (context forecast)
open DenseQuadratic (Wrong)
open DenseTerminal (Rows)
open DensePriorPaths (source)
open DenseDispatch (concrete)
open Polynomial
attribute [local irreducible] DenseWhir.digest Host.Tower.decode DenseWhir.ordered
attribute [local irreducible] DenseLabels.leaves
local notation "dec6" => Host.Tower.decode
noncomputable section

def projected (log : Log) (r : Round) (cap : Words) :=
  DenseLabels.leaves (DensePriorPaths.source log r cap)

def predict (log : Log) (t : Rows) (r : Round) (f : Fold) (as : List Elem)
    (outside data raw : Words) :=
  DenseShift.forecast t f r as (projected log r f.cap) outside data raw

def exception (log : Log) (r : Round) (f : Fold) (as : List Elem) (p : Receipt) :=
  DensePriorPaths.exception log (context r f as p.d) p.hits

variable {log : Log} {r : Round} {f z : Fold} {as : List Elem} {p : Receipt}

theorem algebra (h : DenseWireShift.Recorded r f z as p) (t : Rows)
    {leaves : DensePaths.Leaves} (same : ∀ j ∈ p.hits, j.data = leaves j.q.tree) :
    DenseWireShift.received t r f as p =
      DenseShift.forecast t f r as leaves p.outside p.data p.raw := by
  rw [DenseWireShift.round_trip h,DenseQueryError.poly,DenseQueryError.terms,DenseTapeCut.observed,
    List.map_map,DenseShift.forecast,← DenseShift.posted h.history same]
  rfl

theorem compare (h : DenseWireShift.Recorded r f z as p)
    (fits : DenseDriver.Fits concrete log) :
    (∀ t, DenseWireShift.received t r f as p =
      predict log t r f as p.outside p.data p.raw) ∨ exception log r f as p := by
  rcases DensePriorPaths.agreement h.history rfl fits with same | fault
  · exact .inl (fun t => algebra h t same)
  · exact .inr fault

theorem identical (t : Rows) (log : Log) (r : Round) (f : Fold) (as : List Elem)
    (outside data raw : Words) (s : DenseWhir.State) :
    predict log t r {f with s} as outside data raw =
      predict log t r f as outside data raw := rfl

theorem root (h : DenseWireShift.Recorded r f z as p)
    (fits : DenseDriver.Fits concrete log) {t : Rows}
    (loss : DenseShift.Root (DenseWireShift.received t r f as p) r p.x) :
    exception log r f as p ∨
    DenseShift.Root (predict log t r f as p.outside p.data p.raw) r p.x := by
  rcases compare h fits with eq | fault
  · exact .inr (eq t ▸ loss)
  · exact .inl fault

theorem branch (h : DenseWireShift.Recorded r f z as p)
    (fits : DenseDriver.Fits concrete log) {t : Rows} (bad : Wrong t f) :
    exception log r f as p ∨
    DenseShift.Root (predict log t r f as p.outside p.data p.raw) r p.x ∨ Wrong t z := by
  rcases DenseWireShift.carry h bad with loss | carried
  · exact Or.imp_right Or.inl (root h fits loss)
  · exact .inr (.inr carried)

theorem no_change {f' z' : Fold} {p' : Receipt} (h : DenseWireShift.Recorded r f z as p)
    (other : DenseWireShift.Recorded r f' z' as p')
    (fits : DenseDriver.Fits concrete log)
    (keep : f' = {f with s := f'.s}) (outside : p.outside = p'.outside)
    (data : p.data = p'.data) (raw : p.raw = p'.raw) :
    exception log r f as p ∨ exception log r f' as p' ∨
    ∀ t, DenseWireShift.received t r f as p = DenseWireShift.received t r f' as p' := by
  rcases compare h fits with eq | fault
  · rcases compare other fits with eq' | fault'
    · refine .inr (.inr (fun t => ?_))
      rw [eq,eq',outside,data,raw,keep]
      exact (identical t log r f as _ _ _ _).symm
    · exact .inr (.inl fault')
  · exact .inl fault

#print axioms algebra
#print axioms compare
#print axioms identical
#print axioms root
#print axioms branch
#print axioms no_change

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorShift
