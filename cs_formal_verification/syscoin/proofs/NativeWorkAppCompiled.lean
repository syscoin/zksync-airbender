import NativeWorkAppReduction

/-!
Read the application product subgraphs with their original compiler
addresses. An omitted address stays unsupported. The generated verifier
instead uses positions among the emitted values. Compare each traversal
before multiplying, then transport through the explicit-slice checks.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24576
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Compiled
open RetainedEpilogue.Unified
open Cells (Slot)
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

structure Graph where
  read : Nat
  write : Nat
  layers : List Products.Stage
  deriving Lean.ToExpr

def source : String := include_str "app_compiled.txt"

elab "compiledMemory" : term => do
  let mut rows : List (List Nat) := []
  for line in source.trimAscii.toString.splitOn "\n" do
    let some xs := (line.splitOn " ").mapM String.toNat? | throwError "non-numeric address"
    rows := xs :: rows
  let mut rest := rows.reverse
  let mut out : List Graph := []
  for i in [:11] do
    let [k,r,w,n]::ys := rest | throwError "compiled header"
    unless k == i && n > 0 && n ≤ ys.length do throwError "compiled layer count"
    let some layers := Products.readLayers (ys.take n) | throwError "compiled product layer"
    out := ⟨r,w,layers⟩ :: out
    rest := ys.drop n
  unless rest.isEmpty do throwError "extra compiled layers"
  return Lean.toExpr out.reverse

def graphs : List Graph := compiledMemory
def graph (i : Slot) := graphs[i.val]?.getD ⟨0,0,[]⟩

def addr (i : Slot) (wr : Bool) := if wr then (graph i).write else (graph i).read

theorem ports : graphs.length = 11 ∧ ∀ (i : Slot) (wr : Bool),
    addr i wr = Products.root i + wr.toNat ∧
    (graph i).layers.length = (Products.circuit i).layers.length := by
  decide +kernel

theorem ordered : ∀ (i : Slot) (wr : Bool),
    Products.follow (graph i).layers (addr i wr) = some (Products.expected i wr) := by
  decide +kernel

theorem same_path (i : Slot) (wr : Bool) :
    Products.follow (graph i).layers (addr i wr) =
      (Products.port (Products.circuit i).ports wr).bind
        (Products.follow (Products.circuit i).layers) := by
  rw [ordered,Products.placement.2]
  exact (Products.wiring i wr).symm

noncomputable section
def evaluate (v : Products.Atom → L) (i : Slot) (wr : Bool) :=
  Products.run v (graph i).layers (addr i wr)

theorem gate_values (v : Products.Atom → L) (i : Slot) (wr : Bool) :
    evaluate v i wr = Products.output v i wr :=
  (Products.evaluate v _ _ _ (ordered i wr)).trans (Products.at_port v i wr).symm

variable {d : Masks.Jobs} {ws tops e : Words}

theorem row (ok : Masks.capture ws tops d = true) (e : Words)
    (i : Slot) (wr : Bool) (r : Fin (Cells.rows i)) :
    evaluate (Products.input d tops e i r) i wr = some (Products.result d tops e wr i r) := by
  rw [gate_values,Products.result_exact ok]

/-- Bind a supplied Ext6 column to the compiler's physical output. The
runtime comparison on the registered jobs is evidence about one run.
It does not construct this hypothesis for all executions. -/
def Emits (d : Masks.Jobs) (tops e : Words) (cols : Reduction.Column) :=
  ∀ i wr r, evaluate (Products.input d tops e i r) i wr =
    some (Host.Tower.decode (cols i wr r))

theorem rows_match {cols : Reduction.Column} (ok : Masks.capture ws tops d = true)
    (h : Emits d tops e cols) : Reduction.RowsMatch d tops e cols := by
  intro i wr r
  exact Option.some.inj ((h i wr r).symm.trans (row ok e i wr r))

theorem full_slices {cols : Reduction.Column} {xs : Slot → Words}
    (ok : Masks.capture ws tops d = true) (safe : Host.safe e)
    (h : Emits d tops e cols) (checks : Reduction.compareSlices xs cols = true) (wr : Bool) :
    let tr := trace11 (Factors.table d tops)
    (∏ i, Host.Tower.decode (Gkr.rangeProduct (xs i) (Reduction.offset wr))) *
      Products.terminal e wr = NativeSampler.Memory.accumulated id (Products.challenge e)
        (if wr then tr.writes else tr.reads) :=
  Reduction.consume_trace ok safe checks (rows_match ok h) wr

end
#print axioms full_slices
#print axioms rows_match
#print axioms row
#print axioms gate_values
#print axioms same_path
#print axioms ordered
#print axioms ports
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Compiled
