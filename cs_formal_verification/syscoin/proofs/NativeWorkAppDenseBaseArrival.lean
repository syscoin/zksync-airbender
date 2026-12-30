import NativeWorkAppDenseManifest
import NativeWorkAppDenseBaseReturn

/-!
From generated branches to the updated claim. Preserve all caller
suffixes. The correction polynomial is indexed by the original query
draw and the supplied data, even when a shared path is omitted.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseArrival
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
open DenseWhir (State Fold Window)
open DenseSqueeze (Packet packet)
open DenseBoundary (base)
open DenseLeaf (Branch)
open DenseShipment (assemble)
open DenseHarvest (answer)
open DenseContest (Policy)
open DenseDispatch (concrete)
open DenseSelected (start resume)
attribute [local irreducible] DenseContest.search DenseWhir.ordered DenseLeaf.produce
attribute [local irreducible] DenseWhir.digest Whir.powers Gkr.draw
local notation "dec6" => Host.Tower.decode
def insert (s : State) (data : Words) : State :=
  {s with c := DenseAscent.wrap s.c data}

def finish (f : Fold) (s : State) (cap : Words) (w : Window) : Fold :=
  {f with
    s := {s with c := w.stack.c},claim := Ext.add f.claim w.correction,
    entries := w.entries, cap}

variable {f : Fold} {p : Packet} {bs : List Branch} {data : Words}
    {s : State} {n : Nat} {d : Seed} {a : Policy}

theorem resumed (ok : assemble f.cap p.order bs {} = some data)
    (as : List Elem) (cap outside xs : Words) (s : State) :
    let u := insert s data
    let z := start f outside xs p.delta u
    let ctx := DenseShift.context base f as p.delta
    ∃ w, DenseWhir.opens ctx p.order z = some w ∧
      w.stack = DenseShipment.target s.c data ∧
      w.entries.length = f.entries.length + 329 ∧
      resume f as cap outside xs p.raw p.delta u = some (finish f u cap w) := by
  dsimp only
  obtain ⟨w,read,last,count⟩ := DenseShipment.openings f as p ok
    (start f outside xs p.delta s) s.c
  have open' : DenseWhir.opens (DenseShift.context base f as p.delta) p.order
      (start f outside xs p.delta (insert s data)) = some w := read
  refine ⟨w,open',last,count,?_⟩
  change (DenseWhir.opens (DenseShift.context base f as p.delta) p.order
    (start f outside xs p.delta (insert s data))).bind _ = _
  rw [open']
  rfl

theorem next_state (ok : assemble f.cap p.order bs {} = some data)
    (as : List Elem) (cap outside xs : Words) (s : State) :
    ∃ g, resume f as cap outside xs p.raw p.delta (insert s data) = some g ∧
      g.s = {s with c := DenseAscent.advance s.c data.length} ∧
      g.entries.length = f.entries.length + 329 ∧ g.cap = cap := by
  obtain ⟨w,_,last,count,eq⟩ := resumed (p := p) (f := f) ok as cap outside xs s
  refine ⟨_,eq,?_,count,rfl⟩
  simp only [finish,last,DenseShipment.target,insert]

theorem gate (win : answer (DenseContest.search (DenseRace.spec s.seed) a concrete).value =
      some (n,d))
    (ok : assemble f.cap (packet concrete n d).order bs {} = some data)
    (as : List Elem) (cap outside xs : Words) :
    let q := packet concrete n d
    let src := DenseUnpack.prepare (insert s data) d q
    let dst := DenseUnpack.next s q
    src.c.tape = q.words ++ (data ++ s.c.tape) ∧
    ∃ g, DenseBoundary.remaining f as cap outside xs src = some g ∧
      g.s = {dst with c := DenseAscent.advance dst.c data.length} ∧
      g.entries.length = f.entries.length + 329 ∧ g.cap = cap := by
  refine ⟨rfl,?_⟩
  rw [DenseSelected.selected (s := insert s data) win]
  exact next_state (p := packet concrete n d) (f := f) ok as cap outside xs
    (DenseUnpack.next s (packet concrete n d))

noncomputable section

theorem equation (ok : assemble f.cap p.order bs {} = some data)
    (as : List Elem) (cap outside xs : Words) (s : State) (t : DenseQuadratic.Table) :
    let u := insert s data
    let z := start f outside xs p.delta u
    let terms := (DenseManifest.rows p.order bs).map fun x =>
      DenseShift.piece t f.z.length base f.gamma as x.1 x.2
    ∃ w, resume f as cap outside xs p.raw p.delta u = some (finish f u cap w) ∧
      w.stack = DenseShipment.target s.c data ∧ w.entries.length = f.entries.length + 329 ∧
      DenseShift.offset t f.z.length w = DenseShift.offset t f.z.length z +
        terms.sum.eval (dec6 p.delta) := by
  obtain ⟨w,read,last,count,eq⟩ := resumed (p := p) (f := f) ok as cap outside xs s
  obtain ⟨hs,hist,off⟩ :=
    DenseShift.accounting t (fun _ mem => (DenseShuffle.indexed mem).1) read
  have align := (DenseManifest.aligned (ctx := DenseShift.context base f as p.delta)
    rfl ok s.c hist).2
  refine ⟨w,eq,last,count,?_⟩
  rw [← align,List.map_map]
  exact off

#print axioms resumed
#print axioms next_state
#print axioms gate
#print axioms equation

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseArrival
