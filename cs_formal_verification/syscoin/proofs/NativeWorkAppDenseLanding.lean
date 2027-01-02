import NativeWorkAppDenseBaseArrival

/-!
Place the generated openings behind both work gates. The first update
executes from the fold cursor and consumes the outside value, the
two nonces and the assembled stream. It leaves the next message unread.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLanding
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
open DenseWhir (Fold State)
open DenseSqueeze (Packet packet)
open DenseBoundary (base post restore)
open DenseBaseArrival (insert)
open DenseLeaf (Branch)
open DenseShipment (assemble)
open DenseHarvest (answer)
open DenseContest (Policy)
open DenseDispatch (concrete)
open DenseHandoff (task dest out)
open DenseVectors (Col)
attribute [local irreducible] DenseContest.search DenseLeaf.produce DenseWhir.ordered
attribute [local irreducible] DenseOutside.value DenseBranches.make Gkr.draw
local notation "dec6" => Host.Tower.decode
def loadTail (s : State) (p : Packet) (d : Seed) (data : Words) :=
  DenseUnpack.prepare (DenseBaseArrival.insert s data) d p

def before (s : State) (cap : Words) (i : Nat) (x : Elem)
    (p : Packet) (d : Seed) (data : Words) :=
  let next := DenseBoundary.update (post s cap i) (Ext.toList x)
  let tail := loadTail next p d data
  DenseBoundary.prepare (restore s tail) cap i x

variable {f : Fold} {t : Col} {a : Policy} {i n : Nat} {b d : Seed}
    {s : State} {x : Elem} {cap data : Words} {bs : List Branch}

theorem front (len : cap.length = 128) (valid : Host.good x)
    (pass : HashRead.passes ((post s cap i).seed 0) 11 = true)
    (p : Packet) (d : Seed) (data : Words) :
    let u := DenseBoundary.update (post s cap i) (Ext.toList x)
    DenseBoundary.read (before s cap i x p d data) =
      some (cap,List.ofFn (post s cap i).seed,Ext.toList x,loadTail u p d data) := by
  let u := DenseBoundary.update (post s cap i) (Ext.toList x)
  exact DenseBoundary.generated (s := restore s (loadTail u p d data)) len x valid pass

def initial (t : Col) (s : State) (i : Nat) (b : Seed) (p : Packet) (d : Seed)
    (data : Words) :=
  before s (DenseHandoff.cap t s.seed) i (out t s.seed b) p d data

theorem wire (win : answer (task t s.seed).value = some (i,b))
    (p : Packet) (d : Seed) (data : Words) :
    let h := DenseOutside.suffix t (DenseBatch.gamma s.seed) (DenseHandoff.cap t s.seed)
      (task t s.seed).value
    (initial t s i b p d data).c.tape = h ++ (p.words ++ (data ++ s.c.tape)) := by
  simp only [initial,before,DenseOutside.suffix,win,DenseBoundary.prepare,restore,
    DenseInsertion.prepend,DenseInsertion.nonce,DenseHandoff.out,DenseUnpack.prepare,
    DenseUnpack.reserve,DenseUnpack.appendFresh,loadTail,DenseBaseArrival.insert,DenseAscent.wrap,
    DenseBoundary.update,post,DenseInsertion.paid,Packet.words,List.append_assoc,List.cons_append,
    List.nil_append]

theorem complete (win : answer (task t f.s.seed).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec (dest t f.s i b).seed) a concrete).value =
      some (n,d))
    (ok : assemble f.cap (packet concrete n d).order bs {} = some data) (as : List Elem) :
    let p := packet concrete n d
    let g := {f with s := initial t f.s i b p d data}
    let dst := DenseUnpack.next (dest t f.s i b) p
    ∃ z, DenseWhir.update base g as = some z ∧
      z.s = {dst with c := DenseAscent.advance dst.c data.length} ∧
      z.entries.length = f.entries.length + 329 ∧ z.cap = DenseHandoff.cap t f.s.seed := by
  obtain ⟨eq,pass⟩ := DenseBoundary.winner (s := f.s) (cap := DenseHandoff.cap t f.s.seed) win
  have read := front (s := f.s) (DenseHandoff.size t f.s.seed)
    (DenseBoundary.valid t (DenseBatch.gamma f.s.seed) b) pass (packet concrete n d) d data
  rw [eq] at read
  let g := {f with s := initial t f.s i b (packet concrete n d) d data}
  have hit : DenseBoundary.read g.s = some (DenseHandoff.cap t f.s.seed,List.ofFn b,
      Ext.toList (out t f.s.seed b),loadTail (dest t f.s i b) (packet concrete n d) d data) := read
  dsimp only
  rw [DenseBoundary.query_boundary g as hit]
  exact (DenseBaseArrival.gate (s := dest t f.s i b) (f := g) query ok as
    (DenseHandoff.cap t f.s.seed) (List.ofFn b) (Ext.toList (out t f.s.seed b))).2

#print axioms front
#print axioms wire
#print axioms complete

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLanding
