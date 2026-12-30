import NativeWorkAppDenseReadback

/-!
Invert the generated verifier step. The query gate receives the exact
outside value and both returned challenge seeds. The opening cut is
the transmitted data when the verifier ends at an empty suffix.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReadGate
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
open DenseJournal (search nextCall)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseBeforeFresh (Stage pause)
open DenseProposal (produce blank packet)
open DenseOpening (resume)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseHandoff (task dest out)
open DenseBoundary (base)
open DenseAffineBase (leaves)
open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseJobCut (prior bytes)
open DenseVectors (Col)
open scoped Classical
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next DenseDepot.build
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search DenseBranches.make Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseWhir (State)
open DenseBaseError (Recorded Receipt)
open DenseLanding (initial loadTail)
open DenseSqueeze (Packet)
open DenseReadback (front)
local notation "dec6" => Host.Tower.decode
variable {f z : Fold} {p : Receipt} {r : Elem} {t : Col}
    {i w : Nat} {a : Policy} {b u : Seed} {data : Words}

def entry (f : Fold) (t : Col) (i : Nat) (b : Seed) (q : Packet) (u : Seed) (data : Words) :=
  {f with s := initial t f.s i b q u data}

theorem header {q : Packet}
    (win : answer (task t f.s.seed).value = some (i,b))
    (h : Recorded (entry f t i b q u data) z r p) :
    p.cap = DenseHandoff.cap t f.s.seed ∧ p.outside = List.ofFn b ∧
    p.data = Ext.toList (out t f.s.seed b) ∧
    p.s = loadTail (dest t f.s i b) q u data := by
  obtain ⟨eq,pass⟩ := DenseBoundary.winner (s := f.s) (cap := DenseHandoff.cap t f.s.seed) win
  have read := DenseLanding.front (s := f.s) (DenseHandoff.size t f.s.seed)
    (DenseBoundary.valid t (gamma f.s.seed) b) pass q u data
  rw [eq] at read
  have same := Option.some.inj ((front h).symm.trans read)
  exact ⟨(Prod.mk.inj same).1,(Prod.mk.inj (Prod.mk.inj same).2).1,
    Prod.mk.inj (Prod.mk.inj (Prod.mk.inj same).2).2⟩

theorem cut {g : Fold} (h : Recorded g z r p) (empty : z.s.c.tape = []) :
    DenseWireShift.cut base p = p.x.c.tape := by
  have split := (DenseWireShift.bytes (DenseWireShift.base h)).2.1
  rw [empty,List.append_nil] at split
  exact split.symm

theorem exact_inputs
    (win : answer (task t f.s.seed).value = some (i,b))
    (qu : answer (DenseContest.search (DenseRace.spec (dest t f.s i b).seed) a concrete).value =
      some (w,u))
    (h : Recorded (entry f t i b (DenseSqueeze.packet concrete w u) u data) z r p)
    (empty : f.s.c.tape = []) (done : z.s.c.tape = []) :
    let q := DenseSqueeze.packet concrete w u
    p.outside = List.ofFn b ∧ p.data = Ext.toList (out t f.s.seed b) ∧
    p.raw = q.raw ∧ p.x.seed = q.last ∧ p.d = q.delta ∧ DenseWireShift.cut base p = data := by
  obtain ⟨_,outside,value,arrive⟩ := header win h
  obtain ⟨raw,last,tape,delta⟩ := DenseReadback.query
    (s := DenseBaseArrival.insert (dest t f.s i b) data) h qu arrive
  refine ⟨outside,value,raw,last,delta,?_⟩
  rw [cut h done,tape]
  change data ++ f.s.c.tape = data
  rw [empty,List.append_nil]
#print axioms header
#print axioms cut
#print axioms exact_inputs

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReadGate
