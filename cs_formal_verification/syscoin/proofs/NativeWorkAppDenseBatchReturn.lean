import NativeWorkAppDenseArrival
import NativeWorkAppDenseHeader

/-!
Connect the fixed-body program to an accepted standalone observation
stream. Obtain both nonce values from serial minimality. The external
memory challenges, view and GKR body remain caller inputs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBatchReturn
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits)
open DenseExposure (seen Same)
open DenseDomain (domain oracle)
open scoped Classical
open CPU.Bridge.Sequence
open DenseWorkers (Job State)
open DenseLookup (fromHeader header)
open DenseArrival (bind_job first_zero)
open DenseSerial (EndAt)
open NativeWorkSchedule (limit)
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card

variable {v : View} {e ref tape calls reads actions : Words} {f : DenseWhir.Fold}
variable {js : List Job} {u : State} {st ev bs : List NC4.Sparse.Byte}

theorem length {a : DenseGkr.State}
    (ok : DenseWhir.front v e ref tape calls reads actions = some a) :
    (header v e).length = 178 := by
  have h := DenseWhir.from_prefix ok
  simp only [DenseGkr.replay,DenseGkr.begin?,Bind.bind,guard,pure,Option.bind_eq_some_iff] at h
  obtain ⟨_,⟨_,test,_⟩,_⟩ := h
  split at test <;> try contradiction
  rename_i b
  simp only [Bool.and_eq_true,beq_iff_eq] at b
  rw [header,List.length_append,List.length_append,b.1.1.1,b.1.1.2,b.1.2]

theorem coupled {r : ObservationWire.Stream}
    (check : DenseWhir.replay v e ref tape calls reads actions = some f)
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true) :
    (header v e).length = 178 ∧ tape[136]? = some 0 ∧ tape[137]? = some 0 ∧
    ∃ (a : DenseGkr.State) (p : DenseWhir.Fold) (seed : Seed)
        (g : DenseAbsorbs.Step) (x y : Word),
      let n := Statement.packedNonce x y
      let c : DenseDriver.Spec := ⟨a.layer.seed,11⟩
      DenseGates.Start v e ref tape calls reads actions 0 0 a p seed ∧
      tape[9294]? = some x ∧ tape[9295]? = some y ∧
      g.result.seed = a.layer.seed ∧
      reads = DenseGates.lookupRead v e 0 0 ++ g.reads ++ a.rest.reads ∧
      actions = g.actions ++ a.rest.actions ∧
      EndAt concrete c n ∧ n < limit ∧
      (fromHeader v e tape concrete).value =
        .launched (Gkr.draw Blake.hashes (DenseGates.lookup v e 0 0) 2).1 g
          (DenseSerial.Run.expected concrete c 0 0 n) ∧
      seed = Statement.workSeed g.result.seed x y ∧
      p.gamma = Whir.powers (DenseWhir.field (List.ofFn seed)) 32 ∧ p.s.seed = seed := by
  obtain ⟨os,_,steps,_⟩ := DenseWorkers.exact_stream ok eof finish
  have valid := DenseArrival.every plan steps finish
  obtain ⟨l,h,a,p,seed,start,tail⟩ := DenseGates.start check
  obtain ⟨x,y,lo,hi,out,history⟩ := start.words
  obtain ⟨xs,_,chain⟩ := DenseGates.rounds tail
  have first : f.s.history.reverse[0]? = some (DenseGates.header v e l h) := by
    rw [DenseGates.history chain,history]
    rfl
  have later : f.s.history.reverse[1]? = some ⟨List.ofFn a.layer.seed,x,y,11⟩ := by
    rw [DenseGates.history chain,history]
    rfl
  have init : DenseOccurrence.Bound js os 0 (DenseGkr.incoming v e) l h 0 :=
    DenseOccurrence.bind_at plan steps finish first
  obtain ⟨rfl,rfl⟩ := first_zero valid init
  have pos : DenseOccurrence.Bound js os 1 a.layer.seed x y 11 :=
    DenseOccurrence.bind_at plan steps finish later
  obtain ⟨expected,lt⟩ := bind_job valid (by decide) pos
  have room : 9294 ≤ tape.length := by
    have le := (List.getElem?_eq_some_iff.mp hi).choose
    omega
  obtain ⟨g,n,d,raw,act,found,job⟩ := DenseLookup.joined start.front room start.lo start.hi
  have same := (DenseSerial.endpoint concrete ⟨a.layer.seed,11⟩).unique found expected
  subst n
  refine ⟨length start.front,start.lo,start.hi,a,p,seed,g,x,y,start,lo,hi,d,raw,act,
    expected,lt,job,?_,start.batch.weights,start.batch.result⟩
  rw [d,out]

theorem count {r : ObservationWire.Stream}
    (check : DenseWhir.replay v e ref tape calls reads actions = some f)
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true)
    {extra : Nat} (room : 168 ≤ extra) :
    let p := fromHeader v e tape
    (DenseJournal.tables extra p concrete).card *
        (2^32)^(seen (p concrete).log).card = Fintype.card (Blocks.Table extra) ∧
      (∑ a ∈ DenseJournal.paths extra p, DenseJournal.weight extra a) =
        Fintype.card (Blocks.Table extra) := by
  have hdr := (coupled check plan ok eof finish).1
  have cert := DenseLookup.with_header (e := extra) v e tape (by omega)
  exact ⟨DenseJournal.mass cert concrete,DenseJournal.conservation cert⟩

#print axioms length
#print axioms coupled
#print axioms count

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBatchReturn
