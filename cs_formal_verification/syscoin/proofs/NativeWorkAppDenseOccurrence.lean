import NativeWorkAppDenseGates
import NativeWorkAppDenseCharges

/-!
Bind the verifier position, worker ordinal, winning probe, digest and
decoder input. No distinctness assumption is made about hash inputs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOccurrence
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job)
open DenseGates (Site Valid Slot)
open DenseDispatch (concrete)
open DenseControl (expose)
open DenseCharges (longKey)
attribute [local irreducible] Blake.hashes Statement.hash

variable {js : List Job} {os : List Observation} {u : DenseWorkers.State}
variable {st ev : List NC4.Sparse.Byte} {n k : Nat} {f : DenseWhir.Fold}
variable {v : View} {e ref tape calls reads actions : Words}

def Bound (js : List Job) (os : List Observation) (k : Nat) (seed : Seed)
    (l h : Word) (bits : Nat) : Prop :=
  let digest := Statement.workSeed seed l h
  let key := List.ofFn seed ++ [l,h]
  ∃ j i p, js[k]? = some j ∧ j.key = ⟨List.ofFn seed,l,h,bits⟩ ∧
    j.seed.get = seed.get ∧ DenseCharges.chosen j = key ∧
    ((expose js os concrete).reads.filterMap longKey)[k]? = some key ∧
    os[i]? = some (.work (.probe k p)) ∧ p.lo = l ∧ p.hi = h ∧ p.passed = true ∧
    p.raw = digest 0 ∧ j.digest = List.ofFn digest ∧
    (os.flatMap DenseWinners.digestOf)[k]? = some (List.ofFn digest) ∧
    ∀ m, DenseWinners.Occurs os k j m → m = i

theorem bind_at (plan : DenseWorkers.inputs f.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (finish : DenseWorkers.done u n = true) {seed : Seed} {l h : Word} {bits : Nat}
    (hit : f.s.history.reverse[k]? = some ⟨List.ofFn seed,l,h,bits⟩) :
    Bound js os k seed l h bits := by
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at hit
  obtain ⟨j,hj,key⟩ := hit
  obtain ⟨_,digest,source⟩ := DenseWinners.passing plan hj
  obtain ⟨i,p,atPos,lo,hi,pass,read,word,unique⟩ :=
    DenseWinners.same_answer plan steps finish hj
  have same : j.seed.get = seed.get := by
    rw [source,key]
    exact GkrReads.seed_get seed.get
  have address : DenseCharges.chosen j = List.ofFn seed ++ [l,h] := by
    rw [DenseCharges.chosen,DenseWinners.winner,DenseDispatch.key_eq,DenseDispatch.input,key]
    change List.ofFn j.seed.get ++ [l,h] = _
    rw [same]
  have d : Statement.workSeed j.seed j.key.lo j.key.hi = Statement.workSeed seed l h := by
    simp only [Statement.workSeed,key,same]
  rw [lo,hi,d] at read
  rw [d] at digest
  rw [digest,List.getElem?_ofFn] at word
  rw [key] at lo hi
  refine ⟨j,i,p,hj,key,same,address,?_,atPos,lo,hi,pass,?_,digest,read,unique⟩
  · rw [(DenseCharges.totals plan steps finish).2.1,List.getElem?_map,hj,Option.map_some,address]
  · exact (Option.some.inj word).symm

theorem initial_words {x : Site} (valid : Valid x) (pos : 0 < x.slot.blocks) :
    x.raw.take 8 = List.ofFn x.digest := by
  have eq := congrArg Prod.fst valid.draw
  cases n : x.slot.blocks with
  | zero => omega
  | succ m =>
    rw [n,Gkr.draw] at eq
    rw [show x.raw = _ from eq]
    rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]

theorem decoder {x : Site} (valid : Valid x) (one : x.slot.blocks = 1) :
    x.raw = List.ofFn x.digest ∧ x.target.seed = x.digest ∧
    DenseWhir.field x.raw = DenseBatch.gamma x.digest := by
  have eq := valid.draw
  simp only [one,Gkr.draw,↓reduceIte,List.append_nil,Prod.mk.injEq] at eq
  exact ⟨eq.1,eq.2,by rw [eq.1]; rfl⟩

def Linked (js : List Job) (os : List Observation) (i : Nat) (d : Slot) (x : Site) : Prop :=
  Valid x ∧ x.slot = d ∧ x.source.history.length = i+1 ∧
  Bound js os (i+1) x.source.seed x.lo x.hi x.slot.bits ∧
  x.raw.take 8 = List.ofFn x.digest ∧
  (d.blocks = 1 → x.raw = List.ofFn x.digest ∧ x.target.seed = x.digest ∧
    DenseWhir.field x.raw = DenseBatch.gamma x.digest)

theorem all {xs : List Site} {l h : Word}
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (finish : DenseWorkers.done u n = true)
    (table : xs.map Site.slot = DenseGates.schedule)
    (chain : DenseGates.Chain [DenseGates.header v e l h] xs f.s.history) :
    Bound js os 0 (DenseGkr.incoming v e) l h 0 ∧
    ∀ i d, DenseGates.schedule[i]? = some d →
      ∃ x, xs[i]? = some x ∧ Linked js os i d x := by
  constructor
  · apply bind_at plan steps finish
    rw [DenseGates.history chain]
    rfl
  intro i d atPos
  have pos : 0 < d.blocks := by
    have good := DenseGates.sizes.2.2.1
    rw [List.all_eq_true] at good
    exact of_decide_eq_true (good d (List.mem_of_getElem? atPos))
  rw [← table,List.getElem?_map,Option.map_eq_some_iff] at atPos
  obtain ⟨x,hx,rfl⟩ := atPos
  obtain ⟨valid,index,work⟩ := DenseGates.position chain hx
  rw [List.length_singleton,Nat.add_comm 1 i] at index work
  exact ⟨x,hx,valid,rfl,index,bind_at plan steps finish work,
    initial_words valid pos,decoder valid⟩

theorem stream {bs : List NC4.Sparse.Byte} {r : ObservationWire.Stream}
    (check : DenseWhir.replay v e ref tape calls reads actions = some f)
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true) :
    ∃ os l h g p seed xs, ObservationWire.decode bs = some os ∧
      (expose js os concrete).records = os ∧
      DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      xs.map Site.slot = DenseGates.schedule ∧
      DenseGates.Chain [DenseGates.header v e l h] xs f.s.history ∧
      Bound js os 0 (DenseGkr.incoming v e) l h 0 ∧
      ∀ i d, DenseGates.schedule[i]? = some d →
        ∃ x, xs[i]? = some x ∧ Linked js os i d x := by
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream ok eof finish
  obtain ⟨l,h,g,p,seed,init,xs,table,chain⟩ := DenseGates.replay check
  exact ⟨os,l,h,g,p,seed,xs,decode,(DenseControl.recovery plan steps finish).1,
    init,table,chain,all plan steps finish table chain⟩

theorem batch (check : DenseWhir.replay v e ref tape calls reads actions = some f)
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (finish : DenseWorkers.done u n = true) :
    ∃ l h g p seed a b, DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      tape[9294]? = some a ∧ tape[9295]? = some b ∧
      Bound js os 1 g.layer.seed a b 11 ∧
      (os.flatMap DenseWinners.digestOf)[1]? = some (List.ofFn seed) ∧
      p.gamma = Whir.powers (DenseWhir.field (List.ofFn seed)) 32 ∧ p.s.seed = seed := by
  obtain ⟨l,h,g,p,seed,init,tail⟩ := DenseGates.start check
  obtain ⟨a,b,lo,hi,d,his⟩ := init.words
  obtain ⟨xs,_,chain⟩ := DenseGates.rounds tail
  have pos : f.s.history.reverse[1]? = some ⟨List.ofFn g.layer.seed,a,b,11⟩ := by
    rw [DenseGates.history chain,his]
    rfl
  have link := bind_at plan steps finish pos
  refine ⟨l,h,g,p,seed,a,b,init,lo,hi,link,?_,init.batch.weights,init.batch.result⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := link
  rw [d]
  exact eq

#print axioms bind_at
#print axioms initial_words
#print axioms decoder
#print axioms all
#print axioms stream
#print axioms batch

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOccurrence
