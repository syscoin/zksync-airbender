import NativeWorkAppDenseBoundary

/-!
Connect the emitted first fold to the next query boundary. Derive
the commitment, worker result, read positions and outside evaluation
from the same producer. No later opening is assumed successful.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHandoff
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
open DenseDispatch (concrete)
open DenseJournal (search)
open DenseHarvest (answer)
open DenseProposal (produce blank packet)
open DenseOutside (run work)
open DenseWhir (Fold State)
open DenseGkr (Cursor)
open DenseVectors (Col)
open DenseBatch (gamma)
open DenseOpening (resume)
open DenseBoundary (post prepare read update)
attribute [local irreducible] DenseProposal.produce DenseBranches.make DenseOutside.value
attribute [local irreducible] DenseConnection.next DenseOutside.run DenseOutside.suffix
local notation "dec6" => Host.Tower.decode

def cap (t : Col) (s : Seed) := (DenseBranches.make t (gamma s) concrete).value

def task (t : Col) (s : Seed) :=
  search (work s (cap t s)) concrete

def out (t : Col) (s : Seed) (b : Seed) := DenseOutside.value t (gamma s) b

def input (t : Col) (s : State) (i : Nat) (b : Seed) :=
  prepare s (cap t s.seed) i (out t s.seed b)

def dest (t : Col) (s : State) (i : Nat) (b : Seed) :=
  update (post s (cap t s.seed) i) (Ext.toList (out t s.seed b))

variable {v : View} {e : Words} {j : Masks.Job} {a : Layer} {t : Col} {s d b : Seed}
    {i n k : Nat} {f : Fold}

theorem size (t : Col) (s : Seed) : (cap t s).length = 128 :=
  (DenseBranches.total t (gamma s) concrete).1

theorem linked (win : answer (task t f.s.seed).value = some (i,b)) :
    let start := input t f.s i b
    let last := dest t f.s i b
    let x := out t f.s.seed b
    let data := DenseOutside.suffix t (gamma f.s.seed) (cap t f.s.seed) (task t f.s.seed).value
    read start = some (cap t f.s.seed,List.ofFn b,Ext.toList x,last) ∧
      start.c.tape = data ++ f.s.c.tape ∧
      last.c = {f.s.c with pos := f.s.c.pos+136,prior := f.s.c.prior+2} :=
  DenseBoundary.complete (s := f.s) (size t f.s.seed) t (gamma f.s.seed) win

theorem query (win : answer (task t f.s.seed).value = some (i,b)) (alphas : List Elem) :
    let g := {f with s := input t f.s i b}
    DenseWhir.update DenseBoundary.base g alphas =
      DenseBoundary.remaining g alphas (cap t f.s.seed) (List.ofFn b)
        (Ext.toList (out t f.s.seed b)) (dest t f.s i b) :=
  DenseBoundary.query_boundary _ _ (linked (t := t) (f := f) win).1

theorem observations (win : answer (task t s).value = some (i,b)) :
    (DenseBranches.make t (gamma s) concrete).log.length + (task t s).log.length =
      2097136 + (i+2) := by
  rw [(DenseBranches.total t (gamma s) concrete).2]
  exact congrArg (2097136 + ·) (DenseOutside.attempts (s := s) (cap := cap t s) win).1

theorem continuing
    (batch : (produce j v e concrete).value.batch.bind answer = some (n,d))
    (fold : (produce j v e concrete).value.fold.bind answer = some (k,f.s.seed))
    (width : (produce j v e concrete).value.words.length = 9316)
    (atFold : f.s.c = {blank with pos := 9316,prior := 54})
    (win : answer (task (DenseMixing.mix j (gamma d)) f.s.seed).value = some (i,b)) :
    let t := DenseMixing.mix j (gamma d)
    let u := input t f.s i b
    let w := dest t f.s i b
    let p := produce j v e concrete
    let q := run j v e concrete
    q.value.words = p.value.words ++ u.c.tape ∧ q.value.words.length = 9452 ∧
      w.c = {blank with pos := 9452,prior := 56} ∧
      q.log.length = p.log.length + (2097136 + (i+2)) := by
  obtain ⟨_,tape,cur⟩ := linked (f := f) (t := DenseMixing.mix j (gamma d)) win
  dsimp only
  rw [DenseOutside.issued batch fold,cur,tape]
  have len := DenseOutside.width (t := DenseMixing.mix j (gamma d)) (r := gamma f.s.seed)
    (size (DenseMixing.mix j (gamma d)) f.s.seed) win
  have obs := observations win
  rw [atFold]
  simp only [blank,cap,task,List.length_append,List.append_nil,width] at *
  exact ⟨trivial,by rw [len],trivial,congrArg ((produce j v e concrete).log.length + ·) obs⟩


noncomputable section

theorem complete (jobs : Masks.Jobs) (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready a)
    (batch : answer (search ⟨a.seed,11⟩ concrete).value = some (n,d))
    (fold : answer (search (DenseProposal.work (resume v e a blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume v e a blank n d))) concrete).value =
        some (k,s))
    (win : answer (task (DenseMixing.mix (jobs 6) (gamma d)) s).value = some (i,b)) :
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let p := produce (jobs 6) v e concrete
    let q := run (jobs 6) v e concrete
    let start := resume v e a blank n d
    let g := DenseConnection.next start (packet t start) k
    let u := input t g.s i b
    let w := dest t g.s i b
    q.value.words = p.value.words ++ u.c.tape ∧ q.value.words.length = 9452 ∧
      w.c = {blank with pos := 9452,prior := 56} ∧
      q.log.length = p.log.length + (2097136 + (i+2)) ∧
      DensePaths.Bound (DenseStripes.leaf t (gamma s)) 16 (cap t s) ∧
      dec6 (out t s b) = NativeSampler.Layer.interp
        (DenseQuadratic.bindRow (dec6 ∘ t) (dec6 (gamma s))) (DenseQuadratic.powers (gamma b) 23) := by
  obtain ⟨_,width,_,success,cur⟩ := DenseConnection.emitted jobs top len ready batch fold
  let t := DenseMixing.mix (jobs 6) (gamma d)
  let start := resume v e a blank n d
  let g := DenseConnection.next start (packet t start) k
  have same : g.s.seed = s := success.2.1
  have batchSignal : (produce (jobs 6) v e concrete).value.batch.bind answer = some (n,d) := by
    rw [DenseProposal.issued ready batch]
    exact batch
  have foldSignal : (produce (jobs 6) v e concrete).value.fold.bind answer = some (k,g.s.seed) := by
    rw [DenseProposal.issued ready batch,same]
    exact fold
  have returned : answer (task t g.s.seed).value = some (i,b) := by rw [same]; exact win
  obtain ⟨tape,total,here,visits⟩ :=
    continuing (f := g) batchSignal foldSignal width cur returned
  exact ⟨tape,total,here,visits,(DenseBranches.commitment _ _).2,DenseOutside.correct _ _ _⟩

#print axioms size
#print axioms linked
#print axioms query
#print axioms observations
#print axioms continuing
#print axioms complete

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHandoff
