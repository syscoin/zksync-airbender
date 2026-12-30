import NativeWorkAppDenseBaseReturn

/-!
Count exposure occurrences at issue and verification, including
pending and discarded work. This count is distinct from the set of
different table coordinates used by the path probability theorem.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMeasures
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
open DenseDispatch (Oracle concrete Input Command Plan)
open DenseDriver (Controller Node Cursor Signal Choice)
open DenseRace (Scan step cfg initial policy spec)
open CPU.Bridge.Sequence.Observed (Observation)
open DenseControl (Follows)
attribute [local irreducible] DenseWhir.ordered DenseContest.search
local notation "dec6" => Host.Tower.decode

def count : Signal → Nat
  | .worker (.issue _ _) | .digest _ => 1
  | _ => 0

theorem worker {s : Cursor} {c : Input} {p : DenseWorkers.Pool} {cmd : Command} {v : Plan}
    (h : DenseDispatch.dispatch c s.sid s.tick p cmd = some v) (H : Oracle) :
    let n := DenseDriver.worker s c v
    (n.see H).length = count (n.run H).notice := by
  cases cmd with
  | poll | publish | complete =>
    all_goals
      simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at h
      first
      | obtain ⟨_,_,_,_,_,_,eq⟩ := h; cases eq
      | obtain ⟨_,_,_,_,eq⟩ := h; cases eq
      rfl
  | issue w =>
    obtain ⟨_,_,_,_,rfl⟩ := DenseDispatch.issue h
    rfl

theorem turn {s : Cursor} {cmd : Choice} {n : Node}
    (ok : DenseDriver.next s cmd = some n) (H : Oracle) :
    (n.see H).length = count (n.run H).notice := by
  unfold DenseDriver.next at ok
  split at ok <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rfl
  · obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact worker h H
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rfl
  · cases ok; rfl
  · cases ok; rfl

theorem billed (H : Oracle) (ctl : Controller) (fuel : Nat) (s : Cursor) (past : List Signal) :
    let r := DenseDriver.run H ctl fuel s past
    r.reads.length = (r.signals.map count).sum := by
  induction fuel generalizing s past with
  | zero => rfl
  | succ fuel ih =>
    rw [DenseDriver.run]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · rename_i n ok
      simp only [DenseDriver.prepend,List.length_append,List.map_cons,List.sum_cons,turn ok,ih]

variable {s : Seed} {z u : Scan} {o : Observation} {os : List Observation}

def cost (z : Scan) := z.probes+z.full

theorem single (ok : DenseRace.step s z o = some u) {k : Choice} {n : Node}
    (eq : DenseControl.erase (cfg s) o = some k) (ready : DenseDriver.next z.cursor k = some n) :
    cost u = cost z + count (n.run concrete).notice := by
  simp only [DenseRace.step,eq,ready,Bind.bind,Option.bind_some,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,c⟩ := ok
  generalize h : (n.run concrete).notice = msg at c ⊢
  cases msg with
  | worker info =>
    cases info <;> cases c <;> simp only [cost,count] <;> omega
  | _ => cases c; simp only [cost,count]; omega

theorem accumulated {ctl : Controller} {pre : List Signal}
    (ok : os.foldlM (DenseRace.step s) z = some u) (h : Follows (cfg s) ctl pre os) :
    cost u = cost z + (DenseDriver.run concrete ctl os.length z.cursor pre).reads.length := by
  induction os generalizing z pre with
  | nil =>
    cases Option.some.inj ok
    rfl
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,one,rest⟩ := ok
    obtain ⟨cmd,n,eq,ready,_,cur,_⟩ := DenseRace.advance one
    have atCmd := (h pre 0 o rfl rfl).trans eq
    have more : Follows (cfg s) ctl ((n.run concrete).notice::pre) os := by
      intro p i a len hit
      exact h p (i+1) a (by rw [len,List.length_cons]; omega) hit
    rw [ih rest more,cur,single one eq ready,List.length_cons,DenseControl.step atCmd ready]
    simp only [DenseDriver.prepend,List.length_append,turn ready,Nat.add_assoc]

theorem count_search {t : Nat}
    (ok : (.start 4 :: os).foldlM (DenseRace.step s) (DenseRace.initial t) = some u) :
    (DenseContest.search (spec s) (policy s t os) concrete).log.length = cost u := by
  have same : DenseContest.force (spec s) (policy s t os) =
      DenseControl.controls (cfg s) (.start 4::os) := by
    funext xs
    cases xs <;> rfl
  have h := accumulated ok (DenseControl.follows _ _)
  rw [DenseContest.search,same]
  exact (h.trans (Nat.zero_add _)).symm

theorem prefix_count {t : Nat}
    (ok : (.start 4 :: os).foldlM (DenseRace.step s) (DenseRace.initial t) = some u) :
    (DenseSqueeze.send s (policy s t os) concrete).log.length =
      u.probes + u.full + if (DenseRace.result u.phase).isSome then 31 else 0 := by
  obtain ⟨_,_,out,_⟩ := DenseRace.match_search ok
  rw [out]
  cases h : DenseHarvest.answer (DenseContest.search (spec s) (policy s t os) concrete).value with
  | none => rw [DenseSqueeze.no_return h]; exact count_search ok
  | some p =>
    obtain ⟨n,d⟩ := p
    rw [(DenseSqueeze.success h).2.2,count_search ok]
    rfl

#print axioms worker
#print axioms turn
#print axioms billed
#print axioms single
#print axioms accumulated
#print axioms count_search
#print axioms prefix_count

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMeasures
