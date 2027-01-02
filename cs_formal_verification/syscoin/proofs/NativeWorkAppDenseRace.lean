import NativeWorkAppDenseContest
import NativeWorkAppDenseControl

/-!
Replay the actual two-lane command sequence from its global ticket
offset. Keep the live cursor and parse the final three notices online,
without storing millions of raw words. Erased controls specify only
the schedule. Each private answer is computed again before comparison.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRace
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
open DenseDriver (Choice Cursor Signal Report Controller Result run)
open DenseDispatch (concrete)
open DenseContest (Policy)
open CPU.Bridge.Sequence.Observed (Observation)
open DenseControl (erase Follows controls)
open DenseHarvest (answer)
local notation "dec6" => Host.Tower.decode

def spec (s : Seed) : DenseDriver.Spec := ⟨s,21⟩

def cfg (s : Seed) := List.replicate 5 (spec s)

inductive Phase where
  | busy
  | joined (n : Nat)
  | digest (n : Nat) (ws : Words)
  | done (n : Nat) (ws : Words) (r : Report)
  | invalid

def notice : Phase → Signal → Phase
  | .busy,.launch _ | .busy,.worker _ => .busy
  | .busy,.join n => .joined n
  | .joined n,.digest ws => .digest n ws
  | .digest n ws,.report r => .done n ws r
  | _,_ => .invalid

def result : Phase → Option (Nat × Seed)
  | .done n ws _ => some (n,⟨ws.toArray⟩)
  | _ => none

structure Scan where
  cursor : Cursor
  phase : Phase := .busy
  probes : Nat := 0
  hits : Nat := 0
  full : Nat := 0

def initial (t : Nat) : Scan := ⟨⟨t,4,.idle⟩,.busy,0,0,0⟩

def step (s : Seed) (z : Scan) (o : Observation) : Option Scan := do
  let k ← erase (cfg s) o
  let n ← DenseDriver.next z.cursor k
  let f := n.run concrete
  guard (f.recorded == o)
  let u := {z with cursor := f.state,phase := notice z.phase f.notice}
  match f.notice with
  | .worker (.issue _ _) => return {u with probes := z.probes+1}
  | .worker (.complete _ _ passed) => return {u with hits := z.hits+passed.toNat}
  | .digest _ => return {u with full := z.full+1}
  | _ => return u

theorem invalid (xs : List Signal) :
    xs.foldl notice .invalid = .invalid := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> exact ih

theorem suffix (i : Nat) (ws : Words) (r : Report) (xs : List Signal) :
    result (xs.foldl notice (.done i ws r)) =
      if xs.isEmpty then some (i,⟨ws.toArray⟩) else none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x <;> exact congrArg result (invalid xs)

theorem reports (xs : List Signal) :
    result (xs.foldl notice .busy) = DenseHarvest.finish xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | launch | worker => exact ih
    | digest | report => exact congrArg result (invalid xs)
    | join i =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases y <;> try exact congrArg result (invalid ys)
        rename_i ws
        cases ys with
        | nil => rfl
        | cons z zs =>
          cases z <;> try exact congrArg result (invalid zs)
          rename_i r
          cases zs with
          | nil => rfl
          | cons a as => exact suffix i ws r (a::as)


variable {s : Seed} {z u : Scan} {o : Observation} {os : List Observation}

theorem advance (ok : step s z o = some u) :
    ∃ k n, erase (cfg s) o = some k ∧ DenseDriver.next z.cursor k = some n ∧
      (n.run concrete).recorded = o ∧ u.cursor = (n.run concrete).state ∧
      u.phase = notice z.phase (n.run concrete).notice := by
  simp only [step,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨k,a,n,b,_,pass,c⟩ := ok
  refine ⟨k,n,a,b,?_,?_⟩
  · simpa [guard,ite_eq_right_iff] using (show (n.run concrete).recorded == o from by
      by_contra h
      simp [guard,h] at pass)
  · split at c <;> cases c <;> exact ⟨rfl,rfl⟩

theorem follows {ctl : Controller} {pre : List Signal}
    (ok : os.foldlM (step s) z = some u) (h : Follows (cfg s) ctl pre os) :
    let r := run concrete ctl os.length z.cursor pre
    r.records = os ∧ u.cursor = r.state ∧ u.phase = r.signals.foldl notice z.phase := by
  induction os generalizing z pre with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,one,rest⟩ := ok
    obtain ⟨cmd,n,eq,ready,recorded,cur,term⟩ := advance one
    have atCmd := (h pre 0 o rfl rfl).trans eq
    have more : Follows (cfg s) ctl ((n.run concrete).notice::pre) os := by
      intro p i a len hit
      exact h p (i+1) a (by rw [len,List.length_cons]; omega) hit
    obtain ⟨seq,fin,notices⟩ := ih rest more
    rw [cur] at seq fin notices
    simp only [List.length_cons,DenseControl.step atCmd ready,DenseDriver.prepend,recorded,seq,
      fin,List.foldl_cons,notices,term,and_self]

def policy (s : Seed) (t : Nat) (os : List Observation) : Policy :=
  ⟨t,os.length,controls (cfg s) (.start 4 :: os)⟩

theorem match_search {t : Nat}
    (ok : (.start 4 :: os).foldlM (step s) (initial t) = some u) :
    let q := DenseContest.search (spec s) (policy s t os) concrete
    q.value.records = .start 4 :: os ∧ u.cursor = q.value.state ∧
      result u.phase = answer q.value ∧ q.log = q.value.reads := by
  have same : DenseContest.force (spec s) (policy s t os) =
      controls (cfg s) (.start 4::os) := by
    funext xs
    cases xs <;> rfl
  obtain ⟨seq,cur,term⟩ := follows ok (DenseControl.follows _ _)
  simp only [DenseContest.search,same]
  exact ⟨seq,cur,by rw [term]; exact reports _,trivial⟩

#print axioms invalid
#print axioms suffix
#print axioms reports
#print axioms advance
#print axioms follows
#print axioms match_search

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRace
