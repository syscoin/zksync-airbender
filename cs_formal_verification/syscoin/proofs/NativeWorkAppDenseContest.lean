import NativeWorkAppDenseHandoff

/-!
Read a two-lane search from the generative worker driver. Only the
initial input is fixed. Later turns may depend on the public history.
A join alone, or even a successful digest without a report, cannot
produce a challenge. The call keeps the worker log on every exit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseContest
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
open DenseDispatch (Oracle concrete low high key)
open DenseDriver (Spec Report Controller Signal Choice Result run)
open DenseHarvest (answer finish)
open DenseWorkers (Pool)
open DenseJournal (Call Checked)
open DenseCascade (hashes)
local notation "dec6" => Host.Tower.decode

structure Policy where
  tick : Nat
  fuel : Nat
  decideNext : Controller

def force (c : Spec) (a : Policy) : Controller
  | [] => some (.launch c)
  | xs => a.decideNext xs

def start (a : Policy) : DenseDriver.Cursor := ⟨a.tick,4,.idle⟩

def search (c : Spec) (a : Policy) : Call Result := fun H =>
  let r := run H (force c a) (a.fuel+1) (start a) []
  ⟨r,r.reads⟩

theorem checked (m : Nat) (c : Spec) (a : Policy) : Checked m (search c a) := by
  constructor
  · intro H
    exact DenseDriver.faithful H (force c a) (a.fuel+1) (start a) []
  · intro H G h
    have eq := (DenseDriver.cylinder H G (force c a) (a.fuel+1) (start a) []).mpr h
    simp only [search,eq]
  · intro H x mem
    classical
    obtain ⟨r,h,hit⟩ := Finset.mem_biUnion.mp mem
    have len := DenseDomain.roots_only H (force c a) (a.fuel+1) (start a) [] r
      (List.mem_toFinset.mp h)
    cases r with
    | partialWord k w =>
      rw [DenseExposure.slots,Finset.mem_singleton] at hit
      subst x
      exact DenseDomain.mem_iff.mpr (Nat.le_trans (Nat.le_of_eq len) (by omega))
    | full k d =>
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hit
      exact DenseDomain.mem_iff.mpr (Nat.le_trans (Nat.le_of_eq len) (by omega))

variable {H : Oracle} {c : Spec} {a : Policy} {i : Nat} {d : Seed}
  {ctl : Controller} {seen : List Signal} {t sid fuel : Nat} {p : Pool}

def Returned (H : Oracle) (c : Spec) (i : Nat) (d : Seed) (z : Result) :=
  d = (hashes H).hash (key c i) ∧ HashRead.passes (d 0) c.bits = true ∧
    .full (key c i) (H (key c i)) ∈ z.reads

theorem terminal {r : Report}
    (ok : DenseHarvest.finish (.join r.best :: (run H ctl fuel ⟨t,sid,.verify r⟩ seen).signals) = some (i,d)) :
    Returned H r.cfg i d (run H ctl fuel ⟨t,sid,.verify r⟩ seen) := by
  cases fuel with
  | zero => contradiction
  | succ m =>
    cases turn : ctl seen with
    | none => simp [run,turn,DenseHarvest.finish] at ok
    | some cmd =>
      cases cmd <;> simp only [run,turn,DenseDriver.next,DenseDriver.prepend,
          DenseDriver.Node.run,DenseDriver.digest] at ok ⊢
      all_goals try contradiction
      split at ok
      · rename_i passed
        generalize eq : run H ctl m _ _ = rest at ok
        cases sig : rest.signals with
        | nil => rw [sig] at ok; contradiction
        | cons x xs =>
          cases x <;> cases xs <;> rw [sig] at ok <;> try contradiction
          simp only [DenseHarvest.finish,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          refine ⟨DenseHarvest.seed ..,?_,?_⟩
          · rw [DenseHarvest.seed,DenseCascade.lanes]
            exact passed
          · exact List.mem_cons_self
      · rename_i no
        cases m <;> simp [run,DenseHarvest.finish] at ok


theorem live (ok : answer (run H ctl fuel ⟨t,sid,.live c p⟩ seen) = some (i,d)) :
    Returned H c i d (run H ctl fuel ⟨t,sid,.live c p⟩ seen) := by
  induction fuel generalizing t seen p with
  | zero => contradiction
  | succ m ih =>
    cases turn : ctl seen with
    | none => simp [run,turn,answer,DenseHarvest.finish] at ok
    | some cmd =>
      cases cmd <;> simp only [run,turn,DenseDriver.next] at ok ⊢
      all_goals try contradiction
      case worker cmd =>
        cases dispatch : DenseDispatch.dispatch c sid t p cmd with
        | none => rw [dispatch] at ok; contradiction
        | some plan =>
          simp only [dispatch,Option.map_some,answer,DenseDriver.prepend,DenseDriver.worker_step,
            DenseDriver.change,DenseHarvest.finish] at ok ⊢
          obtain ⟨eq,hit,exposed⟩ := ih ok
          exact ⟨eq,hit,List.mem_append_right _ exposed⟩
      case join =>
        by_cases h : DenseDriver.close c p = true
        · simp only [guard,h,↓reduceIte,pure,Bind.bind,Option.bind_some,DenseDriver.prepend,
            DenseDriver.Node.run,DenseDriver.Node.see,List.nil_append] at ok ⊢
          exact terminal (r := DenseDriver.summary c p) ok
        · simp only [guard,h,Bind.bind] at ok
          contradiction

theorem returned (bits : c.bits ≤ 32)
    (win : answer (search c a H).value = some (i,d)) :
    Returned H c i d (search c a H).value := by
  simp only [search,start,run,force,DenseDriver.next,
    guard,bits,↓reduceIte,pure,Bind.bind,Option.bind_some,DenseDriver.prepend,DenseDriver.Node.run,
    DenseDriver.Node.see,List.nil_append,answer,DenseHarvest.finish] at win ⊢
  exact live win

theorem actual (bits : c.bits ≤ 32)
    (win : answer (search c a concrete).value = some (i,d)) :
    d = Statement.workSeed c.seed (low i) (high i) ∧ HashRead.passes (d 0) c.bits = true := by
  obtain ⟨h,p,_⟩ := returned bits win
  rw [DenseCascade.honest] at h
  exact ⟨h,p⟩

#print axioms checked
#print axioms terminal
#print axioms live
#print axioms returned
#print axioms actual

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseContest
