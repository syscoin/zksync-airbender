import NativeWorkWhirPositions

/-!
Cut the newest-first trace at a chronological occurrence. Membership
is checked only within the supplied clean prefix. Duplicates are not
discarded and no information from the remaining trace is read.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal.Openings

open scoped Classical
open Blocks

variable {J : Type}

private theorem keep_prefix {α : Type} (p : α → Bool)
    (xs ys : List α) (ok : ∀ e ∈ xs, p e = true) :
    (xs ++ ys).takeWhile p = xs ++ ys.takeWhile p := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have head := ok e List.mem_cons_self
    have tail := ih (fun x hx =>
      ok x (List.mem_cons_of_mem _ hx))
    rw [List.cons_append, List.takeWhile_cons,
      ite_eq_left head, tail, List.cons_append]

theorem earlier_chronological
    {slt : Packing.Slots J}
    {log chron newer : Blocks.Log J}
    (cut : log = newer ++ chron.reverse)
    (clean : ∀ e ∈ chron, unreserved slt e.1) :
    (earlier slt log).reverse =
      chron ++ newer.reverse.takeWhile
        (fun e => decide (unreserved slt e.1)) := by
  rw [earlier, List.reverse_reverse, cut,
    List.reverse_append, List.reverse_reverse]
  exact keep_prefix _ _ _
    (fun e he => decide_eq_true (clean e he))

theorem prequery_keys {slt : Packing.Slots J}
    (R : Projection slt)
    {log chron newer : Blocks.Log J}
    (cut : log = newer ++ chron.reverse)
    (clean : ∀ e ∈ chron, unreserved slt e.1)
    (occurs : ∀ j ∈ available slt R.pool,
      ∃ i : Nat, ∃ e,
        chron[i]? = some e ∧ e.1 = j) :
    ∀ j ∈ available slt R.pool,
      j ∈ (earlier slt log).map Prod.fst := by
  intro j hj
  obtain ⟨i,e,atI,eq⟩ := occurs j hj
  refine List.mem_map.mpr ⟨e, List.mem_reverse.mp ?_, eq⟩
  rw [earlier_chronological cut clean]
  exact List.mem_append_left _ (List.mem_of_getElem? atI)


theorem boundary {slt : Packing.Slots J} {log chron rest : Blocks.Log J}
    {item : J × FreshTrials.Reply NativeMemoryTrials.Draw}
    (cut : log = rest ++ item :: chron.reverse)
    (clean : ∀ e ∈ chron, unreserved slt e.1)
    (stop : ¬ unreserved slt item.1) :
    earlier slt log = chron.reverse := by
  have eq : log = (rest ++ [item]) ++ chron.reverse := by rw [cut,List.append_assoc]; rfl
  have before := earlier_chronological eq clean
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.takeWhile_cons,decide_eq_true_eq,ite_eq_right stop,List.append_nil] at before
  exact List.reverse_inj.mp (by rw [List.reverse_reverse]; exact before)

#print axioms earlier_chronological
#print axioms prequery_keys
#print axioms boundary
end Ledger.NativeAdaptiveOracle.WhirLocal.Openings

namespace Ledger.NativeAdaptiveOracle.WhirLocal.Merkle
open Blocks Blocks.Concrete NativeSampler Openings RetainedEpilogue.Unified
open WorkStops.CPU
open Blocks.Concrete.Composition (VectorTable)
open scoped Classical

theorem observed_at_cut {J K : Type} {slt : Packing.Slots J}
    {game : Scenario J K} {f : VectorTable J} {R : Projection slt}
    {x : TerminalChecks.Result} {q : Request} {a : Segment} {rs : ByteArray} {z : Report}
    {chron newer : Blocks.Log J}
    (h : Complete x q a rs z)
    (cut : Bridge.trace game f = newer ++ chron.reverse)
    (clean : ∀ e ∈ chron, unreserved slt e.1)
    (occurs : ∀ j ∈ available slt R.pool, ∃ i : Nat, ∃ e,
      chron[i]? = some e ∧ e.1 = j)
    (decoded : (R.extract (fun j => f j.val)).read =
      (window x.cert.report.tr.retained 271 a.width).read)
    (D : Selection) :
    (R.support D).Observed (Bridge.trace game f) (D.frame a) :=
  prequery_observed h (prequery_keys R cut clean occurs) decoded D

#print axioms observed_at_cut
end Ledger.NativeAdaptiveOracle.WhirLocal.Merkle
end
