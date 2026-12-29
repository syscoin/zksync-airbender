import NativeWorkFinalExecution
import NativeWorkFinalizeRead

/-! A successful launch, including actual losing-worker checks, final
digest, padded host draw, reduced challenge words and retained state. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
open Blocks.Concrete Blocks.WorkView FinalizeRead
open NC4.Sidecar (Words)
open NC4.Sparse (Byte)
open RetainedEpilogue.Unified
open HashRead (Block)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space
variable {J K : Type} (c : Config J) {base : Scenario J K}
  {l : ProbePacket.Launch} {width : Nat} {ns : List Nat} {ps : List ProbePacket.Packet}
  {bs verify : List Byte} {xs : List Input} {winner : UInt64} {r : FinalizeRead.Row}
  {padded reduced : Words} {last : Block}

def finish (l : ProbePacket.Launch) (ns : List Nat) (ps : List ProbePacket.Packet)
    (bs : List Byte) (xs : List Input) (n : UInt64) (vr : List Byte)
    (draw reduced : Words) (last : Block) : Option FinalizeRead.Row := do
  if accepts c l ns ps bs xs n.toNat then
    let r ← finalize l ns n vr
    if checkDraw l r draw reduced last then some r else none
  else none

theorem recorded (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (ok : finish c l ns ps bs xs winner verify padded reduced last = some r) :
    let t := Events.job c (scheduler xs) base
    let k := c.header.key winner.toNat
    let u := (k,(r.project l).view) :: (k,Visible.word (r.output 0).toNat) :: feed c [] xs
    complete t u ∧ u = fixed t ∧ verify = r.bytes ∧
      ∃ a, r.sample? l = some a ∧ padded = a.padded ∧ reduced = a.reduced ∧ last = a.last := by
  unfold finish at ok
  split at ok
  · rename_i gate
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨row,final,ok⟩ := ok
    split at ok
    · rename_i draw
      cases Option.some.inj ok
      have checked : ProbePacket.Checked l ns ps := by
        have pieces := gate
        simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at pieces
        have val := pieces.1.1.2
        rw [pieces.1.2] at val
        exact (ProbePacket.audit_iff l ns ps).mp val
      obtain ⟨bytes,_,_,_,_,win⟩ := (finalize_iff checked _ _ _).mp final
      have passed := win.agreement.2.2.2
      have bound := win.issued.below_limit
      rw [win.nonce] at bound
      rw [← win.checked.nonce] at gate bound
      have digest := win.checked.verify
      rw [Row.verify,passed] at digest
      have kind := win.checked.projection.2.1
      rw [ite_eq_left passed] at kind
      have done := checked_final c (a := r.args l) binding slot seed cores
        gate bound rfl ((ReadCheck.args_iff _).mpr win.checked.args)
        ((ReadCheck.reading_iff _ _).mpr digest)
        ((ReadCheck.reading_iff _ _).mpr win.checked.projection.1) kind
      dsimp only [Row.args] at done
      rw [win.checked.nonce] at done
      exact ⟨done.1,done.2,bytes,(checkDraw_iff _ _ _ _ _).mp draw⟩
    contradiction
  contradiction

#print axioms recorded
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
