import NativeWorkAppDenseOrigin

/-!
From an application header and two supplied component columns through
the last product split. The ordinary table can change all downstream
coordinates, payloads, keys and the point of termination. This input
boundary still leaves the upstream construction of those columns and
the three subsequent standard layers outside the caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCausal
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseLookup (header)
open DenseOrigin (first)
open DenseStages (produce)
open DenseCascade (hashes)
open Blocks.Concrete
open scoped Classical
local notation "dec6" => Host.Tower.decode

variable (x y : Nat → Elem) (n : Nat) (v : View) (extras : Words)

def lead (v : View) : Words := v.tops ++ v.init ++ [0,0]

def body (x y : Nat → Elem) (n : Nat) (v : View) (s : Seed) : Call DenseStages.Output :=
  nextCall (DenseLookup.zero s) fun d =>
  nextCall (DenseCascade.draw d 2) fun z =>
  let ws := DenseOrigin.frame x y (n+1)
  nextCall (DenseCascade.draw (Blake.hashes.chain z.2 ws) 4) fun ch =>
  nextCall (produce x y (n+1) (first ws ch)) fun out =>
  DenseJournal.fixed (out.prepend (lead v ++ ws))

def run (x y : Nat → Elem) (n : Nat) (v : View) (extras : Words) : Call DenseStages.Output :=
  nextCall (DenseJournal.read (header v extras)) (body x y n v)

theorem after_header (e : Nat) (s : Seed) : Checked e (body x y n v s) := by
  unfold body
  apply DenseJournal.compose (DenseLookup.lookup ..)
  intro d
  apply DenseJournal.compose (DenseCascade.drawn ..)
  intro z
  apply DenseJournal.compose (DenseCascade.drawn ..)
  intro ch
  exact DenseJournal.compose (DenseStages.checked ..) (fun _ => DenseJournal.constant ..)

theorem checked {e : Nat} (room : (header v extras).length ≤ e+10) :
    Checked e (run x y n v extras) :=
  DenseJournal.compose (DenseJournal.ordinary room) (after_header x y n v e)

def introDraw (H : Oracle) (v : View) (extras ws : Words) :=
  let s := (hashes H).hash (header v extras)
  let z := DenseLookup.lookupDraw H s
  Gkr.draw (hashes H) (Blake.hashes.chain z.2 ws) 4

theorem concrete_draw (ws : Words) :
    first ws (introDraw concrete v extras ws) = DenseGkr.start v extras 0 0 ws := by
  rw [introDraw,DenseLookup.lookupDraw,DenseCascade.honest]
  rfl

theorem entered (H : Oracle) :
    let ws := DenseOrigin.frame x y (n+1)
    let r := run x y n v extras H
    let t := produce x y (n+1) (first ws (introDraw H v extras ws)) H
    r.value = t.value.prepend (lead v ++ ws) ∧ r.log.length = 7 + t.log.length := by
  let s := (hashes H).hash (header v extras)
  let d := (DenseLookup.zero s H).value
  let ws := DenseOrigin.frame x y (n+1)
  obtain ⟨a,b⟩ := DenseCascade.drawn_value d 2 H
  change (DenseCascade.draw d 2 H).value = DenseLookup.lookupDraw H s at a
  obtain ⟨c,j⟩ := DenseCascade.drawn_value
    (Blake.hashes.chain (DenseLookup.lookupDraw H s).2 ws) 4 H
  change _ = introDraw H v extras ws at c
  dsimp only [d] at a b
  have key : (DenseJournal.read (header v extras) H).value = s := rfl
  have headerLen : (DenseJournal.read (header v extras) H).log.length = 1 := rfl
  simp only [run,body,nextCall,key,show DenseOrigin.frame x y (n+1) = ws from rfl,DenseJournal.fixed,
    List.length_append,headerLen,a,b,c,j,DenseLookup.exposures,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

noncomputable section

theorem result (H : Oracle) (hlen : (lead v).length = 138) :
    let r := run x y n v extras H
    match r.value.status with
    | .ready z => DenseStages.Ready x y 0 z ∧ z.point.length = 4+(n+1) ∧
        r.log.length = 7+(n+1) ∧ r.value.sent.length = 330+DenseStages.width (n+1) 4
    | .stopped rem _ => 0 < rem ∧ r.log.length+rem = 7+(n+1) ∧
        r.value.sent.length < 330+DenseStages.width (n+1) 4 := by
  let ws := DenseOrigin.frame x y (n+1)
  let a := first ws (introDraw H v extras ws)
  obtain ⟨len,ok⟩ := DenseOrigin.initial x y n (introDraw H v extras ws)
  have cert := DenseStages.certified x y (n+1) a ok H
  have b := DenseStages.boundary x y cert
  change a.point.length = 4 at len
  rw [len] at b
  obtain ⟨val,logs⟩ := entered x y n v extras H
  dsimp only
  rw [val,logs]
  simp only [DenseStages.Output.prepend,List.length_append,hlen,DenseOrigin.width]
  dsimp only [a,ws] at b
  generalize (produce x y (n+1) (first (DenseOrigin.frame x y (n+1)) (introDraw H v extras (DenseOrigin.frame x y (n+1)))) H) = r at *
  cases he : r.value.status with
  | ready z =>
    rw [he] at b
    exact ⟨b.1,b.2.1,by omega,by omega⟩
  | stopped rem why =>
    rw [he] at b
    exact ⟨b.1,by omega,by omega⟩


theorem release (H : Oracle) (hlen : (lead v).length = 138) :
    let r := run x y 19 v extras H
    match r.value.status with
    | .ready z => DenseStages.Ready x y 0 z ∧ z.point.length = 24 ∧
        r.log.length = 27 ∧ r.value.sent.length = 7290
    | .stopped rem _ => 0 < rem ∧ r.log.length+rem = 27 ∧ r.value.sent.length < 7290 := by
  have exactSize : 330 + DenseStages.width 20 4 = 7290 := by decide +kernel
  have h := result x y 19 v extras H hlen
  rw [show 19+1 = 20 from rfl,exactSize] at h
  exact h

theorem all_tables {e : Nat} (ok : (header v extras).length = 178) (room : 168 ≤ e)
    (H : Oracle) :
    let p := run x y n v extras
    let m := (DenseExposure.seen
      (body x y n v (DenseJournal.read (header v extras) H).value H).log).card
    (DenseJournal.tables e p H).card * (2^32)^(8+m) = Fintype.card (Blocks.Table e) ∧
      (∑ a ∈ DenseJournal.paths e p, DenseJournal.weight e a) = Fintype.card (Blocks.Table e) := by
  have cert := checked (e := e) x y n v extras (by omega)
  have extra := DenseHeader.extra (body x y n v) (after_header x y n v 0)
    (header v extras) (by omega) H
  have mass := DenseJournal.mass cert H
  rw [run,extra] at mass
  exact ⟨mass,DenseJournal.conservation cert⟩

#print axioms after_header
#print axioms checked
#print axioms concrete_draw
#print axioms entered
#print axioms result
#print axioms release
#print axioms all_tables

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCausal
