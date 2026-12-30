import NativeWorkAppDenseBranches

/-!
Continue the guarded producer on the original table. The first
intermediate cap is fixed before the outside point is drawn. A
search which exhausts its range leaves the cap and prior observations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOutside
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
open DenseVectors (Col)
open DenseDispatch (Oracle concrete low high)
open DenseJournal (Call Checked nextCall search)
open DenseHarvest (answer)
open DenseDriver (Result Spec)
open DenseBatch (gamma)
open DenseMobius (folded)
open NativeSampler.Layer (interp)
open scoped Classical
attribute [local irreducible] DenseBranches.make DenseMobius.folded
local notation "dec6" => Host.Tower.decode

def value (t : Col) (r : Elem) (d : Seed) :=
  Ext.horner (folded t 23 r) (gamma d)

def work (s : Seed) (cap : Words) : Spec := ⟨Blake.hashes.chain s cap,11⟩

def suffix (t : Col) (r : Elem) (cap : Words) (w : Result) : Words :=
  match answer w with
  | none => cap
  | some (n,d) => cap ++ low n :: high n :: Ext.toList (value t r d)

structure Output where
  words : Words
  prior : DenseProposal.Output
  outside : Option Result

def send (p : DenseProposal.Output) (t : Col) (s : Seed) : Call Output :=
  nextCall (DenseBranches.make t (gamma s)) fun cap =>
  nextCall (search (work s cap)) fun w =>
    DenseJournal.fixed ⟨p.words ++ suffix t (gamma s) cap w,p,some w⟩

def after (j : Masks.Job) (p : DenseProposal.Output) : Call Output :=
  match p.batch.bind answer,p.fold.bind answer with
  | some (_,d),some (_,s) => send p (DenseMixing.mix j (gamma d)) s
  | _,_ => DenseJournal.fixed ⟨p.words,p,none⟩

def run (j : Masks.Job) (v : View) (e : Words) :=
  nextCall (DenseProposal.produce j v e) (after j)

variable {v : View} {e : Words} {j : Masks.Job} {m : Nat} {p : DenseProposal.Output}
    {H : Oracle} {d s b : Seed} {n k i : Nat}

theorem checked (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10)
    (leaf : 192 ≤ m+10) : Checked m (run j v e) := by
  apply DenseJournal.compose (DenseProposal.checked j room)
  intro p
  unfold after
  split
  · unfold send
    apply DenseJournal.compose (DenseBranches.checked _ _ leaf)
    intro cap
    apply DenseJournal.compose (DenseJournal.worker ..)
    exact fun _ => DenseJournal.constant ..
  · exact DenseJournal.constant ..

theorem all_tables (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10)
    (leaf : 192 ≤ m+10) :
    let q := run j v e
    (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked j room leaf)

theorem retained (j : Masks.Job) (H : Oracle)
    (stop : p.fold.bind answer = none) :
    after j p H = ⟨⟨p.words,p,none⟩,[]⟩ := by
  unfold after
  rw [stop]
  cases p.batch.bind answer <;> rfl

theorem issued
    (batch : (DenseProposal.produce j v e H).value.batch.bind answer = some (n,d))
    (fold : (DenseProposal.produce j v e H).value.fold.bind answer = some (k,s)) :
    let q := DenseProposal.produce j v e H
    let t := DenseMixing.mix j (gamma d)
    let tree := DenseBranches.make t (gamma s) H
    let w := search (work s tree.value) H
    run j v e H =
      ⟨⟨q.value.words ++ suffix t (gamma s) tree.value w.value,q.value,some w.value⟩,
        q.log ++ (tree.log ++ w.log)⟩ := by
  simp only [run,nextCall,after,batch,fold,send,DenseJournal.fixed,List.append_nil]

variable {t : Col} {r : Elem} {cap : Words} {w : Result}

theorem stopped (len : cap.length = 128) (miss : answer w = none) :
    (suffix t r cap w).length = 128 := by rw [suffix,miss]; exact len

theorem width (len : cap.length = 128) (win : answer w = some (i,b)) :
    (suffix t r cap w).length = 136 := by
  simp [suffix,win,len,Ext.toList]

theorem attempts (win : answer (search (work s cap) H).value = some (i,b)) :
    (search (work s cap) H).log.length = i+2 ∧
    (∀ j < i, DenseSerial.passes H (work s cap) j = false) ∧
    HashRead.passes (b 0) 11 = true := by
  obtain ⟨e,_,count,_,pass⟩ := DenseHarvest.returned (show 11 ≤ 16 by decide) win
  exact ⟨count,e.missed,pass⟩

noncomputable section

theorem correct (t : Col) (r : Elem) (d : Seed) :
    dec6 (value t r d) =
      interp (DenseQuadratic.bindRow (dec6 ∘ t) (dec6 r)) (DenseQuadratic.powers (gamma d) 23) :=
  DenseMobius.outside ..

#print axioms checked
#print axioms all_tables
#print axioms retained
#print axioms issued
#print axioms stopped
#print axioms width
#print axioms attempts
#print axioms correct

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOutside
