import NativeWorkAppDenseOpening

/-!
The first fold is the continuation of a successful batch, including
all its rejected probes. Keep the pre-nonce message when the second
search exhausts. Neither a proof tape nor verifier outputs are inputs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseProposal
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
open DenseDispatch (Oracle concrete low high)
open DenseDriver (Spec Result)
open DenseWhir (Fold)
open DenseGkr (Cursor)
open DenseJournal (Call Checked nextCall search)
open DenseHarvest (answer)
open DenseOpening (resume)
open DenseBatch (gamma)
open DenseVectors (Col)
open DensePassage (Return Physical)
open DenseStandard (Context)
open scoped Classical
local notation "dec6" => Host.Tower.decode

def blank : Cursor := ⟨0,[],[],0,[],[]⟩

def packet (t : Col) (f : Fold) :=
  DenseParabola.message t f (f.z.headD Ext.zero) f.z.tail

def work (f : Fold) (xs : Words) : Spec := ⟨Blake.hashes.chain f.s.seed xs,7⟩

def appendNonce (xs : Words) (n : Nat) := xs ++ [low n,high n]

def sent (prefixWords xs : Words) (n : Nat) (r : Result) :=
  let pre := appendNonce prefixWords n ++ xs
  match answer r with
  | none => pre
  | some (k,_) => appendNonce pre k

structure Output where
  words : Words
  batch : Option Result
  fold : Option Result

def issue (prefixWords : Words) (r : Result) (n : Nat) (f : Fold) (t : Col) : Call Output :=
  let xs := packet t f
  nextCall (search (work f xs)) fun u => DenseJournal.fixed ⟨sent prefixWords xs n u,some r,some u⟩

def proceed (j : Masks.Job) (v : View) (e : Words)
    (y : Return × Option Result) : Call Output :=
  let halt : Call Output := DenseJournal.fixed ⟨y.1.sent,y.2,none⟩
  match y.1.status,y.2 with
  | .ready a,some r =>
    match answer r with
    | some (n,d) => issue y.1.sent r n (resume v e a blank n d) (DenseMixing.mix j (gamma d))
    | none => halt
  | _,_ => halt

def produce (j : Masks.Job) (v : View) (e : Words) :=
  nextCall (DenseLaunch.launch j v e) (proceed j v e)

variable {v : View} {e : Words} {m : Nat}

theorem checked (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10) :
    Checked m (produce j v e) := by
  apply DenseJournal.compose (DenseLaunch.checked _ _ _ room)
  intro y
  unfold proceed
  split
  · split
    · dsimp only [issue]
      apply DenseJournal.compose (DenseJournal.worker ..)
      intro u
      exact DenseJournal.constant ..
    · exact DenseJournal.constant ..
  · exact DenseJournal.constant ..

theorem all_tables (j : Masks.Job) (room : (DenseLookup.header v e).length ≤ m+10) :
    let p := produce j v e
    (∑ path ∈ DenseJournal.paths m p, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked j room)

variable {j : Masks.Job} {a : Layer} {H : Oracle} {n k : Nat} {d b : Seed}
    {f : Fold} {t : Col} {z : Elem} {zs : List Elem}

theorem width (t : Col) (f : Fold) : (packet t f).length = 18 :=
  DenseParabola.size ..

theorem stopped (x : Nat) (why : DenseCubic.Halt)
    (h : (DenseLaunch.gkr j v e H).value.status = .stopped x why) :
    let p := DenseLaunch.gkr j v e H
    produce j v e H = ⟨⟨p.value.sent,none,none⟩,p.log⟩ := by
  simp only [produce,nextCall,DenseLaunch.stopped j v e H x why h,proceed,h,DenseJournal.fixed,List.append_nil]

theorem exhausted (h : (DenseLaunch.gkr j v e H).value.status = .ready a)
    (noWin : answer (search ⟨a.seed,11⟩ H).value = none) :
    let p := DenseLaunch.gkr j v e H
    let w := search ⟨a.seed,11⟩ H
    produce j v e H = ⟨⟨p.value.sent,some w.value,none⟩,p.log ++ w.log⟩ := by
  simp only [produce,nextCall,DenseLaunch.issued j v e H a h,proceed,h,noWin,DenseJournal.fixed,List.append_nil]

theorem issued (h : (DenseLaunch.gkr j v e H).value.status = .ready a)
    (win : answer (search ⟨a.seed,11⟩ H).value = some (n,d)) :
    let p := DenseLaunch.gkr j v e H
    let w := search ⟨a.seed,11⟩ H
    let u := resume v e a blank n d
    let xs := packet (DenseMixing.mix j (gamma d)) u
    let r := search (work u xs) H
    produce j v e H =
      ⟨⟨sent p.value.sent xs n r.value,some w.value,some r.value⟩,(p.log ++ w.log) ++ r.log⟩ := by
  simp only [produce,nextCall,DenseLaunch.issued j v e H a h,proceed,h,win,issue,DenseJournal.fixed,
    List.append_nil]

theorem size (xs ps : Words) (l : ps.length = 9294) (h : xs.length = 18) (r : Result)
    (n : Nat) : (sent ps xs n r).length = if (answer r).isSome then 9316 else 9314 := by
  unfold sent
  split <;> simp [appendNonce, *]

#print axioms checked
#print axioms all_tables
#print axioms width
#print axioms stopped
#print axioms exhausted
#print axioms issued
#print axioms size

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseProposal
