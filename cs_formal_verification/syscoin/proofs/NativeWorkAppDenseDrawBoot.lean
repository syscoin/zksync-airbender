import NativeWorkAppDenseDrawPolicy
import NativeWorkAppDenseLookup

/-!
Start from the empty public caller. The zero-bit lookup succeeds on
the first issued ticket for every table. Its six worker steps supply
the digest which drives the following regular block.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawBoot
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDispatch (Oracle)
open DenseDriver (Controller Choice Signal Node Spec)
open DenseMix (Frame Policy Instruction)
open DenseDrawPolicy (policy signals replies trigger)
open DenseJournal (Entry nextCall)
open DenseLookup (initial root)
variable {m : Nat} {q : Policy m} {f : Frame} {a : Choice} {node : Node}
attribute [local irreducible] DenseMix.run DenseCascade.program DenseAbsorbs.plan

def controller (seed : Seed) (later : Controller) (ss : List Signal) : Option Choice :=
  match ss.length with
  | 0 => some (.launch (initial seed))
  | 1 => some (.worker (.issue 0))
  | 2 => some (.worker (.complete 1))
  | 3 => some .join
  | 4 => some .digest
  | 5 => some .report
  | _ => later ss

def continueWith (H : Oracle) (f : Frame) (x : Node) : Frame :=
  let y := x.run H
  ⟨y.state, DenseMix.publicSignal y.notice :: f.history,
    f.records ++ [y.recorded],f.other,true⟩

theorem step (H : Oracle) (n : Nat)
    (go : DenseMix.proceed f = true)
    (cmd : q f.history = .worker a)
    (h : DenseDriver.next f.cursor a = some node) :
    DenseMix.run q (n+1) f H =
      let y := DenseMix.run q n (continueWith H f node) H
      ⟨y.value,node.see H ++ y.log⟩ := by
  have once := DenseSerial.step H (ctl := fun _ => some a) (pre := []) (cmd := a) rfl h 0
  rw [DenseMix.run,ite_eq_left go,cmd]
  simp only [DenseMix.advance,nextCall,
    DenseSegment.step,once,DenseJournal.fixed,List.append_nil]
  simp only [DenseDriver.prepend,DenseDriver.run,List.append_nil]
  rfl

theorem pass (w : Word) : HashRead.passes w 0 = true := by
  have lt : w.toNat < 2^32 := w.isLt
  change decide (w.toNat ≤ (2^32-1 : Nat) >>> 0) = true
  exact decide_eq_true (show w.toNat ≤ 2^32-1 by omega)


def report (s : Seed) := DenseDriver.summary (initial s) (DenseSerial.winner 0)

def after (s : Seed) (H : Oracle) : Frame :=
  let w := H (root s) 0
  let d := List.ofFn (H (root s))
  ⟨⟨6,1,.idle⟩,
   [.worker (.report (report s)),.worker (.digest d),.worker (.join 0),
    .worker (.worker (.complete 1 0 true)),.worker (.worker (.issue 0 0)),.worker (.launch (initial s))],
   [.start 0,.work (.probe 0 (DenseSerial.packet (initial s) 0 w)),.work (.complete 1),
    .event 0,.digest 0 d,.event 1],[],true⟩

def lookupLog (s : Seed) (H : Oracle) : DensePrior.Log :=
  [.partialWord (root s) (H (root s) 0),.full (root s) (H (root s))]

theorem deliver (s : Seed) (w : Word) :
    DenseDriver.next ⟨2,0,.live (initial s) (DenseSerial.pending (initial s) 0 1 w)⟩
      (.worker (.complete 1)) =
    some (DenseSerial.finish (initial s) 0 1 w true (DenseSerial.winner 0)) := by
  rw [DenseSerial.deliver (by change 0 ≤ 16; decide : (initial s).bits ≤ 16) (by decide) 0 1 w]
  simp only [initial,pass,↓reduceIte]

theorem digest (s : Seed) (h : Fin 8 → Word) :
    DenseDriver.digest ⟨4,0,.verify (report s)⟩ (report s) h =
      ⟨⟨5,0,.publish (report s) (List.ofFn h)⟩,.digest (List.ofFn h),.digest 0 (List.ofFn h)⟩ := by
  have bits : (report s).cfg.bits = 0 := rfl
  simp only [DenseDriver.digest,bits,pass,↓reduceIte]

theorem boot (m n : Nat) (s : Seed) (tape : Words) (later : Controller) (H : Oracle) :
    let p := policy m tape (controller s later)
    DenseMix.run p (n+6) DenseMix.boot H =
      let y := DenseMix.run p n (after s H) H
      ⟨y.value,lookupLog s H ++ y.log⟩ := by
  intro p
  have bits : (initial s).bits ≤ 16 := by change 0 ≤ 16; decide
  have ok : 0 < NativeWorkSchedule.limit := by decide
  rw [step H (n+5) (a := .launch (initial s)) rfl rfl (DenseSerial.launch bits 0 0)]
  dsimp only
  rw [step H (n+4) (a := .worker (.issue 0)) rfl rfl (DenseSerial.reserve bits ok 0 1)]
  dsimp only
  rw [step H (n+3) (a := .worker (.complete 1)) rfl rfl (deliver s (H (root s) 0))]
  dsimp only
  rw [step H (n+2) (a := .join) rfl rfl (DenseSerial.join ok (initial s) 0 3)]
  dsimp only
  have v : DenseDriver.next ⟨4,0,.verify (report s)⟩ .digest =
      some (.verify (root s) (DenseDriver.digest ⟨4,0,.verify (report s)⟩ (report s))) := rfl
  rw [step H (n+1) (a := .digest) rfl rfl v]
  dsimp only
  have pub : DenseDriver.next ⟨5,0,.publish (report s) (List.ofFn (H (root s)))⟩ .report =
      some (.skip ⟨⟨6,1,.idle⟩,.report (report s),.event 1⟩) := rfl
  simp only [continueWith,Node.run,digest]
  rw [step H n (a := .report) rfl rfl pub]
  rfl


def caller (m : Nat) (s : Seed) (tape : Words) (later : Controller) :=
  policy m tape (controller s later)

def keys (s : Seed) (tape : Words) (H : Oracle) :=
  DenseDrawTree.evalTree H (DenseDrawTree.beginDraws tape (List.ofFn (H (root s))))

theorem thirty (m : Nat) (s : Seed) (tape : Words) (later : Controller) (H : Oracle) :
    let p := caller m s tape later
    let y := DenseMix.run p 30 DenseMix.boot H
    y.log = lookupLog s H ++ DenseDrawPolicy.ledger H (keys s tape H) ∧
    y.value.cursor = ⟨6,1,.idle⟩ ∧
    y.value.records = (after s H).records ∧ y.value.live = true ∧
    replies y.value.history = DenseDrawTree.answers H (keys s tape H) ∧
    p y.value.history = DenseDrawPolicy.fallback m later (signals (after s H).history) := by
  intro p y
  have run := DenseDrawPolicy.execute m (controller s later) H tape (f := after s H)
    (first := List.ofFn (H (root s))) rfl rfl rfl List.length_ofFn
  obtain ⟨log,cursor,record,live,ds,act⟩ := run
  dsimp only [y,p,caller]
  rw [boot m 24]
  exact ⟨congrArg (lookupLog s H ++ ·) log,cursor,record,live,ds,act⟩

theorem header (m : Nat) (v : View) (e tape : Words) (later : Controller) (H : Oracle) :
    let s := DenseGkr.incoming v e
    let y := DenseMix.run (caller m s tape later) 30 DenseMix.boot H
    y.log = lookupLog s H ++
      DenseDrawPolicy.ledger H (DenseDrawPlan.stage (DenseGates.header v e 0 0) tape H) ∧
    y.log.length = 26 ∧ y.value.cursor.tick = 6 ∧ y.value.cursor.sid = 1 := by
  intro s y
  obtain ⟨log,cur,_⟩ := thirty m s tape later H
  have eq : keys s tape H = DenseDrawPlan.stage (DenseGates.header v e 0 0) tape H :=
    DenseDrawTree.stage tape (DenseGates.header v e 0 0) H
  rw [eq] at log
  refine ⟨log,?_,congrArg DenseDriver.Cursor.tick cur,congrArg DenseDriver.Cursor.sid cur⟩
  change (DenseMix.run _ _ _ _).log.length = _
  rw [log,List.length_append,DenseDrawPolicy.ledger,List.length_map,(DenseDrawPlan.start ..).1]
  rfl

#print axioms step
#print axioms pass
#print axioms deliver
#print axioms digest
#print axioms boot
#print axioms thirty
#print axioms header

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawBoot
