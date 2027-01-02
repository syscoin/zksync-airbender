import NativeWorkAppDenseCascade

/-!
The standalone lookup uses a zero-bit gate. Its autonomous serial job
always chooses zero. Matching that job to a fixed proof tape is an
extra condition beyond the verifier's gate. Keep the probe and the
winning digest even on a tape mismatch. No part of the batching nonce
is an input to the next search.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLookup
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits)
open DenseExposure (seen Same)
open DenseDomain (domain oracle)
open scoped Classical
open DenseJournal (Call Entry nextCall Checked)
open DenseDriver (Spec Result)
open DenseCascade (hashes)
open NativeWorkSchedule (limit)
open DenseSerial (EndAt)
attribute [local irreducible] Blake.hashes Statement.hash
variable {e : Nat}

def initial (s : Seed) : Spec := ⟨s,0⟩

def root (s : Seed) := DenseDispatch.key (initial s) 0

theorem always (H : Oracle) (s : Seed) : EndAt H (initial s) 0 := by
  refine ⟨Nat.zero_le _,fun _ h => False.elim (by omega),?_⟩
  intro _
  let w := H (root s) 0
  have lt : w.toNat < 2^32 := w.isLt
  change decide (w.toNat ≤ (2^32-1 : Nat) >>> 0) = true
  exact decide_eq_true (show w.toNat ≤ 2^32-1 by omega)

theorem serial (c : Spec) (bits : c.bits ≤ 16) (H : Oracle) {n : Nat}
    (stop : EndAt H c n) :
    DenseJournal.search c H =
      let z := DenseSerial.Run.expected H c 0 0 n
      ⟨z,z.reads⟩ := by
  have h := DenseSerial.Run.search bits stop (DenseSerial.Run.sufficient stop.bounded) 0 0
  unfold DenseJournal.search DenseDriver.drive DenseDriver.boot
  rw [h]

def zero (s : Seed) : Call Seed := fun H =>
  ⟨(hashes H).hash (root s),(DenseJournal.search (initial s) H).log⟩

theorem exposures (H : Oracle) (s : Seed) :
    (zero s H).log = [.partialWord (root s) (H (root s) 0),.full (root s) (H (root s))] := by
  simp only [zero,serial _ (by simp [initial] : (initial s).bits ≤ 16) H (always H s),
    DenseSerial.Run.expected,DenseSerial.Run.prefixOf,DenseSerial.Run.ending,
    ite_eq_left (by decide : 0 < limit),DenseSerial.Run.addPair,DenseSerial.Run.success,root]

theorem lookup (e : Nat) (s : Seed) : Checked e (zero s) := by
  have job := DenseJournal.worker e (initial s)
  refine ⟨job.fits,?_,job.bound⟩
  intro H G fit
  have eq := job.replay H G fit
  rw [exposures] at fit
  have keys : G (root s) = H (root s) := fit (.full (root s) (H (root s))) (by simp)
  simp only [zero,eq,hashes,DenseJournal.read,keys]

inductive Outcome where
  | missing
  | mismatch
  | shortBody
  | launched (raw : Words) (gkr : DenseAbsorbs.Step) (job : Result)

def batch (g : DenseAbsorbs.Step) : Spec := ⟨g.result.seed,11⟩

def body (tape : Words) (d : Seed) : Call Outcome :=
  nextCall (DenseCascade.draw d 2) fun z =>
  nextCall (DenseCascade.program ⟨z.2,(tape.take 9294).drop 138,3⟩ DenseAbsorbs.plan) fun g =>
  nextCall (DenseJournal.search (batch g)) fun r => DenseJournal.fixed (.launched z.1 g r)

def guardTape (tape : Words) (d : Seed) : Call Outcome :=
  if tape.length < 138 then DenseJournal.fixed .missing
  else if tape[136]? = some 0 ∧ tape[137]? = some 0 then
    if tape.length < 9294 then DenseJournal.fixed .shortBody else body tape d
  else DenseJournal.fixed .mismatch

def couple (s : Seed) (tape : Words) : Call Outcome :=
  nextCall (zero s) (guardTape tape)

def header (v : View) (extras : Words) := v.tops ++ extras ++ v.init

def fromHeader (v : View) (extras tape : Words) : Call Outcome :=
  nextCall (DenseJournal.read (header v extras)) fun s => couple s tape

theorem whole (e : Nat) (tape : Words) (d : Seed) : Checked e (body tape d) := by
  unfold body
  apply DenseJournal.compose (DenseCascade.drawn ..)
  intro
  apply DenseJournal.compose (DenseCascade.checked ..)
  intro
  apply DenseJournal.compose (DenseJournal.worker ..)
  intro
  exact DenseJournal.constant ..

theorem paired (e : Nat) (s : Seed) (tape : Words) : Checked e (couple s tape) := by
  apply DenseJournal.compose (lookup ..)
  intro d
  unfold guardTape
  split
  · exact DenseJournal.constant ..
  split
  · split
    · exact DenseJournal.constant ..
    · exact whole ..
  · exact DenseJournal.constant ..

theorem with_header (v : View) (extras tape : Words) (len : (header v extras).length ≤ e+10) :
    Checked e (fromHeader v extras tape) := by
  unfold fromHeader
  exact DenseJournal.compose (DenseJournal.ordinary len) (fun _ => paired ..)

theorem stopped (s : Seed) (tape : Words) (H : Oracle) (h : tape.length < 138 ∨
    ¬ (tape[136]? = some 0 ∧ tape[137]? = some 0) ∨ tape.length < 9294) :
    (couple s tape H).log = (zero s H).log ∧
    (couple s tape H).value =
      if tape.length < 138 then .missing
      else if tape[136]? = some 0 ∧ tape[137]? = some 0 then .shortBody else .mismatch := by
  simp only [couple,nextCall,guardTape]
  split_ifs <;> simp [DenseJournal.fixed]
  grind


def lookupDraw (H : Oracle) (s : Seed) :=
  Gkr.draw (hashes H) ((hashes H).hash (root s)) 2

def front (H : Oracle) (s : Seed) (tape : Words) :=
  DenseAbsorbs.run (hashes H) ⟨(lookupDraw H s).2,(tape.take 9294).drop 138,3⟩ DenseAbsorbs.plan

theorem entered (s : Seed) (tape : Words) (H : Oracle) (len : 9294 ≤ tape.length)
    (lo : tape[136]? = some 0) (hi : tape[137]? = some 0) :
    let g := front H s tape
    let second := DenseJournal.search (batch g) H
    (couple s tape H).value = .launched (lookupDraw H s).1 g second.value ∧
    (couple s tape H).log.length = 26 + second.log.length := by
  let d := (hashes H).hash (root s)
  have eq : (zero s H).value = d := rfl
  obtain ⟨a,b⟩ := DenseCascade.drawn_value d 2 H
  obtain ⟨u,w,_⟩ := DenseCascade.transcript
    ⟨(Gkr.draw (hashes H) d 2).2,(tape.take 9294).drop 138,3⟩ H
  change (DenseCascade.program ⟨(lookupDraw H s).2,(tape.take 9294).drop 138,3⟩ DenseAbsorbs.plan H).value = front H s tape at u
  change (DenseCascade.program ⟨(lookupDraw H s).2,(tape.take 9294).drop 138,3⟩ DenseAbsorbs.plan H).log.length = 23 at w
  change (DenseCascade.draw d 2 H).value = lookupDraw H s at a
  simp only [couple,nextCall,guardTape,ite_eq_right (by omega : ¬ tape.length < 138),
    ite_eq_left (And.intro lo hi),ite_eq_right (Nat.not_lt.mpr len),body,eq,
    DenseJournal.fixed,List.append_nil,a,u,List.length_append,b,w,exposures,List.length_cons,
    List.length_nil]
  exact ⟨trivial,by omega⟩

theorem concrete_front (v : View) (extras tape : Words) :
    front concrete (DenseGkr.incoming v extras) tape =
      DenseAbsorbs.prefixRun v extras (tape.take 9294) 0 0 := by
  rw [front,lookupDraw,DenseCascade.honest]
  rfl


theorem one (k : Words) (q : Seed → Call Outcome) (H : Oracle) :
    let s := (hashes H).hash k
    (nextCall (DenseJournal.read k) q H).value = (q s H).value ∧
    (nextCall (DenseJournal.read k) q H).log.length = (q s H).log.length + 1 := by
  simp [nextCall,hashes,DenseJournal.read]

theorem initial_step (v : View) (extras tape : Words) (H : Oracle) :
    let s := (hashes H).hash (header v extras)
    (fromHeader v extras tape H).value = (couple s tape H).value ∧
    (fromHeader v extras tape H).log.length = (couple s tape H).log.length + 1 :=
  one (header v extras) (fun s => couple s tape) H

theorem occurrence (v : View) (extras tape : Words) (H : Oracle) (len : 9294 ≤ tape.length)
    (lo : tape[136]? = some 0) (hi : tape[137]? = some 0) :
    let s := (hashes H).hash (header v extras)
    let g := front H s tape
    let c := batch g
    ∃ n, EndAt H c n ∧
      (fromHeader v extras tape H).value =
        .launched (lookupDraw H s).1 g (DenseSerial.Run.expected H c 0 0 n) ∧
      (fromHeader v extras tape H).log.length =
        if n < limit then n+29 else n+27 := by
  intro s g c
  obtain ⟨n,stop,_⟩ := DenseSerial.endpoint H c
  have job := serial c (show 11 ≤ 16 by decide) H stop
  obtain ⟨out,count⟩ := entered s tape H len lo hi
  have pair := initial_step v extras tape H
  rw [pair.1,pair.2,out,count,job]
  refine ⟨n,stop,rfl,?_⟩
  have state := (DenseSerial.Run.stopped H c 0 0 n).2
  split at state <;> rename_i cond
  · rw [ite_eq_left cond,state.2.2]
    omega
  · rw [ite_eq_right cond,state.2.2]
    omega

theorem joined {v : View} {extras ref tape calls reads actions : Words} {a : DenseGkr.State}
    (ok : DenseWhir.front v extras ref tape calls reads actions = some a)
    (len : 9294 ≤ tape.length) (lo : tape[136]? = some 0) (hi : tape[137]? = some 0) :
    ∃ (g : DenseAbsorbs.Step) (n : Nat), g.result.seed = a.layer.seed ∧
      reads = DenseGates.lookupRead v extras 0 0 ++ g.reads ++ a.rest.reads ∧
      actions = g.actions ++ a.rest.actions ∧
      EndAt concrete ⟨a.layer.seed,11⟩ n ∧
      (fromHeader v extras tape concrete).value =
        .launched (Gkr.draw Blake.hashes (DenseGates.lookup v extras 0 0) 2).1 g
          (DenseSerial.Run.expected concrete ⟨a.layer.seed,11⟩ 0 0 n) := by
  obtain ⟨seed,raw,act⟩ := DenseAbsorbs.launch ok lo hi
  have reach := occurrence v extras tape concrete len lo hi
  dsimp only at reach
  rw [DenseCascade.honest] at reach
  have origin : Blake.hashes.hash (header v extras) = DenseGkr.incoming v extras := rfl
  simp only [origin,concrete_front,batch,seed,lookupDraw,DenseCascade.honest] at reach
  obtain ⟨n,stop,out,_⟩ := reach
  exact ⟨_,n,seed,raw,act,stop,out⟩

#print axioms always
#print axioms serial
#print axioms exposures
#print axioms lookup
#print axioms whole
#print axioms paired
#print axioms with_header
#print axioms stopped
#print axioms entered
#print axioms concrete_front
#print axioms one
#print axioms initial_step
#print axioms occurrence
#print axioms joined

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLookup
