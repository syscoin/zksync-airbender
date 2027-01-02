import NativeWorkAppDenseMinimum

/-!
Bounded-memory implementation for policies that use the absolute tick
and public pool. Returning the joined pool does not lose its verification
read: the refinement theorem specifies the complete driver suffix on
both branches, and retains the chronological worker segment.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePump
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle Input key low high)
open DenseDriver (Spec Cursor Choice Signal Controller Node Exposure Result Reason run prepend)
open DenseDispatch (Command Plan Public dispatch reservation visible mask clean)
open Observed (Pending pop idle)
open DenseLocks (Safe Valid)
variable {c : Input} {s : Pool} {t k i sid : Nat} {x : Lane} {p : Packet} {ps qs : Pending}
open DenseNotices (hide recover)
open DenseRank (rank)
open DenseEnabled (choices)
open DenseCaller (Segment choose control before terminal execute)

abbrev Selector := Nat → Pool → Nat

def loop (H : Oracle) (c : Input) (sid : Nat) (policy : Selector) :
    Nat → Nat → Pool → Option (Nat × Pool)
  | 0,_,_ => none
  | gas+1,t,s =>
    match DenseCaller.choose (policy t (hide s)) (choices s.lanes) with
    | .join => some (t,s)
    | .worker cmd =>
      match DenseDispatch.dispatch c sid t s cmd with
      | none => none
      | some v => loop H c sid policy gas (t+1) (v.action.run H).pool
    | _ => none

def pump (H : Oracle) (c : Input) (start sid : Nat) (policy : Selector) :=
  loop H c sid policy (DenseRank.cost+1) (start+1) c.initial

theorem simulation (H : Oracle) (policy : Selector) (multi : 16 < c.bits)
    {pre : List Signal} {start gas : Nat} (ok : Safe c t s)
    (seen : recover c start pre = some (t,hide s)) (enough : rank c s < gas) :
    ∃ last u ns os es, loop H c sid policy gas t s = some (last,u) ∧
      Segment H c sid t s ns os es last u ∧
      run H (control c start (fun _ => policy)) (gas+3) ⟨t,sid,.live c s⟩ pre =
        before ns os es (terminal H c sid last u) := by
  induction gas generalizing pre t s with
  | zero => omega
  | succ gas ih =>
    rw [loop]
    by_cases empty : choices s.lanes = []
    · have stop := (DenseEnabled.join ok multi).mpr empty
      have go : control c start (fun _ => policy) pre = some .join := by
        rw [DenseCaller.decision _ seen,empty]; rfl
      refine ⟨t,s,[],[],[],by rw [empty]; rfl,.done stop,?_⟩
      rw [DenseCaller.close H _ stop go gas]
      rfl
    · obtain ⟨cmd,h,selected⟩ := DenseCaller.chooses (policy t (hide s)) empty
      obtain ⟨v,step⟩ := DenseEnabled.legal ok sid h
      have go : control c start (fun _ => policy) pre = some (.worker cmd) := by
        rw [DenseCaller.decision _ seen,selected]
      have next : DenseDriver.next ⟨t,sid,.live c s⟩ (.worker cmd) =
          some (DenseDriver.worker ⟨t,sid,.live c s⟩ c v) := by
        simp only [DenseDriver.next,step,Option.map_some]
      have decrease := DenseRank.decreases H multi ok step
      obtain ⟨last,u,ns,os,es,rest,path,tail⟩ := ih (DenseLocks.advance H ok step)
        (DenseNotices.more H seen step) (by omega)
      refine ⟨last,u,_,_,_,by simp only [selected,step,rest],.more step path,?_⟩
      rw [DenseSerial.step H go next]
      simp only [DenseDriver.prepend,DenseDriver.worker_step,DenseDriver.change,tail,before,
        List.cons_append,List.append_assoc]

theorem correct (H : Oracle) (policy : Selector) (multi : 16 < c.bits)
    (bits : c.bits ≤ 32) (start sid : Nat) :
    ∃ last u ns os es, pump H c start sid policy = some (last,u) ∧
      Segment H c sid (start+1) c.initial ns os es last u ∧
      DenseMinimum.ResultOK H c es u.best ∧
      execute H c start sid (fun _ => policy) =
        before (.launch c :: ns) (.start sid :: os) es (terminal H c sid last u) := by
  have first : control c start (fun _ => policy) [] = some (.launch c) := rfl
  have next : DenseDriver.next ⟨start,sid,.idle⟩ (.launch c) =
      some (.skip ⟨⟨start+1,sid,.live c c.initial⟩,.launch c,.start sid⟩) := by
    simp only [DenseDriver.next,bits,guard,Bind.bind,pure]
    rfl
  have enough : rank c c.initial < DenseRank.cost+1 := by rw [DenseRank.initial multi]; omega
  obtain ⟨last,u,ns,os,es,pumped,path,eq⟩ := simulation (sid := sid) H policy multi
    (DenseLocks.start c (start+1)) (DenseNotices.begin_search c start) enough
  refine ⟨last,u,ns,os,es,pumped,path,
    DenseMinimum.closed multi path (DenseLocks.start _ _) (DenseMinimum.initial _ _ _) (fun _ h => h),?_⟩
  unfold execute DenseCaller.fuelBound
  rw [DenseSerial.step H first next]
  simp only [Node.run,eq]
  rfl

#print axioms simulation
#print axioms correct

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePump
