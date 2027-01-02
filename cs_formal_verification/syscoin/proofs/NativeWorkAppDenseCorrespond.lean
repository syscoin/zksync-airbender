import NativeWorkAppDenseBill

/-!
A checked observation stream determines the outcome of every parallel
launch even if legal public scheduling choices are changed. The
intermediate exposure lists and counts are deliberately kept separate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCorrespond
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
open DenseDispatch (input concrete)
open DenseWorkers (State Job Holds)
open DenseControl (Authorized bill)
open DenseMinimum (ResultOK)
open DenseWinners (winner)
variable {js : List Job} {j : Job} {s u : State} {es : List Exposure} {os : List Observation}

def Certified (es : List Exposure) (j : Job) :=
  16 < j.key.bits → ResultOK concrete (input j) es (winner j)

def Progress (es : List Exposure) (s : State) : Prop :=
  match s.status,s.rest with
  | .active p,j::_ => 16 < j.key.bits →
    DenseLocks.Safe (input j) s.tick p ∧ DenseMinimum.Invariant concrete (input j) es p
  | .waitDigest,j::_ | .waitReport,j::_ => Certified es j
  | _,_ => True

theorem transition {o : Observation} (good : ∀ j ∈ js, Authorized j)
    (held : Holds js s) (inv : Progress es s) (incl : ∀ e ∈ bill js o, e ∈ es)
    (ok : DenseWorkers.advance s o = some u) :
    Progress es u ∧ ∀ x ∈ s.rest, x ∈ u.rest ∨ Certified es x := by
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  have pos : js[s.sid]? = some j := by
    have head : s.rest[0]? = some j := by rw [rest]; rfl
    rw [show s.rest = _ from held,List.getElem?_drop,Nat.add_zero] at head
    exact head
  split at ok <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,out⟩ := ok
    cases out
    refine ⟨?_,fun _ mem => .inl mem⟩
    simp only [Progress,rest]
    exact fun _ => ⟨DenseLocks.start _ _,DenseMinimum.initial _ _ _⟩
  · rename_i p op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,mv,out⟩ := ok
    obtain ⟨v,choose,frame⟩ := DenseDispatch.reconstruct mv
    simp only [Progress,st,rest] at inv
    have after : 16 < j.key.bits → DenseLocks.Safe (input j) (s.tick+1) q ∧
        DenseMinimum.Invariant concrete (input j) es q := by
      intro multi
      obtain ⟨safe,old⟩ := inv multi
      have safeNew := DenseLocks.advance concrete safe choose
      have new := DenseMinimum.advance multi safe old choose (by
        rw [DenseControl.charged pos mv choose]; exact incl)
      rw [frame] at safeNew new
      exact ⟨safeNew,new⟩
    cases op <;> cases out <;> refine ⟨?_,fun _ mem => .inl mem⟩ <;>
      simpa only [Progress,rest] using after
  · rename_i p a st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,test,out⟩ := ok
    split at test <;> try contradiction
    rename_i yes
    have auth := good j (List.mem_of_getElem? pos)
    obtain ⟨done,report⟩ := DenseControl.matched auth (Bool.and_eq_true_iff.mp yes).2
    have best : p.best = winner j := congrArg DenseDriver.Report.best report
    cases out
    refine ⟨?_,fun _ mem => .inl mem⟩
    simp only [Progress,st,rest] at inv
    simp only [Progress,rest,Certified]
    intro multi
    rw [← best]
    exact DenseMinimum.ending multi (inv multi).1 (inv multi).2 done
  · rename_i a ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,out⟩ := ok
    cases out
    refine ⟨?_,fun _ mem => .inl mem⟩
    simp only [Progress,st,rest] at inv
    simpa only [Progress,rest] using inv
  · rename_i a st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,out⟩ := ok
    cases out
    simp only [Progress,st,rest] at inv
    refine ⟨by simp [Progress],?_⟩
    intro x mem
    rw [rest,List.mem_cons] at mem
    exact mem.elim (fun eq => .inr (eq.symm ▸ inv)) Or.inl

theorem process (good : ∀ j ∈ js, Authorized j) (held : Holds js s)
    (inv : Progress es s) (incl : ∀ e ∈ os.flatMap (bill js), e ∈ es)
    (ok : os.foldlM DenseWorkers.advance s = some u) :
    ∀ x ∈ s.rest, x ∈ u.rest ∨ Certified es x := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact fun _ mem => .inl mem
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,a,b⟩ := ok
    rw [List.flatMap_cons] at incl
    obtain ⟨next,moved⟩ := transition good held inv (fun e h => incl e (List.mem_append_left _ h)) a
    have later := ih ((DenseWorkers.advances a).jobs js held) next
      (fun e h => incl e (List.mem_append_right _ h)) b
    exact fun x h => (moved x h).elim (later x) Or.inr

variable {f : DenseWhir.State} {st ev bs : List NC4.Sparse.Byte}

theorem every {n : Nat} (plan : DenseWorkers.inputs f st ev = some js)
    (checked : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (complete : DenseWorkers.done u n = true) :
    ∀ j ∈ js, Authorized j ∧ Certified (os.flatMap (bill js)) j := by
  have auth := DenseControl.admitted plan checked complete
  intro j mem
  have claim := process (s := {rest := js}) (os := os) (es := os.flatMap (bill js)) auth (by rfl) (by simp [Progress])
    (fun _ h => h) checked j mem
  rw [(DenseWorkers.closed complete).2.1] at claim
  exact ⟨auth j mem,claim.resolve_left (by simp)⟩

theorem agreement (auth : Authorized j) (past : Certified es j) (multi : 16 < j.key.bits)
    (start sid : Nat) (policy : DenseCaller.Policy) :
    let c := input j
    let z := DenseCaller.execute concrete c start sid policy
    ∃ r, z.reason = .stopped ∧ z.state.sid = sid+1 ∧
      z.signals.getLast? = some (.report r) ∧ r.best = winner j ∧
      z.reads.getLast? = some (.full (key c (winner j)) (concrete (key c (winner j)))) ∧
      j.digest = List.ofFn (concrete (key c (winner j))) := by
  obtain ⟨ns,os,reads,last,p,path,eq⟩ := DenseCaller.all_tables concrete policy
    (c := input j) multi auth.1 start sid
  have minimal := DenseMinimum.closed multi path (DenseLocks.start _ _)
    (DenseMinimum.initial _ _ _) (es := reads) (fun _ h => h)
  have same := DenseMinimum.unique minimal (past multi)
  have pass : HashRead.passes (concrete (key (input j) (winner j)) 0) (input j).bits = true :=
    auth.2.2.2
  refine ⟨DenseDriver.summary (input j) p,?_⟩
  simp only [eq,DenseCaller.before,DenseCaller.terminal,same,pass,DenseDriver.summary,
    auth.2.2.1,↓reduceIte,List.getLast?_append]
  exact ⟨trivial,trivial,rfl,trivial,rfl,trivial⟩

theorem stream {r : ObservationWire.Stream}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (endJob : DenseWorkers.done u r.count = true) {sid : Nat}
    (pos : js[sid]? = some j) (multi : 16 < j.key.bits)
    (start : Nat) (policy : DenseCaller.Policy) :
    let c := input j
    let z := DenseCaller.execute concrete c start sid policy
    ∃ report, z.reason = .stopped ∧ z.state.sid = sid+1 ∧
      z.signals.getLast? = some (.report report) ∧ report.best = winner j ∧
      z.reads.getLast? = some (.full (key c (winner j)) (concrete (key c (winner j)))) ∧
      j.digest = List.ofFn (concrete (key c (winner j))) := by
  obtain ⟨_,_,checked,_⟩ := DenseWorkers.exact_stream ok eof endJob
  obtain ⟨auth,past⟩ := every plan checked endJob j (List.mem_of_getElem? pos)
  exact agreement auth past multi start sid policy

theorem counts {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (checked : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (endJob : DenseWorkers.done u n = true) {sid start : Nat}
    (pos : js[sid]? = some j) (multi : 16 < j.key.bits)
    (policy : DensePump.Selector) :
    ∃ last q, DensePump.pump concrete (input j) start sid policy = some (last,q) ∧
      q.best = winner j ∧
      (DenseExposure.seen (DenseCaller.execute concrete (input j) start sid
        (fun _ => policy)).reads).card = (q.lanes.map Lane.count).sum + 7 := by
  obtain ⟨auth,past⟩ := every plan checked endJob j (List.mem_of_getElem? pos)
  obtain ⟨last,q,_,_,_,ran,_,result,_⟩ :=
    DensePump.correct concrete policy (c := input j) multi auth.1 start sid
  have same := DenseMinimum.unique result (past multi)
  have ne : winner j ≠ DenseMinimum.sentinel := by
    have lt := auth.2.1
    unfold limit at lt
    unfold DenseMinimum.sentinel
    omega
  exact ⟨last,q,ran,same,by rw [DenseBill.measured multi auth.1 ran,DenseBill.cost,
    same,ite_eq_right ne]⟩

#print axioms transition
#print axioms process
#print axioms every
#print axioms agreement
#print axioms stream
#print axioms counts

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCorrespond
