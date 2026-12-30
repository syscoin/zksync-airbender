import NativeWorkAppDenseOrdered
import NativeWorkAppDenseOccurrence

/-!
A complete, accepted worker stream forces the autonomous serial endpoint
at every narrow gate. This implication uses the entire issue/completion
protocol in addition to the verifier's winning-digest predicate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseArrival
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
open DenseControl (Authorized)
open DenseSerial (EndAt)
open DenseWinners (winner)
variable {js : List Job} {j : Job} {s u : State} {os : List Observation}

def Certified (j : Job) :=
  j.key.bits ≤ 16 → EndAt concrete (input j) (winner j) ∧
    j.lengths = [winner j+1] ∧ j.passing = [some (winner j)]

def Progress (s : State) : Prop :=
  match s.status,s.rest with
  | .active p,j::_ => j.key.bits ≤ 16 → DenseOrdered.State concrete (input j) p
  | .waitDigest,j::_ | .waitReport,j::_ => Certified j
  | _,_ => True
theorem transition {o : Observation} (good : ∀ j ∈ js, Authorized j)
    (held : Holds js s) (inv : Progress s)
    (ok : DenseWorkers.advance s o = some u) :
    Progress u ∧ ∀ x ∈ s.rest, x ∈ u.rest ∨ Certified x := by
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
    exact fun bits => DenseOrdered.start concrete (c := input j) bits
  · rename_i p op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,mv,out⟩ := ok
    obtain ⟨v,choose,frame⟩ := DenseDispatch.reconstruct mv
    simp only [Progress,st,rest] at inv
    have after : j.key.bits ≤ 16 → DenseOrdered.State concrete (input j) q := by
      intro bits
      have next := DenseOrdered.advance bits (inv bits) choose
      rw [frame] at next
      exact next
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
    intro bits
    obtain ⟨stop,_,eq⟩ := DenseOrdered.closed bits (inv bits) done
    rw [eq] at report
    rw [← best]
    exact ⟨stop,(congrArg DenseDriver.Report.counts report).symm,
      (congrArg DenseDriver.Report.hits report).symm⟩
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
    (inv : Progress s)
    (ok : os.foldlM DenseWorkers.advance s = some u) :
    ∀ x ∈ s.rest, x ∈ u.rest ∨ Certified x := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact fun _ mem => .inl mem
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,a,b⟩ := ok
    obtain ⟨next,moved⟩ := transition good held inv a
    have later := ih ((DenseWorkers.advances a).jobs js held) next b
    exact fun x h => (moved x h).elim (later x) Or.inr

variable {f : DenseWhir.State} {st ev bs : List NC4.Sparse.Byte}

theorem every {n : Nat} (plan : DenseWorkers.inputs f st ev = some js)
    (checked : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (complete : DenseWorkers.done u n = true) :
    ∀ j ∈ js, Authorized j ∧ Certified j := by
  have auth := DenseControl.admitted plan checked complete
  intro j mem
  have claim := process (s := {rest := js}) (os := os) auth (by rfl) (by simp [Progress])
    checked j mem
  rw [(DenseWorkers.closed complete).2.1] at claim
  exact ⟨auth j mem,claim.resolve_left (by simp)⟩


theorem bind_job {k bits : Nat} {seed : Seed} {l h : Word}
    (all : ∀ j ∈ js, Authorized j ∧ Certified j) (small : bits ≤ 16)
    (atPos : DenseOccurrence.Bound js os k seed l h bits) :
    EndAt concrete ⟨seed,bits⟩ (Statement.packedNonce l h) ∧ Statement.packedNonce l h < limit := by
  obtain ⟨j,_,_,pos,raw,same,_⟩ := atPos
  obtain ⟨auth,g⟩ := all j (List.mem_of_getElem? pos)
  have winnerEq : winner j = Statement.packedNonce l h := by rw [winner,raw]
  have count : j.key.bits = bits := by rw [raw]
  have a := (g (count ▸ small)).1
  have b := auth.2.1
  rw [winnerEq] at a b
  refine ⟨⟨a.bounded,?_,?_⟩,b⟩
  · intro i hi
    have m := a.missed i hi
    simp only [DenseSerial.passes,key,input,count,same] at m ⊢
    exact m
  · intro lt
    have m := a.hit lt
    simp only [DenseSerial.passes,key,input,count,same] at m ⊢
    exact m

theorem first_zero {l h : Word} {seed : Seed} {k : Nat}
    (all : ∀ j ∈ js, Authorized j ∧ Certified j)
    (atPos : DenseOccurrence.Bound js os k seed l h 0) : l = 0 ∧ h = 0 := by
  have stop := (bind_job all (by decide) atPos).1
  have eq := (DenseSerial.endpoint concrete (DenseLookup.initial seed)).unique stop
    (DenseLookup.always concrete seed)
  obtain ⟨left,right⟩ := DenseDispatch.split_nonce l h
  rw [eq] at left right
  exact ⟨left.symm,right.symm⟩

theorem serial_stream {r : ObservationWire.Stream}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (endJob : DenseWorkers.done u r.count = true) {sid : Nat}
    (pos : js[sid]? = some j) (small : j.key.bits ≤ 16) :
    let z := (DenseJournal.search (input j) concrete).value
    z = DenseSerial.Run.expected concrete (input j) 0 0 (winner j) ∧
      j.lengths = [winner j + 1] ∧ j.passing = [some (winner j)] ∧
      winner j < limit ∧ j.digest = List.ofFn (concrete (key (input j) (winner j))) ∧
      EndAt concrete (input j) (winner j) := by
  obtain ⟨_,_,checked,_⟩ := DenseWorkers.exact_stream ok eof endJob
  obtain ⟨auth,past⟩ := every plan checked endJob j (List.mem_of_getElem? pos)
  obtain ⟨stop,counts,hits⟩ := past small
  have eq := DenseLookup.serial (input j) small concrete stop
  exact ⟨congrArg DenseJournal.Entry.value eq,counts,hits,auth.2.1,auth.2.2.1,stop⟩

#print axioms transition
#print axioms process
#print axioms every
#print axioms bind_job
#print axioms first_zero
#print axioms serial_stream

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseArrival
