import NativeWorkAppDenseEnabled

/-!
Recover a public scheduling state from notices in order. Each issue
installs a blank word and flag. A completion uses the matching ticket
and the newly disclosed flag, leaving every other pending answer blank.
Only the private interpreter reads or validates a work answer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseNotices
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

def hide (s : Pool) : Pool :=
  ⟨s.lanes.map clean,s.best,s.pending.map fun h => (h.1,mask h.2)⟩

def blanks (ps : Pending) := ps.map fun h => (h.1,mask h.2)

theorem removal (found : pop k ps = some (p,qs)) :
    pop k (blanks ps) = some (mask p,blanks qs) := by
  induction ps generalizing qs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨j,q⟩ := head
    rw [pop] at found
    split at found
    · rename_i eq
      cases found
      simp [blanks,pop,eq]
    · rename_i ne
      obtain ⟨⟨z,rest⟩,h,eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      have step := ih h
      simp only [blanks] at step ⊢
      simp [pop,ne,step]

theorem clean_count (x : Lane) : (clean x).count = x.count := by
  cases h : x.phase <;> simp [clean,h]

theorem clean_hit (x : Lane) : (clean x).hit = x.hit := by
  cases h : x.phase <;> simp [clean,h]

theorem free (x : Lane) (h : ∀ k w, x.phase ≠ .busy k w) : clean x = x := by
  unfold clean
  split <;> first | rfl | exact False.elim (h _ _ (by assumption))

theorem resume (c : Input) (n : Nat) (k w : Nat) : c.resume n ≠ .busy k w := by
  unfold Input.resume
  split
  · split <;> simp
  · simp

theorem initial (c : Input) : hide c.initial = c.initial := by
  have eq : clean ⟨c.resume 0,0,none⟩ = ⟨c.resume 0,0,none⟩ :=
    free _ (resume c 0)
  simp [hide,Input.initial,eq]

def receive (c : Input) (t : Nat) (s : Pool) : Public → Option Pool
  | .poll i base old => do
    let x ← s.lanes[i]?
    let phase := if base < old then Phase.ready else .done
    return {s with lanes := s.lanes.set i {x with phase}}
  | .publish i n old => do
    let x ← s.lanes[i]?
    return {s with lanes := s.lanes.set i {x with phase := .done}, best := min old n}
  | .issue i n => do
    let x ← s.lanes[i]?
    let q : Packet := ⟨BitVec.ofNat 32 i,low n,high n,0,false⟩
    return {s with lanes := s.lanes.set i ⟨.busy t 0,x.count+1,none⟩,
                   pending := (t,q)::s.pending}
  | .complete k _ passed => do
    let (q,rest) ← pop k s.pending
    let x ← s.lanes[q.index]?
    let phase := if passed then (if c.bits ≤ 16 then Phase.done else .offer) else c.resume x.count
    let best := if passed && c.bits ≤ 16 then q.value else s.best
    return ⟨s.lanes.set q.index ⟨phase,x.count,if passed then some q.value else none⟩,best,rest⟩

theorem receive_step (H : Oracle) {cmd : Command} {v : Plan}
    (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    receive c t (hide s) v.visible = some (hide (v.action.run H).pool) := by
  cases cmd with
  | issue w =>
    obtain ⟨y,lane,_,_,rfl⟩ := DenseDispatch.issue step
    simp [receive,hide,reservation,DenseDispatch.Request.run,List.getElem?_map,lane,
      List.map_set,Bind.bind,pure,clean_count,mask]
    rfl
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨y,lane,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    simp only [receive,hide,DenseDispatch.Request.run,List.getElem?_map,lane,
      List.map_set,Option.map_some,Bind.bind,pure,Option.bind_some]
    split <;> simp [clean,poll]
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨y,lane,n,_,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have offer := of_decide_eq_true h
    cases out
    simp [receive,hide,DenseDispatch.Request.run,List.getElem?_map,lane,
      List.map_set,Bind.bind,pure,clean,offer]
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,found,y,lane,_,_,out⟩ := step
    have h := removal found
    unfold blanks at h
    cases out
    have idx : (mask q).index = q.index := rfl
    have nonceEq : (mask q).value = q.value := rfl
    simp only [receive,hide,DenseDispatch.Request.run,h,idx,nonceEq,List.getElem?_map,
      lane,List.map_set,Option.map_some,Bind.bind,pure,Option.bind_some,clean_count]
    cases q.passed
    · simp only [Bool.false_eq_true,↓reduceIte,free ⟨c.resume y.count,y.count,none⟩ (resume c y.count)]
    · by_cases le : c.bits ≤ 16 <;> simp [le,clean]

/-- History is newest first, with a fresh public history for one
search. Positions start at the absolute tick of the launch. -/
def recover (c : Input) (start : Nat) : List Signal → Option (Nat × Pool)
  | [.launch _] => some (start+1,c.initial)
  | .worker msg :: rest => do
    let (t,s) ← recover c start rest
    let q ← receive c t s msg
    return (t+1,q)
  | _ => none

theorem begin_search (c : Input) (start : Nat) :
    recover c start [.launch c] = some (start+1,hide c.initial) := by
  rw [initial]
  rfl

theorem more (H : Oracle) {cmd : Command} {v : Plan} {start : Nat} {pre : List Signal}
    (seen : recover c start pre = some (t,hide s))
    (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    recover c start (.worker v.visible :: pre) =
      some (t+1,hide (v.action.run H).pool) := by
  simp only [recover,seen,Bind.bind,Option.bind_some,receive_step H step,pure]

#print axioms removal
#print axioms clean_count
#print axioms clean_hit
#print axioms free
#print axioms resume
#print axioms initial
#print axioms receive_step
#print axioms begin_search
#print axioms more

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseNotices
