import NativeWorkAppDenseDriver

/-!
Reachable pending packets and busy lanes correspond in both directions.
Completion checks the private word stored in the lane. The invariant
ensures that this check always succeeds on the matching live ticket.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLocks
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

def Linked (lanes : List Lane) (k : Nat) (p : Packet) :=
  ∃ x, lanes[p.index]? = some x ∧ x.phase = .busy k p.raw.toNat

def Valid (c : Input) (qs : Pending) (i : Nat) (x : Lane) : Prop :=
  match x.phase with
  | .poll => x.count < c.cap ∧ x.count % 65536 = 0
  | .ready => x.count < c.cap
  | .offer => x.hit.isSome = true
  | .busy t w => 0 < x.count ∧ x.count ≤ c.cap ∧
      ∃ p, (t,p) ∈ qs ∧ p.index = i ∧ p.raw.toNat = w
  | .done => True

structure Safe (c : Input) (t : Nat) (s : Pool) : Prop where
  width : s.lanes.length = c.width
  lanes : ∀ i x, s.lanes[i]? = some x → Valid c s.pending i x
  tickets : (s.pending.map Prod.fst).Nodup
  linked : ∀ k p, (k,p) ∈ s.pending → k < t ∧ Linked s.lanes k p

variable {c : Input} {s : Pool} {t k i sid : Nat} {x : Lane} {p : Packet} {ps qs : Pending}

theorem resumed (c : Input) (ps : Pending) (i n : Nat) :
    Valid c ps i ⟨c.resume n,n,none⟩ := by
  unfold Input.resume
  split
  · rename_i lt
    split
    · exact lt
    · rename_i test
      simp at test
      exact ⟨lt,test.2⟩
  · trivial

theorem start (c : Input) (t : Nat) : Safe c t c.initial := by
  refine ⟨List.length_replicate,?_,by simp [Input.initial],by simp [Input.initial]⟩
  intro i x atPos
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? atPos)
  exact resumed c _ i 0

theorem available (ok : Safe c t s) (atPos : s.lanes[i]? = some x)
    (free : ∀ k w, x.phase ≠ .busy k w) : idle i s.pending = true := by
  apply List.all_eq_true.mpr
  rintro ⟨k,p⟩ mem
  apply decide_eq_true
  change p.index ≠ i
  intro eq
  obtain ⟨_,y,other,busy⟩ := ok.linked k p mem
  rw [eq,atPos] at other
  cases other
  exact free _ _ busy

theorem find_ticket (distinct : (ps.map Prod.fst).Nodup) (mem : (k,p) ∈ ps) :
    ∃ rest, pop k ps = some (p,rest) := by
  induction ps with
  | nil => contradiction
  | cons h tail ih =>
    obtain ⟨j,q⟩ := h
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with eq|rest
    · cases eq
      exact ⟨tail,by simp [pop]⟩
    · have ne : j ≠ k := by
        rintro rfl
        exact distinct.1 (List.mem_map.mpr ⟨(j,p),rest,rfl⟩)
      obtain ⟨ys,found⟩ := ih distinct.2 rest
      exact ⟨(j,q)::ys,by simp [pop,ne,found]⟩

theorem popped (ok : Safe c t s) (found : pop k s.pending = some (p,qs)) :
    k < t ∧ Linked s.lanes k p ∧ (qs.map Prod.fst).Nodup ∧
    ∀ j q, (j,q) ∈ qs → q.index ≠ p.index := by
  have perm := Observed.pop_perm found
  have once := (perm.map Prod.fst).nodup_iff.mp ok.tickets
  rw [List.map_cons,List.nodup_cons] at once
  obtain ⟨lt,x,atPos,busy⟩ := ok.linked _ _ (perm.mem_iff.mpr List.mem_cons_self)
  refine ⟨lt,⟨x,atPos,busy⟩,once.2,?_⟩
  intro j q mem eq
  obtain ⟨_,y,other,phase⟩ := ok.linked j q (perm.mem_iff.mpr (List.mem_cons_of_mem _ mem))
  rw [eq,atPos] at other
  cases other
  rw [busy] at phase
  have same := (Phase.busy.inj phase).1
  exact once.1 (List.mem_map.mpr ⟨(j,q),mem,same.symm⟩)

theorem update (ok : Safe c t s) (atPos : s.lanes[i]? = some x)
    {y : Lane} {best : Nat} (valid : Valid c qs i y)
    (once : (qs.map Prod.fst).Nodup)
    (kept : ∀ j q, (j,q) ∈ s.pending → q.index ≠ i → (j,q) ∈ qs)
    (members : ∀ j q, (j,q) ∈ qs →
      ((j,q) ∈ s.pending ∧ q.index ≠ i) ∨ (j = t ∧ q.index = i ∧ y.phase = .busy j q.raw.toNat)) :
    Safe c (t+1) ⟨s.lanes.set i y,best,qs⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp atPos).choose
  refine ⟨by simpa only [List.length_set] using ok.width,?_,once,?_⟩
  · intro j z h
    change (s.lanes.set i y)[j]? = some z at h
    by_cases eq : i = j
    · subst j
      rw [List.getElem?_set_self lt] at h
      cases h
      exact valid
    · rw [List.getElem?_set_ne eq] at h
      have before := ok.lanes _ _ h
      simp only [Valid] at before ⊢
      split at before <;> try exact before
      obtain ⟨pos,le,q,mem,idx,raw⟩ := before
      exact ⟨pos,le,q,kept _ _ mem (by omega),idx,raw⟩
  · intro j q h
    rcases members j q h with ⟨old,ne⟩|⟨rfl,idx,busy⟩
    · obtain ⟨earlier,z,hz,phase⟩ := ok.linked j q old
      exact ⟨by omega,z,by rw [List.getElem?_set_ne ne.symm]; exact hz,phase⟩
    · exact ⟨by omega,y,by rw [idx,List.getElem?_set_self lt],busy⟩

theorem internal (ok : Safe c t s) (atPos : s.lanes[i]? = some x)
    (free : ∀ k w, x.phase ≠ .busy k w) {y : Lane} {best : Nat}
    (valid : Valid c s.pending i y) :
    Safe c (t+1) ⟨s.lanes.set i y,best,s.pending⟩ := by
  have clear := available ok atPos free
  exact update ok atPos valid ok.tickets (fun _ _ mem _ => mem) fun j q mem =>
    .inl ⟨mem,of_decide_eq_true (List.all_eq_true.mp clear (j,q) mem)⟩

theorem issued (ok : Safe c t s) (atPos : s.lanes[p.index]? = some x)
    (ready : x.phase = .ready) :
    Safe c (t+1) ⟨s.lanes.set p.index ⟨.busy t p.raw.toNat,x.count+1,none⟩,
      s.best,(t,p)::s.pending⟩ := by
  have room := ok.lanes _ _ atPos
  simp only [Valid,ready] at room
  have clear := available ok atPos (by simp [ready])
  apply update ok atPos
  · exact ⟨Nat.succ_pos _,room,p,List.mem_cons_self,rfl,rfl⟩
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ok.tickets⟩
    intro mem
    obtain ⟨⟨j,q⟩,h,eq⟩ := List.mem_map.mp mem
    change j = t at eq
    have := (ok.linked _ _ h).1
    omega
  · exact fun _ _ mem _ => List.mem_cons_of_mem _ mem
  · intro j q mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      exact .inr ⟨rfl,rfl,rfl⟩
    · exact .inl ⟨tail,of_decide_eq_true (List.all_eq_true.mp clear (j,q) tail)⟩

theorem completed (ok : Safe c t s) (found : pop k s.pending = some (p,qs))
    (atPos : s.lanes[p.index]? = some x) {best : Nat} :
    Safe c (t+1)
      ⟨s.lanes.set p.index ⟨if p.passed then (if c.bits ≤ 16 then .done else .offer)
        else c.resume x.count,x.count,if p.passed then some p.value else none⟩,best,qs⟩ := by
  obtain ⟨_,_,once,other⟩ := popped ok found
  have perm := Observed.pop_perm found
  apply update ok atPos _ once
  · intro j q mem ne
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with eq|rest
    · cases eq
      contradiction
    · exact rest
  · exact fun j q mem => .inl ⟨perm.mem_iff.mpr (List.mem_cons_of_mem _ mem),other j q mem⟩
  · cases h : p.passed
    · exact resumed _ _ _ _
    · by_cases small : c.bits ≤ 16 <;> simp [Valid,small]

theorem advance (H : Oracle) {cmd : Command} {v : Plan} (ok : Safe c t s)
    (step : DenseDispatch.dispatch c sid t s cmd = some v) : Safe c (t+1) (v.action.run H).pool := by
  cases cmd with
  | issue w =>
    obtain ⟨x,lane,ready,_,rfl⟩ := DenseDispatch.issue step
    let n := nonce c.width w.toNat x.count
    let value := H (key c n) 0
    exact issued (p := ⟨w,low n,high n,value,HashRead.passes value c.bits⟩) ok lane ready
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    have room := ok.lanes _ _ lane
    simp only [Valid,poll] at room
    apply internal ok lane (by simp [poll])
    split
    · exact room.1
    · trivial
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,_,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have offer := of_decide_eq_true h
    cases out
    apply internal ok lane (by simp [offer])
    trivial
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨p,qs⟩,found,x,lane,_,_,out⟩ := step
    cases out
    exact completed ok found lane

def Secure (s : Cursor) : Prop :=
  match s.mode with
  | .live c p => Safe c s.tick p
  | _ => True

theorem preserve (H : Oracle) {z : Cursor} {cmd : Choice} {node : Node}
    (ok : Secure z) (step : DenseDriver.next z cmd = some node) :
    Secure (node.run H).state := by
  obtain ⟨t,sid,mode⟩ := z
  cases mode <;> cases cmd <;>
    simp only [DenseDriver.next,Bind.bind,pure,Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at step <;> try contradiction
  · obtain ⟨_,_,out⟩ := step
    cases out
    exact start _ _
  · obtain ⟨p,found,rfl⟩ := step
    rw [DenseDriver.worker_step]
    exact advance H ok found
  · obtain ⟨_,_,out⟩ := step
    cases out
    trivial
  · cases step
    simp only [Node.run,DenseDriver.digest]
    split <;> trivial
  · cases step
    trivial

#print axioms resumed
#print axioms start
#print axioms available
#print axioms find_ticket
#print axioms popped
#print axioms update
#print axioms internal
#print axioms issued
#print axioms completed
#print axioms advance
#print axioms preserve

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLocks
