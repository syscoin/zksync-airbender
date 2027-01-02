import NativeWorkAppDenseLocks

/-!
Enumerate exactly the legal worker choices from public lane phases.
One busy lane offers its own ticket. Neither the stored word nor the
passing flag enters the selector, including with two probes in flight.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEnabled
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

def command (i : Nat) (x : Lane) : Option Command :=
  match x.phase with
  | .ready => some (.issue (BitVec.ofNat 32 i))
  | .poll => some (.poll i)
  | .busy k _ => some (.complete k)
  | .offer => some (.publish i)
  | .done => none

def choices (lanes : List Lane) :=
  (List.range lanes.length).filterMap fun i => lanes[i]?.bind (command i)

theorem mem {xs : List Lane} {cmd : Command} :
    cmd ∈ choices xs ↔ ∃ i x, xs[i]? = some x ∧ command i x = some cmd := by
  simp only [choices,List.mem_filterMap,Option.bind_eq_some_iff,List.mem_range]
  exact ⟨fun ⟨i,_,x,h,eq⟩ => ⟨i,x,h,eq⟩,
    fun ⟨i,x,h,eq⟩ => ⟨i,(List.getElem?_eq_some_iff.mp h).choose,x,h,eq⟩⟩

theorem masked (xs : List Lane) : choices (xs.map clean) = choices xs := by
  unfold choices
  rw [List.length_map]
  congr 1
  funext i
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some]
    cases h : x.phase <;> simp [clean,command,h]

theorem empty {xs : List Lane} : choices xs = [] ↔ ∀ x ∈ xs, x.phase = .done := by
  constructor
  · intro eq x h
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp h
    have none : command j xs[j] = none := by
      cases e : command j xs[j] with
      | none => rfl
      | some a =>
        have hi : a ∈ choices xs := mem.mpr ⟨j,_,List.getElem?_eq_getElem lt,e⟩
        rw [eq] at hi
        contradiction
    unfold command at none
    split at none <;> first | contradiction | assumption
  · intro all
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro cmd h
    obtain ⟨j,y,lane,go⟩ := mem.mp h
    simp only [command,all y (List.mem_of_getElem? lane)] at go
    contradiction

theorem join (ok : Safe c t s) (multi : 16 < c.bits) :
    DenseDriver.close c s = true ↔ choices s.lanes = [] := by
  simp only [DenseDriver.close,multi,decide_true,Bool.true_or,Bool.and_true,
    Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,decide_eq_true_eq,empty]
  refine ⟨And.right,fun all => ⟨?_,all⟩⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨j,q⟩ h
  obtain ⟨_,y,lane,busy⟩ := ok.linked j q h
  rw [all _ (List.mem_of_getElem? lane)] at busy
  contradiction

theorem bit_index (ok : Safe c t s) (lane : s.lanes[i]? = some x) :
    i < c.width ∧ (BitVec.ofNat 32 i).toNat = i := by
  have lt := (List.getElem?_eq_some_iff.mp lane).choose
  rw [ok.width] at lt
  refine ⟨lt,?_⟩
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  unfold Input.width at lt
  split at lt <;> omega

theorem legal (ok : Safe c t s) (sid : Nat) {cmd : Command}
    (yes : cmd ∈ choices s.lanes) :
    ∃ v, DenseDispatch.dispatch c sid t s cmd = some v := by
  obtain ⟨j,y,lane,go⟩ := mem.mp yes
  have rule := ok.lanes _ _ lane
  cases phase : y.phase <;> simp only [command,phase,Option.some.injEq] at go <;>
    simp only [Valid,phase] at rule <;> try contradiction
  all_goals subst cmd
  case ready =>
    obtain ⟨lt,eq⟩ := bit_index ok lane
    have free := DenseLocks.available ok lane (by simp [phase])
    simp [DenseDispatch.dispatch,eq,lane,phase,lt,free,rule,guard,Bind.bind,pure]
  case poll =>
    simp [DenseDispatch.dispatch,lane,phase,guard,Bind.bind,pure]
  case offer =>
    obtain ⟨n,hit⟩ := Option.isSome_iff_exists.mp rule
    simp [DenseDispatch.dispatch,lane,phase,hit,guard,Bind.bind,pure]
  case busy k w =>
    obtain ⟨_,_,q,h,idx,raw⟩ := rule
    obtain ⟨ys,found⟩ := DenseLocks.find_ticket ok.tickets h
    have lt := (ok.linked _ _ h).1
    simp [DenseDispatch.dispatch,found,idx,lane,phase,raw,lt,guard,Bind.bind,pure]

theorem selected {cmd : Command} {v : Plan}
    (step : DenseDispatch.dispatch c sid t s cmd = some v) : cmd ∈ choices s.lanes := by
  apply mem.mpr
  cases cmd with
  | issue w =>
    obtain ⟨y,lane,ready,_,_⟩ := DenseDispatch.issue step
    exact ⟨_,_,lane,by simp [command,ready]⟩
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,test,_⟩ := step
    split at test <;> try contradiction
    rename_i h
    exact ⟨_,_,lane,by simp [command,of_decide_eq_true h]⟩
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,_,_,test,_⟩ := step
    split at test <;> try contradiction
    rename_i h
    exact ⟨_,_,lane,by simp [command,of_decide_eq_true h]⟩
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨⟨_,_⟩,_,x,lane,_,test,_⟩ := step
    split at test <;> try contradiction
    rename_i h
    have phase := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    exact ⟨_,_,lane,by simp [command,phase]⟩

theorem legal_iff (ok : Safe c t s) (sid : Nat) (cmd : Command) :
    (∃ node, DenseDriver.next ⟨t,sid,.live c s⟩ (.worker cmd) = some node) ↔
      cmd ∈ choices (visible s).1 := by
  rw [DenseDispatch.visible,masked]
  simp only [DenseDriver.next,Option.map_eq_some_iff]
  refine ⟨fun ⟨_,v,step,_⟩ => selected step,?_⟩
  intro h
  obtain ⟨v,step⟩ := legal ok sid h
  exact ⟨_,v,step,rfl⟩

theorem invariant (ok : Safe c t s) {u : Pool} (other : Safe c t u)
    (same : (visible s).1 = (visible u).1) (sid : Nat) (cmd : Command) :
    (∃ node, DenseDriver.next ⟨t,sid,.live c s⟩ (.worker cmd) = some node) ↔
      ∃ node, DenseDriver.next ⟨t,sid,.live c u⟩ (.worker cmd) = some node := by
  rw [legal_iff ok,legal_iff other,same]

theorem pending_enabled (ok : Safe c t s) (memLive : (k,p) ∈ s.pending) :
    Command.complete k ∈ choices (visible s).1 := by
  obtain ⟨_,x,lane,busy⟩ := ok.linked _ _ memLive
  rw [DenseDispatch.visible,masked]
  exact mem.mpr ⟨_,_,lane,by simp [command,busy]⟩

#print axioms mem
#print axioms masked
#print axioms empty
#print axioms join
#print axioms bit_index
#print axioms legal
#print axioms selected
#print axioms legal_iff
#print axioms invariant
#print axioms pending_enabled

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEnabled
