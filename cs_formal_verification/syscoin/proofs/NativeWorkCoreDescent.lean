import NativeWorkCoreStatus
import NativeWorkComposition
import SharedCharge

/-!
From the modeled Core status to a guest run. Check image binding only at
the comparisons along the selected path. The child of the terminal call
has depth at most nine. A missing opening or image discrepancy names its
actual occurrence and incoming image, even for repeated Unified calls.

The deterministic reduction keeps missing evidence explicit. The finite
count uses separate hypotheses for the component, program and residual costs.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreDescent

open NativeChain
open NativeChain.Boundary (checked typed payload Different)
open V33.Guest (Buf regs key outputStatement keccak receiptId)
open V33.Guest.Exit (Job)
open V33.NativeRoute.Settlement (cache release Local)
open V33.NativeRoute.Execution (Program)
open RetainedEpilogue (child image prev)
open RetainedEpilogue.Unified.Statement (iterations CompleteSlice)

attribute [local irreducible] V33.Pinned.digest V33.Pinned.imageHash
  V33.Guest.keccak V33.NativeRoute.Release.output ReleaseStream.readWire

variable {K : Type} {p : Projection K} {c : Checks} {root node : K}

/-- The image supplied to the first inner call is fixed by the terminal
slice. Each later image is read from its immediate parent occurrence. -/
def incoming (p : Projection K) (root : K) (first : Image) :
    Nat → K → Image → Prop
  | 0, u, i => u = root ∧ i = first
  | d+1, u, i => ∃ v st l n m, atDepth p d root = some v ∧
      p.entry v = .parent u st l i n m

def emitted : NativeChain.Entry K → Option Image
  | .base l _ => some (begin l.program)
  | .parent _ st l i _ _ => some (record st i l.program)
  | .absent => none

theorem emits (ok : Opens c p node) :
    ∃ x, emitted (p.entry node) = some x ∧ (p.receipt node).digest = c.hash x := by
  cases ok with
  | base read _ _ _ _ sent => rw [read]; exact ⟨_,rfl,sent⟩
  | parent read link _ => rw [read]; exact ⟨_,rfl,link.sent⟩

/-- A stop must be reachable through earlier local openings. The two
images of a disagreement come from opposite sides of that exact edge. -/
def Stop (c : Checks) (p : Projection K) (root : K) (first : Image) : Prop :=
  ∃ d node i, d < 9 ∧ Below c p root d node ∧ atDepth p d root = some node ∧
    incoming p root first d node i ∧ (p.receipt node).digest = c.hash i ∧
    (¬ Opens c p node ∨
      ∃ x, emitted (p.entry node) = some x ∧ x ≠ i ∧ c.hash x = c.hash i)

/-- Induction is on the remaining decoded program depth. The only image
equality needed at each step is the incoming/outgoing comparison there.
The caller supplies no list of layers and no global binding hypothesis. -/
theorem descend {first : Image} {r : NC1.Regs} {n : Nat}
    (start : p.admitted root) (initial : (p.receipt root).digest = c.hash first)
    (counter : NC1.decode (p.receipt root).wire = some (r,n))
    (limit : NC1.depth r ≤ 9) (clear : ¬ Stop c p root first) :
    BaseChecked c first.app (p.receipt root).statement := by
  have go : ∀ fuel : Nat, ∀ {d node i u m}, Below c p root d node →
      incoming p root first d node i → (p.receipt node).digest = c.hash i →
      NC1.decode (p.receipt node).wire = some (u,m) →
      NC1.depth u ≤ fuel → d + fuel ≤ 9 →
      BaseChecked c i.app (p.receipt node).statement := by
    intro fuel
    induction fuel with
    | zero =>
      intro d node i u m walk req got dec depth room
      have pos : 0 < NC1.depth u := by unfold NC1.depth; omega
      omega
    | succ fuel ih =>
      intro d node i u m walk req got dec depth room
      have small : d < 9 := by omega
      have ok : Opens c p node := by
        apply Classical.byContradiction
        exact fun bad => clear ⟨d,node,i,small,walk,walk.current,req,got,.inl bad⟩
      obtain ⟨x,read,sent⟩ := emits ok
      have eq : x = i := by
        apply Classical.byContradiction
        exact fun ne => clear ⟨d,node,i,small,walk,walk.current,req,got,
          .inr ⟨x,read,ne,sent.symm.trans got⟩⟩
      subst x
      cases ok with
      | @base l n entry layout verified _ _ _ =>
        rw [entry] at read
        have hi : begin l.program = i := Option.some.inj read
        exact ⟨l,congrArg Image.app hi,layout,verified⟩
      | @parent ch st l old n total entry link inner =>
        rw [entry] at read
        have hi : record st old l.program = i := Option.some.inj read
        have app : i.app = old.app :=
          (congrArg Image.app hi.symm).trans (record_ids st old l.program link.same).2
        obtain ⟨par,k,sub,_⟩ := link.descend
        have state : u = st.next.state := (Prod.mk.inj (Option.some.inj (dec.symm.trans par))).1
        rw [state] at depth
        have step := (advance_meter st).depth_step
        have next : incoming p root first (d+1) ch old :=
          ⟨node,st,l,n,total,walk.current,entry⟩
        rw [app,link.carried]
        exact ih (.step walk entry link inner) next link.got.symm sub (by omega) (by omega)
  exact go 9 (.top start) ⟨rfl,rfl⟩ initial counter limit (by decide)

abbrev Origin (K : Type) := ReleaseStream.Trace → CompleteSlice → K → Prop

def Attached (p : Projection K) (origin : Origin K)
    (tr : ReleaseStream.Trace) (s : CompleteSlice) (node : K) : Prop :=
  origin tr s node ∧ p.admitted node ∧ p.receipt node = child s.h

def last (s : CompleteSlice) (r : Nat) : Image :=
  record (prev (r-1)) (image s.xs) (RetainedEpilogue.program V33.Pinned.digest s.h)

/-- These alternatives refer to a checked receipt and its own selected
slice. Neither a prior tape nor an accepted chain occurs in the input.
The choice of projection and the provenance relation remain external. -/
def Outstanding (audit : Local) (p : Projection K) (origin : Origin K)
    (w : Buf) (j : Job) (bin : ByteArray) (budget : Nat) : Prop :=
  ∃ tr : ReleaseStream.Trace,
    checked cache V33.NativeRoute.Release.plan keccak w (typed (receiptId j.batch)) tr ∧
    (Different keccak tr.answer (regs key) (regs (outputStatement j.batch)) ∨
      ∃ (s : CompleteSlice), ∃ us bs r n,
        RetainedEpilogue.Counted.Partition cache iterations s us bs ∧
        tr.events = s.events ∧ s.h = tr.full.take 271 ∧
        CoreResult.meter tr.answer = some (⟨0,r,0,3⟩,n) ∧
        tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement j.batch) ∧
        ((last s r ≠ V33.Pinned.approved ∧
           V33.Pinned.imageHash (last s r) = V33.Pinned.imageHash V33.Pinned.approved) ∨
         (¬ ∃ node, Attached p origin tr s node) ∨
         (∃ node, Attached p origin tr s node ∧ Stop (release audit) p node (image s.xs)) ∨
         (BaseChecked (release audit) V33.Pinned.app (regs (outputStatement j.batch)) ∧
           V33.NativeRoute.Execution.gap j bin budget)))

theorem binding {w : Buf} {j : Job} {tr : ReleaseStream.Trace}
    (src : checked cache V33.NativeRoute.Release.plan keccak w (typed (receiptId j.batch)) tr) :
    Different keccak tr.answer (regs key) (regs (outputStatement j.batch)) ∨
      (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement j.batch)) := by
  have same := src.2.2
  have agree : payload (regs key) (regs (outputStatement j.batch)) = V33.Guest.queryBytes j.batch :=
    V33.Guest.abi_input _ _
  unfold receiptId at same
  rw [← agree] at same
  by_cases eq : payload tr.answer.digest tr.answer.statement =
      payload (regs key) (regs (outputStatement j.batch))
  · exact .inr (NativeChain.Boundary.payload_eq eq)
  · exact .inl ⟨eq,(NativeChain.Boundary.ofFn_eq (List.cons.inj same).2).symm⟩

/-- The app slot is carried across every terminal stage, including the
first Unified call. This equality concerns the program identity only. -/
theorem carried_app (s : CompleteSlice) (r : Nat) :
    (last s r).app = (image s.xs).app := by
  unfold last
  cases prev (r-1) <;> rfl

/-- The guest tape in the conclusion is existential. No original proving
tape is recovered from the receipt. The program premise checks inventory,
layout and exit code, without assuming any execution on this batch. -/
theorem reduction (audit : Local) (p : Projection K) (origin : Origin K)
    (j : Job) (code : GuestRun.Code) (text : ByteArray) (budget : Nat)
    (installed : Program code.image text)
    {path : CoreResult.ThreadPath} {w : Buf}
    (pass : CoreStatus.verify path w (typed (receiptId j.batch)) = .valid) :
    Outstanding audit p origin w j code.image budget ∨
      ∃ tape, CoreStatus.checkReplay path w code text budget tape j.batch = true := by
  by_cases h : Outstanding audit p origin w j code.image budget
  · exact .inl h
  right
  obtain ⟨joined,tr,s,us,bs,r,n,k,src,_,_,_,cut,events,header,_,_,_,_,dec,meter,
    lo,hi,_,_,_,_,_,carry,got,sent⟩ := CoreStatus.accepted_trace pass
  rcases binding (j := j) src with diff | ⟨id,claim⟩
  · exact (h ⟨tr,src,.inl diff⟩).elim
  have same : V33.Pinned.imageHash (last s r) = V33.Pinned.imageHash V33.Pinned.approved :=
    sent.symm.trans (id.trans V33.Pinned.registered)
  have eq : last s r = V33.Pinned.approved := by
    apply Classical.byContradiction
    exact fun ne => h ⟨tr,src,.inr ⟨s,us,bs,r,n,cut,events,header,meter,id,claim,
      .inl ⟨ne,same⟩⟩⟩
  have placed : ∃ node, Attached p origin tr s node := by
    apply Classical.byContradiction
    exact fun miss => h ⟨tr,src,.inr ⟨s,us,bs,r,n,cut,events,header,meter,id,claim,
      .inr (.inl miss)⟩⟩
  obtain ⟨u,atU⟩ := placed
  have clear : ¬ Stop (release audit) p u (image s.xs) :=
    fun stop => h ⟨tr,src,.inr ⟨s,us,bs,r,n,cut,events,header,meter,id,claim,
      .inr (.inr (.inl ⟨u,atU,stop⟩))⟩⟩
  have depth : NC1.depth ⟨0,r-1,0,3⟩ ≤ 9 := by simp [NC1.depth,NC1.bits]; omega
  have input : (p.receipt u).digest = (release audit).hash (image s.xs) := by
    rw [atU.2.2]
    exact got.symm
  rw [← atU.2.2] at dec carry
  have base := descend atU.2.1 input dec depth clear
  have app : (image s.xs).app = V33.Pinned.app :=
    (carried_app s r).symm.trans (congrArg Image.app eq)
  rw [app,← carry,claim] at base
  rcases V33.NativeRoute.Execution.exitOrGap (j := j) (budget := budget)
      id claim installed with gap | success
  · exact (h ⟨tr,src,.inr ⟨s,us,bs,r,n,cut,events,header,meter,id,claim,
      .inr (.inr (.inr ⟨base,gap⟩))⟩⟩).elim
  obtain ⟨_,tape,ran,_⟩ := success
  exact ⟨tape,(CoreStatus.replay_iff ..).mpr ⟨joined,⟨tr,src,id,claim⟩,ran⟩⟩

/-- One point of an externally specified finite experiment. The wire
and the job may vary with the point. The code and budget stay fixed. -/
structure Trial (K : Type) where
  path : CoreResult.ThreadPath
  wire : Buf
  job : Job
  projection : Projection K
  origin : Origin K

def wrong (t : Trial K) (bin text : ByteArray) (budget : Nat) : Prop :=
  CoreStatus.verify t.path t.wire (typed (receiptId t.job.batch)) = .valid ∧
    ¬ ∃ tape, V33.Guest.Boot.InputExecution bin text budget tape t.job.batch

def pending (audit : Local) (t : Trial K) (bin : ByteArray) (budget : Nat) : Prop :=
  Outstanding audit t.projection t.origin t.wire t.job bin budget

theorem covered (audit : Local) (t : Trial K) (code : GuestRun.Code)
    (text : ByteArray) (budget : Nat) (installed : Program code.image text)
    (bad : wrong t code.image text budget) :
    pending audit t code.image budget := by
  rcases reduction audit t.projection t.origin t.job code text budget installed bad.1 with
    left | ⟨tape,ok⟩
  · exact left
  · exact (bad.2 ⟨tape,((CoreStatus.replay_iff ..).mp ok).2.2⟩).elim

section Population
open scoped Classical
open Finset

variable {C : Type} {n : Nat}

/-- The events may overlap. All inequalities use the full population,
including points on which no receipt is accepted. -/
theorem slot_union (cs : Finset C) (events : Fin n → C → Prop) (price : Nat)
    (priced : ∀ i, Composition.Bound cs (events i) price) :
    Composition.Bound cs (fun x => ∃ i, events i x) (n * price) := by
  have amount : (∑ _i : Fin n, price) = n * price := by
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  rw [← amount]
  exact Composition.count_cover univ events (fun _ => price)
    (by rintro x _ ⟨i,hit⟩; exact ⟨i,mem_univ _,hit⟩) (fun i _ => priced i)

def componentPrice : Nat := Ledger.Sensitivity.component .none (Ledger.Sensitivity.maximum .none)
def memoryPrice : Nat := Ledger.SharedCharge.shared .fresh19
def room : Nat := 224888216992316412998

/-- No lookup work credit. The memory and WHIR assumptions still apply. -/
theorem allocation : 4095 * componentPrice + 10 * memoryPrice + room = 2^71 := by
  change Ledger.SharedCharge.total .none .fresh19 4095 10 + room = _
  exact (congrArg (fun k : Nat => k + room)
    Ledger.SharedCharge.no_lookup_credit_sums.2.2.1).trans (by decide +kernel)

/-- Anything outstanding and outside the supplied component and program
events is charged here. A missing projection is never silently discarded. -/
def uncovered (audit : Local) (trial : C → Trial K) (bin : ByteArray) (budget : Nat)
    (components : Fin 4095 → C → Prop) (programs : Fin 10 → C → Prop) (x : C) : Prop :=
  pending audit (trial x) bin budget ∧
    (¬ ∃ i, components i x) ∧ (¬ ∃ i, programs i x)

/-- Conditional classical count for the modeled receipt and guest.
Every slot needs an actual event bound, including all choices assigned
to it. The meter alone supplies none of these inequalities. -/
theorem receipt_138 (audit : Local) (trial : C → Trial K) (code : GuestRun.Code)
    (text : ByteArray) (budget : Nat) (installed : Program code.image text)
    (cs : Finset C) (live : cs.Nonempty)
    (components : Fin 4095 → C → Prop) (programs : Fin 10 → C → Prop)
    (component_bound : ∀ i, Composition.Bound cs (components i) componentPrice)
    (program_bound : ∀ i, Composition.Bound cs (programs i) memoryPrice)
    (residual : Composition.Bound cs
      (uncovered audit trial code.image budget components programs) room) :
    0 < cs.card ∧
      (cs.filter fun x => wrong (trial x) code.image text budget).card * 2^138 ≤ cs.card := by
  have both : Composition.Bound cs (fun x => (∃ i, components i x) ∨ (∃ i, programs i x))
      (4095 * componentPrice + 10 * memoryPrice) :=
    Composition.count_pair (fun _ _ h => h)
      (slot_union cs components componentPrice component_bound)
      (slot_union cs programs memoryPrice program_bound)
  have cost : Composition.Bound cs (fun x => wrong (trial x) code.image text budget)
      (4095 * componentPrice + 10 * memoryPrice + room) := by
    refine Composition.count_pair ?_ both residual
    intro x _ bad
    by_cases ha : ∃ i, components i x
    · exact .inl (.inl ha)
    by_cases hb : ∃ i, programs i x
    · exact .inl (.inr hb)
    exact .inr ⟨covered audit (trial x) code text budget installed bad,ha,hb⟩
  rw [allocation] at cost
  unfold Composition.Bound at cost
  refine ⟨card_pos.mpr live, Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < (2:Nat)^71)⟩
  rw [Nat.mul_assoc,← Nat.pow_add,show 138 + 71 = 209 by rfl,Nat.mul_comm cs.card]
  exact cost

end Population

#print axioms emits
#print axioms descend
#print axioms binding
#print axioms carried_app
#print axioms reduction
#print axioms covered
#print axioms slot_union
#print axioms allocation
#print axioms receipt_138

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreDescent
