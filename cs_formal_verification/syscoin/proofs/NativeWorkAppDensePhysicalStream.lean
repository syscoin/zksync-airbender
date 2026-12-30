import NativeWorkObservationWire
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseControl
import NativeWorkAppDenseDrawJoin
import NativeWorkAppDenseJobClock
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDensePhysicalPrefix

/-!
FF09. Stream observations.le32 against the standalone replay and advances.le32.
The incoming count includes starts, joins, digests and reports. The only
inputs to an arbiter are the absolute pre-step tick and the masked menu.
The comparison never determines which transition to take. In particular
a mismatch does not suppress later issues, completions or losing attempts.

The statements about bytes use the pure transitions of the file reader.
Provenance, completeness outside those bytes and prior commitment of an
arbiter require independent evidence. No schedule is learned from a log.

With the checked modules on LEAN_PATH, run

    lean -j1 --run inspect_physical_stream.lean APP PRODUCTS_FILE COMPONENT POLICY [--rows|--commands]

Use the same three paths as inspect_app_standalone_workers.lean.
The explicit comparison policy is first (registered fallback), last,
or alternate (first at even ticks, last at odd ticks). Custom pure
arbiters can call runFiles. Choose independently before observing responses.
No emitted worker field attests that choice. The optional modes include
all fifth races, with --commands also showing the entire erased stream.
Exit 0 means complete match, 1 complete mismatch, 2 incomplete, 3 input
or IO error. An incomplete diagnostic still needs a readable replay plan.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalStream

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job Pool State Holds)
open DenseDispatch (Command input concrete forget)
open DensePhysicalPrefix (Arbiter permit enabled authorize throughJoin)
open DenseParallelFifth (fifthRows)
open DenseBatchPosting (Returns Arrival)
open DenseFifthDelivery (baseView)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run

variable {js : List Job} {j : Job} {s u q : State} {o : Observation}
variable {os xs ys pre : List Observation} {ops : List Op} {p z : Pool}
variable {k t : Nat} {arb : Arbiter}
variable {bs st ev : List NC4.Sparse.Byte} {r : ObservationWire.Stream}

/-! Only races at the fifth job require an external choice. -/

structure Decision where
  tick : Nat
  menu : List Command
  actual : Command

def agrees (arb : Arbiter) (d : Decision) : Bool :=
  permit arb d.tick d.menu d.actual

def race (now : Nat) (pool : Pool) (op : Op) : List Decision :=
  let menu := enabled pool
  if menu.length ≤ 1 then [] else [⟨now,menu,forget op⟩]

def row (s : State) (o : Observation) : List Decision :=
  match s.status,o with
  | .active pool,.work op => if s.sid = 4 then race s.tick pool op else []
  | _,_ => []

theorem race_all (arb : Arbiter) (now : Nat) (pool : Pool) (op : Op) :
    (race now pool op).all (agrees arb) = permit arb now (enabled pool) (forget op) := by
  by_cases h : (enabled pool).length ≤ 1
  · simp [race,h,permit]
  · simp only [race,ite_eq_right h,List.all_cons,List.all_nil,Bool.and_true,agrees]

/-- Specification in occurrence order. Only successful transitions emit rows. -/
def decisions : State → List Observation → List Decision
  | _,[] => []
  | a,x::tail =>
    match DenseWorkers.advance a x with
    | none => []
    | some b => row a x ++ decisions b tail

theorem append_decisions (h : xs.foldlM DenseWorkers.advance s = some u)
    (ys : List Observation) :
    decisions s (xs ++ ys) = decisions s xs ++ decisions u ys := by
  induction xs generalizing s with
  | nil =>
    cases Option.some.inj h
    rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,one,more⟩ := h
    simp only [List.cons_append,decisions,one,ih more,List.append_assoc]

/-- A batch carries a reverse buffer. No job-length list survives a flush. -/
def record (a : State × List Decision) (x : Observation) : Option (State × List Decision) := do
  let b ← DenseWorkers.advance a.1 x
  return (b,(row a.1 x).reverse ++ a.2)

theorem record_fold (s : State) (os : List Observation) (acc : List Decision) :
    os.foldlM record (s,acc) =
      (os.foldlM DenseWorkers.advance s).map fun v => (v,(decisions s os).reverse ++ acc) := by
  induction os generalizing s acc with
  | nil => rfl
  | cons x tail ih =>
    cases h : DenseWorkers.advance s x with
    | none =>
      simp only [List.foldlM_cons,record,h,Bind.bind,Option.bind_none,Option.map_none]
    | some v =>
      simp only [List.foldlM_cons,record,h,Bind.bind,pure,Option.bind_some,ih,decisions,
        List.reverse_append,List.append_assoc]

structure Audit where
  worker : State
  agreed : Bool
  races : Nat

def boot (js : List Job) : State := {rest := js}

def beginAudit (js : List Job) : Audit := ⟨boot js,true,0⟩

def update (arb : Arbiter) (a : Audit) (v : State) (ds : List Decision) : Audit :=
  ⟨v,a.agreed && ds.all (agrees arb),a.races + ds.length⟩

def consume (arb : Arbiter) (a : Audit) (pos : Nat) (os : List Observation) :
    Option (Audit × List Decision) :=
  if a.worker.tick = pos then
    (os.foldlM record (a.worker,[])).map fun v =>
      (update arb a v.1 v.2.reverse,v.2.reverse)
  else none

variable {a b : Audit} {ds : List Decision}

theorem consume_eq (arb : Arbiter) (a : Audit) (t : Nat) (os : List Observation) :
    consume arb a t os =
      (DenseWorkers.chunk a.worker t os).map fun v =>
        (update arb a v (decisions a.worker os),decisions a.worker os) := by
  unfold consume DenseWorkers.chunk
  split
  · rw [record_fold]
    cases h : os.foldlM DenseWorkers.advance a.worker with
    | none => rfl
    | some v => simp only [Option.map_some,List.append_nil,List.reverse_reverse]
  · rfl

theorem consumed (h : consume arb a t os = some (b,ds)) :
    DenseWorkers.chunk a.worker t os = some b.worker ∧ ds = decisions a.worker os ∧
    b.agreed = (a.agreed && ds.all (agrees arb)) ∧ b.races = a.races + ds.length := by
  rw [consume_eq] at h
  obtain ⟨v,e,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  subst b
  subst ds
  exact ⟨e,rfl,rfl,rfl⟩

/-- The actual byte feed and incoming count are part of each step. -/
inductive Trace (arb : Arbiter) (js : List Job) :
    List NC4.Sparse.Byte → ObservationWire.Stream → Audit → Prop where
  | start : Trace arb js [] ObservationWire.initial (beginAudit js)
  | push {bs more r t a b ys ds} : Trace arb js bs r a →
      ObservationWire.feed r more = some (ys,t) →
      consume arb a r.count ys = some (b,ds) → Trace arb js (bs ++ more) t b

theorem segments (trace : Trace arb js bs r a) : DenseWorkers.Segments js bs r a.worker := by
  induction trace with
  | start => exact .start
  | push _ feed part ih => exact .push ih feed (consumed part).1

/-- A mismatch never removes a valid chunk from consideration. -/
theorem lift_segments (arb : Arbiter) (h : DenseWorkers.Segments js bs r u) :
    ∃ a, Trace arb js bs r a ∧ a.worker = u := by
  induction h with
  | start => exact ⟨beginAudit js,.start,rfl⟩
  | @push bs more r t s u ys _ feed part ih =>
    obtain ⟨a,tr,rfl⟩ := ih
    let ds := decisions a.worker ys
    refine ⟨update arb a u ds,.push (ds := ds) tr feed ?_,rfl⟩
    rewrite [consume_eq,part]
    rfl

theorem prefix_data (trace : Trace arb js bs r a) :
    ∃ os, ObservationWire.Reached bs os r ∧
      os.foldlM DenseWorkers.advance (boot js) = some a.worker ∧
      a.agreed = (decisions (boot js) os).all (agrees arb) ∧
      a.races = (decisions (boot js) os).length := by
  induction trace with
  | start => exact ⟨[],ObservationWire.empty,rfl,rfl,rfl⟩
  | @push bs more r t a b ys ds _ feed part ih =>
    obtain ⟨xs,prev,first,agree,count⟩ := ih
    obtain ⟨step,same,yes,num⟩ := consumed part
    refine ⟨xs ++ ys,(ObservationWire.feed_iff prev).mp feed,?_,?_,?_⟩
    · rw [List.foldlM_append]
      exact Option.bind_eq_some_iff.mpr ⟨_,first,(DenseWorkers.chunk_iff.mp step).2⟩
    · rw [append_decisions first,List.all_append,yes,same,agree]
    · rw [append_decisions first,List.length_append,num,same,count]

/-! A running comparison is equivalent to the earlier authorizer even
when the file ends in the middle of a job. -/

open DensePhysicalPrefix (seek start4)

def pending (arb : Arbiter) (j : Job) (s : State) (os : List Observation) : Bool :=
  match s.status with
  | .beginJob => if s.sid ≤ 4 then seek arb j s.tick os else true
  | .active pool =>
    if s.sid = 4 then DensePhysicalPrefix.inspect arb j s.tick pool os
    else if s.sid < 4 then seek arb j s.tick os else true
  | _ => if s.sid < 4 then seek arb j s.tick os else true

theorem pending_step (arb : Arbiter) (pos : js[4]? = some j) (held : Holds js s)
    (one : DenseWorkers.advance s o = some u) (os : List Observation) :
    pending arb j s (o::os) = ((row s o).all (agrees arb) && pending arb j u os) := by
  unfold DenseWorkers.advance at one
  split at one <;> try contradiction
  rename_i job tail rest
  have slot (id : s.sid = 4) : job = j := by
    have head : s.rest[0]? = some job := by rw [rest]; rfl
    rw [show s.rest = _ from held,List.getElem?_drop,Nat.add_zero,id,pos] at head
    exact (Option.some.inj head).symm
  split at one <;> try contradiction
  · rename_i i st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at one
    obtain ⟨_,h,eq⟩ := one
    split at h <;> try contradiction
    rename_i test
    have key : i = s.sid := beq_iff_eq.mp test
    subst i
    cases eq
    by_cases id : s.sid = 4
    · have same := slot id
      subst job
      simp [pending,row,st,id,seek,start4,show j.initial = (input j).initial from rfl]
    · have lt : s.sid ≤ 4 ↔ s.sid < 4 := by omega
      simp [pending,row,st,seek,start4,id,lt]
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨v,moved,eq⟩ := one
    have fields : u.status = .active v ∧ u.sid = s.sid ∧ u.tick = s.tick+1 := by
      cases op <;> cases eq <;> exact ⟨rfl,rfl,rfl⟩
    obtain ⟨live,id',now⟩ := fields
    by_cases id : s.sid = 4
    · have same := slot id
      rw [same,id] at moved
      simp only [pending,row,st,live,id',now,id,↓reduceIte,race_all,
        DensePhysicalPrefix.inspect,moved]
    · simp [pending,row,st,live,id',now,id,seek,start4]
  · rename_i pool i st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    by_cases id : s.sid = 4
    · simp [pending,row,st,id,DensePhysicalPrefix.inspect]
    · simp [pending,row,st,id,seek,start4]
  · rename_i i ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    simp [pending,row,st,seek,start4]
  · rename_i i st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    have next : s.sid+1 ≤ 4 ↔ s.sid < 4 := by omega
    simp [pending,row,st,seek,start4,next]

theorem comparison (arb : Arbiter) (pos : js[4]? = some j) (held : Holds js s)
    (steps : os.foldlM DenseWorkers.advance s = some u) :
    (decisions s os).all (agrees arb) = pending arb j s os := by
  induction os generalizing s with
  | nil => cases h : s.status <;> simp [decisions,pending,h,seek,DensePhysicalPrefix.inspect]
  | cons x tail ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨v,h,more⟩ := steps
    rw [pending_step arb pos held h,decisions,h]
    simp only [List.all_append,ih ((DenseWorkers.advances h).jobs js held) more]

theorem authorized (arb : Arbiter) (pos : js[4]? = some j)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u) :
    (decisions (boot js) os).all (agrees arb) = authorize arb js os := by
  rewrite [comparison (s := boot js) arb pos rfl steps,authorize,pos]
  rfl

/-- This theorem needs neither a completed frame at EOF nor an accepted
suffix. The outstanding tickets remain in the worker state. -/
theorem unfinished (pos : js[4]? = some j) (trace : Trace arb js bs r a) :
    ∃ os, ObservationWire.Reached bs os r ∧
      os.foldlM DenseWorkers.advance (boot js) = some a.worker ∧
      a.worker.tick = r.count ∧ a.agreed = authorize arb js os ∧
      (a.agreed = false → ∀ tail, authorize arb js (os ++ tail) = false) ∧
      a.worker.issued = (DenseWorkers.tickets 0 os).length ∧
      a.worker.passed = ((DenseWorkers.tickets 0 os).map fun x => x.2.passed.toNat).sum ∧
      ∃ out : Observed.Pending, out.map Prod.fst = os.flatMap DenseWorkers.finishedAt ∧
        (DenseWorkers.tickets 0 os).Perm (out ++ DenseWorkers.live a.worker) := by
  obtain ⟨os,reached,h,yes,_⟩ := prefix_data trace
  rw [authorized arb pos h] at yes
  obtain ⟨time,_,issues,hits,out,ends,bal⟩ := DenseWorkers.run h
  refine ⟨os,reached,h,?_,yes,fun bad => DensePhysicalPrefix.rejection_persists
    (yes.symm.trans bad),?_,?_,out,ends,?_⟩
  · exact time.trans ((Nat.zero_add _).trans reached.2.symm)
  · exact issues.trans (Nat.zero_add _)
  · exact hits.trans (Nat.zero_add _)
  · change (DenseWorkers.tickets 0 os ++ []).Perm _ at bal
    rwa [List.append_nil] at bal

/-! A row can be located in the original bytes by its absolute tick.
No search by value, or set conversion, is used to build the record list. -/

theorem locate {d : Decision} (steps : os.foldlM DenseWorkers.advance s = some u) :
    d ∈ decisions s os ↔ ∃ left x right v,
      os = left ++ x::right ∧ left.foldlM DenseWorkers.advance s = some v ∧ d ∈ row v x := by
  induction os generalizing s with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨left,x,right,v,e,_⟩
      cases left <;> simp at e
  | cons x tail ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨q,one,more⟩ := steps
    simp only [decisions,one,List.mem_append,ih more]
    constructor
    · rintro (here | ⟨left,y,right,v,e,h,m⟩)
      · exact ⟨[],x,tail,s,rfl,rfl,here⟩
      · refine ⟨x::left,y,right,v,by rewrite [e]; rfl,?_,m⟩
        rw [List.foldlM_cons]
        exact Option.bind_eq_some_iff.mpr ⟨_,one,h⟩
    · rintro ⟨left,y,right,v,e,h,m⟩
      cases left with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj e
        cases Option.some.inj h
        exact .inl m
      | cons z left =>
        rw [List.cons_append] at e
        obtain ⟨rfl,eq⟩ := List.cons.inj e
        simp only [List.foldlM_cons,Bind.bind,one,Option.bind_some] at h
        exact .inr ⟨left,y,right,v,eq,h,m⟩

theorem physical_row (dec : ObservationWire.decode bs = some os)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u) (d : Decision) :
    d ∈ decisions (boot js) os ↔
      ∃ v pool op, ObservationWire.At bs d.tick (.work op) ∧
        (os.take d.tick).foldlM DenseWorkers.advance (boot js) = some v ∧
        v.tick = d.tick ∧ v.sid = 4 ∧ v.status = .active pool ∧
        1 < (enabled pool).length ∧ d.menu = enabled pool ∧ d.actual = forget op := by
  rw [locate steps]
  constructor
  · rintro ⟨left,x,right,v,eq,h,m⟩
    unfold row at m
    split at m <;> try contradiction
    rename_i pool op st
    split at m <;> try contradiction
    rename_i id
    change d ∈ (if (enabled pool).length ≤ 1 then [] else [⟨v.tick,enabled pool,forget op⟩]) at m
    split at m <;> try contradiction
    rename_i many
    have same := List.mem_singleton.mp m
    subst d
    have time : v.tick = left.length := (DenseWorkers.run h).tick.trans (Nat.zero_add _)
    refine ⟨v,pool,op,(ObservationWire.at_iff dec).mpr ?_,?_,rfl,id,st,by omega,rfl,rfl⟩
    · change os[v.tick]? = _
      rw [time,eq,List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero]
    · change (os.take v.tick).foldlM _ _ = _
      rw [time,eq,List.take_left]
      exact h
  · rintro ⟨v,pool,op,atPos,h,time,id,st,many,menu,actual⟩
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp ((ObservationWire.at_iff dec).mp atPos)
    refine ⟨os.take d.tick,.work op,os.drop (d.tick+1),v,?_,h,?_⟩
    · conv => lhs; rw [← List.take_append_drop d.tick os,List.drop_eq_getElem_cons lt,eq]
    · simp only [row,st,id,↓reduceIte,race,ite_eq_right (Nat.not_le.mpr many),List.mem_singleton]
      rw [time,← menu,← actual]

/-! The length of the interval is computed from the reports and justified
by the cost invariant on each actual worker move. -/

def base (js : List Job) (k : Nat) := DenseJobClock.total (js.take k)

def joinCount (js : List Job) (k : Nat) (j : Job) :=
  base js k + DenseJobClock.work j + 2

def opOf : Observation → Option Op
  | .work op => some op
  | _ => none

def selectOps (js : List Job) (k : Nat) (j : Job) (os : List Observation) :=
  ((os.drop (base js k + 1)).take (DenseJobClock.work j)).filterMap opOf

def commands (js : List Job) (k : Nat) (j : Job) (os : List Observation) :=
  (selectOps js k j os).map forget

def jobScan (n : Nat) (j : Job) : Nat → Pool → List Op → Option Pool
  | _,pool,[] => if j.matches pool then some pool else none
  | i,pool,x::tail =>
    (DenseWorkers.move j n i pool x).bind fun v => jobScan n j (i+1) v tail

theorem job_length (valid : DenseJobClock.validPool j p.lanes)
    (h : jobScan k j t p ops = some z) :
    DenseJobClock.elapsed j p.lanes + ops.length = DenseJobClock.work j := by
  induction ops generalizing p t with
  | nil =>
    rw [jobScan] at h
    split at h <;> try contradiction
    rename_i ok
    exact DenseJobClock.settled ok
  | cons x tail ih =>
    rw [jobScan,Option.bind_eq_some_iff] at h
    obtain ⟨v,one,more⟩ := h
    obtain ⟨legal,eq⟩ := DenseJobClock.move_cost valid one
    have next := ih legal more
    rw [eq] at next
    rw [List.length_cons]
    omega

theorem fifth_scan (j : Job) (t : Nat) (p : Pool) (ops : List Op) :
    jobScan 4 j t p ops = DenseParallelFifth.scan j t p ops := by
  induction ops generalizing p t with
  | nil => rfl
  | cons x tail ih => simp only [jobScan,DenseParallelFifth.scan,ih]

/-- Generalization of the parallel fifth parser to every absolute slot. -/
theorem from_active {n : Nat} (rest : s.rest = j :: js) (mode : s.status = .active p)
    (id : s.sid = n) (past : n < u.sid)
    (run : os.foldlM DenseWorkers.advance s = some u) :
    ∃ ops z suffix,
      os = DenseParallelFifth.rows ops ++ .event (2*n) :: .digest (2*n) j.digest :: .event (2*n+1) :: suffix ∧
      jobScan n j s.tick p ops = some z := by
  induction os generalizing s p with
  | nil =>
    cases Option.some.inj run
    omega
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,one,tail⟩ := run
    obtain ⟨jobs,status,sid,now,issued,passed⟩ := s
    change jobs = j :: js at rest
    change sid = n at id
    subst jobs
    subst sid
    change status = .active p at mode
    subst status
    cases o <;> simp only [DenseWorkers.advance,Bind.bind,pure,guard,
      Option.bind_eq_some_iff] at one <;> try contradiction
    case work op =>
      obtain ⟨y,mv,eq⟩ := one
      have more : x.rest = j :: js ∧ x.status = .active y ∧ x.sid = n ∧
          x.tick = now+1 := by
        cases op <;> cases eq <;> exact ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨next,active,sid,time⟩ := more
      obtain ⟨ops,z,suffix,events,ok⟩ := ih next active sid tail
      refine ⟨op::ops,z,suffix,?_,?_⟩
      · rw [events]; rfl
      · rw [jobScan,mv,Option.bind_some]
        rw [time] at ok
        exact ok
    case event k =>
      obtain ⟨_,guarded,eq⟩ := one
      split at guarded <;> try contradiction
      rename_i test
      simp only [Bool.and_eq_true,beq_iff_eq] at test
      cases eq
      obtain ⟨b,bs,suffix,same,after⟩ := DenseWorkerJoin.following
        (s := ⟨j::js,.waitDigest,n,now+1,issued,passed⟩)
        rfl past tail
      change j :: js = b :: bs at same
      have head := (List.cons.inj same).1
      subst b
      change os = .digest (2*n) j.digest :: .event (2*n+1) :: suffix at after
      refine ⟨[],p,suffix,?_,?_⟩
      · rw [test.1,after]; rfl
      · rw [jobScan,ite_eq_left test.2]

theorem from_start {n : Nat} (rest : s.rest = j :: js) (mode : s.status = .beginJob)
    (id : s.sid = n) (past : n < u.sid)
    (run : os.foldlM DenseWorkers.advance s = some u) :
    ∃ ops z suffix,
      os = .start n :: (DenseParallelFifth.rows ops ++ .event (2*n) :: .digest (2*n) j.digest :: .event (2*n+1) :: suffix) ∧
      jobScan n j (s.tick+1) (input j).initial ops = some z := by
  cases os with
  | nil => cases Option.some.inj run; omega
  | cons o os =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,one,tail⟩ := run
    obtain ⟨jobs,status,sid,now,issued,passed⟩ := s
    change jobs = j :: js at rest
    change sid = n at id
    subst jobs
    subst sid
    change status = .beginJob at mode
    subst status
    cases o <;> simp only [DenseWorkers.advance,Bind.bind,pure,guard,
      Option.bind_eq_some_iff] at one <;> try contradiction
    obtain ⟨_,guarded,eq⟩ := one
    split at guarded <;> try contradiction
    rename_i test
    cases eq
    obtain ⟨ops,z,suffix,events,ok⟩ := from_active
      (n := n) (s := ⟨j::js,.active j.initial,n,now+1,issued,passed⟩)
      (j := j) (js := js) (p := j.initial) rfl rfl rfl past tail
    exact ⟨ops,z,suffix,by rw [beq_iff_eq.mp test,events],ok⟩

theorem boundary (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (past : k < u.sid) :
    ∃ left tail v, os = left ++ tail ∧
      left.foldlM DenseWorkers.advance (boot js) = some v ∧
      v.sid = k ∧ v.status = .beginJob ∧ tail.foldlM DenseWorkers.advance v = some u := by
  cases k with
  | zero => exact ⟨[],os,boot js,rfl,rfl,rfl,rfl,steps⟩
  | succ i =>
    obtain ⟨xs,ys,v,w,eq,h,_,jump,id,mode,last⟩ :=
      DenseWorkerStop.boundary (k := i) steps (Nat.zero_le i) (by omega)
    refine ⟨xs ++ [.event (2*i+1)],ys,w,?_,?_,id,mode,last⟩
    · rw [eq,List.append_assoc,List.cons_append,List.nil_append]
    · rw [List.foldlM_append]
      refine Option.bind_eq_some_iff.mpr ⟨_,h,?_⟩
      rw [List.foldlM_cons]
      exact Option.bind_eq_some_iff.mpr ⟨_,jump,rfl⟩

theorem base_eq (early : pre.foldlM DenseWorkers.advance (boot js) = some q)
    (id : q.sid = k) (idle : q.status = .beginJob) : pre.length = base js k := by
  have info := DenseWorkers.run early
  have time : q.tick = pre.length := info.tick.trans (Nat.zero_add _)
  have rest : q.rest = js.drop k := by rw [← id]; exact info.jobs js rfl
  obtain ⟨d,h,cost,_⟩ := DenseJobClock.scan (b := 0) early rfl
  simp only [DenseJobClock.clock,idle] at h
  change 0 + DenseJobClock.total js = d + DenseJobClock.total q.rest at cost
  have part : base js k + DenseJobClock.total (js.drop k) = DenseJobClock.total js := by
    simp only [base,DenseJobClock.total]
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  rw [rest,← part] at cost
  omega

def Layout (os pre : List Observation) (k : Nat) (j : Job) (ops : List Op) :=
  ∃ tail, os = pre ++ .start k :: (DenseParallelFifth.rows ops ++
    .event (2*k) :: .digest (2*k) j.digest :: .event (2*k+1) :: tail)

theorem select_eq (layout : Layout os pre k j ops)
    (front : pre.length = base js k) (size : ops.length = DenseJobClock.work j) :
    os.take (base js k) = pre ∧ selectOps js k j os = ops := by
  obtain ⟨tail,h⟩ := layout
  have inv : (DenseParallelFifth.rows ops).filterMap opOf = ops := by
    clear h size
    induction ops with
    | nil => rfl
    | cons x xs ih =>
      change x :: (DenseParallelFifth.rows xs).filterMap opOf = x::xs
      rw [ih]
  have len : (DenseParallelFifth.rows ops).length = DenseJobClock.work j := by rw [DenseParallelFifth.rows,List.length_map,size]
  constructor
  · rw [← front,h,List.take_left]
  · rw [selectOps,← front,h,← List.drop_drop,List.drop_left,← len]
    change ((DenseParallelFifth.rows ops ++ _).take (DenseParallelFifth.rows ops).length).filterMap opOf = _
    rw [List.take_left]
    exact inv

/-- The position is supplied only by the array lookup. There is no
assumed split, scan, oracle behavior or choice of scheduler. -/
theorem interval (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (pos : js[k]? = some j) (past : k < u.sid) :
    let left := os.take (base js k)
    let body := selectOps js k j os
    Layout os left k j body ∧ left.length = base js k ∧ body.length = DenseJobClock.work j ∧
      ∃ v z, left.foldlM DenseWorkers.advance (boot js) = some v ∧
        v.sid = k ∧ v.status = .beginJob ∧
        jobScan k j (left.length+1) (input j).initial body = some z := by
  obtain ⟨left,tail,v,h,first,id,mode,last⟩ := boundary steps past
  have info := DenseWorkers.run first
  have time : v.tick = left.length := info.tick.trans (Nat.zero_add _)
  have head : v.rest[0]? = some j := by
    rw [show v.rest = js.drop v.sid from info.jobs js rfl,List.getElem?_drop,id]
    exact pos
  obtain ⟨jobs,rest⟩ : ∃ jobs, v.rest = j :: jobs := by
    cases eq : v.rest with
    | nil => rw [eq] at head; contradiction
    | cons y jobs =>
      rw [eq] at head
      have same : y = j := Option.some.inj head
      exact ⟨jobs,by rw [same]⟩
  obtain ⟨ops,z,suffix,events,ok⟩ := from_start rest mode id past last
  rw [time] at ok
  have layout : Layout os left k j ops := ⟨suffix,by rw [h,events]⟩
  have front := base_eq first id mode
  have size : ops.length = DenseJobClock.work j := by
    have len := job_length (p := j.initial) (DenseJobClock.initial j).1 ok
    rw [(DenseJobClock.initial j).2,Nat.zero_add] at len
    exact len
  obtain ⟨eq,body⟩ := select_eq layout front size
  dsimp only
  rw [eq,body]
  exact ⟨layout,front,size,v,z,first,id,mode,ok⟩

/-- Even a second valid decomposition with a different proposed prefix
and a different proposed body returns the same raw rows and commands. -/
theorem unique (layout : Layout os pre k j ops)
    (early : pre.foldlM DenseWorkers.advance (boot js) = some q)
    (id : q.sid = k) (idle : q.status = .beginJob)
    (scan : jobScan k j (pre.length+1) (input j).initial ops = some z) :
    os.take (base js k) = pre ∧ selectOps js k j os = ops ∧
      commands js k j os = ops.map forget := by
  have size := job_length (p := j.initial) (DenseJobClock.initial j).1 scan
  rw [(DenseJobClock.initial j).2,Nat.zero_add] at size
  obtain ⟨front,body⟩ := select_eq layout (base_eq early id idle) size
  exact ⟨front,body,congrArg (List.map forget) body⟩

theorem timed {count : Nat}
    (clock : DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) count =
      some (DenseJobClock.stamps 0 js))
    (layout : Layout os pre k j ops) (front : pre.length = base js k)
    (size : ops.length = DenseJobClock.work j) :
    DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) (2*k) = joinCount js k j ∧
    DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) (2*k+1) =
      base js k + DenseJobClock.ticks j := by
  obtain ⟨tail,h⟩ := layout
  let part := pre ++ .start k :: DenseParallelFifth.rows ops
  have cut : os = part ++ .event (2*k) :: .digest (2*k) j.digest :: .event (2*k+1) :: tail := by
    simp only [part,List.append_assoc,List.cons_append,h]
  have last : os = (part ++ [.event (2*k),.digest (2*k) j.digest]) ++ .event (2*k+1) :: tail := by
    simp only [cut,List.append_assoc,List.cons_append,List.nil_append]
  rw [DenseDrawJoin.markerAfter clock cut,DenseDrawJoin.markerAfter clock last]
  simp only [part,DenseParallelFifth.rows,List.length_append,List.length_cons,List.length_nil,List.length_map,
    front,size,joinCount,DenseJobClock.ticks]
  constructor <;> omega

/-! Restrict the job queue while preserving the state accumulated so far. -/

def clip (k : Nat) (s : State) : State := {s with rest := s.rest.take (k - s.sid)}

theorem clip_step (lt : s.sid < k) (ok : DenseWorkers.advance s o = some u) :
    DenseWorkers.advance (clip k s) o = some (clip k u) := by
  have len : k - s.sid = (k - (s.sid+1)) + 1 := by omega
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  split at ok <;> try contradiction
  · rename_i i st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,eq⟩ := ok
    cases eq
    simp only [DenseWorkers.advance,clip,len,rest,List.take_succ_cons,st,Bind.bind,h,
      Option.bind_some,pure]
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,eq⟩ := ok
    cases op <;> cases eq <;>
      simp only [DenseWorkers.advance,clip,len,rest,List.take_succ_cons,st,Bind.bind,h,
        Option.bind_some,pure]
  · rename_i pool i st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,eq⟩ := ok
    cases eq
    simp only [DenseWorkers.advance,clip,len,rest,List.take_succ_cons,st,Bind.bind,h,
      Option.bind_some,pure]
  · rename_i i ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,eq⟩ := ok
    cases eq
    simp only [DenseWorkers.advance,clip,len,rest,List.take_succ_cons,st,Bind.bind,h,
      Option.bind_some,pure]
  · rename_i i st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,eq⟩ := ok
    cases eq
    simp only [DenseWorkers.advance,clip,len,rest,List.take_succ_cons,st,Bind.bind,h,
      Option.bind_some,pure]

theorem clip_run (steps : os.foldlM DenseWorkers.advance s = some u)
    (idle : u.status = .beginJob) :
    os.foldlM DenseWorkers.advance (clip u.sid s) = some (clip u.sid u) := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj steps
    rfl
  | cons x tail ih =>
    have lt := DenseFifthDelivery.strictly_before steps (by simp) idle
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨v,one,more⟩ := steps
    rw [List.foldlM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨_,clip_step lt one,ih more⟩

theorem join_take (layout : Layout os pre 4 j ops)
    (front : pre.length = base js 4) (size : ops.length = DenseJobClock.work j) :
    os.take (joinCount js 4 j) = throughJoin pre ops := by
  obtain ⟨tail,h⟩ := layout
  have eq : os = throughJoin pre ops ++ .digest 8 j.digest :: .event 9 :: tail := by
    rw [h]
    simp only [throughJoin,List.append_assoc,List.cons_append,List.nil_append]
  have len : (throughJoin pre ops).length = joinCount js 4 j := by
    simp only [throughJoin,DenseParallelFifth.rows,List.length_append,List.length_cons,List.length_nil,
      List.length_map,front,size,joinCount]
    omega
  rw [← len,eq,List.take_left]

/-- Restriction works also for a file cut exactly at Verification 8.
No digest, report or later job is needed by the restricted replay. -/
theorem clipped (early : pre.foldlM DenseWorkers.advance (boot js) = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob) :
    pre.foldlM DenseWorkers.advance (boot (js.take 4)) = some (clip 4 q) := by
  have h := clip_run early idle
  rw [id] at h
  exact h

/-- Everything needed for the physical worker side of through_join. -/
structure Cut (js : List Job) (j : Job) (pre : List Observation) (ops : List Op) : Prop where
  pos : js[4]? = some j
  early : ∃ q, pre.foldlM DenseWorkers.advance (boot (js.take 4)) = some q ∧
    q.sid = 4 ∧ q.status = .beginJob
  scan : ∃ z, DenseParallelFifth.scan j (pre.length+1) (input j).initial ops = some z

/-- The decision list for a prefix is unchanged by any successful extension
whose first state is already waiting for the fifth digest. -/
theorem after_join (steps : os.foldlM DenseWorkers.advance s = some u)
    (late : 4 < s.sid ∨ (s.sid = 4 ∧
      (s.status = .waitDigest ∨ s.status = .waitReport))) : decisions s os = [] := by
  induction os generalizing s with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨v,one,more⟩ := steps
    have head : row s x = [] := by
      rcases late with lt | ⟨_,st | st⟩
      · cases h : s.status <;> cases x <;> simp [row,h,show s.sid ≠ 4 by omega]
      · simp [row,st]
      · simp [row,st]
    simp only [decisions,one,head,List.nil_append]
    apply ih more
    unfold DenseWorkers.advance at one
    split at one <;> try contradiction
    split at one <;> try contradiction
    · rename_i i st
      simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,eq⟩ := one
      cases eq
      exact .inl (late.resolve_right (by rw [st]; simp))
    · rename_i p op st
      simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,eq⟩ := one
      have lt := late.resolve_right (by rw [st]; simp)
      cases op <;> cases eq <;> exact .inl lt
    · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,eq⟩ := one
      cases eq
      exact late.imp_right (fun h => ⟨h.1,.inl rfl⟩)
    · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,eq⟩ := one
      cases eq
      exact late.imp_right (fun h => ⟨h.1,.inr rfl⟩)
    · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,eq⟩ := one
      cases eq
      left
      change 4 < s.sid+1
      omega

variable {f : DenseWhir.Fold} {tape ws : Words} {adv : DenseDrawOrder.Advances}

theorem plan_of_check (pass : DenseJobClock.check f tape st ev ws = some (js,adv)) :
    DenseWorkers.inputs f.s st ev = some js ∧
      DenseDrawWire.demand f tape ws = some adv ∧ adv.map Prod.fst = DenseJobClock.offsets js := by
  simp only [DenseJobClock.check,Bind.bind,pure,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨jobs,h,items,d,_,g,res⟩ := pass
  split at g <;> try contradiction
  rename_i match'
  cases res
  exact ⟨h,d,beq_iff_eq.mp match'⟩


/-! Show from the checked plan that ignoring races before slot four
loses no decisions, even if the worker stops in one of those slots. -/

theorem serial_bits (pass : DenseJobClock.check f tape st ev ws = some (js,adv))
    (pos : js[k]? = some j) (lt : k < 4) : j.key.bits ≤ 16 := by
  obtain ⟨finished,_,keys,_⟩ := DenseWorkers.inputs_index (plan_of_check pass).1
  simp only [DenseWhir.finished,Bool.and_eq_true,beq_iff_eq] at finished
  have widths : js.map (fun job => job.key.bits) = DenseWhir.widths := by
    rw [← finished.2,← keys,List.map_map]
    rfl
  have hit : (DenseWhir.widths.take 4)[k]? = some j.key.bits := by
    rw [← widths,List.getElem?_take_of_lt lt,List.getElem?_map,pos,Option.map_some]
  have small : (DenseWhir.widths.take 4).all (fun i => decide (i ≤ 16)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp small _ (List.mem_of_getElem? hit))

theorem lanes {op : Op} (mv : DenseWorkers.move j k t p op = some z) :
    z.lanes.length = p.lanes.length := by
  cases op with
  | complete ticket =>
    simp only [DenseWorkers.move,Bind.bind,pure,Option.bind_eq_some_iff] at mv
    obtain ⟨⟨_,_⟩,_,_,_,_,_,eq⟩ := mv
    cases eq
    simp only [List.length_set]
  | poll | publish | probe =>
    simp only [DenseWorkers.move,Bind.bind,pure,Option.bind_eq_some_iff] at mv
    obtain ⟨_,_,_,_,eq⟩ := mv
    cases eq
    simp only [List.length_set]

def Single (s : State) := s.sid < 4 → ∀ p, s.status = .active p → p.lanes.length = 1

theorem single_step (pass : DenseJobClock.check f tape st ev ws = some (js,adv))
    (held : Holds js s) (small : Single s)
    (step : DenseWorkers.advance s o = some u) : Single u := by
  unfold DenseWorkers.advance at step
  split at step <;> try contradiction
  rename_i job tail rest
  split at step <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,eq⟩ := step
    cases eq
    have pos : s.rest[0]? = some job := by rw [rest]; rfl
    rw [show s.rest = _ from held,List.getElem?_drop,Nat.add_zero] at pos
    intro lt pool live
    change DenseWorkers.Status.active job.initial = .active pool at live
    cases live
    simp [Job.initial,Job.size,serial_bits pass pos lt]
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨v,mv,eq⟩ := step
    have fields : u.status = .active v ∧ u.sid = s.sid := by
      cases op <;> cases eq <;> exact ⟨rfl,rfl⟩
    intro lt z live
    rw [fields.2] at lt
    rw [fields.1] at live
    cases live
    exact (lanes mv).trans (small lt pool st)
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,eq⟩ := step
    cases eq
    intro _ _ h
    contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,eq⟩ := step
    cases eq
    intro _ _ h
    contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,eq⟩ := step
    cases eq
    intro _ _ h
    contradiction

theorem no_early_race (pass : DenseJobClock.check f tape st ev ws = some (js,adv))
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (prior : u.sid < 4) (mode : u.status = .active p) :
    (enabled p).length ≤ 1 := by
  have keep {s : State} {xs : List Observation} (held : Holds js s) (start : Single s)
      (h : xs.foldlM DenseWorkers.advance s = some u) : Single u := by
    induction xs generalizing s with
    | nil =>
      cases Option.some.inj h
      exact start
    | cons x tail ih =>
      simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
      obtain ⟨v,one,more⟩ := h
      exact ih ((DenseWorkers.advances one).jobs js held) (single_step pass held start one) more
  have init : Single (boot js) := by intro _ _ h; contradiction
  have width := keep (s := boot js) rfl init steps prior p mode
  rw [DensePhysicalPrefix.masked,DenseEnabled.choices]
  exact (List.length_filterMap_le _ _).trans_eq (by rw [List.length_range,width])

/-- At each absolute position the erased command really steps the concrete
driver, reproducing that same observation and the exact read charge. -/
theorem driver_at (good : ∀ y ∈ js, DenseControl.Authorized y)
    (dec : ObservationWire.decode bs = some os)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (hit : ObservationWire.At bs t o) :
    ∃ v w, (os.take t).foldlM DenseWorkers.advance (boot js) = some v ∧
      v.tick = t ∧ DenseWorkers.advance v o = some w ∧ DenseControl.Match js v w o := by
  obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp ((ObservationWire.at_iff dec).mp hit)
  rw [← List.take_append_drop t os,List.drop_eq_getElem_cons lt,same,
    List.foldlM_append] at steps
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨v,h,w,one,_⟩ := steps
  have info := DenseWorkers.run h
  refine ⟨v,w,h,?_,one,DenseControl.transition good (info.jobs js rfl) one⟩
  rw [info.tick,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  exact Nat.zero_add _

theorem fifth_position (len : js.length = 36) : ∃ job, js[4]? = some job := by
  have lt : 4 < js.length := by omega
  exact ⟨_,List.getElem?_eq_getElem lt⟩

/-- The same bytes determine the worker fold, charges, rejected choices,
draw plan and even the indices of the non-winning occurrences. -/
theorem checked (pass : DenseJobClock.check f tape st ev ws = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    DenseWhir.matchEvents f.s st ev = true ∧ js.map Job.key = f.s.history.reverse ∧
    js.length = 36 ∧ DenseJobClock.total js = r.count ∧
    ∃ os, ObservationWire.decode bs = some os ∧
      os.foldlM DenseWorkers.advance (boot js) = some a.worker ∧
      DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) r.count =
        some (DenseJobClock.stamps 0 js) ∧
      adv = (DenseDrawClock.expand ((DenseDrawClock.events 0 os).map Prod.snd)).zip
        (DenseDrawPlan.inputs tape concrete (js.map Job.key)) ∧
      adv.length = 77 ∧ ws = adv.flatMap DenseDrawWire.frame ∧
      a.agreed = authorize arb js os ∧ a.races = (decisions (boot js) os).length ∧
      (DenseControl.expose js os concrete).records = os ∧
      (DenseControl.expose js os concrete).reads = os.flatMap (DenseControl.bill js) ∧
      (DenseControl.expose js os concrete).state = ⟨r.count,36,.idle⟩ ∧
      (∀ (i : Nat) (job : Job), js[i]? = some job → ∀ lane,
        os.countP (DenseWorkers.issuedBy i lane) = (job.lengths[lane]?).getD 0) ∧
      ∃ skipped : Finset Nat, skipped.card = a.worker.issued - 36 ∧
        ∀ i, i ∈ skipped ↔ i ∈ ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset ∧
          ¬ DenseWinners.IsWinner js os i := by
  have seg := segments trace
  have plan := (plan_of_check pass).1
  obtain ⟨matches',keys,len,total,os,dec,clock,items,count,words⟩ :=
    DenseJobClock.checked pass seg eof done
  obtain ⟨xs,wire,steps,agree,num⟩ := prefix_data trace
  have eq := (ObservationWire.finish_iff wire).mp eof
  rw [dec] at eq
  cases eq
  obtain ⟨job,pos⟩ := fifth_position len
  rw [authorized arb pos steps] at agree
  obtain ⟨other,same,records,reads,last,_,skipped⟩ := DenseControl.full plan seg eof done
  rw [dec] at same
  cases same
  exact ⟨matches',keys,len,total,os,dec,steps,clock,items,count,words,agree,num,records,reads,
    last,fun _ _ p => DenseWorkers.report_exact steps done len p,skipped⟩

/-- Extract the unique prefix through the join. The incoming state at
the cut is checked by advance. Its next required observation is a digest. -/
theorem fifth {count : Nat}
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u) (past : 4 < u.sid)
    (pos : js[4]? = some j)
    (clock : DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) count =
      some (DenseJobClock.stamps 0 js)) :
    let left := os.take (base js 4)
    let body := selectOps js 4 j os
    let n := joinCount js 4 j
    Cut js j left body ∧ os.take n = throughJoin left body ∧
      DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 8 = n ∧
      DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 9 = n+2 ∧
      decisions (boot js) os = decisions (boot js) (os.take n) ∧
      ∃ v, (os.take n).foldlM DenseWorkers.advance (boot js) = some v ∧
        v.tick = n ∧ v.sid = 4 ∧ v.status = .waitDigest := by
  intro left body n
  obtain ⟨layout,front,size,v,z,first,id,mode,scan⟩ := interval steps pos past
  rw [fifth_scan] at scan
  have cut : Cut js j left body :=
    ⟨pos,⟨clip 4 v,clipped first id mode,id,mode⟩,z,scan⟩
  obtain ⟨join,report⟩ := timed clock layout front size
  change DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 8 = n at join
  change DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 9 =
    base js 4 + DenseJobClock.ticks j at report
  refine ⟨cut,join_take layout front size,join,?_,?_⟩
  · exact report
  obtain ⟨xs,ys,w,eq,head,wait,sid,tail⟩ :=
    DenseWorkerJoin.cut (s := boot js) (k := 4) (.inl (by decide : 0 < 4)) past steps
  have split : os = xs ++ .event 8 :: ys := by
    rw [eq,List.append_assoc,List.cons_append,List.nil_append]
  have len : (xs ++ [Observation.event 8]).length = n := by
    rw [List.length_append]
    exact (DenseDrawJoin.markerAfter clock split).symm.trans join
  have atCut : os.take n = xs ++ [.event 8] := by rw [← len,eq,List.take_left]
  have time : w.tick = n := (DenseWorkers.run head).tick.trans ((Nat.zero_add _).trans len)
  rw [atCut]
  refine ⟨?_,w,head,time,sid,wait⟩
  rw [eq,append_decisions head,after_join tail (.inr ⟨sid,.inl wait⟩),List.append_nil]

/-- Byte-level joint check. This includes the negative direction, the
actual advance split (24 before Verification 8), and the clipped replay. -/
theorem stream (pass : DenseJobClock.check f tape st ev ws = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    ∃ os j, ObservationWire.decode bs = some os ∧
      os.foldlM DenseWorkers.advance (boot js) = some a.worker ∧
      let n := joinCount js 4 j
      let left := os.take (base js 4)
      let body := selectOps js 4 j os
      Cut js j left body ∧ os.take n = throughJoin left body ∧
      DenseDrawOrder.before n adv = adv.take 24 ∧
      (∃ rest, adv.map Prod.fst = List.replicate 24
        (DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 1) ++ (List.replicate 31 (n+2) ++ rest)) ∧
      decisions (boot js) os = decisions (boot js) (os.take n) ∧
      a.agreed = authorize arb js (throughJoin left body) ∧
      (a.agreed = true ↔ ∀ d ∈ decisions (boot js) os, agrees arb d = true) ∧
      ∃ v, (os.take n).foldlM DenseWorkers.advance (boot js) = some v ∧
        v.tick = n ∧ v.sid = 4 ∧ v.status = .waitDigest := by
  obtain ⟨_,_,len,_,os,dec,steps,clock,_⟩ := checked pass trace eof done
  obtain ⟨j,pos⟩ := fifth_position len
  have past : 4 < a.worker.sid := by rw [(DenseWorkers.closed done).2.2.1]; decide
  obtain ⟨cut,slice,join,report,same,w,h,time,sid,mode⟩ := fifth steps past pos clock
  have offsets := (plan_of_check pass).2.2
  have before := DenseDrawReceipt.earlier clock offsets
  rw [join] at before
  obtain ⟨rest,eq⟩ := DenseDrawReceipt.first (DenseJobClock.stamps 0 js)
  rw [report] at eq
  obtain ⟨xs,wire,_,agree,_⟩ := prefix_data trace
  have back := (ObservationWire.finish_iff wire).mp eof
  rw [dec] at back
  cases back
  refine ⟨os,j,dec,steps,?_⟩
  intro n left body
  refine ⟨cut,slice,before,⟨rest,offsets.trans eq⟩,same,?_,?_,w,h,time,sid,mode⟩
  · rw [agree,same,authorized arb pos h,slice]
  · rw [agree,List.all_eq_true]

theorem advance_fields {i : Nat} {item : Nat × Words}
    (pass : DenseJobClock.check f tape st ev ws = some (js,adv)) (pos : adv[i]? = some item) :
    ws[17*i]? = some (BitVec.ofNat 32 item.1) ∧
    (ws.drop (17*i+1)).take 8 = item.2 ∧
    (ws.drop (17*i+9)).take 8 = List.ofFn (concrete item.2) :=
  DenseDrawWire.atIndex (DenseDrawWire.accepted (plan_of_check pass).2.1).1 pos

/-- A physical race compares the very same enabled command used by
dispatch, including the absolute issue tick in each completion command. -/
theorem race_choice {d : Decision} (arb : Arbiter)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (member : d ∈ decisions (boot js) os) :
    1 < d.menu.length ∧ d.actual ∈ d.menu ∧
      (agrees arb d = true ↔ DenseParallelFifth.turn (arb d.tick d.menu) d.menu =
        .worker d.actual) := by
  obtain ⟨left,x,right,v,eq,h,m⟩ := (locate steps).mp member
  rw [eq,List.foldlM_append] at steps
  simp only [Bind.bind,h,Option.bind_some,List.foldlM_cons,Option.bind_eq_some_iff] at steps
  obtain ⟨w,one,_⟩ := steps
  unfold DenseWorkers.advance at one
  split at one <;> try contradiction
  split at one <;> try contradiction
  · rename_i i st
    simp [row,st] at m
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨z,moved,_⟩ := one
    obtain ⟨_,choose,_⟩ := DenseDispatch.reconstruct moved
    have mem : forget op ∈ enabled pool := by
      rw [DensePhysicalPrefix.masked]
      exact DenseEnabled.selected choose
    simp only [row,st] at m
    split at m <;> try contradiction
    simp only [race] at m
    split at m <;> try contradiction
    rename_i many
    have same := List.mem_singleton.mp m
    subst d
    exact ⟨Nat.lt_of_not_ge many,mem,DensePhysicalPrefix.permitted arb _ mem⟩
  · rename_i pool i st
    simp [row,st] at m
  · rename_i i words st
    simp [row,st] at m
  · rename_i i st
    simp [row,st] at m

/-- Use of the existing received and release theorems cannot silently
substitute any other physically valid slice. -/
theorem canonical {seed : Seed}
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (physical : DenseParallelFifth.Physical js os j pre ops seed) :
    os.take (base js 4) = pre ∧ selectOps js 4 j os = ops ∧
      commands js 4 j os = ops.map forget := by
  obtain ⟨tail,eq⟩ := physical.stream
  obtain ⟨z,h⟩ := physical.checked
  rw [eq,List.foldlM_append] at steps
  obtain ⟨v,early,later⟩ := Option.bind_eq_some_iff.mp steps
  rw [List.foldlM_cons] at later
  obtain ⟨_,one,_⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state one
  exact unique (k := 4) (z := z) ⟨tail,eq⟩ early id idle (by rw [fifth_scan]; exact h)

variable {v : View} {e ref calls reads actions : Words}

/-- At this point the owner view and proof can be just the ones read by
the standalone driver. No generated-wire or issued-packet hypothesis. -/
theorem received (replay : DenseWhir.replay v e ref tape calls reads actions = some f)
    (pass : DenseJobClock.check f tape st ev ws = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    ∃ os j, ObservationWire.decode bs = some os ∧
      let left := os.take (base js 4)
      let body := selectOps js 4 j os
      DenseParallelFifth.Physical js os j left body (DenseFramePath.pre v e tape) ∧
      DenseDispatch.key (input j) (DenseWinners.winner j) = DenseFramePath.request v e tape ∧
      j.key.lo = tape[9452]?.getD 0 ∧ j.key.hi = tape[9453]?.getD 0 ∧
      (∃ rs events, EventWire.checkPair st ev = some (rs,events) ∧
        DenseFrameRecord.Report v e tape rs events j) ∧
      (∀ target, ((DenseParallelFifth.rows body).map (DenseParallelFifth.hits target)).sum =
        ((DenseParallelFifth.rows body).map (DenseParallelFifth.publications target)).sum) ∧
      ∀ {m : Nat} (route : DenseParallelFifth.Route m),
        route.select = DensePhysicalPrefix.pick arb → ∀ hs,
          (a.agreed = true ↔ DenseParallelFifth.Selects route j hs
            (left.length+1) (input j).initial body) := by
  obtain ⟨session,verified⟩ := DenseReceived.extract replay
  obtain ⟨_,_,_,_,os,dec,steps,_,_,_,_,agree,_⟩ := checked pass trace eof done
  obtain ⟨job,left,ops,physical,key,lo,hi,report,_⟩ :=
    DenseParallelFifth.received verified (plan_of_check pass).1 steps done
  obtain ⟨front,body,_⟩ := canonical steps physical
  refine ⟨os,job,dec,?_⟩
  dsimp only
  rw [front,body]
  refine ⟨physical,key,lo,hi,report,DenseParallelFifth.physical_successes physical,?_⟩
  intro m route sel hs
  rw [agree]
  exact DensePhysicalPrefix.authorization sel steps physical hs

open DenseKeptWire (wire)
open DenseMixTrace (posted)
open DenseAffineBase (leaves)
variable {jobs : Masks.Jobs} {contest : DenseContest.Policy} {pkt : DenseSqueeze.Packet}

private theorem generatedAt (fuel : Nat) (bound : fuel = DenseBatchPosting.budget) (m : Nat) (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (room : 192 ≤ m+10)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (replay : DenseWhir.replay (baseView jobs v) e ref (wire jobs contest v e ++ ys)
      calls reads actions = some f)
    (pass : DenseJobClock.check f (wire jobs contest v e ++ ys) st ev ws = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    let b := DenseBatchPosting.config jobs v e false concrete
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick arb)
    ∃ os j receipt frame keys, ObservationWire.decode bs = some os ∧
      let left := os.take (base js 4)
      let body := selectOps js 4 j os
      let xs := DenseBatchPosting.rows b concrete receipt keys
      let y := DenseMix.run ctl.policy fuel DenseMix.boot concrete
      Returns b concrete receipt ∧ Arrival m b concrete receipt frame keys ∧
      Cut js j left body ∧ left = xs.flatMap DenseMixTrace.events ∧ frame.records = left ∧
      ctl.policy frame.history = .worker (.launch (input j)) ∧
      (a.agreed = true ↔ posted ctl.policy js (xs ++ fifthRows body) DenseMix.boot) ∧
      (a.agreed = true →
        DenseParallelFifth.Delivered ctl frame js j body ∧
        y.value.records = os.take (joinCount js 4 j) ∧
        y.log = DenseBatchPosting.log b concrete receipt ++ DenseParallelFifth.bill js body) := by
  intro b ctl
  obtain ⟨session,h⟩ := DenseReceived.extract replay
  have plan := (plan_of_check pass).1
  obtain ⟨os,job,dec,steps,cut,slice,_,_,_,agree,_⟩ := stream pass trace eof done
  obtain ⟨receipt,frame,keys,w,path,seen,_,_,_,fits,_,slot,_⟩ :=
    DenseBatchPosting.receipt eight top room issued ys h plan false (DensePhysicalPrefix.pick arb)
  have good : ∀ y ∈ js.take 4, DenseControl.Authorized y :=
    fun y hy => DenseControl.admitted plan steps done y (List.mem_of_mem_take hy)
  have seed : (DenseBatchPosting.output b concrete receipt).2 = session.opening.s.seed :=
    congrArg Prod.snd (Option.some.inj (path.actual.symm.trans seen))
  have cfg : input job = DenseParallelFifth.spec (DenseBatchPosting.output b concrete receipt).2 := by
    rw [DenseBatchPosting.Slot,List.getElem?_map,cut.pos,Option.map_some] at slot
    rw [seed]
    exact Option.some.inj slot
  obtain ⟨q,early,id,idle⟩ := cut.early
  obtain ⟨z,scan⟩ := cut.scan
  obtain ⟨same,records,_,cmd,post,give⟩ :=
    DensePhysicalPrefix.through_joinAt fuel
      (by rw [bound]; exact DenseBatchPosting.room_for_fifth path w)
      arb w path fits good early id idle cut.pos cfg scan
  refine ⟨os,job,receipt,frame,keys,dec,?_⟩
  intro left body xs y
  refine ⟨w,path,cut,same,records,cmd,?_,?_⟩
  · rw [agree]
    exact post
  · intro yes
    obtain ⟨sent,out,_,bill,_⟩ := give (agree.symm.trans yes)
    exact ⟨sent,out.trans slice.symm,bill⟩

/-- Specialize the physical-prefix theorem. Prior generation is isolated
here. The executable worker test does not require these prior facts. -/
theorem generated (m : Nat) (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (room : 192 ≤ m+10)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (replay : DenseWhir.replay (baseView jobs v) e ref (wire jobs contest v e ++ ys)
      calls reads actions = some f)
    (pass : DenseJobClock.check f (wire jobs contest v e ++ ys) st ev ws = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    let b := DenseBatchPosting.config jobs v e false concrete
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick arb)
    ∃ os j receipt frame keys, ObservationWire.decode bs = some os ∧
      let left := os.take (base js 4)
      let body := selectOps js 4 j os
      let xs := DenseBatchPosting.rows b concrete receipt keys
      let y := DenseMix.run ctl.policy DenseBatchPosting.budget DenseMix.boot concrete
      Returns b concrete receipt ∧ Arrival m b concrete receipt frame keys ∧
      Cut js j left body ∧ left = xs.flatMap DenseMixTrace.events ∧ frame.records = left ∧
      ctl.policy frame.history = .worker (.launch (input j)) ∧
      (a.agreed = true ↔ posted ctl.policy js (xs ++ fifthRows body) DenseMix.boot) ∧
      (a.agreed = true →
        DenseParallelFifth.Delivered ctl frame js j body ∧
        y.value.records = os.take (joinCount js 4 j) ∧
        y.log = DenseBatchPosting.log b concrete receipt ++ DenseParallelFifth.bill js body) := by
  exact generatedAt DenseBatchPosting.budget rfl m top eight room issued ys replay pass trace eof done

/-- Registered, logged-cap caller on the same received bytes. Agreement
is a result tested by the stream. The implication is vacuous on mismatch,
while checked, stream and received retain the evidence on that branch. -/
theorem registered (m : Nat) (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (room : 192 ≤ m+10)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (replay : DenseWhir.replay (baseView jobs v) e ref (wire jobs contest v e ++ ys)
      calls reads actions = some f)
    (pass : DenseJobClock.check f (wire jobs contest v e ++ ys) st ev ws = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    let b := DenseBatchPosting.config jobs v e false concrete
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick arb)
    let header := DenseLookup.header b.v e
    ∃ os, ObservationWire.decode bs = some os ∧
      (a.agreed = true → ∃ receipt frame keys job ops,
        let xs := DenseBatchPosting.rows b concrete receipt keys
        let front := xs ++ fifthRows ops
        Returns b concrete receipt ∧ Arrival m b concrete receipt frame keys ∧
        DenseFifthDelivery.Delivery ctl xs js job ops DenseBatchPosting.budget os ∧
        (∀ n,
          let rs := DenseFifthDelivery.recordRows front job concrete n
          let out := DensePhysicalPrefix.run arb m n jobs v e concrete
          out.log = (DenseDepot.build (leaves jobs) concrete).log ++
            (.full header (concrete header) :: rs.flatMap (DenseMixTrace.bill js)) ∧
          out.value.records = rs.flatMap DenseMixTrace.events ∧
          ∃ tail, os = out.value.records ++ .start 5 :: tail)) := by
  intro b ctl header
  obtain ⟨session,h⟩ := DenseReceived.extract replay
  obtain ⟨_,_,_,_,os,dec,steps,_,_,_,_,agree,_⟩ := checked pass trace eof done
  exact ⟨os,dec,fun yes => DensePhysicalPrefix.registered arb m top eight room issued ys h
    (plan_of_check pass).1 steps done (agree.symm.trans yes)⟩

/-! File-facing checks. The product is the seventh 192-word element in
the reduced products file. The owner and component have separate reports. -/

structure Sources where
  owner : Words
  appStarts : Words
  appEvents : Words
  challenges : Words
  products : Words
  tape : Words
  calls : Words
  reads : Words
  actions : Words
  starts : Words
  events : Words
  advances : Words

def reference (src : Sources) : Words := (src.products.drop (192*6)).take 192

def readPlan (src : Sources) : Option (List Job × DenseDrawOrder.Advances) := do
  let owner ← App.decode src.owner
  let st := NC4.Sparse.bytesOf src.appStarts
  let ev := NC4.Sparse.bytesOf src.appEvents
  let run ← App.readRun st ev
  guard (App.checkedDraw (App.seed owner) run st ev src.challenges)
  guard (Masks.TopOK owner.tops)
  let fold ← DenseWhir.replay owner src.challenges (reference src) src.tape
    src.calls src.reads src.actions
  DenseJobClock.check fold src.tape (NC4.Sparse.bytesOf src.starts)
    (NC4.Sparse.bytesOf src.events) src.advances

theorem read_plan {src : Sources} (ok : readPlan src = some (js,adv)) :
    ∃ owner run fold, App.decode src.owner = some owner ∧
      App.readRun (NC4.Sparse.bytesOf src.appStarts) (NC4.Sparse.bytesOf src.appEvents) =
        some run ∧
      App.checkedDraw (App.seed owner) run (NC4.Sparse.bytesOf src.appStarts)
        (NC4.Sparse.bytesOf src.appEvents) src.challenges = true ∧
      Masks.TopOK owner.tops = true ∧
      DenseWhir.replay owner src.challenges (reference src) src.tape
        src.calls src.reads src.actions = some fold ∧
      DenseJobClock.check fold src.tape (NC4.Sparse.bytesOf src.starts)
        (NC4.Sparse.bytesOf src.events) src.advances = some (js,adv) := by
  simp only [readPlan,Bind.bind,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨owner,dec,run,read,_,draw,_,top,fold,replay,check⟩ := ok
  split at draw <;> try contradiction
  rename_i test
  split at top <;> try contradiction
  rename_i high
  exact ⟨owner,run,fold,dec,read,test,high,replay,check⟩

/-- No view, fold, parsed observation, slot, split, scan, decision log,
or posted prefix is needed as an additional input. -/
theorem from_files {src : Sources} (ok : readPlan src = some (js,adv))
    (trace : Trace arb js bs r a) (eof : ObservationWire.finish r = true)
    (done : DenseWorkers.done a.worker r.count = true) :
    ∃ os job, ObservationWire.decode bs = some os ∧
      let left := os.take (base js 4)
      let body := selectOps js 4 job os
      let n := joinCount js 4 job
      Cut js job left body ∧ os.take n = throughJoin left body ∧
      DenseDrawOrder.before n adv = adv.take 24 ∧
      a.agreed = authorize arb js (os.take n) ∧
      (∀ d, d ∈ decisions (boot js) os ↔ ∃ v pool op,
        ObservationWire.At bs d.tick (.work op) ∧
        (os.take d.tick).foldlM DenseWorkers.advance (boot js) = some v ∧
        v.tick = d.tick ∧ v.sid = 4 ∧ v.status = .active pool ∧
        1 < (enabled pool).length ∧ d.menu = enabled pool ∧ d.actual = forget op) ∧
      (a.agreed = true ↔ ∀ d ∈ decisions (boot js) os,
        DenseParallelFifth.turn (arb d.tick d.menu) d.menu = .worker d.actual) := by
  obtain ⟨_,_,_,_,_,_,_,_,pass⟩ := read_plan ok
  obtain ⟨os,job,dec,steps,cut,slice,before,_,_,agree,all,_⟩ := stream pass trace eof done
  refine ⟨os,job,dec,?_⟩
  intro left body n
  refine ⟨cut,slice,before,agree.trans (congrArg (authorize arb js) slice.symm),
    physical_row dec steps,all.trans ?_⟩
  exact ⟨fun h d hd => (race_choice arb steps hd).2.2.mp (h d hd),
    fun h d hd => (race_choice arb steps hd).2.2.mpr (h d hd)⟩


/-! This is the pure transition called by the file loop, including the
records available for printing. Arbitrary byte subdivisions are allowed. -/

structure Transfer where
  batch : List Observation
  reader : ObservationWire.Stream
  audit : Audit
  emitted : List Decision

def process (arb : Arbiter) (r : ObservationWire.Stream) (a : Audit)
    (raw : List NC4.Sparse.Byte) : Option Transfer := do
  let (batch,next) ← ObservationWire.feed r raw
  let (b,log) ← consume arb a r.count batch
  return ⟨batch,next,b,log⟩

variable {raw : List NC4.Sparse.Byte} {out : Transfer}

theorem process_eq (ok : process arb r a raw = some out) :
    ObservationWire.feed r raw = some (out.batch,out.reader) ∧
    consume arb a r.count out.batch = some (out.audit,out.emitted) := by
  simp only [process,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨batch,next⟩,feed,⟨b,log⟩,part,eq⟩ := ok
  cases eq
  exact ⟨feed,part⟩

theorem emitted (prev : Trace arb js bs r a) (ok : process arb r a raw = some out) :
    Trace arb js (bs ++ raw) out.reader out.audit ∧
      ∃ os, ObservationWire.Reached bs os r ∧
        ObservationWire.Reached (bs ++ raw) (os ++ out.batch) out.reader ∧
        decisions (boot js) (os ++ out.batch) = decisions (boot js) os ++ out.emitted := by
  obtain ⟨feed,part⟩ := process_eq ok
  obtain ⟨os,wire,first,_⟩ := prefix_data prev
  refine ⟨.push prev feed part,os,wire,(ObservationWire.feed_iff wire).mp feed,?_⟩
  rw [append_decisions first,(consumed part).2.1]

def readChunks (arb : Arbiter) : ObservationWire.Stream → Audit →
    List (List NC4.Sparse.Byte) → Option (ObservationWire.Stream × Audit)
  | r,a,[] => some (r,a)
  | r,a,raw::tail => do
    let entry ← process arb r a raw
    readChunks arb entry.reader entry.audit tail

theorem read_chunks {chunks : List (List NC4.Sparse.Byte)} {t : ObservationWire.Stream}
    (prev : Trace arb js bs r a) (ok : readChunks arb r a chunks = some (t,b)) :
    Trace arb js (bs ++ chunks.flatten) t b := by
  induction chunks generalizing bs r a with
  | nil =>
    rw [readChunks] at ok
    cases ok
    rw [List.flatten_nil,List.append_nil]
    exact prev
  | cons raw tail ih =>
    simp only [readChunks,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,rest⟩ := ok
    rw [List.flatten_cons,← List.append_assoc]
    exact ih (emitted prev h).1 rest

/-- Pure complete-capture checker for arbitrary file chunks. Store only
the audit on success, including an explicit false verdict on mismatch.
File existence and the two filesystem completion flags are IO checks. -/
def checkCapture (arb : Arbiter) (src : Sources) (chunks : List (List NC4.Sparse.Byte)) :
    Option Audit := do
  let (jobs,_) ← readPlan src
  let (reader,audit) ← readChunks arb ObservationWire.initial (beginAudit jobs) chunks
  guard (ObservationWire.finish reader && DenseWorkers.done audit.worker reader.count)
  return audit

theorem capture {src : Sources} {chunks : List (List NC4.Sparse.Byte)}
    (ok : checkCapture arb src chunks = some a) :
    ∃ jobs adv reader, readPlan src = some (jobs,adv) ∧
      Trace arb jobs chunks.flatten reader a ∧ ObservationWire.finish reader = true ∧
      DenseWorkers.done a.worker reader.count = true := by
  simp only [checkCapture,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨jobs,items⟩,plan,⟨reader,audit⟩,stream,_,test,eq⟩ := ok
  split at test <;> try contradiction
  rename_i good
  cases eq
  exact ⟨jobs,items,reader,plan,read_chunks (.start (js := jobs)) stream,
    Bool.and_eq_true_iff.mp good⟩

/-- Only raw buffers and fixed policy enter this theorem. In particular
there is no trace or acceptance of a policy supplied by the caller. -/
theorem verdict {src : Sources} {chunks : List (List NC4.Sparse.Byte)}
    (ok : checkCapture arb src chunks = some a) :
    ∃ jobs adv os job, readPlan src = some (jobs,adv) ∧
      ObservationWire.decode chunks.flatten = some os ∧
      Cut jobs job (os.take (base jobs 4)) (selectOps jobs 4 job os) ∧
      DenseDrawOrder.before (joinCount jobs 4 job) adv = adv.take 24 ∧
      a.agreed = authorize arb jobs (os.take (joinCount jobs 4 job)) ∧
      (a.agreed = true ↔ ∀ d ∈ decisions (boot jobs) os,
        DenseParallelFifth.turn (arb d.tick d.menu) d.menu = .worker d.actual) := by
  obtain ⟨jobs,items,reader,plan,tr,eof,done⟩ := capture ok
  obtain ⟨os,job,dec,cut,_,before,agree,_,all⟩ := from_files plan tr eof done
  exact ⟨jobs,items,os,job,plan,dec,cut,before,agree,all⟩


/-- The command of every worker move, including a losing move, is at its
absolute byte-stream occurrence. Only the slot and ordinal are supplied. -/
theorem command_at {i : Nat}
    (dec : ObservationWire.decode bs = some os)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (pos : js[k]? = some j) (past : k < u.sid) (lt : i < DenseJobClock.work j) :
    ∃ op, (selectOps js k j os)[i]? = some op ∧
      (commands js k j os)[i]? = some (forget op) ∧
      ObservationWire.At bs (base js k + 1 + i) (.work op) := by
  obtain ⟨layout,front,size,_⟩ := interval steps pos past
  let body := selectOps js k j os
  let left := os.take (base js k)
  have small : i < body.length := by rw [show body.length = _ from size]; exact lt
  have atOp : body[i]? = some body[i] := List.getElem?_eq_getElem small
  refine ⟨body[i],atOp,?_,(ObservationWire.at_iff dec).mpr ?_⟩
  · change (body.map forget)[i]? = some (forget body[i])
    rw [List.getElem?_map,atOp,Option.map_some]
  · obtain ⟨suffix,eq⟩ := layout
    have index : base js k + 1 + i = left.length + (i+1) := by
      rw [show left.length = _ from front]; omega
    have bound : i < (DenseParallelFifth.rows body).length := by rw [DenseParallelFifth.rows,List.length_map]; exact small
    have value : (DenseParallelFifth.rows body)[i]? = some (.work body[i]) := by
      rw [DenseParallelFifth.rows,List.getElem?_map,atOp,Option.map_some]
    have here : os[left.length + (i+1)]? = some (.work body[i]) := by
      change os = left ++ .start k :: (DenseParallelFifth.rows body ++
        .event (2*k) :: .digest (2*k) j.digest :: .event (2*k+1) :: suffix) at eq
      rw [eq,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
        List.getElem?_cons_succ,List.getElem?_append_left bound]
      exact value
    rw [index]
    exact here

/-- The reader supplies every premise of the per-occurrence driver
correspondence, including the authorization of the actual job. -/
theorem every_command {src : Sources} {chunks : List (List NC4.Sparse.Byte)}
    (ok : checkCapture arb src chunks = some a) :
    ∃ jobs items os, readPlan src = some (jobs,items) ∧
      ObservationWire.decode chunks.flatten = some os ∧ jobs.length = 36 ∧
      ∀ k j, jobs[k]? = some j → ∀ i, i < DenseJobClock.work j →
        let t := base jobs k + 1 + i
        ∃ op v w, (selectOps jobs k j os)[i]? = some op ∧
          (commands jobs k j os)[i]? = some (forget op) ∧
          ObservationWire.At chunks.flatten t (.work op) ∧
          (os.take t).foldlM DenseWorkers.advance (boot jobs) = some v ∧
          v.tick = t ∧ DenseWorkers.advance v (.work op) = some w ∧
          DenseControl.Match jobs v w (.work op) := by
  obtain ⟨jobs,items,reader,plan,tr,eof,done⟩ := capture ok
  obtain ⟨_,_,_,_,_,_,_,_,pass⟩ := read_plan plan
  obtain ⟨_,_,len,_,os,dec,steps,_⟩ := checked pass tr eof done
  have good := DenseControl.admitted (plan_of_check pass).1 steps done
  refine ⟨jobs,items,os,plan,dec,len,?_⟩
  intro k job pos i lt t
  have past : k < a.worker.sid := by
    rw [(DenseWorkers.closed done).2.2.1,← len]
    exact (List.getElem?_eq_some_iff.mp pos).choose
  obtain ⟨op,actual,cmd,hit⟩ := command_at dec steps pos past lt
  obtain ⟨v,w,first,now,one,match'⟩ := driver_at good dec steps hit
  exact ⟨op,v,w,actual,cmd,hit,first,now,one,match'⟩


#print axioms race_all
#print axioms append_decisions
#print axioms record_fold
#print axioms consume_eq
#print axioms consumed
#print axioms segments
#print axioms lift_segments
#print axioms prefix_data
#print axioms pending_step
#print axioms comparison
#print axioms authorized
#print axioms unfinished
#print axioms locate
#print axioms physical_row
#print axioms job_length
#print axioms fifth_scan
#print axioms from_active
#print axioms from_start
#print axioms boundary
#print axioms base_eq
#print axioms select_eq
#print axioms interval
#print axioms unique
#print axioms timed
#print axioms clip_step
#print axioms clip_run
#print axioms join_take
#print axioms clipped
#print axioms after_join
#print axioms plan_of_check
#print axioms serial_bits
#print axioms lanes
#print axioms single_step
#print axioms no_early_race
#print axioms driver_at
#print axioms fifth_position
#print axioms checked
#print axioms fifth
#print axioms stream
#print axioms advance_fields
#print axioms race_choice
#print axioms canonical
#print axioms received
#print axioms generated
#print axioms registered
#print axioms read_plan
#print axioms from_files
#print axioms process_eq
#print axioms emitted
#print axioms read_chunks
#print axioms capture
#print axioms verdict
#print axioms command_at
#print axioms every_command
#print axioms process
#print axioms checkCapture

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalStream
