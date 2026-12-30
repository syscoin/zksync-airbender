import NativeWorkAppDenseWhir
import NativeWorkAppReplay

/-!
A streaming reader for the isolated deterministic two-core job. The GKR
and WHIR work checks are matched by absolute occurrence. Only bounded
worker state survives each chunk. A worker cannot see an issued value
until its original absolute completion ticket is consumed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkers
open RetainedEpilogue.Unified
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation Event Op)
open CPU.Bridge.Worker.Events (Phase)
open NC4.Sidecar (Word Words)
open NativeWorkSchedule (nonce limit rounds)
attribute [local irreducible] Blake.hashes Statement.hash

structure Job where
  key : DenseWhir.Work
  seed : Seed
  lengths : List Nat
  passing : List (Option Nat)
  digest : Words

def jobs : List DenseWhir.Work → List Event → Option (List Job)
  | [],[] => some []
  | w::ws,_ :: .search _ _ ns ps _ :: es => do
    let seed : Seed := ⟨w.pre.toArray⟩
    let digest := List.ofFn (Statement.workSeed seed w.lo w.hi)
    return ⟨w,seed,ns,ps,digest⟩ :: (← jobs ws es)
  | _,_ => none

def inputs (f : DenseWhir.State) (st ev : List NC4.Sparse.Byte) : Option (List Job) := do
  guard (DenseWhir.finished f)
  let (rows,events) ← EventWire.checkPair st ev
  guard (DenseWhir.linked 0 f.history.reverse rows events)
  jobs f.history.reverse events

structure Lane where
  phase : Phase
  count : Nat := 0
  hit : Option Nat := none

structure Pool where
  lanes : List Lane
  best : Nat := 2^64-1
  pending : Observed.Pending := []

def Job.size (j : Job) := if j.key.bits ≤ 16 then 1 else 2
def Job.cap (j : Job) := if j.key.bits ≤ 16 then limit else rounds 2 * 65536

def Job.resume (j : Job) (n : Nat) :=
  if n < j.cap then
    if j.key.bits ≤ 16 || n % 65536 != 0 then Phase.ready else .poll
  else .done

def Job.initial (j : Job) : Pool :=
  ⟨List.replicate j.size {phase := j.resume 0},2^64-1,[]⟩

def Job.matches (j : Job) (s : Pool) :=
  s.pending.isEmpty && s.lanes.all (fun w => decide (w.phase = .done)) &&
    s.lanes.map Lane.count == j.lengths && s.lanes.map Lane.hit == j.passing &&
    s.best == Statement.packedNonce j.key.lo j.key.hi

def valid (j : Job) (p : ProbePacket.Packet) (n : Nat) :=
  p.index < j.size && n < j.cap && p.value == nonce j.size p.index n &&
  p.raw == Statement.workSeed j.seed p.lo p.hi 0 &&
  p.passed == HashRead.passes p.raw j.key.bits

def move (j : Job) (sid t : Nat) (s : Pool) : Op → Option Pool
  | .poll k w base old => do
    let x ← s.lanes[w]?
    guard (k == sid && old == s.best && base == nonce j.size w x.count && decide (x.phase = .poll))
    let phase := if base < old then Phase.ready else .done
    return {s with lanes := s.lanes.set w {x with phase}}
  | .publish k w n old => do
    let x ← s.lanes[w]?
    guard (k == sid && old == s.best && x.hit == some n && decide (x.phase = .offer))
    return {s with lanes := s.lanes.set w {x with phase := .done}, best := min old n}
  | .probe k p => do
    let x ← s.lanes[p.index]?
    guard (k == sid && decide (x.phase = .ready) && Observed.idle p.index s.pending &&
      valid j p x.count)
    let row := Lane.mk (.busy t p.raw.toNat) (x.count+1) none
    return {s with lanes := s.lanes.set p.index row, pending := (t,p) :: s.pending}
  | .complete ticket => do
    let (p,live) ← Observed.pop ticket s.pending
    let x ← s.lanes[p.index]?
    guard (ticket < t && decide (x.phase = .busy ticket p.raw.toNat))
    let serial := j.key.bits ≤ 16
    let phase := if p.passed then (if serial then Phase.done else .offer) else j.resume x.count
    let best := if p.passed && serial then p.value else s.best
    let row := Lane.mk phase x.count (if p.passed then some p.value else none)
    return ⟨s.lanes.set p.index row,best,live⟩

inductive Status where
  | beginJob
  | active (s : Pool)
  | waitDigest
  | waitReport

structure State where
  rest : List Job
  status : Status := .beginJob
  sid : Nat := 0
  tick : Nat := 0
  issued : Nat := 0
  passed : Nat := 0

def advance (s : State) (o : Observation) : Option State := do
  let j::js := s.rest | none
  let next := {s with tick := s.tick+1}
  match s.status,o with
  | .beginJob,.start k =>
    guard (k == s.sid)
    return {next with status := .active j.initial}
  | .active pool,.work op =>
    let q ← move j s.sid s.tick pool op
    let z := {next with status := .active q}
    match op with
    | .probe _ p => return {z with issued := z.issued+1, passed := z.passed+p.passed.toNat}
    | _ => return z
  | .active pool,.event k =>
    guard (k == 2*s.sid && j.matches pool)
    return {next with status := .waitDigest}
  | .waitDigest,.digest k ws =>
    guard (k == 2*s.sid && ws == j.digest)
    return {next with status := .waitReport}
  | .waitReport,.event k =>
    guard (k == 2*s.sid+1)
    return {next with rest := js, status := .beginJob, sid := s.sid+1}
  | _,_ => none

def chunk (s : State) (pos : Nat) (xs : List Observation) :=
  if s.tick = pos then xs.foldlM advance s else none

def done (s : State) (count : Nat) : Bool :=
  match s.status with
  | .beginJob => s.rest.isEmpty && s.sid == 36 && s.tick == count
  | _ => false

open Observed (StartRow)
open ProbePacket (Packet)

def Bound (j : Job) (es : List Event) (k : Nat) :=
  j.seed = ⟨j.key.pre.toArray⟩ ∧
  j.digest = List.ofFn (Statement.workSeed j.seed j.key.lo j.key.hi) ∧
  ∃ seed bits n, es[2*k+1]? = some (.search seed bits j.lengths j.passing n)

theorem jobs_index {ws : List DenseWhir.Work} {es : List Event} {js : List Job}
    (ok : jobs ws es = some js) :
    js.map Job.key = ws ∧ ∀ k j, js[k]? = some j → Bound j es k := by
  induction ws generalizing es js with
  | nil =>
    cases es <;> simp [jobs] at ok
    subst js
    simp
  | cons w ws ih =>
    match es with
    | [] | [_] | _ :: .verification _ _ _ :: _ => simp [jobs] at ok
    | a :: .search seed bits ns ps n :: es =>
      simp only [jobs,Bind.bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨tail,h,eq⟩ := ok
      cases eq
      obtain ⟨keys,atPos⟩ := ih h
      refine ⟨by simp only [List.map_cons,keys],?_⟩
      intro k j hit
      cases k with
      | zero =>
        cases Option.some.inj hit
        exact ⟨rfl,rfl,seed,bits,n,rfl⟩
      | succ k =>
        obtain ⟨s,d,y,b,l,u⟩ := atPos k j hit
        refine ⟨s,d,y,b,l,?_⟩
        rw [show 2*k.succ+1 = 2*k+1+1+1 by omega]
        exact u

theorem inputs_index {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {js : List Job}
    (ok : inputs f st ev = some js) :
    DenseWhir.finished f = true ∧ DenseWhir.matchEvents f st ev = true ∧
    js.map Job.key = f.history.reverse ∧ js.length = 36 ∧
    ∃ rs es, EventWire.checkPair st ev = some (rs,es) ∧ rs.length = 36 ∧ es.length = 72 ∧
      ∀ k j, js[k]? = some j → Bound j es k ∧
        ∃ r a b, rs[k]? = some r ∧ es[2*k]? = some a ∧ es[2*k+1]? = some b ∧
          DenseWhir.recordOK (j.key,r,a,b) k = true := by
  simp only [inputs,Bind.bind,guard,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,h,⟨rs,es⟩,log,_,g,z⟩ := ok
  split at h <;> try contradiction
  rename_i done
  split at g <;> try contradiction
  rename_i link
  obtain ⟨keys,idx⟩ := jobs_index z
  have count := done
  simp only [DenseWhir.finished,Bool.and_eq_true,beq_iff_eq] at count
  have len : f.history.reverse.length = 36 := by
    rw [← List.length_map (f := DenseWhir.Work.bits),count.2,DenseWhir.sizes.2.1]
  obtain ⟨rows,events,atPos⟩ := DenseWhir.linked_at link
  rw [len] at rows events
  have matched : DenseWhir.matchEvents f st ev = true := by rw [DenseWhir.matchEvents,log]; exact link
  have size : js.length = 36 := by rw [← List.length_map (f := Job.key),keys,len]
  refine ⟨done,matched,keys,size,rs,es,log,rows,events,?_⟩
  intro k j hit
  have hr : f.history.reverse[k]? = some j.key := by
    rw [← keys,List.getElem?_map,hit]; rfl
  exact ⟨idx k j hit,by simpa only [Nat.zero_add] using atPos k j.key hr⟩

theorem valid_iff {j : Job} {p : Packet} {n : Nat} :
    valid j p n = true ↔
    p.index < j.size ∧ n < j.cap ∧ p.value = nonce j.size p.index n ∧
    p.raw = Statement.workSeed j.seed p.lo p.hi 0 ∧
    p.passed = HashRead.passes p.raw j.key.bits := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

theorem unique_coordinate {j : Job} {p q : Packet} {n m : Nat}
    (a : valid j p n = true) (b : valid j q m = true) (h : p.value = q.value) :
    p.index = q.index ∧ n = m := by
  obtain ⟨hp,_,x,_⟩ := valid_iff.mp a
  obtain ⟨hq,_,y,_⟩ := valid_iff.mp b
  exact NativeWorkSchedule.nonce_injective hp hq (x.symm.trans (h.trans y))

theorem issued_at {j : Job} {sid t k : Nat} {s q : Pool} {p : Packet}
    (ok : move j sid t s (.probe k p) = some q) :
    k = sid ∧ Observed.idle p.index s.pending = true ∧
    q.pending = (t,p) :: s.pending ∧
    ∃ x, s.lanes[p.index]? = some x ∧ x.phase = .ready ∧ valid j p x.count = true ∧
      q.lanes[p.index]? = some ⟨.busy t p.raw.toNat,x.count+1,none⟩ := by
  simp only [move,Bind.bind,guard,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨x,h,_,g,u⟩ := ok
  split at g <;> try contradiction
  rename_i e
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  cases u
  refine ⟨e.1.1.1,e.1.2,rfl,x,h,e.1.1.2,e.2,?_⟩
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).choose

/-- Ticket histories are specifications, never accumulated by the reader. -/
def live (s : State) : Observed.Pending :=
  match s.status with
  | .active pool => pool.pending
  | _ => []

def posted (tick : Nat) : Observation → Observed.Pending
  | .work (.probe _ p) => [(tick,p)]
  | _ => []

def finishedAt : Observation → List Nat
  | .work (.complete ticket) => [ticket]
  | _ => []

def Actions (tick : Nat) (before after : Observed.Pending) (o : Observation) : Prop :=
  ∃ out : Observed.Pending, out.map Prod.fst = finishedAt o ∧
    (posted tick o ++ before).Perm (out ++ after)

theorem move_pending {j : Job} {sid t : Nat} {s q : Pool} {op : Op}
    (ok : move j sid t s op = some q) : Actions t s.pending q.pending (.work op) := by
  cases op with
  | probe k p =>
    obtain ⟨_,_,new,_⟩ := issued_at ok
    exact ⟨[],rfl,by rw [new]; exact List.Perm.refl _⟩
  | complete k =>
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨p,tail⟩,h,_,_,_,_,u⟩ := ok
    cases u
    exact ⟨[(k,p)],rfl,Observed.pop_perm h⟩
  | poll | publish =>
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,u⟩ := ok
    cases u
    exact ⟨[],rfl,List.Perm.refl _⟩

def Holds (js : List Job) (s : State) := s.rest = js.drop s.sid

structure Step (s : State) (o : Observation) (u : State) : Prop where
  tick : u.tick = s.tick + 1
  jobs : ∀ js, Holds js s → Holds js u
  issued : u.issued = s.issued + (posted s.tick o).length
  passed : u.passed = s.passed + ((posted s.tick o).map fun p => p.2.passed.toNat).sum
  balance : Actions s.tick (live s) (live u) o

theorem advances {s u : State} {o : Observation} (ok : advance s o = some u) : Step s o u := by
  unfold advance at ok
  split at ok <;> try contradiction
  rename_i j js rest
  split at ok <;> try contradiction
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,u⟩ := ok
    cases u
    refine ⟨rfl,fun _ h => h,rfl,rfl,[],rfl,?_⟩
    simp only [live,st,Job.initial,posted,List.nil_append,List.Perm.refl]
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,u⟩ := ok
    have eq : live s = pool.pending := by rw [live,st]
    have bal := move_pending h
    cases op <;> cases u <;>
      exact ⟨rfl,fun _ a => a,rfl,by simp [posted],by rw [eq]; exact bal⟩
  · rename_i pool k st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,u⟩ := ok
    split at h <;> try contradiction
    rename_i ended
    simp only [Bool.and_eq_true,Job.matches,List.isEmpty_iff] at ended
    have empty : live s = [] := by rw [live,st]; exact ended.2.1.1.1.1
    cases u
    exact ⟨rfl,fun _ a => a,rfl,rfl,[],rfl,by rw [empty]; exact List.Perm.refl _⟩
  · rename_i k ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,u⟩ := ok
    cases u
    have empty : live s = [] := by rw [live,st]
    exact ⟨rfl,fun _ a => a,rfl,rfl,[],rfl,by rw [empty]; exact List.Perm.refl _⟩
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,u⟩ := ok
    cases u
    have empty : live s = [] := by rw [live,st]
    refine ⟨rfl,?_,rfl,rfl,[],rfl,by rw [empty]; exact List.Perm.refl _⟩
    intro all h
    change js = all.drop (s.sid+1)
    rw [← List.drop_drop,← show s.rest = _ from h,rest]
    rfl

def tickets : Nat → List Observation → Observed.Pending
  | _,[] => []
  | t,o::os => posted t o ++ tickets (t+1) os

theorem tickets_distinct (t : Nat) (os : List Observation) :
    (tickets t os |>.map Prod.fst).Nodup ∧
      ∀ k ∈ (tickets t os).map Prod.fst, t ≤ k := by
  induction os generalizing t with
  | nil => simp [tickets]
  | cons o os ih =>
    obtain ⟨uniq,later⟩ := ih (t+1)
    have one : posted t o = [] ∨ ∃ p, posted t o = [(t,p)] := by
      cases o with
      | work op => cases op <;> simp [posted]
      | _ => exact .inl rfl
    rw [tickets]
    rcases one with none | ⟨p,h⟩
    · rw [none,List.nil_append]
      exact ⟨uniq,fun k hk => Nat.le_of_succ_le (later k hk)⟩
    · rw [h,List.cons_append,List.nil_append,List.map_cons,List.nodup_cons]
      refine ⟨⟨fun hm => Nat.lt_irrefl t (later t hm),uniq⟩,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (later k hm)

structure Run (s u : State) (os : List Observation) : Prop where
  tick : u.tick = s.tick + os.length
  jobs : ∀ js, Holds js s → Holds js u
  issued : u.issued = s.issued + (tickets s.tick os).length
  passed : u.passed = s.passed + ((tickets s.tick os).map fun p => p.2.passed.toNat).sum
  balance : ∃ out : Observed.Pending, out.map Prod.fst = os.flatMap finishedAt ∧
    (tickets s.tick os ++ live s).Perm (out ++ live u)

theorem run {s u : State} {os : List Observation}
    (ok : os.foldlM advance s = some u) : Run s u os := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,fun _ h => h,rfl,rfl,[],rfl,List.Perm.refl _⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,a,b⟩ := ok
    obtain ⟨time,prefix1,count1,pass1,x,hx,bx⟩ := advances a
    obtain ⟨tail,prefix2,count2,pass2,y,hy,by'⟩ := ih b
    refine ⟨?_,fun js h => prefix2 js (prefix1 js h),?_,?_,x++y,?_,?_⟩
    · rw [tail,time,List.length_cons]; omega
    · rw [count2,time,count1,tickets,List.length_append,Nat.add_assoc]
    · rw [pass2,time,pass1,tickets,List.map_append,List.sum_append,Nat.add_assoc]
    · rw [List.map_append,hx,hy,List.flatMap_cons]
    · rw [tickets,← time,List.append_assoc,List.append_assoc]
      have swap := (List.perm_append_comm (l₁ := posted s.tick o)
        (l₂ := tickets q.tick os)).append_right (live s)
      rw [List.append_assoc,List.append_assoc] at swap
      refine swap.trans ((bx.append_left _).trans ?_)
      have swap' := (List.perm_append_comm (l₁ := tickets q.tick os)
        (l₂ := x)).append_right (live q)
      rw [List.append_assoc,List.append_assoc] at swap'
      exact swap'.trans (by'.append_left x)

theorem probe_position {s u : State} {js : List Job} {k : Nat} {p : Packet}
    (holds : Holds js s) (ok : advance s (.work (.probe k p)) = some u) :
    ∃ j pool x, js[k]? = some j ∧ k = s.sid ∧ s.status = .active pool ∧
      pool.lanes[p.index]? = some x ∧ x.phase = .ready ∧ valid j p x.count = true ∧
      live u = (s.tick,p) :: live s := by
  unfold advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  split at ok <;> try contradiction
  rename_i pool op status eq
  cases Observation.work.inj eq
  simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨q,h,u⟩ := ok
  cases u
  obtain ⟨rfl,_,pushed,x,lane,ready,val,_⟩ := issued_at h
  refine ⟨j,pool,x,?_,rfl,status,lane,ready,val,?_⟩
  · have head : s.rest[0]? = some j := by rw [rest]; rfl
    rw [show s.rest = _ from holds,List.getElem?_drop,Nat.add_zero] at head
    exact head
  · have eq : live s = pool.pending := by rw [live,status]
    rw [eq]; exact pushed

theorem every_probe {js : List Job} {os : List Observation} {u : State}
    (ok : os.foldlM advance ({rest := js} : State) = some u) (i k : Nat) (p : Packet)
    (atPos : os[i]? = some (.work (.probe k p))) :
    ∃ s v j pool x, (os.take i).foldlM advance ({rest := js} : State) = some s ∧
      advance s (.work (.probe k p)) = some v ∧ s.tick = i ∧ js[k]? = some j ∧
      k = s.sid ∧ s.status = .active pool ∧ pool.lanes[p.index]? = some x ∧
      x.phase = .ready ∧ p.index < j.size ∧ x.count < j.cap ∧
      p.value = nonce j.size p.index x.count ∧
      p.raw = Statement.workSeed j.seed p.lo p.hi 0 ∧
      p.passed = HashRead.passes p.raw j.key.bits := by
  obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp atPos
  rw [← List.take_append_drop i os,List.drop_eq_getElem_cons lt,same,
    List.foldlM_append] at ok
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨s,head,v,issue,_⟩ := ok
  have info := run head
  obtain ⟨j,pool,x,hj,hk,st,lane,ready,val,_⟩ := probe_position (info.jobs js rfl) issue
  refine ⟨s,v,j,pool,x,head,issue,?_,hj,hk,st,lane,ready,valid_iff.mp val⟩
  rw [info.tick,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt),Nat.zero_add]

theorem chunk_iff {s u : State} {pos : Nat} {os : List Observation} :
    chunk s pos os = some u ↔ s.tick = pos ∧ os.foldlM advance s = some u := by
  unfold chunk
  split <;> simp_all

theorem chunk_append {s u : State} {pos : Nat} {xs ys : List Observation} :
    chunk s pos (xs ++ ys) = some u ↔
    ∃ m, chunk s pos xs = some m ∧ chunk m (pos+xs.length) ys = some u := by
  simp only [chunk_iff,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨eq,m,a,b⟩
    exact ⟨m,⟨eq,a⟩,by rw [(run a).tick,eq],b⟩
  · rintro ⟨m,⟨eq,a⟩,_,b⟩
    exact ⟨eq,m,a,b⟩

/-- The pure transitions used by ObservationWire.foldFile. The incoming
count is used even when one frame straddles several I/O transfers. -/
inductive Segments (js : List Job) :
    List NC4.Sparse.Byte → ObservationWire.Stream → State → Prop where
  | start : Segments js [] ObservationWire.initial {rest := js}
  | push {bs more r t s u ys} : Segments js bs r s →
      ObservationWire.feed r more = some (ys,t) →
      chunk s r.count ys = some u → Segments js (bs ++ more) t u

theorem segments {js : List Job} {bs : List NC4.Sparse.Byte} {r : ObservationWire.Stream}
    {u : State} (ok : Segments js bs r u) :
    ∃ os, ObservationWire.Reached bs os r ∧
      chunk ({rest := js} : State) 0 os = some u := by
  induction ok with
  | start => exact ⟨[],ObservationWire.empty,rfl⟩
  | @push bs more a t s u ys _ feed step ih =>
    obtain ⟨xs,prev,first⟩ := ih
    refine ⟨xs++ys,(ObservationWire.feed_iff prev).mp feed,chunk_append.mpr ⟨s,first,?_⟩⟩
    rw [Nat.zero_add,← prev.2]
    exact step

theorem closed {u : State} {n : Nat} (ok : done u n = true) :
    u.status = .beginJob ∧ u.rest = [] ∧ u.sid = 36 ∧ u.tick = n ∧ live u = [] := by
  unfold done at ok
  split at ok <;> try contradiction
  rename_i ended
  simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
  exact ⟨ended,ok.1.1,ok.1.2,ok.2,by rw [live,ended]⟩

/-- A completion is identified by the absolute issue index. At EOF the
entire multiset of completions agrees with the original issues. -/
theorem exact_stream {js : List Job} {bs : List NC4.Sparse.Byte}
    {r : ObservationWire.Stream} {u : State} (ok : Segments js bs r u)
    (eof : ObservationWire.finish r = true) (endJob : done u r.count = true) :
    ∃ os, ObservationWire.decode bs = some os ∧
      os.foldlM advance ({rest := js} : State) = some u ∧
      u.tick = os.length ∧ u.issued = (tickets 0 os).length ∧
      u.passed = ((tickets 0 os).map fun p => p.2.passed.toNat).sum ∧
      ((tickets 0 os).map Prod.fst).Perm (os.flatMap finishedAt) ∧
      (os.flatMap finishedAt).Nodup := by
  obtain ⟨os,prev,h⟩ := segments ok
  have replay := (chunk_iff.mp h).2
  obtain ⟨tick,_,issued,passed,out,ids,bal⟩ := run replay
  obtain ⟨_,_,_,_,nil⟩ := closed endJob
  rw [nil,List.append_nil] at bal
  change (tickets 0 os ++ []).Perm out at bal
  rw [List.append_nil] at bal
  have eq := bal.map Prod.fst
  rw [ids] at eq
  exact ⟨os,(ObservationWire.finish_iff prev).mp eof,replay,
    tick.trans (Nat.zero_add _),issued.trans (Nat.zero_add _),passed.trans (Nat.zero_add _),
    eq,eq.nodup_iff.mp (tickets_distinct 0 os).1⟩

/-- Every candidate in the completed log, regardless of pass or winner
status, is hashed with the pre-seed at the corresponding gate occurrence. -/
theorem stream_candidate {js : List Job} {f : DenseWhir.State}
    {bs st ev : List NC4.Sparse.Byte} {r : ObservationWire.Stream} {u : State}
    {os : List Observation} {k i : Nat} {p : Packet}
    (plan : inputs f st ev = some js) (ok : Segments js bs r u)
    (eof : ObservationWire.finish r = true) (endJob : done u r.count = true)
    (decoded : ObservationWire.decode bs = some os)
    (atPos : os[i]? = some (.work (.probe k p))) :
    ∃ w : DenseWhir.Work, f.history.reverse[k]? = some w ∧
      p.raw = Statement.workSeed ⟨w.pre.toArray⟩ p.lo p.hi 0 ∧
      p.passed = HashRead.passes p.raw w.bits ∧
      ∃ j n, js[k]? = some j ∧ j.key = w ∧ p.index < j.size ∧ n < j.cap ∧
        p.value = nonce j.size p.index n := by
  obtain ⟨_,_,keys,_,_,_,_,_,_,idx⟩ := inputs_index plan
  obtain ⟨ys,hy,replay,_⟩ := exact_stream ok eof endJob
  cases Option.some.inj (hy.symm.trans decoded)
  obtain ⟨_,_,j,_,x,_,_,_,hj,_,_,_,_,hw,hn,v,h,pf⟩ := every_probe replay i k p atPos
  refine ⟨j.key,?_,?_,pf,j,x.count,hj,rfl,hw,hn,v⟩
  · rw [← keys,List.getElem?_map,hj]; rfl
  · rw [h,(idx k j hj).1.1]

def issuedBy (k w : Nat) : Observation → Bool
  | .work (.probe a p) => a == k && p.index == w
  | _ => false

def Pool.count (s : Pool) (w : Nat) := ((s.lanes[w]?).map Lane.count).getD 0

private theorem same_count {s : Pool} {w : Nat} {x y : Lane}
    (h : s.lanes[w]? = some x) (keep : y.count = x.count) (i : Nat) :
    ((s.lanes.set w y)[i]?.map Lane.count).getD 0 = s.count i := by
  unfold Pool.count
  by_cases eq : w = i
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).choose,h]
    exact keep
  · rw [List.getElem?_set_ne eq]

theorem move_count {j : Job} {sid t : Nat} {s q : Pool} {op : Op}
    (ok : move j sid t s op = some q) (w : Nat) :
    q.count w = s.count w + (issuedBy sid w (.work op)).toNat ∧
      ∀ k, k ≠ sid → issuedBy k w (.work op) = false := by
  cases op with
  | probe k p =>
    simp only [move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,h,_,g,u⟩ := ok
    split at g <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    have key := test.1.1.1
    subst k
    cases u
    constructor
    · simp only [Pool.count,issuedBy,beq_self_eq_true,Bool.true_and]
      by_cases eq : p.index = w
      · subst w
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).choose,h,beq_self_eq_true]
        rfl
      · rw [List.getElem?_set_ne eq,beq_eq_false_iff_ne.mpr eq]
        rfl
    · exact fun k ne => by simp [issuedBy,Ne.symm ne]
  | complete k =>
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨p,tail⟩,_,x,h,_,_,u⟩ := ok
    cases u
    refine ⟨?_,fun _ _ => rfl⟩
    apply same_count h
    rfl
  | poll | publish =>
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨x,h,_,_,u⟩ := ok
    cases u
    refine ⟨?_,fun _ _ => rfl⟩
    apply same_count h
    rfl

def reported (js : List Job) (k w : Nat) : Nat :=
  ((js[k]?).bind fun j => j.lengths[w]?).getD 0

def tally (js : List Job) (s : State) (k w : Nat) : Nat :=
  if k < s.sid then reported js k w
  else if k = s.sid then
    match s.status with
    | .active pool => pool.count w
    | .beginJob => 0
    | _ => reported js k w
  else 0

private theorem empty_count (j : Job) (w : Nat) : j.initial.count w = 0 := by
  simp only [Job.initial,Pool.count,List.getElem?_replicate]
  split <;> rfl

theorem tally_step {js : List Job} {s u : State} {o : Observation}
    (holds : Holds js s) (ok : advance s o = some u) (k w : Nat) :
    tally js u k w = tally js s k w + (issuedBy k w o).toNat := by
  unfold advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  split at ok <;> try contradiction
  · rename_i a st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,u⟩ := ok
    cases u
    simp [tally,st,empty_count,issuedBy]
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,eqn⟩ := ok
    obtain ⟨ct,other⟩ := move_count h w
    have sid : u.sid = s.sid ∧ u.status = .active q := by
      cases op <;> cases eqn <;> exact ⟨rfl,rfl⟩
    by_cases eq : k = s.sid
    · subst k
      simp only [tally,sid.1,sid.2,st,Nat.lt_irrefl,↓reduceIte,ct]
    · simp [tally,sid.1,eq,other k eq]
  · rename_i pool a st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,u⟩ := ok
    split at h <;> try contradiction
    rename_i ended
    simp only [Bool.and_eq_true,Job.matches,beq_iff_eq] at ended
    have head : js[s.sid]? = some j := by
      have e : s.rest[0]? = some j := by rw [rest]; rfl
      rw [show s.rest = _ from holds,List.getElem?_drop,Nat.add_zero] at e
      exact e
    have count : reported js s.sid w = pool.count w := by
      simp only [reported,head,Option.bind_some,← ended.2.1.1.2,List.getElem?_map,Pool.count]
    cases u
    by_cases eq : k = s.sid
    · subst k
      simp [tally,st,issuedBy,count]
    · simp [tally,issuedBy,eq]
  · rename_i a ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,u⟩ := ok
    cases u
    simp [tally,st,issuedBy]
  · rename_i a st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,u⟩ := ok
    cases u
    simp only [tally,st,issuedBy,Bool.toNat_false,Nat.add_zero]
    split_ifs <;> first | rfl | omega

theorem tally_run {js : List Job} {s u : State} {os : List Observation}
    (holds : Holds js s) (ok : os.foldlM advance s = some u) (k w : Nat) :
    tally js u k w = tally js s k w + os.countP (issuedBy k w) := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj ok
    rfl
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,a,b⟩ := ok
    rw [ih ((advances a).jobs js holds) b,tally_step holds a,List.countP_cons]
    cases issuedBy k w o <;> simp
    omega

theorem tally_start {js : List Job} {u : State} {os : List Observation}
    (ok : os.foldlM advance ({rest := js} : State) = some u) (k w : Nat) :
    tally js u k w = os.countP (issuedBy k w) := by
  rw [tally_run (js := js) (s := {rest := js}) rfl ok]
  simp [tally]

/-- Counts per worker are obtained from all issued observations, including
discarded probes. Equality is indexed by launch, even for equal keys. -/
theorem report_exact {js : List Job} {u : State} {os : List Observation} {n k : Nat}
    {j : Job} (ok : os.foldlM advance ({rest := js} : State) = some u)
    (finish : done u n = true) (len : js.length = 36) (hit : js[k]? = some j) (w : Nat) :
    os.countP (issuedBy k w) = (j.lengths[w]?).getD 0 := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [len,← (closed finish).2.2.1] at lt
  rw [← tally_start ok,tally,ite_eq_left lt,reported,hit]
  rfl

theorem probe_ordinal {js : List Job} {u : State} {os : List Observation} {k i : Nat}
    {p : Packet} (ok : os.foldlM advance ({rest := js} : State) = some u)
    (hit : os[i]? = some (.work (.probe k p))) :
    ∃ j, js[k]? = some j ∧ valid j p ((os.take i).countP (issuedBy k p.index)) = true := by
  obtain ⟨s,_,j,pool,x,head,_,_,hj,hk,st,lane,_,h⟩ := every_probe ok i k p hit
  refine ⟨j,hj,valid_iff.mpr ?_⟩
  have pos : (os.take i).countP (issuedBy k p.index) = x.count := by
    simp only [← tally_start head,tally,hk,Nat.lt_irrefl,↓reduceIte,st,Pool.count,lane]
    rfl
  rw [pos]
  exact h

theorem same_search_distinct {js : List Job} {u : State} {os : List Observation}
    {k i m : Nat} {p q : Packet}
    (ok : os.foldlM advance ({rest := js} : State) = some u)
    (earlier : os[i]? = some (.work (.probe k p)))
    (later : os[m]? = some (.work (.probe k q))) (lt : i < m) : p.value ≠ q.value := by
  intro equal
  obtain ⟨j,hj,hp⟩ := probe_ordinal ok earlier
  obtain ⟨j',hj',hq⟩ := probe_ordinal ok later
  cases Option.some.inj (hj.symm.trans hj')
  obtain ⟨lane,ordinal⟩ := unique_coordinate hp hq equal
  rw [← lane] at ordinal
  have first : (os.take m).take (i+1) = os.take i ++ [.work (.probe k p)] := by
    rw [List.take_take,Nat.min_eq_left lt,List.take_add_one,earlier]
    rfl
  have more := List.take_append_drop (i+1) (os.take m)
  rw [first] at more
  have total := congrArg (List.countP (issuedBy k p.index)) more
  simp only [List.countP_append,List.countP_cons,List.countP_nil,issuedBy,beq_self_eq_true,
    Bool.true_and,↓reduceIte] at total
  omega

#print axioms jobs_index
#print axioms inputs_index
#print axioms valid_iff
#print axioms unique_coordinate
#print axioms issued_at
#print axioms move_pending
#print axioms advances
#print axioms tickets_distinct
#print axioms run
#print axioms probe_position
#print axioms every_probe
#print axioms chunk_iff
#print axioms chunk_append
#print axioms segments
#print axioms closed
#print axioms exact_stream
#print axioms stream_candidate
#print axioms move_count
#print axioms tally_step
#print axioms tally_run
#print axioms tally_start
#print axioms report_exact
#print axioms probe_ordinal
#print axioms same_search_distinct

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkers
