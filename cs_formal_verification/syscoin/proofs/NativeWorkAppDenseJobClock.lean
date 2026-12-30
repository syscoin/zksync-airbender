import NativeWorkAppDenseDrawWire

/-!
A completed standalone worker stream determines both event positions
from the individual lane lengths and hits. Polls and publications
remain charged even when another worker supplies the winning ticket.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJobClock
open CPU.Bridge.Sequence
open CPU.Bridge.Worker.Events (Phase)
open Observed (Observation Op)
open DenseWorkers
attribute [local irreducible] DenseWorkers.valid DenseWorkers.jobs

def cost (j : Job) (n : Nat) : Nat :=
  2*n + if j.key.bits ≤ 16 then 0 else (n+65535)/65536

def closedCost (j : Job) (n : Nat) (h : Option Nat) : Nat :=
  cost j n + if j.key.bits ≤ 16 then 0 else if n < j.cap || h.isSome then 1 else 0

def work (j : Job) :=
  ((j.lengths.zip j.passing).map fun p => closedCost j p.1 p.2).sum

def ticks (j : Job) := work j + 4

def used (j : Job) (x : Lane) : Nat :=
  match x.phase with
  | .poll | .offer => cost j x.count
  | .ready => cost j x.count + if j.key.bits ≤ 16 || x.count % 65536 != 0 then 0 else 1
  | .busy _ _ => cost j x.count - 1
  | .done => closedCost j x.count x.hit

def legal (j : Job) (x : Lane) : Prop :=
  match x.phase with
  | .poll => 16 < j.key.bits ∧ x.count < j.cap ∧ x.count % 65536 = 0
  | .offer => 16 < j.key.bits
  | .busy _ _ => 0 < x.count
  | _ => True

def validPool (j : Job) (xs : List Lane) := ∀ x ∈ xs, legal j x

def elapsed (j : Job) (xs : List Lane) := (xs.map (used j)).sum

theorem resume (j : Job) (n : Nat) :
    legal j ⟨j.resume n,n,none⟩ ∧ used j ⟨j.resume n,n,none⟩ = cost j n := by
  unfold Job.resume
  split
  · split
    · rename_i h
      simp [legal,used,h]
    · rename_i h
      simp at h
      exact ⟨⟨h.1,by assumption,h.2⟩,rfl⟩
  · rename_i h
    simp [legal,used,closedCost,h]

theorem initial (j : Job) :
    validPool j j.initial.lanes ∧ elapsed j j.initial.lanes = 0 := by
  have h := resume j 0
  constructor
  · intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact h.1
  · have eq : used j ⟨j.resume 0,0,none⟩ = 0 := by
      rw [h.2]
      simp [cost]
    simp [Job.initial,elapsed,List.map_replicate,eq]

variable {j : Job} {x y : Lane} {i t k : Nat} {xs : List Lane}

theorem replace (v : validPool j xs) (pos : xs[i]? = some x)
    (vy : legal j y) (step : used j y = used j x + 1) :
    validPool j (xs.set i y) ∧ elapsed j (xs.set i y) = elapsed j xs + 1 := by
  induction xs generalizing i with
  | nil => simp at pos
  | cons a xs ih =>
    have tail : validPool j xs := fun b h => v b (List.mem_cons_of_mem _ h)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst a
      simp only [List.set_cons_zero]
      constructor
      · intro b h
        rcases List.mem_cons.mp h with rfl | h
        · exact vy
        · exact tail _ h
      · simp only [elapsed,List.map_cons,List.sum_cons,step]
        omega
    | succ i =>
      obtain ⟨fresh,eq⟩ := ih tail (i:=i) (by simpa using pos)
      simp only [List.set_cons_succ]
      constructor
      · intro b h
        rcases List.mem_cons.mp h with rfl | h
        · exact v _ List.mem_cons_self
        · exact fresh _ h
      · simp only [elapsed,List.map_cons,List.sum_cons] at eq ⊢
        omega

theorem started (x : Lane) (j : Job) (ready : x.phase = .ready) (t u : Nat) :
    used j ⟨.busy t u,x.count+1,none⟩ = used j x + 1 := by
  simp only [used,ready,cost]
  by_cases a : j.key.bits ≤ 16
  · simp [a]
    omega
  · by_cases r : x.count % 65536 = 0
    · simp [a,r]
      omega
    · simp [a,r]
      omega

theorem stopped (live : legal j x) (h : x.phase = .busy t k)
    (pass : Bool) (n : Nat) :
    let p := if pass then (if j.key.bits ≤ 16 then Phase.done else .offer)
               else j.resume x.count
    let y : Lane := ⟨p,x.count,if pass then some n else none⟩
    legal j y ∧ used j y = used j x + 1 := by
  rw [legal,h] at live
  have a : 0 < cost j x.count := by unfold cost; omega
  have eq : used j x + 1 = cost j x.count := by simp only [used,h]; omega
  rw [eq]
  cases pass
  · exact resume j x.count
  · by_cases b : j.key.bits ≤ 16
    · simp [b,legal,used,closedCost]
    · simp [b,legal,used]
      omega

theorem move_cost {s q : Pool} {sid : Nat} {op : Op} (v : validPool j s.lanes)
    (ok : move j sid t s op = some q) :
    validPool j q.lanes ∧ elapsed j q.lanes = elapsed j s.lanes + 1 := by
  cases op with
  | poll =>
    simp only [move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,pos,_,g,r⟩ := ok
    split at g <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    cases r
    have a := v x (List.mem_of_getElem? pos)
    rw [legal,test.2] at a
    obtain ⟨wide,room,zero⟩ := a
    apply replace v pos
    · split <;> trivial
    · split
      · simp [used,test.2,Nat.not_le.mpr wide,zero]
      · simp [used,test.2,closedCost,Nat.not_le.mpr wide,room]
  | publish =>
    simp only [move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,pos,_,g,r⟩ := ok
    split at g <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    cases r
    have a := v x (List.mem_of_getElem? pos)
    rw [legal,test.2] at a
    apply replace v pos
    · trivial
    · simp [used,test.2,test.1.2,closedCost,Nat.not_le.mpr a]
  | probe =>
    simp only [move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,pos,_,g,r⟩ := ok
    split at g <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    cases r
    apply replace v pos
    · exact Nat.zero_lt_succ _
    · exact started _ _ test.1.1.2 _ _
  | complete =>
    simp only [move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨p,ps⟩,_,x,pos,_,g,r⟩ := ok
    split at g <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    cases r
    have m := stopped (v _ (List.mem_of_getElem? pos)) test.2 p.passed p.value
    exact replace v pos m.1 m.2

theorem settled {p : Pool} (done : j.matches p = true) :
    elapsed j p.lanes = work j := by
  simp only [Job.matches,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq] at done
  obtain ⟨⟨⟨⟨_,complete⟩,ns⟩,hits⟩,_⟩ := done
  rw [work,← ns,← hits,elapsed]
  generalize p.lanes = ls at complete ⊢
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have phase := complete _ List.mem_cons_self
    have other := ih (fun y h => complete y (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.zip_cons_cons,List.sum_cons,other]
    rw [used,phase]

def stamps : Nat → List Job → List Nat
  | _,[] => []
  | t,j::js => (t + work j + 2) :: (t + ticks j) :: stamps (t + ticks j) js

def total (js : List Job) := (js.map ticks).sum

def clock (b : Nat) (s : State) : Prop :=
  match s.status,s.rest with
  | .beginJob,_ => s.tick = b
  | .active p,j::_ => validPool j p.lanes ∧ s.tick = b + elapsed j p.lanes + 1
  | .waitDigest,j::_ => s.tick = b + work j + 2
  | .waitReport,j::_ => s.tick = b + work j + 3
  | _,[] => False

def remaining (b : Nat) (s : State) : List Nat :=
  match s.status with
  | .beginJob | .active _ => stamps b s.rest
  | .waitDigest | .waitReport => (stamps b s.rest).drop 1

variable {s u : State} {b n : Nat} {o : Observation} {os : List Observation}

theorem step (ok : DenseWorkers.advance s o = some u) (c : clock b s) :
    ∃ d, clock d u ∧ b + total s.rest = d + total u.rest ∧
      remaining b s = (DenseDrawClock.emit s.tick o).map Prod.snd ++ remaining d u := by
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  rename_i j js rest
  split at ok <;> try contradiction
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases r
    simp only [clock,st] at c
    exact ⟨b,by simp [clock,rest,initial j,c],rfl,by simp [remaining,st,DenseDrawClock.emit]⟩
  · rename_i p op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,r⟩ := ok
    simp only [clock,st,rest] at c
    obtain ⟨v,e⟩ := move_cost c.1 h
    cases op <;> cases r <;>
      exact ⟨b,by simp [clock,rest,v,e,c.2,Nat.add_assoc],rfl,by simp [remaining,st,DenseDrawClock.emit]⟩
  · rename_i p k st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,r⟩ := ok
    split at h <;> try contradiction
    rename_i good
    cases r
    have eq := settled (Bool.and_eq_true_iff.mp good).2
    simp only [clock,st,rest,eq] at c
    exact ⟨b,by simp [clock,rest,c,Nat.add_assoc],rfl,
      by simp [remaining,st,rest,DenseDrawClock.emit,stamps,c,Nat.add_assoc]⟩
  · rename_i k ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases r
    simp only [clock,st,rest] at c
    exact ⟨b,by simp [clock,rest,c,Nat.add_assoc],rfl,by simp [remaining,st,DenseDrawClock.emit]⟩
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases r
    simp only [clock,st,rest] at c
    refine ⟨b + ticks j,?_,?_,?_⟩
    · simp [clock,c,ticks,Nat.add_assoc]
    · simp [total,rest,Nat.add_assoc]
    · simp [remaining,st,rest,DenseDrawClock.emit,stamps,c,ticks,Nat.add_assoc]

theorem scan (h : os.foldlM DenseWorkers.advance s = some u) (c : clock b s) :
    ∃ d, clock d u ∧ b + total s.rest = d + total u.rest ∧
      remaining b s = (DenseDrawClock.events s.tick os).map Prod.snd ++ remaining d u := by
  induction os generalizing s b with
  | nil =>
    cases h
    exact ⟨b,c,rfl,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨q,ok,tail⟩ := h
    obtain ⟨a,v,first,left⟩ := step ok c
    obtain ⟨z,l,last,right⟩ := ih tail v
    exact ⟨z,l,first.trans last,by
      rw [left,right,(DenseWorkers.advances ok).tick,DenseDrawClock.events,List.map_append,List.append_assoc]⟩

theorem complete {js : List Job}
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (endJob : done u n = true) :
    total js = n ∧ stamps 0 js = (DenseDrawClock.events 0 os).map Prod.snd := by
  obtain ⟨b,c,time,rows⟩ := scan ok (b:=0) rfl
  obtain ⟨st,rest,_,last,_⟩ := DenseWorkers.closed endJob
  simp only [clock,st,last] at c
  subst b
  change 0 + total js = n + total u.rest at time
  change stamps 0 js = (DenseDrawClock.events 0 os).map Prod.snd ++ remaining n u at rows
  simp only [remaining,st,rest,stamps,List.append_nil] at rows
  exact ⟨by simpa [rest,total] using time,rows⟩


open NC4.Sidecar (Words)

variable {js : List Job} {bs : List NC4.Sparse.Byte} {r : ObservationWire.Stream}

/-- Even a different worker interleaving cannot change either event
offset when lane lengths and the hit on every lane are preserved. -/
theorem positions (ok : Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finished : done u r.count = true) :
    total js = r.count ∧ ∃ obs, ObservationWire.decode bs = some obs ∧
      stamps 0 js = (DenseDrawClock.events 0 obs).map Prod.snd := by
  obtain ⟨obs,wire,c⟩ := segments ok
  obtain ⟨a,b⟩ := complete (chunk_iff.mp c).2 finished
  exact ⟨a,obs,(ObservationWire.finish_iff wire).mp eof,b⟩


def index (s : State) := 2*s.sid + match s.status with
  | .waitDigest | .waitReport => 1
  | _ => 0

theorem numbering (ok : DenseWorkers.advance s o = some u) :
    List.range (index s) ++ (DenseDrawClock.emit s.tick o).map Prod.fst =
      List.range (index u) := by
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases r
    simp [index,st,DenseDrawClock.emit]
  · rename_i p op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases op <;> cases r <;> simp [index,st,DenseDrawClock.emit]
  · rename_i p k st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,r⟩ := ok
    split at h <;> try contradiction
    rename_i good
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1
    cases r
    simp only [index,st,DenseDrawClock.emit,List.map_cons,List.map_nil,Nat.add_zero,eq]
    rw [List.range_succ]
  · rename_i k ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,r⟩ := ok
    cases r
    simp [index,st,DenseDrawClock.emit]
  · rename_i k st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,r⟩ := ok
    split at h <;> try contradiction
    rename_i good
    have eq := beq_iff_eq.mp good
    cases r
    simp only [index,st,DenseDrawClock.emit,List.map_cons,List.map_nil,Nat.add_zero,eq]
    rw [show 2*(s.sid+1) = (2*s.sid+1)+1 by omega,← List.range_succ]

theorem numbered (ok : os.foldlM DenseWorkers.advance s = some u) :
    List.range (index s) ++ (DenseDrawClock.events s.tick os).map Prod.fst =
      List.range (index u) := by
  induction os generalizing s with
  | nil => cases ok; simp [DenseDrawClock.events]
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,a⟩ := ok
    rw [DenseDrawClock.events,List.map_append,← List.append_assoc,numbering h,
      ← (DenseWorkers.advances h).tick]
    exact ih a

theorem measured (ok : Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finished : done u r.count = true) :
    ∃ obs, ObservationWire.decode bs = some obs ∧
      DenseDrawClock.checked (obs.foldl DenseDrawClock.step {}) r.count = some (stamps 0 js) := by
  obtain ⟨obs,w,c⟩ := segments ok
  have run := (chunk_iff.mp c).2
  have h := numbered run
  obtain ⟨st,_,id',_,_⟩ := DenseWorkers.closed finished
  change List.range 0 ++ (DenseDrawClock.events 0 obs).map Prod.fst = List.range (index u) at h
  simp only [List.range_zero,List.nil_append,index,st,id'] at h
  change (DenseDrawClock.events 0 obs).map Prod.fst = List.range 72 at h
  refine ⟨obs,(ObservationWire.finish_iff w).mp eof,?_⟩
  simp [DenseDrawClock.summary,DenseDrawClock.checked,h,(complete run finished).2,w.2]

def offsets (js : List Job) := DenseDrawClock.expand (stamps 0 js)

theorem bind_rows {f : DenseWhir.Fold} {tape ws : Words} {ds : DenseDrawOrder.Advances}
    (ok : Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finished : done u r.count = true)
    (read : DenseDrawWire.demand f tape ws = some ds)
    (same : DenseDrawWire.offsets 77 ws = offsets js) :
    total js = r.count ∧ ∃ obs, ObservationWire.decode bs = some obs ∧
      ds = (DenseDrawClock.expand ((DenseDrawClock.events 0 obs).map Prod.snd)).zip
        (DenseDrawPlan.inputs tape DenseDispatch.concrete f.s.history.reverse) ∧
      ds.length = 77 ∧ ws = ds.flatMap DenseDrawWire.frame := by
  obtain ⟨a,obs,m,h⟩ := positions ok eof finished
  exact ⟨a,obs,m,DenseDrawWire.bound read (by rw [← h]; exact same)⟩

def check (f : DenseWhir.Fold) (tape : Words)
    (st ev : List NC4.Sparse.Byte) (ws : Words) : Option (List Job × DenseDrawOrder.Advances) := do
  let js ← DenseWorkers.inputs f.s st ev
  let ds ← DenseDrawWire.demand f tape ws
  guard (ds.map Prod.fst == offsets js)
  return (js,ds)

theorem checked {f : DenseWhir.Fold} {st ev : List NC4.Sparse.Byte} {tape ws : Words}
    {ds : DenseDrawOrder.Advances} (pass : check f tape st ev ws = some (js,ds))
    (ok : Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finished : done u r.count = true) :
    DenseWhir.matchEvents f.s st ev = true ∧ js.map Job.key = f.s.history.reverse ∧
    js.length = 36 ∧ total js = r.count ∧
    ∃ obs, ObservationWire.decode bs = some obs ∧
      DenseDrawClock.checked (obs.foldl DenseDrawClock.step {}) r.count = some (stamps 0 js) ∧
      ds = (DenseDrawClock.expand ((DenseDrawClock.events 0 obs).map Prod.snd)).zip
        (DenseDrawPlan.inputs tape DenseDispatch.concrete (js.map Job.key)) ∧
      ds.length = 77 ∧ ws = ds.flatMap DenseDrawWire.frame := by
  simp only [check,Bind.bind,pure,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨a,h,b,d,_,g,res⟩ := pass
  split at g <;> try contradiction
  rename_i matches'
  cases res
  obtain ⟨_,match',keys,len,_⟩ := inputs_index h
  have aligned := (DenseDrawWire.ticks (DenseDrawWire.accepted d).1).trans
    (beq_iff_eq.mp matches')
  obtain ⟨t,os,dec,items⟩ := bind_rows ok eof finished d aligned
  obtain ⟨xs,eq,clocked⟩ := measured ok eof finished
  rw [dec] at eq
  cases eq
  exact ⟨match',keys,len,t,os,dec,clocked,by rw [keys]; exact items⟩

#print axioms resume
#print axioms initial
#print axioms replace
#print axioms started
#print axioms stopped
#print axioms move_cost
#print axioms settled
#print axioms step
#print axioms scan
#print axioms complete
#print axioms positions
#print axioms numbering
#print axioms numbered
#print axioms measured
#print axioms bind_rows
#print axioms checked

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJobClock
