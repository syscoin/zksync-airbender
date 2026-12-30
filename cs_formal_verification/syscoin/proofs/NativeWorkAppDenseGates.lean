import NativeWorkAppDenseBatch

/-!
Locate every work gate in the chronological history of a successful
standalone WHIR execution. Seed equality is not a substitute for position.
The fresh draw after query selection has no worker and consumes no slot.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGates
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open DenseWhir (Round Work Fold State)
attribute [local irreducible] Blake.hashes Statement.hash

inductive Kind where
  | batch
  | fold
  | outside
  | queries
  deriving DecidableEq

structure Slot where
  kind : Kind
  bits : Nat
  blocks : Nat
  deriving DecidableEq

def layout (r : Round) : List Slot :=
  List.replicate r.folds ⟨.fold,r.foldBits,1⟩ ++
  (if r.oodBits = 0 then [] else [⟨.outside,r.oodBits,1⟩]) ++
  [⟨.queries,r.queryBits,r.blocks⟩]

def remaining := DenseWhir.schedule.flatMap layout
def schedule := Slot.mk .batch 11 1 :: remaining

theorem sizes :
    schedule.length = 35 ∧ 0 :: schedule.map Slot.bits = DenseWhir.widths ∧
    schedule.all (fun d => decide (0 < d.blocks)) = true ∧
    (schedule.map Slot.blocks).sum = 83 := by decide +kernel

structure Site where
  slot : Slot
  source : State
  target : State
  raw : Words
  lo : Word
  hi : Word

def Site.work (x : Site) : Work :=
  ⟨List.ofFn x.source.seed,x.lo,x.hi,x.slot.bits⟩

def Site.digest (x : Site) := Statement.workSeed x.source.seed x.lo x.hi

structure Valid (x : Site) : Prop where
  gate : DenseWhir.gate x.source x.slot.bits x.slot.blocks = some (x.raw,x.target)
  nonce : x.source.c.tape = x.lo :: x.hi :: x.target.c.tape
  pos : x.target.c.pos = x.source.c.pos + 2
  prior : x.target.c.prior = x.source.c.prior + 1 + x.slot.blocks
  history : x.target.history = x.work :: x.source.history
  passed : HashRead.passes (x.digest 0) x.slot.bits = true
  draw : (x.raw,x.target.seed) = Gkr.draw Blake.hashes x.digest x.slot.blocks

inductive Chain : List Work → List Site → List Work → Prop where
  | nil (h) : Chain h [] h
  | cons {x xs z} : Valid x → Chain x.target.history xs z →
      Chain x.source.history (x::xs) z

variable {a b z : List Work} {xs ys : List Site} {ds ts : List Slot}

theorem concatenate (l : Chain a xs b) (r : Chain b ys z) : Chain a (xs ++ ys) z := by
  induction l with
  | nil => exact r
  | cons v _ ih => exact .cons v (ih r)

theorem history (ok : Chain a xs z) :
    z.reverse = a.reverse ++ xs.map Site.work := by
  induction ok with
  | nil => simp
  | cons v _ ih =>
    rw [ih,v.history,List.reverse_cons,List.append_assoc,List.map_cons,List.singleton_append]

theorem position {i : Nat} {x : Site} (ok : Chain a xs z) (atPos : xs[i]? = some x) :
    Valid x ∧ x.source.history.length = a.length + i ∧
    z.reverse[a.length+i]? = some x.work := by
  have index : z.reverse[a.length+i]? = some x.work := by
    rw [history ok,List.getElem?_append_right (by simp),List.length_reverse,
      Nat.add_sub_cancel_left,List.getElem?_map,atPos]
    rfl
  suffices rest : Valid x ∧ x.source.history.length = a.length + i from ⟨rest.1,rest.2,index⟩
  clear index
  induction ok generalizing i with
  | nil => simp at atPos
  | cons v h ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atPos
      subst x
      exact ⟨v,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at atPos
      obtain ⟨valid,eq⟩ := ih atPos
      rw [eq,v.history,List.length_cons]
      exact ⟨valid,by omega⟩

def Track (a : List Work) (ds : List Slot) (z : List Work) :=
  ∃ xs, xs.map Site.slot = ds ∧ Chain a xs z

theorem combine (left : Track a ds b) (right : Track b ts z) : Track a (ds ++ ts) z := by
  obtain ⟨us,rfl,hu⟩ := left
  obtain ⟨vs,rfl,hv⟩ := right
  exact ⟨us ++ vs,List.map_append,concatenate hu hv⟩

theorem single {s t : State} {bits blocks : Nat} {raw : Words} (kind : Kind)
    (gate : DenseWhir.gate s bits blocks = some (raw,t)) :
    Track s.history [⟨kind,bits,blocks⟩] t.history := by
  obtain ⟨l,h,tail,tape,last,pos,prior,his,pass,draw⟩ := DenseWhir.work_step gate
  let x : Site := ⟨⟨kind,bits,blocks⟩,s,t,raw,l,h⟩
  have valid : Valid x := ⟨gate,by change s.c.tape = l :: h :: t.c.tape; rw [last,tape],
    pos,prior,his,pass,draw⟩
  exact ⟨[x],rfl,.cons valid (.nil _)⟩

theorem commit {s t : State} {n : Nat} {reduced : Bool} {data : Words}
    (ok : DenseWhir.commit s n reduced = some (data,t)) : t.history = s.history :=
  (DenseWhir.commit_words ok).2.2.2.2.2.2.2.2.2

theorem fresh {s t : State} {delta : Ext.Elem} (ok : DenseWhir.fresh s = some (delta,t)) :
    t.history = s.history := by
  simp only [DenseWhir.fresh,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,eq⟩ := ok
  cases eq
  rfl

theorem folds {p q : Fold} {as bs : List Ext.Elem} {steps : List Nat} {bits : Nat}
    (ok : steps.foldlM (fun u _ => DenseWhir.foldOne bits u) (p,as) = some (q,bs)) :
    Track p.s.history (List.replicate steps.length ⟨.fold,bits,1⟩) q.s.history := by
  induction steps generalizing p as with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (p,as) = some (q,bs) from ok))
    exact ⟨[],rfl,.nil _⟩
  | cons i steps ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨u,us⟩,step,tail⟩ := ok
    simp only [DenseWhir.foldOne,Bind.bind,pure] at step
    split at step <;> try contradiction
    obtain ⟨⟨s,_,_⟩,quad,result⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    obtain ⟨_,_,_,_,head,_,_,gate,_,_,his,_⟩ := DenseWhir.quadratic_step quad
    have one := single .fold gate
    rw [commit head,← his] at one
    rw [List.length_cons,List.replicate_succ]
    exact combine one (ih tail)

theorem update {p q : Fold} {as : List Ext.Elem} {r : Round}
    (ok : DenseWhir.update r p as = some q) :
    Track p.s.history [⟨.outside,r.oodBits,1⟩,⟨.queries,r.queryBits,r.blocks⟩] q.s.history := by
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,u⟩,cap,⟨_,v⟩,out,⟨_,s⟩,value,⟨_,t⟩,read,⟨_,y⟩,delta,_,_,result⟩ := ok
  cases result
  have first := single .outside out
  have second := single .queries read
  rw [commit cap] at first
  rw [commit value,← fresh delta] at second
  exact combine first second

theorem finish {p q : Fold} {as : List Ext.Elem} {r : Round}
    (ok : DenseWhir.finish r p as = some q) :
    Track p.s.history [⟨.queries,r.queryBits,r.blocks⟩] q.s.history := by
  simp only [DenseWhir.finish,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,head,⟨_,_⟩,read,_,_,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨_,_,result⟩ := rest
  cases result
  have step := single .queries read
  rw [commit head] at step
  exact step

theorem round {p q : Fold} {r : Round} (ok : DenseWhir.round p r = some q) :
    Track p.s.history (layout r) q.s.history := by
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,head,tail⟩ := ok
  have start := folds head
  rw [List.length_range] at start
  rw [layout,List.append_assoc]
  split at tail
  · rename_i last
    rw [ite_eq_left last]
    exact combine start (finish tail)
  · rename_i more
    rw [ite_eq_right more]
    exact combine start (update tail)

theorem rounds {p q : Fold} {rs : List Round}
    (ok : rs.foldlM DenseWhir.round p = some q) :
    Track p.s.history (rs.flatMap layout) q.s.history := by
  induction rs generalizing p with
  | nil =>
    cases Option.some.inj (show some p = some q from ok)
    exact ⟨[],rfl,.nil _⟩
  | cons r rs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,head,tail⟩ := ok
    rw [List.flatMap_cons]
    exact combine (round head) (ih tail)

def header (v : View) (e : Words) (l h : Word) : Work :=
  ⟨List.ofFn (DenseGkr.incoming v e),l,h,0⟩

def lookup (v : View) (e : Words) (l h : Word) :=
  Statement.workSeed (DenseGkr.incoming v e) l h

def lookupRead (v : View) (e : Words) (l h : Word) :=
  let d := lookup v e l h
  [0] ++ (header v e l h).pre ++ [l,h,0] ++ List.ofFn d ++
    VerifierReads.raw 2 (Gkr.draw Blake.hashes d 2).1

theorem first {v : View} {e ref tape calls reads actions : Words} {u : DenseGkr.State}
    {l h : Word} (ok : DenseWhir.front v e ref tape calls reads actions = some u)
    (lo : tape[136]? = some l) (hi : tape[137]? = some h) :
    reads.take (lookupRead v e l h).length = lookupRead v e l h := by
  have prefixRead := DenseWhir.from_prefix ok
  simp only [DenseGkr.replay,DenseGkr.begin?,Bind.bind,guard,pure,Option.bind_eq_some_iff] at prefixRead
  obtain ⟨_,⟨_,_,_,_,a,pa,b,pb,_,_,_,check,_⟩,_⟩ := prefixRead
  cases Option.some.inj (pa.symm.trans lo)
  cases Option.some.inj (pb.symm.trans hi)
  split at check <;> try contradiction
  rename_i valid
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).2

structure Start (v : View) (e ref tape calls reads actions : Words)
    (l h : Word) (g : DenseGkr.State) (p : Fold) (seed : Seed) : Prop where
  front : DenseWhir.front v e ref tape calls reads actions = some g
  lo : tape[136]? = some l
  hi : tape[137]? = some h
  read : reads.take (lookupRead v e l h).length = lookupRead v e l h
  batch : DenseBatch.Batch v e l h g p seed
  words : ∃ a b, tape[9294]? = some a ∧ tape[9295]? = some b ∧
    seed = Statement.workSeed g.layer.seed a b ∧
    p.s.history = [⟨List.ofFn g.layer.seed,a,b,11⟩,header v e l h]

theorem start {v : View} {e ref tape calls reads actions : Words} {q : Fold}
    (ok : DenseWhir.replay v e ref tape calls reads actions = some q) :
    ∃ l h g p seed, Start v e ref tape calls reads actions l h g p seed ∧
      DenseWhir.schedule.foldlM DenseWhir.round p = some q := by
  simp only [DenseWhir.replay,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,front,l,lo,h,hi,p,run,tail⟩ := ok
  obtain ⟨seed,batch⟩ := DenseBatch.actual run
  refine ⟨l,h,g,p,seed,⟨front,lo,hi,first front lo hi,batch,?_⟩,tail⟩
  obtain ⟨_,_,drop,_⟩ := DenseGkr.checked_prefix (DenseWhir.from_prefix front)
  obtain ⟨a,b,rest,t,nonce⟩ := batch.nonce
  obtain ⟨x,y,z,raw,_,_,_,history,_⟩ := DenseWhir.work_step batch.read
  change g.rest.tape = _ at raw
  obtain ⟨rfl,tmp⟩ := List.cons.inj (t.symm.trans raw)
  obtain ⟨rfl,rfl⟩ := List.cons.inj tmp
  rw [drop] at t
  refine ⟨a,b,?_,?_,nonce,history⟩
  · have h0 : (tape.drop 9294)[0]? = some a := by rw [t]; rfl
    rw [List.getElem?_drop] at h0
    exact h0
  · have h1 : (tape.drop 9294)[1]? = some b := by rw [t]; rfl
    rw [List.getElem?_drop] at h1
    exact h1

theorem replay {v : View} {e ref tape calls reads actions : Words} {q : Fold}
    (ok : DenseWhir.replay v e ref tape calls reads actions = some q) :
    ∃ l h g p seed, Start v e ref tape calls reads actions l h g p seed ∧
      Track [header v e l h] schedule q.s.history := by
  obtain ⟨l,h,g,p,seed,init,r⟩ := start ok
  exact ⟨l,h,g,p,seed,init,combine (single .batch init.batch.read) (rounds r)⟩

#print axioms sizes
#print axioms concatenate
#print axioms history
#print axioms position
#print axioms combine
#print axioms single
#print axioms commit
#print axioms fresh
#print axioms folds
#print axioms update
#print axioms finish
#print axioms round
#print axioms rounds
#print axioms first
#print axioms start
#print axioms replay

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGates
