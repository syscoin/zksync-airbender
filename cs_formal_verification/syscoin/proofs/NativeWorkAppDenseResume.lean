import NativeWorkAppDenseGrouped

/-!
After the query openings have been selected in a nonterminal WHIR
round, the verifier draws the correction from the next digest. It
uses word zero as data and does not start a new work search.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseResume
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open DenseWhir (State Fold Work Round)
open DenseGates (Site Kind Slot Chain Valid Track)
open DenseDispatch (concrete)
open DenseLinks (rootInput path block)
attribute [local irreducible] Blake.hashes Statement.hash

theorem last (d : Seed) (n : Nat) :
    (Gkr.draw Blake.hashes d (n+1)).2 = Statement.advance d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [Gkr.draw]
    simp only [Nat.succ_ne_zero,↓reduceIte,Statement.advance]
    exact ih _

def key (x : Site) := rootInput x.source.seed x.lo x.hi

theorem target {x : Site} (valid : Valid x) (positive : 0 < x.slot.blocks) :
    x.target.seed.get = block concrete (key x) (x.slot.blocks-1) ∧
      List.ofFn x.target.seed = path concrete (key x) x.slot.blocks := by
  have eq : x.target.seed = (Gkr.draw Blake.hashes x.digest x.slot.blocks).2 :=
    congrArg Prod.snd valid.draw
  obtain ⟨n,m⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [m,last] at eq
  rw [m,Nat.succ_sub_one,eq]
  have same : (Statement.advance x.digest n).get = block concrete (key x) n :=
    (DenseLinks.physical x.source.seed x.lo x.hi n).symm
  exact ⟨same,congrArg List.ofFn same⟩

structure Extra (x : Site) where
  next : State
  delta : Ext.Elem
  ok : DenseWhir.fresh x.target = some (delta,next)

def digest (x : Site) := block concrete (key x) x.slot.blocks

theorem fresh {x : Site} (valid : Valid x) (positive : 0 < x.slot.blocks) (a : Extra x) :
    let t := x.target
    a.next.seed.get = digest x ∧
    a.delta = Ext.get ((List.ofFn (digest x)).map reduceRaw) 0 ∧
    t.c.actions.take 19 = [2,BitVec.ofNat 32 t.c.prior,8] ++ List.ofFn t.seed ++
      List.ofFn (digest x) ∧
    t.c.reads.take 11 = VerifierReads.raw 1 (List.ofFn (digest x)) ∧
    a.next.c.actions = t.c.actions.drop 19 ∧ a.next.c.reads = t.c.reads.drop 11 ∧
    a.next.c.prior = t.c.prior + 1 ∧ a.next.history = t.history := by
  have exactDigest : digest x = (Blake.hashes.hash (List.ofFn x.target.seed)).get := by
    rw [digest,block,← (target valid positive).2]
    rfl
  obtain ⟨n,d,h⟩ := a
  simp only [DenseWhir.fresh,guard,Bind.bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨_,test,result⟩ := h
  split at test <;> try contradiction
  rename_i checks
  simp only [Bool.and_eq_true,beq_iff_eq] at checks
  cases result
  rw [exactDigest]
  exact ⟨rfl,rfl,checks.1,checks.2,rfl,rfl,rfl,rfl⟩

structure Entry where
  site : Site
  after : Option (Extra site)

abbrev Mark := Slot × Bool
def Entry.mark (x : Entry) : Mark := (x.site.slot,x.after.isSome)
def basic (d : Slot) : Mark := (d,false)
def bare (x : Site) : Entry := ⟨x,none⟩

def layout (r : Round) : List Mark :=
  (List.replicate r.folds (Slot.mk .fold r.foldBits 1)).map basic ++
  (if r.oodBits = 0 then [] else [basic ⟨.outside,r.oodBits,1⟩]) ++
  [(⟨.queries,r.queryBits,r.blocks⟩,decide (r.oodBits ≠ 0))]

def schedule := basic ⟨.batch,11,1⟩ :: DenseWhir.schedule.flatMap layout
def added (m : Mark) : Nat := m.1.blocks - 1 + m.2.toNat

theorem sizes : schedule.map Prod.fst = DenseGates.schedule ∧
    (schedule.map added).sum = 53 ∧
    ((List.range schedule.length).filter (fun i => (schedule[i]?.map Prod.snd).getD false)) =
      [3,10,17,24,30] := by decide +kernel

def Series (a : List Work) (ms : List Mark) (b : List Work) :=
  ∃ xs : List Entry, xs.map Entry.mark = ms ∧ Chain a (xs.map Entry.site) b

variable {a b z : List Work} {ds : List Slot} {ms ts : List Mark}

theorem plain (h : Track a ds b) : Series a (ds.map basic) b := by
  obtain ⟨xs,rfl,chain⟩ := h
  refine ⟨xs.map bare,?_,?_⟩
  · rw [List.map_map,List.map_map]; rfl
  · rw [List.map_map]
    change Chain a (xs.map id) b
    rwa [List.map_id]

theorem join (left : Series a ms b) (right : Series b ts z) : Series a (ms ++ ts) z := by
  obtain ⟨xs,rfl,hx⟩ := left
  obtain ⟨ys,rfl,hy⟩ := right
  exact ⟨xs ++ ys,List.map_append,by rw [List.map_append]; exact DenseGates.concatenate hx hy⟩

theorem with_extra {u t y : State} {bits n : Nat} {raw : Words} {d : Ext.Elem}
    (gate : DenseWhir.gate u bits n = some (raw,t))
    (next : DenseWhir.fresh t = some (d,y)) :
    Series u.history [(⟨.queries,bits,n⟩,true)] y.history := by
  obtain ⟨l,h,tail,tape,rest,pos,prior,history,pass,draw⟩ := DenseWhir.work_step gate
  let x : Site := ⟨⟨.queries,bits,n⟩,u,t,raw,l,h⟩
  have valid : Valid x := ⟨gate,by change u.c.tape = l :: h :: t.c.tape; rw [rest,tape],
    pos,prior,history,pass,draw⟩
  rw [DenseGates.fresh next]
  exact ⟨[⟨x,some ⟨y,d,next⟩⟩],rfl,.cons valid (.nil _)⟩

theorem update {p q : Fold} {as : List Ext.Elem} {r : Round}
    (ok : DenseWhir.update r p as = some q) :
    Series p.s.history [basic ⟨.outside,r.oodBits,1⟩,(⟨.queries,r.queryBits,r.blocks⟩,true)]
      q.s.history := by
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,cap,⟨_,_⟩,out,⟨_,_⟩,value,⟨_,_⟩,read,⟨_,_⟩,delta,_,_,result⟩ := ok
  cases result
  have first := DenseGates.single .outside out
  have second := with_extra read delta
  rw [DenseGates.commit cap] at first
  rw [DenseGates.commit value] at second
  exact join (plain first) second

theorem round {p q : Fold} {r : Round} (ok : DenseWhir.round p r = some q) :
    Series p.s.history (layout r) q.s.history := by
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,head,rest⟩ := ok
  have start := plain (DenseGates.folds head)
  rw [List.length_range] at start
  rw [layout,List.append_assoc]
  split at rest
  · rename_i last
    simp only [last,↓reduceIte,ne_eq,not_true_eq_false,decide_false,List.nil_append]
    exact join start (plain (DenseGates.finish rest))
  · rename_i more
    rw [ite_eq_right more,decide_eq_true more]
    exact join start (update rest)

theorem rounds {p q : Fold} {rs : List Round}
    (ok : rs.foldlM DenseWhir.round p = some q) :
    Series p.s.history (rs.flatMap layout) q.s.history := by
  induction rs generalizing p with
  | nil =>
    cases Option.some.inj (show some p = some q from ok)
    exact ⟨[],rfl,.nil _⟩
  | cons r rs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,head,rest⟩ := ok
    rw [List.flatMap_cons]
    exact join (round head) (ih rest)

theorem replay {v : View} {e ref tape calls reads actions : Words} {q : Fold}
    (ok : DenseWhir.replay v e ref tape calls reads actions = some q) :
    ∃ l h g p seed, DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      Series [DenseGates.header v e l h] schedule q.s.history := by
  obtain ⟨l,h,g,p,seed,initial,r⟩ := DenseGates.start ok
  exact ⟨l,h,g,p,seed,initial,join (plain (DenseGates.single .batch initial.batch.read)) (rounds r)⟩

#print axioms last
#print axioms target
#print axioms fresh
#print axioms sizes
#print axioms plain
#print axioms join
#print axioms with_extra
#print axioms update
#print axioms round
#print axioms rounds
#print axioms replay

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseResume
