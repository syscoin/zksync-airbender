import NativeWorkAppDenseFoldSeries
import NativeWorkAppDensePrefixEvents
import NativeWorkAppDenseJobClock
import NativeWorkAppDenseWorkerPending
import NativeWorkConcreteActions
import NativeWorkOpeningMass

/-!
Independent WHIR submissions. Compare the submitted messages against the
physical column pushed by the *received* challenges. Count new commitments
once, and opened values once per received occurrence. Sibling encodings are
consumed by the checked authentication path. They are not new claimed values.
The inherited cap belongs to the base receipt. Fresh corrections have no
additional worker ticket or independently submitted correction value.

All coverage is deterministic. The stopped population, prior observations,
production provenance and numerical prices are separate issues.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldResidual
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseDispatch (concrete)
open DenseBatch (gamma)
open DenseWhir (Round Fold State Query)
open DenseVectors (Col)
open DenseContinuation (push)
open DenseProposal (packet)
open DenseQuadratic (Wrong)
open DenseBaseError (Receipt)
open DenseAffineBase (gap)
open DenseTerminal (lastRound reported reference)
open DenseReceived (Verified Session)
open DensePaths (Hit History)
open DenseFoldSeries (Inspect Comparison Alternative Survey Independent Layout
  leaves outside treeFor affine Difference ExactData)
open Polynomial
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseWhir.ordered DenseWhir.power DenseWhir.digest
attribute [local irreducible] DenseWhir.baseFold DenseWhir.front DenseWhir.replay
attribute [local irreducible] DenseWhir.commit DenseWhir.gate DenseWhir.opens DenseWhir.fresh
attribute [local irreducible] DenseWhir.foldOne DenseWhir.update DenseWhir.finish
attribute [local irreducible] Host.Tower.decode DenseBranches.forest DenseBranches.node
local notation "dec6" => Host.Tower.decode
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum

/-! Ordered byte comparisons. The input coordinate is carried even if the
tree and every byte are repeated. The source of an opening is its query job. -/

inductive Kind where
  | quadratic
  | nextCap
  | value
  | opening (q : Query)
  | coefficients
  | terminal (q : Query)
  deriving DecidableEq

structure Ticket where
  src : State
  msg : Words
  width : Nat
  reduced : Bool
  bits : Nat
  blocks : Nat

def Ticket.job (a : Ticket) := a.src.history.length
def Ticket.key (a : Ticket) := Blake.hashes.chain a.src.seed a.msg

structure Site where
  paid : Ticket
  kind : Kind
  actual : Words
  target : Words

def Good (x : Site) := x.actual = x.target
def Clean (xs : List Site) := ∀ x ∈ xs, Good x

def first : List Site → Option (Nat × Site)
  | [] => none
  | x::xs => if x.actual = x.target then
      (first xs).map (fun z => (z.1+1,z.2))
    else some (0,x)

def Violated (xs : List Site) (i : Nat) (x : Site) :=
  ∃ pre post, xs = pre ++ x :: post ∧ pre.length = i ∧ Clean pre ∧ ¬ Good x

variable {xs ys : List Site} {x : Site} {i : Nat}

theorem first_none : first xs = none ↔ Clean xs := by
  induction xs with
  | nil => simp [first,Clean]
  | cons x xs ih =>
    by_cases eq : x.actual = x.target
    · rw [first,ite_eq_left eq]
      have tail : Clean (x :: xs) ↔ Clean xs := by simp [Clean,Good,eq]
      rw [tail,← ih]
      cases first xs <;> simp
    · simp [first,eq,Clean,Good]

theorem first_at : first xs = some (i,x) ↔ Violated xs i x := by
  constructor
  · induction xs generalizing i with
    | nil => simp [first]
    | cons a xs ih =>
      rw [first]
      split
      · rename_i same
        intro h
        obtain ⟨⟨k,b⟩,hit,eq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨pre,post,rfl,rfl,ok,bad⟩ := ih hit
        refine ⟨a::pre,post,rfl,rfl,?_,bad⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · exact same
        · exact ok y m
      · rename_i bad
        intro hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact ⟨[],xs,rfl,rfl,by simp [Clean],bad⟩
  · rintro ⟨pre,post,rfl,rfl,ok,bad⟩
    change x.actual ≠ x.target at bad
    induction pre with
    | nil => exact show first (x::post) = some (0,x) by rw [first,ite_eq_right bad]
    | cons a pre ih =>
      have eq : a.actual = a.target := ok a List.mem_cons_self
      rw [List.cons_append,first,ite_eq_left eq,ih (fun y m => ok y (List.mem_cons_of_mem _ m)),
        Option.map_some,List.length_cons]

theorem unique {j : Nat} {y : Site} (a : Violated xs i x) (b : Violated xs j y) :
    i = j ∧ x = y :=
  Prod.mk.inj (Option.some.inj ((first_at.mpr a).symm.trans (first_at.mpr b)))

theorem located (h : Violated xs i x) : xs[i]? = some x ∧ i < xs.length ∧ ¬ Good x := by
  obtain ⟨pre,post,rfl,rfl,_,bad⟩ := h
  refine ⟨?_,?_,bad⟩
  · rw [List.getElem?_append_right (le_refl _),Nat.sub_self]
    all_goals rfl
  · rw [List.length_append,List.length_cons]; omega

theorem partition (xs : List Site) :
    (Clean xs ∧ ¬ ∃ i x, Violated xs i x) ∨
    (¬ Clean xs ∧ ∃ i x, Violated xs i x) := by
  cases e : first xs with
  | none =>
    refine .inl ⟨first_none.mp e,?_⟩
    rintro ⟨i,x,bad⟩
    have eq := first_at.mpr bad
    rw [e] at eq
    contradiction
  | some z =>
    obtain ⟨i,x⟩ := z
    exact .inr ⟨fun ok => by have eq := first_none.mpr ok; rw [e] at eq; contradiction,
      i,x,first_at.mp e⟩

def foldSite (f : Fold) (t : Col) (ws : Words) : Site :=
  ⟨⟨f.s,ws,18,true,19,1⟩,.quadratic,ws,packet t f⟩

def capSite (r : Round) (rs : List Round) (f : Fold) (u : Col) (cs : Words) : Site :=
  ⟨⟨f.s,cs,128,false,r.oodBits,1⟩,.nextCap,cs,treeFor u f.z.length rs⟩

def valueSite (r : Round) (f : Fold) (u : Col) (v : State) (out ws : Words) : Site :=
  ⟨⟨v,ws,6,true,r.queryBits,r.blocks⟩,.value,ws,outside u f.z.length out⟩

def finalSite (f : Fold) (u : Col) (ws : Words) : Site :=
  ⟨⟨f.s,ws,12,true,lastRound.queryBits,lastRound.blocks⟩,.coefficients,ws,affine u⟩

def leafSite (a : Ticket) (tag : Query → Kind) (r : Round) (t : Col) (n : Nat)
    (item : Query × Words) : Site :=
  ⟨a,tag item.1,item.2,leaves r t n item.1.tree⟩

def boundary (a : Site) (tag : Query → Kind) (r : Round) (t : Col) (n : Nat)
    (items : List (Query × Words)) :=
  a :: items.map (leafSite a.paid tag r t n)

/-- Reads the actual fold steps. Alpha accumulation has no effect on the
single-step state. The whole accumulated vector is used at the boundary. -/
def block : List Nat → Col → Fold → Option (List Site)
  | [],_,_ => some []
  | _::ks,t,f => do
    let (g,as) ← DenseWhir.foldOne 19 (f,[])
    let tail ← block ks (push t (as.headD Ext.zero)) g
    return foldSite f t (f.s.c.tape.take 18) :: tail

def endRows (t : Col) (f : Fold) (as : List Elem) : Option (List Site) := do
  let (ws,s) ← DenseWhir.commit f.s 12 true
  let (raw,y) ← DenseWhir.gate s lastRound.queryBits lastRound.blocks
  return boundary (finalSite f (as.foldl push t) ws) Kind.terminal lastRound t f.z.length
    (DenseTapeCut.items lastRound (DenseWhir.ordered lastRound raw) [] y.c.tape)

def changeRows (r : Round) (rs : List Round) (t : Col) (f : Fold)
    (as : List Elem) : Option (List Site) := do
  let (cs,s) ← DenseWhir.commit f.s 128 false
  let (out,v) ← DenseWhir.gate s r.oodBits 1
  let (ws,w) ← DenseWhir.commit v 6 true
  let (raw,x) ← DenseWhir.gate w r.queryBits r.blocks
  let (_,y) ← DenseWhir.fresh x
  let u := as.foldl push t
  return capSite r rs f u cs :: boundary (valueSite r f u v out ws) Kind.opening r t f.z.length
    (DenseTapeCut.items r (DenseWhir.ordered r raw) [] y.c.tape)

def audit : List Round → Col → Fold → Option (List Site)
  | [],_,_ => some []
  | r::rs,t,f => do
    let rows ← block (List.range r.folds) t f
    let (b,as) ← (List.range r.folds).foldlM (fun v _ => DenseWhir.foldOne 19 v) (f,[])
    if r.oodBits = 0 then
      let last ← endRows t b as
      return rows ++ last
    else
      let mid ← changeRows r rs t b as
      let z ← DenseWhir.update r b as
      let rest ← audit rs (as.foldl push t) z
      return rows ++ (mid ++ rest)

def size (r : Round) := r.folds + (if r.oodBits = 0 then 1 else 2) + r.queries

theorem count :
    (DenseWhir.schedule.tail.map size).sum = 297 ∧
    (DenseWhir.schedule.tail.map DenseFoldSeries.launches).sum = 31 ∧
    (DenseWhir.schedule.tail.map Round.queries).sum = 266 := by
  decide +kernel

/-! Prefixes consist of concrete transcript events. A suffix in the work
history fixes the index even when all fields of two jobs are identical. -/

def Before (a b : State) := ∃ es, ConcreteActions.Span a es b
def After (b y : State) := ∃ rest, y.history.reverse = b.history.reverse ++ rest

variable {a b c y : State} {ks : List ConcreteActions.Slot}

theorem Before.extend (h : Before a b) (tr : ConcreteActions.Track b ks c) : Before a c := by
  obtain ⟨es,e⟩ := h
  obtain ⟨fs,_,f⟩ := tr
  exact ⟨_,ConcreteActions.span_append e f⟩

theorem After.back (h : After c y) (tr : ConcreteActions.Track b ks c) : After b y := by
  obtain ⟨rest,r⟩ := h
  obtain ⟨es,_,e⟩ := tr
  exact ⟨es.flatMap ConcreteActions.Event.jobs ++ rest,by
    rw [r,e.history,List.append_assoc]⟩

theorem After.transfer (h : After c y) (eq : c.history = b.history) : After b y := by
  obtain ⟨xs,e⟩ := h
  exact ⟨xs,by rw [e,eq]⟩

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem basePrefix (h : Verified v e ref tape calls reads actions u s) :
    Before (ConcreteActions.entry v e tape calls reads actions) s.post.s := by
  obtain ⟨l,r,g,p,d,st,_⟩ := DenseGates.start (DenseReceived.replay h)
  have left := Option.some.inj (st.lo.symm.trans h.low)
  have right := Option.some.inj (st.hi.symm.trans h.high)
  have same := Option.some.inj (st.front.symm.trans h.front)
  subst l r g
  obtain ⟨es,_,span⟩ := ConcreteActions.front st
  have head : Before (ConcreteActions.entry v e tape calls reads actions)
      (DenseBatch.before v e s.lo s.hi s.gkr) := ⟨es,span⟩
  have base : DenseWhir.round s.f DenseBoundary.base = some s.post := by
    rw [DenseReceived.cut]
    simp only [h.fold,Bind.bind,Option.bind_some,h.update]
  exact (head.extend (ConcreteActions.work h.batch.read)).extend (ConcreteActions.round base)

def Paid (a y : State) (p : Ticket) :=
  Before a p.src ∧ ∃ m raw dst,
    DenseWhir.commit p.src p.width p.reduced = some (p.msg,m) ∧
    DenseWhir.gate m p.bits p.blocks = some (raw,dst) ∧ After dst y

def Position (a y : State) (p : Ticket) (l h : Word) :=
  ∃ es tail raw d,
    ConcreteActions.Span a es p.src ∧
    p.msg = p.src.c.tape.take p.width ∧ p.msg.length = p.width ∧
    p.src.c.tape.drop p.width = l :: h :: tail ∧
    (a.c.actions.drop (ConcreteActions.wire
      (ConcreteActions.stamp Blake.hashes a.c.prior es)).length).take (11+p.width) =
      DenseQuerySender.earlierFrame p.src.c.prior p.width (List.ofFn p.src.seed) p.msg ∧
    (a.c.reads.drop (es.flatMap (ConcreteActions.Event.read Blake.hashes)).length).take
      (20+11*p.blocks) = (ConcreteActions.Event.work p.key l h p.bits p.blocks).read
        ConcreteBlocks.transcript ∧
    y.history.reverse[p.job]? = some ⟨List.ofFn p.key,l,h,p.bits⟩ ∧
    HashRead.passes (Statement.workSeed p.key l h 0) p.bits = true ∧
    (raw,d) = Gkr.draw Blake.hashes (Statement.workSeed p.key l h) p.blocks ∧
    raw = (DenseLinks.links concrete (DenseLinks.rootInput p.key l h) p.blocks).flatten

theorem gateWords {bits n : Nat} {raw : Words} {l h : Word} {tail : Words}
    (gate : DenseWhir.gate b bits n = some (raw,c)) (nonce : b.c.tape = l::h::tail) :
    b.c.reads.take (20+11*n) =
      (ConcreteActions.Event.work b.seed l h bits n).read ConcreteBlocks.transcript := by
  let evt := ConcreteActions.Event.work b.seed l h bits n
  have len : (evt.read Blake.hashes).length = 20+11*n := by
    have eq := ConcreteActions.read_size Blake.hashes [evt]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at eq
    exact eq
  rw [ConcreteBlocks.transcript_eq,← len]
  simp only [DenseWhir.gate,nonce,guard,pure,Bind.bind,Option.bind_eq_some_iff] at gate
  obtain ⟨_,_,_,test,_⟩ := gate
  split at test
  · rename_i check
    unfold Statement.workSeed at check
    exact beq_iff_eq.mp check
  · contradiction

theorem position {p : Ticket} (paid : Paid a y p) : ∃ l h, Position a y p l h := by
  obtain ⟨⟨es,span⟩,m,raw,dst,com,gate,rest,after⟩ := paid
  obtain ⟨msg,len,_,key,t,_,_,rd,_,hist⟩ := DenseWhir.commit_words com
  obtain ⟨l,h,tail,nonce,_,_,_,job,pass,draw⟩ := DenseWhir.work_step gate
  have k : m.seed = p.key := key
  have rwds := gateWords gate nonce
  rw [k] at rwds job pass draw
  refine ⟨l,h,es,tail,raw,dst.seed,span,msg,len,t.symm.trans nonce,?_,?_,?_,pass,draw,?_⟩
  · rw [span.actions,List.drop_left]
    exact DenseQuerySender.action_words com
  · rw [span.reads,List.drop_left,← rd]
    exact rwds
  · rw [after,job,hist,List.reverse_cons,List.append_assoc,Ticket.job,
      List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self]
    all_goals rfl
  · rw [DenseSixthBinding.flat]
    exact congrArg Prod.fst draw

noncomputable section

variable {t : Col} {f g z : Fold} {r : Round} {rs : List Round}
  {as : List Elem} {p : Receipt} {log : DensePrior.Log}

def changes (r : Round) (rs : List Round) (t : Col) (f : Fold) (as : List Elem) (p : Receipt) :=
  capSite r rs f (as.foldl push t) p.cap ::
    boundary (valueSite r f (as.foldl push t) p.v p.outside p.data) Kind.opening r t f.z.length
      (DenseTapeCut.observed p.hits)

def finals (t : Col) (f : Fold) (as : List Elem) (ws : Words) (hs : List Hit) :=
  boundary (finalSite f (as.foldl push t) ws) Kind.terminal lastRound t f.z.length
    (DenseTapeCut.observed hs)

def Cleared (t : Col) (r : Round) (f z : Fold) (as : List Elem) (p : Receipt) :=
  let T := dec6 ∘ as.foldl push t
  let D := DenseWireShift.received T r f as p
  D = 0 ∧ ¬ DenseShift.Root D r p.x ∧ gap T z = 0

theorem correction (lay : Layout r) (len : as.length = r.folds)
    (rec' : DenseWireShift.Recorded r f z as p)
    (base : gap (dec6 ∘ as.foldl push t) f = 0) (data : ExactData r t f as p) :
    Cleared t r f z as p := by
  let T := dec6 ∘ as.foldl push t
  have slope : DenseWireShift.slope T f p.outside p.data = 0 := by
    rw [DenseWireShift.slope,DenseShift.err,data.1,outside,DenseBalance.back,DenseMobius.eval]
    exact sub_self _
  have terms : DenseQueryError.terms (DenseWireShift.errorAt T r f as)
      (DenseTapeCut.observed p.hits) = 0 := by
    unfold DenseQueryError.terms DenseTapeCut.observed
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨item,mem,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have info := (DensePaths.occurrence (c := DenseShift.context r f as p.d)
      (raw := p.raw) rec'.history).2.2.2 j hj
    have small : j.q.index < 2^r.width := by
      rw [info.2.1]
      exact Nat.mod_lt _ (by positivity)
    have err : DenseWireShift.errorAt T r f as (j.q,j.data) = 0 := by
      rw [data.2 j hj]
      exact DenseFoldSeries.opening lay t f.gamma as len f.z.length info.2.2 small
    rw [err,map_zero,zero_mul]
  have zero : DenseWireShift.received T r f as p = 0 := by
    change gap T f = 0 at base
    rw [DenseWireShift.round_trip rec',DenseQueryError.poly,base,slope,terms]
    simp only [map_zero,zero_mul,add_zero]
  have next := DenseWireShift.evaluate rec' T
  rw [zero,eval_zero] at next
  exact ⟨zero,fun hit => hit.1 zero,next.symm⟩

theorem exact_change (ok : Clean (changes r rs t f as p)) : ExactData r t f as p := by
  unfold changes boundary at ok
  let vs := valueSite r f (as.foldl push t) p.v p.outside p.data
  refine ⟨ok vs (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
  intro j mem
  have h : (j.q,j.data) ∈ DenseTapeCut.observed p.hits := List.mem_map.mpr ⟨j,mem,rfl⟩
  exact ok (leafSite vs.paid Kind.opening r t f.z.length (j.q,j.data))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(j.q,j.data),h,rfl⟩)))

def AuthFailure (ctx : DenseWhir.Context) (t : Col) (n : Nat) (hs : List Hit) :=
  ctx.cap ≠ DenseFoldSeries.cap ctx.r t n ∨
    ∃ j ∈ hs, Hit.bad ctx (leaves ctx.r t n) j

theorem auth_failure {ctx : DenseWhir.Context} {qs : List Query} {before after : DenseWhir.Stack}
    {hs : List Hit} {j : Hit} {n : Nat} (h : History ctx qs before after hs)
    (mem : j ∈ hs) (bad : j.data ≠ leaves ctx.r t n j.q.tree) : AuthFailure ctx t n hs := by
  by_cases same : ctx.cap = DenseFoldSeries.cap ctx.r t n
  · have bound : DensePaths.Bound (leaves ctx.r t n) (ctx.r.width-4) ctx.cap := by
      rw [same]
      exact (DenseFoldSeries.cap_bound _ _ _).2
    exact .inr ((DensePaths.agreement bound h).resolve_left (fun ok => bad (ok j mem)))
  · exact .inl same

/-- A leaf retains the actual stack before its read. Equal query addresses
do not erase the slot or the live reuse state. -/
theorem leaf_origin {ctx : DenseWhir.Context} {raw : Words} {before after : DenseWhir.Stack}
    {hs : List Hit} {n : Nat} {a : Ticket} {tag : Query → Kind}
    (h : History ctx (DenseWhir.ordered ctx.r raw) before after hs)
    (mem : x ∈ (DenseTapeCut.observed hs).map (leafSite a tag ctx.r t n)) :
    ∃ j ∈ hs, x = leafSite a tag ctx.r t n (j.q,j.data) ∧
      Hit.checked ctx j ∧ j.q.index = DenseWhir.query ctx.r raw j.q.input ∧
      j.q.tree = DenseWhir.tree ctx.r j.q.index ∧
      (¬ Good x → AuthFailure ctx t n hs) := by
  obtain ⟨item,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  obtain ⟨valid,idx,tree⟩ := (DensePaths.occurrence (raw := raw) h).2.2.2 j hj
  exact ⟨j,hj,rfl,valid,idx,tree,fun bad => auth_failure h hj bad⟩

def EndCheck (t : Col) (f : Fold) (as : List Elem) (ws : Words) (hs : List Hit) :=
  let T := dec6 ∘ as.foldl push t
  ws = affine (as.foldl push t) →
    reported ws = reference T ∧ gap T f = 0 ∧ ∀ j ∈ hs, DenseLastCheck.agrees T f as j

theorem end_check {ws raw : Words} {d : Elem} {w : DenseWhir.Window} {hs : List Hit}
    (read : DenseWhir.opens (DenseTerminal.context lastRound f as ws)
      (DenseWhir.ordered lastRound raw) ⟨{c := b.c},Ext.zero,[]⟩ = some w)
    (hist : History (DenseTerminal.context lastRound f as ws) (DenseWhir.ordered lastRound raw)
      {c := b.c} w.stack hs)
    (point : f.z = [d])
    (guarded : Ext.equal (DenseWhir.expected d f.scale f.entries (Ext.group 2 ws)) f.claim = true)
    (t : Col) : EndCheck t f as ws hs := by
  let T := dec6 ∘ as.foldl push t
  dsimp only [EndCheck]
  intro same
  have eq : reported ws = reference T := by rw [same,DenseFoldSeries.affine_eval]
  have good : ¬ Wrong T f :=
    fun bad => DenseTerminal.unequal bad point guarded (sub_eq_zero.mpr eq)
  obtain ⟨ks,history,vals⟩ := DenseTerminal.checked read
  have align : ks = hs := (DensePaths.unique history hist).2
  subst ks
  refine ⟨eq,sub_eq_zero.mpr (not_not.mp good),?_⟩
  intro j mem
  exact (vals j mem).symm.trans (congrArg (Polynomial.eval _) eq)

/-- Every row is backed by its own observed step or boundary. P denotes
agreement of the audited list and is used only for the extra zero conclusion. -/
inductive Origin (log : DensePrior.Log) (P : Prop) : Site → Prop where
  | fold {f g : Fold} {t : Col} {ws : Words} {d : Seed} {z : Elem} {zs : List Elem} :
    DenseWhir.foldOne 19 (f,[]) = some (g,[gamma d]) →
    DenseQuadratic.Draw 19 f g z zs ws d → Alternative t f g ws d →
    Origin log P (foldSite f t ws)
  | update {r : Round} {rs : List Round} {f z : Fold} {t : Col} {as : List Elem}
      {p : Receipt} {x : Site} :
    DenseWireShift.Recorded r f z as p → Comparison log r t f z as p →
    (P → Cleared t r f z as p) → x ∈ changes r rs t f as p → Origin log P x
  | last {f z : Fold} {t : Col} {as : List Elem} {ws raw : Words}
      {s b : State} {w : DenseWhir.Window} {hs : List Hit} {x : Site} :
    DenseWhir.finish lastRound f as = some z → DenseFoldSeries.Terminal log t f z as →
    DenseWhir.commit f.s 12 true = some (ws,s) →
    DenseWhir.gate s lastRound.queryBits lastRound.blocks = some (raw,b) →
    History (DenseTerminal.context lastRound f as ws) (DenseWhir.ordered lastRound raw)
      {c := b.c} w.stack hs → EndCheck t f as ws hs →
    x ∈ finals t f as ws hs → Origin log P x

def Covered (log : DensePrior.Log) (a y : State) (xs : List Site) :=
  ∀ P : Prop, (P → Clean xs) → ∀ x ∈ xs, Paid a y x.paid ∧ Origin log P x

theorem Clean.left (ok : Clean (xs ++ ys)) : Clean xs :=
  fun x m => ok x (List.mem_append.mpr (.inl m))

theorem Clean.right (ok : Clean (xs ++ ys)) : Clean ys :=
  fun x m => ok x (List.mem_append.mpr (.inr m))

theorem Covered.append (one : Covered log a y xs) (two : Covered log a y ys) :
    Covered log a y (xs ++ ys) := by
  intro P h x mem
  rcases List.mem_append.mp mem with l | r
  · exact one P (fun p => (h p).left) x l
  · exact two P (fun p => (h p).right) x r

theorem singleTrack {d : Seed}
    (one : DenseWhir.foldOne 19 (f,[]) = some (g,[gamma d])) :
    ConcreteActions.Track f.s (ConcreteActions.quad 19) g.s := by
  have step : ([0] : List Nat).foldlM (fun v _ => DenseWhir.foldOne 19 v) (f,[]) =
      some (g,[gamma d]) := by
    simp only [List.foldlM_cons,one,Bind.bind,Option.bind_some,List.foldlM_nil,pure]
  exact ConcreteActions.folds step

theorem singlePaid {d : Seed} {ws : Words} {x : Elem} {zs : List Elem}
    (pre : Before a f.s) (post : After g.s y)
    (one : DenseWhir.foldOne 19 (f,[]) = some (g,[gamma d]))
    (draw : DenseQuadratic.Draw 19 f g x zs ws d) :
    Paid a y ⟨f.s,ws,18,true,19,1⟩ := by
  simp only [DenseWhir.foldOne,draw.shape,pure,Bind.bind,Option.bind_eq_some_iff] at one
  obtain ⟨⟨st,q,b⟩,quad,out⟩ := one
  obtain ⟨msg,m,raw,dest,commit,_,_,work,_,_,hist,_⟩ := DenseWhir.quadratic_step quad
  have eq := (DenseWhir.commit_words commit).1.trans draw.words.1.symm
  subst msg
  have history : g.s.history = st.history :=
    congrArg (fun pair : Fold × List Elem => pair.1.s.history) (Option.some.inj out).symm
  exact ⟨pre,m,raw,dest,commit,work,post.transfer (history.trans hist)⟩

def HeadFault (xs : List Site) (t : Col) (f : Fold) :=
  ∃ rest, xs = foldSite f t (f.s.c.tape.take 18) :: rest ∧
    f.s.c.tape.take 18 ≠ packet t f

theorem HeadFault.extend (h : HeadFault xs t f) (ys : List Site) : HeadFault (xs ++ ys) t f := by
  obtain ⟨rest,rfl,bad⟩ := h
  exact ⟨rest ++ ys,rfl,bad⟩

theorem HeadFault.first (h : HeadFault xs t f) :
    Violated xs 0 (foldSite f t (f.s.c.tape.take 18)) := by
  obtain ⟨rest,rfl,bad⟩ := h
  exact ⟨[],rest,rfl,rfl,by simp [Clean],bad⟩

theorem blockRead {us : List Elem} {steps : List Nat} (log : DensePrior.Log)
    (ins : Inspect t f us steps g as) (pre : Before a f.s) (post : After g.s y) :
    ∃ rows, block steps t f = some rows ∧ rows.length = steps.length ∧
      After f.s y ∧ Covered log a y rows ∧
      (0 < steps.length → Wrong (dec6 ∘ t) f → HeadFault rows t f) ∧
      (∀ base : Col, us.foldl push base = t → Clean rows →
        (0 < steps.length ∨ gap (dec6 ∘ t) f = 0) → gap (dec6 ∘ as.foldl push base) g = 0) := by
  induction ins with
  | nil t f us =>
    refine ⟨[],rfl,rfl,post,by simp [Covered],by simp,?_⟩
    intro base eq _ zero
    rw [eq]
    exact zero.resolve_left (by simp)
  | @cons t f m g us as i ks x zs ws d one draw _ _ _ alt _ ih =>
    have step := DenseFoldSeries.reset one
    have track := singleTrack step
    obtain ⟨tail,read,len,after,rows,_,endGap⟩ := ih (pre.extend track) post
    refine ⟨foldSite f t ws :: tail,?_,congrArg Nat.succ len,
      after.back track,?_,?_,?_⟩
    · simp only [block,step,Bind.bind,Option.bind_some,List.headD_cons,read,pure,← draw.words.1]
    · intro P ok z mem
      rcases List.mem_cons.mp mem with rfl | m'
      · exact ⟨singlePaid pre after step draw,.fold step draw alt⟩
      · exact rows P (fun p j h => ok p j (List.mem_cons_of_mem _ h)) z m'
    · intro _ bad
      rcases alt.2.2 with clean | wrong
      · exact (bad (sub_eq_zero.mp clean.2.2.1)).elim
      · unfold HeadFault
        rw [← draw.words.1]
        exact ⟨tail,rfl,wrong.1⟩
    · intro base eq clean _
      have good : ws = packet t f := clean _ List.mem_cons_self
      have zero := (alt.2.2.resolve_right (fun bad => bad.1 good)).2.2.2
      exact endGap base (by rw [List.foldl_append,eq]; rfl)
        (fun j h => clean j (List.mem_cons_of_mem _ h)) (.inr zero)

theorem paidBoundary {head : Site} {tag : Query → Kind} {items : List (Query × Words)}
    {n : Nat} (h : Paid a y head.paid) (m : x ∈ boundary head tag r t n items) :
    Paid a y x.paid := by
  rcases List.mem_cons.mp m with rfl | hit
  · exact h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact h

theorem changeRead (h : DenseWireShift.Recorded r f z as p) (rs : List Round) (t : Col) :
    changeRows r rs t f as = some (changes r rs t f as p) ∧
      (changes r rs t f as p).length = 2 + r.queries := by
  have obs : DenseTapeCut.observed p.hits =
      DenseTapeCut.items r (DenseWhir.ordered r p.raw) [] p.y.c.tape :=
    (DenseTapeCut.track h.history).1
  have len : p.hits.length = r.queries :=
    (DensePaths.occurrence (c := DenseShift.context r f as p.d) (raw := p.raw) h.history).2.1
  constructor
  · simp only [changeRows,h.header,h.outside,h.value,h.query,h.fresh,Bind.bind,
      Option.bind_some,pure,changes,obs]
  · simp only [changes,boundary,List.length_cons,List.length_map,DenseTapeCut.observed,len]
    omega

theorem changePaid (h : DenseWireShift.Recorded r f z as p)
    (pre : Before a f.s) (post : After z.s y) (m : x ∈ changes r rs t f as p) :
    Paid a y x.paid := by
  have rem : After p.x y := post.transfer (by rw [h.result]; exact h.draw.next.2.2.2)
  rcases List.mem_cons.mp m with rfl | leaf
  · exact ⟨pre,p.u,p.outside,p.v,h.header,h.outside,
      rem.back (ConcreteActions.join (ConcreteActions.commitment h.value)
        (ConcreteActions.work h.query))⟩
  · refine paidBoundary ?_ leaf
    exact ⟨(pre.extend (ConcreteActions.commitment h.header)).extend
      (ConcreteActions.work h.outside),p.s,p.raw,p.x,h.value,h.query,rem⟩

theorem finish_history {ws raw : Words} {m : State}
    (ok : DenseWhir.finish lastRound f as = some z)
    (com : DenseWhir.commit f.s 12 true = some (ws,m))
    (gate : DenseWhir.gate m lastRound.queryBits lastRound.blocks = some (raw,b)) :
    z.s.history = b.history := by
  simp only [DenseWhir.finish,com,gate,Bind.bind,Option.bind_some,guard,pure,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨_,_,eq⟩ := rest
  cases eq
  rfl

/-- The incoming cap may be independent at entry. Every later cap was
already compared as a next-cap message on the same tape. -/
def Arrived (rs : List Round) (t : Col) (f : Fold) :=
  rs = DenseWhir.schedule.tail ∨ f.cap = treeFor t f.z.length rs

theorem remaining {us : List Elem} {steps : List Nat} (ins : Inspect t f us steps g as) :
    g.z.length = f.z.length - steps.length := by
  induction ins with
  | nil => simp
  | @cons t f m g us as i ks x zs ws d _ draw _ _ _ _ _ ih =>
    have next : m.z = zs := congrArg DenseWhir.Fold.z draw.next
    rw [ih,next,draw.shape,List.length_cons,List.length_cons]
    omega

theorem retained (ins : Inspect t f [] (List.range r.folds) g as)
    (run : DenseQuadratic.Run 19 f [] (List.range r.folds) g as)
    (arrived : Arrived (r::rs) t f) :
    r::rs = DenseWhir.schedule.tail ∨ g.cap = DenseFoldSeries.cap r t g.z.length := by
  rcases arrived with first | eq
  · exact .inl first
  · right
    rw [(DensePaths.retained run).1,eq,treeFor,remaining ins,List.length_range]

theorem carried (rec' : DenseWireShift.Recorded r f z as p)
    (clear : Clean (changes r rs t f as p)) : Arrived rs (as.foldl push t) z := by
  have cap : p.cap = treeFor (as.foldl push t) f.z.length rs := clear _ List.mem_cons_self
  right
  rw [rec'.result]
  exact cap

/-- Canonical field groups give byte equality, including for the shorter
boundary messages. No injectivity of a hash or a sampled evaluation is used. -/
theorem canonicalGroups {xs ys : Words} {n : Nat}
    (hx : xs.length = 6*n) (hy : ys.length = 6*n)
    (cx : xs.all canonical = true) (cy : ys.all canonical = true)
    (eq : ∀ j < n, dec6 (Ext.get xs j) = dec6 (Ext.get ys j)) : xs = ys := by
  have groupEq (j : Nat) (hj : j < n) : (Ext.get xs j).raw = (Ext.get ys j).raw := by
    have h := (DenseCubic.eq_iff (x := Ext.get xs j) (y := Ext.get ys j)
      (Gkr.valid_get (j := j) cx) (Gkr.valid_get (j := j) cy)).mpr (eq j hj)
    simpa only [Ext.equal,beq_iff_eq,List.ofFn_inj] using h
  apply List.ext_getElem
  · exact hx.trans hy.symm
  intro i hi hj
  have h := congrFun (groupEq (i/6) (by omega)) ⟨i%6,by omega⟩
  simp only [Ext.get,Ext.packed_raw,RetainedEpilogue.atWord,show 6*(i/6)+i%6=i by omega,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at h
  exact h

theorem affineDiff {ws : Words} (com : DenseWhir.commit a 12 true = some (ws,b))
    (ne : ws ≠ affine t) : reported ws - reference (dec6 ∘ t) ≠ 0 := by
  intro zero
  have eq := (sub_eq_zero.mp zero).trans (DenseFoldSeries.affine_eval t).symm
  unfold reported at eq
  have one := congrArg (Polynomial.eval (0 : L)) eq
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero] at one
  rw [one] at eq
  have two := congrArg (Polynomial.eval (0 : L))
    (mul_right_cancel₀ X_ne_zero (add_left_cancel eq))
  simp only [eval_C] at two
  obtain ⟨_,len,canon,_⟩ := DenseWhir.commit_words com
  have valid := DenseFoldSeries.affine_guard t
  simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at valid
  apply ne
  refine canonicalGroups (n := 2) len valid.1 (canon rfl) valid.2 ?_
  intro j hj
  interval_cases j <;> assumption

theorem valueDiff (h : DenseWireShift.Recorded r f z as p)
    (ne : p.data ≠ outside (as.foldl push t) f.z.length p.outside) :
    DenseWireShift.received (dec6 ∘ as.foldl push t) r f as p ≠ 0 := by
  intro zero
  have linear := (DenseQueryError.endpoints (gap (dec6 ∘ as.foldl push t) f)
    (DenseWireShift.slope (dec6 ∘ as.foldl push t) f p.outside p.data)
    (DenseWireShift.errorAt (dec6 ∘ as.foldl push t) r f as) (DenseTapeCut.observed p.hits)).2
  rw [DenseWireShift.round_trip h] at zero
  rw [zero,coeff_zero] at linear
  obtain ⟨_,len,canon,_⟩ := DenseWhir.commit_words h.value
  apply ne
  refine canonicalGroups (n := 1) len ?_ (canon rfl) ?_ ?_
  · simp [outside,Ext.toList]
  · exact DenseParabola.limbs _ (Ext.horner_valid _ _)
  · intro j hj
    have eq : j = 0 := by omega
    rw [eq,outside,DenseBalance.back,DenseMobius.eval]
    exact sub_eq_zero.mp linear.symm

/-- Remaining local explanations. Constructor tags distinguish the six
kinds of claim. Authentication fault witnesses may themselves overlap. -/
inductive Failure (log : DensePrior.Log) : Site → Prop where
  | quadratic {t : Col} {f g : Fold} {d : Seed} {ws : Words} {x : Elem} {zs : List Elem} :
    DenseQuadratic.Draw 19 f g x zs ws d → ws ≠ packet t f →
    Difference t f ws ≠ 0 → (Difference t f ws).natDegree ≤ 2 →
    (DenseBatch.RootHit (Difference t f ws) 2 d ∨ Wrong (dec6 ∘ push t (gamma d)) g) →
    Failure log (foldSite f t ws)
  | nextCap {r : Round} {rs : List Round} {t : Col} {f z : Fold} {as : List Elem} {p : Receipt} :
    DenseWireShift.Recorded r f z as p → Comparison log r t f z as p →
    gap (dec6 ∘ as.foldl push t) f = 0 →
    p.cap ≠ treeFor (as.foldl push t) f.z.length rs →
    Failure log (capSite r rs f (as.foldl push t) p.cap)
  | value {r : Round} {rs : List Round} {t : Col} {f z : Fold} {as : List Elem} {p : Receipt} :
    DenseWireShift.Recorded r f z as p → Comparison log r t f z as p →
    gap (dec6 ∘ as.foldl push t) f = 0 →
    p.cap = treeFor (as.foldl push t) f.z.length rs →
    p.data ≠ outside (as.foldl push t) f.z.length p.outside →
    DenseWireShift.received (dec6 ∘ as.foldl push t) r f as p ≠ 0 →
    Failure log (valueSite r f (as.foldl push t) p.v p.outside p.data)
  | opening {r : Round} {rs : List Round} {t : Col} {f z : Fold} {as : List Elem} {p : Receipt}
      {j : Hit} :
    DenseWireShift.Recorded r f z as p → Comparison log r t f z as p →
    gap (dec6 ∘ as.foldl push t) f = 0 →
    p.cap = treeFor (as.foldl push t) f.z.length rs →
    p.data = outside (as.foldl push t) f.z.length p.outside →
    j ∈ p.hits → j.data ≠ leaves r t f.z.length j.q.tree →
    Hit.checked (DenseShift.context r f as p.d) j →
    j.q.index = DenseWhir.query r p.raw j.q.input →
    j.q.tree = DenseWhir.tree r j.q.index →
    ((r::rs = DenseWhir.schedule.tail ∧ f.cap ≠ DenseFoldSeries.cap r t f.z.length) ∨
      ∃ h ∈ p.hits, Hit.bad (DenseShift.context r f as p.d) (leaves r t f.z.length) h) →
    Failure log (leafSite (valueSite r f (as.foldl push t) p.v p.outside p.data).paid
      Kind.opening r t f.z.length (j.q,j.data))
  | coefficients {f z : Fold} {t : Col} {as : List Elem} {ws : Words} {m : State} :
    DenseFoldSeries.Terminal log t f z as →
    DenseWhir.commit f.s 12 true = some (ws,m) → ws ≠ affine (as.foldl push t) →
    reported ws - reference (dec6 ∘ as.foldl push t) ≠ 0 →
    Failure log (finalSite f (as.foldl push t) ws)
  | terminal {f z : Fold} {t : Col} {as : List Elem} {ws raw : Words} {j : Hit}
      {m b : State} {w : DenseWhir.Window} {hs : List Hit} :
    DenseFoldSeries.Terminal log t f z as →
    DenseWhir.commit f.s 12 true = some (ws,m) →
    DenseWhir.gate m lastRound.queryBits lastRound.blocks = some (raw,b) →
    History (DenseTerminal.context lastRound f as ws) (DenseWhir.ordered lastRound raw)
      {c := b.c} w.stack hs → ws = affine (as.foldl push t) →
    gap (dec6 ∘ as.foldl push t) f = 0 →
    j ∈ hs → j.data ≠ leaves lastRound t f.z.length j.q.tree →
    Hit.checked (DenseTerminal.context lastRound f as ws) j →
    j.q.index = DenseWhir.query lastRound raw j.q.input →
    j.q.tree = DenseWhir.tree lastRound j.q.index →
    DenseLastCheck.agrees (dec6 ∘ as.foldl push t) f as j →
    (∃ h ∈ hs, Hit.bad (DenseTerminal.context lastRound f as ws)
      (leaves lastRound t f.z.length) h) →
    Failure log (leafSite (finalSite f (as.foldl push t) ws).paid
      Kind.terminal lastRound t f.z.length (j.q,j.data))

def Cases (log : DensePrior.Log) (xs : List Site) := ∀ i x, Violated xs i x → Failure log x

theorem peel {b : Site} (bad : Violated (b::xs) i x) :
    (x = b ∧ ¬ Good b) ∨ (Good b ∧ ∃ k, Violated xs k x) := by
  obtain ⟨pre,post,eq,_,ok,ne⟩ := bad
  cases pre with
  | nil =>
    have same := (List.cons.inj eq).1
    subst x
    exact .inl ⟨rfl,ne⟩
  | cons a pre =>
    obtain ⟨rfl,tail⟩ := List.cons.inj eq
    exact .inr ⟨ok _ List.mem_cons_self,pre.length,pre,post,tail,rfl,
      fun j m => ok j (List.mem_cons_of_mem _ m),ne⟩

theorem cutFirst (h : Violated (xs ++ ys) i x) :
    (∃ k, Violated xs k x) ∨ (Clean xs ∧ ∃ k, Violated ys k x) := by
  induction xs generalizing i with
  | nil => exact .inr ⟨by simp [Clean],i,h⟩
  | cons b xs ih =>
    rcases peel h with ⟨rfl,ne⟩ | ⟨good,k,tail⟩
    · exact .inl ⟨0,[],xs,rfl,rfl,by simp [Clean],ne⟩
    have add : ∀ pre : List Site, Clean pre → Clean (b::pre) := by
      intro pre ok j m
      rcases List.mem_cons.mp m with rfl | mem
      · exact good
      · exact ok j mem
    rcases ih tail with ⟨_,pre,post,rfl,_,ok,ne⟩ | ⟨ok,rest⟩
    · exact .inl ⟨_,b::pre,post,rfl,rfl,add _ ok,ne⟩
    · exact .inr ⟨add _ ok,rest⟩

theorem blockCases {us : List Elem} {steps : List Nat}
    (ins : Inspect t f us steps g as) (read : block steps t f = some xs) : Cases log xs := by
  induction ins generalizing xs with
  | nil =>
    cases read
    intro i x h
    exact (Nat.not_lt_zero _ (located h).2.1).elim
  | @cons t f m g us as i ks z zs ws d one draw _ _ _ alt _ ih =>
    simp only [block,DenseFoldSeries.reset one,Bind.bind,Option.bind_some,List.headD_cons,
      pure,← draw.words.1,Option.bind_eq_some_iff] at read
    obtain ⟨tail,run,eq⟩ := read
    cases eq
    intro k x h
    rcases peel h with ⟨rfl,ne⟩ | ⟨_,j,bad⟩
    · obtain ⟨dif,nz,deg,ev⟩ := alt.2.2.resolve_left (fun clean => ne clean.1)
      exact .quadratic draw dif nz deg ev
    · exact ih run j x bad

theorem changeCases (rec' : DenseWireShift.Recorded r f z as p) (comp : Comparison log r t f z as p)
    (zero : gap (dec6 ∘ as.foldl push t) f = 0) (rs : List Round)
    (inCap : r::rs = DenseWhir.schedule.tail ∨ f.cap = DenseFoldSeries.cap r t f.z.length) :
    Cases log (changes r rs t f as p) := by
  intro i x h
  rcases peel h with ⟨rfl,ne⟩ | ⟨cs,k,next⟩
  · exact .nextCap (rs := rs) rec' comp zero ne
  rcases peel next with ⟨rfl,ne⟩ | ⟨value,j,bad⟩
  · exact .value (rs := rs) rec' comp zero cs ne (valueDiff (t := t) rec' ne)
  have loc := located bad
  obtain ⟨hit,mem,eq,valid,idx,tree,fault⟩ :=
    leaf_origin (ctx := DenseShift.context r f as p.d) (raw := p.raw) (t := t)
      (n := f.z.length) (tag := Kind.opening)
      (a := (valueSite r f (as.foldl push t) p.v p.outside p.data).paid)
      rec'.history (List.mem_of_getElem? loc.1)
  subst x
  refine .opening (rs := rs) rec' comp zero cs value mem loc.2.2 valid idx tree ?_
  rcases fault loc.2.2 with cap | clash
  · exact .inl ⟨inCap.resolve_right cap,cap⟩
  · exact .inr clash

theorem finalCases {ws raw : Words} {m : State} {w : DenseWhir.Window} {hs : List Hit}
    (term : DenseFoldSeries.Terminal log t f z as)
    (com : DenseWhir.commit f.s 12 true = some (ws,m))
    (gate : DenseWhir.gate m lastRound.queryBits lastRound.blocks = some (raw,b))
    (hist : History (DenseTerminal.context lastRound f as ws) (DenseWhir.ordered lastRound raw)
      {c := b.c} w.stack hs)
    (end' : EndCheck t f as ws hs)
    (inCap : f.cap = DenseFoldSeries.cap lastRound t f.z.length) :
    Cases log (finals t f as ws hs) := by
  intro i x h
  rcases peel h with ⟨rfl,ne⟩ | ⟨same,k,bad⟩
  · exact .coefficients term com ne (affineDiff (t := as.foldl push t) com ne)
  have loc := located bad
  obtain ⟨hit,mem,eq,valid,idx,tree,fault⟩ :=
    leaf_origin (ctx := DenseTerminal.context lastRound f as ws) (raw := raw) (t := t)
      (n := f.z.length) (tag := Kind.terminal) (a := (finalSite f (as.foldl push t) ws).paid)
      hist (List.mem_of_getElem? loc.1)
  subst x
  obtain ⟨_,gapZero,agrees⟩ := end' same
  exact .terminal (w := w) term com gate hist same gapZero mem loc.2.2 valid idx tree
    (agrees hit mem) ((fault loc.2.2).resolve_left (fun ne => ne inCap))

theorem finalRead (ok : DenseWhir.finish lastRound f as = some z)
    (term : DenseFoldSeries.Terminal log t f z as) (pre : Before a f.s) (post : After z.s y) :
    ∃ rows, endRows t f as = some rows ∧ rows.length = 1 + lastRound.queries ∧
      Covered log a y rows ∧ (f.cap = DenseFoldSeries.cap lastRound t f.z.length → Cases log rows) := by
  have saved := term
  obtain ⟨ws,m,raw,b,w,hs,d,com,gate,read,point,_,guarded,_,hist,len,_⟩ := term
  have obs : DenseTapeCut.observed hs =
      DenseTapeCut.items lastRound (DenseWhir.ordered lastRound raw) [] b.c.tape :=
    (DenseTapeCut.track hist).1
  have check := end_check (b := b) read hist point guarded t
  refine ⟨finals t f as ws hs,?_,?_,?_,finalCases (w := w) saved com gate hist check⟩
  · simp only [endRows,com,gate,Bind.bind,Option.bind_some,pure,finals,obs]
  · change (finals t f as ws hs).length = 1 + 23
    rw [finals,boundary,List.length_cons,List.length_map,DenseTapeCut.observed,List.length_map,
      len,Nat.add_comm]
  · intro P _ x m'
    refine ⟨?_,.last (w := w) ok saved com gate hist
      check m'⟩
    refine paidBoundary ?_ m'
    exact ⟨pre,m,raw,b,com,gate,post.transfer (finish_history ok com gate)⟩

def NonemptyRounds (rs : List Round) := ∀ r ∈ rs, 0 < r.folds

theorem positive : NonemptyRounds DenseWhir.schedule.tail := by
  have h : DenseWhir.schedule.tail.all (fun r => decide (0 < r.folds)) = true := by
    decide +kernel
  exact fun r m => of_decide_eq_true (List.all_eq_true.mp h r m)

theorem seriesRead (survey : Survey log rs t f z) (live : NonemptyRounds rs)
    (pre : Before a f.s) (post : After z.s y) :
    ∃ rows, audit rs t f = some rows ∧ rows.length = (rs.map size).sum ∧
      After f.s y ∧ Covered log a y rows ∧ (Arrived rs t f → Cases log rows) ∧
      (Wrong (dec6 ∘ t) f → HeadFault rows t f) := by
  induction survey with
  | @last t f b z as run ins ok term =>
    have folds := ConcreteActions.folds run
    have end' := post.back (ConcreteActions.finish ok)
    obtain ⟨front,read,n,after,one,head,_⟩ := blockRead log ins pre end'
    obtain ⟨tail,stop,m,two,late⟩ := finalRead ok term (pre.extend folds) post
    have pos : 0 < (List.range lastRound.folds).length := by
      rw [List.length_range]
      exact live _ List.mem_cons_self
    have zero : lastRound.oodBits = 0 := rfl
    refine ⟨front ++ tail,?_,?_,after,one.append two,?_,fun wrong => (head pos wrong).extend tail⟩
    · unfold DenseQuadratic.Run at run
      simp only [audit,read,run,Bind.bind,Option.bind_some,ite_eq_left zero,stop,pure]
    · rw [List.length_append,n,m,List.length_range,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero,size,ite_eq_left zero,Nat.add_assoc]
    · intro arrival i x bad
      rcases cutFirst bad with ⟨k,h⟩ | ⟨_,k,h⟩
      · exact blockCases ins read k x h
      · have ne : [lastRound] ≠ DenseWhir.schedule.tail := by
          intro eq
          have impossible := congrArg List.length eq
          exact (by decide : (1:Nat) ≠ 5) impossible
        exact late ((retained ins run arrival).resolve_left ne) k x h
  | @more r rs t f b g z as p more lay run ins step rec' comp _ ih =>
    have folds := ConcreteActions.folds run
    have advance := ConcreteActions.update step
    have before := pre.extend folds
    obtain ⟨tail,readTail,nt,after,tailCovered,late,_⟩ :=
      ih (fun q m => live q (List.mem_cons_of_mem r m)) (before.extend advance) post
    obtain ⟨front,read,n,start,one,head,lastGap⟩ := blockRead log ins pre (after.back advance)
    obtain ⟨change,nc⟩ := changeRead rec' rs t
    have pos : 0 < (List.range r.folds).length := by
      rw [List.length_range]
      exact live _ List.mem_cons_self
    have len := (DensePaths.retained run).2.2
    rw [List.length_range,List.length_nil,Nat.zero_add] at len
    let mid := changes r rs t b as p
    refine ⟨front ++ (mid ++ tail),?_,?_,start,?_,?_,
      fun wrong => (head pos wrong).extend (mid ++ tail)⟩
    · unfold DenseQuadratic.Run at run
      simp only [audit,read,run,Bind.bind,Option.bind_some,ite_eq_right more,change,step,
        readTail,pure,mid]
    · unfold mid
      rw [List.length_append,List.length_append,n,nc,nt,List.length_range,List.map_cons,
        List.sum_cons,size,ite_eq_right more]
      omega
    · intro P clear x mem
      rcases List.mem_append.mp mem with left | right
      · exact one P (fun w => (clear w).left) x left
      rcases List.mem_append.mp right with m | m
      · refine ⟨changePaid rec' before after m,.update (rs := rs) rec' comp ?_ m⟩
        intro w
        have zero := lastGap t rfl (clear w).left (.inl pos)
        exact correction lay len rec' zero (exact_change (clear w).right.left)
      · exact tailCovered P (fun w => (clear w).right.right) x m
    · intro arrival i x bad
      rcases cutFirst bad with ⟨k,h⟩ | ⟨clean,k,h⟩
      · exact blockCases ins read k x h
      rcases cutFirst h with ⟨j,fail⟩ | ⟨matched,j,fail⟩
      · exact changeCases rec' comp (lastGap t rfl clean (.inl pos)) rs
          (retained ins run arrival) j x fail
      · exact late (carried rec' matched) j x fail

attribute [local irreducible] DenseWhir.schedule DenseWhir.begin? DenseWhir.round
attribute [local irreducible] DenseWhir.registered DenseWorkers.inputs DenseWorkers.advance
attribute [local irreducible] DenseProduct.products DenseProduct.standards DenseWhir.checkedLayer
attribute [local irreducible] DenseSerialFFT.columns

/-- A successful independent replay supplies exactly one ordered list. -/
def Report (v : View) (e tape calls reads actions : Words) (s : Session) (u : Fold)
    (jobs : Masks.Jobs) (rows : List Site) :=
  let col := DenseNextCommit.column s jobs
  audit DenseWhir.schedule.tail col s.post = some rows ∧ rows.length = 297 ∧
    Covered [] (ConcreteActions.entry v e tape calls reads actions) u.s rows ∧
    (∀ log : DensePrior.Log, DenseDriver.Fits concrete log →
      Covered log (ConcreteActions.entry v e tape calls reads actions) u.s rows) ∧
    Cases [] rows ∧ (∀ log : DensePrior.Log, DenseDriver.Fits concrete log → Cases log rows) ∧
    (Wrong (DenseFirstRound.targetTable s jobs) s.post → HeadFault rows col s.post)

variable {jobs : Masks.Jobs}

theorem report (h : Verified v e ref tape calls reads actions u s)
    (ind : Independent v e ref tape calls reads actions u s jobs) :
    ∃ rows, Report v e tape calls reads actions s u jobs rows := by
  have post : After u.s u.s := ⟨[],(List.append_nil _).symm⟩
  obtain ⟨rows,run,len,_,covered,failed,head⟩ :=
    seriesRead ind.2.2.1 positive (basePrefix h) post
  have compare (log : DensePrior.Log) (fits : DenseDriver.Fits concrete log) :
      Covered log (ConcreteActions.entry v e tape calls reads actions) u.s rows ∧ Cases log rows := by
    obtain ⟨ys,read,_,_,tr,localCases,_⟩ :=
      seriesRead (ind.2.2.2.2.1 log fits).1 positive (basePrefix h) post
    have eq := Option.some.inj (read.symm.trans run)
    subst ys
    exact ⟨tr,localCases (.inl rfl)⟩
  refine ⟨rows,run,len.trans count.1,covered,fun l fits => (compare l fits).1,failed (.inl rfl),
    fun l fits => (compare l fits).2,?_⟩
  rw [← ind.2.1]
  exact head

theorem report_unique (h : Report v e tape calls reads actions s u jobs xs)
    (k : Report v e tape calls reads actions s u jobs ys) : xs = ys :=
  Option.some.inj (h.1.symm.trans k.1)

theorem siteBound (h : Report v e tape calls reads actions s u jobs xs)
    (bad : Violated xs i x) : i < 297 := by
  rw [← h.2.1]
  exact (located bad).2.1

theorem prefixBound (h : Report v e tape calls reads actions s u jobs xs)
    (n : Nat) : (xs.take n).length ≤ 297 := by
  rw [List.length_take,h.2.1]
  exact min_le_right _ _

theorem firstCovered (h : Report v e tape calls reads actions s u jobs xs)
    (bad : Violated xs i x) :
    i < 297 ∧ xs[i]? = some x ∧ ¬ Good x ∧
    (∃ l k, Position (ConcreteActions.entry v e tape calls reads actions) u.s x.paid l k) ∧
    Origin [] (Clean xs) x ∧
    ∀ log : DensePrior.Log, DenseDriver.Fits concrete log → Origin log (Clean xs) x := by
  obtain ⟨atX,_,ne⟩ := located bad
  have mem := List.mem_of_getElem? atX
  obtain ⟨pay,origin⟩ := h.2.2.1 (Clean xs) id x mem
  exact ⟨siteBound h bad,atX,ne,position pay,origin,
    fun log fits => (h.2.2.2.1 log fits (Clean xs) id x mem).2⟩

/-! Chronological worker exposures. The full digest is located by the clock.
The winning probe occurs before the join and is located by its issue, even
if a previous job read the same key. -/
open Observed (Observation)
open DenseWorkers (Job)

variable {js : List Job} {os : List Observation} {j : Job} {k n : Nat}
  {st ev bs : List NC4.Sparse.Byte} {worker : DenseWorkers.State}

def Ordered (js : List Job) (os : List Observation) (k : Nat) (j : Job) :=
  ∃ (pre mid tail : List Observation) (p : ProbePacket.Packet),
    let head := pre ++ .work (.probe k p) :: mid
    let endLog := .event (2*k+1) :: tail
    let key := DenseCharges.chosen j
    os = head ++ .digest (2*k) j.digest :: endLog ∧
    head.length = DenseJobClock.total (js.take k) + DenseJobClock.work j + 2 ∧
    p.value = DenseWinners.winner j ∧ p.passed = true ∧
    DenseWinners.Occurs os k j pre.length ∧
    (∀ i, DenseWinners.Occurs os k j i → i = pre.length) ∧
    ((head.flatMap (DenseControl.bill js)).filterMap DenseCharges.shortKey).length =
      (DenseWorkers.tickets 0 head).length ∧
    (head.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey =
      (js.take k).map DenseCharges.chosen ∧
    (DenseControl.expose js os concrete).reads =
      pre.flatMap (DenseControl.bill js) ++
        (.partialWord key p.raw :: mid.flatMap (DenseControl.bill js)) ++
        (.full key (concrete key) :: endLog.flatMap (DenseControl.bill js))

theorem chronological (plan : DenseWorkers.inputs u.s st ev = some js)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some worker)
    (done : DenseWorkers.done worker n = true) (pos : js[k]? = some j) : Ordered js os k j := by
  have enough : k < worker.sid := by
    rw [(DenseWorkers.closed done).2.2.1,← (DenseWorkers.inputs_index plan).2.2.2.1]
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp pos
    exact lt
  have early : DenseWorkerJoin.early k ({rest := js} : DenseWorkers.State) := by
    cases k with
    | zero => exact .inr ⟨rfl,.inl rfl⟩
    | succ k => exact .inl (Nat.succ_pos k)
  obtain ⟨front,rest,q,splitLog,part,wait,sid,finish⟩ :=
    DenseWorkerJoin.cut early enough run
  let head := front ++ [Observation.event (2*k)]
  obtain ⟨j',more,tail,queue,eq⟩ :=
    DenseWorkerJoin.following (u := worker) wait (by rw [sid]; exact enough) finish
  rw [sid] at eq
  have jobsLeft : q.rest = js.drop k := by rw [← sid]; exact (DenseWorkers.run part).jobs js rfl
  have next : (js.drop k)[0]? = some j := by rw [List.getElem?_drop,Nat.add_zero,pos]
  rw [← jobsLeft,queue] at next
  have same : j' = j := Option.some.inj next
  subst j'
  have observed : os = head ++ .digest (2*k) j.digest :: .event (2*k+1) :: tail := by
    exact splitLog.trans (congrArg (fun log => head ++ log) eq)
  obtain ⟨d,clock,time,_⟩ := DenseJobClock.scan part (b := 0) rfl
  change 0 + DenseJobClock.total js = d + DenseJobClock.total q.rest at time
  have total : DenseJobClock.total js =
      DenseJobClock.total (js.take k) + DenseJobClock.total (js.drop k) := by
    unfold DenseJobClock.total
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  rw [jobsLeft,total,Nat.zero_add] at time
  have start : DenseJobClock.total (js.take k) = d := Nat.add_right_cancel time
  have stamp : head.length = DenseJobClock.total (js.take k) + DenseJobClock.work j + 2 := by
    have tick : q.tick = 0 + head.length := (DenseWorkers.run part).tick
    rw [DenseJobClock.clock,wait,queue] at clock
    rw [start,← Nat.zero_add head.length,← tick]
    exact clock
  have init : DenseWinners.Tracks head js ({rest := js} : DenseWorkers.State) :=
    ⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim,trivial⟩
  have cur := (DenseWinners.tracks_run init (List.Subset.refl _) part).2.2
  rw [wait,sid] at cur
  obtain ⟨p,mem,nonce,pass⟩ := cur j pos _ (DenseWinners.passing plan pos).1
  obtain ⟨i,lt,issue⟩ := List.mem_iff_getElem.mp mem
  let pre := head.take i
  let mid := head.drop (i+1)
  have atProbe : head = pre ++ .work (.probe k p) :: mid := by
    have eq := (List.take_append_drop i head).symm
    rw [List.drop_eq_getElem_cons lt,issue] at eq
    exact eq
  have here : DenseWinners.Occurs os k j pre.length := by
    refine ⟨p,?_,nonce⟩
    rw [observed,atProbe,List.append_assoc,List.getElem?_append_right (le_refl _),Nat.sub_self]
    all_goals rfl
  obtain ⟨_,_,only⟩ := DenseWinners.once plan run done pos
  obtain ⟨count,left⟩ := DenseWorkerPending.queue (js := js) (by rfl) part
  have paid : (head.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey =
      (js.take k).map DenseCharges.chosen := by
    have split : js.map DenseCharges.chosen =
        (js.take k).map DenseCharges.chosen ++ (js.drop k).map DenseCharges.chosen := by
      rw [← List.map_append,List.take_append_drop]
    rw [DenseCharges.queue,DenseCharges.queue,wait,jobsLeft] at left
    exact List.append_cancel_right (left.symm.trans split)
  refine ⟨pre,mid,tail,p,?_⟩
  dsimp only
  rw [← atProbe]
  refine ⟨observed,stamp,nonce,pass,here,fun i hi => (only i hi).trans (only _ here).symm,
    count,paid,?_⟩
  have half : 2*k/2 = k := by omega
  rw [(DenseControl.recovery plan run done).2.1,observed,atProbe]
  simp only [List.flatMap_append,List.flatMap_cons,DenseControl.bill,pos,half,nonce,
    DenseCharges.chosen,List.singleton_append]

def BoundSite (a y : State) (js : List Job) (os : List Observation) (x : Site) :=
  let t := x.paid
  ∃ l h, Position a y t l h ∧
    DenseOccurrence.Bound js os t.job t.key l h t.bits ∧
    ∃ j, js[t.job]? = some j ∧ Ordered js os t.job j

theorem binding (plan : DenseWorkers.inputs u.s st ev = some js)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some worker)
    (done : DenseWorkers.done worker n = true) (paid : Paid a u.s x.paid) :
    BoundSite a u.s js os x := by
  obtain ⟨l,h,pos⟩ := position paid
  have copy := pos
  obtain ⟨_,_,_,_,_,_,_,_,_,_,job,_⟩ := copy
  have bound := DenseOccurrence.bind_at (f := u) (k := x.paid.job) (seed := x.paid.key)
    (l := l) (h := h) (bits := x.paid.bits) plan run done job
  have saved := bound
  obtain ⟨j,_,_,atJ,_⟩ := bound
  exact ⟨l,h,pos,saved,j,atJ,chronological plan run done atJ⟩

def Discards (js : List Job) (os : List Observation) (w : DenseWorkers.State) :=
  let issues := ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset
  36 ≤ w.issued ∧ w.sid = 36 ∧ issues.card = w.issued ∧
    ∃ skipped : Finset Nat, skipped.card = w.issued-w.sid ∧
      ∀ i, i ∈ skipped ↔ i ∈ issues ∧ ¬ DenseWinners.IsWinner js os i

/-- A successful prefix of the streaming decoder need not be at EOF.
Count every issue in the consumed part. A full read belongs to the prefix
or stays in the pending queue, solely according to its ordinal. -/
theorem prefixStream {stream : ObservationWire.Stream}
    (seg : DenseWorkers.Segments js bs stream worker) :
    ∃ os d, ObservationWire.Reached bs os stream ∧
      os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some worker ∧
      DenseJobClock.clock d worker ∧
      DenseJobClock.total js = d + DenseJobClock.total worker.rest ∧
      DenseJobClock.stamps 0 js = (DenseDrawClock.events 0 os).map Prod.snd ++
        DenseJobClock.remaining d worker ∧
      worker.tick = os.length ∧ worker.issued = (DenseWorkers.tickets 0 os).length ∧
      ((os.flatMap (DenseControl.bill js)).filterMap DenseCharges.shortKey).length =
        worker.issued ∧
      js.map DenseCharges.chosen =
        (os.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey ++
          DenseCharges.queue worker := by
  obtain ⟨os,reached,chunk⟩ := DenseWorkers.segments seg
  have run := (DenseWorkers.chunk_iff.mp chunk).2
  obtain ⟨d,clock,time,rem⟩ := DenseJobClock.scan run (b := 0) rfl
  obtain ⟨probes,queue⟩ := DenseWorkerPending.queue (js := js) (by rfl) run
  have t : 0 + DenseJobClock.total js = d + DenseJobClock.total worker.rest := time
  have issued : worker.issued = (DenseWorkers.tickets 0 os).length :=
    (DenseWorkers.run run).issued.trans (Nat.zero_add _)
  exact ⟨os,d,reached,run,clock,(Nat.zero_add _).symm.trans t,rem,
    (DenseWorkers.run run).tick.trans (Nat.zero_add _),issued,probes.trans issued.symm,queue⟩

theorem pendingAt {os : List Observation} {key : Words}
    (queue : js.map DenseCharges.chosen =
      (os.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey ++
        DenseCharges.queue worker)
    (atJob : (js.map DenseCharges.chosen)[k]? = some key) :
    let full := (os.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey
    (k < full.length ∧ full[k]? = some key) ∨
      (full.length ≤ k ∧ (DenseCharges.queue worker)[k-full.length]? = some key) := by
  intro full
  rw [queue] at atJob
  rcases lt_or_ge k full.length with before | pending
  · rw [List.getElem?_append_left before] at atJob
    exact .inl ⟨before,atJob⟩
  · rw [List.getElem?_append_right pending] at atJob
    exact .inr ⟨pending,atJob⟩

theorem physical (rep : Report v e tape calls reads actions s u jobs xs)
    {ws : Words} {ds : DenseDrawOrder.Advances} {stream : ObservationWire.Stream}
    (pass : DenseJobClock.check u tape st ev ws = some (js,ds))
    (seg : DenseWorkers.Segments js bs stream worker)
    (eof : ObservationWire.finish stream = true)
    (done : DenseWorkers.done worker stream.count = true) :
    js.map Job.key = u.s.history.reverse ∧ js.length = 36 ∧
    DenseJobClock.total js = stream.count ∧
    ∃ os, ObservationWire.decode bs = some os ∧
      DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) stream.count =
        some (DenseJobClock.stamps 0 js) ∧
      ds = (DenseDrawClock.expand ((DenseDrawClock.events 0 os).map Prod.snd)).zip
        (DenseDrawPlan.inputs tape concrete (js.map Job.key)) ∧
      ds.length = 77 ∧ ws = ds.flatMap DenseDrawWire.frame ∧
      Discards js os worker ∧
      (∀ x ∈ xs, BoundSite (ConcreteActions.entry v e tape calls reads actions) u.s js os x) ∧
      ∀ i x, Violated xs i x →
        BoundSite (ConcreteActions.entry v e tape calls reads actions) u.s js os x := by
  obtain ⟨_,keys,len,time,os,decode,clock,draws,nd,wire⟩ :=
    DenseJobClock.checked pass seg eof done
  obtain ⟨os',dec',run,_⟩ := DenseWorkers.exact_stream seg eof done
  have eq := Option.some.inj (dec'.symm.trans decode)
  subst os'
  have plan : DenseWorkers.inputs u.s st ev = some js := by
    simp only [DenseJobClock.check,Bind.bind,pure,guard,Option.bind_eq_some_iff] at pass
    obtain ⟨_,read,_,_,_,_,res⟩ := pass
    cases res
    exact read
  have all (x : Site) (m : x ∈ xs) :
      BoundSite (ConcreteActions.entry v e tape calls reads actions) u.s js os x :=
    binding plan run done (rep.2.2.1 (Clean xs) id x m).1
  exact ⟨keys,len,time,os,decode,clock,draws,nd,wire,DenseWinners.discarded plan run done,
    all,fun _ _ bad => all _ (List.mem_of_getElem? (located bad).1)⟩

/-! Registration and the mismatch inclusion. The narrower suffix of the
prefix-ledger split has to fail at the very first paid quadratic. -/

def sixth (s : Session) (jobs : Masks.Jobs) :=
  foldSite s.post (DenseNextCommit.column s jobs) (s.post.s.c.tape.take 18)

def SixthLoss (s : Session) (u : Fold) (jobs : Masks.Jobs) (rows : List Site) :=
  let T := DenseFirstRound.targetTable s jobs
  let col := DenseNextCommit.column s jobs
  DenseBaseError.agree jobs s.opening ∧ Wrong T s.post ∧
    DenseWireFlow.Event T s.post DenseWhir.schedule.tail u ∧
    Violated rows 0 (sixth s jobs) ∧ (sixth s jobs).paid.job = 5 ∧
    ∃ g b bs ws d, DenseNextCommit.Observed s u g b bs ws d ∧
      ws ≠ packet col s.post ∧ Difference col s.post ws ≠ 0 ∧
      (Difference col s.post ws).natDegree ≤ 2 ∧
      (DenseBatch.RootHit (Difference col s.post ws) 2 d ∨
        Wrong (dec6 ∘ push col (gamma d)) g)

theorem sixthLoss (h : Verified v e ref tape calls reads actions u s)
    (rep : Report v e tape calls reads actions s u jobs xs)
    (agree : DenseBaseError.agree jobs s.opening)
    (wrong : Wrong (DenseFirstRound.targetTable s jobs) s.post)
    (flow : DenseWireFlow.Event (DenseFirstRound.targetTable s jobs) s.post DenseWhir.schedule.tail u) :
    SixthLoss s u jobs xs := by
  have head := rep.2.2.2.2.2.2 wrong
  obtain ⟨g,b,bs,ws,d,obs⟩ := DenseNextCommit.scheduled h
  refine ⟨agree,wrong,flow,head.first,(DenseNextCommit.clock h).1.1,g,b,bs,ws,d,obs,?_⟩
  have mismatch := (located head.first).2.2
  exact (DenseFoldSeries.alternative obs.draw (DenseNextCommit.column s jobs)).2.2.resolve_left
    (fun clean => mismatch (obs.draw.words.1.symm.trans clean.1))

theorem eliminate (bad : SixthLoss s u jobs xs) :
    ¬ Clean xs ∧ ∀ i x, Violated xs i x → i = 0 ∧ x = sixth s jobs := by
  have atZero := bad.2.2.2.1
  exact ⟨fun ok => (located atZero).2.2 (ok _ (List.mem_of_getElem? (located atZero).1)),
    fun _ _ h => unique h atZero⟩

def LedgerEvent (v : View) (e ref tape calls reads actions : Words)
    (s : Session) (u : Fold) (jobs : Masks.Jobs) (rows : List Site) :=
  ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
    DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
    DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
    (DensePrefixEvents.selected jobs v e tape ∨
      DenseBatch.Earlier ⟨jobs,v.tops,e⟩ ref a b s.gkr ∨
      v.init ≠ DenseBaseError.capOf jobs ∨
      DenseBaseError.conflict jobs s.next (gamma s.foldSeed) s.opening ∨
      SixthLoss s u jobs rows)

theorem inclusion (h : Verified v e ref tape calls reads actions u s)
    (ind : Independent v e ref tape calls reads actions u s jobs)
    (rep : Report v e tape calls reads actions s u jobs xs)
    (bad : ¬ Weighted.Matches jobs v.tops e 6 ref) :
    LedgerEvent v e ref tape calls reads actions s u jobs xs := by
  obtain ⟨a,b,start,prod,steps,ev⟩ := ind.2.2.2.2.2 bad
  refine ⟨a,b,start,prod,steps,?_⟩
  rcases DensePrefixEvents.split h ev with sel | earlier | cap | conflict | ⟨agree,wrong,flow⟩
  · exact .inl sel
  · exact .inr (.inl earlier)
  · exact .inr (.inr (.inl cap))
  · exact .inr (.inr (.inr (.inl conflict)))
  · exact .inr (.inr (.inr (.inr (sixthLoss h rep agree wrong flow))))

def Classified (rows : List Site) :=
  (Clean rows ∧ first rows = none) ∨
    ∃ (i : Fin 297) (x : Site), Violated rows i.val x ∧ ¬ Clean rows ∧
      Failure [] x ∧ (∀ l : DensePrior.Log, DenseDriver.Fits concrete l → Failure l x) ∧
      ∀ j z, Violated rows j z → j = i.val ∧ z = x

theorem classify (rep : Report v e tape calls reads actions s u jobs xs) : Classified xs := by
  rcases partition xs with ⟨ok,_⟩ | ⟨no,i,x,bad⟩
  · exact .inl ⟨ok,first_none.mpr ok⟩
  · exact .inr ⟨⟨i,siteBound rep bad⟩,x,bad,no,rep.2.2.2.2.1 i x bad,
      fun l fits => rep.2.2.2.2.2.1 l fits i x bad,fun _ _ h => unique h bad⟩

structure Submission where
  owner : Words
  e : Words
  ref : Words
  tape : Words
  calls : Words
  reads : Words
  actions : Words
  sm : List NC4.Sparse.Byte
  em : List NC4.Sparse.Byte
  st : List NC4.Sparse.Byte
  ev : List NC4.Sparse.Byte
  jobs : Masks.Jobs

def Submission.ok (d : Submission) :=
  DenseWhir.registered d.owner d.e d.ref d.tape d.calls d.reads d.actions d.sm d.em d.st d.ev

def Submission.view (d : Submission) := App.parse d.owner

def Submission.bad (d : Submission) :=
  d.ok = true ∧ ¬ Weighted.Matches d.jobs d.view.tops d.e 6 d.ref

structure Checked (d : Submission) (s : Session) (u : Fold) (xs : List Site) : Prop where
  registration : d.ok = true
  decoded : App.decode d.owner = some d.view
  top : Masks.TopOK d.view.tops = true
  memory : ∃ m, readRun d.sm d.em = some m ∧ checkedDraw (seed d.view) m d.sm d.em d.e = true
  accepted : DenseWhir.accepted d.view d.e d.ref d.tape d.calls d.reads d.actions d.st d.ev = true
  verified : Verified d.view d.e d.ref d.tape d.calls d.reads d.actions u s
  finished : DenseWhir.finished u.s = true
  events : DenseWhir.matchEvents u.s d.st d.ev = true
  concreteActions : ∃ es fs, ConcreteActions.Complete d.view d.e d.reads d.actions u es fs
  independent : Independent d.view d.e d.ref d.tape d.calls d.reads d.actions u s d.jobs
  report : Report d.view d.e d.tape d.calls d.reads d.actions s u d.jobs xs
  classification : Classified xs
  cover : ¬ Weighted.Matches d.jobs d.view.tops d.e 6 d.ref →
    LedgerEvent d.view d.e d.ref d.tape d.calls d.reads d.actions s u d.jobs xs

variable {d : Submission}

theorem registered (ok : d.ok = true) : ∃ s u xs, Checked d s u xs := by
  have raw := ok
  unfold Submission.ok DenseWhir.registered at raw
  split at raw
  · rename_i v m decoded memory
    have viewEq : d.view = v := (canonical_owner decoded).2.2.2.2
    subst v
    simp only [Bool.and_eq_true] at raw
    obtain ⟨_,u,_,_,_,_,_,_,replay,_⟩ := DenseWhir.coverage raw.2
    obtain ⟨s,h⟩ := DenseReceived.extract replay
    have guards := raw.2
    simp only [DenseWhir.accepted,replay,Bool.and_eq_true] at guards
    have ind := DenseFoldSeries.independent h raw.1.1 d.jobs
    obtain ⟨rows,rep⟩ := report h ind
    exact ⟨s,u,rows,ok,decoded,raw.1.1,⟨m,memory,raw.1.2⟩,raw.2,h,guards.1,guards.2,
      ConcreteActions.complete replay guards.1,ind,rep,classify rep,inclusion h ind rep⟩
  · contradiction

/-- The classification cannot depend on the extraction proof or the chosen
comparison log. Only the comparison jobs in the submission are held fixed. -/
theorem sameRows {s' : Session} {u' : Fold} (l : Checked d s u xs) (r : Checked d s' u' ys) :
    xs = ys := by
  have h := l.verified
  have k := r.verified
  have front := Option.some.inj (h.front.symm.trans k.front)
  have lo := Option.some.inj (h.low.symm.trans k.low)
  have hi := Option.some.inj (h.high.symm.trans k.high)
  have base := h.begin_
  rw [lo,hi,front] at base
  have start := Option.some.inj (base.symm.trans k.begin_)
  have seed := h.batch.result
  rw [start,k.batch.result] at seed
  have fold := h.fold
  rw [start] at fold
  obtain ⟨next,alphas⟩ := Prod.mk.inj (Option.some.inj (fold.symm.trans k.fold))
  have alpha := (List.cons.inj alphas).1
  have upd := h.update
  rw [next,alpha] at upd
  have post := Option.some.inj (upd.symm.trans k.update)
  have left := l.report.1
  have right := r.report.1
  rw [DenseNextCommit.column,← seed,alpha,post] at left
  rw [DenseNextCommit.column] at right
  exact Option.some.inj (left.symm.trans right)

def At (d : Submission) (i : Fin 297) (x : Site) :=
  ∃ s u xs, Checked d s u xs ∧ Violated xs i.val x

theorem disjoint {i j : Fin 297} {z : Site} (one : At d i x) (two : At d j z) :
    i = j ∧ x = z := by
  obtain ⟨_,_,xs,l,h⟩ := one
  obtain ⟨_,_,ys,r,k⟩ := two
  have eq := sameRows l r
  subst ys
  have pair := unique h k
  exact ⟨Fin.ext pair.1,pair.2⟩

/-- The source is within the paid tail, including the last query job.
The prefix starts at the base return, independently of the owner prefix
used for the absolute action and read offsets. -/
theorem jobIndex (h : Checked d s u xs) (mem : x ∈ xs) :
    ∃ k : Fin 31, x.paid.job = 5 + k.val ∧
      ∃ l r, Position (ConcreteActions.entry d.view d.e d.tape d.calls d.reads d.actions)
        u.s x.paid l r := by
  have pre : Before s.post.s s.post.s := ⟨[],rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩
  have post : After u.s u.s := ⟨[],(List.append_nil _).symm⟩
  obtain ⟨rows,run,_,_,covered,_⟩ := seriesRead h.independent.2.2.1 positive pre post
  have eq := Option.some.inj (run.symm.trans h.report.1)
  subst rows
  obtain ⟨es,span⟩ := (covered (Clean xs) id x mem).1.1
  have index := congrArg List.length span.history
  rw [List.length_reverse,List.length_append,List.length_reverse,
    (DenseNextCommit.clock h.verified).1.1] at index
  have place := position (h.report.2.2.1 (Clean xs) id x mem).1
  obtain ⟨l,r,pos⟩ := place
  have copy := pos
  obtain ⟨_,_,_,_,_,_,_,_,_,_,job,_⟩ := copy
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp job
  obtain ⟨_,_,inv⟩ := h.concreteActions
  rw [inv.toInventory.searches,Ticket.job,index] at lt
  exact ⟨⟨(es.flatMap ConcreteActions.Event.jobs).length,by omega⟩,index,l,r,pos⟩

theorem attached (h : Checked d s u xs) (bad : Violated xs i x)
    {ws : Words} {ds : DenseDrawOrder.Advances} {stream : ObservationWire.Stream}
    (pass : DenseJobClock.check u d.tape d.st d.ev ws = some (js,ds))
    (seg : DenseWorkers.Segments js bs stream worker)
    (eof : ObservationWire.finish stream = true)
    (done : DenseWorkers.done worker stream.count = true) :
    i < 297 ∧ Failure [] x ∧ (∃ k : Fin 31, x.paid.job = 5+k.val) ∧
    ∃ os, ObservationWire.decode bs = some os ∧ Discards js os worker ∧
      BoundSite (ConcreteActions.entry d.view d.e d.tape d.calls d.reads d.actions)
        u.s js os x := by
  obtain ⟨k,num,_⟩ := jobIndex h (List.mem_of_getElem? (located bad).1)
  obtain ⟨_,_,_,os,decode,_,_,_,_,skip,_,bind⟩ := physical h.report pass seg eof done
  exact ⟨siteBound h.report bad,h.report.2.2.2.2.1 i x bad,⟨k,num⟩,os,decode,skip,bind i x bad⟩

theorem stoppedSubmission (d : Submission) :
    (d.ok = false ∧ ¬ ∃ i x, At d i x) ∨
    (∃ s u xs, Checked d s u xs ∧ Clean xs ∧ ¬ ∃ i x, At d i x) ∨
    (∃ i x, At d i x ∧ ∀ j y, At d j y → j = i ∧ y = x) := by
  cases ok : d.ok with
  | false =>
    refine .inl ⟨rfl,?_⟩
    rintro ⟨_,_,_,_,_,h,_⟩
    have impossible := ok.symm.trans h.registration
    contradiction
  | true =>
    obtain ⟨s,u,xs,h⟩ := registered ok
    rcases h.classification with ⟨clean,none⟩ | ⟨i,x,bad,_⟩
    · refine .inr (.inl ⟨s,u,xs,h,clean,?_⟩)
      rintro ⟨_,_,_,_,ys,h',bad⟩
      have eq := sameRows h h'
      subst ys
      have yes := first_at.mpr bad
      rw [none] at yes
      contradiction
    · have hit : At d i x := ⟨s,u,xs,h,bad⟩
      exact .inr (.inr ⟨i,x,hit,fun _ _ other => disjoint other hit⟩)

/-! The attempt index is never a digest or a content key. An arbitrary
capture type can keep the complete failed, stopped and discarded records.
A missing projection is retained at its original ordinal. -/
open scoped Classical
variable {A : Type}

def Slots (capture : List A) (pick : A → Option Submission) :=
  (Finset.univ : Finset (Fin capture.length × Fin 297)).filter fun ij =>
    ∃ d s u rows, pick (capture.get ij.1) = some d ∧ Checked d s u rows ∧
      ij.2.val < rows.length

theorem populationBound (capture : List A) (pick : A → Option Submission) :
    (Slots capture pick).card ≤ capture.length * 297 := by
  have h := Finset.card_le_card
    (show Slots capture pick ⊆ Finset.univ from Finset.subset_univ _)
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using h

def Violations (capture : List A) (pick : A → Option Submission) :=
  (Finset.univ : Finset (Fin capture.length × Fin 297)).filter fun ij =>
    ∃ d x, pick (capture.get ij.1) = some d ∧ At d ij.2 x

theorem oncePerAttempt (capture : List A) (pick : A → Option Submission) :
    (Violations capture pick).card ≤ capture.length := by
  have inj : Set.InjOn Prod.fst (↑(Violations capture pick) :
      Set (Fin capture.length × Fin 297)) := by
    rintro ⟨i,j⟩ a ⟨i',k⟩ b eq
    change i = i' at eq
    subst i'
    change (i,j) ∈ Violations capture pick at a
    change (i,k) ∈ Violations capture pick at b
    unfold Violations at a b
    obtain ⟨d,x,hit,one⟩ := (Finset.mem_filter.mp a).2
    obtain ⟨e,y,get,two⟩ := (Finset.mem_filter.mp b).2
    have same := Option.some.inj (hit.symm.trans get)
    subst e
    exact Prod.ext rfl (disjoint one two).1
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

def MatchAt (capture : List A) (pick : A → Option Submission) (k : Nat) :=
  ∃ a d, capture[k]? = some a ∧ pick a = some d ∧ d.bad

def Unpriced (capture : List A) (pick : A → Option Submission) :=
  ¬ ∃ k, MatchAt capture pick k

def Accounted (capture : List A) (pick : A → Option Submission) :=
  ∃ k a d s u xs, capture[k]? = some a ∧ pick a = some d ∧ d.bad ∧
    (∀ j < k, ¬ MatchAt capture pick j) ∧
    Checked d s u xs ∧ LedgerEvent d.view d.e d.ref d.tape d.calls d.reads d.actions s u d.jobs xs

theorem stopped (capture : List A) (pick : A → Option Submission) :
    Unpriced capture pick ∨ Accounted capture pick := by
  by_cases hit : ∃ k, MatchAt capture pick k
  · obtain ⟨a,d,atK,eq,reg,bad⟩ := Nat.find_spec hit
    obtain ⟨s,u,xs,checked⟩ := registered reg
    exact .inr ⟨Nat.find hit,a,d,s,u,xs,atK,eq,⟨reg,bad⟩,fun _ lt => Nat.find_min hit lt,
      checked,checked.cover bad⟩
  · exact .inl hit

theorem exclusive (capture : List A) (pick : A → Option Submission)
    (missing : Unpriced capture pick) (found : Accounted capture pick) : False := by
  obtain ⟨k,a,d,_,_,_,atK,eq,bad,_⟩ := found
  exact missing ⟨k,a,d,atK,eq,bad⟩

#print axioms first_none
#print axioms first_at
#print axioms unique
#print axioms located
#print axioms partition
#print axioms count
#print axioms Before.extend
#print axioms After.back
#print axioms After.transfer
#print axioms basePrefix
#print axioms gateWords
#print axioms position
#print axioms correction
#print axioms exact_change
#print axioms auth_failure
#print axioms leaf_origin
#print axioms end_check
#print axioms Clean.left
#print axioms Clean.right
#print axioms Covered.append
#print axioms singleTrack
#print axioms singlePaid
#print axioms HeadFault.extend
#print axioms HeadFault.first
#print axioms blockRead
#print axioms paidBoundary
#print axioms changeRead
#print axioms changePaid
#print axioms finish_history
#print axioms remaining
#print axioms retained
#print axioms carried
#print axioms canonicalGroups
#print axioms affineDiff
#print axioms valueDiff
#print axioms peel
#print axioms cutFirst
#print axioms blockCases
#print axioms changeCases
#print axioms finalCases
#print axioms finalRead
#print axioms positive
#print axioms seriesRead
#print axioms report
#print axioms report_unique
#print axioms siteBound
#print axioms prefixBound
#print axioms firstCovered
#print axioms chronological
#print axioms binding
#print axioms prefixStream
#print axioms pendingAt
#print axioms physical
#print axioms sixthLoss
#print axioms eliminate
#print axioms inclusion
#print axioms classify
#print axioms registered
#print axioms sameRows
#print axioms disjoint
#print axioms jobIndex
#print axioms attached
#print axioms stoppedSubmission
#print axioms populationBound
#print axioms oncePerAttempt
#print axioms stopped
#print axioms exclusive

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldResidual

/-! Transfer on the original table population. The map from each stopped
log to the attempt records is external. Without a usable registered
mismatch the entire uncovered application event stays in the ledger. -/
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldResidual

open Finset NativeChain NativeReceiptBudget
open WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldResidual
  (Submission Unpriced Accounted stopped)
open scoped Classical
attribute [local irreducible] space NativeSampler.limit Fintype.card

variable {K J H A : Type} {s : Scenario J K} {plan : Plan J} {f : VectorTable J} {n : Nat}

def ledger (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H)
    (capture : Log J → List A) (pick : A → Option Submission) (h : Log J) :=
  (baseGap p t v a g h ∧ Unpriced (capture h) pick) ∨
    (LocalPrices.source v (LocalPrices.record s v h) none ∧ Accounted (capture h) pick)

theorem cover (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H)
    (capture : Log J → List A) (pick : A → Option Submission) (h : Log J)
    (bad : baseGap p t v a g h) : ledger p t v a g capture pick h := by
  rcases Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldResidual.stopped (capture h) pick with missing | hit
  · exact .inl ⟨bad,missing⟩
  · exact .inr ⟨bad.2.2.1,hit⟩

theorem gap (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H)
    (capture : Log J → List A) (pick : A → Option Submission) (h : Log J)
    (bad : LocalPrices.gap p t v a h) :
    (∃ i, First v (LocalPrices.record s v h) (g.extract (visible s h)) i) ∨
      ledger p t v a g capture pick h :=
  (gap_cases g bad).imp_right (cover p t v a g capture pick h)

variable [Fintype J]

theorem tags (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H)
    (capture : Log J → List A) (pick : A → Option Submission) (tag : Log J → J) :
    baseTags p t v a g tag ⊆ LocalPrices.tags s tag (ledger p t v a g capture pick) := by
  intro cell mem
  unfold baseTags LocalPrices.tags at mem
  unfold LocalPrices.tags
  obtain ⟨r,yes,eq⟩ := mem_image.mp mem
  obtain ⟨inPool,bad⟩ := mem_filter.mp yes
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨inPool,cover p t v a g capture pick _ bad⟩,eq⟩

def Allowance (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H)
    (capture : Log J → List A) (pick : A → Option Submission) (tag : Log J → J) :=
  let N := (tables J space).card
  (book s v g).bill v (tables J space) * 2^209 +
    LocalPrices.rounded (LocalPrices.tags s tag (ledger p t v a g capture pick)) * N ≤
      (MeasuredBudget.remaining n - LocalPrices.debit a) * N

theorem fits (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H)
    (capture : Log J → List A) (pick : A → Option Submission) (tag : Log J → J)
    (paid : Allowance p t v a g capture pick tag) : Fits p t v a g tag := by
  have mono : LocalPrices.rounded (baseTags p t v a g tag) ≤
      LocalPrices.rounded (LocalPrices.tags s tag (ledger p t v a g capture pick)) := by
    exact (LocalPrices.rounded_iff _).mpr
      ((card_le_card (tags p t v a g capture pick tag)).trans
        ((LocalPrices.rounded_iff _).mp le_rfl))
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right (tables J space).card mono)
    ((book s v g).bill v (tables J space) * 2^209)).trans paid

theorem rest (p : MeasuredBudget.Positions J n) (slots : n ≤ 54)
    (t : TreeReceipt.Full s plan f) (v : Release) (bucket : Log J → MeasuredBudget.Bucket)
    (a : LocalPrices.Sheet J n) (g : Guide J K H) (tag : Log J → J)
    (capture : Log J → List A) (pick : A → Option Submission)
    (rates : (book s v g).Certified v (tables J space))
    (paid : Allowance p t v a g capture pick tag) :
    (MeasuredBudget.classify t (MeasuredBudget.residual p t v) bucket).fits
      (tables J space).card n :=
  stopped_rest p slots t v bucket a g tag rates (fits p t v a g capture pick tag paid)

theorem room {W S α : Type} (i : FixedInputs.Selection W) (b : FixedInputs.Program S K α)
    (valid : Digest → Prop) (joined : Sequence.Joined (FixedInputs.policy b) b.count [])
    (a : LocalPrices.Assignment) (g : Guide Request K H)
    (capture : Log Request → List A) (pick : A → Option Submission)
    (paid : Allowance a.position ((FixedInputs.invariant i b joined).tree a.initial)
      (ReleaseReadback.model valid) a.sheet g capture pick (a.localPick none)) :
    Room i b valid joined a g :=
  fits a.position ((FixedInputs.invariant i b joined).tree a.initial)
    (ReleaseReadback.model valid) a.sheet g capture pick (a.localPick none) paid

#print axioms cover
#print axioms gap
#print axioms tags
#print axioms fits
#print axioms rest
#print axioms room

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldResidual
end
