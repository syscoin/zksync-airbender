import NativeWorkWhirSeventh
import NativeWorkAppDenseAfterSix
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseFoldSeries
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDensePriorReadback
import NativeWorkAppDensePriorSource
import NativeWorkActionReadback
import NativeWorkConcreteActions
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseControl
import NativeWorkAppDenseCharges
import NativeWorkAppDenseJournal
import NativeWorkAppDenseWorkerSeven
import NativeWorkAppDenseVisitSplit
import NativeWorkAppDenseWorkGate
import NativeWorkFirstJoint

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWhirVisits

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open NC4.Sparse (bytesOf)
open Observed (Observation)
open Syscoin.BabyBear6.E39610A6
open DenseWorkers (Job)
open DenseDispatch (Oracle Input concrete input key low high)
open DenseDriver (Exposure Fits)
open DenseJournal (Call Checked nextCall)
open DenseDomain (oracle)
open DenseExposure (seen Cell)
open DenseCharges (longKey)
open DenseWorkerSeven (prior)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseWinners (winner)
open DenseAfterSix (Machine aligned)
open DensePriorReadback (capture)
open DenseReceived (Session)
open Finset
open scoped Classical

attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Fintype.card Blake.hashes Statement.hash Statement.workSeed
  DenseDispatch.concrete DenseRank.cost DenseWorkers.advance DenseWorkers.done
  DenseWorkers.inputs DenseWhir.replay DenseWhir.front DenseWhir.foldOne
  DenseWhir.gate DenseWhir.commit DenseWhir.update DenseWhir.field
  Host.Tower.decode DenseSerialFFT.columns DenseDepot.build DenseMixing.mix
  DenseParabola.message DensePrefixOnly.recover DensePriorSource.rawExport
  DenseBaseCall.run DenseContest.search DenseOutside.run DenseLaunch.gkr
  DenseJournal.search DenseDomain.domain DenseExposure.seen DenseCountReply.visit

local notation "dec6" => Host.Tower.decode
open DenseAfterSix (seventhAction)
open DenseContinuation (push)
open DenseNextCommit (column)
open DenseVectors (Col)
open DenseQuadratic (Wrong)
open DenseWhirSeventh
open Ext (Elem)

attribute [local irreducible] DenseCaller.execute DenseDriver.run

abbrev Block := Fin 8 → Word

variable {m i n sid clk : Nat} {H G : Oracle} {p : DenseCaller.Policy}
  {q : Posting} {b : Post} {k ws : Words} {es : Reads} {j h : Job}
  {x : ActionReadback.Data} {bs : ActionReadback.Bytes} {u f g : Fold} {s : Session}
  {js : List Job} {os : List Observation} {stop : DenseWorkers.State}
  {d : Seed} {z : Elem} {zs us as : List Elem} {ks : List Nat} {last : Fold}

def packet (k : Words) (v : Block) : Words :=
  [0] ++ k ++ [19] ++ List.ofFn v ++ [1,0,1] ++ List.ofFn v

theorem unpack_packet (v : Block) (ten : k.length = 10) :
    (packet k v).length = 31 ∧ ((packet k v).drop 1).take 10 = k ∧
    ((packet k v).drop 12).take 8 = List.ofFn v ∧ (packet k v).drop 23 = List.ofFn v := by
  have eight : (List.ofFn v).length = 8 := by rw [List.length_ofFn]
  have twelve : ([0] ++ k ++ [19] : Words).length = 12 := by
    simp only [List.length_append,List.length_cons,List.length_nil,ten]
  have more : ([0] ++ k ++ [19] ++ List.ofFn v ++ [1,0,1] : Words).length = 23 := by
    rw [List.length_append,List.length_append,twelve,eight]
    all_goals rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [packet,List.length_append,more,eight]
  · rw [packet,List.append_assoc,List.append_assoc,List.append_assoc]
    change (k ++ ([19] ++ (List.ofFn v ++ ([1,0,1] ++ List.ofFn v)))).take 10 = k
    rw [List.take_left' ten]
  · rw [packet,List.append_assoc,List.append_assoc,List.drop_left' twelve,List.take_left' eight]
  · rw [packet,List.drop_left' more]

theorem source_packet (seed : Seed) (l r : Word) :
    let w := List.ofFn seed ++ [l,r]
    (ConcreteActions.Event.work seed l r 19 1).read ConcreteBlocks.transcript =
      packet w (concrete w) := by
  intro w
  have rawOne (v : Block) : VerifierReads.raw 1 (List.ofFn v) =
      [1,0,1] ++ List.ofFn v := by
    change ([1,0,1] ++ (List.ofFn v).take 8) ++ [] = _
    have le : (List.ofFn v).length ≤ 8 := by simp
    rw [List.append_nil,List.take_of_length_le le]
  have links : (DenseLinks.links concrete w 1).flatten = List.ofFn (concrete w) := by
    change List.ofFn (concrete w) ++ [] = _
    exact List.append_nil _
  have ordinary : (ConcreteBlocks.ordinary w).get = concrete w := by
    rw [ConcreteBlocks.ordinary_eq,DenseDispatch.concrete]
  rw [(ConcreteActions.work_record seed l r 19 1).1]
  change [0] ++ List.ofFn seed ++ [l,r,19] ++ List.ofFn (ConcreteBlocks.ordinary w).get ++
    VerifierReads.raw 1 (DenseLinks.links concrete w 1).flatten = _
  rw [ordinary,links,rawOne,packet]
  simp only [w,List.append_assoc,List.cons_append,List.nil_append]

theorem chosen_words (j : Job) : DenseCharges.chosen j = List.ofFn j.seed ++ [j.key.lo,j.key.hi] := by
  rw [DenseCharges.chosen,winner,DenseDispatch.key_eq]
  all_goals rfl

theorem ten (j : Job) : (DenseCharges.chosen j).length = 10 := by
  rw [chosen_words,List.length_append,List.length_ofFn]
  all_goals rfl

theorem alias_iff : DenseCharges.chosen h = DenseCharges.chosen j ↔
    h.seed.get = j.seed.get ∧ h.key.lo = j.key.lo ∧ h.key.hi = j.key.hi := by
  rw [chosen_words,chosen_words]
  constructor
  · intro eq
    have fst := congrArg (List.take 8) eq
    have snd := congrArg (List.drop 8) eq
    have lh : (List.ofFn h.seed).length = 8 := by rw [List.length_ofFn]
    have lj : (List.ofFn j.seed).length = 8 := by rw [List.length_ofFn]
    rw [List.take_left' lh,List.take_left' lj] at fst
    rw [List.drop_left' lh,List.drop_left' lj] at snd
    obtain ⟨lo,hi⟩ := List.cons.inj snd
    exact ⟨List.ofFn_injective fst,lo,(List.cons.inj hi).1⟩
  · rintro ⟨a,c,e⟩
    rw [a,c,e]

theorem actual_digest (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (pos : js[i]? = some j) : j.digest = List.ofFn (concrete (DenseCharges.chosen j)) :=
  (DenseControl.admitted reg.plan reg.steps reg.done j (List.mem_of_getElem? pos)).2.2.1

def Aliased (js : List Job) (i : Nat) (j : Job) :=
  ∃ r < i, ∃ h, js[r]? = some h ∧ DenseCharges.chosen h = DenseCharges.chosen j

theorem previous_iff : DenseCharges.chosen j ∈ (js.take i).map DenseCharges.chosen ↔ Aliased js i j := by
  constructor
  · intro mem
    obtain ⟨h,occ,addr⟩ := List.mem_map.mp mem
    obtain ⟨r,atR⟩ := List.mem_iff_getElem?.mp occ
    have lt := (List.getElem?_eq_some_iff.mp atR).1
    rw [List.length_take] at lt
    have ri : r < i := by omega
    rw [List.getElem?_take_of_lt ri] at atR
    exact ⟨r,ri,h,atR,addr⟩
  · rintro ⟨r,lt,h,atR,addr⟩
    have occ : (js.take i)[r]? = some h := by rw [List.getElem?_take_of_lt lt,atR]
    exact List.mem_map.mpr ⟨h,List.mem_of_getElem? occ,addr⟩

theorem actual_reuse (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (pos : js[i]? = some j) :
    ∃ (head tail : List Observation),
      os = head ++ .digest (2*i) j.digest :: .event (2*i+1) :: tail ∧
      head.length = DenseJobClock.total (js.take i) + DenseJobClock.work j + 2 ∧
      (head.flatMap (DenseControl.bill js)).filterMap longKey = (js.take i).map DenseCharges.chosen ∧
      (prior (head.flatMap (DenseControl.bill js)) (DenseCharges.chosen j) ↔ Aliased js i j) ∧
      (∀ r < i, ∀ h, js[r]? = some h → DenseCharges.chosen h = DenseCharges.chosen j →
        h.digest = j.digest ∧ winner h = winner j ∧
        packet (DenseCharges.chosen h) (concrete (DenseCharges.chosen h)) = packet (DenseCharges.chosen j) (concrete (DenseCharges.chosen j))) := by
  obtain ⟨pre,mid,tail,pkt,eq,len,_,_,_,_,_,full,_⟩ :=
    DenseFoldResidual.chronological reg.plan reg.steps reg.done pos
  refine ⟨pre ++ .work (.probe i pkt) :: mid,tail,eq,len,full,?_,?_⟩
  · rw [prior,full,previous_iff]
  · intro r _ h old addr
    obtain ⟨_,lo,hi⟩ := alias_iff.mp addr
    rw [actual_digest reg old,actual_digest reg pos,addr,winner,winner,lo,hi]
    exact ⟨rfl,rfl,rfl⟩

theorem initial_reads (read : DensePriorReadback.Received x u s) :
    x.reads.drop 1024 = s.post.s.c.reads := by
  obtain ⟨_,_,_,_,_,start,_⟩ := DenseGates.start (DenseReceived.replay read)
  have head := ConcreteActions.front start
  rw [Option.some.inj (start.lo.symm.trans read.low),Option.some.inj (start.hi.symm.trans read.high),
    Option.some.inj (start.front.symm.trans read.front)] at head
  have first : DenseWhir.round s.f DenseBoundary.base = some s.post := by
    rw [DenseReceived.cut]
    simp only [read.fold,read.update,Bind.bind,Option.bind_some]
  obtain ⟨ev,shape,path⟩ := ConcreteActions.join head
    (ConcreteActions.join (ConcreteActions.work read.batch.read) (ConcreteActions.round first))
  have n : (ev.flatMap (ConcreteActions.Event.read Blake.hashes)).length = 1024 := by
    rw [ConcreteActions.read_size,shape]
    decide +kernel
  have cutEq : x.reads = ev.flatMap (ConcreteActions.Event.read Blake.hashes) ++
      s.post.s.c.reads := path.reads
  rw [cutEq,List.drop_left' n]

theorem drop_read (one : DenseWhir.foldOne 19 (f,us) = some (g,as)) :
    f.s.c.reads.drop 31 = g.s.c.reads := by
  have singleton : [0].foldlM (fun v (_ : Nat) => DenseWhir.foldOne 19 v) (f,us) =
      some (g,as) := by
    rw [List.foldlM_cons,one]
    all_goals rfl
  obtain ⟨ev,shape,path⟩ := ConcreteActions.folds singleton
  have len : (ev.flatMap (ConcreteActions.Event.read Blake.hashes)).length = 31 := by
    rw [ConcreteActions.read_size,shape]
    all_goals rfl
  rw [path.reads,List.drop_left' len]

def readAt (sid : Nat) := 1024 + 31*(sid-5)

theorem bytes_at (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (idx : f.s.history.length = sid)
    (one : DenseWhir.foldOne 19 (f,us) = some (g,us ++ [gamma d]))
    (draw : DenseQuadratic.Draw 19 f g z zs ws d)
    (tail : DenseQuadratic.Run 19 g (us ++ [gamma d]) ks last as)
    (hist : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix)
    (paid : DenseAfterSix.Paid js os sid f ws d j) :
    f.s.c.reads.take 31 = packet (DenseCharges.chosen j) (concrete (DenseCharges.chosen j)) := by
  obtain ⟨_,l,r,rest,nonce,dg,added⟩ :=
    DenseNextCommit.fold_trace (DenseFoldSeries.reset one) draw
  have slot := DenseAfterSix.position (u := u) (f := f) (g := g) (xs := ws)
    (lo := l) (hi := r) (ks := ks) (last := last) (as := as)
    (vs := us ++ [gamma d]) idx added tail hist
  obtain ⟨job,other,lowEq,highEq⟩ := DenseAfterSix.paid reg draw slot dg
  have same : job = j := Option.some.inj (other.occurrence.1.symm.trans paid.occurrence.1)
  subst job
  obtain ⟨mid,_,com,gate,_⟩ := draw.replay
  obtain ⟨_,_,_,seed,tape,_,_,reads,_,_⟩ := DenseWhir.commit_words com
  have atMid : mid.c.tape = l :: r :: rest := by rw [tape,nonce]
  have frame := DenseFoldResidual.gateWords gate atMid
  rw [seed,reads,← lowEq,← highEq,source_packet] at frame
  have addr : DenseCharges.chosen j = List.ofFn (Blake.hashes.chain f.s.seed ws) ++
      [low (winner j),high (winner j)] := by
    rw [DenseCharges.chosen,paid.cfg,key]
    all_goals rfl
  rw [addr]
  exact frame

noncomputable section

structure Frame (x : ActionReadback.Data) (js : List Job) (os : List Observation)
    (p : DenseCaller.Policy) (sid : Nat) (b : Post) (f g : Fold) (t : Col)
    (d : Seed) (j : Job) : Prop where
  rowEq : b = row f t b.sent b.tick sid
  issued : DenseAfterSix.Paid js os sid f b.sent d j
  ordered : DenseFoldResidual.Ordered js os sid j
  message : fragment x.actions sid = b.sent
  source : f.s.c.reads = x.reads.drop (readAt sid)
  read : f.s.c.reads.take 31 = packet (DenseCharges.chosen j) (concrete (DenseCharges.chosen j))
  next : f.s.c.reads.drop 31 = g.s.c.reads
  address : b.address p concrete = DenseCharges.chosen j
  reply : d = digest concrete (DenseCharges.chosen j)
  pass : HashRead.passes (concrete (DenseCharges.chosen j) 0) 19 = true
  beforeEq : b.diff.eval 0 + b.diff.eval 1 = DenseAffineBase.gap (dec6 ∘ t) f
  afterEq : b.diff.eval (Native.point (raw concrete (DenseCharges.chosen j))) =
    DenseAffineBase.gap (dec6 ∘ push t (gamma d)) g

def AtRow (x : ActionReadback.Data) (js : List Job) (os : List Observation)
    (p : DenseCaller.Policy) (sid : Nat) (q : Posting) :=
  ∃ b f g t d j, (q concrete).value = some b ∧ Frame x js os p sid b f g t d j

theorem walk (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (p : DenseCaller.Policy) (t : Col)
    (run : DenseQuadratic.Run 19 f us ks last as)
    (hist : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix)
    (idx : f.s.history.length = sid) (lo : 5 ≤ sid)
    (pos : f.s.c.actions = x.actions.drop (offset sid))
    (src : f.s.c.reads = x.reads.drop (readAt sid))
    (ready : ks ≠ [] → DenseWhirSeventh.active q f t sid) :
    ∀ i < ks.length, AtRow x js os p (sid+i) (DenseWhirSeventh.route p (script x.actions) i q) := by
  induction ks generalizing f us q sid t with
  | nil =>
    intro i lt
    exact False.elim (Nat.not_lt_zero i lt)
  | cons k ks ih =>
    simp only [DenseQuadratic.Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨g,vs⟩,one,tail⟩ := run
    obtain ⟨z,zs,ws,d,draw,rfl⟩ := DenseQuadratic.step one
    obtain ⟨clk,on⟩ := ready (List.cons_ne_nil k ks)
    rw [← draw.words.1] at on
    obtain ⟨idx',pos',job,paid,ordered,win,next⟩ :=
      posted_step reg idx lo pos one draw (ks := ks) (last := last) (as := as) tail hist p t clk
    intro i lt
    cases i with
    | zero =>
      obtain ⟨_,_,addr,dg,pass⟩ := same_job paid t clk p
      obtain ⟨left,right,_⟩ := DenseFoldSeries.alternative draw t
      refine ⟨row f t ws clk sid,f,g,t,d,job,on,rfl,paid,ordered,
        received_words draw pos,src,?_,drop_read one,addr,dg,pass,?_,?_⟩
      · exact bytes_at reg idx one draw (ks := ks) (last := last) (as := as) tail hist paid
      · rw [polynomial]
        exact left
      · rw [polynomial,← (encoding concrete (DenseCharges.chosen job)).2,← dg]
        exact right
    | succ i =>
      have readNext : g.s.c.reads = x.reads.drop (readAt (sid+1)) := by
        rw [← drop_read one,src,List.drop_drop]
        rw [show readAt (sid+1) = readAt sid + 31 by unfold readAt; omega]
      have more : ks ≠ [] →
          DenseWhirSeventh.active (nextPost p (script x.actions) q) g (push t (gamma d)) (sid+1) := by
        intro ne
        cases ks with
        | nil => exact False.elim (ne rfl)
        | cons a rest =>
          exact queued (x := x) (b := row f t ws clk sid) (us := us ++ [gamma d])
            (i := a) (ks := rest) (last := last) (as := as) tail pos' on win next
      rw [show sid + (i+1) = sid + 1 + i by omega,DenseWhirSeventh.route]
      exact ih (f := g) (us := us ++ [gamma d]) (sid := sid+1) (t := push t (gamma d))
        (q := nextPost p (script x.actions) q) tail idx' (by omega) pos' readNext more i
        (Nat.lt_of_succ_lt_succ lt)

theorem four (m : Nat) {jobs : Masks.Jobs} {a : DenseAfterSix.Initial} {nonce : Nat}
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (yes : DensePriorSource.review (jobs 6) x = some true)
    (src : DenseAfterSix.Base jobs x s nonce a)
    (six : DensePriorReadback.actionBody x = a.sixth)
    (t : Nat) (p : DenseCaller.Policy) :
    ∀ i < 4, AtRow x js os p (6+i)
      (DenseWhirSeventh.route p (script x.actions) i (DenseWhirSeventh.recorded m jobs x t p)) := by
  obtain ⟨f,d,j,g,y,w,first,echo,_,_,_,second,_⟩ :=
    DenseAfterSix.seventh reg src t p six
  obtain ⟨_,_,draw⟩ := second.draw
  have posted := posted_six m reg yes src first echo draw.words.2.1 draw.words.2.2
  have pos := (seventh_frame (a := a) reg first second).1
  obtain ⟨last,as,out,run,update,tail,_⟩ := DenseAfterSix.scheduled reg src t p
  have full : DenseQuadratic.Run 19 s.post [] [0,1,2,3,4] last as := run
  have rest : DenseQuadratic.Run 19 f [gamma d] [1,2,3,4] last as := onward full first.step
  obtain ⟨_,_,chain⟩ := DenseGates.combine (DenseGates.update update) (DenseGates.rounds tail)
  have hist : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix :=
    ⟨_,DenseGates.history chain⟩
  have reads : f.s.c.reads = x.reads.drop (readAt 6) := by
    rw [← drop_read first.step,← initial_reads (x := x) reg.verified,List.drop_drop]
    all_goals rfl
  have on : DenseWhirSeventh.active (DenseWhirSeventh.recorded m jobs x t p) f (push (column s jobs) (gamma d)) 6 := by
    rw [draw.words.1] at posted
    exact ⟨_,posted⟩
  exact walk (q := DenseWhirSeventh.recorded m jobs x t p) (sid := 6) reg p (push (column s jobs) (gamma d))
    rest hist first.nextIndex.1 (by decide) pos reads (fun _ => on)

theorem actual_offsets :
    (List.range 4).map (fun i => readAt (6+i)) = [1055,1086,1117,1148] ∧
    (List.range 4).map (fun i => offset (6+i)) = [17177,17206,17235,17264] := by
  decide +kernel

variable {t : Col}

theorem word_transition (r : Frame x js os p sid b f g t d j) :
    let words := x.reads.drop (readAt sid)
    let record := words.take 31
    (record.drop 1).take 10 = DenseCharges.chosen j ∧
    (record.drop 12).take 8 = j.digest ∧ record.drop 23 = j.digest ∧
    words.drop 31 = g.s.c.reads := by
  have dg : j.digest = List.ofFn (concrete (DenseCharges.chosen j)) := by
    rw [r.issued.digestEq,r.reply]
    exact congrArg List.ofFn (DenseCascade.lanes _ _)
  obtain ⟨_,addr,first,second⟩ := unpack_packet (concrete (DenseCharges.chosen j)) (ten j)
  dsimp only
  rw [← r.source,r.read,dg]
  exact ⟨addr,first,second,r.next⟩

theorem actual_wrong (r : Frame x js os p sid b f g t d j) :
    (Wrong (dec6 ∘ t) f ↔ b.diff.eval 0 + b.diff.eval 1 ≠ 0) ∧
    (Wrong (dec6 ∘ push t (gamma d)) g ↔
      b.diff.eval (Native.point (raw concrete (DenseCharges.chosen j))) ≠ 0) ∧
    (b.clears p concrete ↔ b.diff ≠ 0 ∧ ¬ Wrong (dec6 ∘ push t (gamma d)) g) := by
  have a : Wrong (dec6 ∘ t) f ↔ b.diff.eval 0 + b.diff.eval 1 ≠ 0 := by
    rw [r.beforeEq,DenseAffineBase.gap,sub_ne_zero]
    all_goals rfl
  have c : Wrong (dec6 ∘ push t (gamma d)) g ↔
      b.diff.eval (Native.point (raw concrete (DenseCharges.chosen j))) ≠ 0 := by
    rw [r.afterEq,DenseAffineBase.gap,sub_ne_zero]
    all_goals rfl
  refine ⟨a,c,?_⟩
  rw [test_iff]
  change (HashRead.passes (concrete (b.address p concrete) 0) 19 = true ∧
    b.diff ≠ 0 ∧ b.diff.eval (Native.point (raw concrete (b.address p concrete))) = 0) ↔ _
  rw [r.address,c]
  constructor
  · exact fun h => ⟨h.2.1,fun ne => ne h.2.2⟩
  · exact fun h => ⟨r.pass,h.1,not_not.mp h.2⟩

variable {z0 : Attempt} {y : ActionReadback.Result}

theorem clocked (read : Read z0 x y)
    (reg : DenseRegisteredPrior.Checked (capture x z0.parts.flatten) y.plan.fold s
      y.plan.jobs os y.last.worker) :
    (∃! rows, DenseCallerCharge.LedgerFacts y.plan.jobs os y.last.worker y.plan.draws rows) ∧
    y.plan.draws.length = 77 ∧
    (∀ j : Job, DenseCharges.chosen j ∉ y.plan.draws.map Prod.snd) := by
  obtain ⟨_,_,ok,rawEq⟩ := read
  obtain ⟨v,_,_,e,obs⟩ := ActionReadback.sound ok
  have eq : v = x := Option.some.inj ((ActionReadback.unpack_iff.mpr e).symm.trans rawEq)
  subst v
  refine ⟨DenseCallerCharge.recorded reg obs.bound.clock,obs.count,?_⟩
  intro j mem
  obtain ⟨a,ma,same⟩ := List.mem_map.mp mem
  have len := ((DenseDrawWire.decoded (DenseDrawWire.accepted obs.bound.demand).1).2.1 a ma).2
  rw [same,ten] at len
  contradiction

def series (m : Nat) (z0 : Attempt) (x : ActionReadback.Data) (i : Nat) :=
  DenseWhirSeventh.route z0.policy (script x.actions) i (z0.posting m x)

theorem disputed_rows (bad : Disputed m z0) :
    ∃ x y s os, Read z0 x y ∧
      DenseRegisteredPrior.Checked (capture x z0.parts.flatten) y.plan.fold s
        y.plan.jobs os y.last.worker ∧
      (∀ i < 4, AtRow x y.plan.jobs os z0.policy (6+i) (series m z0 x i)) ∧
      (Remaining m z0 ∨ ∃ i < 4, recovers z0.policy (series m z0 x i) concrete) := by
  obtain ⟨v,y,read,yes,sentEq,miss⟩ := bad
  obtain ⟨s,os,reg⟩ := registered read
  obtain ⟨n,a,src⟩ := DenseAfterSix.base (jobs := z0.jobs) reg yes z0.tick z0.policy
  have emitted := initial_registered m (jobs := z0.jobs) reg yes z0.tick z0.policy
  rw [← src.machine] at emitted
  have eq : header m z0 v = some a.machine.words := by
    dsimp only [header]
    rw [emitted,Option.map_some]
  have six := (Option.some.inj (sentEq.symm.trans eq)).trans src.sent.symm
  refine ⟨v,y,s,os,read,reg,four m reg yes src six z0.tick z0.policy,?_⟩
  obtain ⟨f,_,c,_,_,_,on,_,_,_,_,_,_,_,alt⟩ :=
    registered_seventh m reg yes src six z0.tick z0.policy
  rcases alt with ⟨good,_,_⟩ | ⟨_,_,err,rest⟩
  · exfalso
    apply miss
    unfold Attempt.posting
    rw [on,Option.map_some]
    change some (aligned f c).words = some (seventhAction v)
    rw [DenseAfterSix.aligned_words]
    exact congrArg some (show seventhAction v = DenseProposal.packet c f from good).symm
  · rcases rest with hit | survive
    · exact .inr hit
    · exact .inl ⟨v,y,s,os,read,reg,⟨n,a,src,six,err⟩,survive⟩

def limbs (v : Block) := List.ofFn fun i : Fin 6 => (v (coord i)).toNat

def replay (k : Words) : Reads → Option Block
  | [] => none
  | .partialWord _ _ :: tail => replay k tail
  | .full w v :: tail => if w = k then some v else replay k tail

theorem replay_eq (fit : Fits H es) (k : Words) :
    replay k es = if prior es k then some (H k) else none := by
  induction es with
  | nil => simp [replay,prior]
  | cons a es ih =>
    have tail : Fits H es := fun e mem => fit e (List.mem_cons_of_mem _ mem)
    cases a with
    | partialWord w v => exact ih tail
    | full w v =>
      have same : H w = v := fit _ List.mem_cons_self
      by_cases eq : w = k
      · subst w
        have mem : prior (.full k v :: es) k := by
          change k ∈ k :: es.filterMap longKey
          exact List.mem_cons_self
        rw [replay,ite_eq_left rfl,ite_eq_left mem,same]
      · rw [replay,ite_eq_right eq,ih tail]
        have miss : prior (.full w v :: es) k ↔ prior es k := by
          change k ∈ w :: es.filterMap longKey ↔ k ∈ es.filterMap longKey
          rw [List.mem_cons,or_iff_right (Ne.symm eq)]
        simp only [miss]

theorem first_record {v : Block} (found : replay k es = some v) :
    ∃ pre post, es = pre ++ .full k v :: post ∧ ¬ prior pre k := by
  induction es with
  | nil => simp [replay] at found
  | cons e es ih =>
    cases e with
    | partialWord w x =>
      obtain ⟨pre,post,eq,first⟩ := ih found
      exact ⟨.partialWord w x :: pre,post,congrArg (List.cons (Exposure.partialWord w x)) eq,first⟩
    | full w x =>
      by_cases same : w = k
      · subst w
        rw [replay,ite_eq_left rfl] at found
        have eq := Option.some.inj found
        subst x
        exact ⟨[],es,rfl,by simp [prior]⟩
      · rw [replay,ite_eq_right same] at found
        obtain ⟨pre,post,eq,first⟩ := ih found
        refine ⟨.full w x :: pre,post,congrArg (List.cons (Exposure.full w x)) eq,?_⟩
        change k ∉ w :: pre.filterMap longKey
        exact fun mem => (List.mem_cons.mp mem).elim (Ne.symm same) first

theorem full_iff (fit : Fits H es) :
    prior es k ↔ replay k es = some (H k) := by
  rw [replay_eq fit]
  split
  · exact iff_of_true (by assumption) rfl
  · exact iff_of_false (by assumption) (by simp)

theorem full_fixed (fit : Fits H es) (oldKey : prior es k) :
    ∃ pre post, es = pre ++ .full k (H k) :: post ∧ ¬ prior pre k ∧
      ∀ G, Fits G es → G k = H k := by
  obtain ⟨pre,post,eq,first⟩ := first_record ((full_iff fit).mp oldKey)
  refine ⟨pre,post,eq,first,?_⟩
  intro G good
  have mem : Exposure.full k (H k) ∈ es := by
    rw [eq]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  exact good _ mem

theorem prior_fee (fit : Fits H es) (present : prior es k) :
    DenseCallerCharge.fee [.full k (H k)] es = 0 := by
  obtain ⟨pre,post,eq,_,_⟩ := full_fixed fit present
  have sub : seen [.full k (H k)] ⊆ seen es := by
    rw [eq,DenseExposure.append,DenseExposure.cons,DenseExposure.empty,union_empty,
      DenseExposure.cons]
    exact subset_union_left.trans subset_union_right
  exact Nat.eq_zero_of_le_zero (DenseCallerCharge.Admission.no_debit sub)

theorem root_iff (p : DenseCaller.Policy) (b : Post) (H : Oracle) :
    b.clears p H ↔ HashRead.passes (H (b.address p H) 0) 19 = true ∧
      raw H (b.address p H) ∈ b.roots := by
  refine ⟨tested,?_⟩
  rintro ⟨pass,mem⟩
  apply (test_iff p b H).mpr
  change HashRead.passes (H (b.address p H) 0) 19 = true ∧
    b.diff ≠ 0 ∧ b.diff.eval (Native.point (raw H (b.address p H))) = 0
  unfold Post.roots DensePrefixSets.exceptional at mem
  split at mem
  · rename_i ok
    unfold NativeSampler.Residue.PolynomialMass.hits at mem
    rw [Finset.mem_filter] at mem
    exact ⟨pass,ok.1,mem.2⟩
  · simp at mem

abbrev CutEntry := DenseJournal.Entry (Option (Post × Words))

def known (c : CutEntry) : Prop :=
  ∃ b k v, c.value = some (b,k) ∧ replay k c.log = some v ∧
    HashRead.passes (v 0) 19 = true ∧ limbs v ∈ b.roots

theorem known_iff (ok : Checked m q) (p : DenseCaller.Policy) (H : Oracle) :
    known (cut p q H) ↔ old p q H := by
  have fit := (cut_checked ok p).fits H
  cases on : (q H).value with
  | none =>
    constructor
    · rintro ⟨_,_,_,eq,_⟩
      rw [(absent on p).1] at eq
      contradiction
    · rintro ⟨_,eq,_⟩
      rw [on] at eq
      contradiction
  | some b =>
    have here := reached on p
    have beforeEq : prior (cut p q H).log (b.address p H) ↔
        prior (q H).log (b.address p H) := by
      unfold prior
      rw [here.2.2.1]
    constructor
    · rintro ⟨c,k,v,atC,found,gate,root⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (here.1.symm.trans atC))
      rw [replay_eq fit] at found
      split at found
      · rename_i prev
        cases Option.some.inj found
        exact ⟨_,on,beforeEq.mp prev,(root_iff ..).mpr ⟨gate,root⟩⟩
      · contradiction
    · rintro ⟨c,atC,prev,hit⟩
      have same : c = b := Option.some.inj (atC.symm.trans on)
      subst c
      exact ⟨b,_,_,here.1,(full_iff fit).mp (beforeEq.mpr prev),tested hit⟩

theorem cached_cell (ok : Checked m q) (p : DenseCaller.Policy) (H : Oracle) :
    ((DenseJournal.tables m (cut p q) H).filter fun f => old p q (oracle f)).card =
      if known (cut p q H) then DenseJournal.weight m (cut p q H) else 0 := by
  have eq : ∀ f ∈ DenseJournal.tables m (cut p q) H,
      old p q (oracle f) ↔ known (cut p q H) := by
    intro f mem
    rw [← known_iff ok,(mem_filter.mp mem).2]
  have same : ((DenseJournal.tables m (cut p q) H).filter fun f => old p q (oracle f)) =
      ((DenseJournal.tables m (cut p q) H).filter fun _ => known (cut p q H)) := by
    ext f
    rw [mem_filter,mem_filter]
    exact and_congr_right (eq f)
  rw [same]
  by_cases h : known (cut p q H)
  · simp only [h,filter_true,↓reduceIte,DenseJournal.free (cut_checked ok p) H]
  · simp [h]

variable {a : Program m} {choose : Sender}

theorem route_end (p : DenseCaller.Policy) (choose : Sender) (i : Nat) (q : Posting) :
    DenseWhirSeventh.route p choose (i+1) q = nextPost p choose (DenseWhirSeventh.route p choose i q) := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih => exact ih (nextPost p choose q)

theorem next_log (a : Program m) (i : Nat) (H : Oracle) :
    (a.atFold (i+1) H).log = (finish a.policy (a.atFold i) H).log := by
  unfold Program.atFold
  rw [route_end]
  all_goals rfl

theorem prior_next (p : DenseCaller.Policy) (choose : Sender) (q : Posting)
    (H : Oracle) (k : Words) :
    prior (nextPost p choose q H).log k ↔
      prior (q H).log k ∨ ∃ b, (q H).value = some b ∧ b.address p H = k := by
  change prior (finish p q H).log k ↔ _
  cases on : (q H).value with
  | none =>
    rw [(absent on p).2]
    simp
  | some b =>
    have atB := reached on p
    simp only [prior,atB.2.2.2.2.2,List.filterMap_append,atB.2.2.1,
      List.mem_append,List.filterMap_cons,List.filterMap_nil,longKey,List.mem_singleton,
      Option.some.injEq]
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨b,rfl,h.symm⟩
    · rintro (h | ⟨c,rfl,h⟩)
      · exact .inl h
      · exact .inr h.symm

def FirstAt (a : Program m) (H : Oracle) (i : Nat) (k : Words) (b : Post) :=
  (a.atFold i H).value = some b ∧ b.address a.policy H = k ∧
    ¬ prior (a.atFold i H).log k

theorem earlier (a : Program m) (H : Oracle) (i : Nat) (k : Words) :
    prior (a.atFold i H).log k ↔
      prior (a.run H).log k ∨ ∃ r < i, ∃ b, FirstAt a H r k b := by
  induction i with
  | zero =>
    change prior (a.run H).log k ↔ _
    simp
  | succ i ih =>
    have step : prior (a.atFold (i+1) H).log k ↔ prior (a.atFold i H).log k ∨
        ∃ b, (a.atFold i H).value = some b ∧ b.address a.policy H = k := by
      unfold Program.atFold
      rw [route_end,prior_next]
    rw [step]
    constructor
    · intro h
      by_cases prev : prior (a.atFold i H).log k
      · rcases ih.mp prev with e | ⟨r,lt,b,hit⟩
        · exact .inl e
        · exact .inr ⟨r,Nat.lt_succ_of_lt lt,b,hit⟩
      · obtain ⟨b,on,addr⟩ := h.resolve_left prev
        exact .inr ⟨i,Nat.lt_succ_self _,b,on,addr,prev⟩
    · rintro (e | ⟨r,lt,b,hit⟩)
      · exact .inl (ih.mpr (.inl e))
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same | beforeI
        · subst r
          exact .inr ⟨b,hit.1,hit.2.1⟩
        · exact .inl (ih.mpr (.inr ⟨r,beforeI,b,hit⟩))

theorem first_unique {c : Post} {r : Nat}
    (left : FirstAt a H i k b) (right : FirstAt a H r k c) :
    i = r ∧ b = c := by
  have eq : i = r := by
    rcases lt_trichotomy i r with small | same | large
    · exact False.elim (right.2.2 ((earlier ..).mpr (.inr ⟨i,small,b,left⟩)))
    · exact same
    · exact False.elim (left.2.2 ((earlier ..).mpr (.inr ⟨r,large,c,right⟩)))
  subst r
  exact ⟨rfl,Option.some.inj (left.1.symm.trans right.1)⟩

def externalLog (a : Program m) (H : Oracle) := DenseVisit.history a.earlier H a.steps

def preSix (a : Program m) (r : DenseWhirSeventh.Source) :=
  sixth m r.jobs r.base r.extra r.tick a.policy

def baseLog (a : Program m) (r : DenseWhirSeventh.Source) (H : Oracle) :=
  (DenseIssuedRun.run r.jobs (DensePriorReadback.contest r.tick a.policy) r.base r.extra H).log

theorem start_keys (a : Program m) (H : Oracle) (live : (a.run H).value ≠ none) :
    ∃ r b, a.start (externalLog a H) = some r ∧
      (preSix a r H).value = some b ∧
      (a.run H).log = externalLog a H ++
        (baseLog a r H ++ (b.reply a.policy H).reads) ∧
      (a.run H).log.filterMap longKey =
        (externalLog a H).filterMap longKey ++
          ((baseLog a r H).filterMap longKey ++ [b.address a.policy H]) := by
  have start : (beginAt m a.policy a.choose (a.start (externalLog a H)) H).value ≠ none := live
  cases src : a.start (externalLog a H) with
  | none =>
    rw [src] at start
    exact False.elim (start rfl)
  | some r =>
    have go : beginAt m a.policy a.choose (a.start (externalLog a H)) =
        nextPost a.policy a.choose (preSix a r) := by
      rw [src,beginAt]
      split
      · rfl
      · rename_i bad
        rw [src,beginAt,ite_eq_right bad] at start
        exact False.elim (start rfl)
    rw [go] at start
    cases on : (preSix a r H).value with
    | none =>
      rw [no_launch on] at start
      exact False.elim (start rfl)
    | some b =>
      have logEq : (a.run H).log = externalLog a H ++ (finish a.policy (preSix a r) H).log := by
        change externalLog a H ++
          (beginAt m a.policy a.choose (a.start (externalLog a H)) H).log = _
        rw [go]
        all_goals rfl
      have base : (preSix a r H).log = baseLog a r H := by
        simp only [preSix,sixth,nextCall,DenseJournal.fixed,List.append_nil,
          DenseNextCommit.paired,baseLog]
      have row := reached on a.policy
      refine ⟨r,b,rfl,on,?_,?_⟩
      · rw [logEq,row.2.2.2.2.1,base]
      · rw [logEq,row.2.2.2.2.2,List.filterMap_append,List.filterMap_append,row.2.2.1,base]
        all_goals rfl

def BeforeChain (a : Program m) (H : Oracle) (k : Words) :=
  prior (externalLog a H) k ∨
  (¬ prior (externalLog a H) k ∧
    ∃ r b, a.start (externalLog a H) = some r ∧ (preSix a r H).value = some b ∧
      (prior (baseLog a r H) k ∨
       (¬ prior (baseLog a r H) k ∧ b.address a.policy H = k)))

theorem before_chain (live : (a.run H).value ≠ none) (prev : prior (a.run H).log k) :
    BeforeChain a H k := by
  obtain ⟨r,b,src,on,_,logs⟩ := start_keys a H live
  rw [prior,logs,List.mem_append,List.mem_append,List.mem_singleton] at prev
  by_cases ext : prior (externalLog a H) k
  · exact .inl ext
  refine .inr ⟨ext,r,b,src,on,?_⟩
  by_cases base : prior (baseLog a r H) k
  · exact .inl base
  exact .inr ⟨base,((prev.resolve_left ext).resolve_left base).symm⟩

def Origin (a : Program m) (H : Oracle) (i : Nat) (k : Words) (b : Post) :=
  (prior (a.run H).log k ∧ BeforeChain a H k) ∨
    (¬ prior (a.run H).log k ∧
      ∃ r < i, ∃ c, FirstAt a H r k c ∧
        raw H k ∈ b.roots \ c.roots ∧
        (c.diff = 0 ∨ c.diff.eval (Native.point (raw H k)) ≠ 0))

theorem origin (lt : i < 4) (on : (a.atFold i H).value = some b)
    (prev : prior (a.atFold i H).log (b.address a.policy H))
    (hit : b.clears a.policy H) (unpaid : ¬ a.first 4 H) :
    Origin a H i (b.address a.policy H) b := by
  have live : (a.run H).value ≠ none :=
    fun off => (early a H off 4).2 ⟨i,lt,b,on,prev,hit⟩
  have oldKey := (earlier ..).mp prev
  by_cases pre : prior (a.run H).log (b.address a.policy H)
  · exact .inl ⟨pre,before_chain live pre⟩
  obtain ⟨r,ri,c,first⟩ := oldKey.resolve_left pre
  have no : ¬ c.clears a.policy H := by
    intro clear
    exact unpaid ⟨r,lt_trans ri lt,c,first.1,by rw [first.2.1]; exact first.2.2,clear⟩
  obtain ⟨gate,root⟩ := tested hit
  have outside : raw H (b.address a.policy H) ∉ c.roots := by
    intro mem
    apply no
    rw [root_iff,first.2.1]
    exact ⟨gate,mem⟩
  refine .inr ⟨pre,r,ri,c,first,mem_sdiff.mpr ⟨root,outside⟩,?_⟩
  by_cases zero : c.diff = 0
  · exact .inl zero
  refine .inr (fun eq => no ((test_iff ..).mpr ?_))
  change HashRead.passes (H (c.address a.policy H) 0) 19 = true ∧
    c.diff ≠ 0 ∧ c.diff.eval (Native.point (raw H (c.address a.policy H))) = 0
  rw [first.2.1]
  exact ⟨gate,zero,eq⟩

def actualFields (j : Job) := (concrete (DenseCharges.chosen j) 0,raw concrete (DenseCharges.chosen j))

theorem propagate (frame : Frame x js os p sid b f g t d j)
    {v : Block} (matchFields : (v 0,limbs v) = actualFields j) :
    HashRead.passes (v 0) 19 = true ∧
    dec6 (gamma d) = Native.point (limbs v) ∧
    (Wrong (dec6 ∘ push t (gamma d)) g ↔
      b.diff.eval (Native.point (limbs v)) ≠ 0) ∧
    (b.clears p concrete ↔ limbs v ∈ b.roots) := by
  have first : v 0 = concrete (DenseCharges.chosen j) 0 := (Prod.mk.inj matchFields).1
  have rest : limbs v = raw concrete (DenseCharges.chosen j) := (Prod.mk.inj matchFields).2
  rw [first,rest]
  refine ⟨frame.pass,?_,(actual_wrong frame).2.1,?_⟩
  · rw [frame.reply]
    exact (encoding _ _).2
  · rw [root_iff,frame.address]
    exact and_iff_right frame.pass

structure Recalled (a : Program m) (H : Oracle) (i : Nat) (c : Post)
    (b : Post) (j : Job) : Prop where
  live : (a.atFold i H).value = some c
  keyEq : c.address a.policy H = DenseCharges.chosen j
  sameDiff : c.diff = b.diff
  earliest : ∃ pre post, (a.atFold i H).log =
    pre ++ .full (DenseCharges.chosen j) (H (DenseCharges.chosen j)) :: post ∧ ¬ prior pre (DenseCharges.chosen j)
  fields : (H (DenseCharges.chosen j) 0,limbs (H (DenseCharges.chosen j))) = actualFields j
  fixed : ∀ G, Fits G (a.atFold i H).log → G (DenseCharges.chosen j) = H (DenseCharges.chosen j)
  lookup : replay (DenseCharges.chosen j) (cut a.policy (a.atFold i) H).log = some (H (DenseCharges.chosen j))
  hit : known (cut a.policy (a.atFold i) H)
  root : raw H (DenseCharges.chosen j) ∈ b.roots
  source : Origin a H i (DenseCharges.chosen j) c
  fee : DenseCallerCharge.fee [.full (DenseCharges.chosen j) (H (DenseCharges.chosen j))]
      (cut a.policy (a.atFold i) H).log = 0
  billed : (seen (finish a.policy (a.atFold i) H).log).card =
    (seen (a.atFold i H).log).card +
      DenseCallerCharge.fee (c.reply a.policy H).reads (a.atFold i H).log

theorem retrieve (lt : i < 4) (frame : Frame x js os p sid b f g t d j)
    (hit : b.clears p concrete)
    (found : before a.policy (a.atFold i) H = some (label p b concrete))
    (fields : replyFields H (label p b concrete) = replyFields concrete (label p b concrete))
    (unpaid : ¬ a.first 4 H) : ∃ c, Recalled a H i c b j := by
  obtain ⟨c,on,eq⟩ := Option.map_eq_some_iff.mp found
  have addr : c.address a.policy H = DenseCharges.chosen j :=
    (congrArg Label.request eq).trans frame.address
  have sentEq : c.sent = b.sent := congrArg Label.message eq
  have expEq : c.machine.words = b.machine.words := congrArg Label.expected eq
  have pol : c.diff = b.diff := by rw [Post.diff,Post.diff,sentEq,expEq]
  have pass : c.clears a.policy H := by
    rw [test_iff,eq]
    unfold Label.test
    rw [fields]
    exact (test_iff ..).mp hit
  have prev : prior (a.atFold i H).log (c.address a.policy H) := by
    by_contra no
    exact unpaid ⟨i,lt,c,on,no,pass⟩
  have source := origin lt on prev pass unpaid
  have knownHit := (known_iff (at_checked a i) a.policy H).mpr ⟨c,on,prev,pass⟩
  rw [addr] at prev source
  obtain ⟨pre,post,eqLog,first,rigid⟩ := full_fixed ((at_checked a i).fits H) prev
  have onCut : prior (cut a.policy (a.atFold i) H).log (DenseCharges.chosen j) := by
    rw [prior,(reached on a.policy).2.2.1]
    exact prev
  have fit := (cut_checked (at_checked a i) a.policy).fits H
  change (H (b.address p concrete) 0,raw H (b.address p concrete)) =
    (concrete (b.address p concrete) 0,raw concrete (b.address p concrete)) at fields
  rw [frame.address] at fields
  refine ⟨c,on,addr,pol,⟨pre,post,eqLog,first⟩,fields,rigid,
    (full_iff fit).mp onCut,knownHit,?_,source,prior_fee fit onCut,exact_fee on a.policy⟩
  exact (propagate frame (v := H (DenseCharges.chosen j)) fields).2.2.2.mp hit

def Linked (a : Program m) (z0 : Attempt) (H : Oracle) :=
  ∃ x y s os, Read z0 x y ∧
    DenseRegisteredPrior.Checked (capture x z0.parts.flatten) y.plan.fold s
      y.plan.jobs os y.last.worker ∧
    (∀ r < 4, AtRow x y.plan.jobs os z0.policy (6+r) (series m z0 x r)) ∧
    ∃ i < 4, ∃ b f g t d j c,
      (series m z0 x i concrete).value = some b ∧
      Frame x y.plan.jobs os z0.policy (6+i) b f g t d j ∧
      (∀ r < i, ¬ recovers z0.policy (series m z0 x r) concrete) ∧
      Recalled a H i c b j ∧ b.diff ≠ 0 ∧ ¬ Wrong (dec6 ∘ push t (gamma d)) g

def Unsupported (a : Program m) (z0 : Attempt) (H : Oracle) :=
  Missing a H ∨ Remaining m z0 ∨ Gap a z0 H

theorem inclusion (a : Program m) (z0 : Attempt) (H : Oracle) (bad : Disputed m z0) :
    a.first 4 H ∨ Unsupported a z0 H ∨ Linked a z0 H := by
  by_cases paid : a.first 4 H
  · exact .inl paid
  refine .inr ?_
  by_cases absent : Missing a H
  · exact .inl (.inl absent)
  obtain ⟨v,y,s,os,read,reg,rows,remaining | anyHit⟩ := disputed_rows bad
  · exact .inl (.inr (.inl remaining))
  let i := Nat.find anyHit
  have lt : i < 4 := (Nat.find_spec anyHit).1
  have hit : recovers z0.policy (series m z0 v i) concrete := (Nat.find_spec anyHit).2
  have first : ∀ r < i, ¬ recovers z0.policy (series m z0 v r) concrete := by
    intro r ri prev
    exact Nat.find_min anyHit ri ⟨lt_trans ri lt,prev⟩
  obtain ⟨b,f,g,t,d,j,on,frame⟩ := rows i lt
  obtain ⟨c,on',clear⟩ := hit
  have same : c = b := Option.some.inj (on'.symm.trans on)
  subst c
  let l := label z0.policy b concrete
  have lab : before z0.policy (series m z0 v i) concrete = some l := by
    rw [before,on,Option.map_some]
  have test : l.test concrete := (test_iff ..).mp clear
  have gap : Gap a z0 H → Unsupported a z0 H := fun fail => .inr (.inr fail)
  cases found : before a.policy (a.atFold i) H with
  | none => exact .inl (gap ⟨v,y,read,i,lt,l,lab,test,.inl found⟩)
  | some k =>
    by_cases eq : k = l
    · subst k
      by_cases fields : replyFields H l = replyFields concrete l
      · obtain ⟨c,link⟩ := retrieve (a := a) lt frame clear found fields paid
        exact .inr ⟨v,y,s,os,read,reg,rows,i,lt,b,f,g,t,d,j,c,on,frame,first,
          link,(actual_wrong frame).2.2.mp clear⟩
      · exact .inl (gap ⟨v,y,read,i,lt,l,lab,test,.inr ⟨l,found,.inr ⟨rfl,fields⟩⟩⟩)
    · exact .inl (gap ⟨v,y,read,i,lt,l,lab,test,.inr ⟨k,found,.inl eq⟩⟩)

theorem linked_old (link : Linked a z0 H) : a.repeated 4 H := by
  obtain ⟨_,_,_,_,_,_,_,i,lt,_,_,_,_,_,_,_,_,_,_,r,_⟩ := link
  exact ⟨i,lt,(known_iff (at_checked a i) a.policy H).mp r.hit⟩

def checkpoint (a : Program m) (i : Nat) := cut a.policy (a.atFold i)

theorem checked_cut (a : Program m) (i : Nat) : Checked m (checkpoint a i) :=
  cut_checked (at_checked a i) a.policy

def atKey (a : Program m) (i : Nat) (H : Oracle) (k : Words) : Finset (List Nat) :=
  match (a.atFold i H).value with
  | none => ∅
  | some b => if b.address a.policy H = k then b.roots else ∅

def completions (a : Program m) (r : Nat) (e : CutEntry) :=
  univ.filter fun f : Blocks.Table m => checkpoint a r (oracle f) = e

def future (a : Program m) (r : Nat) (e : CutEntry) (k : Words) :=
  (completions a r e).biUnion fun f =>
    ((range 4).filter fun i => r < i).biUnion fun i => atKey a i (oracle f) k

def reserve (a : Program m) (r : Nat) (e : CutEntry) (k : Words) (b : Post) :=
  b.roots ∪ future a r e k

def plan (a : Program m) (r : Nat) (e : CutEntry) (k : Words) (b : Post) :=
  let all := reserve a r e k b
  if all.card ≤ 1458 then all else b.roots

theorem plan_bounds (a : Program m) (r : Nat) (e : CutEntry) (k : Words) (b : Post) :
    b.roots ⊆ plan a r e k b ∧ (plan a r e k b).card ≤ 1458 := by
  dsimp only [plan]
  split
  · exact ⟨subset_union_left,by assumption⟩
  · exact ⟨Subset.rfl,cap b⟩

theorem pre_answer (a : Program m) (r : Nat) (H G : Oracle)
    (fit : Fits G (checkpoint a r H).log) (k : Words) (b : Post) :
    checkpoint a r G = checkpoint a r H ∧
    completions a r (checkpoint a r G) = completions a r (checkpoint a r H) ∧
    plan a r (checkpoint a r G) k b = plan a r (checkpoint a r H) k b := by
  have same := (checked_cut a r).replay H G fit
  exact ⟨same.symm,congrArg (completions a r) same.symm,by rw [same]⟩

theorem later_reserve {r : Nat} {f : Blocks.Table m}
    (lt : r < i) (endLt : i < 4)
    (on : (a.atFold i (oracle f)).value = some b)
    (addr : b.address a.policy (oracle f) = k) (c : Post) :
    b.roots ⊆ reserve a r (checkpoint a r (oracle f)) k c := by
  intro v hv
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
  apply mem_biUnion.mpr
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr endLt,lt⟩,?_⟩
  simp only [atKey,on,ite_eq_left addr]
  exact hv

def admissible (e : CutEntry) (b : Post) (k : Words) :=
  e.value = some (b,k) ∧ k.length = 10 ∧ ¬ prior e.log k

def reservedAt (a : Program m) (r : Nat) (H : Oracle) :=
  let e := checkpoint a r H
  ∃ b k, admissible e b k ∧ HashRead.passes (H k 0) 19 = true ∧
    raw H k ∈ plan a r e k b

def reserved (a : Program m) (H : Oracle) := ∃ r < 4, reservedAt a r H

theorem first_admissible (first : FirstAt a H i k b) :
    admissible (checkpoint a i H) b k := by
  obtain ⟨on,eq,prev⟩ := first
  subst k
  have row := reached on a.policy
  refine ⟨row.1,address_size ..,?_⟩
  unfold checkpoint prior
  rw [row.2.2.1]
  exact prev

theorem fresh_reserved (a : Program m) (H : Oracle) (yes : a.first 4 H) : reserved a H := by
  obtain ⟨i,lt,b,on,newKey,hit⟩ := yes
  have first : FirstAt a H i (b.address a.policy H) b := ⟨on,rfl,newKey⟩
  have val := tested hit
  exact ⟨i,lt,b,_,first_admissible first,val.1,(plan_bounds ..).1 val.2⟩

def unitsAt (a : Program m) (r : Nat) (e : CutEntry) :=
  match e.value with
  | none => 0
  | some (b,k) => if k.length = 10 ∧ ¬ prior e.log k then (plan a r e k b).card else 0

theorem units_le (a : Program m) (r : Nat) (e : CutEntry) : unitsAt a r e ≤ 1458 := by
  unfold unitsAt
  split
  · exact Nat.zero_le _
  · split
    · exact (plan_bounds ..).2
    · exact Nat.zero_le _

theorem local_reserve (a : Program m) (r : Nat) (H : Oracle) :
    let c := checkpoint a r
    ((DenseJournal.tables m c H).filter fun f => reservedAt a r (oracle f)).card * 2^192 ≤
      unitsAt a r (c H) * (DenseJournal.tables m c H).card := by
  let c := checkpoint a r
  let B := (DenseJournal.tables m c H).filter fun f => reservedAt a r (oracle f)
  change B.card * 2^192 ≤ unitsAt a r (c H) * (DenseJournal.tables m c H).card
  by_cases anyHit : B.Nonempty
  · obtain ⟨u,mem⟩ := anyHit
    obtain ⟨base,b,k,ok,_⟩ := mem_filter.mp mem
    have same : checkpoint a r (oracle u) = c H := (mem_filter.mp base).2
    rw [same] at ok
    have smaller : B ⊆ (DenseJournal.tables m c H).filter
        (fun f => raw (oracle f) k ∈ plan a r (c H) k b) := by
      intro f hf
      obtain ⟨hold,x,w,ad,_,hit⟩ := mem_filter.mp hf
      have eq : checkpoint a r (oracle f) = c H := (mem_filter.mp hold).2
      rw [eq] at ad hit
      obtain ⟨sameB,sameK⟩ := Prod.mk.inj (Option.some.inj (ok.1.symm.trans ad.1))
      subst x
      subst w
      exact mem_filter.mpr ⟨hold,hit⟩
    have price : unitsAt a r (c H) = (plan a r (c H) k b).card := by
      simp only [unitsAt,ok.1,ite_eq_left ok.2]
    rw [price]
    exact (Nat.mul_le_mul_right _ (card_le_card smaller)).trans
      (multiple (checked_cut a r) ok.2.1 ok.2.2 (plan a r (c H) k b))
  · rw [not_nonempty_iff_eq_empty.mp anyHit,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

def bucket (a : Program m) (r : Nat) :=
  univ.filter fun f : Blocks.Table m => reservedAt a r (oracle f)

theorem at_price (a : Program m) (r : Nat) :
    (bucket a r).card * 2^192 ≤ ∑ f : Blocks.Table m, unitsAt a r (checkpoint a r (oracle f)) :=
  DenseVisitSplit.partition (checkpoint a r) (unitsAt a r) (reservedAt a r) (local_reserve a r)

def paidSet (a : Program m) := (range 4).biUnion (bucket a)

theorem in_paid (a : Program m) (f : Blocks.Table m) :
    f ∈ paidSet a ↔ reserved a (oracle f) := by
  simp only [paidSet,bucket,reserved,mem_biUnion,mem_filter,mem_univ,true_and,mem_range]

theorem support (a : Program m) :
    (paidSet a).card * 2^192 ≤
      ∑ r ∈ range 4, ∑ f : Blocks.Table m, unitsAt a r (checkpoint a r (oracle f)) := by
  unfold paidSet
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [Finset.sum_mul]
  exact sum_le_sum (fun r _ => at_price a r)

theorem all_tables (a : Program m) :
    (paidSet a).card * 2^192 ≤ 4 * 1458 * Fintype.card (Blocks.Table m) := by
  apply (support a).trans
  have per (r : Nat) : (∑ f : Blocks.Table m, unitsAt a r (checkpoint a r (oracle f))) ≤
      1458 * Fintype.card (Blocks.Table m) :=
    (sum_le_sum (s := univ) (fun f _ => units_le a r (checkpoint a r (oracle f)))).trans_eq
      (by rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm])
  refine (sum_le_sum (s := range 4) (fun r _ => per r)).trans ?_
  rw [sum_const,card_range,smul_eq_mul,← Nat.mul_assoc]

def Excess (a : Program m) (H : Oracle) (i : Nat) (k : Words) (b : Post) :=
  ¬ prior (a.run H).log k ∧ ∃ r < i, ∃ c, FirstAt a H r k c ∧
    1458 < (reserve a r (checkpoint a r H) k c).card ∧
    raw H k ∈ b.roots \ c.roots ∧
    (c.diff = 0 ∨ c.diff.eval (Native.point (raw H k)) ≠ 0)

theorem narrowed {f : Blocks.Table m} (lt : i < 4)
    (on : (a.atFold i (oracle f)).value = some b)
    (addr : b.address a.policy (oracle f) = k)
    (gate : HashRead.passes (oracle f k 0) 19 = true)
    (src : Origin a (oracle f) i k b) (unpaid : f ∉ paidSet a) :
    (prior (a.run (oracle f)).log k ∧ BeforeChain a (oracle f) k) ∨
      Excess a (oracle f) i k b := by
  rcases src with pre | ⟨oldKey,r,ri,c,first,root,wrong⟩
  · exact .inl pre
  refine .inr ⟨oldKey,r,ri,c,first,?_,root,wrong⟩
  by_contra! small
  apply unpaid
  apply (in_paid a f).mpr
  refine ⟨r,lt_trans ri lt,c,k,first_admissible first,gate,?_⟩
  dsimp only [plan]
  rw [ite_eq_left small]
  exact later_reserve ri lt on addr c (mem_sdiff.mp root).1

theorem earlier_log (a : Program m) (H : Oracle) (le : i ≤ n) :
    (a.atFold i H).log ⊆ (a.atFold n H).log := by
  induction le with
  | refl =>
    intro e he
    exact he
  | @step n _ ih =>
    intro e he
    rw [next_log]
    change e ∈ (a.atFold n H).log ++ (finishAt a.policy (a.atFold n H).value H).log
    exact List.mem_append.mpr (.inl (ih he))

abbrev Docket := DenseJournal.Entry (Fin 4 → CutEntry)

def history (a : Program m) : Call (Fin 4 → CutEntry) := fun H =>
  ⟨fun i => checkpoint a i.val H,(a.atFold 4 H).log⟩

theorem logged (a : Program m) : Checked m (history a) := by
  have done := at_checked a 4
  refine ⟨done.fits,?_,done.bound⟩
  intro H G fit
  have eq := done.replay H G fit
  have rows : (fun i : Fin 4 => checkpoint a i.val H) =
      (fun i : Fin 4 => checkpoint a i.val G) := by
    funext i
    apply (checked_cut a i.val).replay
    have endFit : Fits G (finish a.policy (a.atFold i.val) H).log := by
      rw [← next_log]
      exact fun e he => fit e (earlier_log (i := i.val+1) (n := 4) a H i.isLt he)
    cases on : (a.atFold i.val H).value with
    | none =>
      rw [(absent on a.policy).2] at endFit
      rw [checkpoint,(absent on a.policy).1]
      exact endFit
    | some b =>
      rw [(reached on a.policy).2.2.2.2.2] at endFit
      exact ((DenseDriver.appended ..).mp endFit).1
  exact congrArg₂ (fun v log => (⟨v,log⟩ : Docket)) rows (congrArg DenseJournal.Entry.log eq)

def charged (a : Program m) (e : Docket) :=
  ∃ i : Fin 4, ∃ b k v, admissible (e.value i) b k ∧ replay k e.log = some v ∧
    HashRead.passes (v 0) 19 = true ∧ limbs v ∈ plan a i.val (e.value i) k b

theorem charged_iff (a : Program m) (H : Oracle) :
    charged a (history a H) ↔ reserved a H := by
  have fit := (logged a).fits H
  constructor
  · rintro ⟨i,b,k,v,ad,read,pass,root⟩
    rw [replay_eq fit] at read
    split at read
    · cases Option.some.inj read
      exact ⟨i.val,i.isLt,b,k,ad,pass,root⟩
    · contradiction
  · rintro ⟨r,lt,b,k,ad,pass,root⟩
    refine ⟨⟨r,lt⟩,b,k,H k,ad,?_,pass,root⟩
    apply (full_iff fit).mp
    have loc : (cut a.policy (a.atFold r) H).value = some (b,k) := ad.1
    cases on : (a.atFold r H).value with
    | none =>
      rw [(absent on a.policy).1] at loc
      contradiction
    | some c =>
      obtain ⟨_,addr⟩ := Prod.mk.inj (Option.some.inj ((reached on a.policy).1.symm.trans loc))
      have fresh : ¬ prior (a.atFold r H).log k := by
        have no : ¬ prior (cut a.policy (a.atFold r) H).log k := ad.2.2
        rw [prior,(reached on a.policy).2.2.1] at no
        exact no
      exact (earlier a H 4 k).mpr (.inr ⟨r,lt,c,on,addr,fresh⟩)

def due (a : Program m) (e : Docket) :=
  (∃ i, known (e.value i)) ∧ ¬ charged a e

theorem due_iff (a : Program m) (H : Oracle) :
    due a (history a H) ↔ a.repeated 4 H ∧ ¬ reserved a H := by
  unfold due
  rw [charged_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨i,yes⟩
    exact ⟨i.val,i.isLt,(known_iff (at_checked a i.val) a.policy H).mp yes⟩
  · rintro ⟨i,lt,hit⟩
    exact ⟨⟨i,lt⟩,(known_iff (at_checked a i) a.policy H).mpr hit⟩

def oldSet (a : Program m) :=
  (univ.filter fun f : Blocks.Table m => a.repeated 4 (oracle f)) \ paidSet a

def oldMass (a : Program m) :=
  ∑ e ∈ (DenseJournal.paths m (history a)).filter (due a), DenseJournal.weight m e

theorem exact_old_mass (a : Program m) : (oldSet a).card = oldMass a := by
  rw [oldMass,← DenseJournal.group (logged a) (due a)]
  apply congrArg Finset.card
  ext f
  simp only [oldSet,mem_sdiff,mem_filter,mem_univ,true_and,in_paid,due_iff]

theorem mass_identity (a : Program m) :
    (paidSet a ∪ oldSet a).card = (paidSet a).card + oldMass a ∧
    (∑ e ∈ DenseJournal.paths m (history a), DenseJournal.weight m e) =
      Fintype.card (Blocks.Table m) := by
  have dis : Disjoint (paidSet a) (oldSet a) := by
    apply disjoint_left.mpr
    intro f paid old
    exact (mem_sdiff.mp old).2 paid
  exact ⟨by rw [card_union_of_disjoint dis,exact_old_mass],DenseJournal.conservation (logged a)⟩

theorem empty_run (a : Program m) (H : Oracle) (no : (a.run H).value = none) :
    (history a H).log = (a.run H).log ∧ ¬ charged a (history a H) ∧ ¬ due a (history a H) := by
  have same (i : Nat) : a.atFold i H = a.run H := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have off : (a.atFold i H).value = none := by rw [ih,no]
      have step : a.atFold (i+1) = nextPost a.policy a.choose (a.atFold i) :=
        route_end ..
      rw [step,no_launch off,ih,← no]
  refine ⟨congrArg DenseJournal.Entry.log (same 4),?_,?_⟩
  · rw [charged_iff]
    rintro ⟨r,_,b,k,ad,_⟩
    have off : (a.atFold r H).value = none := by rw [same,no]
    have eq : (cut a.policy (a.atFold r) H).value = some (b,k) := ad.1
    rw [(absent off a.policy).1] at eq
    contradiction
  · exact fun dueNow => (early a H no 4).2 ((due_iff a H).mp dueNow).1

theorem stopped_log (a : Program m) (H : Oracle) (lt : i < 4)
    (on : (a.atFold i H).value = some b)
    (reject : DenseHarvest.answer (b.reply a.policy H) = none) :
    (b.reply a.policy H).reason = .rejected ∧
    (a.atFold (i+1) H).value = none ∧
    (history a H).log = (a.atFold i H).log ++ (b.reply a.policy H).reads ∧
    (seen (history a H).log).card = (seen (a.atFold i H).log).card +
      DenseCallerCharge.fee (b.reply a.policy H).reads (a.atFold i H).log := by
  obtain ⟨halt,why⟩ := rejected on reject a.choose
  have step : a.atFold (i+1) = nextPost a.policy a.choose (a.atFold i) := route_end ..
  have off : (a.atFold (i+1) H).value = none := by rw [step,halt]
  have frozen (n : Nat) (le : i+1 ≤ n) : a.atFold n H = a.atFold (i+1) H := by
    induction le with
    | refl => rfl
    | @step n _ ih =>
      have no : (a.atFold n H).value = none := by rw [ih,off]
      have eq : a.atFold (n+1) = nextPost a.policy a.choose (a.atFold n) := route_end ..
      rw [eq,no_launch no,ih,← off]
  have finalLog : (history a H).log = (a.atFold i H).log ++ (b.reply a.policy H).reads := by
    change (a.atFold 4 H).log = _
    rw [frozen 4 lt,step,halt]
  exact ⟨why,off,finalLog,by rw [finalLog,DenseCallerCharge.extend]⟩

open DenseFirstJoint (Population sample chance)
open Blocks.WorkQuantum.Bounded.Poly (avg)
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

def billed (a : Program m) (select : Selection m) (x : Population m) :=
  disputed select x ∧ sample x ∈ paidSet a

def outside (a : Program m) (select : Selection m) (x : Population m) :=
  disputed select x ∧ sample x ∉ paidSet a ∧ Unsupported a (select x) (oracle (sample x))

def deferred (a : Program m) (select : Selection m) (x : Population m) :=
  disputed select x ∧ sample x ∉ paidSet a ∧ ¬ Unsupported a (select x) (oracle (sample x))

theorem classified (a : Program m) (select : Selection m) (x : Population m)
    (unpaid : deferred a select x) :
    Linked a (select x) (oracle (sample x)) ∧ sample x ∈ oldSet a := by
  obtain ⟨bad,no,inside⟩ := unpaid
  have notFresh : ¬ a.first 4 (oracle (sample x)) :=
    fun yes => no ((in_paid a _).mpr (fresh_reserved a _ yes))
  have link := ((inclusion a (select x) (oracle (sample x)) bad).resolve_left notFresh).resolve_left inside
  exact ⟨link,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,linked_old link⟩,no⟩⟩

theorem deferred_source (a : Program m) (select : Selection m) (v : Population m)
    (unpaid : deferred a select v) :
    let H := oracle (sample v)
    let att := select v
    ∃ x y s os, Read att x y ∧
      DenseRegisteredPrior.Checked (capture x att.parts.flatten) y.plan.fold s
        y.plan.jobs os y.last.worker ∧
      ∃ i < 4, ∃ b f g t d j c,
        (series m att x i concrete).value = some b ∧
        Frame x y.plan.jobs os att.policy (6+i) b f g t d j ∧
        (∀ r < i, ¬ recovers att.policy (series m att x r) concrete) ∧
        Recalled a H i c b j ∧
        (Wrong (dec6 ∘ push t (gamma d)) g ↔
          b.diff.eval (Native.point (limbs (H (DenseCharges.chosen j)))) ≠ 0) ∧
        b.diff ≠ 0 ∧ ¬ Wrong (dec6 ∘ push t (gamma d)) g ∧
        ((prior (a.run H).log (DenseCharges.chosen j) ∧ BeforeChain a H (DenseCharges.chosen j)) ∨
          Excess a H i (DenseCharges.chosen j) c) := by
  intro H att
  obtain ⟨x,y,s,os,read,reg,_,i,lt,b,f,g,t,d,j,c,on,frame,first,r,nz,correct⟩ :=
    (classified a select v unpaid).1
  have result := propagate frame (v := H (DenseCharges.chosen j)) r.fields
  exact ⟨x,y,s,os,read,reg,i,lt,b,f,g,t,d,j,c,on,frame,first,r,result.2.2.1,nz,correct,
    narrowed (f := sample v) lt r.live r.keyEq result.1 r.source unpaid.2.1⟩

theorem disjoint_account (a : Program m) (select : Selection m) :
    chance (disputed select) =
      (chance (outside a select) + chance (deferred a select)) + chance (billed a select) := by
  unfold chance avg
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  refine congrArg (fun r : ℚ => r / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  by_cases bad : disputed select x
  · by_cases paid : sample x ∈ paidSet a
    · simp [billed,outside,deferred,bad,paid]
    · by_cases miss : Unsupported a (select x) (oracle (sample x)) <;>
        simp [billed,outside,deferred,bad,paid,miss]
  · simp [billed,outside,deferred,bad]

theorem paid_bound (a : Program m) (select : Selection m) :
    chance (billed a select) ≤ (((4 * 1458 * 2^64 : Nat) : ℚ) + 2) / 2^256 := by
  have bound := Nat.mul_le_mul_right (2^64) (all_tables a)
  rw [Nat.mul_assoc _ (2^192) (2^64),← pow_add,
    Nat.mul_right_comm (4 * 1458) (Fintype.card (Blocks.Table m)) (2^64)] at bound
  exact DenseFirstJoint.transfer (paidSet a) (billed a select) (fun _ h => h.2) _ bound

theorem ledger (a : Program m) (select : Selection m) :
    chance (disputed select) ≤
      chance (outside a select) + chance (deferred a select) + 764411905 / 2^209 := by
  rw [disjoint_account a select]
  exact add_le_add_right ((paid_bound a select).trans (by norm_num :
    (((4 * 1458 * 2^64 : Nat) : ℚ) + 2) / 2^256 ≤ 764411905 / 2^209)) _

theorem union_price (a : Program m) :
    chance (fun x : Population m => sample x ∈ paidSet a ∪ oldSet a) ≤
      (((paidSet a).card + oldMass a : Nat) : ℚ) / Fintype.card (Blocks.Table m) +
        2 / 2^256 := by
  let F := fun f : Blocks.Table m => if f ∈ paidSet a ∪ oldSet a then (1 : ℚ) else 0
  have cmp := DenseWorkGate.experiment F (by intro t; unfold F; split <;> norm_num)
  have count : avg F =
      (((paidSet a).card + oldMass a : Nat) : ℚ) / Fintype.card (Blocks.Table m) := by
    rw [← (mass_identity a).1]
    have un : (univ.filter fun f => f ∈ paidSet a ∨ f ∈ oldSet a) = paidSet a ∪ oldSet a := by
      ext f
      simp
    simp [avg,F,un]
  have h : avg (fun x : Population m => F (sample x)) - avg F ≤ 2 / (2 : ℚ)^256 :=
    (abs_le.mp cmp).2
  rw [count] at h
  have eq : chance (fun x : Population m => sample x ∈ paidSet a ∪ oldSet a) =
      avg (fun x : Population m => F (sample x)) := by
    unfold chance
    apply congrArg avg
    funext x
    unfold F
    split <;> rfl
  rw [eq]
  exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)

theorem joint_ledger (a : Program m) (select : Selection m) :
    chance (disputed select) ≤ chance (outside a select) +
      ((((paidSet a).card + oldMass a : Nat) : ℚ) / Fintype.card (Blocks.Table m) +
        2 / 2^256) := by
  have inc : ∀ x, disputed select x → outside a select x ∨ sample x ∈ paidSet a ∪ oldSet a := by
    intro x bad
    by_cases paid : sample x ∈ paidSet a
    · exact .inr (mem_union_left _ paid)
    by_cases unsupported : Unsupported a (select x) (oracle (sample x))
    · exact .inl ⟨bad,paid,unsupported⟩
    · exact .inr (mem_union_right _ (classified a select x ⟨bad,paid,unsupported⟩).2)
  exact (DenseCallerCharge.Admission.subadd (disputed select) (outside a select)
    (fun x => sample x ∈ paidSet a ∪ oldSet a) inc).trans (add_le_add_right (union_price a) _)


theorem split_rows {rows : List DenseMixTrace.Row} {head tail : List Observation} {o : Observation}
    (eq : rows.flatMap DenseMixTrace.events = head ++ o :: tail) :
    ∃ left right, rows = left ++ DenseMixTrace.Row.worker o :: right ∧
      left.flatMap DenseMixTrace.events = head := by
  induction rows generalizing head with
  | nil =>
    have len := congrArg List.length eq
    change 0 = (head ++ o :: tail).length at len
    rw [List.length_append,List.length_cons] at len
    omega
  | cons a rows ih =>
    cases a with
    | regular w =>
      obtain ⟨left,right,more,before⟩ := ih (head := head) eq
      exact ⟨.regular w :: left,right,congrArg (List.cons (DenseMixTrace.Row.regular w)) more,before⟩
    | worker v =>
      cases head with
      | nil =>
        change v :: rows.flatMap DenseMixTrace.events = o :: tail at eq
        have same := (List.cons.inj eq).1
        subst v
        exact ⟨[],rows,rfl,rfl⟩
      | cons a head =>
        change v :: rows.flatMap DenseMixTrace.events = a :: (head ++ o :: tail) at eq
        obtain ⟨same,rest⟩ := List.cons.inj eq
        subst a
        obtain ⟨left,right,more,before⟩ := ih rest
        exact ⟨.worker v :: left,right,congrArg (List.cons (DenseMixTrace.Row.worker v)) more,
          congrArg (List.cons v) before⟩

theorem prepend_same (k : Words) (pre xs ys : Reads)
    (same : replay k xs = replay k ys) :
    replay k (pre ++ xs) = replay k (pre ++ ys) := by
  induction pre with
  | nil => exact same
  | cons e pre ih =>
    cases e with
    | partialWord => exact ih
    | full w v => rw [List.cons_append,List.cons_append,replay,replay,ih]

theorem project_rows (rows : List DenseMixTrace.Row) (js : List Job)
    (no : DenseMixTrace.Row.regular k ∉ rows) :
    replay k (DenseCallerCharge.stream js rows) =
      replay k (DenseCallerCharge.workers js (rows.flatMap DenseMixTrace.events)) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    have tail := ih (fun mem => no (List.mem_cons_of_mem _ mem))
    cases a with
    | regular w =>
      have ne : w ≠ k := by
        rintro rfl
        exact no List.mem_cons_self
      change replay k (.full w (concrete w) :: DenseCallerCharge.stream js rows) = _
      rw [replay,ite_eq_right ne]
      exact tail
    | worker o =>
      exact prepend_same k (DenseControl.bill js o) _ _ tail

theorem no_regular {rows : List DenseMixTrace.Row} (read : Read z0 x y)
    (facts : DenseCallerCharge.LedgerFacts y.plan.jobs os y.last.worker y.plan.draws rows)
    (j : Job) : DenseMixTrace.Row.regular (DenseCharges.chosen j) ∉ rows := by
  obtain ⟨_,_,ok,_⟩ := read
  obtain ⟨_,_,_,_,obs⟩ := ActionReadback.sound ok
  intro mem
  have hit : Exposure.full (DenseCharges.chosen j) (concrete (DenseCharges.chosen j)) ∈
      rows.flatMap DenseMixTrace.nonwork :=
    List.mem_flatMap.mpr ⟨.regular (DenseCharges.chosen j),mem,List.mem_cons_self⟩
  rw [← DenseDrawOrder.ledger 0 rows,facts.timing,DenseDrawOrder.charges] at hit
  obtain ⟨d,loc,same⟩ := List.mem_map.mp hit
  have addr : d.2 = DenseCharges.chosen j := (Exposure.full.inj same).1
  have width := ((DenseDrawWire.decoded (DenseDrawWire.accepted obs.bound.demand).1).2.1 d loc).2
  rw [addr,ten] at width
  contradiction

theorem mixed_fit (js : List Job) (rows : List DenseMixTrace.Row)
    (fit : Fits concrete (DenseCallerCharge.workers js (rows.flatMap DenseMixTrace.events))) :
    Fits concrete (DenseCallerCharge.stream js rows) := by
  intro e mem
  obtain ⟨r,loc,hit⟩ := List.mem_flatMap.mp mem
  cases r with
  | regular w =>
    have eq : e = .full w (concrete w) := List.mem_singleton.mp hit
    rw [eq]
    rfl
  | worker o =>
    have hm : o ∈ rows.flatMap DenseMixTrace.events :=
      List.mem_flatMap.mpr ⟨.worker o,loc,List.mem_cons_self⟩
    exact fit e (List.mem_flatMap.mpr ⟨o,hm,hit⟩)

theorem mixed_reader (read : Read z0 x y)
    (reg : DenseRegisteredPrior.Checked (capture x z0.parts.flatten) y.plan.fold s
      y.plan.jobs os y.last.worker)
    (frame : Frame x y.plan.jobs os z0.policy sid b f g t d j) :
    ∃ rows left right,
      DenseCallerCharge.LedgerFacts y.plan.jobs os y.last.worker y.plan.draws rows ∧
      rows = left ++ DenseMixTrace.Row.worker (.digest (2*sid) j.digest) :: right ∧
      (left.flatMap DenseMixTrace.events).length =
        DenseJobClock.total (y.plan.jobs.take sid) + DenseJobClock.work j + 2 ∧
      let pre := DenseCallerCharge.stream y.plan.jobs left
      Fits concrete pre ∧
      DenseCallerCharge.stream y.plan.jobs rows = pre ++
        .full (DenseCharges.chosen j) (concrete (DenseCharges.chosen j)) :: DenseCallerCharge.stream y.plan.jobs right ∧
      replay (DenseCharges.chosen j) pre =
        (if Aliased y.plan.jobs sid j then some (concrete (DenseCharges.chosen j)) else none) ∧
      (prior pre (DenseCharges.chosen j) ↔ Aliased y.plan.jobs sid j) ∧
      (Aliased y.plan.jobs sid j →
        DenseCallerCharge.fee [.full (DenseCharges.chosen j) (concrete (DenseCharges.chosen j))] pre = 0 ∧
        ∃ v, replay (DenseCharges.chosen j) pre = some v ∧
          (x.reads.drop (readAt sid)).take 31 = packet (DenseCharges.chosen j) v ∧
          (Wrong (dec6 ∘ push t (gamma d)) g ↔ b.diff.eval (Native.point (limbs v)) ≠ 0)) := by
  have pos := frame.issued.occurrence.1
  obtain ⟨rows,facts,_⟩ := (clocked read reg).1
  obtain ⟨head,tail,eq,len,_,aliases,_⟩ := actual_reuse reg pos
  obtain ⟨left,right,parts,headEq⟩ := split_rows (facts.order.trans eq)
  have proj : replay (DenseCharges.chosen j) (DenseCallerCharge.stream y.plan.jobs left) =
      replay (DenseCharges.chosen j) (DenseCallerCharge.workers y.plan.jobs head) := by
    have no : DenseMixTrace.Row.regular (DenseCharges.chosen j) ∉ left := by
      intro mem
      apply no_regular read facts j
      rw [parts]
      exact List.mem_append.mpr (.inl mem)
    rw [project_rows left _ no,headEq]
  have fullFit := (DenseControl.precisely reg.plan reg.steps reg.done concrete).mp rfl
  rw [eq,List.flatMap_append] at fullFit
  have beforeFit : Fits concrete (DenseCallerCharge.workers y.plan.jobs head) :=
    ((DenseDriver.appended ..).mp fullFit).1
  have fit : Fits concrete (DenseCallerCharge.stream y.plan.jobs left) :=
    mixed_fit _ _ (by rw [headEq]; exact beforeFit)
  have same : prior (DenseCallerCharge.stream y.plan.jobs left) (DenseCharges.chosen j) ↔ Aliased y.plan.jobs sid j := by
    rw [full_iff fit,proj,← full_iff beforeFit]
    exact aliases
  refine ⟨rows,left,right,facts,parts,by rw [headEq,len],fit,?_,?_,same,?_⟩
  · rw [parts,DenseCallerCharge.stream,List.flatMap_append,List.flatMap_cons,DenseMixTrace.bill,DenseControl.bill,
      show 2*sid/2 = sid by omega,pos]
    all_goals rfl
  · rw [replay_eq fit]
    by_cases oldKey : Aliased y.plan.jobs sid j
    · rw [ite_eq_left (same.mpr oldKey),ite_eq_left oldKey]
    · rw [ite_eq_right (fun h => oldKey (same.mp h)),ite_eq_right oldKey]
  · intro prev
    refine ⟨prior_fee fit (same.mpr prev),concrete (DenseCharges.chosen j),
      (full_iff fit).mp (same.mpr prev),?_,(actual_wrong frame).2.1⟩
    rw [← frame.source,frame.read]

theorem earlier_wrong {r : Nat} {c : Post} {f' g' : Fold} {t' : Col} {d' : Seed}
    (prev : Frame x js os p (6+r) c f' g' t' d' h)
    (now : Frame x js os p (6+i) b f g t d j)
    (addr : DenseCharges.chosen h = DenseCharges.chosen j) (miss : ¬ c.clears p concrete)
    (hit : b.clears p concrete) :
    d' = d ∧
    (x.reads.drop (readAt (6+r))).take 31 = (x.reads.drop (readAt (6+i))).take 31 ∧
    raw concrete (DenseCharges.chosen j) ∈ b.roots \ c.roots ∧
    (c.diff = 0 ∨ (Wrong (dec6 ∘ push t' (gamma d)) g' ∧
      c.diff.eval (Native.point (raw concrete (DenseCharges.chosen j))) ≠ 0)) := by
  have same : d' = d := by rw [prev.reply,now.reply,addr]
  have current := (tested hit).2
  rw [now.address] at current
  have no : raw concrete (DenseCharges.chosen j) ∉ c.roots := by
    intro mem
    apply miss
    rw [root_iff,prev.address,addr]
    exact ⟨now.pass,mem⟩
  refine ⟨same,?_,mem_sdiff.mpr ⟨current,no⟩,?_⟩
  · rw [← prev.source,← now.source,prev.read,now.read,addr]
  · by_cases zero : c.diff = 0
    · exact .inl zero
    have wrong : Wrong (dec6 ∘ push t' (gamma d')) g' := by
      by_contra correct
      exact miss ((actual_wrong prev).2.2.mpr ⟨zero,correct⟩)
    have nz := (actual_wrong prev).2.1.mp wrong
    rw [addr] at nz
    rw [same] at wrong
    exact .inr ⟨wrong,nz⟩

def EarlierResult (x : ActionReadback.Data) (js : List Job) (os : List Observation)
    (p : DenseCaller.Policy) (i : Nat) (b : Post) (j : Job) (d : Seed) :=
  ∀ r < i, ∃ c f g t d' h,
    Frame x js os p (6+r) c f g t d' h ∧
    (DenseCharges.chosen h ≠ DenseCharges.chosen j ∨
      (DenseCharges.chosen h = DenseCharges.chosen j ∧ d' = d ∧
        (x.reads.drop (readAt (6+r))).take 31 = (x.reads.drop (readAt (6+i))).take 31 ∧
        raw concrete (DenseCharges.chosen j) ∈ b.roots \ c.roots ∧
        (c.diff = 0 ∨ (Wrong (dec6 ∘ push t (gamma d)) g ∧
          c.diff.eval (Native.point (raw concrete (DenseCharges.chosen j))) ≠ 0))))

theorem reader_history (link : Linked a z0 H) :
    ∃ x y s os, Read z0 x y ∧
      DenseRegisteredPrior.Checked (capture x z0.parts.flatten) y.plan.fold s
        y.plan.jobs os y.last.worker ∧
      ∃ i < 4, ∃ b f g t d j c,
        Frame x y.plan.jobs os z0.policy (6+i) b f g t d j ∧
        Recalled a H i c b j ∧
        EarlierResult x y.plan.jobs os z0.policy i b j d := by
  obtain ⟨v,y,s,os,read,reg,rows,i,lt,b,f,g,t,d,j,c,_,frame,first,priorReply,nz,correct⟩ := link
  refine ⟨v,y,s,os,read,reg,i,lt,b,f,g,t,d,j,c,frame,priorReply,?_⟩
  intro r ri
  obtain ⟨e,f',g',t',d',h,on,prev⟩ := rows r (lt_trans ri lt)
  refine ⟨e,f',g',t',d',h,prev,?_⟩
  by_cases same : DenseCharges.chosen h = DenseCharges.chosen j
  · have miss : ¬ e.clears z0.policy concrete := fun hit => first r ri ⟨e,on,hit⟩
    exact .inr ⟨same,earlier_wrong prev frame same miss
      ((actual_wrong frame).2.2.mpr ⟨nz,correct⟩)⟩
  · exact .inl same

#print axioms unpack_packet
#print axioms source_packet
#print axioms chosen_words
#print axioms ten
#print axioms alias_iff
#print axioms actual_digest
#print axioms previous_iff
#print axioms actual_reuse
#print axioms initial_reads
#print axioms drop_read
#print axioms bytes_at
#print axioms walk
#print axioms four
#print axioms actual_offsets
#print axioms word_transition
#print axioms actual_wrong
#print axioms clocked
#print axioms disputed_rows
#print axioms replay_eq
#print axioms first_record
#print axioms full_iff
#print axioms full_fixed
#print axioms prior_fee
#print axioms root_iff
#print axioms known_iff
#print axioms cached_cell
#print axioms route_end
#print axioms next_log
#print axioms prior_next
#print axioms earlier
#print axioms first_unique
#print axioms start_keys
#print axioms before_chain
#print axioms origin
#print axioms propagate
#print axioms retrieve
#print axioms inclusion
#print axioms linked_old
#print axioms checked_cut
#print axioms plan_bounds
#print axioms pre_answer
#print axioms later_reserve
#print axioms first_admissible
#print axioms fresh_reserved
#print axioms units_le
#print axioms local_reserve
#print axioms at_price
#print axioms in_paid
#print axioms support
#print axioms all_tables
#print axioms narrowed
#print axioms earlier_log
#print axioms logged
#print axioms charged_iff
#print axioms due_iff
#print axioms exact_old_mass
#print axioms mass_identity
#print axioms empty_run
#print axioms stopped_log
#print axioms classified
#print axioms deferred_source
#print axioms disjoint_account
#print axioms paid_bound
#print axioms ledger
#print axioms union_price
#print axioms joint_ledger
#print axioms split_rows
#print axioms prepend_same
#print axioms project_rows
#print axioms no_regular
#print axioms mixed_fit
#print axioms mixed_reader
#print axioms earlier_wrong
#print axioms reader_history

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWhirVisits
