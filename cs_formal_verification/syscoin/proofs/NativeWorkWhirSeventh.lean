import NativeWorkAppDenseAfterSix
import NativeWorkAppDensePriorSource
import NativeWorkAppDensePriorReadback
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseFoldSeries
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseCaller
import NativeWorkAppDenseJournal
import NativeWorkAppDenseCascade
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseWorkerSeven
import NativeWorkAppDensePrefixSets
import NativeWorkAppDenseVisitSplit
import NativeWorkAppDenseVisit
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseBill
import NativeWorkConcreteActions
import NativeWorkActionReadback
import NativeWorkFirstJoint

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWhirSeventh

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
open Finset Polynomial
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
abbrev Reads := List Exposure

variable {m : Nat} {H G : Oracle} {cfg : Input} {tick sid : Nat}
  {policy : DenseCaller.Policy} {k : Words} {n : Nat} {d : Seed}

def freeze : Reads → DenseJournal.Entry Words
  | [] => ⟨[],[]⟩
  | .full w _ :: _ => ⟨w,[]⟩
  | .partialWord w x :: es =>
    let a := freeze es
    ⟨a.value,.partialWord w x :: a.log⟩

theorem freeze_prefix (es : Reads) : ∃ rest, es = (freeze es).log ++ rest := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    cases e with
    | full w b => exact ⟨.full w b :: es,rfl⟩
    | partialWord w x =>
      obtain ⟨rest,eq⟩ := ih
      exact ⟨rest,congrArg (List.cons (Exposure.partialWord w x)) eq⟩

theorem stable (H G : Oracle) (ctl : DenseDriver.Controller) (fuel : Nat)
    (s : DenseDriver.Cursor) (ns : List DenseDriver.Signal)
    (fits : Fits G (freeze (DenseDriver.run H ctl fuel s ns).reads).log) :
    freeze (DenseDriver.run H ctl fuel s ns).reads =
      freeze (DenseDriver.run G ctl fuel s ns).reads := by
  induction fuel generalizing s ns with
  | zero => rfl
  | succ fuel ih =>
    rw [DenseDriver.run] at fits ⊢
    conv_rhs => rw [DenseDriver.run]
    revert fits
    split <;> try exact fun _ => rfl
    split <;> try exact fun _ => rfl
    split <;> try exact fun _ => rfl
    rename_i node _
    intro fits
    cases node with
    | skip frame => exact ih frame.state (frame.notice :: ns) fits
    | verify w resume => rfl
    | probe w resume =>
      let a := resume (H w 0)
      let more := freeze (DenseDriver.run H ctl fuel a.state (a.notice :: ns)).reads
      change Fits G (.partialWord w (H w 0) :: more.log) at fits
      have same : G w 0 = H w 0 := fits _ List.mem_cons_self
      have tail : Fits G more.log := fun e he => fits e (List.mem_cons_of_mem _ he)
      have eq := ih a.state (a.notice :: ns) tail
      simp only [DenseDriver.prepend,DenseDriver.Node.see,DenseDriver.Node.run,
        List.singleton_append,freeze,same]
      unfold a at eq
      rw [eq]

def worker (c : Input) (t i : Nat) (p : DenseCaller.Policy) : Call DenseDriver.Result :=
  fun H =>
    let r := DenseCaller.execute H c t i p
    ⟨r,r.reads⟩

def pause (c : Input) (t i : Nat) (p : DenseCaller.Policy) : Call Words :=
  fun H => freeze (DenseCaller.execute H c t i p).reads

theorem worker_checked (m : Nat) (c : Input) (t i : Nat) (p : DenseCaller.Policy) :
    Checked m (worker c t i p) := by
  let ctl := DenseCaller.control c t p
  let cur : DenseDriver.Cursor := ⟨t,i,.idle⟩
  constructor
  · intro H
    exact DenseDriver.faithful H ctl DenseCaller.fuelBound cur []
  · intro H G h
    have eq := (DenseDriver.cylinder H G ctl DenseCaller.fuelBound cur []).mpr h
    change DenseCaller.execute H c t i p = DenseCaller.execute G c t i p at eq
    simp only [worker,eq]
  · intro H x mem
    rw [DenseExposure.seen] at mem
    obtain ⟨r,hr,hit⟩ := mem_biUnion.mp mem
    have len := DenseDomain.roots_only H ctl DenseCaller.fuelBound cur [] r
      (List.mem_toFinset.mp hr)
    cases r with
    | partialWord w b =>
      rw [DenseExposure.slots,mem_singleton] at hit
      subst x
      exact DenseDomain.mem_iff.mpr (Nat.le_trans (Nat.le_of_eq len) (by omega))
    | full w b =>
      obtain ⟨_,_,rfl⟩ := mem_image.mp hit
      exact DenseDomain.mem_iff.mpr (Nat.le_trans (Nat.le_of_eq len) (by omega))

theorem pause_checked (m : Nat) (c : Input) (t i : Nat) (p : DenseCaller.Policy) :
    Checked m (pause c t i p) := by
  have ok := worker_checked m c t i p
  constructor
  · intro H
    have fit := ok.fits H
    obtain ⟨rest,eq⟩ := freeze_prefix (worker c t i p H).log
    rw [eq] at fit
    exact ((DenseDriver.appended ..).mp fit).1
  · intro H G h
    exact stable H G (DenseCaller.control c t p) DenseCaller.fuelBound ⟨t,i,.idle⟩ [] h
  · intro H
    have bound := ok.bound H
    obtain ⟨rest,eq⟩ := freeze_prefix (worker c t i p H).log
    rw [eq,DenseExposure.append] at bound
    exact subset_union_left.trans bound

theorem probes {t last : Nat} {s z : DenseWorkers.Pool} {ns : List DenseDriver.Signal}
    {os : List Observation} {es : Reads}
    (path : DenseCaller.Segment H cfg sid t s ns os es last z) :
    es.filterMap longKey = [] := by
  induction path with
  | done => rfl
  | @more t last s z cmd v ns os es step rest ih =>
    rw [List.filterMap_append,ih,List.append_nil]
    unfold DenseDriver.worker
    cases v.action <;> rfl

theorem boundary (es : Reads) (w : Words) (b : Fin 8 → Word)
    (empty : es.filterMap longKey = []) :
    freeze (es ++ [.full w b]) = ⟨w,es⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | full x y => simp [longKey] at empty
    | partialWord x y =>
      change es.filterMap longKey = [] at empty
      rw [List.cons_append,freeze,ih empty]

attribute [local irreducible] DenseDriver.run DenseCaller.execute

def digest (H : Oracle) (w : Words) := (DenseCascade.hashes H).hash w

theorem terminal (H : Oracle) (c : Input) (bits : c.bits = 19)
    (t i : Nat) (p : DenseCaller.Policy) :
    let r := DenseCaller.execute H c t i p
    let q := pause c t i p H
    ∃ n, q.value = key c n ∧ q.log.filterMap longKey = [] ∧
      r.reads = q.log ++ [.full q.value (H q.value)] ∧
      (∃ counts, DenseBill.Account H c counts q.log ∧
        (seen r.reads).card = DenseBill.cost counts n) ∧
      (∃ ns os, r.signals = .launch c :: ns ∧ r.records = .start i :: os) ∧
      ((HashRead.passes (H q.value 0) 19 = false ∧
        DenseHarvest.answer r = none ∧ r.reason = .rejected ∧ r.state.sid = i) ∨
       (HashRead.passes (H q.value 0) 19 = true ∧
        DenseHarvest.answer r = some (n,digest H q.value) ∧
        r.reason = .stopped ∧ r.state.sid = i+1)) := by
  have wide : 16 < c.bits := by rw [bits]; decide
  obtain ⟨ns,os,es,last,u,path,eq⟩ := DenseCaller.all_tables H p wide (by rw [bits]; decide) t i
  have clean := probes path
  have tally := DenseBill.tally path
  have least := DenseMinimum.closed wide path (DenseLocks.start _ _) (DenseMinimum.initial _ _ _)
    (es := es) (fun _ h => h)
  have cut : pause c t i p H = ⟨key c u.best,es⟩ := by
    rw [pause,eq]
    exact boundary es _ _ clean
  dsimp only
  rw [cut,eq]
  refine ⟨u.best,rfl,clean,rfl,⟨_,tally,DenseBill.support tally least⟩,⟨_,_,rfl,rfl⟩,?_⟩
  change (HashRead.passes (H (key c u.best) 0) 19 = false ∧ _) ∨
    (HashRead.passes (H (key c u.best) 0) 19 = true ∧ _)
  cases pass : HashRead.passes (H (key c u.best) 0) 19 with
  | false =>
    refine .inl ⟨rfl,?_,?_,?_⟩
    · simp only [DenseHarvest.answer,DenseCaller.before,List.cons_append,DenseHarvest.finish,
        DensePriorReadback.strip path,DenseCaller.terminal,bits,pass,Bool.false_eq_true,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,bits,pass,Bool.false_eq_true,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,bits,pass,Bool.false_eq_true,↓reduceIte]
  | true =>
    refine .inr ⟨rfl,?_,?_,?_⟩
    · simp only [DenseHarvest.answer,DenseCaller.before,List.cons_append,DenseHarvest.finish,
        DensePriorReadback.strip path,DenseCaller.terminal,bits,pass,↓reduceIte,
        DenseHarvest.seed,digest]
    · simp only [DenseCaller.before,DenseCaller.terminal,bits,pass,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,bits,pass,↓reduceIte]

theorem winner_at (bits : cfg.bits = 19)
    (win : DenseHarvest.answer (DenseCaller.execute H cfg tick sid policy) = some (n,d)) :
    (pause cfg tick sid policy H).value = key cfg n ∧
      d = digest H (key cfg n) ∧ HashRead.passes (H (key cfg n) 0) 19 = true := by
  obtain ⟨a,pos,_,_,_,_,stop | pass⟩ := terminal H cfg bits tick sid policy
  · rw [stop.2.1] at win
    contradiction
  obtain ⟨eq,same⟩ := Prod.mk.inj (Option.some.inj (win.symm.trans pass.2.1))
  subst n
  rw [pos] at same
  exact ⟨pos,same,by rw [← pos]; exact pass.1⟩

noncomputable section

def coord (i : Fin 6) : Fin 8 := ⟨i.val+1,by omega⟩

def cells (w : Words) : Finset Cell := univ.image fun i : Fin 6 => (w,coord i)

def raw (H : Oracle) (w : Words) := List.ofFn fun i : Fin 6 => (H w (coord i)).toNat

theorem encoding (H : Oracle) (w : Words) :
    NativeSampler.words (DenseBatch.rawLane (digest H w)) = raw H w ∧
    dec6 (gamma (digest H w)) = Native.point (raw H w) := by
  have eq : NativeSampler.words (DenseBatch.rawLane (digest H w)) = raw H w := by
    unfold NativeSampler.words DenseBatch.rawLane raw digest
    rewrite [DenseCascade.lanes]
    rfl
  exact ⟨eq,(DenseBatch.projected _).trans (congrArg Native.point eq)⟩

theorem size (w : Words) : (cells w).card = 6 := by
  have inj : Function.Injective (fun i : Fin 6 => (w,coord i)) := by
    intro i j h
    exact Fin.ext (Nat.succ.inj (congrArg (@Fin.val 8) (Prod.mk.inj h).2))
  rw [cells,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem hidden {es : Reads} (fresh : ¬ prior es k) :
    Disjoint (seen es) (cells k) := by
  apply disjoint_left.mpr
  intro x old hit
  obtain ⟨i,_,rfl⟩ := mem_image.mp hit
  have mem : (k,coord i) ∈ DenseCountReply.visit k := by
    rw [DenseCountReply.visit,DenseExposure.slots]
    exact mem_image.mpr ⟨coord i,mem_univ _,rfl⟩
  have eq := mem_singleton.mp (DenseWorkerSeven.overlap fresh (mem_inter.mpr ⟨old,mem⟩))
  have bad := congrArg (@Fin.val 8) (Prod.mk.inj eq).2
  change i.val + 1 = 0 at bad
  omega

theorem raw_iff : raw H k = raw G k ↔ DenseExposure.Same H G (cells k) := by
  constructor
  · intro eq x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact BitVec.eq_of_toNat_eq (congrFun (List.ofFn_injective eq) i)
  · intro eq
    refine congrArg List.ofFn (funext (fun i => ?_))
    exact congrArg BitVec.toNat (eq (k,coord i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

variable {α : Type} {p : Call α}

def fiber (m : Nat) (p : Call α) (H : Oracle) (w : Words) (xs : List Nat) :=
  (DenseJournal.tables m p H).filter fun t => raw (oracle t) w = xs

theorem same_fiber (ok : Checked m p) {xs : List Nat} {u : Blocks.Table m}
    (mem : u ∈ fiber m p H k xs) :
    fiber m p H k xs = DenseJoint.tables m (oracle u) (seen (p H).log ∪ cells k) := by
  have h := mem_filter.mp mem
  have a := (DenseJournal.agrees ok H (oracle u)).mp (mem_filter.mp h.1).2
  ext t
  simp only [fiber,DenseJournal.tables,DenseJoint.tables,mem_filter,mem_univ,true_and,
    DenseJournal.agrees ok,← h.2,raw_iff]
  constructor
  · rintro ⟨b,c⟩ x hx
    rcases mem_union.mp hx with left | right
    · exact (a x left).symm.trans (b x left)
    · exact (c x right).symm
  · intro b
    exact ⟨fun x hx => (a x hx).trans (b x (mem_union_left _ hx)),
      fun x hx => (b x (mem_union_right _ hx)).symm⟩

theorem cell_mass (ok : Checked m p) (len : k.length = 10)
    (fresh : ¬ prior (p H).log k) (xs : List Nat) (occurs : (fiber m p H k xs).Nonempty) :
    (fiber m p H k xs).card * 2^192 = (DenseJournal.tables m p H).card := by
  obtain ⟨u,mem⟩ := occurs
  have within : cells k ⊆ DenseDomain.domain m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact DenseDomain.mem_iff.mpr (by omega)
  have count : (seen (p H).log ∪ cells k).card = (seen (p H).log).card + 6 := by
    rw [card_union_of_disjoint (hidden fresh),size]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2^32 : Nat)^(seen (p H).log).card by positivity)
  rw [same_fiber ok mem,DenseJournal.mass ok H,Nat.mul_assoc,
    show (2:Nat)^192 = (2^32)^6 by decide,← pow_add,Nat.add_comm 6,← count]
  exact DenseJoint.mass (union_subset (ok.bound H) within) (oracle u)

theorem multiple (ok : Checked m p) (len : k.length = 10)
    (fresh : ¬ prior (p H).log k) (B : Finset (List Nat)) :
    ((DenseJournal.tables m p H).filter fun f => raw (oracle f) k ∈ B).card *
        2^192 ≤ B.card * (DenseJournal.tables m p H).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ B, (DenseJournal.tables m p H).card := by
      apply sum_le_sum
      intro xs _
      change (fiber m p H k xs).card * _ ≤ _
      by_cases occurs : (fiber m p H k xs).Nonempty
      · exact (cell_mass ok len fresh xs occurs).le
      · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
        exact Nat.zero_le _
    _ = _ := by simp

structure Post where
  machine : Machine
  sent : Words
  tick : Nat
  sid : Nat

def Post.work (b : Post) := DenseContinuation.work b.machine.state b.sent

def Post.diff (b : Post) : L[X] :=
  DenseQuadratic.proposed b.sent - DenseQuadratic.proposed b.machine.words

def Post.roots (b : Post) := DensePrefixSets.exceptional 2 b.diff

theorem degree (b : Post) : b.diff.natDegree ≤ 2 :=
  (natDegree_sub_le _ _).trans (max_le (DenseQuadratic.bound _) (DenseQuadratic.bound _))

theorem cap (b : Post) : b.roots.card ≤ 1458 := DensePrefixSets.card 2 _

def Post.reply (b : Post) (p : DenseCaller.Policy) (H : Oracle) :=
  DenseCaller.execute H b.work b.tick b.sid p

def Post.address (b : Post) (p : DenseCaller.Policy) (H : Oracle) :=
  (pause b.work b.tick b.sid p H).value

def Post.clears (b : Post) (p : DenseCaller.Policy) (H : Oracle) :=
  ∃ n d, DenseHarvest.answer (b.reply p H) = some (n,d) ∧
    b.diff ≠ 0 ∧ b.diff.eval (dec6 (gamma d)) = 0

theorem address_size (b : Post) (p : DenseCaller.Policy) (H : Oracle) :
    (b.address p H).length = 10 := by
  obtain ⟨i,eq,_⟩ := terminal H b.work rfl b.tick b.sid p
  rw [Post.address,eq,key,List.length_append,List.length_ofFn]
  all_goals rfl

theorem tested {b : Post} (ev : b.clears policy H) :
    HashRead.passes (H (b.address policy H) 0) 19 = true ∧
    raw H (b.address policy H) ∈ b.roots := by
  obtain ⟨i,y,win,nz,zero⟩ := ev
  obtain ⟨pos,same,pass⟩ := winner_at (cfg := b.work) (H := H) (tick := b.tick)
    (sid := b.sid) (policy := policy) rfl win
  rw [Post.address,pos]
  refine ⟨pass,?_⟩
  rw [same] at zero
  rw [← (encoding H (key b.work i)).1]
  exact DensePrefixSets.member (DenseBatch.counted nz (degree b) zero)

abbrev Posting := Call (Option Post)

def stopAt (p : DenseCaller.Policy) : Option Post → Call (Option (Post × Words))
  | none => DenseJournal.fixed none
  | some b => nextCall (pause b.work b.tick b.sid p) fun w =>
    DenseJournal.fixed (some (b,w))

def cut (p : DenseCaller.Policy) (q : Posting) := nextCall q (stopAt p)

def finishAt (p : DenseCaller.Policy) : Option Post → Call (Option DenseDriver.Result)
  | none => DenseJournal.fixed none
  | some b => nextCall (worker b.work b.tick b.sid p) fun r => DenseJournal.fixed (some r)

def finish (p : DenseCaller.Policy) (q : Posting) := nextCall q (finishAt p)

variable {q : Posting} {b : Post}

theorem cut_checked (ok : Checked m q) (p : DenseCaller.Policy) : Checked m (cut p q) := by
  refine DenseJournal.compose (q := stopAt p) ok ?_
  rintro (_ | a)
  · rw [stopAt]
    exact DenseJournal.constant ..
  · rw [stopAt]
    exact DenseJournal.compose (pause_checked m a.work a.tick a.sid p) (fun _ => DenseJournal.constant ..)

theorem finish_checked (ok : Checked m q) (p : DenseCaller.Policy) :
    Checked m (finish p q) := by
  refine DenseJournal.compose (q := finishAt p) ok ?_
  rintro (_ | a)
  · rw [finishAt]
    exact DenseJournal.constant ..
  · rw [finishAt]
    exact DenseJournal.compose (worker_checked m a.work a.tick a.sid p) (fun _ => DenseJournal.constant ..)

theorem absent (off : (q H).value = none) (p : DenseCaller.Policy) :
    cut p q H = ⟨none,(q H).log⟩ ∧ finish p q H = ⟨none,(q H).log⟩ := by
  simp only [cut,finish,nextCall,off,stopAt,finishAt,DenseJournal.fixed,List.append_nil,and_self]

theorem reached (on : (q H).value = some b) (p : DenseCaller.Policy) :
    (cut p q H).value = some (b,b.address p H) ∧
    (cut p q H).log = (q H).log ++ (pause b.work b.tick b.sid p H).log ∧
    ((cut p q H).log.filterMap longKey = (q H).log.filterMap longKey) ∧
    (finish p q H).value = some (b.reply p H) ∧
    (finish p q H).log = (q H).log ++ (b.reply p H).reads ∧
    (finish p q H).log = (cut p q H).log ++ [.full (b.address p H) (H (b.address p H))] := by
  obtain ⟨_,_,clean,reads,_⟩ := terminal H b.work rfl b.tick b.sid p
  simp only [cut,finish,nextCall,on,stopAt,finishAt,DenseJournal.fixed,worker,
    Post.reply,Post.address,List.append_nil,List.filterMap_append,clean,reads,List.append_assoc,
    and_self]

theorem exact_fee (on : (q H).value = some b) (p : DenseCaller.Policy) :
    (seen (finish p q H).log).card =
      (seen (q H).log).card + DenseCallerCharge.fee (b.reply p H).reads (q H).log := by
  rw [(reached on p).2.2.2.2.1,DenseCallerCharge.extend]

theorem causal (ok : Checked m q) (p : DenseCaller.Policy) (on : (q H).value = some b)
    (fit : Fits G (cut p q H).log) :
    (q G).value = some b ∧ b.address p G = b.address p H ∧
      (cut p q G).log = (cut p q H).log := by
  have stableCut := (cut_checked ok p).replay H G fit
  rw [(reached on p).2.1] at fit
  have same := ok.replay H G ((DenseDriver.appended ..).mp fit).1
  have next : (q G).value = some b := by rw [← same,on]
  have value := congrArg (fun a : DenseJournal.Entry (Option (Post × Words)) => a.value) stableCut
  rw [(reached on p).1,(reached next p).1] at value
  exact ⟨next,(Prod.mk.inj (Option.some.inj value)).2.symm,congrArg DenseJournal.Entry.log stableCut.symm⟩

def fresh (p : DenseCaller.Policy) (q : Posting) (H : Oracle) :=
  ∃ b, (q H).value = some b ∧ ¬ prior (q H).log (b.address p H) ∧ b.clears p H

def old (p : DenseCaller.Policy) (q : Posting) (H : Oracle) :=
  ∃ b, (q H).value = some b ∧ prior (q H).log (b.address p H) ∧ b.clears p H

theorem split_visit (p : DenseCaller.Policy) (q : Posting) (H : Oracle) :
    ((∃ b, (q H).value = some b ∧ b.clears p H) ↔ fresh p q H ∨ old p q H) ∧
    ¬ (fresh p q H ∧ old p q H) := by
  constructor
  · constructor
    · rintro ⟨a,on,ev⟩
      by_cases h : prior (q H).log (a.address p H)
      · exact .inr ⟨a,on,h,ev⟩
      · exact .inl ⟨a,on,h,ev⟩
    · rintro (⟨a,on,_,ev⟩ | ⟨a,on,_,ev⟩) <;> exact ⟨a,on,ev⟩
  · rintro ⟨⟨a,on,no,_⟩,⟨c,other,yes,_⟩⟩
    cases Option.some.inj (on.symm.trans other)
    exact no yes

theorem reused (ok : Checked m q) (ev : old policy q H) :
    ∃ b, (q H).value = some b ∧ b.clears policy H ∧
      .full (b.address policy H) (H (b.address policy H)) ∈ (q H).log ∧
      (finish policy q H).log = (cut policy q H).log ++
        [.full (b.address policy H) (H (b.address policy H))] := by
  obtain ⟨a,on,prev,hit⟩ := ev
  refine ⟨a,on,hit,?_,(reached on policy).2.2.2.2.2⟩
  rw [prior] at prev
  obtain ⟨e,mem,pos⟩ := List.mem_filterMap.mp prev
  cases e with
  | partialWord => contradiction
  | full w z =>
    have same : H w = z := ok.fits H _ mem
    have addr : w = a.address policy H := Option.some.inj pos
    rw [← addr,same]
    exact mem

def priceAt (x : DenseJournal.Entry (Option (Post × Words))) : Nat :=
  match x.value with
  | none => 0
  | some (a,w) => if prior x.log w then 0 else a.roots.card

theorem cost_target (on : (q H).value = some b) (p : DenseCaller.Policy)
    (newKey : ¬ prior (q H).log (b.address p H)) :
    priceAt (cut p q H) = b.roots.card := by
  have row := reached on p
  have clean : ¬ prior (cut p q H).log (b.address p H) := by
    unfold prior
    rw [row.2.2.1]
    exact newKey
  simp only [priceAt,row.1,ite_eq_right clean]

theorem prefix_price (ok : Checked m q) (p : DenseCaller.Policy) (H : Oracle) :
    let c := cut p q
    ((DenseJournal.tables m c H).filter fun t => fresh p q (oracle t)).card * 2^192 ≤
      priceAt (c H) * (DenseJournal.tables m c H).card := by
  let c := cut p q
  let A := (DenseJournal.tables m c H).filter fun t => fresh p q (oracle t)
  change A.card * _ ≤ priceAt (c H) * (DenseJournal.tables m c H).card
  by_cases occurs : A.Nonempty
  · obtain ⟨u,mem⟩ := occurs
    obtain ⟨base,a,on,newKey,_⟩ := mem_filter.mp mem
    have same : c (oracle u) = c H := (mem_filter.mp base).2
    have row := reached on p
    have clean : ¬ prior (c H).log (a.address p (oracle u)) := by
      rw [← same]
      unfold prior
      rw [show (c (oracle u)).log.filterMap longKey = _ from row.2.2.1]
      exact newKey
    have rate : priceAt (c H) = a.roots.card := by rw [← same]; exact cost_target on p newKey
    have smaller : A ⊆ (DenseJournal.tables m c H).filter
        (fun t => raw (oracle t) (a.address p (oracle u)) ∈ a.roots) := by
      intro t ht
      obtain ⟨atBase,b,ready,_,ev⟩ := mem_filter.mp ht
      have eq : c (oracle u) = c (oracle t) := same.trans (mem_filter.mp atBase).2.symm
      have values : some (a,a.address p (oracle u)) = some (b,b.address p (oracle t)) :=
        row.1.symm.trans ((congrArg DenseJournal.Entry.value eq).trans (reached ready p).1)
      obtain ⟨ab,addr⟩ := Prod.mk.inj (Option.some.inj values)
      refine mem_filter.mpr ⟨atBase,?_⟩
      rw [addr,ab]
      exact (tested ev).2
    rw [rate]
    exact (Nat.mul_le_mul_right _ (card_le_card smaller)).trans
      (multiple (cut_checked ok p) (address_size a p (oracle u)) clean a.roots)
  · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

def events (m : Nat) (p : DenseCaller.Policy) (q : Posting) :=
  univ.filter fun t : Blocks.Table m => fresh p q (oracle t)

theorem weighted (ok : Checked m q) (p : DenseCaller.Policy) :
    (events m p q).card * 2^192 ≤
      ∑ t : Blocks.Table m, priceAt (cut p q (oracle t)) :=
  DenseVisitSplit.partition (m := m) (cut p q) priceAt (fresh p q) (prefix_price ok p)

theorem price (ok : Checked m q) (p : DenseCaller.Policy) :
    (events m p q).card * 2^192 ≤ 1458 * Fintype.card (Blocks.Table m) := by
  apply (weighted ok p).trans
  have bound (x : DenseJournal.Entry (Option (Post × Words))) : priceAt x ≤ 1458 := by
    unfold priceAt
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact cap _
  exact (sum_le_sum (s := univ) (fun t _ => bound (cut p q (oracle t)))).trans_eq
    (by rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm])

open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseNextCommit (column)
open DenseContinuation (push)
open DenseVectors (Col)

def initial (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output) : Option Machine := do
  let y ← DenseAnswerCut.issued ret
  let data ← ret.payload
  let some ⟨_,.ready l⟩ := prev | none
  let r ← DenseSignal.read l ret.prior.prior
  let t := DenseParabola.fold (DenseMixing.mix job (gamma r.d)) (gamma r.s)
  return ⟨(DenseNextCommit.collect r ret.prior.prior.words y data).resume,t⟩

def issue (t : Nat) (a : Machine) : Option Post :=
  if a.ready then some ⟨a,a.words,t,5⟩ else none

def sixth (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (t : Nat) (p : DenseCaller.Policy) : Posting :=
  nextCall (DenseNextCommit.paired m jobs (DensePriorReadback.contest t p) v e) fun pair =>
    DenseJournal.fixed ((initial (jobs 6) pair.1 pair.2).bind (issue t))

variable {jobs : Masks.Jobs} {v : View} {e : Words} {pol : DenseContest.Policy}

theorem port_checked (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (eight : v.tops.length = 8) (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) : Checked m (DenseNextCommit.paired m jobs pol v e) := by
  have base : Checked m (DenseIssuedRun.run jobs pol v e) :=
    DenseBaseCall.checked (v := view (columns jobs) v) (e := e) (m := m)
      (DenseGather.width (columns jobs)) room space pol (jobs 6)
  have head := DenseGkrPosted.checked m jobs v e room
  refine ⟨base.fits,?_,base.bound⟩
  intro H G fit
  have eq := base.replay H G fit
  change Fits G (DenseIssuedRun.run jobs pol v e H).log at fit
  obtain ⟨_,hist⟩ := DenseNextCommit.chronological m jobs pol v e eight H
  rw [hist] at fit
  have earlier := head.replay H G ((DenseDriver.appended ..).mp fit).1
  simp only [DenseNextCommit.paired,eq,earlier]

theorem sixth_checked (jobs : Masks.Jobs) (eight : v.tops.length = 8)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (t : Nat) (p : DenseCaller.Policy) : Checked m (sixth m jobs v e t p) := by
  unfold sixth
  exact DenseJournal.compose (port_checked _ _ _ eight room space) (fun _ => DenseJournal.constant ..)

theorem port_source {r : DenseSignal.Result} {w : Nat} {z : Seed} {data : Words}
    {u : Fold} (m : Nat) (eight : v.tops.length = 8)
    (del : DenseNextCommit.Delivery jobs pol v e r w z data u) :
    let y := DenseNextCommit.paired m jobs pol v e concrete
    initial (jobs 6) y.value.1 y.value.2 =
      some ⟨(DenseNextCommit.inputs jobs v e r (DenseSqueeze.packet concrete w z) data).resume,
        DenseHolds.column jobs (gamma r.d) (gamma r.s)⟩ := by
  let src := view (columns jobs) v
  let ret := (DenseIssuedRun.run jobs pol v e concrete).value
  have prev : (DenseGkrPosted.publicRun m jobs v e concrete).value =
      some (DenseLaunch.gkr (jobs 6) src e concrete).value := by
    exact congrArg (fun x : DenseJournal.Entry (Option DenseStages.Output) => x.value)
      (DenseGkrPosted.public_run m jobs v e concrete eight)
  have query : ret.prior = (DenseQueryCall.run pol (jobs 6) src e concrete).value :=
    (DenseBaseCall.chronology (DenseAffineBase.leaves jobs) pol (jobs 6) src e concrete).1
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced del.success
  have hit := DenseQueryCall.launched bs fs del.success.outside
  have outer : ret.prior.prior = (DenseOutside.run (jobs 6) src e concrete).value := by
    rw [query,DenseQueryCall.issued pol hit]
  have out : DenseAnswerCut.issued ret = some (DenseSqueeze.packet concrete w z) :=
    (DenseIssuedRun.returned (v := v) del.success).1
  have ready : (DenseLaunch.gkr (jobs 6) src e concrete).value.status = .ready r.l :=
    del.success.ready
  have report : ∃ xs, (DenseGkrPosted.publicRun m jobs v e concrete).value =
      some ⟨xs,.ready r.l⟩ := by
    refine ⟨(DenseLaunch.gkr (jobs 6) src e concrete).value.sent,?_⟩
    rw [prev,← ready]
  obtain ⟨_,eq⟩ := report
  have signal : DenseSignal.read r.l (DenseOutside.run (jobs 6) src e concrete).value =
      some r := (DenseSavedCall.signals del.success).1
  have sent : ret.payload = some data := del.payload
  change initial (jobs 6) (DenseGkrPosted.publicRun m jobs v e concrete).value ret = _
  simp only [eq,initial,outer,signal,Bind.bind,pure,Option.bind_some,out,sent,
    DenseHolds.column,DenseNextCommit.inputs,src]

variable {x : ActionReadback.Data} {bs : ActionReadback.Bytes} {u f g : Fold} {s : Session}
  {js : List Job} {os : List Observation} {stop : DenseWorkers.State}
  {a : DenseAfterSix.Initial} {nonce : Nat} {t : Col} {j : Job} {xs : Words}

theorem initial_registered (m : Nat)
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (yes : DensePriorSource.review (jobs 6) x = some true)
    (t : Nat) (p : DenseCaller.Policy) :
    let y := DenseNextCommit.paired m jobs (DensePriorReadback.contest t p)
      (App.parse x.owner) x.challenges concrete
    initial (jobs 6) y.value.1 y.value.2 = some (aligned s.post (column s jobs)) := by
  have bound := (DensePriorSource.files (jobs := jobs) (x := x) (bs := bs) reg t p).symm.trans yes
  obtain ⟨base,splitTape,large⟩ :=
    DenseRegisteredPrior.source_fields reg.verified (Option.some.inj bound)
  have eight := (DenseGkrPosted.front_room reg.verified.front).1
  obtain ⟨_,hit⟩ := (DenseRegisteredPrior.issued_iff reg.top eight).mpr large
  obtain ⟨r,w,z,data,last,_,del⟩ := DenseNextCommit.delivery reg.top eight hit
  have assoc := reg.verified
  rw [base] at assoc
  rw [splitTape] at assoc
  obtain ⟨batch,fold,_,same,_⟩ := DenseNextCommit.transfer reg.top eight del assoc
  have src := port_source m eight del
  have step := (DenseNextCommit.delivered reg.top eight del m).1
  rw [step,← same] at src
  rw [DenseNextCommit.column,batch,fold]
  exact src

theorem sixth_registered (m : Nat)
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (yes : DensePriorSource.review (jobs 6) x = some true)
    (src : DenseAfterSix.Base jobs x s nonce a)
    (t : Nat) (p : DenseCaller.Policy) (ready : a.machine.ready = true) :
    (sixth m jobs (App.parse x.owner) x.challenges t p concrete).value =
      some ⟨a.machine,a.sixth,t,5⟩ := by
  have emitted := initial_registered m reg yes t p
  rw [← src.machine] at emitted
  dsimp only [sixth,nextCall,DenseJournal.fixed]
  rw [emitted,Option.bind_some,issue,ite_eq_left ready,src.sent]

def advance (a : Machine) (ws : Words) (i : Nat) (y : Seed) : Machine :=
  let paid := DenseInsertion.result a.state.s ws (low i) (high i) 19
  let z := gamma y
  aligned (DenseQuadratic.transition a.state a.state.z.tail {paid with seed := y}
    (DenseParabola.nextClaim ws z) z) (push a.table z)

theorem advance_real (a : Machine) (ws : Words) (i : Nat)
    (eq : d = Statement.workSeed (Blake.hashes.chain a.state.s.seed ws) (low i) (high i)) :
    advance a ws i d =
      aligned (DenseInsertion.advance a.state a.state.z.tail ws (low i) (high i) 19)
        (push a.table (gamma d)) := by
  rw [eq]
  all_goals rfl

abbrev Sender := Reads → Nat → Machine → Option Words

def send (choose : Sender) (es : Reads) (i clk : Nat) (a : Machine) : Option Post := do
  let ws ← choose es i a
  guard (ws.length = 18 ∧ ws.all Unified.canonical = true)
  return ⟨a,ws,clk,i⟩

def after (choose : Sender) (es : Reads) (a : Post) (r : DenseDriver.Result) : Option Post := do
  let (i,y) ← DenseHarvest.answer r
  let m := advance a.machine a.sent i y
  send choose es (a.sid+1) r.state.tick m

def nextPost (p : DenseCaller.Policy) (choose : Sender) (q : Posting) : Posting := fun H =>
  let z := finish p q H
  let value := do
    let a ← (q H).value
    let r ← z.value
    after choose z.log a r
  ⟨value,z.log⟩

theorem next_checked (ok : Checked m q) (p : DenseCaller.Policy) (choose : Sender) :
    Checked m (nextPost p choose q) := by
  have done := finish_checked ok p
  refine ⟨done.fits,?_,done.bound⟩
  intro H G fit
  change Fits G (finish p q H).log at fit
  have same := done.replay H G fit
  have start := ((DenseDriver.appended G (q H).log (finishAt p (q H).value H).log).mp fit).1
  have before := ok.replay H G start
  simp only [nextPost,same,before]

theorem next_value (on : (q H).value = some b) (choose : Sender) (p : DenseCaller.Policy) :
    (nextPost p choose q H).value = after choose (finish p q H).log b (b.reply p H) := by
  simp only [nextPost,on,(reached on p).2.2.2.1,Bind.bind,Option.bind_some]

theorem no_launch (off : (q H).value = none) (p : DenseCaller.Policy) (choose : Sender) :
    nextPost p choose q H = ⟨none,(q H).log⟩ := by
  simp only [nextPost,off,(absent off p).2,Bind.bind,Option.bind_none]

theorem rejected (on : (q H).value = some b)
    (stop : DenseHarvest.answer (b.reply policy H) = none) (choose : Sender) :
    nextPost policy choose q H = ⟨none,(q H).log ++ (b.reply policy H).reads⟩ ∧
    (b.reply policy H).reason = .rejected := by
  have paid := (reached on policy).2.2.2.2.1
  have no : (nextPost policy choose q H).value = none := by
    rw [next_value on,after,stop]
    all_goals rfl
  obtain ⟨_,_,_,_,_,_,bad | win⟩ := terminal H b.work rfl b.tick b.sid policy
  · have eq := congrArg₂ (fun x es => (⟨x,es⟩ : DenseJournal.Entry (Option Post))) no paid
    exact ⟨eq,bad.2.2.1⟩
  · change DenseHarvest.answer (DenseCaller.execute H b.work b.tick b.sid policy) = none at stop
    rw [win.2.1] at stop
    contradiction

theorem sent (on : (q H).value = some b)
    (win : DenseHarvest.answer (b.reply policy H) = some (n,d))
    {choose : Sender} (posted : choose (finish policy q H).log (b.sid+1)
      (advance b.machine b.sent n d) = some xs)
    (width : xs.length = 18) (canon : xs.all Unified.canonical = true) :
    (nextPost policy choose q H).value =
      some ⟨advance b.machine b.sent n d,xs,(b.reply policy H).state.tick,b.sid+1⟩ := by
  rw [next_value on]
  simp only [after,win,send,posted,guard,ite_eq_left (And.intro width canon),
    Bind.bind,pure,Option.bind_some]

def route (p : DenseCaller.Policy) (choose : Sender) : Nat → Posting → Posting
  | 0,r => r
  | i+1,r => route p choose i (nextPost p choose r)

theorem route_checked (ok : Checked m q) (p : DenseCaller.Policy) (choose : Sender) (i : Nat) :
    Checked m (route p choose i q) := by
  induction i generalizing q with
  | zero => exact ok
  | succ i ih => exact ih (next_checked ok p choose)

def pool (m : Nat) (p : DenseCaller.Policy) (choose : Sender) (q : Posting) (count : Nat) :=
  (range count).biUnion fun i => events m p (route p choose i q)

theorem pool_price (ok : Checked m q) (p : DenseCaller.Policy) (choose : Sender) (count : Nat) :
    (pool m p choose q count).card * 2^192 ≤
      count * 1458 * Fintype.card (Blocks.Table m) := by
  unfold pool
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [Finset.sum_mul]
  refine (sum_le_sum (s := range count) (fun i _ => price (route_checked ok p choose i) p)).trans ?_
  rw [sum_const,card_range,smul_eq_mul,← Nat.mul_assoc]

def recovers (p : DenseCaller.Policy) (q : Posting) (H : Oracle) :=
  ∃ a, (q H).value = some a ∧ a.clears p H

def during (p : DenseCaller.Policy) (choose : Sender) (q : Posting) (count : Nat)
    (H : Oracle) := ∃ i < count, recovers p (route p choose i q) H

theorem later {choose : Sender} {count : Nat}
    (h : during policy choose (nextPost policy choose q) count H) :
    during policy choose q (count+1) H := by
  obtain ⟨i,lt,ev⟩ := h
  exact ⟨i+1,Nat.succ_lt_succ lt,ev⟩

theorem now {choose : Sender} {count : Nat} (h : recovers policy q H) :
    during policy choose q (count+1) H :=
  ⟨0,Nat.zero_lt_succ _,h⟩

def offset (i : Nat) : Nat := 17148 + 29*(i-5)

def fragment (actions : Words) (i : Nat) := ((actions.drop (offset i)).take 29).drop 11

def script (actions : Words) : Sender := fun _ i _ => some (fragment actions i)

def seventh (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (t : Nat) (p : DenseCaller.Policy) (choose : Sender) :=
  nextPost p choose (sixth m jobs v e t p)

def recorded (m : Nat) (jobs : Masks.Jobs) (x : ActionReadback.Data)
    (t : Nat) (p : DenseCaller.Policy) :=
  seventh m jobs (App.parse x.owner) x.challenges t p (script x.actions)

theorem recorded_checked (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (space : 192 ≤ m+10) (jobs : Masks.Jobs) (t : Nat) (p : DenseCaller.Policy) :
    Checked m (recorded m jobs x t p) := by
  obtain ⟨eight,width,_⟩ := DenseGkrPosted.front_room reg.verified.front
  have room : (App.parse x.owner).tops.length + x.challenges.length + 128 ≤ m+10 := by
    change (App.parse x.owner).tops.length = 8 at eight
    change x.challenges.length = 42 at width
    rw [eight,width]
    omega
  exact next_checked (sixth_checked jobs eight room space t p) p _

open DenseAfterSix (Site Echo seventhAction)
open DenseQuadratic (Wrong)
open DenseFoldSeries (Difference)

def row (f : Fold) (t : Col) (ws : Words) (clk i : Nat) : Post :=
  ⟨aligned f t,ws,clk,i⟩

theorem polynomial (f : Fold) (t : Col) (ws : Words) (clk i : Nat) :
    (row f t ws clk i).diff = Difference t f ws := by
  change DenseQuadratic.proposed ws - DenseQuadratic.proposed (aligned f t).words = _
  rw [DenseAfterSix.aligned_words]
  rfl

theorem same_job (paid : DenseAfterSix.Paid js os sid f xs d j) (t : Col) (clk : Nat)
    (p : DenseCaller.Policy) :
    let a := row f t xs clk sid
    a.work = input j ∧ DenseHarvest.answer (a.reply p concrete) = some (winner j,d) ∧
    a.address p concrete = DenseCharges.chosen j ∧
    d = digest concrete (DenseCharges.chosen j) ∧
    HashRead.passes (concrete (DenseCharges.chosen j) 0) 19 = true := by
  let a := row f t xs clk sid
  have eq : a.work = input j := paid.cfg.symm
  have win : DenseHarvest.answer (DenseCaller.execute concrete a.work clk sid p) =
      some (winner j,d) := by rw [eq]; exact paid.replay clk p
  have atK := winner_at (cfg := a.work) (tick := clk) (sid := sid) (policy := p)
    (H := concrete) rfl win
  have address : key a.work (winner j) = DenseCharges.chosen j := by
    rw [eq]
    all_goals rfl
  rw [address] at atK
  exact ⟨eq,win,atK⟩

theorem posted_six (m : Nat)
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (yes : DensePriorSource.review (jobs 6) x = some true)
    (src : DenseAfterSix.Base jobs x s nonce a)
    (first : Site js os policy tick 5 s.post f (column s jobs) a.sixth d j)
    (echo : Echo policy tick 5 s.post f (column s jobs) a.sixth d j)
    (width : (seventhAction x).length = 18)
    (canon : (seventhAction x).all Unified.canonical = true) :
    let clk := (DenseAfterSix.launch policy tick 5 a.machine).state.tick
    (recorded m jobs x tick policy concrete).value =
      some (row f (push (column s jobs) (gamma d)) (seventhAction x) clk 6) := by
  have ready : a.machine.ready = true := by rw [src.machine]; exact first.guardOK
  have on := sixth_registered m reg yes src tick policy ready
  let start : Post := ⟨a.machine,a.sixth,tick,5⟩
  have exec : start.reply policy concrete = DenseAfterSix.launch policy tick 5 a.machine := by
    dsimp only [start,Post.reply,Post.work]
    rw [src.sent]
    all_goals rfl
  have win : DenseHarvest.answer (start.reply policy concrete) = some (winner j,d) := by
    rw [exec,src.machine]
    exact echo.answer
  have adv : advance a.machine a.sixth (winner j) d =
      aligned f (push (column s jobs) (gamma d)) := by
    have dg : d = Statement.workSeed (Blake.hashes.chain a.machine.state.s.seed a.sixth)
        (low (winner j)) (high (winner j)) := by
      rw [src.machine]
      exact (DenseAfterSix.site_read first).2
    rw [advance_real _ _ _ dg,src.sent,src.machine]
    exact echo.sameState
  let base := sixth m jobs (App.parse x.owner) x.challenges tick policy
  have posted : script x.actions (finish policy base concrete).log (start.sid+1)
      (advance start.machine start.sent (winner j) d) = some (seventhAction x) := rfl
  have same := sent (q := base) (b := start) (H := concrete) (policy := policy)
    (choose := script x.actions) on win posted width canon
  change (recorded m jobs x tick policy concrete).value =
    some ⟨advance a.machine a.sixth (winner j) d,seventhAction x,
      (start.reply policy concrete).state.tick,6⟩ at same
  rw [adv,exec] at same
  exact same

theorem seventh_frame
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (first : Site js os policy tick 5 s.post f (column s jobs) a.sixth d j)
    {y : Seed} {w : Job} {clk : Nat}
    (second : Site js os policy clk 6 f g t (seventhAction x) y w) :
    f.s.c.actions = x.actions.drop (offset 6) ∧
    (x.actions.drop 17177).take 29 =
      DenseQuerySender.earlierFrame f.s.c.prior 18 (List.ofFn f.s.seed) (seventhAction x) ∧
    input w = ⟨Blake.hashes.chain f.s.seed (seventhAction x),19⟩ ∧
    DenseFoldResidual.Ordered js os 6 w ∧
    (row f t (seventhAction x) clk 6).address policy concrete = DenseCharges.chosen w ∧
    NativeSampler.words (DenseBatch.rawLane y) = raw concrete (DenseCharges.chosen w) ∧
    dec6 (gamma y) = Native.point (raw concrete (DenseCharges.chosen w)) ∧
    f.s.c.reads.take 31 =
      (ConcreteActions.Event.work (Blake.hashes.chain f.s.seed (seventhAction x))
        (low (winner w)) (high (winner w)) 19 1).read ConcreteBlocks.transcript := by
  have pos : f.s.c.actions = x.actions.drop (offset 6) := by
    change f.s.c.actions = x.actions.drop (17148+29)
    have read : DensePriorReadback.Received x u s := reg.verified
    rw [← List.drop_drop,DenseRegisteredPrior.action_cursor read,first.rest.2]
  obtain ⟨_,_,draw⟩ := second.draw
  obtain ⟨_,_,com,_⟩ := draw.replay
  have loc := DenseFoldResidual.chronological reg.plan reg.steps reg.done second.paid.occurrence.1
  obtain ⟨_,_,addr,dg,_⟩ := same_job second.paid t clk policy
  refine ⟨pos,?_,second.paid.cfg,loc,addr,?_,?_,(DenseAfterSix.site_read second).1⟩
  · have h : f.s.c.actions = x.actions.drop 17177 := pos
    rw [← h]
    exact DenseQuerySender.action_words com
  · rw [dg]
    exact (encoding _ _).1
  · rw [dg]
    exact (encoding _ _).2

open Ext (Elem)

variable {z : Elem} {zs as us : List Elem} {ks : List Nat} {last : Fold}

theorem received_words (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (pos : f.s.c.actions = x.actions.drop (offset sid)) :
    fragment x.actions sid = xs := by
  obtain ⟨_,_,com,_⟩ := draw.replay
  have len : (([0,BitVec.ofNat 32 f.s.c.prior,BitVec.ofNat 32 18] : Words) ++
      List.ofFn f.s.seed).length = 11 := by
    rw [List.length_append,List.length_ofFn]
    all_goals rfl
  rw [fragment,← pos]
  change (f.s.c.actions.take (11+18)).drop 11 = xs
  rw [DenseQuerySender.action_words com,DenseQuerySender.earlierFrame,List.drop_left' len]

theorem onward {i : Nat} (run : DenseQuadratic.Run 19 f us (i::ks) last as)
    (step : DenseWhir.foldOne 19 (f,[]) = some (g,[gamma d])) :
    DenseQuadratic.Run 19 g (us ++ [gamma d]) ks last as := by
  simp only [DenseQuadratic.Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
  obtain ⟨⟨next,vs⟩,one,tail⟩ := run
  obtain ⟨_,_,_,_,_,rfl⟩ := DenseQuadratic.step one
  obtain ⟨eq,same⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans (DenseFoldSeries.reset one)))
  rw [eq,(List.cons.inj same).1]
  exact tail

theorem posted_step
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (idx : f.s.history.length = sid)
    (space : 5 ≤ sid) (pos : f.s.c.actions = x.actions.drop (offset sid))
    (one : DenseWhir.foldOne 19 (f,us) = some (g,us ++ [gamma d]))
    (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (tail : DenseQuadratic.Run 19 g (us ++ [gamma d]) ks last as)
    (hist : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix)
    (p : DenseCaller.Policy) (t : Col) (clk : Nat) :
    let a := row f t xs clk sid
    g.s.history.length = sid+1 ∧ g.s.c.actions = x.actions.drop (offset (sid+1)) ∧
    ∃ job : Job, DenseAfterSix.Paid js os sid f xs d job ∧
      DenseFoldResidual.Ordered js os sid job ∧
      DenseHarvest.answer (a.reply p concrete) = some (winner job,d) ∧
      advance a.machine a.sent (winner job) d = aligned g (push t (gamma d)) := by
  have step := DenseFoldSeries.reset one
  obtain ⟨_,lo,hi,rest,nonceEq,dg,added⟩ := DenseNextCommit.fold_trace step draw
  have slot := DenseAfterSix.position (u := u) (f := f) (g := g) (xs := xs)
    (lo := lo) (hi := hi) (ks := ks) (last := last) (as := as)
    (vs := us ++ [gamma d]) idx added tail hist
  obtain ⟨job,paid,l,h⟩ := DenseAfterSix.paid reg draw slot dg
  obtain ⟨adv,_,_,acts⟩ := DenseAfterSix.consumed one draw nonceEq dg
  rw [← l,← h] at adv dg
  have frame := DenseFrameIndex.fold
    (show DenseFrameIndex.Index f.s sid f.s.c.pos f.s.c.prior from ⟨idx,rfl,rfl⟩) step
  have next : offset (sid+1) = offset sid + 29 := by unfold offset; omega
  refine ⟨frame.1,?_,job,paid,DenseFoldResidual.chronological reg.plan reg.steps reg.done
    paid.occurrence.1,(same_job paid t clk p).2.1,?_⟩
  · rw [acts,pos,next,List.drop_drop]
  · have eq := advance_real (aligned f t) xs (winner job) (d := d) dg
    refine eq.trans ?_
    have carry := congrArg (fun y : Fold => Machine.mk y (push t (gamma d))) adv.symm
    exact carry

theorem recovery_at (on : (q concrete).value = some (row f t xs tick sid))
    (win : DenseHarvest.answer ((row f t xs tick sid).reply policy concrete) = some (n,d))
    (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (diff : xs ≠ DenseProposal.packet t f)
    (right : ¬ Wrong (dec6 ∘ push t (gamma d)) g) :
    recovers policy q concrete := by
  obtain ⟨_,value,alt⟩ := DenseFoldSeries.alternative draw t
  rcases alt with same | ⟨_,nz,_⟩
  · exact False.elim (diff same.1)
  refine ⟨_,on,n,d,win,?_,?_⟩
  · rw [polynomial]
    exact nz
  · rw [polynomial,value]
    exact sub_eq_zero.mpr (not_not.mp right)

def active (q : Posting) (f : Fold) (t : Col) (sid : Nat) :=
  ∃ clk, (q concrete).value = some (row f t (f.s.c.tape.take 18) clk sid)

theorem queued {i : Nat}
    (run : DenseQuadratic.Run 19 f us (i::ks) last as)
    (pos : f.s.c.actions = x.actions.drop (offset (b.sid+1)))
    (on : (q concrete).value = some b)
    (win : DenseHarvest.answer (b.reply policy concrete) = some (n,d))
    (next : advance b.machine b.sent n d = aligned f t) :
    active (nextPost policy (script x.actions) q) f t (b.sid+1) := by
  simp only [DenseQuadratic.Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
  obtain ⟨⟨g,vs⟩,one,_⟩ := run
  obtain ⟨_,_,ws,_,draw,_⟩ := DenseQuadratic.step one
  have pred : script x.actions (finish policy q concrete).log (b.sid+1)
      (advance b.machine b.sent n d) = some ws :=
    congrArg some (received_words draw pos)
  have eq := sent on win pred draw.words.2.1 draw.words.2.2
  rw [next,draw.words.1] at eq
  exact ⟨_,eq⟩

theorem continue_wrong (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (p : DenseCaller.Policy) (base : Col)
    (run : DenseQuadratic.Run 19 f us ks last as)
    (hist : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix)
    (idx : f.s.history.length = sid) (lo : 5 ≤ sid)
    (pos : f.s.c.actions = x.actions.drop (offset sid))
    (ready : ks ≠ [] → active q f (us.foldl push base) sid)
    (bad : Wrong (dec6 ∘ us.foldl push base) f) :
    during p (script x.actions) q ks.length concrete ∨ Wrong (dec6 ∘ as.foldl push base) last := by
  induction ks generalizing f us q sid with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj
      (Option.some.inj (show some (f,us) = some (last,as) from run))
    exact .inr bad
  | cons k ks ih =>
    let t := us.foldl push base
    simp only [DenseQuadratic.Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨g,vs⟩,one,tail⟩ := run
    obtain ⟨z,zs,ws,d,draw,rfl⟩ := DenseQuadratic.step one
    obtain ⟨clk,on⟩ := ready (List.cons_ne_nil k ks)
    rw [← draw.words.1] at on
    obtain ⟨idx',pos',job,_,_,win,next⟩ :=
      posted_step reg idx lo pos one draw (ks := ks) (last := last) (as := as) tail hist p t clk
    by_cases wrong : Wrong (dec6 ∘ push t (gamma d)) g
    · let r := nextPost p (script x.actions) q
      have more : ks ≠ [] → active r g (push t (gamma d)) (sid+1) := by
        intro ne
        cases ks with
        | nil => exact False.elim (ne rfl)
        | cons i is =>
          exact queued (x := x) (b := row f t ws clk sid) (us := us ++ [gamma d])
            (i := i) (ks := is) (last := last) (as := as) tail pos' on win next
      have changed : (us ++ [gamma d]).foldl push base = push t (gamma d) := by
        rw [List.foldl_append]
        all_goals rfl
      have further := ih (f := g) (us := us ++ [gamma d]) (q := r) (sid := sid+1)
        tail idx' (by omega) pos' (by rw [changed]; exact more) (by rw [changed]; exact wrong)
      exact further.imp_left (fun h => later h)
    · have diff : ws ≠ DenseProposal.packet t f := by
        rcases (DenseFoldSeries.alternative draw t).2.2 with yes | miss
        · exact False.elim (bad (sub_eq_zero.mp yes.2.2.1))
        · exact miss.1
      exact .inl (now (recovery_at on win draw diff wrong))

theorem site_advance (site : Site js os policy tick sid f g t xs d j) :
    advance (aligned f t) xs (winner j) d = aligned g (push t (gamma d)) := by
  obtain ⟨_,_,draw⟩ := site.draw
  have nonceAt : f.s.c.tape.drop 18 =
      low (winner j) :: high (winner j) :: g.s.c.tape := by
    rw [site.prefixEq,List.drop_left' draw.words.2.1]
  have dg := (DenseAfterSix.site_read site).2
  have eq := advance_real (aligned f t) xs (winner j) (d := d) dg
  have adv := (DenseAfterSix.consumed (us := []) site.step draw nonceAt dg).1
  refine eq.trans ?_
  have carry := congrArg (fun y : Fold => Machine.mk y (push t (gamma d))) adv.symm
  exact carry

def Survives (base : Col) (f : Fold) (u : Fold) :=
  ∃ last as out,
    DenseQuadratic.Run 19 f [] (List.range DenseFive.second.folds) last as ∧
    DenseWhir.update DenseFive.second last as = some out ∧
    (DenseWhir.schedule.drop 2).foldlM DenseWhir.round out = some u ∧
    Wrong (dec6 ∘ as.foldl push base) last

theorem seventh_loss {y : Seed} {w : Job} {clk : Nat}
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (src : DenseAfterSix.Base jobs x s nonce a)
    (first : Site js os policy tick 5 s.post f (column s jobs) a.sixth d j)
    (second : Site js os policy clk 6 f g (push (column s jobs) (gamma d)) (seventhAction x) y w)
    (on : (q concrete).value = some (row f (push (column s jobs) (gamma d))
      (seventhAction x) clk 6))
    (miss : seventhAction x ≠ DenseProposal.packet (push (column s jobs) (gamma d)) f) :
    (¬ Wrong (dec6 ∘ push (push (column s jobs) (gamma d)) (gamma y)) g ∧
      recovers policy q concrete) ∨
    (Wrong (dec6 ∘ push (push (column s jobs) (gamma d)) (gamma y)) g ∧
      (during policy (script x.actions) (nextPost policy (script x.actions) q) 3 concrete ∨
        Survives (column s jobs) s.post u)) := by
  let col := push (column s jobs) (gamma d)
  let b := row f col (seventhAction x) clk 6
  have win := (same_job second.paid col clk policy).2.1
  by_cases wrong : Wrong (dec6 ∘ push col (gamma y)) g
  · refine .inr ⟨wrong,?_⟩
    obtain ⟨last,as,out,run,update,tail,_⟩ := DenseAfterSix.scheduled reg src tick policy
    have full : DenseQuadratic.Run 19 s.post [] [0,1,2,3,4] last as := run
    have rest : DenseQuadratic.Run 19 g [gamma d,gamma y] [2,3,4] last as :=
      onward (onward full first.step) second.step
    have pos : g.s.c.actions = x.actions.drop (offset 7) := by
      have read : DensePriorReadback.Received x u s := reg.verified
      rw [second.rest.2,first.rest.2,← DenseRegisteredPrior.action_cursor read,
        List.drop_drop,List.drop_drop]
      all_goals rfl
    have more : active (nextPost policy (script x.actions) q) g (push col (gamma y)) 7 :=
      queued (x := x) (b := b) (policy := policy) rest pos on win (site_advance second)
    obtain ⟨_,_,chain⟩ := DenseGates.combine (DenseGates.update update) (DenseGates.rounds tail)
    have hist : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix :=
      ⟨_,DenseGates.history chain⟩
    have step := continue_wrong (q := nextPost policy (script x.actions) q) (sid := 7)
      reg policy (column s jobs) rest hist second.nextIndex.1 (by decide) pos
      (fun _ => more) wrong
    exact step.imp_right (fun bad => ⟨last,as,out,run,update,tail,bad⟩)
  · obtain ⟨_,_,draw⟩ := second.draw
    exact .inl ⟨wrong,recovery_at on win draw miss wrong⟩

def Disagrees (x : ActionReadback.Data) (s : Session) (jobs : Masks.Jobs)
    (tick : Nat) (p : DenseCaller.Policy) :=
  ∃ nonce a, DenseAfterSix.Base jobs x s nonce a ∧
    DensePriorReadback.actionBody x = a.sixth ∧
    DenseAfterSix.verdictFor a x.proof tick p = .mismatch 6

theorem registered_seventh (m : Nat)
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop)
    (yes : DensePriorSource.review (jobs 6) x = some true)
    (src : DenseAfterSix.Base jobs x s nonce a)
    (six : DensePriorReadback.actionBody x = a.sixth)
    (t : Nat) (p : DenseCaller.Policy) :
    let q := recorded m jobs x t p
    ∃ (f g : Fold) (c : Col) (clk : Nat) (w : Job) (y : Seed),
      let b := row f c (seventhAction x) clk 6
      (q concrete).value = some b ∧
      DenseAfterSix.seventhTape x a = seventhAction x ∧
      Site js os p clk 6 f g c (seventhAction x) y w ∧
      DenseFoldResidual.Ordered js os 6 w ∧
      (x.actions.drop 17177).take 29 =
        DenseQuerySender.earlierFrame f.s.c.prior 18 (List.ofFn f.s.seed) (seventhAction x) ∧
      b.work = input w ∧ b.address p concrete = DenseCharges.chosen w ∧
      dec6 (gamma y) = Native.point (raw concrete (DenseCharges.chosen w)) ∧
      ((DenseFoldResidual.Good (DenseFoldResidual.foldSite f c (seventhAction x)) ∧
          b.diff = 0 ∧ ¬ b.clears p concrete) ∨
       (¬ DenseFoldResidual.Good (DenseFoldResidual.foldSite f c (seventhAction x)) ∧
          DenseAfterSix.Discrepancy c f g (seventhAction x) y ∧
          DenseAfterSix.verdictFor a x.proof t p = .mismatch 6 ∧
          (during p (script x.actions) q 4 concrete ∨ Survives (column s jobs) s.post u))) := by
  intro q
  obtain ⟨f,d,j,g,y,w,first,echo,_,_,tape,second,comparison⟩ :=
    DenseAfterSix.seventh reg src t p six
  let col := push (column s jobs) (gamma d)
  let clk := (DenseAfterSix.launch p t 5 a.machine).state.tick
  let b := row f col (seventhAction x) clk 6
  obtain ⟨_,_,draw⟩ := second.draw
  have atB : (q concrete).value = some b :=
    posted_six m reg yes src first echo draw.words.2.1 draw.words.2.2
  obtain ⟨_,frame,_,ordered,addr,_,decode,_⟩ := seventh_frame (a := a) reg first second
  refine ⟨f,g,col,clk,w,y,atB,tape,second,ordered,frame,
    (same_job second.paid col clk p).1,addr,decode,?_⟩
  rcases comparison with ⟨_,mismatch,disc⟩ | ⟨_,same⟩
  · refine .inr ⟨disc.1,disc,mismatch,?_⟩
    rcases seventh_loss reg src first second atB disc.1 with ⟨_,here⟩ | ⟨_,tail⟩
    · exact .inl (now here)
    · exact tail.imp_left (fun e => later e)
  · have zero : b.diff = 0 := (polynomial f col (seventhAction x) clk 6).trans same.zero.1
    exact .inl ⟨same.packetEq,zero,fun ⟨_,_,_,ne,_⟩ => ne zero⟩

def Resolved (m : Nat) (jobs : Masks.Jobs) (x : ActionReadback.Data)
    (s : Session) (u : Fold) (t : Nat) (p : DenseCaller.Policy) :=
  (∃ nonce a, DenseAfterSix.Base jobs x s nonce a ∧
      DensePriorReadback.actionBody x ≠ a.sixth) ∨
  (∃ nonce a, DenseAfterSix.Base jobs x s nonce a ∧
      DensePriorReadback.actionBody x = a.sixth ∧ DenseAfterSix.seventhTape x a = seventhAction x ∧
      ∃ c, (recorded m jobs x t p concrete).value = some c ∧ c.diff = 0) ∨
  (Disagrees x s jobs t p ∧
    (during p (script x.actions) (recorded m jobs x t p) 4 concrete ∨
      Survives (column s jobs) s.post u))

theorem submission (m : Nat) (jobs : Masks.Jobs) (t : Nat) (p : DenseCaller.Policy)
    (reg : DenseRegisteredPrior.Checked (capture x bs) u s js os stop) :
    DensePriorSource.review (jobs 6) x = some false ∨
    (DensePriorSource.review (jobs 6) x = some true ∧ Resolved m jobs x s u t p) := by
  have priorEq := DensePriorSource.files (jobs := jobs) (x := x) (bs := bs) reg t p
  cases status : DensePriorSource.review (jobs 6) x with
  | none => rw [status] at priorEq; contradiction
  | some ok =>
    cases ok with
    | false => exact .inl rfl
    | true =>
      obtain ⟨n,a,src⟩ := DenseAfterSix.base (jobs := jobs) reg status t p
      refine .inr ⟨rfl,?_⟩
      by_cases six : DensePriorReadback.actionBody x = a.sixth
      · obtain ⟨_,_,_,_,_,_,on,tape,_,_,_,_,_,_,cases'⟩ :=
          registered_seventh m reg status src six t p
        rcases cases' with ⟨_,zero,_⟩ | ⟨_,_,bad,rest⟩
        · exact .inr (.inl ⟨n,a,src,six,tape,_,on,zero⟩)
        · exact .inr (.inr ⟨⟨n,a,src,six,bad⟩,rest⟩)
      · exact .inl ⟨n,a,src,six⟩

structure Source where
  jobs : Masks.Jobs
  base : View
  extra : Words
  tick : Nat

structure Program (m : Nat) where
  earlier : DenseVisit.Policy m
  steps : Nat
  start : Reads → Option Source
  policy : DenseCaller.Policy
  choose : Sender

def beginAt (m : Nat) (p : DenseCaller.Policy) (choose : Sender) : Option Source → Posting
  | none => DenseJournal.fixed none
  | some r =>
    if r.base.tops.length = 8 ∧ r.base.tops.length + r.extra.length + 128 ≤ m+10 ∧
        192 ≤ m+10 then
      seventh m r.jobs r.base r.extra r.tick p choose
    else DenseJournal.fixed none

def Program.run (a : Program m) : Posting := fun H =>
  let es := DenseVisit.history a.earlier H a.steps
  let y := beginAt m a.policy a.choose (a.start es) H
  ⟨y.value,es ++ y.log⟩

theorem begin_checked (m : Nat) (p : DenseCaller.Policy) (choose : Sender) (o : Option Source) :
    Checked m (beginAt m p choose o) := by
  cases o with
  | none => exact DenseJournal.constant ..
  | some r =>
    rw [beginAt]
    split
    · rename_i h
      exact next_checked (sixth_checked r.jobs h.1 h.2.1 h.2.2 r.tick p) p choose
    · exact DenseJournal.constant ..

theorem program_checked (a : Program m) : Checked m a.run := by
  have ok := DenseVisit.checked a.earlier a.steps
  let q : Call (Option Source) := fun H =>
    let es := DenseVisit.history a.earlier H a.steps
    ⟨a.start es,es⟩
  have h : Checked m q := by
    refine ⟨ok.fits,?_,ok.bound⟩
    intro H G fit
    have eq : DenseVisit.history a.earlier H a.steps = DenseVisit.history a.earlier G a.steps :=
      congrArg DenseJournal.Entry.log (ok.replay H G fit)
    simp only [q,eq]
  exact DenseJournal.compose (p := q) (q := beginAt m a.policy a.choose) h
    (begin_checked m a.policy a.choose)

theorem no_source (a : Program m) (H : Oracle)
    (no : a.start (DenseVisit.history a.earlier H a.steps) = none) :
    a.run H = ⟨none,DenseVisit.history a.earlier H a.steps⟩ := by
  simp only [Program.run,no,beginAt,DenseJournal.fixed,List.append_nil]

def Program.atFold (a : Program m) (i : Nat) := route a.policy a.choose i a.run

theorem at_checked (a : Program m) (i : Nat) : Checked m (a.atFold i) :=
  route_checked (program_checked a) a.policy a.choose i

theorem population (a : Program m) (i : Nat) :
    let q := finish a.policy (a.atFold i)
    (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (finish_checked (at_checked a i) a.policy)

def Program.first (a : Program m) (count : Nat) (H : Oracle) :=
  ∃ i < count, fresh a.policy (a.atFold i) H

def Program.repeated (a : Program m) (count : Nat) (H : Oracle) :=
  ∃ i < count, old a.policy (a.atFold i) H

theorem all_tables (a : Program m) (count : Nat) :
    (univ.filter fun f : Blocks.Table m => a.first count (oracle f)).card * 2^192 ≤
      count * 1458 * Fintype.card (Blocks.Table m) := by
  apply le_trans _ (pool_price (program_checked a) a.policy a.choose count)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro f hf
  obtain ⟨mem,i,lt,hit⟩ := mem_filter.mp hf
  exact mem_biUnion.mpr ⟨i,mem_range.mpr lt,mem_filter.mpr ⟨mem,hit⟩⟩

theorem early (a : Program m) (H : Oracle) (off : (a.run H).value = none) (count : Nat) :
    ¬ a.first count H ∧ ¬ a.repeated count H := by
  have empty (r : Posting) (no : (r H).value = none) (i : Nat) :
      (route a.policy a.choose i r H).value = none := by
    induction i generalizing r with
    | zero => exact no
    | succ i ih =>
      rw [route]
      exact ih _ (by rw [no_launch no])
  have no : ∀ i, (a.atFold i H).value = none := empty a.run off
  constructor <;> rintro ⟨i,_,b,eq,_⟩ <;> rw [no i] at eq <;> contradiction

structure Label where
  sid : Nat
  seed : Seed
  message : Words
  expected : Words
  request : Words

def label (p : DenseCaller.Policy) (b : Post) (H : Oracle) : Label :=
  ⟨b.sid,b.machine.state.s.seed,b.sent,b.machine.words,b.address p H⟩

def before (p : DenseCaller.Policy) (q : Posting) (H : Oracle) :=
  (q H).value.map fun b => label p b H

theorem before_answer (ok : Checked m q) (p : DenseCaller.Policy)
    (fit : Fits G (cut p q H).log) : before p q H = before p q G := by
  cases h : (q H).value with
  | none =>
    rw [(absent h p).1] at fit
    rw [before,before,← ok.replay H G fit,h]
    rfl
  | some b =>
    obtain ⟨on,addr,_⟩ := causal ok p h fit
    simp only [before,h,on,Option.map_some,label,addr]

def replyFields (H : Oracle) (l : Label) : Word × List Nat :=
  (H l.request 0,raw H l.request)

theorem same_reply (ok : Checked m q) (p : DenseCaller.Policy)
    (fit : Fits G (finish p q H).log) {l : Label} (eq : before p q H = some l) :
    before p q G = some l ∧ replyFields G l = replyFields H l := by
  obtain ⟨b,on,found⟩ := Option.map_eq_some_iff.mp eq
  subst l
  rw [(reached on p).2.2.2.2.2] at fit
  obtain ⟨prefixFit,answerFit⟩ := (DenseDriver.appended ..).mp fit
  have val : G (b.address p H) = H (b.address p H) := answerFit _ List.mem_cons_self
  refine ⟨(before_answer ok p prefixFit).symm.trans eq,?_⟩
  simp only [replyFields,label,raw,val]

def Label.test (l : Label) (H : Oracle) :=
  let D := DenseQuadratic.proposed l.message - DenseQuadratic.proposed l.expected
  HashRead.passes (replyFields H l).1 19 = true ∧ D ≠ 0 ∧
    D.eval (Native.point (replyFields H l).2) = 0

theorem test_iff (p : DenseCaller.Policy) (b : Post) (H : Oracle) :
    b.clears p H ↔ (label p b H).test H := by
  change b.clears p H ↔ HashRead.passes (H (b.address p H) 0) 19 = true ∧
    b.diff ≠ 0 ∧ b.diff.eval (Native.point (raw H (b.address p H))) = 0
  constructor
  · rintro ⟨i,y,win,nz,zero⟩
    obtain ⟨pos,same,pass⟩ := winner_at (cfg := b.work) (tick := b.tick) (sid := b.sid)
      (policy := p) (H := H) rfl win
    rw [Post.address,pos]
    rw [same,(encoding H (key b.work i)).2] at zero
    exact ⟨pass,nz,zero⟩
  · rintro ⟨pass,nz,zero⟩
    obtain ⟨i,_,_,_,_,_,stop | win⟩ := terminal H b.work rfl b.tick b.sid p
    · have no : HashRead.passes (H (b.address p H) 0) 19 = false := stop.1
      rw [no] at pass
      contradiction
    · refine ⟨i,digest H (b.address p H),win.2.1,nz,?_⟩
      rw [(encoding H (b.address p H)).2]
      exact zero

theorem recover_iff (p : DenseCaller.Policy) (q : Posting) (H : Oracle) :
    recovers p q H ↔ ∃ l, before p q H = some l ∧ l.test H := by
  constructor
  · rintro ⟨b,on,ev⟩
    exact ⟨label p b H,by rw [before,on,Option.map_some],(test_iff p b H).mp ev⟩
  · rintro ⟨l,eq,ev⟩
    obtain ⟨b,on,found⟩ := Option.map_eq_some_iff.mp eq
    subst l
    exact ⟨b,on,(test_iff p b H).mpr ev⟩

structure Attempt where
  files : Option ActionReadback.Raw
  parts : List ActionReadback.Bytes
  jobs : Masks.Jobs
  tick : Nat
  policy : DenseCaller.Policy

def Read (z : Attempt) (x : ActionReadback.Data) (y : ActionReadback.Result) :=
  ∃ r, z.files = some r ∧ ActionReadback.check r z.parts = some y ∧
    ActionReadback.unpack r = some x

theorem registered {z : Attempt} {y : ActionReadback.Result}
    (read : Read z x y) :
    ∃ s os, DenseRegisteredPrior.Checked (capture x z.parts.flatten)
      y.plan.fold s y.plan.jobs os y.last.worker := by
  obtain ⟨r,_,ok,raw⟩ := read
  obtain ⟨v,_,os,e,obs⟩ := ActionReadback.sound ok
  have eq : v = x := Option.some.inj ((ActionReadback.unpack_iff.mpr e).symm.trans raw)
  subst v
  obtain ⟨s,h⟩ := DenseRegisteredPrior.inspect (DensePriorReadback.inspected obs)
  exact ⟨s,os,h⟩

theorem intake (m : Nat) (z : Attempt) :
    z.files = none ∨
    (∃ r, z.files = some r ∧ ActionReadback.check r z.parts = none) ∨
    ∃ x y, Read z x y ∧
      (DensePriorSource.review (z.jobs 6) x = some false ∨
        (DensePriorSource.review (z.jobs 6) x = some true ∧
          ∃ s os, DenseRegisteredPrior.Checked (capture x z.parts.flatten)
              y.plan.fold s y.plan.jobs os y.last.worker ∧
            Resolved m z.jobs x s y.plan.fold z.tick z.policy)) := by
  cases files : z.files with
  | none => exact .inl rfl
  | some r =>
    refine .inr ?_
    cases ok : ActionReadback.check r z.parts with
    | none => exact .inl ⟨r,rfl,ok⟩
    | some y =>
      obtain ⟨v,_,_,e,_⟩ := ActionReadback.sound ok
      have read : Read z v y := ⟨r,files,ok,ActionReadback.unpack_iff.mpr e⟩
      obtain ⟨s,os,reg⟩ := registered read
      refine .inr ⟨v,y,read,?_⟩
      rcases submission m z.jobs z.tick z.policy reg with no | ⟨yes,rest⟩
      · exact .inl no
      · exact .inr ⟨yes,s,os,reg,rest⟩

def header (m : Nat) (z : Attempt) (x : ActionReadback.Data) :=
  let y := DenseNextCommit.paired m z.jobs (DensePriorReadback.contest z.tick z.policy)
    (App.parse x.owner) x.challenges concrete
  (initial (z.jobs 6) y.value.1 y.value.2).map Machine.words

def Attempt.posting (z : Attempt) (m : Nat) (x : ActionReadback.Data) :=
  recorded m z.jobs x z.tick z.policy

def Disputed (m : Nat) (z : Attempt) :=
  ∃ x y, Read z x y ∧ DensePriorSource.review (z.jobs 6) x = some true ∧
    header m z x = some (DensePriorReadback.actionBody x) ∧
    (z.posting m x concrete).value.map (fun b => b.machine.words) ≠ some (seventhAction x)

def Remaining (_m : Nat) (z : Attempt) :=
  ∃ x y s os, Read z x y ∧
    DenseRegisteredPrior.Checked (capture x z.parts.flatten) y.plan.fold s y.plan.jobs os
      y.last.worker ∧
    Disagrees x s z.jobs z.tick z.policy ∧ Survives (column s z.jobs) s.post y.plan.fold

theorem reader_loss {z : Attempt} (h : Disputed m z) :
    Remaining m z ∨ ∃ x y, Read z x y ∧
      during z.policy (script x.actions) (z.posting m x) 4 concrete := by
  obtain ⟨v,y,read,yes,sentEq,miss⟩ := h
  obtain ⟨s,os,reg⟩ := registered read
  obtain ⟨n,a,src⟩ := DenseAfterSix.base (jobs := z.jobs) reg yes z.tick z.policy
  have emitted := initial_registered m (jobs := z.jobs) reg yes z.tick z.policy
  rw [← src.machine] at emitted
  have eq : header m z v = some a.machine.words := by
    dsimp only [header]
    rw [emitted,Option.map_some]
  have six := (Option.some.inj (sentEq.symm.trans eq)).trans src.sent.symm
  obtain ⟨f,_,c,_,_,_,on,_,_,_,_,_,_,_,alt⟩ :=
    registered_seventh m reg yes src six z.tick z.policy
  rcases alt with ⟨good,_,_⟩ | ⟨_,_,bad,rest⟩
  · exfalso
    apply miss
    unfold Attempt.posting
    rw [on,Option.map_some]
    change some (aligned f c).words = some (seventhAction v)
    rw [DenseAfterSix.aligned_words]
    exact congrArg some (show seventhAction v = DenseProposal.packet c f from good).symm
  · rcases rest with hit | survive
    · exact .inr ⟨v,y,read,hit⟩
    · exact .inl ⟨v,y,s,os,read,reg,⟨n,a,src,six,bad⟩,survive⟩

def Missing (a : Program m) (H : Oracle) :=
  a.start (DenseVisit.history a.earlier H a.steps) = none

def Gap (a : Program m) (z : Attempt) (H : Oracle) :=
  ∃ x y, Read z x y ∧ ∃ i < 4, ∃ l,
    before z.policy (route z.policy (script x.actions) i (z.posting m x)) concrete = some l ∧
    l.test concrete ∧
    (before a.policy (a.atFold i) H = none ∨
      ∃ k, before a.policy (a.atFold i) H = some k ∧
        (k ≠ l ∨ (k = l ∧ replyFields H l ≠ replyFields concrete l)))

def Unpriced (a : Program m) (z : Attempt) (H : Oracle) :=
  Missing a H ∨ Remaining m z ∨ Gap a z H ∨ a.repeated 4 H

theorem inclusion (a : Program m) (z : Attempt) (H : Oracle) (h : Disputed m z) :
    Unpriced a z H ∨ a.first 4 H := by
  by_cases miss : Missing a H
  · exact .inl (.inl miss)
  rcases reader_loss h with rest | ⟨v,y,read,i,lt,hit⟩
  · exact .inl (.inr (.inl rest))
  obtain ⟨l,eq,test⟩ := (recover_iff ..).mp hit
  have gap : Gap a z H → Unpriced a z H := fun e => .inr (.inr (.inl e))
  cases found : before a.policy (a.atFold i) H with
  | none => exact .inl (gap ⟨v,y,read,i,lt,l,eq,test,.inl found⟩)
  | some k =>
    by_cases same : k = l
    · subst k
      by_cases fields : replyFields H l = replyFields concrete l
      · have ok : l.test H := by
          unfold Label.test
          rw [fields]
          exact test
        have ev := (recover_iff a.policy (a.atFold i) H).mpr ⟨l,found,ok⟩
        rcases (split_visit a.policy (a.atFold i) H).1.mp ev with newHit | repeatHit
        · exact .inr ⟨i,lt,newHit⟩
        · exact .inl (.inr (.inr (.inr ⟨i,lt,repeatHit⟩)))
      · exact .inl (gap ⟨v,y,read,i,lt,l,eq,test,.inr ⟨l,found,.inr ⟨rfl,fields⟩⟩⟩)
    · exact .inl (gap ⟨v,y,read,i,lt,l,eq,test,.inr ⟨k,found,.inl same⟩⟩)

open DenseFirstJoint (Population sample chance)
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

theorem transfer (a : Program m) (count : Nat) (P : Population m → Prop)
    (cover : ∀ x, P x → a.first count (oracle (sample x))) :
    chance P ≤ (((count * 1458 * 2^64 : Nat) : ℚ) + 2) / 2^256 := by
  have h := Nat.mul_le_mul_right (2^64) (all_tables a count)
  rw [Nat.mul_assoc _ (2^192) (2^64),← pow_add,
    Nat.mul_right_comm (count * 1458) (Fintype.card (Blocks.Table m)) (2^64)] at h
  refine DenseFirstJoint.transfer
    (univ.filter fun f : Blocks.Table m => a.first count (oracle f)) P ?_ _ h
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,cover x hx⟩

theorem single (a : Program m) :
    chance (fun x : Population m => a.first 1 (oracle (sample x))) ≤ 191102977 / 2^209 := by
  refine (transfer a 1 (fun x => a.first 1 (oracle (sample x))) (fun _ h => h)).trans ?_
  norm_num

abbrev Selection (m : Nat) := Population m → Attempt

def disputed (select : Selection m) (x : Population m) := Disputed m (select x)

def residual (a : Program m) (select : Selection m) (x : Population m) :=
  disputed select x ∧ Unpriced a (select x) (oracle (sample x))

def covered (a : Program m) (select : Selection m) (x : Population m) :=
  disputed select x ∧ ¬ Unpriced a (select x) (oracle (sample x))

theorem split_ledger (a : Program m) (select : Selection m) :
    chance (disputed select) = chance (residual a select) + chance (covered a select) := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [← add_div,← sum_add_distrib]
  refine congrArg (fun r : ℚ => r / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  by_cases bad : disputed select x <;>
    by_cases rest : Unpriced a (select x) (oracle (sample x)) <;>
      simp [residual,covered,bad,rest]

theorem paid (a : Program m) (select : Selection m) :
    chance (covered a select) ≤ (((4 * 1458 * 2^64 : Nat) : ℚ) + 2) / 2^256 := by
  apply transfer a 4
  intro x hit
  exact (inclusion a (select x) (oracle (sample x)) hit.1).resolve_left hit.2

theorem ledger (a : Program m) (select : Selection m) :
    chance (disputed select) ≤ chance (residual a select) + 764411905 / 2^209 := by
  rw [split_ledger a select]
  exact add_le_add_right ((paid a select).trans (by norm_num :
    (((4 * 1458 * 2^64 : Nat) : ℚ) + 2) / 2^256 ≤ 764411905 / 2^209)) _

def window (p : DenseCaller.Policy) (q : Posting) (b : Post) (H G : Oracle) :=
  Fits G (cut p q H).log ∧ replyFields G (label p b H) = replyFields H (label p b H)

theorem window_hit (ok : Checked m q) (on : (q H).value = some b)
    (hit : b.clears policy H) (w : window policy q b H G) :
    q G = q H ∧ b.address policy G = b.address policy H ∧ b.clears policy G := by
  obtain ⟨fit,fields⟩ := w
  obtain ⟨_,addr,_⟩ := causal ok policy on fit
  rw [(reached on policy).2.1] at fit
  have same := ok.replay H G ((DenseDriver.appended ..).mp fit).1
  refine ⟨same.symm,addr,(test_iff policy b G).mpr ?_⟩
  have labelEq : label policy b G = label policy b H := by rw [label,label,addr]
  rw [labelEq]
  unfold Label.test
  rw [fields]
  exact (test_iff policy b H).mp hit

def slices (m : Nat) (p : DenseCaller.Policy) (q : Posting) (b : Post) (H : Oracle) :=
  univ.filter fun f : Blocks.Table m => window p q b H (oracle f)

theorem observation (ok : Checked m q) (on : (q H).value = some b)
    (hit : b.clears policy H) :
    (prior (q H).log (b.address policy H) ∧
      ∀ G, window policy q b H G → old policy q G) ∨
    (¬ prior (q H).log (b.address policy H) ∧
      (slices m policy q b H).card * 2^192 ≤
        b.roots.card * (DenseJournal.tables m (cut policy q) H).card) := by
  by_cases oldKey : prior (q H).log (b.address policy H)
  · refine .inl ⟨oldKey,?_⟩
    intro G w
    obtain ⟨same,addr,ev⟩ := window_hit ok on hit w
    exact ⟨b,by rw [same,on],by rw [same,addr]; exact oldKey,ev⟩
  · refine .inr ⟨oldKey,?_⟩
    have small : slices m policy q b H ⊆
        (DenseJournal.tables m (cut policy q) H).filter (fun f => fresh policy q (oracle f)) := by
      intro f hf
      have w := (mem_filter.mp hf).2
      have eq := (cut_checked ok policy).replay H (oracle f) w.1
      obtain ⟨same,addr,ev⟩ := window_hit ok on hit w
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.symm⟩,
        b,by rw [same,on],by rw [same,addr]; exact oldKey,ev⟩
    have bound := prefix_price ok policy H
    dsimp only at bound
    rw [cost_target on policy oldKey] at bound
    exact (Nat.mul_le_mul_right _ (card_le_card small)).trans bound

theorem reader_price {z : Attempt} (space : 192 ≤ m+10) (h : Disputed m z) :
    Remaining m z ∨ ∃ x y, Read z x y ∧ ∃ i < 4,
      let q := route z.policy (script x.actions) i (z.posting m x)
      ∃ b, (q concrete).value = some b ∧ b.clears z.policy concrete ∧
        (old z.policy q concrete ∨
          (fresh z.policy q concrete ∧
            (slices m z.policy q b concrete).card * 2^192 ≤
              1458 * (DenseJournal.tables m (cut z.policy q) concrete).card)) := by
  rcases reader_loss h with rest | ⟨v,y,read,i,lt,b,on,hit⟩
  · exact .inl rest
  obtain ⟨_,_,reg⟩ := registered read
  have ok := route_checked (recorded_checked (x := v) reg space z.jobs z.tick z.policy)
    z.policy (script v.actions) i
  refine .inr ⟨v,y,read,i,lt,b,on,hit,?_⟩
  rcases observation ok on hit with ⟨prev,_⟩ | ⟨free,bound⟩
  · exact .inl ⟨b,on,prev,hit⟩
  · exact .inr ⟨⟨b,on,free,hit⟩,bound.trans (Nat.mul_le_mul_right _ (cap b))⟩

#print axioms freeze_prefix
#print axioms stable
#print axioms worker_checked
#print axioms pause_checked
#print axioms probes
#print axioms boundary
#print axioms terminal
#print axioms winner_at
#print axioms encoding
#print axioms size
#print axioms hidden
#print axioms raw_iff
#print axioms same_fiber
#print axioms cell_mass
#print axioms multiple
#print axioms degree
#print axioms cap
#print axioms address_size
#print axioms tested
#print axioms cut_checked
#print axioms finish_checked
#print axioms absent
#print axioms reached
#print axioms exact_fee
#print axioms causal
#print axioms split_visit
#print axioms reused
#print axioms cost_target
#print axioms prefix_price
#print axioms weighted
#print axioms price
#print axioms port_checked
#print axioms sixth_checked
#print axioms port_source
#print axioms initial_registered
#print axioms sixth_registered
#print axioms advance_real
#print axioms next_checked
#print axioms next_value
#print axioms no_launch
#print axioms rejected
#print axioms sent
#print axioms route_checked
#print axioms pool_price
#print axioms later
#print axioms now
#print axioms recorded_checked
#print axioms polynomial
#print axioms same_job
#print axioms posted_six
#print axioms seventh_frame
#print axioms received_words
#print axioms onward
#print axioms posted_step
#print axioms recovery_at
#print axioms queued
#print axioms continue_wrong
#print axioms site_advance
#print axioms seventh_loss
#print axioms registered_seventh
#print axioms submission
#print axioms begin_checked
#print axioms program_checked
#print axioms no_source
#print axioms at_checked
#print axioms population
#print axioms all_tables
#print axioms early
#print axioms before_answer
#print axioms same_reply
#print axioms test_iff
#print axioms recover_iff
#print axioms registered
#print axioms intake
#print axioms reader_loss
#print axioms inclusion
#print axioms transfer
#print axioms single
#print axioms split_ledger
#print axioms paid
#print axioms ledger
#print axioms window_hit
#print axioms observation
#print axioms reader_price

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWhirSeventh
