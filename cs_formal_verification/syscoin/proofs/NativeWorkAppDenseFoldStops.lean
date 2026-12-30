import NativeWorkAppDenseFoldPopulation
import NativeWorkCompressionStops
import NativeWorkFirstAdmission
import NativeWorkFirstCoverage
import NativeWorkAppDenseFoldCapture
import NativeWorkAppDenseReceived
import NativeWorkAppDenseVisitReceipt
import NativeWorkActionReadback
import NativeWorkAppDenseWhir
import NativeWorkCompressionOrder
import NativeWorkMerkleReadback

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 260000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldStops

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf words_bytes)
open Blocks.Concrete
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open CPU.Bridge.Sequence
open DenseWhir (Fold Round)
open DenseFirstPopulation (Receipt)
open ActionReadback (Data Raw)
open CompressionOrder (Move)
open CompressionStops (Halt Source Verdict)

attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.begin?
  DenseWhir.schedule Blake.hashes Statement.hash DenseGkr.incoming
  CompressionStops.headMoves DenseDispatch.concrete DenseWorkers.inputs DenseWorkers.advance

structure Input where
  view : App.View
  external : Words
  proof : Words
  requests : Words
  reads : Words
  actions : Words
  deriving DecidableEq

def input (v : App.View) (x : Data) : Input :=
  ⟨v,x.challenges,x.proof,x.requests,x.reads,x.actions⟩

def issued (r : Receipt) : Input :=
  ⟨r.view,r.external,r.words,r.calls,r.reads,r.actions⟩

def Input.run (i : Input) :=
  DenseWhir.replay i.view i.external ((i.proof.drop 138).take 192)
    i.proof i.requests i.reads i.actions

variable {x : Data} {v : App.View} {ms : List Move} {d : Halt}
variable {s : Source} {r : Receipt} {f : Fold}
variable {p : CompressionStops.Run Fold}

theorem sixth {e ref tape calls reads actions : Words} {g : DenseGkr.State}
    (h : DenseWhir.front v e ref tape calls reads actions = some g) :
    (tape.drop 138).take 192 = ref := by
  have pre := DenseWhir.from_prefix h
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at pre
  obtain ⟨_,entry,_⟩ := pre
  obtain ⟨_,_,_,_,_,six,_⟩ := DenseGkr.checked_front entry
  exact six

theorem issued_run (r : Receipt) : (issued r).run = some r.fold := by
  change DenseWhir.replay r.view r.external ((r.words.drop 138).take 192)
    r.words r.calls r.reads r.actions = some r.fold
  rw [sixth r.verified.front]
  exact DenseReceived.replay r.verified

theorem receipt_iff (i : Input) (u : Fold) :
    i.run = some u ↔ ∃ t : Receipt, issued t = i ∧ t.fold = u := by
  constructor
  · intro ok
    obtain ⟨a,h⟩ := DenseReceived.extract (show DenseWhir.replay i.view i.external
      ((i.proof.drop 138).take 192) i.proof i.requests i.reads i.actions = some u from ok)
    exact ⟨⟨i.view,i.external,(i.proof.drop 138).take 192,i.proof,i.requests,i.reads,i.actions,u,a,h⟩,rfl,rfl⟩
  · rintro ⟨t,rfl,rfl⟩
    exact issued_run t

theorem executed (go : CompressionStops.execute x v = some p) :
    (x.proof.drop 138).take 192 = ActionReadback.reference x ∧
    (input v x).run = p.value := by
  have start := go
  simp only [CompressionStops.execute,Bind.bind,Option.bind_eq_some_iff] at start
  obtain ⟨_,front,_⟩ := start
  have eq := sixth front
  refine ⟨eq,?_⟩
  change DenseWhir.replay v x.challenges ((x.proof.drop 138).take 192)
    x.proof x.requests x.reads x.actions = p.value
  rw [eq,← CompressionStops.execute_value,go,Option.bind_some]

theorem owner_view (own : CompressionStops.owner x = some v) :
    App.decode x.owner = some v := by
  simp only [CompressionStops.owner,Bind.bind,Option.bind_eq_some_iff,pure] at own
  obtain ⟨_,dec,_,_,_,_,eq⟩ := own
  cases eq
  exact dec

def recover : Source → Option Input
  | none => none
  | some raw => do
    let a ← ActionReadback.unpack raw
    let view ← App.decode a.owner
    return input view a

theorem recover_words (dec : App.decode x.owner = some v) :
    recover (some (x.map bytesOf)) = some (input v x) := by
  have pack : ActionReadback.unpack (x.map bytesOf) = some x :=
    ActionReadback.unpack_iff.mpr rfl
  simp only [recover,pack,dec,Bind.bind,Option.bind_some,pure]

theorem rejected_files (h : CompressionStops.inspect s = .rejected v ms d) :
    ∃ a : Data, s = some (a.map bytesOf) ∧ CompressionStops.read a = .rejected v ms d ∧
      recover s = some (input v a) ∧ (input v a).run = none ∧
      d.site.known = true ∧ CompressionStops.Cut v a ms d ∧
      CompressionStops.knownRows s = some (CompressionStops.rows a v ms d) := by
  cases s with
  | none => rw [CompressionStops.inspect] at h; contradiction
  | some raw =>
    cases packed : ActionReadback.unpack raw with
    | none => rw [CompressionStops.inspect,packed] at h; contradiction
    | some a =>
      have bytes := ActionReadback.unpack_iff.mp packed
      subst raw
      obtain ⟨read,rows⟩ := CompressionStops.word_input a
      rw [read] at h
      obtain ⟨own,go,known,cut,_⟩ := CompressionStops.rejection h
      rw [h] at rows
      exact ⟨a,rfl,h,recover_words (owner_view own),(executed go).2,known,cut,rows⟩

theorem no_receipt (h : CompressionStops.inspect s = .rejected v ms d)
    (same : recover s = some (issued r)) : False := by
  obtain ⟨_,_,_,got,no,_⟩ := rejected_files h
  rw [← Option.some.inj (same.symm.trans got),issued_run] at no
  contradiction

theorem raw_exclusion {raw : Raw}
    (h : CompressionStops.inspect (some raw) = .rejected v ms d)
    (owner : raw.owner = bytesOf (App.image r.view))
    (view : App.parse (App.image r.view) = r.view)
    (extra : raw.challenges = bytesOf r.external) (proof : raw.proof = bytesOf r.words)
    (calls : raw.requests = bytesOf r.calls) (reads : raw.reads = bytesOf r.reads)
    (actions : raw.actions = bytesOf r.actions) : False := by
  obtain ⟨a,eq,fail,got,_⟩ := rejected_files h
  cases Option.some.inj eq
  have inj : ∀ {u w : Words}, bytesOf u = bytesOf w → u = w := by
    intro u w same
    have e := congrArg wordsOf same
    rw [words_bytes,words_bytes] at e
    exact Option.some.inj e
  have dec := owner_view (CompressionStops.rejection fail).1
  have parse := (App.canonical_owner dec).2.2.2.2
  have ev : v = r.view := by rw [← parse,inj owner,view]
  apply no_receipt (r := r) h
  rw [got]

  unfold input issued
  rw [ev,inj extra,inj proof,inj calls,inj reads,inj actions]

theorem offered_exclusion {o : DenseVisitLabels.Offer} {jobs : Masks.Jobs}
    (h : CompressionStops.read x = .rejected v ms d)
    (file : DenseFoldCapture.OfferInput o jobs x)
    (join : DenseVisitReceipt.Matches o jobs r.view r.external r.words)
    (tail : r.words.drop 9454 = x.proof.drop 9454) (calls : r.calls = x.requests)
    (reads : r.reads = x.reads) (actions : r.actions = x.actions) : False := by
  obtain ⟨_,decoded,extra,cut⟩ := file
  obtain ⟨_,rv,re,rc⟩ := join
  have dec := owner_view (CompressionStops.rejection h).1
  have ev := rv.symm.trans (Option.some.inj (decoded.symm.trans dec))
  have tape : r.words = x.proof := calc
    r.words = r.words.take 9454 ++ r.words.drop 9454 := (List.take_append_drop ..).symm
    _ = x.proof.take 9454 ++ x.proof.drop 9454 := by rw [rc.symm.trans cut,tail]
    _ = x.proof := List.take_append_drop ..
  apply no_receipt (r := r) ((CompressionStops.word_input x).1.trans h)
  rw [recover_words dec]
  unfold issued input
  rw [ev,re.symm.trans extra,tape,calls,reads,actions]

def lastChecks (x : Data) (f : Fold) : Bool :=
  DenseWhir.finished f.s && DenseWhir.matchEvents f.s (bytesOf x.starts) (bytesOf x.events)

def result (x : Data) : Verdict → Bool
  | .complete _ => true
  | .unresolved _ q _ =>
    match q.out with
    | .ok u => lastChecks x u
    | .error _ => false
  | _ => false

def decideFile : Source → Option Bool
  | none => none
  | some raw => do
    let a ← ActionReadback.unpack raw
    return result a (CompressionStops.read a)

theorem missing :
    recover none = none ∧ decideFile none = none ∧
    CompressionStops.knownRows none = none := ⟨rfl,rfl,rfl⟩

theorem malformed {raw : Raw} (bad : ActionReadback.unpack raw = none) :
    recover (some raw) = none ∧ decideFile (some raw) = none ∧
    CompressionStops.knownRows (some raw) = none := by
  simp [recover,decideFile,CompressionStops.knownRows,bad]

theorem registration_iff :
    ActionReadback.registered x = true ↔
      ∃ view q u, CompressionStops.owner x = some view ∧
        CompressionStops.execute x view = some q ∧ q.out = .ok u ∧ lastChecks x u = true := by
  constructor
  · intro ok
    unfold ActionReadback.registered DenseWhir.registered at ok
    split at ok
    · rename_i view mem dec hist
      obtain ⟨test,accepted⟩ := Bool.and_eq_true_iff.mp ok
      unfold DenseWhir.accepted at accepted
      split at accepted
      · contradiction
      · rename_i u pass
        obtain ⟨q,go,value⟩ := Option.bind_eq_some_iff.mp
          ((CompressionStops.execute_value x view).trans pass)
        refine ⟨view,q,u,?_,go,?_,accepted⟩
        · simp only [CompressionStops.owner,dec,hist,test,guard,↓reduceIte,Bind.bind,pure,
            Option.bind_some]
        · unfold CompressionStops.Run.value at value
          split at value <;> try contradiction
          rename_i a ha
          cases value
          exact ha
    · contradiction
  · rintro ⟨view,q,u,own,go,out,checks⟩
    have pass := CompressionStops.execute_value x view
    rw [go,Option.bind_some,CompressionStops.Run.value,out] at pass
    simp only [CompressionStops.owner,Bind.bind,pure,guard,Option.bind_eq_some_iff] at own
    obtain ⟨_,dec,_,hist,_,test,eq⟩ := own
    cases eq
    split at test <;> try contradiction
    rename_i valid
    rw [ActionReadback.registered,DenseWhir.registered,dec,hist]
    simp only [valid,Bool.true_and,DenseWhir.accepted,← pass]
    exact checks

theorem unresolved_execution {why : String}
    (h : CompressionStops.read x = .unresolved v p why) :
    CompressionStops.owner x = some v ∧ CompressionStops.execute x v = some p := by
  unfold CompressionStops.read at h
  split at h <;> try contradiction
  rename_i view own
  split at h <;> try contradiction
  rename_i q go
  unfold CompressionStops.resolve at h
  split at h
  · split at h <;> try contradiction
    cases h
    exact ⟨own,go⟩
  · split at h
    · cases h
      exact ⟨own,go⟩
    · split at h <;> try contradiction
      cases h
      exact ⟨own,go⟩

theorem result_iff (a : Data) :
    result a (CompressionStops.read a) = true ↔ ActionReadback.registered a = true := by
  constructor
  · intro h
    cases seen : CompressionStops.read a with
    | unavailable => simp [seen,result] at h
    | rejected => simp [seen,result] at h
    | complete book =>
      obtain ⟨_,_,bound,_⟩ := CompressionStops.complete_sound seen
      exact bound.registration
    | unresolved view q why =>
      obtain ⟨own,go⟩ := unresolved_execution seen
      rw [seen,result] at h
      cases out : q.out with
      | error => rw [out] at h; contradiction
      | ok u =>
        rw [out] at h
        exact registration_iff.mpr ⟨view,q,u,own,go,out,h⟩
  · intro ok
    obtain ⟨view,q,u,own,go,out,checks⟩ := registration_iff.mp ok
    rw [CompressionStops.read,own]
    simp only [go,CompressionStops.resolve,out]
    split
    · simp only [result,out,checks]
    · split
      · simp only [result,out,checks]
      · rfl

theorem decision (a : Data) :
    decideFile (some (a.map bytesOf)) = some (ActionReadback.registered a) := by
  have pack : ActionReadback.unpack (a.map bytesOf) = some a :=
    ActionReadback.unpack_iff.mpr rfl
  simp only [decideFile,pack,Bind.bind,Option.bind_some,pure]
  exact congrArg some (Bool.eq_iff_iff.mpr (result_iff a))

theorem supported (h : CompressionStops.inspect s = .rejected v ms d) :
    decideFile s = some false := by
  obtain ⟨a,rfl,fail,_⟩ := rejected_files h
  rw [decision]
  have off : ActionReadback.registered a = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have on := (result_iff a).mpr ok
    simp [fail,result] at on

  rw [off]

theorem unavailable {why : String} (h : CompressionStops.read x = .unavailable why) :
    CompressionStops.knownRows (some (x.map bytesOf)) = none ∧
    ActionReadback.registered x = false := by
  constructor
  · rw [(CompressionStops.word_input x).2,h]
  · have eq := Bool.eq_iff_iff.mpr (result_iff x)
    simpa [h,result] using eq.symm


theorem unsupported {why : String} (h : CompressionStops.read x = .unresolved v p why) :
    CompressionStops.knownRows (some (x.map bytesOf)) = none ∧
    (∀ stop, p.out = .error stop → (input v x).run = none ∧
      ActionReadback.registered x = false) ∧
    (∀ u, p.out = .ok u → (∃ t : Receipt, issued t = input v x ∧ t.fold = u) ∧
      ActionReadback.registered x = lastChecks x u) := by
  have rows := (CompressionStops.word_input x).2
  rw [h] at rows
  have run := (executed (unresolved_execution h).2).2
  have eq := Bool.eq_iff_iff.mpr (result_iff x)
  rw [h,result] at eq
  refine ⟨rows,?_,?_⟩
  · intro stop err
    rw [CompressionStops.Run.value,err] at run
    rw [err] at eq
    exact ⟨run,eq.symm⟩
  · intro u ok
    rw [CompressionStops.Run.value,ok] at run
    rw [ok] at eq
    exact ⟨(receipt_iff _ _).mp run,eq.symm⟩

theorem mandatory (ok : ActionReadback.registered x = true) :
    x.owner.length = 1589 ∧ (∃ lo : Word, x.proof[136]? = some lo) ∧
    (bytesOf x.starts).length = 36 * 52 ∧
    ∃ view u rs es, App.decode x.owner = some view ∧
      (input view x).run = some u ∧
      EventWire.checkPair (bytesOf x.starts) (bytesOf x.events) = some (rs,es) ∧
      rs.length = 36 ∧ es.length = 72 ∧
      ∀ k w, u.s.history.reverse[k]? = some w →
        ∃ row a c, rs[k]? = some row ∧ es[2*k]? = some a ∧ es[2*k+1]? = some c ∧
          DenseWhir.recordOK (w,row,a,c) k = true := by
  obtain ⟨view,q,u,own,go,out,checks⟩ := registration_iff.mp ok
  have dec := owner_view own
  have pass := CompressionStops.execute_value x view
  rw [go,Option.bind_some,CompressionStops.Run.value,out] at pass
  have accept : DenseWhir.accepted view x.challenges (ActionReadback.reference x)
      x.proof x.requests x.reads x.actions (bytesOf x.starts) (bytesOf x.events) = true := by
    rw [DenseWhir.accepted,← pass]
    exact checks
  obtain ⟨_,z,rs,es,front,_,_,_,replay,_,_,_,_,_,_,pair,len,count,atK⟩ :=
    DenseWhir.coverage accept
  have inv := (EventWire.paired pair).1
  unfold StartWire.inventory at inv
  have size := StartWire.decoded_length (Option.filter_eq_some_iff.mp inv).1
  rw [len] at size
  obtain ⟨session,checked⟩ := DenseReceived.extract replay
  refine ⟨(App.canonical_owner dec).1,⟨session.lo,checked.low⟩,size,
    view,z,rs,es,dec,?_,pair,len,count,atK⟩
  change DenseWhir.replay view x.challenges ((x.proof.drop 138).take 192)
    x.proof x.requests x.reads x.actions = some z
  rw [sixth front,replay]

theorem empty_controls (bad : x.owner = [] ∨ x.proof = [] ∨ x.starts = []) :
    ActionReadback.registered x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨size,⟨lo,low⟩,width,_⟩ := mandatory ok
  rcases bad with empty | empty | empty
  · rw [empty] at size
    contradiction
  · rw [empty] at low
    contradiction
  · rw [empty] at width
    contradiction

theorem empty_owner (empty : x.owner = []) :
    recover (some (x.map bytesOf)) = none ∧
    (∃ why, CompressionStops.read x = .unavailable why) ∧
    CompressionStops.knownRows (some (x.map bytesOf)) = none := by
  have dec : App.decode x.owner = none := by
    cases eq : App.decode x.owner with
    | none => rfl
    | some view =>
      have size := (App.canonical_owner eq).1
      rw [empty] at size
      contradiction
  have off : CompressionStops.owner x = none := by
    simp only [CompressionStops.owner,dec,Bind.bind,Option.bind_none]
  have read : CompressionStops.read x = .unavailable "owner or memory draw" := by
    rw [CompressionStops.read,off]
  have pack : ActionReadback.unpack (x.map bytesOf) = some x :=
    ActionReadback.unpack_iff.mpr rfl
  refine ⟨?_,⟨_,read⟩,?_⟩
  · simp only [recover,pack,dec,Bind.bind,Option.bind_some,Option.bind_none]
  · rw [(CompressionStops.word_input x).2,read]

theorem empty_proof (empty : x.proof = []) :
    (∀ view, (input view x).run = none) ∧
    (∃ why, CompressionStops.read x = .unavailable why) ∧
    CompressionStops.knownRows (some (x.map bytesOf)) = none := by
  have no (view : App.View) : CompressionStops.execute x view = none := by
    cases found : CompressionStops.execute x view with
    | none => rfl
    | some q =>
      simp only [CompressionStops.execute,Bind.bind,Option.bind_eq_some_iff] at found
      obtain ⟨_,_,_,low,_⟩ := found
      rw [empty] at low
      contradiction
  have fail : ∃ why, CompressionStops.read x = .unavailable why := by
    cases own : CompressionStops.owner x with
    | none => exact ⟨"owner or memory draw",by rw [CompressionStops.read,own]⟩
    | some view =>
      exact ⟨"GKR or initial batching",by simp only [CompressionStops.read,own,no view]⟩
  obtain ⟨why,read⟩ := fail
  refine ⟨?_,⟨why,read⟩,?_⟩
  · intro view
    cases run : (input view x).run with
    | none => rfl
    | some u =>
      obtain ⟨t,same,_⟩ := (receipt_iff _ _).mp run
      have tape : t.words = x.proof := congrArg Input.proof same
      have low := t.verified.low
      rw [tape,empty] at low
      contradiction
  · rw [(CompressionStops.word_input x).2,read]

theorem erased_starts (reg : ActionReadback.registered x = true) :
    let y := {x with starts := []}
    ActionReadback.registered y = false ∧
    CompressionStops.knownRows (some (y.map bytesOf)) = none ∧
    ∃ view q u why, CompressionStops.read y = .unresolved view q why ∧
      q.out = .ok u ∧ ∃ t : Receipt, t.fold = u ∧
        recover (some (x.map bytesOf)) = some (issued t) ∧
        recover (some (y.map bytesOf)) = some (issued t) := by
  intro y
  obtain ⟨view,q,u,own,go,out,_⟩ := registration_iff.mp reg
  have own' : CompressionStops.owner y = some view := own
  have go' : CompressionStops.execute y view = some q := go
  have off : ActionReadback.registered y = false := empty_controls (.inr (.inr rfl))
  have options : (∃ why, CompressionStops.read y = .unresolved view q why) ∨
      ∃ book, CompressionStops.read y = .complete book := by
    cases prep : ActionReadback.prepare y with
    | none =>
      left
      simp only [CompressionStops.read,own',go',CompressionStops.resolve,out,prep]
      exact ⟨_,rfl⟩
    | some plan =>
      cases checked : CompressionOrder.check y plan with
      | none =>
        left
        simp only [CompressionStops.read,own',go',CompressionStops.resolve,out,prep,checked]
        exact ⟨_,rfl⟩
      | some book =>
        right
        simp only [CompressionStops.read,own',go',CompressionStops.resolve,out,prep,checked]
        exact ⟨_,rfl⟩
  rcases options with ⟨why,read⟩ | ⟨book,read⟩
  · obtain ⟨rows,_,survive⟩ := unsupported read
    obtain ⟨t,same,fold⟩ := (survive u out).1
    refine ⟨off,rows,view,q,u,why,read,out,t,fold,?_⟩
    rw [same]
    exact ⟨recover_words (owner_view own),recover_words (owner_view own')⟩
  · obtain ⟨_,_,bound,_⟩ := CompressionStops.complete_sound read
    exact (Bool.false_ne_true (off.symm.trans bound.registration)).elim

section Chronology

open CompressionStops (series)
open CompressionOrder (events jobBase proofBase readBase actionBase)
open ConcreteActions (Event Slot ticks stamp wire)

theorem first_stop {rs : List Round} {i : Nat} {a : Fold}
    (bad : (series i rs a).out = .error d) :
    ∃ (pre : List Round) (r : Round) (post : List Round) (u : Fold), rs = pre ++ r :: post ∧
      pre.foldlM DenseWhir.round a = some u ∧
      (CompressionStops.round (i + pre.length) u r).out = .error d := by
  induction rs generalizing i a with
  | nil =>
    change Except.ok a = (Except.error d : Except Halt Fold) at bad
    contradiction
  | cons r rs ih =>
    rw [series] at bad
    cases e : (CompressionStops.round i a r).out with
    | error stop =>
      rw [CompressionStops.stopped _ _ e] at bad
      exact ⟨[],r,rs,a,rfl,rfl,e.trans bad⟩
    | ok next =>
      have val : (CompressionStops.round i a r).value = some next := by
        rw [CompressionStops.Run.value,e]
      rw [CompressionStops.continued _ _ val] at bad
      obtain ⟨pre,t,post,u,eq,run,err⟩ := ih (i := i+1) (a := next) bad
      refine ⟨r::pre,t,post,u,?_,?_,?_⟩
      · exact congrArg (List.cons r) eq
      · rw [List.foldlM_cons,← CompressionStops.round_value i a r,val]
        exact run
      · rw [List.length_cons,show i + (pre.length + 1) = i + 1 + pre.length by omega]
        exact err

theorem chronology (h : CompressionStops.read x = .rejected v ms d) :
    ∃ (g : DenseGkr.State) (lo hi : Word) (a : Fold) (pre : List Round) (r : Round)
      (post : List Round) (u : Fold) (bs : List DensePaths.Batch) (tail : List Move),
      DenseWhir.front v x.challenges (ActionReadback.reference x)
        x.proof x.requests x.reads x.actions = some g ∧
      x.proof[136]? = some lo ∧ x.proof[137]? = some hi ∧
      DenseWhir.begin? v x.challenges lo hi g = some a ∧
      DenseWhir.schedule = pre ++ r :: post ∧
      pre.foldlM DenseWhir.round a = some u ∧
      DensePaths.Sequence a pre u bs ∧
      u.s.c.pos = 9296 + ((pre.map MerkleReadback.header).sum +
        (MerkleReadback.wire (MerkleReadback.logOf bs)).length) ∧
      CompressionStops.round pre.length u r = ⟨tail,.error d⟩ ∧
      DenseWhir.round u r = none ∧
      ms = CompressionStops.headMoves v x.challenges x.proof lo hi g ++
        ((series 0 pre a).moves ++ tail) := by
  have go := (CompressionStops.rejection h).2.1
  have steps := go
  simp only [CompressionStops.execute,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨g,front,lo,low,hi,high,a,start,_⟩ := steps
  obtain ⟨run,pos,_⟩ := CompressionStops.start_at (x := x) front low high start
  have eq := Option.some.inj (run.symm.trans go)
  have failed : (series 0 DenseWhir.schedule a).out = .error d :=
    congrArg CompressionStops.Run.out eq
  obtain ⟨pre,r,post,u,shape,pass,bad⟩ := first_stop failed
  obtain ⟨bs,seq⟩ := DensePaths.sequence pass
  have span := (MerkleReadback.totals seq).1
  let tail := (CompressionStops.round (0 + pre.length) u r).moves
  have stop : CompressionStops.round (0 + pre.length) u r = ⟨tail,.error d⟩ := by
    exact congrArg (fun out => CompressionStops.Run.mk tail out) bad
  have splitRun := CompressionStops.before_stop (i := 0) (ts := post) pass stop
  rw [shape,splitRun] at eq
  rw [Nat.zero_add] at stop
  refine ⟨g,lo,hi,a,pre,r,post,u,bs,tail,front,low,high,start,shape,pass,seq,?_,stop,?_,
    congrArg CompressionStops.Run.moves eq.symm⟩
  · rw [span.pos,pos]
  · exact (CompressionStops.round_value pre.length u r).symm.trans
      (congrArg CompressionStops.Run.value stop)

def rest (ms : List Move) :=
  (CompressionOrder.program.drop ms.length).filterMap id

theorem charges_at_stop (h : CompressionStops.Cut v x ms d) :
    (CompressionOrder.events ms).map Event.slot ++ rest ms = ConcreteActions.plan ∧
    d.state.history.reverse = (CompressionOrder.events ms).flatMap Event.jobs ∧
    d.state.history.reverse.map DenseWhir.Work.bits ++ (rest ms).flatMap Slot.jobs =
      ConcreteActions.plan.flatMap Slot.jobs ∧
    d.state.history.length + ((rest ms).flatMap Slot.jobs).length = 36 ∧
    d.state.c.prior + ((rest ms).map Slot.ticks).sum = 173 := by
  have plan : (CompressionOrder.events ms).map Event.slot ++ rest ms = ConcreteActions.plan := by
    rw [rest,CompressionOrder.slots,h.schedule,← List.filterMap_append,
      List.take_append_drop,CompressionOrder.program_slots]
  have hist : d.state.history.reverse = (CompressionOrder.events ms).flatMap Event.jobs := h.span.history
  have bits : d.state.history.reverse.map DenseWhir.Work.bits ++ (rest ms).flatMap Slot.jobs =
      ConcreteActions.plan.flatMap Slot.jobs := by
    rw [hist,ConcreteActions.job_bits,← List.flatMap_append,plan]
  refine ⟨plan,hist,bits,?_,?_⟩
  · have count := congrArg List.length bits
    rw [List.length_append,List.length_map,List.length_reverse] at count
    exact count.trans CompressionOrder.extras.2.2.2.1
  · have time : d.state.c.prior = 0 + ticks (CompressionOrder.events ms) := h.span.clock
    rw [time,Nat.zero_add,ticks,← List.sum_append,← List.map_append,plan]
    exact CompressionOrder.extras.2.2.2.2

theorem proof_at_stop (h : CompressionStops.Cut v x ms d)
    {pre post : List Move} {m : Move} (pos : ms = pre ++ m::post) :
    (x.proof.drop (proofBase pre)).take m.words.length = m.words := by
  rw [proofBase,← List.drop_drop,h.tape,pos]
  simp only [CompressionOrder.payload,List.flatMap_append,List.flatMap_cons,
    List.append_assoc,List.drop_left,List.take_left]

theorem event_at_stop (h : CompressionStops.Cut v x ms d)
    {pre post : List Move} {e : Event} (pos : ms = pre ++ .tx e::post) :
    let fs := e.frames Blake.hashes (ticks (CompressionOrder.events pre))
    let rs := e.read Blake.hashes
    (x.actions.drop (actionBase pre)).take (wire fs).length = wire fs ∧
    (x.reads.drop (readBase pre)).take rs.length = rs ∧
    (d.state.history.reverse.drop (jobBase pre)).take e.jobs.length = e.jobs ∧
    (x.proof.drop (proofBase pre)).take (CompressionOrder.body e).length =
      CompressionOrder.body e := by
  have splitE : CompressionOrder.events ms = CompressionOrder.events pre ++ e::CompressionOrder.events post := by
    rw [pos]
    simp only [CompressionOrder.events,List.flatMap_append,List.flatMap_cons,Move.events,List.singleton_append]
  have ha : x.actions = wire (stamp Blake.hashes 0 (CompressionOrder.events ms)) ++ d.state.c.actions :=
    h.span.actions
  have hr : x.reads = (CompressionOrder.events ms).flatMap (Event.read Blake.hashes) ++ d.state.c.reads :=
    h.span.reads
  have hj : d.state.history.reverse = (CompressionOrder.events ms).flatMap Event.jobs := h.span.history
  dsimp only
  refine ⟨?_,?_,?_,proof_at_stop h pos⟩
  · rw [actionBase,ConcreteBlocks.transcript_eq,ha,splitE,ConcreteActions.stamp_append,Nat.zero_add,stamp,
      ConcreteActions.wire_append,ConcreteActions.wire_append,List.append_assoc,
      List.drop_left,List.append_assoc,List.take_left]
  · rw [readBase,ConcreteBlocks.transcript_eq,hr,splitE,List.flatMap_append,List.flatMap_cons,List.append_assoc,
      List.drop_left,List.append_assoc,List.take_left]
  · rw [jobBase,hj,splitE,List.flatMap_append,List.flatMap_cons,List.drop_left,List.take_left]

end Chronology

def stopped : Verdict → Bool
  | .rejected _ _ _ => true
  | .unresolved _ q _ =>
    match q.out with
    | .error _ => true
    | .ok _ => false
  | _ => false

theorem stopped_input (h : stopped (CompressionStops.inspect s) = true) :
    ∃ i, recover s = some i ∧ i.run = none := by
  cases s with
  | none => simp [CompressionStops.inspect,stopped] at h
  | some raw =>
    cases pack : ActionReadback.unpack raw with
    | none => simp [CompressionStops.inspect,pack,stopped] at h
    | some a =>
      have bytes := ActionReadback.unpack_iff.mp pack
      subst raw
      rw [(CompressionStops.word_input a).1] at h
      cases verdict : CompressionStops.read a with
      | unavailable => simp [verdict,stopped] at h
      | complete => simp [verdict,stopped] at h
      | rejected view moves stop =>
        obtain ⟨_,_,_,got,off,_⟩ :=
          rejected_files ((CompressionStops.word_input a).1.trans verdict)
        exact ⟨_,got,off⟩
      | unresolved view q why =>
        rw [verdict,stopped] at h
        cases out : q.out with
        | ok => rw [out] at h; contradiction
        | error stop =>
          have dec := owner_view (unresolved_execution verdict).1
          exact ⟨_,recover_words dec,((unsupported verdict).2.1 stop out).1⟩

theorem stopped_mismatch (h : stopped (CompressionStops.inspect s) = true) (t : Receipt) :
    recover s ≠ some (issued t) := by
  obtain ⟨i,got,off⟩ := stopped_input h
  intro same
  have eq := Option.some.inj (got.symm.trans same)
  rw [eq,issued_run] at off
  contradiction

section Attempts

open DenseFirstCoverage (Attempt Programs Invocation History declared assigned actual compareAt
  anyClear anyMiss anyOther)
open DenseFirstJoint (Population chance sample)
open DenseFirstAdmission (plan fits volume)
open GuestPublication (Command)

variable {A U : Type} {m : Nat}

def recordings (xs : List (Attempt (A × Source))) :=
  xs.map fun a => (a,a.payload.2)

theorem at_record (xs : List (Attempt (A × Source))) {j : Nat} {a : Attempt (A × Source)}
    (atA : xs[j]? = some a) :
    (CompressionStops.population (recordings xs))[j]? =
      some ((a,a.payload.2),CompressionStops.inspect a.payload.2) := by
  simp only [CompressionStops.at_ordinal,recordings,List.getElem?_map,atA,Option.map_some]

theorem billed_stop (test : ConcreteBlocks.Entry → Bool)
    (before after : List (Attempt (A × Source))) (a : Attempt (A × Source))
    (h : CompressionStops.inspect a.payload.2 = .rejected v ms d) :
    ∃ data : Data, a.payload.2 = some (data.map bytesOf) ∧
      CompressionStops.tally test (recordings (before ++ a::after)) =
        (CompressionStops.tally test (recordings before)).bind (fun n =>
          (CompressionStops.tally test (recordings after)).bind fun k =>
            some (n + ((CompressionStops.rows data v ms d).countP test + k))) := by
  obtain ⟨data,bytes,_,_,_,_,_,cost⟩ := rejected_files h
  refine ⟨data,bytes,?_⟩
  unfold recordings
  rw [List.map_append,List.map_cons,CompressionStops.tally_append,CompressionStops.tally]
  simp only [cost,Bind.bind,pure,Option.bind_some,Option.bind_assoc]

theorem unknown_bill (test : ConcreteBlocks.Entry → Bool)
    (before after : List (Attempt (A × Source))) (a : Attempt (A × Source))
    (h : CompressionStops.knownRows a.payload.2 = none) :
    CompressionStops.tally test (recordings (before ++ a::after)) = none := by
  rw [recordings,List.map_append,List.map_cons]
  exact CompressionStops.uncovered _ _ _ _ h

def review (a : Attempt (A × Source)) : Bool :=
  if stopped (CompressionStops.inspect a.payload.2) then
    match a.receipt with
    | none => false
    | some t => decide (recover a.payload.2 ≠ some (issued t))
  else true

theorem review_stopped (a : Attempt (A × Source))
    (h : stopped (CompressionStops.inspect a.payload.2) = true) :
    review a = true ↔ ∃ t, a.receipt = some t ∧ recover a.payload.2 ≠ some (issued t) := by
  cases recd : a.receipt with
  | none => simp [review,h,recd]
  | some t => simp [review,h,recd]

theorem review_receipt (a : Attempt (A × Source)) (t : Receipt)
    (eq : a.receipt = some t) : review a = true := by
  cases h : stopped (CompressionStops.inspect a.payload.2) with
  | false => simp [review,h]
  | true => exact (review_stopped a h).mpr ⟨t,eq,stopped_mismatch h t⟩

theorem absent_record (a : Attempt (A × Source)) (h : a.payload.2 = none) :
    review a = true := by
  simp [review,h,CompressionStops.inspect,stopped]

noncomputable section
open scoped Classical
open Finset
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite
attribute [local irreducible] Fintype.card

variable (g : Programs) (q : DenseFirstCoverage.Plan U) (h : History m (A × Source))

def eligible (z : Population m) (a : Attempt (A × Source)) (i : Invocation) :=
  assigned q a = false ∧ a.work = some i ∧
  compareAt (declared g q) m (DenseDomain.oracle (sample z)) (actual g i) = false

def outstanding (z : Population m) :=
  ∃ (j : Nat), ∃ a i, (h z).rows[j]? = some a ∧ eligible g q z a i ∧ review a = true

theorem miss_at (z : Population m) :
    anyMiss g q h z ↔
      ∃ (j : Nat), ∃ a i t, (h z).rows[j]? = some a ∧ eligible g q z a i ∧
        review a = true ∧ a.receipt = some t ∧
        DenseKeptTransfer.clears t.session (actual g i).jobs := by
  constructor
  · rintro ⟨a,mem,i,t,work,recd,clear,off⟩
    obtain ⟨row,unpaid⟩ := (DenseFirstCoverage.mem_unassigned ..).mp mem
    obtain ⟨j,atA⟩ := List.mem_iff_getElem?.mp row
    refine ⟨j,a,i,t,atA,⟨unpaid,work,?_⟩,review_receipt a t recd,recd,clear⟩
    apply Bool.eq_false_iff.mpr
    intro found
    exact off ((DenseFirstCoverage.compareAt_iff ..).mp found)
  · rintro ⟨j,a,i,t,atA,⟨unpaid,work,miss⟩,_,recd,clear⟩
    refine ⟨a,(DenseFirstCoverage.mem_unassigned ..).mpr
      ⟨List.mem_of_getElem? atA,unpaid⟩,i,t,work,recd,clear,?_⟩
    intro seen
    have on := (DenseFirstCoverage.compareAt_iff (declared g q) m
      (DenseDomain.oracle (sample z)) (actual g i)).mpr seen
    exact Bool.false_ne_true (miss.symm.trans on)

theorem miss_outstanding (z : Population m) (bad : anyMiss g q h z) :
    outstanding g q h z := by
  obtain ⟨j,a,i,_,atA,elig,keep,_⟩ := (miss_at g q h z).mp bad
  exact ⟨j,a,i,atA,elig,keep⟩

theorem selected_miss (z : Population m)
    (bad : DenseFirstAgreement.missedSources (declared g q) (DenseFirstCoverage.pick g h) z) :
    anyMiss g q h z := by
  rw [DenseFirstAgreement.missed_eq,DenseFirstCoverage.unresolved_ledger] at bad
  obtain ⟨j,a,i,t,_,atA,mem,work,recd,clear,off⟩ := bad
  exact (miss_at g q h z).mpr ⟨j,a,i,t,atA,
    ⟨((DenseFirstCoverage.mem_unassigned ..).mp mem).2,work,off⟩,
    review_receipt a t recd,recd,clear⟩

theorem closed_at (z : Population m) (covered : ∀ (j : Nat) a i, (h z).rows[j]? = some a →
    eligible g q z a i → stopped (CompressionStops.inspect a.payload.2) = true ∧
      ∀ t, a.receipt = some t → recover a.payload.2 = some (issued t)) :
    ¬ outstanding g q h z := by
  rintro ⟨j,a,i,atA,elig,keep⟩
  obtain ⟨stop,same⟩ := covered j a i atA elig
  obtain ⟨t,recd,ne⟩ := (review_stopped a stop).mp keep
  exact ne (same t recd)

theorem prioritised {P Q R : Population m → Prop} (sub : ∀ z, P z → Q z) :
    chance P + chance (fun z => ¬ P z ∧ R z) ≤
      chance Q + chance (fun z => ¬ Q z ∧ R z) := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro z _
  by_cases yes : P z
  · simp [yes,sub z yes]
  · by_cases larger : Q z <;> by_cases other : R z <;> simp [yes,larger,other]

theorem all_rows (space : 192 ≤ m + 10) :
    chance (anyClear g h) ≤ chance (outstanding g q h) +
      chance (fun z => ¬ outstanding g q h z ∧ anyOther g q h z) +
      DenseFirstCoverage.cost (declared g q) :=
  (DenseFirstCoverage.all_attempts g q h space).trans
    (add_le_add (prioritised (R := anyOther g q h) (miss_outstanding g q h)) le_rfl)

theorem zero_chance (P : Population m → Prop) (no : ∀ z, ¬ P z) : chance P = 0 := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [Finset.sum_eq_zero,zero_div]
  intro z _
  exact ite_eq_right (no z)

theorem admission (qs : List (Command U)) (scope : Nat) (reg : DenseFirstAdmission.Registry)
    (space : 192 ≤ m + 10) (small : DenseFirstAdmission.fits qs scope reg = true)
    (covered : ∀ z (j : Nat) a i, (h z).rows[j]? = some a → eligible g (DenseFirstAdmission.plan qs scope reg) z a i →
      (∃ view moves stop, CompressionStops.inspect a.payload.2 = .rejected view moves stop) ∧
      ∀ t, a.receipt = some t → recover a.payload.2 = some (issued t)) :
    let policy := DenseFirstAdmission.plan qs scope reg
    let debit := (DenseFirstJoint.units (DenseFirstAdmission.volume qs scope reg) : ℚ) / 2^209
    (chance (DenseFirstChronology.clearing (DenseFirstCoverage.pick g h)) ≤
      chance (DenseFirstAgreement.residual (declared g policy) (DenseFirstCoverage.pick g h)) +
        debit) ∧
    chance (anyClear g h) ≤ chance (anyOther g policy h) + debit := by
  let policy := DenseFirstAdmission.plan qs scope reg
  have closed : ∀ z, ¬ outstanding g policy h z := by
    intro z
    apply closed_at g policy h z
    intro j a i atA elig
    obtain ⟨⟨view,moves,stop,seen⟩,same⟩ := covered z j a i atA elig
    exact ⟨by rw [seen,stopped],same⟩
  have no : ∀ z, ¬ anyMiss g policy h z :=
    fun z bad => closed z (miss_outstanding g policy h z bad)
  have sel : ∀ z, ¬ DenseFirstAgreement.missedSources (declared g policy)
      (DenseFirstCoverage.pick g h) z :=
    fun z bad => no z (selected_miss g policy h z bad)
  have unmask : (fun z => ¬ anyMiss g policy h z ∧ anyOther g policy h z) =
      anyOther g policy h := by
    funext z
    exact propext ⟨And.right,fun other => ⟨no z,other⟩⟩
  obtain ⟨left,right⟩ := DenseFirstAdmission.units209 g qs scope reg h space small
  rw [zero_chance _ sel,zero_add] at left
  rw [zero_chance _ no,zero_add,unmask] at right
  exact ⟨left,right⟩

end
end Attempts

section Release

open DenseFoldCapture (Context game drv)
open DenseFoldPopulation (ViewLog Readout Registry Bundle origin single ordinal retrieve
  Located Pending body)
open Blocks.WorkView
open ReleaseCensus (TableRow)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  ReleaseReadback.model GuestPublication.replay

variable {U B K A : Type} {w : Context U B K A} {l : Registry}
variable {t : ViewLog} {u : Bundle} {o : Readout}

def cell (u : Bundle) : Source := do
  let k ← ordinal u.run.events
  let slot ← u.cells[k]?
  let packet ← slot
  return packet.files

def source (w : Context U B K A) (l : Registry) (t : ViewLog) : Source := do
  let tape ← origin w t
  let bundle ← single l tape
  cell bundle

theorem cell_files (hit : retrieve u = some o) (g : DenseFirstCoverage.Programs) :
    cell u = some o.packet.files ∧ o.packet.files = o.data.map bytesOf := by
  obtain ⟨_,_,atK⟩ := (DenseFoldPopulation.retrieve_iff g).mp hit
  refine ⟨?_,atK.raw⟩
  simp only [cell,atK.place,atK.slot,Bind.bind,Option.bind_some,pure]

theorem stable_source {raw : Raw} (seen : source w l t = some raw) (more : ViewLog) :
    source w l (more ++ t) = some raw := by
  obtain ⟨tape,first,tail⟩ := Option.bind_eq_some_iff.mp seen
  exact Option.bind_eq_some_iff.mpr
    ⟨tape,DenseFoldPopulation.stable_origin w t more first,tail⟩

def checkedCell (u : Bundle) : Option Readout :=
  if decideFile (cell u) = some true then retrieve u else none

def pool (l : Registry) :=
  l.entries.filterMap fun entry => entry.bind checkedCell

theorem checked_cell (g : DenseFirstCoverage.Programs) :
    checkedCell u = some o ↔ retrieve u = some o ∧ (o.sub g).ok = true := by
  have eq (hit : retrieve u = some o) :
      decideFile (cell u) = some (o.sub g).ok := by
    obtain ⟨loc,raw⟩ := cell_files hit g
    rw [loc,raw]
    exact decision o.data
  constructor
  · intro yes
    unfold checkedCell at yes
    split at yes <;> try contradiction
    rename_i ok
    exact ⟨yes,Option.some.inj ((eq yes).symm.trans ok)⟩
  · rintro ⟨hit,ok⟩
    rw [checkedCell,eq hit,ok,ite_eq_left rfl,hit]

variable [DecidableEq U]

theorem replay_files (hit : DenseFoldPopulation.replay w l t = some o) :
    source w l t = some o.packet.files ∧ o.packet.files = o.data.map bytesOf ∧
      decideFile (source w l t) = some (o.sub l.programs).ok := by
  obtain ⟨bundle,path,read⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨left,_,routed⟩ := DenseFoldPopulation.route_iff.mp path
  obtain ⟨loc,raw⟩ := cell_files read l.programs
  have orig : origin w t = some (w.engine.fsv.input .unrolled left.product.body) :=
    Option.map_eq_some_iff.mpr ⟨left,routed.first,rfl⟩
  have observed : source w l t = some o.packet.files :=
    Option.bind_eq_some_iff.mpr ⟨_,orig,Option.bind_eq_some_iff.mpr
      ⟨bundle,routed.chosen,loc⟩⟩
  refine ⟨observed,raw,?_⟩
  rw [observed,raw]
  exact decision o.data

theorem registered_receipt (hit : DenseFoldPopulation.replay w l t = some o)
    {session : DenseReceived.Session} {xs : List DenseFoldResidual.Site}
    (ok : DenseFoldResidual.Checked (o.sub l.programs) session f xs) :
    recover (source w l t) = some (issued (DenseFoldCapture.receipt ok)) ∧
      decideFile (source w l t) = some true ∧
      stopped (CompressionStops.inspect (source w l t)) = false := by
  obtain ⟨seen,bytes,dec⟩ := replay_files hit
  have view : App.decode o.data.owner = some (o.sub l.programs).view := ok.decoded
  have same : recover (source w l t) = some (issued (DenseFoldCapture.receipt ok)) := by
    rw [seen,bytes]
    exact recover_words view
  refine ⟨same,dec.trans (congrArg some ok.registration),Bool.eq_false_iff.mpr ?_⟩
  exact fun bad => stopped_mismatch bad _ same

theorem blocked (off : decideFile (source w l t) ≠ some true) :
    Pending w l t ∧
      ∀ out, DenseFoldPopulation.replay w l t = some out →
        (out.sub l.programs).ok = false ∧
        DenseFoldCapture.discrepancy (out.sub l.programs) = none ∧
        ∀ chunks, ActionReadback.check out.packet.files chunks = none := by
  have fail (out : Readout) (hit : DenseFoldPopulation.replay w l t = some out) :
      (out.sub l.programs).ok = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact off ((replay_files hit).2.2.trans (congrArg some on))
  constructor
  · apply DenseFoldPopulation.pending_iff.mpr
    rintro ⟨_,out,hit,on,_⟩
    exact Bool.false_ne_true ((fail out hit).symm.trans on)
  · intro out hit
    have no := fail out hit
    refine ⟨no,?_,?_⟩
    · simp [DenseFoldCapture.discrepancy,no]
    · intro chunks
      cases checked : ActionReadback.check out.packet.files chunks with
      | none => rfl
      | some y =>
        obtain ⟨a,_,_,bytes,ev⟩ := ActionReadback.sound checked
        have same := Option.some.inj ((ActionReadback.unpack_iff.mpr bytes).symm.trans
          (ActionReadback.unpack_iff.mpr (replay_files hit).2.1))
        subst a
        have ok : (out.sub l.programs).ok = true := ev.bound.registration
        exact (Bool.false_ne_true (no.symm.trans ok)).elim

theorem rejected_prefix (seen : CompressionStops.inspect (source w l t) = .rejected v ms d)
    (more : ViewLog) :
    Pending w l (more ++ t) ∧
    ∀ out, DenseFoldPopulation.replay w l (more ++ t) = some out →
      (out.sub l.programs).ok = false ∧
      DenseFoldCapture.discrepancy (out.sub l.programs) = none ∧
      ∀ chunks, ActionReadback.check out.packet.files chunks = none := by
  obtain ⟨a,raw,_⟩ := rejected_files seen
  apply blocked
  rw [stable_source raw more,← raw,supported seen]
  intro eq
  contradiction

def filtered (w : Context U B K A) (l : Registry) (t : ViewLog) : Option Readout :=
  if decideFile (source w l t) = some true then DenseFoldPopulation.replay w l t else none

theorem filtered_iff :
    filtered w l t = some o ↔ DenseFoldPopulation.replay w l t = some o ∧
      (o.sub l.programs).ok = true := by
  constructor
  · intro yes
    unfold filtered at yes
    split at yes <;> try contradiction
    rename_i pass
    exact ⟨yes,Option.some.inj ((replay_files yes).2.2.symm.trans pass)⟩
  · rintro ⟨hit,ok⟩
    rw [filtered,(replay_files hit).2.2,ok,ite_eq_left rfl,hit]

theorem located_iff :
    Located w l t ↔ (body w t).isSome = true ∧ ∃ out, filtered w l t = some out ∧
      let sub := out.sub l.programs
      ¬ Weighted.Matches sub.jobs sub.view.tops sub.e 6 sub.ref := by
  constructor
  · rintro ⟨pub,out,hit,ok,bad⟩
    exact ⟨pub,out,filtered_iff.mpr ⟨hit,ok⟩,bad⟩
  · rintro ⟨pub,out,found,bad⟩
    obtain ⟨hit,ok⟩ := filtered_iff.mp found
    exact ⟨pub,out,hit,ok,bad⟩

theorem pool_mem (got : filtered w l t = some o) : o ∈ pool l := by
  obtain ⟨hit,ok⟩ := filtered_iff.mp got
  obtain ⟨bundle,path,read⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,routed⟩ := DenseFoldPopulation.route_iff.mp path
  have entry := (DenseFoldPopulation.indexed routed.chosen).1
  exact List.mem_filterMap.mpr ⟨some bundle,entry,
    (checked_cell l.programs).mpr ⟨read,ok⟩⟩

theorem no_candidates (empty : pool l = []) (w : Context U B K A) (t : ViewLog) :
    Pending w l t := by
  apply DenseFoldPopulation.pending_iff.mpr
  intro loc
  obtain ⟨_,_,got,_⟩ := located_iff.mp loc
  have mem := pool_mem got
  rw [empty] at mem
  contradiction

theorem retained_debits (w : Context U B K A) (l : Registry) (row : TableRow)
    (seen : CompressionStops.inspect (source w l (FoldReplay.stop w.bound w.engine row)) =
      .rejected v ms d) :
    let log := FoldReplay.stop w.bound w.engine row
    let prog := OuterSource.program w.bound w.engine
    Pending w l log ∧
    ReleaseDebits.cpu (FoldReplay.charges (drv w) log) +
      ReleaseDebits.cpu (ReleaseDebits.lastBatch prog log) =
      ReleaseDebits.cpu (ReleaseDebits.settled prog log) ∧
    ReleaseDebits.cpu (ReleaseDebits.settled prog log) ≤ ReleaseDebits.cpuLimit := by
  intro log prog
  refine ⟨(blocked (w := w) (l := l) (t := FoldReplay.stop w.bound w.engine row) ?_).1,
    DenseFoldPopulation.costs w row⟩
  rw [supported seen]
  intro eq
  contradiction

end Release

#print axioms sixth
#print axioms issued_run
#print axioms receipt_iff
#print axioms executed
#print axioms owner_view
#print axioms recover_words
#print axioms rejected_files
#print axioms no_receipt
#print axioms raw_exclusion
#print axioms offered_exclusion
#print axioms missing
#print axioms malformed
#print axioms registration_iff
#print axioms unresolved_execution
#print axioms result_iff
#print axioms decision
#print axioms supported
#print axioms unavailable
#print axioms unsupported
#print axioms mandatory
#print axioms empty_controls
#print axioms empty_owner
#print axioms empty_proof
#print axioms erased_starts
#print axioms first_stop
#print axioms chronology
#print axioms charges_at_stop
#print axioms proof_at_stop
#print axioms event_at_stop
#print axioms stopped_input
#print axioms stopped_mismatch
#print axioms at_record
#print axioms billed_stop
#print axioms unknown_bill
#print axioms review_stopped
#print axioms review_receipt
#print axioms absent_record
#print axioms miss_at
#print axioms miss_outstanding
#print axioms selected_miss
#print axioms closed_at
#print axioms prioritised
#print axioms all_rows
#print axioms zero_chance
#print axioms admission
#print axioms cell_files
#print axioms stable_source
#print axioms checked_cell
#print axioms replay_files
#print axioms registered_receipt
#print axioms blocked
#print axioms rejected_prefix
#print axioms filtered_iff
#print axioms located_iff
#print axioms pool_mem
#print axioms no_candidates
#print axioms retained_debits

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldStops

noncomputable section

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldStops

open Finset WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space)
open ReleaseCensus (History)
open ReleaseCoverageCount (Event stops)
open NativeChain (Digest)
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldCapture
  (Context game)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldPopulation
  (Registry Pending)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldStops
  (source pool pool_mem filtered_iff blocked supported no_candidates)
open FoldPopulation (population found pending distinct views multiplicity)

open scoped Classical
attribute [local irreducible] space NativeSampler.limit Fintype.card ReleaseReadback.model

variable {U B K A : Type} [DecidableEq U] (w : Context U B K A) (l : Registry)
variable (valid : Digest → Prop) (E : Event)

def rejection (h : History) :=
  E h ∧ ∃ v ms d, CompressionStops.inspect (source w l (visible (game w) h)) =
    .rejected v ms d

def remainder (h : History) :=
  pending w l valid E h ∧ ¬ rejection w l E h

theorem rejected_pending (h : History) (stop : rejection w l E h) :
    pending w l valid E h ∧ ¬ found w l valid E h := by
  obtain ⟨yes,_,_,_,seen⟩ := stop
  have fail : Pending w l (visible (game w) h) := by
    refine (blocked (w := w) (l := l) (t := visible (game w) h) ?_).1
    rw [supported seen]
    intro eq
    contradiction
  have retained : pending w l valid E h := ⟨yes,Or.inl fail⟩
  exact ⟨retained,fun got => (FoldPopulation.partition w l valid E h).2 ⟨got,retained⟩⟩

theorem distinct_bound :
    (FoldPopulation.distinct w l (found w l valid E)).card ≤ (pool l).toFinset.card := by
  have sub : FoldPopulation.distinct w l (found w l valid E) ⊆ (pool l).toFinset.image some := by
    intro z hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨log,has,eq⟩ := mem_image.mp mem
    obtain ⟨h,record,rfl⟩ := mem_image.mp has
    obtain ⟨_,_,⟨_,o,hit,ok,_⟩,_⟩ := (ReleaseCoverageCount.mem_stops _ _ _).mp record
    cases z with
    | none => exact (ne rfl).elim
    | some out =>
      have same := Option.some.inj (hit.symm.trans eq)
      subst out
      exact mem_image.mpr ⟨o,List.mem_toFinset.mpr
        (pool_mem (filtered_iff.mpr ⟨hit,ok⟩)),rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem empty_pool (empty : pool l = []) :
    population (game w) (found w l valid E) = ∅ ∧
    population (game w) (pending w l valid E) = population (game w) E := by
  constructor
  · apply eq_empty_iff_forall_notMem.mpr
    intro row mem
    have yes := (mem_filter.mp mem).2
    exact (FoldPopulation.partition w l valid E _).2
      ⟨yes,yes.1,Or.inl (no_candidates empty w _)⟩
  · ext row
    simp only [population,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Or.inl (no_candidates empty w _)⟩⟩

theorem table_mass :
    (population (game w) (found w l valid E)).card +
      ((population (game w) (rejection w l E)).card +
      (population (game w) (remainder w l valid E)).card) =
      (population (game w) E).card := by
  have eq : population (game w) (rejection w l E) ∪
      population (game w) (remainder w l valid E) =
      population (game w) (pending w l valid E) := by
    ext row
    simp only [population,mem_union,mem_filter]
    unfold remainder
    constructor
    · rintro (⟨base,bad⟩ | ⟨base,keep,_⟩)
      · exact ⟨base,(rejected_pending w l valid E _ bad).1⟩
      · exact ⟨base,keep⟩
    · rintro ⟨base,keep⟩
      by_cases bad : rejection w l E (trace (game w) row)
      · exact Or.inl ⟨base,bad⟩
      · exact Or.inr ⟨base,keep,bad⟩
  have apart : Disjoint (population (game w) (rejection w l E))
      (population (game w) (remainder w l valid E)) := by
    apply disjoint_left.mpr
    intro row a b
    exact (mem_filter.mp b).2.2 (mem_filter.mp a).2
  rw [← card_union_of_disjoint apart,eq,FoldPopulation.table_split]

theorem denominator :
    (population (game w) (found w l valid (fun _ => True))).card +
      ((∑ log ∈ views (game w) (rejection w l (fun _ => True)),
        multiplicity (game w) (rejection w l (fun _ => True)) log) +
      (population (game w) (remainder w l valid (fun _ => True))).card) =
      (tables Request space).card := by
  rw [← FoldPopulation.visible_mass,table_mass]
  simp [population]

#print axioms rejected_pending
#print axioms distinct_bound
#print axioms empty_pool
#print axioms table_mass
#print axioms denominator

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldStops

end
