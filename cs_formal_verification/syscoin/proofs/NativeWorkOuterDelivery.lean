import NativeWorkReceiptCoverage
import NativeReadback

/-!
FF09, the outer return on one occurrence.

The transaction, the Core verifier and the CPU audit have different inputs.
The first part retains the carrier and a position in a checked input list.
The second part factors the original BudgetProjection.verify on its original
capture. No capture is repaired or filled in. The final part is an identity
of finite sets on the original population, with arbitrary external results.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OuterDelivery

open NativeChain NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open WorkStops.CPU
open Integrated (quota)
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (iterations)
open V33.Guest (Buf Batch key regs keccak outputStatement outputBytes queryBytes receiptId)
open V33.NativeRoute (prior uint zero)
open V33.NativeRoute.Finalized (Provider Configured runtime keyMaterial word
  eraCall wide contract parseBool direct execution)
open FixedInputs (Family Selection Program game plan)
open BudgetProjection (Result Evidence Journal)
open ReleaseReadback (model)
open Finset
open scoped Classical

attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak
  RetainedEpilogue.Unified.Statement.hash NativeMemoryTrials.space NativeSampler.limit

variable {K W S α β C L : Type} {bits : Nat} {env : V33.NativeRoute.History.Policy}
  {x : Input K} {r : Provider} {a : HistoryRead.Runtime} {g : GuestInput.Data}

/-! The site test deliberately has no field concerning the Core return. -/

structure Site (r : Provider) (x : Input K) (a : HistoryRead.Runtime) : Prop where
  positive : 0 < x.ctx.number
  chain : r.view (V33.NativeRoute.selected x.ctx) a.addresses.diamond [0x34,0x08,0xe4,0x70] =
    some (word 5757)
  target : r.view (V33.NativeRoute.selected x.ctx) a.addresses.diamond [0x46,0x65,0x7f,0xe9] =
    some (word a.addresses.adapter.toNat)
  code : r.code (V33.NativeRoute.selected x.ctx) a.addresses.adapter = some (runtime key)
  vk : r.view (V33.NativeRoute.selected x.ctx) a.addresses.adapter [0x9e,0x89,0x45,0xd2] =
    some (List.ofFn (keccak (keyMaterial key)))
  invoke : eraCall a.addresses.diamond (wide a.pending.number) (wide a.pending.number)
    a.calldata = some a.adapterInput
  reply : contract keccak x.db (prior x.ctx) x.ctx.active key a.adapterInput =
    some a.adapterReply
  parsed : parseBool a.adapterReply = some true

theorem site_iff :
    HistoryRead.routeOK r x a = true ↔ Site r x a ∧ a.core = queryBytes x.batch := by
  unfold HistoryRead.routeOK
  dsimp only
  rw [decide_eq_true_eq,V33.Guest.outputBytes_eq,queryBytes]
  constructor
  · rintro ⟨pos,c,t,code,vk,i,reply,ok,bytes⟩
    exact ⟨⟨pos,c,t,code,vk,i,reply,ok⟩,bytes⟩
  · rintro ⟨s,bytes⟩
    exact ⟨s.positive,s.chain,s.target,s.code,s.vk,s.invoke,s.reply,s.parsed,bytes⟩

def parent (x : Input K) : Prop :=
  V33.NativeRoute.verify keccak x.db (prior x.ctx) x.ctx.active key
    [uint (outputStatement x.batch)] []

/-- Derive the singleton invocation and its parent query without using
the Core bytes, a preflight result at a different block, or a CPU replay. -/
theorem transaction (batch : HistoryRead.batchOK g a x.batch = true)
    (site : Site r x a) :
    Configured r a.addresses (V33.NativeRoute.selected x.ctx) ∧
    a.adapterInput = direct (outputStatement x.batch) ∧
    execution x.db x.ctx a.addresses.diamond a.old a.pending = some true ∧
    parent x := by
  obtain ⟨_,_,_,_,_,_,adj,encoded,_,_,fields⟩ := HistoryRead.batch batch
  have installed := V33.NativeRoute.Finalized.installed r a.addresses (V33.NativeRoute.selected x.ctx)
    site.chain site.target site.code site.vk
  have h := site.invoke
  rw [encoded,V33.NativeRoute.Finalized.era_calldata,← fields] at h
  have args := (Option.some.inj h).symm
  have yes : V33.NativeRoute.Finalized.result keccak x.db (prior x.ctx) x.ctx.active
      key a.adapterInput = some true := by
    rw [V33.NativeRoute.Finalized.result,site.reply]
    exact site.parsed
  rw [args] at yes
  have hit := (V33.NativeRoute.Finalized.success ..).mp yes
  refine ⟨(V33.NativeRoute.Finalized.preflight_iff ..).mp installed,args,
    (V33.NativeRoute.Finalized.execution_iff ..).mpr ⟨adj,?_⟩,hit⟩
  rw [← fields]
  exact hit

/-! Keep two indices. The deduplicated row alone has neither of them.
V33.NativeRoute.History.Trace need only supply a witness list, not a unique historical log. -/

structure Position where
  block : V33.NativeRoute.History.Carrier
  archiveIndex : Nat
  inputs : List V33.NativeRoute.History.Input
  inputIndex : Nat
  item : V33.NativeRoute.History.Input

structure Located (bits : Nat) (env : V33.NativeRoute.History.Policy) (archive : List V33.NativeRoute.History.Carrier)
    (x : Input K) (p : Position) : Prop where
  listed : archive[p.archiveIndex]? = some p.block
  authentic : env.authentic p.block
  positive : 0 < p.block.height
  earlier : p.block.height < x.ctx.number
  recent : x.ctx.number - p.block.height ≤ 50001
  canonical : p.block.nevm = x.db.canonical p.block.height
  journal : typed (receiptId x.batch) ∈ x.db.journal p.block.height
  checkedInputs : V33.NativeRoute.History.Checked (V33.NativeRoute.Release.policy bits env) p.block p.inputs
  atIndex : p.inputs[p.inputIndex]? = some p.item
  id : p.item.id = receiptId x.batch

variable {archive : List V33.NativeRoute.History.Carrier} {st : V33.NativeRoute.History.State} {pos : Position}

theorem locate (run : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env) st archive)
    (stored : V33.NativeRoute.History.Persisted st x.db) (yes : parent x) :
    ∃ p, Located bits env archive x p := by
  obtain ⟨_,_,hit⟩ := (V33.NativeRoute.verify_iff ..).mp yes
  change V33.NativeRoute.readAt x.db (prior x.ctx) (typed (receiptId x.batch)) =
    some true at hit
  obtain ⟨_,_,below,kept⟩ := V33.NativeRoute.History.available_of_hit hit
  have live := V33.NativeRoute.History.live_backed (v := prior x.ctx) run stored (fun top => top ▸ kept)
  obtain ⟨_,h,le,age,mem⟩ := V33.NativeRoute.positive live hit
  have lo := Nat.le_trans kept
    (((V33.NativeRoute.window (prior x.ctx).height h).mpr ⟨le,age⟩).1)
  have hi := Nat.le_trans le below
  have row := mem
  rw [stored.rows h lo hi] at row
  have good := V33.NativeRoute.History.sound run
  have hp : 0 < h := by
    by_contra! bad
    rw [show h = 0 by omega,good.empty] at row
    contradiction
  have hs : h ≤ st.head := by
    rw [← stored.head]
    exact hi
  obtain ⟨b,hb,level,canon,keyIn⟩ := good.published h hs (receiptId x.batch) row
  obtain ⟨auth,xs,cert⟩ := good.certified b hb
  obtain ⟨item,member,id⟩ := (cert.keys _).mp keyIn
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp member
  change h ≤ x.ctx.number - 1 at le
  change x.ctx.number - 1 - h < 50001 at age
  refine ⟨⟨b,j,xs,k,item⟩,hj,auth,?_,?_,?_,?_,?_,cert,hk,id⟩
  · change 0 < b.height
    rwa [level]
  · change b.height < x.ctx.number
    rw [level]
    omega
  · change x.ctx.number - b.height ≤ 50001
    rw [level]
    omega
  · change b.nevm = x.db.canonical b.height
    rw [level,stored.canonical h lo hi]
    exact canon
  · change typed (receiptId x.batch) ∈ x.db.journal b.height
    rwa [level]

theorem attachment (atPos : Located bits env archive x pos) :
    env.attached pos.block pos.item.wire (typed (receiptId x.batch)) ∧
    env.paired pos.block.height (x.db.canonical pos.block.height)
      pos.item.wire (typed (receiptId x.batch)) ∧
    V33.NativeRoute.Release.accepts bits env.bad pos.item.wire
      (typed (receiptId x.batch)) = true := by
  have mem : pos.item ∈ pos.inputs :=
    List.mem_iff_getElem?.mpr ⟨pos.inputIndex,atPos.atIndex⟩
  obtain ⟨h,ok⟩ := atPos.checkedInputs.passed pos.item mem
  rw [atPos.id] at h ok
  refine ⟨h,?_,ok⟩
  rw [← atPos.canonical]
  exact env.project pos.block _ _ atPos.authentic h

/-- An occurrence chosen from the archive changes only the wire.
No claim is made that its children occur in x.projected. -/
def atWire (x : Input K) (wire : Buf) : Input K := {x with wire := wire}

/-- A public reader projection. It performs no CPU audit or reservation. -/
def project (bits : Nat) (fallback : Adapter.Reader) (wire : Buf) : Result :=
  (V33.NativeRoute.Release.output bits fallback wire).bind HistoryRead.fromCore

def pair (t : ReleaseStream.Trace) := (t.answer.digest,t.answer.statement)

theorem decode_payload (id claim : Digest) :
    HistoryRead.fromCore (payload id claim) = some (id,claim) :=
  (HistoryRead.paired (z := some (id,claim)) (bs := payload id claim) rfl).symm

/-- Decoding cannot silently turn a machine success into a rejection.
The equation includes the none case and uses no typed-index assumption. -/
theorem project_exact (width : 32 ≤ bits) (bad : Adapter.Reader) (wire : Buf) :
    BudgetProjection.serialize (project bits bad wire) =
      V33.NativeRoute.Release.output bits bad wire := by
  unfold project
  cases h : V33.NativeRoute.Release.output bits bad wire with
  | none => rfl
  | some bs =>
    rw [V33.NativeRoute.Release.all_outputs width,V33.NativeRoute.Release.evidence,
      RetainedEpilogue.Entry.check_iff] at h
    obtain ⟨u,_,_,_,_,eq⟩ := h
    simp only [eq,Option.bind_some,decode_payload,BudgetProjection.serialize,Option.map_some]

/-- Both readers, the normalized trial and the actual guarded full-stream
replay refer to one trace, including the separately checked NC1 counters. -/
structure Selected (valid : Digest → Prop) (bits : Nat) (fallback : Adapter.Reader)
    (x : Input K) (tr : ReleaseStream.Trace) : Prop where
  source : checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
    keccak x.wire (typed (receiptId x.batch)) tr
  chosen : accepted (model valid) (trial (model valid) x)
  record : (trial (model valid) x).record = tr
  sparse : NC4.Sparse.ManyPilot.decode (x.wire.drop 4) = some tr.retained
  encoded : NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
    tr.full = some x.wire
  expanded : NC4.Sidecar.replay V33.NativeRoute.Settlement.cache true
    V33.NativeRoute.Release.plan tr.full = some tr
  exhausted : tr.rest = []
  bytes : V33.NativeRoute.Release.output bits fallback x.wire =
    some (payload tr.answer.digest tr.answer.statement)
  returned : project bits fallback x.wire = some (pair tr)
  binding : Different keccak tr.answer (regs key) (regs (outputStatement x.batch)) ∨
    pair tr = (regs key, regs (outputStatement x.batch))

variable {fallback : Adapter.Reader} {tr : ReleaseStream.Trace} {valid : Digest → Prop}

theorem select (valid : Digest → Prop) (width : 32 ≤ bits) (yes : parent x)
    (src : checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      keccak x.wire (typed (receiptId x.batch)) tr) :
    Selected valid bits fallback x tr := by
  have dep := ReleaseReadback.deployment valid width
  have hp := ReturnBridge.profile dep
  have normal : checked (model valid).setup (model valid).reader keccak x.wire
      (typed (receiptId x.batch)) tr := FinalImage.to_checked
        (g := Counted.components iterations) (c := ReturnBridge.outer)
        (digest := V33.Pinned.digest) src
  have recEq : (trial (model valid) x).record = tr := by
    simp only [trial,normal.1,Option.getD_some]
  have carr : carrier (model valid) key bits fallback x :=
    (bounded_accept fallback hp x).mpr ⟨tr,normal⟩
  have acceptedHere := (Machine.selected fallback hp x).mpr ⟨yes,carr⟩
  have output := V33.NativeRoute.Release.payload_of_checked width fallback src
  rw [V33.NativeRoute.copy_exact] at output
  obtain ⟨enc,expanded,_,_,rest⟩ := NC4.Wire.project src.1
  refine ⟨src,acceptedHere,recEq,(NC4.Sparse.ManyPilot.retained src.1).1,
    enc,expanded,rest,output,?_,?_⟩
  · rw [project,output,Option.bind_some]
    exact decode_payload _ _
  · have casesHere := match_or_collision acceptedHere.1 acceptedHere.2
    rw [recEq,hp.keyEq] at casesHere
    rcases casesHere with diff | ⟨idEq,claimEq⟩
    · exact .inl diff
    · exact .inr (Prod.ext idEq claimEq)

/-- An interface for the byte-returning verifier, given just the actual
return, its typed commitment check, and the singleton parent hit. -/
theorem select_bytes (valid : Digest → Prop) (width : 32 ≤ bits) (yes : parent x)
    {bs : Buf} (ret : V33.NativeRoute.Release.output bits fallback x.wire = some bs)
    (tag : typed (receiptId x.batch) = typed (keccak bs)) :
    ∃ u, Selected valid bits fallback x u ∧
      bs = payload u.answer.digest u.answer.statement ∧
      HistoryRead.fromCore bs = some (pair u) := by
  rw [V33.NativeRoute.Release.all_outputs width,V33.NativeRoute.Release.evidence,
    RetainedEpilogue.Entry.check_iff] at ret
  obtain ⟨u,j,n,read,profile,eq⟩ := ret
  rw [eq] at tag
  exact ⟨u,select valid width yes ⟨read,⟨j,n,profile⟩,tag⟩,eq,
    (congrArg HistoryRead.fromCore eq).trans (decode_payload _ _)⟩

theorem from_site (valid : Digest → Prop) (width : 32 ≤ bits)
    (run : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env) st archive)
    (stored : V33.NativeRoute.History.Persisted st x.db) (batch : HistoryRead.batchOK g a x.batch = true)
    (site : Site r x a) :
    ∃ p tr, Located bits env archive x p ∧
      Selected valid bits env.bad (atWire x p.item.wire) tr := by
  have yes := (transaction batch site).2.2.2
  obtain ⟨p,loc⟩ := locate run stored yes
  obtain ⟨u,src⟩ := (V33.NativeRoute.Release.accepts_iff width env.bad _ _).mp
    (attachment loc).2.2
  exact ⟨p,u,loc,select valid width (x := atWire x p.item.wire) yes src⟩

/-- Direct entry from a finalized singleton submission, with no assumption
about a CPU witness, availability of its files, or any successful verifier
on a wire chosen in advance. Only the three public input fields are fixed. -/
theorem from_submission (valid : Digest → Prop) (width : 32 ≤ bits)
    (sub : V33.NativeRoute.Finalized.Submission)
    (run : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env)
      sub.state sub.archive)
    (stored : V33.NativeRoute.History.Persisted sub.state sub.db)
    (yes : execution sub.db sub.ctx sub.diamond sub.previous sub.pending = some true)
    (db : x.db = sub.db) (ctx : x.ctx = sub.ctx) (batch : x.batch = sub.batch) :
    ∃ p tr, Located bits env sub.archive x p ∧
      Selected valid bits env.bad (atWire x p.item.wire) tr := by
  have hit : parent x := by
    rw [parent,db,ctx,batch]
    exact ((V33.NativeRoute.Finalized.execution_iff ..).mp yes).2
  have persisted : V33.NativeRoute.History.Persisted sub.state x.db := by
    rw [db]
    exact stored
  obtain ⟨p,loc⟩ := locate run persisted hit
  obtain ⟨u,src⟩ := (V33.NativeRoute.Release.accepts_iff width env.bad _ _).mp
    (attachment loc).2.2
  exact ⟨p,u,loc,select valid width (x := atWire x p.item.wire) hit src⟩

/-- Retain the very same slice in the terminal Link and component replay.
The Link uses the observed outer relation only, never an invented child. -/
theorem outer_link (s : Selected valid bits fallback x tr) :
    ∃ sl us bl r n k, V33.NativeRoute.Finalized.Submission.Replay tr sl us bl r n k ∧
      V33.NativeRoute.Finalized.Submission.Readback x.wire tr sl r n k ∧
      Link (observed V33.NativeRoute.Settlement.cache (Counted.components iterations)
        V33.Pinned.imageHash V33.Pinned.digest tr.events (r-1))
        tr.answer (child sl.h) (prev (r-1)) (RetainedEpilogue.layer V33.Pinned.digest sl.h sl.b)
        (image sl.xs) (unified sl.h + sl.b.toNat) n := by
  have src := FinalImage.to_checked (g := Counted.components iterations)
    (c := ReturnBridge.outer) (digest := V33.Pinned.digest) s.source
  obtain ⟨sl,r,n,k,m,ev,_,prof,priorCount,_,_,_,link⟩ :=
    RetainedEpilogue.Root.observedLink src
  obtain ⟨us,bl,cut⟩ := Counted.partition (v := iterations) m
  obtain ⟨sl',us',bl',r',n',k',rep⟩ := V33.NativeRoute.Finalized.Submission.replay s.source
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := rep.unique cut ev prof priorCount
  subst sl' us' bl' r' n' k'
  exact ⟨sl,us,bl,r,n,k,rep,rep.readback s.source,link⟩

/-- With the same full word stream, a historical success is on the very
wire of the stopped caller. A matching id or a matching count is insufficient. -/
theorem same_stream {w : Buf} {f : ReleaseStream.Files} {d : ReleaseStream.Report}
    (s : Selected valid bits fallback (atWire x w) tr)
    (pass : ReleaseStream.check x.wire f = some d) :
    tr.full = d.a.stream ↔ w = x.wire ∧ tr = d.tr := by
  have v := ReleaseStream.verified pass
  constructor
  · intro eq
    have e := s.encoded
    rw [eq,(ReleaseStream.expansion pass).2.1] at e
    have hw : w = x.wire := (Option.some.inj e).symm
    have u := s.source.1
    change NC4.Wire.verify _ _ w = some tr at u
    rw [hw,v.source.1] at u
    exact ⟨hw,(Option.some.inj u).symm⟩
  · rintro ⟨_,rfl⟩
    exact v.full.symm

/-! Factor the unchanged CPU checker on a candidate. The following tests
use neither equality with the public return nor a successful replay. -/

variable {i : Selection W} {p : Program S K α} {rs : Journal}
  {o : HistoryRead.Observation β} {t : Reservation.Output β}
  {h : ReleaseStream.History} {d : ReleaseStream.Report}

def inputAt (i : Selection W) (p : Program S K α) (rs : Journal) : Input K :=
  (game i p).finish (Chronology.seen rs)

structure Front (i : Selection W) (p : Program S K α) (rs : Journal)
    (r : Provider) (o : HistoryRead.Observation β) (t : Reservation.Output β)
    (h : ReleaseStream.History) (d : ReleaseStream.Report) : Prop where
  request : o.call.requestId = i.batchId
  candidate : FixedInputs.status i p (Chronology.seen rs) = .candidate
  audit : BudgetProjection.audit i p rs = true
  events : Chronology.events rs = Reservation.observed o.attempts
  batch : HistoryRead.batchOK i.guest o.call (inputAt i p rs).batch = true
  site : Site r (inputAt i p rs) o.call
  first : (Reservation.returned o.attempts).head? = some t
  reserved : Reservation.replay quota o.used o.attempts = true
  history : HistoryRead.read o.pipeline = some h
  stream : ReleaseStream.check (inputAt i p rs).wire o.files = some d
  aligned : HistoryRead.aligns o.pipeline d t = true
  frames : HistoryRead.framesOK o.call.requestId o.frames.reverse t.layers t.runs.reverse = true
  tag : o.files.carrier = typed (receiptId (inputAt i p rs).batch)

/-- Independent consistency test between two raw observations. The
identity, statement, batch and public commitment do not appear in it. -/
def copied (o : HistoryRead.Observation β) : Prop :=
  o.call.core = o.files.registers.drop 32 ++ o.files.registers.take 32

def clash (x : Input K) (d : ReleaseStream.Report) : Prop :=
  Different keccak d.tr.answer (regs key) (regs (outputStatement x.batch))

theorem front_selected (valid : Digest → Prop) (width : 32 ≤ bits) (bad : Adapter.Reader)
    (f : Front i p rs r o t h d) :
    Selected valid bits bad (inputAt i p rs) d.tr ∧
    d.tr.answer.digest = regs key ∧
    (child (HistoryRead.header d)).statement = d.tr.answer.statement := by
  have yes := (transaction f.batch f.site).2.2.2
  have src := (ReleaseStream.verified f.stream).source
  rw [f.tag] at src
  have member : t ∈ Reservation.returned o.attempts :=
    List.mem_of_mem_head? (show t ∈ (Reservation.returned o.attempts).head? from f.first)
  obtain ⟨_,_,_,tail,code,_⟩ := HistoryRead.aligned f.stream f.reserved member f.aligned
  obtain ⟨_,low,high⟩ := HistoryRead.transition f.stream tail code
  exact ⟨select valid width yes src,high,low⟩

theorem front_value (f : Front i p rs r o t h d) :
    ¬ clash (inputAt i p rs) d ↔ d.value = queryBytes (inputAt i p rs).batch := by
  have src := (ReleaseStream.verified f.stream).source
  have tag := Boundary.ofFn_eq (List.cons.inj (f.tag.symm.trans src.2.2)).2
  rw [ReleaseStream.Report.value,V33.NativeRoute.copy_exact]
  have abi : payload (regs key) (regs (outputStatement (inputAt i p rs).batch)) =
      queryBytes (inputAt i p rs).batch := V33.Guest.abi_input _ _
  rw [← abi]
  have agree : keccak (payload d.tr.answer.digest d.tr.answer.statement) =
      keccak (payload (regs key) (regs (outputStatement (inputAt i p rs).batch))) := by
    rw [abi]
    exact tag.symm
  exact ⟨fun no => Classical.byContradiction fun ne => no ⟨ne,agree⟩,
    fun eq diff => diff.1 eq⟩

/-- Under the raw tests, the remaining two exits are exact. Core was
recorded independently. Even a good register dump cannot repair it. -/
theorem verify_of_front (f : Front i p rs r o t h d)
    (transfer : copied o) (bind : ¬ clash (inputAt i p rs) d) :
    BudgetProjection.verify i p rs r o = some (t,h,d) := by
  have value := (front_value f).mp bind
  have core : o.call.core = d.value :=
    Eq.trans transfer (ReleaseStream.layout f.stream).2.1.symm
  have route := site_iff.mpr ⟨f.site,core.trans value⟩
  have yes := (transaction f.batch f.site).2.2.2
  have nz : receiptId (inputAt i p rs).batch ≠ zero :=
    ((V33.NativeRoute.verify_iff ..).mp yes).1
  have tag : o.files.carrier ≠ typed zero := by
    rw [f.tag]
    exact fun eq => nz (Boundary.ofFn_eq (List.cons.inj eq).2)
  have low : d.value.drop 32 = outputBytes (inputAt i p rs).batch := by
    rw [value,V33.Guest.queryBytes,List.drop_left' List.length_ofFn,V33.Guest.outputBytes_eq]
  have cpu : HistoryRead.cpu o.pipeline o.files (inputAt i p rs).wire
      (inputAt i p rs).batch o.used o.attempts = some (t,h,d) := by
    unfold HistoryRead.cpu
    refine Option.bind_eq_some_iff.mpr ⟨t,f.first,?_⟩
    split
    · rename_i fail
      simp [f.reserved] at fail
    refine Option.bind_eq_some_iff.mpr ⟨h,f.history,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨d,f.stream,?_⟩
    exact ite_eq_left (And.intro f.aligned (And.intro low tag))
  have audit := f.audit
  rw [BudgetProjection.audit_eq] at audit
  rw [BudgetProjection.verify_eq,FixedInputs.checkReturn,
    ite_eq_left (And.intro f.request f.candidate)]
  unfold HistoryRead.check
  dsimp only
  have checks := And.intro audit (And.intro f.events (And.intro f.batch route))
  split
  · exact Option.filter_eq_some_iff.mpr ⟨cpu,f.frames⟩
  · rename_i no
    exact (no checks).elim

theorem front_of_verify (ok : BudgetProjection.verify i p rs r o = some (t,h,d)) :
    Front i p rs r o t h d ∧ copied o ∧ ¬ clash (inputAt i p rs) d := by
  obtain ⟨chk,req,cand⟩ := BudgetProjection.checked ok
  obtain ⟨audit,events,batch,route,cpu,frames⟩ := HistoryRead.checks chk
  obtain ⟨site,publicBytes⟩ := site_iff.mp route
  obtain ⟨scope,only,info,align,_,_,_,run⟩ := HistoryRead.cpu_checked cpu
  have val := (ReleaseStream.cpu_checked run).1
  have pass := (ReleaseStream.validate_iff.mp val).1
  have inspect := (ReleaseStream.inspect_stream (bits := 32) le_rfl (fun _ => 0) val).1
  have tag := (ReleaseReadback.layout inspect).2.1
  have first : (Reservation.returned o.attempts).head? = some t := by
    simp only [only,List.head?_cons]
  rw [← BudgetProjection.audit_eq] at audit
  have f : Front i p rs r o t h d :=
    ⟨req,cand,audit,events,batch,site,first,scope,info,pass,align,frames,tag⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,core,_⟩ :=
    HistoryRead.correspondence (bits := 32) le_rfl (fun _ => 0) chk
  exact ⟨f,core.trans (ReleaseStream.layout pass).2.1,
    (front_value f).mpr (core.symm.trans publicBytes)⟩

theorem verify_iff :
    BudgetProjection.verify i p rs r o = some (t,h,d) ↔
      Front i p rs r o t h d ∧ copied o ∧ ¬ clash (inputAt i p rs) d := by
  exact ⟨front_of_verify,fun ⟨f,c,b⟩ => verify_of_front f c b⟩

/-- On the *original* capture and supplied bytes, derive the stopped
occurrence, exact residual tape, register projection, and return certificate.
The alternative for disagreeing preimages is never simplified by injectivity. -/
theorem return_cases (valid : Digest → Prop) (width : 32 ≤ bits) (bad : Adapter.Reader)
    (f : Front i p rs r o t h d) :
    let x := inputAt i p rs
    Selected valid bits bad x d.tr ∧
    (¬ copied o ∨ clash x d ∨
      (BudgetProjection.verify i p rs r o = some (t,h,d) ∧
       Chronology.seen rs = fixed (FixedInputs.stopped i p) ∧
       V33.NativeRoute.Release.output bits bad x.wire = some o.call.core ∧
       HistoryRead.fromCore o.call.core = some d.pair ∧
       ReleaseCertificate.Capture (game i p) (plan p) bits bad rs (some d.pair) ∧
       Certificates.Returned iterations (game i p) (plan p) (model valid) key bits bad
         i.guest rs (ReleaseCertificate.observation i.guest (some d.pair))
         d.pair.1 d.pair.2)) := by
  intro x
  refine ⟨(front_selected valid width bad f).1,?_⟩
  by_cases transfer : copied o
  · right
    by_cases diff : clash x d
    · exact .inl diff
    right
    have ok := verify_of_front f transfer diff
    have chk := (BudgetProjection.checked ok).1
    obtain ⟨_,_,_,_,_,_,_,_,bytes,_,eq,_⟩ := HistoryRead.correspondence width bad chk
    have cap := HistoryRead.capture width bad chk
    rw [eq] at cap
    have ev := ReleaseCertificate.evidence (p := i.guest) cap
    refine ⟨ok,FixedInputs.captured_stop i p cap,bytes,eq,cap,?_⟩
    exact (ReleaseReadback.returned valid width ev
      (id := d.pair.1) (claim := d.pair.2) rfl).2.2
  · exact .inl transfer

/-- Match a particular published input to the checked CPU stream using
only the complete LE32 input file. No comparison of output words is used
to identify the trace. The two positions themselves need not be unique. -/
theorem archive_join (valid : Digest → Prop) (width : 32 ≤ bits)
    {files : ReleaseStream.Files}
    (yes : parent x) (loc : Located bits env archive x pos)
    (pass : ReleaseStream.check x.wire files = some d) :
    ∃ u, Selected valid bits env.bad (atWire x pos.item.wire) u ∧
      (NC4.Sparse.bytesOf u.full = files.full ↔
        pos.item.wire = x.wire ∧ u = d.tr) ∧
      (NC4.Sparse.bytesOf u.full = files.full →
        Selected valid bits env.bad x u ∧
        files.carrier = typed (receiptId x.batch) ∧
        project bits env.bad pos.item.wire = some d.pair ∧
        List.ofFn d.a.output = V33.NativeRoute.raw u.answer ∧
        d.a.meter = u.answer.wire) := by
  obtain ⟨u,src⟩ := (V33.NativeRoute.Release.accepts_iff width env.bad _ _).mp
    (attachment loc).2.2
  have s := select valid width (fallback := env.bad) (x := atWire x pos.item.wire) yes src
  have v := ReleaseStream.verified pass
  have bytes : NC4.Sparse.bytesOf u.full = files.full ↔ u.full = d.a.stream := by
    have file := NC4.Sparse.bytes_words v.parsed.stream
    rw [← file]
    constructor
    · intro e
      have words := congrArg NC4.Sparse.wordsOf e
      rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes] at words
      exact Option.some.inj words
    · exact congrArg NC4.Sparse.bytesOf
  have iffHere := bytes.trans (same_stream s pass)
  refine ⟨u,s,iffHere,?_⟩
  intro seen
  obtain ⟨_,same⟩ := iffHere.mp seen
  subst u
  have tag := v.source.2.2.trans src.2.2.symm
  have source := v.source
  rw [tag] at source
  exact ⟨select valid width yes source,tag,s.returned,v.output,v.meter⟩

/-! Independent deliveries and the original, unconditioned population. -/

variable (family : Family C L W S K α) (obs : C → Evidence β)

/-- Use the actual fixed stop. This wire is defined even when the
observed CPU journal is absent, aborted, stale, or otherwise unusable. -/
def stopInput (c : C) : Input K :=
  let sel := family.selected c
  let prog := family.program c
  (game sel prog).finish (fixed (FixedInputs.stopped sel prog))

/-- A structural, single-occurrence test. In particular it has no
argument for an externally reported pair or a replay result. -/
def Ready (c : C) : Prop :=
  ∃ o t h d, (obs c).capture = some o ∧
    Front (family.selected c) (family.program c) (obs c).journal (obs c).provider o t h d ∧
    copied o ∧ ¬ clash (inputAt (family.selected c) (family.program c) (obs c).journal) d

theorem ready_iff (c : C) :
    Ready family obs c ↔ BudgetProjection.replay family obs c ≠ none := by
  constructor
  · rintro ⟨o,t,h,d,mem,f,copy,bind⟩
    have pass := verify_of_front f copy bind
    have eq := (BudgetProjection.operational pass).1.2.2.2.2.2.2.2
    rw [BudgetProjection.replay,BudgetProjection.replayed,BudgetProjection.acceptedBytes,
      mem,Option.bind_some,pass,Option.map_some,Option.bind_some,eq]
    exact Option.some_ne_none _
  · intro ok
    obtain ⟨_,_,o,⟨t,h,d⟩,mem,pass,_⟩ := BudgetProjection.replay_stop family obs c ok
    exact ⟨o,t,h,d,mem,front_of_verify pass⟩

/-- This direction uses no structural availability assumption. If replay
returned at all, it is pinned to the independently evaluated outer reader
on the stopped input, for every supported width and fallback. -/
theorem stop_projection (width : 32 ≤ bits) (bad : Adapter.Reader) (c : C)
    (ok : BudgetProjection.replay family obs c ≠ none) :
    BudgetProjection.replay family obs c = project bits bad (stopInput family c).wire := by
  obtain ⟨_,stop,o,⟨t,h,d⟩,_,pass,eq⟩ := BudgetProjection.replay_stop family obs c ok
  obtain ⟨_,_,_,_,_,_,_,_,bytes,_,pairEq,_⟩ :=
    HistoryRead.correspondence width bad (BudgetProjection.checked pass).1
  rw [stop] at bytes
  have actual : V33.NativeRoute.Release.output bits bad (stopInput family c).wire =
      some o.call.core := bytes
  rw [project,actual,Option.bind_some,pairEq]
  exact eq

/-- Neither cover has a replay result in its definition. The first
tests structural availability and the two independent readback exits.
The second compares an arbitrary delivery only with the machine reader. -/
def absent (cs : Finset C) : Finset C :=
  cs.filter fun c => ¬ Ready family obs c

def offReader (bits : Nat) (bad : Adapter.Reader) (cs : Finset C)
    (result : C → Result) : Finset C :=
  cs.filter fun c => result c ≠ project bits bad (stopInput family c).wire

theorem cover (width : 32 ≤ bits) (bad : Adapter.Reader) (cs : Finset C)
    (result : C → Result) :
    ReceiptCoverage.DeliveryCover cs result (BudgetProjection.replay family obs)
      (absent family obs cs) (offReader family bits bad cs result) := by
  constructor
  · intro c hc _ outside
    apply (ready_iff family obs c).mp
    exact Classical.byContradiction fun no => outside (mem_filter.mpr ⟨hc,no⟩)
  · intro c hc _ ok outside
    rw [stop_projection family obs width bad c ok]
    exact Classical.byContradiction fun ne => outside (mem_filter.mpr ⟨hc,ne⟩)

/-- Exact, not merely an upper bound. Failed and abandoned coins remain
in cs. A reported return with both discrepancies is charged just once. -/
theorem errors_exact (width : 32 ≤ bits) (bad : Adapter.Reader) (cs : Finset C)
    (result : C → Result) :
    BudgetProjection.errors family obs cs result =
      (ReceiptCoverage.exceptionUnion cs result (absent family obs cs)
        (offReader family bits bad cs result)).card := by
  rw [BudgetProjection.errors_eq]
  congr 1
  ext c
  rw [mem_filter,ReceiptCoverage.mem_exceptionUnion]
  constructor
  · rintro ⟨hc,ret,ne⟩
    refine ⟨hc,ret,?_⟩
    by_cases ready : Ready family obs c
    · right
      rw [stop_projection family obs width bad c ((ready_iff family obs c).mp ready)] at ne
      exact mem_filter.mpr ⟨hc,ne⟩
    · exact .inl (mem_filter.mpr ⟨hc,ready⟩)
  · rintro ⟨hc,ret,why⟩
    refine ⟨hc,ret,?_⟩
    intro eq
    have live : BudgetProjection.replay family obs c ≠ none := eq ▸ ret
    rcases why with no | badRead
    · exact (mem_filter.mp no).2 ((ready_iff family obs c).mpr live)
    · exact (mem_filter.mp badRead).2
        (eq.trans (stop_projection family obs width bad c live))

/-- An optional, independently supplied wire for each external coin.
Only the deployed reader semantics and byte decoder define this result.
There is no filtering by the presence or success of CPU evidence. -/
def onWires (bits : Nat) (bad : Adapter.Reader) (sent : C → Option Buf) (c : C) : Result :=
  (sent c).bind (project bits bad)

/-- Drop even the comparison with the public reader when using the
source-level semantics on independently supplied wires. A wire mismatch
is a conservative cover, not a claim that the returned pairs differ. -/
theorem wire_cover (width : 32 ≤ bits) (bad : Adapter.Reader)
    (cs : Finset C) (sent : C → Option Buf) :
    ReceiptCoverage.DeliveryCover cs (onWires bits bad sent) (BudgetProjection.replay family obs)
      (absent family obs cs)
      (cs.filter fun c => sent c ≠ some (stopInput family c).wire) := by
  constructor
  · exact (cover family obs width bad cs (onWires bits bad sent)).present
  · intro c hc _ ok outside
    have same : sent c = some (stopInput family c).wire :=
      Classical.byContradiction fun ne => outside (mem_filter.mpr ⟨hc,ne⟩)
    rw [stop_projection family obs width bad c ok,onWires,same,Option.bind_some]

/-- If the sender emits the stopped input or nothing, the only debit
is the exact set of returned coins failing the structural certificate.
The sender need not send on every coin, or on every eligible one. -/
theorem exact_sender (width : 32 ≤ bits) (bad : Adapter.Reader)
    (cs : Finset C) (sent : C → Option Buf)
    (input : ∀ c ∈ cs, ∀ w, sent c = some w → w = (stopInput family c).wire) :
    BudgetProjection.errors family obs cs (onWires bits bad sent) =
      (cs.filter fun c => onWires bits bad sent c ≠ none ∧ ¬ Ready family obs c).card := by
  rw [errors_exact family obs width bad]
  congr 1
  ext c
  rw [mem_filter,ReceiptCoverage.mem_exceptionUnion]
  constructor
  · rintro ⟨hc,ret,why⟩
    refine ⟨hc,ret,?_⟩
    rcases why with no | disagree
    · exact (mem_filter.mp no).2
    · have neq := (mem_filter.mp disagree).2
      cases hs : sent c with
      | none =>
        rw [onWires,hs,Option.bind_none] at ret
        exact (ret rfl).elim
      | some w =>
        rw [onWires,hs,Option.bind_some,input c hc w hs] at neq
        exact (neq rfl).elim
  · rintro ⟨hc,ret,no⟩
    exact ⟨hc,ret,.inl (mem_filter.mpr ⟨hc,no⟩)⟩

/-- The public ticket is fixed by the replay, including the actual parent
hit. No wire supplied by an independent sender is inspected in this lemma. -/
theorem stop_public (c : C) (ok : BudgetProjection.replay family obs c ≠ none) :
    let x := stopInput family c
    parent x ∧ BudgetProjection.replay family obs c =
      some (regs key,regs (outputStatement x.batch)) := by
  intro x
  obtain ⟨_,stop,o,⟨t,h,d⟩,_,pass,eq⟩ := BudgetProjection.replay_stop family obs c ok
  have f := (front_of_verify pass).1
  have hit := (transaction f.batch f.site).2.2.2
  obtain ⟨_,_,fields,_,_,_,_,_,_,_,_,pairEq,_⟩ :=
    HistoryRead.correspondence (bits := 32) le_rfl (fun _ => 0)
      (BudgetProjection.checked pass).1
  unfold inputAt at hit
  rw [stop] at hit fields
  rw [← fields] at pairEq
  exact ⟨hit,eq.trans (congrArg some pairEq)⟩

/-- A second wire may carry the same public ticket. A change of wire is
an issue for provenance but is not by itself a pair discrepancy. -/
def carrierExit (bits : Nat) (bad : Adapter.Reader) (x : Input K) (w : Buf) : Prop :=
  w ≠ x.wire ∧
    (V33.NativeRoute.Release.accepts bits bad w (typed (receiptId x.batch)) ≠ true ∨
      ∃ u : ReleaseStream.Trace,
        checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
          keccak w (typed (receiptId x.batch)) u ∧
        Different keccak u.answer (regs key) (regs (outputStatement x.batch)))

theorem other_wire (width : 32 ≤ bits) (bad : Adapter.Reader) (c : C) (w : Buf)
    (ok : BudgetProjection.replay family obs c ≠ none)
    (diff : project bits bad w ≠ BudgetProjection.replay family obs c) :
    carrierExit bits bad (stopInput family c) w := by
  let x := stopInput family c
  have ne : w ≠ x.wire := by
    intro e
    rw [e] at diff
    exact diff (stop_projection family obs width bad c ok).symm
  refine ⟨ne,?_⟩
  by_cases pass : V33.NativeRoute.Release.accepts bits bad w (typed (receiptId x.batch)) = true
  · obtain ⟨u,src⟩ := (V33.NativeRoute.Release.accepts_iff width bad w _).mp pass
    have pub := (stop_public family obs c ok).2
    have bytes := V33.NativeRoute.Release.payload_of_checked width bad src
    rw [V33.NativeRoute.copy_exact] at bytes
    have abi : payload (regs key) (regs (outputStatement x.batch)) = queryBytes x.batch :=
      V33.Guest.abi_input _ _
    right
    refine ⟨u,src,?_,?_⟩
    · intro same
      obtain ⟨idEq,claimEq⟩ := payload_eq same
      rw [project,bytes,Option.bind_some,decode_payload,idEq,claimEq] at diff
      exact diff pub.symm
    · change keccak (payload u.answer.digest u.answer.statement) =
        keccak (payload (regs key) (regs (outputStatement x.batch)))
      rw [abi]
      exact (Boundary.ofFn_eq (List.cons.inj src.2.2).2).symm
  · exact .inl pass

/-- A cover at the two actual interfaces. It uses no comparison of
delivered results to replay results in either set. The first disjunct
inside carrierExit is impossible on a Located input by attachment. -/
theorem carrier_cover (width : 32 ≤ bits) (bad : Adapter.Reader)
    (cs : Finset C) (sent : C → Option Buf) :
    ReceiptCoverage.DeliveryCover cs (onWires bits bad sent) (BudgetProjection.replay family obs)
      (absent family obs cs)
      (cs.filter fun c => ∃ w, sent c = some w ∧
        carrierExit bits bad (stopInput family c) w) := by
  constructor
  · exact (cover family obs width bad cs (onWires bits bad sent)).present
  · intro c hc reported ok outside
    cases hs : sent c with
    | none =>
      rw [onWires,hs,Option.bind_none] at reported
      exact (reported rfl).elim
    | some w =>
      rw [onWires,hs,Option.bind_some]
      exact Classical.byContradiction fun diff =>
        outside (mem_filter.mpr ⟨hc,w,hs,other_wire family obs width bad c w ok diff⟩)

/-- Specialization to an identified publication. The trace in the
disagreement is the one at this input, even when a different position
has the same id. This lemma compares results, not invocation identities. -/
theorem located_disagreement (width : 32 ≤ bits) (c : C)
    (ok : BudgetProjection.replay family obs c ≠ none)
    (loc : Located bits env archive (stopInput family c) pos)
    (diff : project bits env.bad pos.item.wire ≠ BudgetProjection.replay family obs c) :
    let x := stopInput family c
    pos.item.wire ≠ x.wire ∧
      ∃ u : ReleaseStream.Trace,
        checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
          keccak pos.item.wire (typed (receiptId x.batch)) u ∧
        Different keccak u.answer (regs key) (regs (outputStatement x.batch)) := by
  obtain ⟨ne,other⟩ := other_wire family obs width env.bad c pos.item.wire ok diff
  exact ⟨ne,other.resolve_left (fun rejected => rejected (attachment loc).2.2)⟩

/-- The concrete typed-preimage event on the supplied wire. It does not
mention CPU availability, the replay result, or a comparison of wires. -/
def differentAt (sent : C → Option Buf) (c : C) : Prop :=
  ∃ w u, sent c = some w ∧
    checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan keccak w
      (typed (receiptId (stopInput family c).batch)) u ∧
    Different keccak u.answer (regs key)
      (regs (outputStatement (stopInput family c).batch))

theorem checked_pair (width : 32 ≤ bits) (bad : Adapter.Reader) {w tag : Buf}
    (src : checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      keccak w tag tr) :
    project bits bad w = some (pair tr) := by
  have ret := V33.NativeRoute.Release.payload_of_checked width bad src
  rw [V33.NativeRoute.copy_exact] at ret
  rw [project,ret,Option.bind_some]
  exact decode_payload _ _

/-- Exact debit for independently supplied, position-backed publications.
The sender may omit a coin. It need not supply the CPU candidate wire.
An origin at the right public input is required for each supplied wire.
No CPU success, pair agreement or upper bound on either exit is assumed. -/
theorem published_exact (width : 32 ≤ bits) (env : V33.NativeRoute.History.Policy)
    (cs : Finset C) (sent : C → Option Buf)
    (archives : C → List V33.NativeRoute.History.Carrier)
    (origin : ∀ c ∈ cs, ∀ w, sent c = some w →
      ∃ p, Located bits env (archives c) (stopInput family c) p ∧ p.item.wire = w) :
    BudgetProjection.errors family obs cs (onWires bits env.bad sent) =
      (cs.filter fun c => sent c ≠ none ∧
        (¬ Ready family obs c ∨ differentAt family sent c)).card := by
  rw [BudgetProjection.errors_eq]
  congr 1
  ext c
  rw [mem_filter,mem_filter]
  constructor
  · rintro ⟨hc,reported,neq⟩
    cases hs : sent c with
    | none =>
      rw [onWires,hs,Option.bind_none] at reported
      exact (reported rfl).elim
    | some w =>
      refine ⟨hc,Option.some_ne_none _,?_⟩
      by_cases ready : Ready family obs c
      · obtain ⟨p,loc,same⟩ := origin c hc w hs
        rw [onWires,hs,Option.bind_some,← same] at neq
        obtain ⟨_,u,src,diff⟩ := located_disagreement family obs width c
          ((ready_iff family obs c).mp ready) loc neq
        exact .inr ⟨p.item.wire,u,hs.trans (congrArg some same.symm),src,diff⟩
      · exact .inl ready
  · rintro ⟨hc,sentHere,reason⟩
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr sentHere)
    obtain ⟨p,loc,same⟩ := origin c hc w hw
    have pass := (attachment loc).2.2
    rw [same] at pass
    obtain ⟨u,src⟩ := (V33.NativeRoute.Release.accepts_iff width env.bad w _).mp pass
    have reported : onWires bits env.bad sent c ≠ none := by
      rw [onWires,hw,Option.bind_some,checked_pair width env.bad src]
      exact Option.some_ne_none _
    refine ⟨hc,reported,?_⟩
    intro eq
    have live : BudgetProjection.replay family obs c ≠ none := eq ▸ reported
    rcases reason with missing | different
    · exact missing ((ready_iff family obs c).mpr live)
    · obtain ⟨z,v,hz,parsed,diff⟩ := different
      have pub := eq.trans (stop_public family obs c live).2
      rw [onWires,hz,Option.bind_some,checked_pair width env.bad parsed] at pub
      have equal := Option.some.inj pub
      exact diff.1 (congrArg (fun pr : Digest × Digest => payload pr.1 pr.2) equal)

#print axioms Site
#print axioms site_iff
#print axioms parent
#print axioms transaction
#print axioms Position
#print axioms Located
#print axioms locate
#print axioms attachment
#print axioms atWire
#print axioms project
#print axioms pair
#print axioms decode_payload
#print axioms project_exact
#print axioms Selected
#print axioms select
#print axioms select_bytes
#print axioms from_site
#print axioms from_submission
#print axioms outer_link
#print axioms same_stream
#print axioms inputAt
#print axioms Front
#print axioms copied
#print axioms clash
#print axioms front_selected
#print axioms front_value
#print axioms verify_of_front
#print axioms front_of_verify
#print axioms verify_iff
#print axioms return_cases
#print axioms archive_join
#print axioms stopInput
#print axioms Ready
#print axioms ready_iff
#print axioms stop_projection
#print axioms absent
#print axioms offReader
#print axioms cover
#print axioms errors_exact
#print axioms onWires
#print axioms wire_cover
#print axioms exact_sender
#print axioms stop_public
#print axioms carrierExit
#print axioms other_wire
#print axioms carrier_cover
#print axioms located_disagreement
#print axioms differentAt
#print axioms checked_pair
#print axioms published_exact

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OuterDelivery
end
