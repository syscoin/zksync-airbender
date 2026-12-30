import NativeWorkGuestCycles
import NativeWorkFixedExecution

/-!
FF09. Join a post-base64 CLI observation to the selected App and the
published return. The App cycle count includes the first stationary
instruction. Compare it with proof.json's program_cycles. The artifact's
cycles field belongs to the final recursive stage.
The proof and work projections are taken from the pair visible after
rename. Native export and the settlement transaction are separate reads.

Sources at ac2ddba5c1c1e7d0a9b5682981ed896dc72a1a1c
* tools/cli/src/main.rs 338–370, 488–511 and work_audit.rs 23–73
* prover_pipeline/src/lib.rs 1419–1442, 1539–1555 and work_history.rs
* tools/cli/src/native_export.rs 43–99

Usage
* replay checks the public input and emits the guest input plus cycle count.
* selectSite reconstructs the old record and normalized pending record.
* validate performs the whole selected return check. validate_exact relates
  it to check, whose final call uses the original FixedInputs.checkReturn.
* application, artifact and certificate consume validate success directly.
  Use validate_exact and settlement for the positive transaction projection.

The public sample exercises replay. No proof, deployment, database
or transaction is supplied by it. The checks neither authenticate the
observations nor establish a Rust/JIT refinement or storage durability.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestPublication
open V33.Guest V33.NativeRoute.Finalized
open NativeChain (blank)
open NativeChain.Boundary (Hash)
open NC4.Sparse (wordsOf bytesOf)
open WorkView WorkStops.CPU
open FixedExecution (App Bound Engine Image Past State Phase)
attribute [local irreducible] GuestSample.check GuestCycles.execute
  GuestRun.step V33.Group4.Guest.accepts V33.Guest.keccak outputBytes out inputBytes
  V33.Pinned.digest ReleaseReadback.model
variable {C B K A D : Type}

/-- sample.tape is the actual decoded CLI buffer at dispatch. The three
profile flags and the plain-run check are taken from the resolved config.
The limit is a replay cap chosen before the scan. -/
structure Command (C : Type) where
  scope : Nat
  config : FixedExecution.Config C
  id : BitVec 64
  loaded : Image
  limit : Nat
  sample : GuestSample.Input

structure Run where
  guest : GuestInput.Data
  cycles : Nat
  result : GuestSample.Report

def replay (q : Command C) : Option Run := do
  if q.config.ok then
    let g ← ReleaseChecks.load q.loaded.bin q.loaded.text q.limit q.sample.tape
    let (n,x) ← GuestCycles.execute (GuestRun.compile g.val.image) g.val.text
      g.val.budget q.sample
    some ⟨g.val,n,x⟩
  else none

variable {q : Command C} {r : Run}

theorem source (ok : replay q = some r) :
    q.config.ok = true ∧ r.guest.image = q.loaded.bin ∧ r.guest.text = q.loaded.text ∧
    r.guest.budget = q.limit ∧ r.guest.raw = q.sample.tape ∧
    (FixedExecution.Tape.json q.sample.tape).words = some r.guest.tape ∧
    GuestCycles.execute (GuestRun.compile r.guest.image) r.guest.text r.guest.budget
      q.sample = some (r.cycles,r.result) := by
  unfold replay at ok
  split at ok
  · rename_i cfg
    obtain ⟨g,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨n,x⟩,run,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    obtain ⟨hi,ht,cap,tape,bytes⟩ := ReleaseChecks.load_binding read
    exact ⟨cfg,hi,ht,cap,tape,(FixedExecution.json_exact ..).mpr bytes.symm,run⟩
  · contradiction

theorem sample (ok : replay q = some r) :
    GuestSample.check r.guest.image q.sample = some r.result ∧
    inputBytes r.result.b = q.sample.preimage ∧ out r.result.b = q.sample.fields ∧
    outputBytes r.result.b = q.sample.host ∧ q.sample.registers = q.sample.host ∧
    r.result.b.firstTime = Metadata.wireTime r.result.f ∧
    r.result.b.lastTime = Metadata.wireTime r.result.f := by
  obtain ⟨_,_,_,_,_,_,run⟩ := source ok
  have fields := (GuestCycles.verified run).1
  obtain ⟨_,packed,pre,rest⟩ := GuestSample.exact_data fields
  exact ⟨fields,pre,packed,rest⟩

/-- The first stationary step and the trace use exactly the tape of the
guest input. The initial budget and the observed cycle count need not agree. -/
theorem executed (ok : replay q = some r) :
    let g := r.guest
    let c := GuestRun.compile g.image
    0 < r.cycles ∧ r.cycles ≤ q.limit ∧
    GuestInput.runs g (regs (outputStatement r.result.b)) ∧
    ∃ u, GuestCycles.Stopped c (GuestRun.start g.tape) r.cycles u ∧
      Exit.run r.cycles (Exit.boot g.image g.tape) = some (GuestRun.view g.image u) ∧
      Exit.fullOutput (GuestRun.view g.image u) r.result.b ∧ u.tape = [] := by
  obtain ⟨_,_,_,cap,raw,_,run⟩ := source ok
  obtain ⟨_,pos,le,_,ws,u,dec,first,ran,done,empty⟩ := GuestCycles.verified run
  rw [← raw,r.guest.decoded,Option.some.injEq] at dec
  subst ws
  exact ⟨pos,le.trans_eq cap,⟨r.cycles,_,le,ran,done⟩,u,first,ran,done,empty⟩

/-- Complete projection of one u256 ABI word, without a hash inverse. -/
private def hashWord (s : Scalar) : Hash := GuestSample.digest (scalar s) 0
private def narrow (s : Scalar) := BitVec.ofNat 64 s.toNat

private theorem hash_word (h : Hash) : hashWord (V33.NativeRoute.uint h) = h := by
  unfold hashWord scalar word
  rw [V33.NativeRoute.uint_bytes]
  funext i
  have bound : i.val < (List.ofFn h).length := by rw [List.length_ofFn]; exact i.isLt
  simp only [GuestSample.digest,Nat.zero_add,List.getElem?_eq_getElem bound,
    List.getElem_ofFn,Option.getD_some]

private theorem narrow_wide (n : BitVec 64) : narrow (wide n) = n := by
  rw [narrow,widen,BitVec.ofNat_toNat]; simp

/-- Separate the old record from the versioned tuple in the actual
singleton call. The complete call is checked again before admission. -/
def readOld (d : Address) (id : BitVec 64) (call : Buf) : Option Stored := do
  let payload ← payloadFrom d (wide id) (wide id) call
  let (xs,_) ← readMany 22 payload.tail
  match xs with
  | n :: s :: _ :: l :: p :: dep :: logs :: _ :: com :: _ =>
    some ⟨narrow n,hashWord s,narrow l,hashWord p,hashWord dep,hashWord logs,hashWord com⟩
  | _ => none

theorem read_old (d : Address) (old next : Stored) :
    readOld d next.number (proveCall d old next) = some old := by
  have data : readMany 22 (body (tuple old next)) = some (tuple old next,[]) :=
    many_iff.mpr ⟨rfl,(List.append_nil _).symm⟩
  unfold readOld
  rw [V33.NativeRoute.Finalized.envelope d old next]
  simp only [Option.bind_eq_bind,Option.bind_some,proofPayload,List.tail_cons,data]
  simp only [tuple,fields,List.cons_append,List.nil_append,narrow_wide,hash_word]

/-- The optional upgrade is represented by its exact on-wire hash.
Absence and an explicitly present zero hash have the same encoding. -/
def pending (id : BitVec 64) (b : Batch) : Pending :=
  ⟨id,b.next,b.firstTime,b.lastTime,b.da,narrow b.countL1,narrow b.countL2,
    b.priority,b.logs,some b.upgrade,b.interop⟩

def fitsBatch (b : Batch) : Bool :=
  decide (wide (narrow b.countL1) = b.countL1 ∧ wide (narrow b.countL2) = b.countL2)

theorem reconstructed {old : Stored} {b : Batch} (id : BitVec 64)
    (prior : old.state = b.prior) (fits : fitsBatch b = true) :
    guestBatch old (pending id b) = b := by
  obtain ⟨l1,l2⟩ := of_decide_eq_true fits
  simp only [guestBatch,pending,Option.getD_some,prior,l1,l2]

theorem pending_stored (old : Stored) (p : Pending) :
    intoStored (pending p.number (guestBatch old p)) = intoStored p ∧
    packedOutput (pending p.number (guestBatch old p)) = packedOutput p := by
  simp only [pending,guestBatch,narrow_wide,intoStored,packedOutput,Option.getD_some,and_self]

/-- The expected deployment is explicit. Calldata supplies the stored
tuple, the sample supplies the pending fields and the actual batch ID is
checked against the singleton range. No second typed batch is accepted. -/
structure Site where
  db : V33.NativeRoute.Index
  ctx : V33.NativeRoute.Context
  addresses : Deployment
  calldata : Buf

def selectSite (q : Command C) (r : Run) (s : Site) : Option (Bound C) := do
  let old ← readOld s.addresses.diamond q.id s.calldata
  let p := pending q.id r.result.b
  if fitsBatch r.result.b = true ∧ List.ofFn old.state = List.ofFn r.result.b.prior ∧
      s.addresses.diamond ≠ 0 ∧ s.calldata = proveCall s.addresses.diamond old (intoStored p)
  then
    FixedExecution.bind ⟨s.db,s.ctx,old,p,q.limit⟩ q.scope q.config q.id q.loaded
      (.json q.sample.tape)
  else none

variable {s : Site} {b : Bound C}

private theorem guest_ext {x y : GuestInput.Data} (bin : x.image = y.image)
    (text : x.text = y.text) (cap : x.budget = y.budget) (raw : x.raw = y.raw) :
    x = y := by
  have tape := x.decoded
  rw [raw,y.decoded,Option.some.injEq] at tape
  cases x
  cases y
  dsimp only at bin text cap raw tape
  subst_vars
  rfl

structure Binding (q : Command C) (r : Run) (s : Site) (b : Bound C) : Prop where
  guest : b.guest = r.guest
  app : b.app = ⟨q.scope,q.config,q.id,q.loaded,r.guest.tape⟩
  database : b.site.db = s.db
  context : b.site.ctx = s.ctx
  cap : b.site.budget = q.limit
  old : readOld s.addresses.diamond q.id s.calldata = some b.site.old
  next : b.site.pending = pending q.id r.result.b
  call : s.calldata = proveCall s.addresses.diamond b.site.old (intoStored b.site.pending)
  eligible : V33.NativeRoute.Finalized.eligible s.addresses.diamond b.site.old b.site.pending
  fields : guestBatch b.site.old b.site.pending = r.result.b

theorem binding (run : replay q = some r) (ok : selectSite q r s = some b) : Binding q r s b := by
  obtain ⟨_,bin,text,cap,raw,_,_⟩ := source run
  unfold selectSite at ok
  obtain ⟨old,read,h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at h
  split at h
  · rename_i checks
    obtain ⟨fits,state,nz,call⟩ := checks
    obtain ⟨ws,app,site,bytes,_,_⟩ := FixedExecution.admission b h
    have tape := (FixedExecution.json_exact q.sample.tape _).mp ws
    have eq : b.guest = r.guest := by
      apply guest_ext
      · rw [b.binary,app,bin]
      · rw [b.text,app,text]
      · rw [b.limit,site,cap]
      · rw [bytes,raw,tape]
    rw [eq] at app
    have adj := b.consecutive
    rw [app,site] at adj
    constructor
    · exact eq
    · exact app
    · rw [site]
    · rw [site]
    · rw [site]
    · rw [site]; exact read
    · rw [site]
    · rw [site]; exact call
    · rw [site]; exact ⟨nz,adj⟩
    · rw [site]; exact reconstructed q.id (NativeChain.Boundary.ofFn_eq state) fits
  · contradiction

/-- Exact domain of the call decoder relative to the two independent
sample preimages. This is also completeness for a missing upgrade or a
present zero upgrade. No digest equality is used to recover the fields. -/
theorem site_iff (run : replay q = some r) :
    (selectSite q r s).isSome = true ↔
      ∃ old next, q.id = next.number ∧ eligible s.addresses.diamond old next ∧
        s.calldata = proveCall s.addresses.diamond old (intoStored next) ∧
        inputBytes (guestBatch old next) = q.sample.preimage ∧
        out (guestBatch old next) = q.sample.fields := by
  obtain ⟨fields,pre,packed,_⟩ := sample run
  constructor
  · intro hit
    obtain ⟨b,ok⟩ := Option.isSome_iff_exists.mp hit
    have a := binding run ok
    exact ⟨b.site.old,b.site.pending,by rw [a.next];rfl,a.eligible,a.call,
      by rw [a.fields,pre],by rw [a.fields,packed]⟩
  · rintro ⟨old,next,id,⟨nz,adj⟩,call,prem,outs⟩
    have eq := GuestSample.unique fields (guestBatch old next) prem outs
    obtain ⟨cfg,bin,text,_,_,tape,_⟩ := source run
    have fit : fitsBatch (guestBatch old next) = true := by
      simp only [fitsBatch,guestBatch,narrow_wide,and_self,decide_true]
    have dec : readOld s.addresses.diamond q.id s.calldata = some old := by
      rw [id,call]
      exact read_old s.addresses.diamond old (intoStored next)
    have image := r.guest.inventory
    rw [bin,text] at image
    unfold selectSite
    rw [dec,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    split
    · rw [FixedExecution.bind_iff]
      exact ⟨Option.isSome_iff_exists.mpr ⟨_,tape⟩,cfg,rfl,adj.trans (congrArg BitVec.toNat id.symm),image⟩
    · rename_i fail
      apply False.elim
      apply fail
      rw [eq,id,(pending_stored old next).1]
      exact ⟨fit,rfl,nz,call⟩

/-- Eliminate FixedExecution.guest_run's segment, job equality, input
equality and separate step bound. Neither a verifier nor a receipt is
needed to derive the selected application's execution. -/
theorem selected (run : replay q = some r) (ok : selectSite q r s = some b) :
    let j := (FixedExecution.selection b).batch
    j = r.result.b ∧ inputBytes j = q.sample.preimage ∧ out j = q.sample.fields ∧
    GuestInput.runs b.guest (regs (outputStatement j)) ∧
    Boot.InputExecution b.app.loaded.bin b.app.loaded.text r.cycles q.sample.tape j := by
  have link := binding run ok
  obtain ⟨_,hi,ht,_,_,_,hit⟩ := source run
  obtain ⟨_,pre,packed,_⟩ := sample run
  obtain ⟨_,_,runs,_⟩ := executed run
  have exec := (GuestCycles.verified hit).2.2.2.1
  change Boot.InputExecution r.guest.image r.guest.text r.cycles q.sample.tape r.result.b at exec
  rw [hi,ht] at exec
  dsimp only [FixedExecution.selection]
  rw [link.fields,link.guest,link.app]
  exact ⟨rfl,pre,packed,runs,exec⟩

/-- Use the successful GuestCycles run to check just the two relevant
fields of proof.json and the label of work.json. No narrowing of the
count, and no use of the recursive proof's final cycle count. -/
structure Labels where
  proofId : BitVec 64
  workId : BitVec 64
  programCycles : BitVec 64

def matchesLabels (q : Command C) (r : Run) (l : Labels) : Bool :=
  decide (l.proofId = q.id ∧ l.workId = q.id ∧ l.programCycles.toNat = r.cycles)

variable {l : Labels}

theorem cycles (run : replay q = some r) (same : matchesLabels q r l = true) :
    let g := r.guest
    let c := GuestRun.compile g.image
    l.proofId = q.id ∧ l.workId = q.id ∧ l.programCycles.toNat ≤ q.limit ∧
    ∃ u, GuestCycles.Stopped c (GuestRun.start g.tape) l.programCycles.toNat u ∧
      Exit.run l.programCycles.toNat (Exit.boot g.image g.tape) = some (GuestRun.view g.image u) ∧
      Exit.fullOutput (GuestRun.view g.image u) r.result.b ∧ u.tape = [] := by
  obtain ⟨proof,work,count⟩ := of_decide_eq_true same
  obtain ⟨_,le,_,done⟩ := executed run
  rw [count]
  exact ⟨proof,work,le,done⟩

section Dispatch
open FixedExecution (Event Op drive interpret initial pipeline driver request Chain Reached atView)

variable {app : App C} {m : Engine B K A} {pre : Past} {z : State B} {row : FixedExecution.Row B}

/-- Provenance of one completed row inside this actual execution prefix. -/
def Issued (app : App C) (m : Engine B K A) (pre : Past) (row : FixedExecution.Row B) : Prop :=
  ∃ p more, pre = more ++ p ∧ Reached (driver app m) p ∧ .prove ∈ m.code p ∧
    m.prove p (request app m.fsv row.task) = some (row.product,some row.endpoint)

private def finalEvent : Event B → Bool
  | .finish _ => true
  | _ => false

private theorem no_finish (z : State B) (es : List (Event B))
    (quiet : es.any finalEvent = false) : (drive z es).frames = z.frames := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
    rw [List.any_cons,Bool.or_eq_false_iff] at quiet
    rw [drive,List.foldl_cons]
    refine (ih _ quiet.2).trans ?_
    have h := quiet.1
    simp only [FixedExecution.step]
    split <;> first | rfl | contradiction

private theorem emitted (app : App C) (m : Engine B K A) (pre : Past) (z : State B) (op : Op)
    (row : FixedExecution.Row B) (hit : row ∈ (drive z (FixedExecution.emit app m pre z.phase op)).frames) :
    row ∈ z.frames ∨ op = .prove ∧
      m.prove pre (request app m.fsv row.task) = some (row.product,some row.endpoint) := by
  by_cases quiet : (FixedExecution.emit app m pre z.phase op).any finalEvent = false
  · exact .inl ((no_finish _ _ quiet) ▸ hit)
  cases op <;> simp only [FixedExecution.emit] at quiet hit
  all_goals try exact False.elim (quiet rfl)
  all_goals try (split at quiet <;> first | exact False.elim (quiet rfl) | (split at quiet <;> exact False.elim (quiet rfl)))
  case prove =>
    cases z with
    | mk phase rs =>
      dsimp only at quiet hit ⊢
      cases phase <;> try exact False.elim (quiet rfl)
      rename_i task
      cases h : m.prove pre (request app m.fsv task) with
      | none => simp [h,finalEvent] at quiet
      | some v =>
        obtain ⟨product,endpoint⟩ := v
        cases endpoint with
        | none => simp [h,finalEvent] at quiet
        | some e =>
          simp only [h] at hit
          change row ∈ (⟨task,product,e⟩ : FixedExecution.Row B) :: rs at hit
          rcases List.mem_cons.mp hit with eq|old
          · subst row
            exact .inr ⟨rfl,h⟩
          · exact .inl old

private theorem interpreted {ops : List Op}
    (here : Reached (driver app m) pre) (sub : ∀ op ∈ ops, op ∈ m.code pre)
    (old : ∀ y ∈ z.frames, Issued app m pre y)
    (hit : row ∈ (interpret app m pre z ops).frames) : Issued app m pre row := by
  induction ops generalizing z with
  | nil => exact old _ hit
  | cons op ops ih =>
    refine ih (z := drive z (FixedExecution.emit app m pre z.phase op))
      (fun o h => sub o (List.mem_cons_of_mem _ h)) ?_ hit
    intro y hy
    rcases emitted _ _ _ _ _ _ hy with prev|⟨rfl,got⟩
    · exact old _ prev
    · exact ⟨pre,[],rfl,here,sub _ (List.mem_cons_self ..),got⟩

theorem issued (here : Reached (driver app m) pre)
    (hit : row ∈ (pipeline app m pre).frames) : Issued app m pre row := by
  induction here generalizing row with
  | start =>
    exact interpreted (z := initial) .start (fun _ h => h) (by simp [initial]) hit
  | @next p stage u old pick halt ih =>
    refine interpreted (z := pipeline app m p) (.next old pick halt) (fun _ h => h) ?_ hit
    intro y hy
    obtain ⟨v,more,eq,path,op,got⟩ := ih hy
    exact ⟨v,stage.close u :: more,congrArg (List.cons (stage.close u)) eq,path,op,got⟩

private theorem first_row {rows : List (FixedExecution.Row B)} (chain : Chain rows) (has : rows ≠ []) :
    ∃ y ys, rows.reverse = y :: ys ∧ y.task = .app := by
  induction chain with
  | nil => contradiction
  | @cons rs y _ edge ih =>
    by_cases empty : rs = []
    · subst rs
      exact ⟨y,[],rfl,(Phase.proving.inj edge).symm⟩
    obtain ⟨u,us,h,t⟩ := ih empty
    exact ⟨u,us ++ [y],by rw [List.reverse_cons,h,List.cons_append],t⟩

/-- The first published frame is issued by the actual configured prove
handler at an earlier or equal reached prefix of this same pipeline. -/
theorem dispatch (run : replay q = some r) (ok : selectSite q r s = some b)
    (m : Engine B K A) (seen : Seen Request) {fs : List Buf}
    (frames : FixedExecution.sameFrames b (driver b.app m) seen fs = true)
    (candidate : FixedInputs.status (FixedExecution.selection b)
      (FixedExecution.compile (driver b.app m)) seen = .candidate) :
    ∃ pre x xs, Reached (driver b.app m) pre ∧
      (atView (driver b.app m) seen).state = pipeline b.app m pre ∧
      (pipeline b.app m pre).frames.reverse = x :: xs ∧ x.task = .app ∧
      fs = (x :: xs).map (FixedExecution.Row.frame q.id) ∧
      ∃ p more, pre = more ++ p ∧ Reached (driver b.app m) p ∧ .prove ∈ m.code p ∧
        m.prove p ⟨q.id,q.loaded,.unrolledFullUnsigned,r.guest.tape⟩ =
          some (x.product,some x.endpoint) := by
  let d := driver b.app m
  obtain ⟨pre,path,e⟩ := FixedExecution.reached d d.count [] seen .start
  have eq : (atView d seen).state = pipeline b.app m pre :=
    e.trans (FixedExecution.pipeline_eq ..)
  obtain ⟨safe,_,_⟩ := FixedExecution.handoff b d seen
  obtain ⟨w,ws,_,_,_,last,_⟩ := FixedExecution.candidate b m seen candidate
  have chain := safe.1
  have nonempty : (atView d seen).state.frames ≠ [] := by rw [last]; simp
  rw [eq] at chain nonempty
  obtain ⟨x,xs,order,task⟩ := first_row chain nonempty
  have mem : x ∈ (pipeline b.app m pre).frames := by
    rw [← List.mem_reverse,order]; exact List.mem_cons_self ..
  obtain ⟨p,more,prior,reach,op,got⟩ := issued path mem
  have appEq := (binding run ok).app
  have list : fs = (atView d seen).state.frames.reverse.map (FixedExecution.Row.frame b.app.id) :=
    of_decide_eq_true frames
  rw [eq,order] at list
  have id : b.app.id = q.id := by rw [appEq]
  rw [id] at list
  rw [task,appEq] at got
  exact ⟨pre,x,xs,path,eq,order,task,list,p,more,prior,reach,op,got⟩

end Dispatch

/-- Minimal additional observations on top of the existing CPU capture.
Take proofId and programCycles from proof.json, workId, frames, pipeline
and files.counts from the same publication's work.json. Take wire from
the separate NC4 export and files.full and files.registers from its
verifier run. Core bytes, adapter calldata and reply are independent.
No second tape, typed old/pending record, batch or guest is an input. -/
structure Publication (D : Type) where
  labels : Labels
  wire : Buf
  used : Bool
  attempts : List (Reservation.Attempt D)
  frames : List Buf
  files : ReleaseStream.Files
  pipeline : HistoryRead.Pipeline
  adapterInput : Buf
  adapterReply : Buf
  core : Buf

def observe (q : Command C) (s : Site) (b : Bound C) (y : Publication D) :
    HistoryRead.Observation D :=
  ⟨y.used,y.attempts,y.frames,y.files,y.pipeline,
    ⟨q.id,y.labels.proofId,y.labels.workId,q.sample.tape,b.site.old,b.site.pending,
      s.addresses,s.calldata,y.adapterInput,y.adapterReply,y.core⟩⟩

open FixedExecution (driver atView finalize selection)
variable {m : Engine B K A} {y : Publication D} {rs : List (Chronology.Record Request)}
  {p : Provider} {t : Reservation.Output D} {h : ReleaseStream.History} {d : ReleaseStream.Report}

/-- Stricter positive path for successful CLI publication. A failed marker
sync can still leave visible bytes. It is not reclassified as a clean
exit, nor does it disappear from the original history or cost model. -/
def publication (q : Command C) (r : Run) (b : Bound C) (m : Engine B K A)
    (rs : List (Chronology.Record Request)) (y : Publication D) : Bool :=
  let u := driver b.app m
  let v := Chronology.seen rs
  matchesLabels q r y.labels && FixedExecution.sameFrames b u v y.frames &&
    match (atView u v).state.phase with
    | .complete x => (m.exportProof (some (finalize b.app x))).wire == y.wire
    | _ => false

theorem published (ok : publication q r b m rs y = true) :
    let u := driver b.app m
    let v := Chronology.seen rs
    matchesLabels q r y.labels = true ∧ FixedExecution.sameFrames b u v y.frames = true ∧
    ∃ x, (atView u v).state.phase = .complete x ∧
      (m.exportProof (some (finalize b.app x))).wire = y.wire ∧
      (FixedInputs.finish (selection b) (FixedExecution.compile u) v).wire = y.wire := by
  intro u v
  unfold publication at ok
  dsimp only at ok
  obtain ⟨pair,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨labels,frames⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨labels,frames,?_⟩
  split at check
  · rename_i x phase
    have eq := beq_iff_eq.mp check
    refine ⟨x,phase,eq,?_⟩
    have wire := (FixedExecution.handoff b u v).2.2
    change FixedInputs.finish (selection b) (FixedExecution.compile u) v = _ at wire
    rw [wire]
    change (m.exportProof ((atView u v).state.phase.visible.map (finalize b.app))).wire = _
    rw [phase]
    exact eq
  · contradiction

/-- A physical byte gate usable without evaluating an oracle game. This
also compares the Core return against this particular verifier result. -/
def exported (q : Command C) (r : Run) (y : Publication D) : Option ReleaseStream.Report := do
  if matchesLabels q r y.labels then
    let d ← ReleaseStream.validate y.wire y.files r.result.b
    if d.value = y.core then some d else none
  else none

/-- Specification using the existing noncomputable return checker.
The executable implementation below is proved equal on all inputs. -/
noncomputable def check (q : Command C) (s : Site) (m : Engine B K A)
    (rs : List (Chronology.Record Request)) (p : Provider) (y : Publication D) := do
  let r ← replay q
  let b ← selectSite q r s
  if publication q r b m rs y then
    let (t,h,d) ← FixedInputs.checkReturn (selection b)
      (FixedExecution.compile (driver b.app m)) rs p (observe q s b y)
    some (r,b,t,h,d)
  else none

theorem checks (ok : check q s m rs p y = some (r,b,t,h,d)) :
    replay q = some r ∧ selectSite q r s = some b ∧ publication q r b m rs y = true ∧
    FixedInputs.checkReturn (selection b) (FixedExecution.compile (driver b.app m)) rs p
      (observe q s b y) = some (t,h,d) := by
  unfold check at ok
  obtain ⟨x,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,sel,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i pub
    obtain ⟨⟨ticket,hist,report⟩,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
    exact ⟨run,sel,pub,hit⟩
  · contradiction

private theorem claim {wire : Buf} {files : ReleaseStream.Files} {j : Batch}
    (pass : ReleaseStream.validate wire files j = some d) :
    d.pair = (regs key,regs (outputStatement j)) ∧
    files.registers = outputBytes j ++ List.ofFn key ∧ d.value = queryBytes j := by
  obtain ⟨yes,id,lo,_⟩ := ReleaseStream.validate_iff.mp pass
  have split : NativeChain.Boundary.payload d.tr.answer.digest d.tr.answer.statement =
      bytesOf (List.ofFn d.tr.answer.digest) ++ bytesOf (List.ofFn d.tr.answer.statement) :=
    List.flatMap_append
  rw [ReleaseStream.Report.value,V33.NativeRoute.copy_exact,split,
    List.drop_left' (V33.NativeRoute.digest_length _),outputBytes_eq,← regs_bytes] at lo
  have words := congrArg wordsOf lo
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes] at words
  have statement := NativeChain.Boundary.ofFn_eq (Option.some.inj words)
  have v := ReleaseStream.verified yes
  refine ⟨Prod.ext id statement,?_,?_⟩
  · rw [← NC4.Sparse.bytes_words v.parsed.output,v.output,V33.NativeRoute.raw,
      statement,id,outputBytes_eq]
    exact abi_input _ _
  · rw [ReleaseStream.Report.value,V33.NativeRoute.copy_exact,id,statement]
    exact abi_input _ _

/-- Compare an actual export even when no deployment or reservation
evidence is present. The guest upper bank must be zero, while the
native verifier upper bank must be the registered key. -/
theorem exported_run (run : replay q = some r) (ok : exported q r y = some d) :
    y.files.registers = q.sample.registers ++ List.ofFn key ∧
    y.core = List.ofFn key ++ q.sample.host ∧ HistoryRead.fromCore y.core = some d.pair ∧
    d.pair = (regs key,regs (outputStatement r.result.b)) ∧
    GuestInput.runs r.guest d.pair.2 ∧
    ∃ u, GuestCycles.Stopped (GuestRun.compile r.guest.image) (GuestRun.start r.guest.tape)
        y.labels.programCycles.toNat u ∧
      let v := GuestRun.view r.guest.image u
      Exit.run y.labels.programCycles.toNat (Exit.boot r.guest.image r.guest.tape) = some v ∧
      Exit.stopped v ∧ Exit.result v 10 = d.pair.2 ∧ Exit.result v 18 = blank ∧ v.input = [] := by
  unfold exported at ok
  split at ok
  · rename_i labels
    obtain ⟨e,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i seen
      cases Option.some.inj ok
      obtain ⟨pair,low,core⟩ := claim valid
      obtain ⟨_,_,_,host,reg,_⟩ := sample run
      obtain ⟨_,_,_,u,first,trace,full,empty⟩ := cycles run labels
      refine ⟨?_,?_,?_,pair,?_,u,first,trace,full.1,?_,full.2.2,empty⟩
      · rw [low,host,reg]
      · rw [← seen,core,← host,outputBytes_eq]; rfl
      · rw [← seen]; exact HistoryRead.core_order (ReleaseStream.validate_iff.mp valid).1
      · rw [pair]; exact (executed run).2.2.1
      · rw [pair]; exact full.2.1
    · contradiction
  · contradiction

theorem history (ok : check q s m rs p y = some (r,b,t,h,d)) :
    let u := driver b.app m
    HistoryRead.check (FixedInputs.game (selection b) (FixedExecution.compile u))
      (FixedInputs.plan (FixedExecution.compile u)) rs b.guest p (observe q s b y) =
      some (t,h,d) := by
  have hit := (checks ok).2.2.2
  unfold FixedInputs.checkReturn at hit
  split at hit
  · exact hit
  · contradiction

/-- The wire and the semantic batch of the very same interpreter finish
are derived. There is no separate assumption that a proof's export
equals the receipt checked by HistoryRead. -/
theorem joined (ok : check q s m rs p y = some (r,b,t,h,d)) :
    let u := driver b.app m
    let v := Chronology.seen rs
    let x := FixedInputs.finish (selection b) (FixedExecution.compile u) v
    x.wire = y.wire ∧ x.batch = r.result.b ∧ x.db = s.db ∧ x.ctx = s.ctx ∧
    HistoryRead.cpu y.pipeline y.files y.wire r.result.b y.used y.attempts = some (t,h,d) ∧
    exported q r y = some d := by
  intro u v x
  obtain ⟨run,sel,pub,_⟩ := checks ok
  have link := binding run sel
  obtain ⟨labels,_,_,_,_,wire⟩ := published pub
  have eq := FixedInputs.finish_eq (selection b) (FixedExecution.compile u) v
  have batch : x.batch = r.result.b := by unfold x; rw [eq]; exact link.fields
  obtain ⟨_,_,bo,go,cpu,_⟩ := HistoryRead.checks (history ok)
  have value := (HistoryRead.route bo go).2.2.2.2.2.2.2
  change y.core = queryBytes x.batch at value
  change HistoryRead.cpu y.pipeline y.files x.wire x.batch y.used y.attempts = _ at cpu
  have w : x.wire = y.wire := wire
  rw [w,batch] at cpu
  rw [batch] at value
  have valid := (ReleaseStream.cpu_checked (HistoryRead.cpu_checked cpu).2.2.2.2.2.2.2).1
  have core := (claim valid).2.2.trans value.symm
  refine ⟨w,batch,?_,?_,cpu,?_⟩
  · unfold x; rw [eq]; exact link.database
  · unfold x; rw [eq]; exact link.context
  · simp only [exported,labels,↓reduceIte,valid,Option.bind_eq_bind,Option.bind_some,core]

/-- The deployed views and the parent hit are conclusions in the
selected model. Their physical provenance remains an external question. -/
theorem settlement (ok : check q s m rs p y = some (r,b,t,h,d)) :
    Configured p s.addresses (V33.NativeRoute.selected s.ctx) ∧
    p.code (V33.NativeRoute.selected s.ctx) s.addresses.adapter = some (runtime key) ∧
    y.adapterInput = direct (outputStatement r.result.b) ∧
    parseBool y.adapterReply = some true ∧
    execution s.db s.ctx s.addresses.diamond b.site.old b.site.pending = some true ∧
    s.ctx.active = true ∧
    V33.NativeRoute.readAt s.db (V33.NativeRoute.prior s.ctx)
      (NativeChain.Boundary.typed (receiptId r.result.b)) = some true ∧
    y.core = queryBytes r.result.b := by
  let u := driver b.app m
  let x := FixedInputs.finish (selection b) (FixedExecution.compile u) (Chronology.seen rs)
  obtain ⟨_,batch,db,ctx,_⟩ := joined ok
  obtain ⟨_,_,bo,go,_⟩ := HistoryRead.checks (history ok)
  change HistoryRead.routeOK p x (observe q s b y).call = true at go
  have route := HistoryRead.route bo go
  unfold HistoryRead.routeOK at go
  dsimp only at go
  obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := of_decide_eq_true go
  rw [← db,← ctx,← batch]
  obtain ⟨_,cfg,code,args,yes,active,entry,core⟩ := route
  exact ⟨cfg,code,args,parsed,yes,active,entry,core⟩

section Executable
open WorkStops.CPU.Bridge
variable {W S : Type}

/-- Only the actual slot of a physical request is inspected by the read
audit. The program supplies the same ungated next call and the same plan.
No ideal-table entry, memory predicate or hash reply is supplied here. -/
def auditAt (i : FixedInputs.Selection W) (u : FixedInputs.Program S K A)
    (log : List (Chronology.Record Request)) : Bool :=
  let path := Sequence.scenario (FixedInputs.template i u) (FixedInputs.policy u) u.count
  decide (log.length ≤ u.count * 2^64) &&
    ReadCheck.recordsAt id (fun j => some (u.book j.1).slot) log &&
    Chronology.scan path (FixedInputs.plan u) [] log

private theorem same_scan (x z : Scenario Request K) (plan : Plan Request)
    (same : x.next = z.next) (v : Seen Request) (log : List (Chronology.Record Request)) :
    Chronology.scan x plan v log = Chronology.scan z plan v log := by
  induction log generalizing v with
  | nil => rw [Chronology.scan,Chronology.scan,same]
  | cons a log ih => rw [Chronology.scan,Chronology.scan,same,ih]

theorem audit_exact (i : FixedInputs.Selection W) (u : FixedInputs.Program S K A)
    (log : List (Chronology.Record Request)) :
    auditAt i u log = ReadCheck.audit (FixedInputs.game i u) (FixedInputs.plan u) log := by
  let path := Sequence.scenario (FixedInputs.template i u) (FixedInputs.policy u) u.count
  have slots : (fun j : Request => some (u.book j.1).slot) =
      fun j => ((FixedInputs.game i u).test j).slot := by
    funext j
    change some (u.book j.1).slot = ((u.book j.1).test
      ((u.book j.1).rows (u.rows j) j.2) j.2).slot
    cases u.book j.1 <;> rfl
  unfold auditAt ReadCheck.audit ReadCheck.records
  dsimp only
  rw [slots,same_scan path (FixedInputs.game i u) (FixedInputs.plan u) rfl]
  rfl

/-- Compute the original checkReturn using only projections proved
sufficient by audit_exact. Every other guard, including the complete
list of attempts, comes from the original checks. -/
def returnAt (i : FixedInputs.Selection W) (u : FixedInputs.Program S K A)
    (log : List (Chronology.Record Request)) (provider : Provider)
    (o : HistoryRead.Observation D) :=
  let v := Chronology.seen log
  let x := FixedInputs.finish i u v
  if o.call.requestId = i.batchId ∧ FixedInputs.status i u v = .candidate then
    if auditAt i u log = true ∧ Chronology.events log = Reservation.observed o.attempts ∧
       HistoryRead.batchOK i.guest o.call x.batch = true ∧ HistoryRead.routeOK provider x o.call = true
    then (HistoryRead.cpu o.pipeline o.files x.wire x.batch o.used o.attempts).filter fun w =>
      HistoryRead.framesOK o.call.requestId o.frames.reverse w.1.layers w.1.runs.reverse
    else none
  else none

theorem return_exact (i : FixedInputs.Selection W) (u : FixedInputs.Program S K A)
    (log : List (Chronology.Record Request)) (provider : Provider)
    (o : HistoryRead.Observation D) :
    returnAt i u log provider o = FixedInputs.checkReturn i u log provider o := by
  unfold returnAt FixedInputs.checkReturn
  dsimp only
  rw [audit_exact]
  rfl

/-- Executable entry point. Partial observations are rejected. A result
is obtained only after the separately exported bytes have also matched
the selected interpreter's actual published proof. -/
def validate (q : Command C) (s : Site) (m : Engine B K A)
    (rs : List (Chronology.Record Request)) (p : Provider) (y : Publication D) := do
  let r ← replay q
  let b ← selectSite q r s
  if publication q r b m rs y then
    let (t,h,d) ← returnAt (selection b)
      (FixedExecution.compile (driver b.app m)) rs p (observe q s b y)
    some (r,b,t,h,d)
  else none

theorem validate_exact (q : Command C) (s : Site) (m : Engine B K A)
    (rs : List (Chronology.Record Request)) (p : Provider) (y : Publication D) :
    validate q s m rs p y = check q s m rs p y := by
  simp only [validate,check,return_exact]

end Executable

private def endpoint (buf : Buf) := (ReleaseStream.le32 (buf.take 40)).map (List.drop 2)

private theorem endpoints {id : BitVec 64} {fs : List Buf} {ds : List NC4.Sidecar.Words}
    {prior : List (Option (Nat × Nat))} (ok : HistoryFrames.rows id fs ds prior = true) :
    fs.map endpoint = ds.map some := by
  induction fs generalizing ds prior with
  | nil => cases ds <;> cases prior <;> first | contradiction | rfl
  | cons f fs ih =>
    cases ds <;> cases prior <;> try contradiction
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    have bytes := of_decide_eq_true (Bool.and_eq_true_iff.mp head).1
    rw [List.map_cons,List.map_cons,endpoint,bytes,ih rest]
    rfl

private theorem first_program (ok : check q s m rs p y = some (r,b,t,h,d)) :
    (y.frames.map endpoint).head? = some (some (List.ofFn V33.Pinned.app)) := by
  obtain ⟨_,_,_,_,cpu,_⟩ := joined ok
  obtain ⟨scope,only,_,matchOK,_,_,_,terminal⟩ := HistoryRead.cpu_checked cpu
  have hit : t ∈ Reservation.returned y.attempts := by rw [only]; simp
  have pass := (ReleaseStream.validate_iff.mp (ReleaseStream.cpu_checked terminal).1).1
  have order := (HistoryRead.aligned pass scope hit matchOK).2.2.2.2.2.1
  have rows := (HistoryRead.checks (history ok)).2.2.2.2.2
  change HistoryRead.framesOK q.id y.frames.reverse t.layers t.runs.reverse = true at rows
  rw [← HistoryFrames.aligned,order] at rows
  have rev := congrArg List.reverse (endpoints rows)
  rw [List.map_reverse,List.reverse_reverse,← List.map_reverse,HistoryRead.programs,
    NativeChain.ids,List.map_append,List.reverse_append] at rev
  rw [rev]
  rfl

private theorem frame_app (id : BitVec 64) (x : FixedExecution.Row B) (app : x.task = .app) :
    endpoint (x.frame id) = some (List.ofFn x.endpoint) := by
  let header := [BitVec.ofNat 32 id.toNat,BitVec.ofNat 32 (id.toNat / 2^32)]
  have size : (bytesOf (header ++ List.ofFn x.endpoint)).length = 40 := by
    simp [header,NC4.Sparse.bytesOf,NC4.Sparse.le,List.ofFn_succ]
  simp only [endpoint,FixedExecution.Row.frame,app,List.append_nil]
  rw [List.take_of_length_le (le_of_eq size),ReleaseStream.le32_eq,NC4.Sparse.words_bytes]
  rfl

/-- The same execution prefix that reaches publication includes the
successful full-unsigned App dispatch. Its returned eight end parameters
are the pinned App identity, derived from CPU launch order and the
40-byte first frame. No assertion of endpoint provenance is an input. -/
theorem application (ok : validate q s m rs p y = some (r,b,t,h,d)) :
    let u := driver b.app m
    ∃ pre earlier more product,
      FixedExecution.Reached u pre ∧ FixedExecution.Reached u earlier ∧
      (atView u (Chronology.seen rs)).state = FixedExecution.pipeline b.app m pre ∧
      pre = more ++ earlier ∧ .prove ∈ m.code earlier ∧
      m.prove earlier ⟨q.id,q.loaded,.unrolledFullUnsigned,r.guest.tape⟩ =
        some (product,some V33.Pinned.app) ∧
      y.frames.head? = some (FixedExecution.Row.frame q.id ⟨.app,product,V33.Pinned.app⟩) := by
  rw [validate_exact] at ok
  obtain ⟨run,sel,pub,returned⟩ := checks ok
  obtain ⟨_,frames,_⟩ := published pub
  unfold FixedInputs.checkReturn at returned
  split at returned
  · rename_i cond
    obtain ⟨pre,x,xs,path,eq,_,task,order,earlier,more,past,reach,op,got⟩ :=
      GuestPublication.dispatch run sel m (Chronology.seen rs) frames cond.2
    have tag := first_program ok
    rw [order,List.map_cons,List.map_cons,List.head?_cons,frame_app q.id x task,Option.some.injEq,
      Option.some.injEq] at tag
    have image : x.endpoint = V33.Pinned.app := NativeChain.Boundary.ofFn_eq tag
    rw [image] at got
    refine ⟨pre,earlier,more,x.product,path,reach,eq,past,op,got,?_⟩
    rw [order,List.map_cons,List.head?_cons,← image,← task]
  · contradiction

/-- Produce the exact certificate with a positive paired result. No
caller equality linking the verifier output to a guest execution, or a
successful candidate to the selected bytes, is required. -/
theorem certificate {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : validate q s m rs p y = some (r,b,t,h,d)) :
    let u := FixedExecution.compile (driver b.app m)
    let game := FixedInputs.game (selection b) u
    let j := guestBatch b.site.old b.site.pending
    Binding q r s b ∧ q.sample.tape = b.guest.raw ∧
    r.cycles = y.labels.programCycles.toNat ∧
    HistoryRead.fromCore y.core = some d.pair ∧
    d.pair = (regs key,regs (outputStatement j)) ∧
    V33.NativeRoute.Release.output bits fallback y.wire = some y.core ∧
    GuestInput.runs b.guest d.pair.2 ∧
    Boot.InputExecution b.guest.image b.guest.text r.cycles q.sample.tape j ∧
    ReleaseCertificate.Capture game (FixedInputs.plan u) bits fallback rs (some d.pair) := by
  rw [validate_exact] at ok
  obtain ⟨run,sel,pub,_⟩ := checks ok
  have link := binding run sel
  obtain ⟨_,_,_,_,tape,_⟩ := source run
  obtain ⟨_,_,count⟩ := of_decide_eq_true (published pub).1
  obtain ⟨wire,_,_,_,_,sent⟩ := joined ok
  obtain ⟨_,_,fromCore,pair,runs,_⟩ := exported_run run sent
  have record := history ok
  have reply := (HistoryRead.correspondence width fallback record).2.2.2.2.2.2.2.2.1
  have cap := HistoryRead.capture width fallback record
  have exec := (selected run sel).2.2.2.2
  refine ⟨link,?_,count.symm,fromCore,?_,?_,?_,?_,?_⟩
  · rw [link.guest,tape]
  · rw [link.fields]; exact pair
  · rw [← wire]; exact reply
  · rw [link.guest]; exact runs
  · rw [b.binary,b.text]; exact exec
  · rw [← fromCore]; exact cap

section Verifier
open FixedExecution (Event Op drive interpret initial pipeline Reached)
variable {app : App C} {pre : Past} {z : State B} {x : B}

/-- Retain the exact proof body from the verifier through publication. -/
private def verifiedBody : Phase B → Option B
  | .verified v | .inventoried v | .checked v | .workWritten v | .proofWritten v
  | .flushed v | .renamed v | .complete v | .uncertain v => some v
  | _ => none

private theorem verified_step {e : Event B}
    (ok : verifiedBody (FixedExecution.step z e).phase = some x) :
    verifiedBody z.phase = some x ∨ (z.phase = .verifying x ∧ e = .verified) := by
  change verifiedBody (FixedExecution.move z.phase e) = some x at ok
  generalize z.phase = a at *
  cases a <;> cases e <;> first | exact .inl ok | (try contradiction)
  · rename_i nested
    cases nested <;> contradiction
  · simp only [FixedExecution.move,FixedExecution.after] at ok
    split at ok <;> try contradiction
    split at ok
    · contradiction
    · split at ok <;> contradiction
  · rename_i v
    cases Option.some.inj (show some v = some x from ok)
    exact .inr ⟨rfl,rfl⟩

private theorem verified_emit (app : App C) (m : Engine B K A) (pre : Past) (z : State B) (o : Op)
    (ok : verifiedBody (drive z (FixedExecution.emit app m pre z.phase o)).phase = some x) :
    verifiedBody z.phase = some x ∨ o = .verified ∧ m.verify pre (finalize app x) = true := by
  have silent (es : List (Event B)) (no : Event.verified ∉ es)
      (got : verifiedBody (drive z es).phase = some x) : verifiedBody z.phase = some x := by
    clear ok
    induction es generalizing z with
    | nil => exact got
    | cons a es ih =>
      simp only [List.mem_cons,not_or] at no
      obtain now|⟨_,bad⟩ := verified_step (e := a) (z := z) (ih _ no.2 got)
      · exact now
      · exact False.elim (no.1 bad.symm)
  cases o <;> simp only [FixedExecution.emit] at ok
  all_goals try exact .inl (silent _ (by simp) ok)
  all_goals try (split at ok <;> exact .inl (silent _ (by simp) ok))
  case prove =>
    split at ok
    · split at ok <;> exact .inl (silent _ (by simp) ok)
    · exact .inl (silent _ (by simp) ok)
  case verified =>
    split at ok
    · rename_i v phase
      split at ok
      · rename_i success
        rcases verified_step (z := z) (e := .verified) ok with h|⟨atV,_⟩
        · exact .inl h
        · cases Phase.verifying.inj (phase.symm.trans atV)
          exact .inr ⟨rfl,success⟩
      · exact .inl (silent _ (by simp) ok)
    · exact .inl (silent _ (by simp) ok)

private def Verified (app : App C) (m : Engine B K A) (pre : Past) (x : B) : Prop :=
  ∃ v more, pre = more ++ v ∧ Reached (driver app m) v ∧ .verified ∈ m.code v ∧
    m.verify v (finalize app x) = true

private theorem accepted_ops {ops : List Op} (here : Reached (driver app m) pre)
    (sub : ∀ op ∈ ops, op ∈ m.code pre)
    (before : verifiedBody z.phase = some x → Verified app m pre x)
    (ok : verifiedBody (interpret app m pre z ops).phase = some x) : Verified app m pre x := by
  induction ops generalizing z with
  | nil => exact before ok
  | cons op ops ih =>
    refine ih (z := drive z (FixedExecution.emit app m pre z.phase op))
      (fun o h => sub o (List.mem_cons_of_mem _ h)) ?_ ok
    intro step
    rcases verified_emit app m pre z op step with old|⟨rfl,success⟩
    · exact before old
    · exact ⟨pre,[],rfl,here,sub _ (List.mem_cons_self ..),success⟩

private theorem accepted_prefix (here : Reached (driver app m) pre)
    (ok : verifiedBody (pipeline app m pre).phase = some x) : Verified app m pre x := by
  induction here with
  | start => exact accepted_ops (z := initial) .start (fun _ h => h) (by intro h; contradiction) ok
  | @next v stage u old pick halt ih =>
    refine accepted_ops (z := pipeline app m v) (.next old pick halt) (fun _ h => h) ?_ ok
    intro prior
    obtain ⟨a,more,eq,path,op,passed⟩ := ih prior
    exact ⟨a,stage.close u :: more,congrArg (List.cons (stage.close u)) eq,path,op,passed⟩

/-- The very artifact checked by the selected backend is the one whose
materialization agrees with the independently read NC4 file. No verifier
success is inferred from a guest halt, or from a visible rename alone. -/
theorem artifact (ok : validate q s m rs p y = some (r,b,t,h,d)) :
    let u := driver b.app m
    ∃ pre v more body, Reached u pre ∧ Reached u v ∧ pre = more ++ v ∧
      (pipeline b.app m pre).phase = .complete body ∧ .verified ∈ m.code v ∧
      m.verify v ⟨q.id,q.loaded,body⟩ = true ∧
      (m.exportProof (some ⟨q.id,q.loaded,body⟩)).wire = y.wire := by
  rw [validate_exact] at ok
  obtain ⟨run,sel,pub,_⟩ := checks ok
  obtain ⟨_,_,x,phase,ex,_⟩ := published pub
  let u := driver b.app m
  let seen := Chronology.seen rs
  obtain ⟨pre,path,e⟩ := FixedExecution.reached u u.count [] seen .start
  have eq : (atView u seen).state = pipeline b.app m pre :=
    e.trans (FixedExecution.pipeline_eq ..)
  rw [eq] at phase
  have hit : verifiedBody (pipeline b.app m pre).phase = some x := by rw [phase]; rfl
  obtain ⟨v,more,prior,there,op,accepted⟩ := accepted_prefix path hit
  have appEq := (binding run sel).app
  rw [appEq] at accepted ex
  exact ⟨pre,v,more,x,path,there,prior,phase,op,accepted,ex⟩

end Verifier

#print axioms Command
#print axioms Run
#print axioms replay
#print axioms source
#print axioms sample
#print axioms executed
#print axioms readOld
#print axioms read_old
#print axioms pending
#print axioms fitsBatch
#print axioms reconstructed
#print axioms pending_stored
#print axioms Site
#print axioms selectSite
#print axioms Binding
#print axioms binding
#print axioms site_iff
#print axioms selected
#print axioms Labels
#print axioms matchesLabels
#print axioms cycles
#print axioms Issued
#print axioms issued
#print axioms dispatch
#print axioms Publication
#print axioms observe
#print axioms publication
#print axioms published
#print axioms exported
#print axioms check
#print axioms checks
#print axioms exported_run
#print axioms history
#print axioms joined
#print axioms settlement
#print axioms auditAt
#print axioms audit_exact
#print axioms returnAt
#print axioms return_exact
#print axioms validate
#print axioms validate_exact
#print axioms application
#print axioms certificate
#print axioms artifact

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestPublication
