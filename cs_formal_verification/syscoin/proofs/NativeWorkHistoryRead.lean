import NativeWorkReleaseStream
import NativeFinalPinned
import NativeFinalizedLink
import NativeFinalizedImage

/-!
FF09, fresh CPU, one unrolled verifier followed by bridge and Unified.
A byte projection of the pipeline and a typed observation of the reservation
are checked together with the terminal input. Rebuild the collapsed history
once. Recover the actual multiplicity from the launched layers, checking
their last inherited pair and bins against the NC4 child and local calls.

Extraction sites in cf8e626aeffa349aaa7c2ff97892ec0d55da6e22

* prover_pipeline/src/lib.rs, prove_words and advance_standard_stages.
  Keep the request ID and App input before dispatch. Join each record_work
  observation to its own computed end parameters before the loop deduplicates.
* verify_against_chain. Keep the independent trusted and artifact groups,
  the artifact slots and state, the actual full stream, register result and
  separate tagged count. Include the NC4 export of this occurrence.
* tools/cli/src/work_audit.rs, once and prove. Keep the complete reservation
  and chronological work observations, including abandoned work. The two
  JSON files alone lack the dispatch and prior-state observations.

The checker consumes extracted data. Serde decoding, source provenance,
atomic publication, child execution, database and EVM correspondence,
and actual guest execution remain external.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.HistoryRead
open NativeChain NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open WorkStops.CPU
open Integrated (quota)
open NC4.Sidecar (Words Word)
open NC4.Sparse (bytesOf wordsOf)
open RetainedEpilogue (child slot unified prev)
open ReleaseStream (Files Report le32 stateOf)
open V33.Guest (Buf Batch key regs keccak outputStatement receiptId queryBytes)
open V33.NativeRoute (prior)
open V33.NativeRoute.Finalized (Stored Pending guestBatch)
attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak

/-- In order, LE32 projections of layers_end_params(expected),
ProofArtifact.chain_end_params, artifact.chain.end_params() and
artifact.chain.record().1. The last four words have no NC1 tag.
The first two arrays are each four 8-word groups without padding. -/
structure Pipeline where
  trustedLayers : Buf
  artifactLayers : Buf
  slots : Buf
  state : Buf

def fixed : Words :=
  [V33.Pinned.app,V33.Pinned.unrolled,V33.Pinned.bridge,V33.Pinned.unified].flatMap List.ofFn

/-- Apply the three updates of rebuild_chain. The third compact group
occupies image slot three. Slot two is reserved for further unrolling. -/
def rebuild (ws : Words) : Image :=
  record .bridge (record .unrolled (record .app (NativeChain.begin (slot ws 0))
    (slot ws 1)) (slot ws 2)) (slot ws 3)

theorem rebuild_fixed : rebuild fixed = V33.Pinned.approved := by
  have first : slot fixed 0 = V33.Pinned.app := by
    apply Boundary.ofFn_eq
    decide +kernel
  have second : slot fixed 1 = V33.Pinned.unrolled := by
    apply Boundary.ofFn_eq
    decide +kernel
  have third : slot fixed 2 = V33.Pinned.bridge := by
    apply Boundary.ofFn_eq
    decide +kernel
  have fourth : slot fixed 3 = V33.Pinned.unified := by
    apply Boundary.ofFn_eq
    decide +kernel
  rw [rebuild,first,second,third,fourth]
  rfl

def rawState (n : Nat) : Buf := bytesOf [0,BitVec.ofNat 32 n,0,3]

theorem raw_state {n : Nat} (small : n < 2^32) :
    stateOf (rawState n) = some ⟨0,n,0,3⟩ := by
  let v : Fin 4 → Word := fun i => ([0,BitVec.ofNat 32 n,0,3] : Words)[i.val]'i.isLt
  have read : ReleaseStream.vector 4 (rawState n) = some v := by
    apply ReleaseStream.vector_iff.mpr
    rw [rawState,NC4.Sparse.words_bytes]
    rfl
  rw [stateOf,read]
  change some (NC1.Regs.mk 0 (BitVec.ofNat 32 n).toNat 0 3) = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

/-- The untagged state is checked by aligns against the actual layer count.
Use only after the compact input has passed the exact length and
contents check. Neither the expected digest nor the expected state is
an independent observation. -/
def expected (p : Pipeline) (ws : Words) : ReleaseStream.History :=
  ⟨p.state,rawState (Stage.loop 0).state.unified,
    bytesOf (List.ofFn (V33.Pinned.imageHash (rebuild ws)))⟩

def read (p : Pipeline) : Option ReleaseStream.History := do
  let ws ← le32 p.trustedLayers
  if ws = fixed ∧ p.artifactLayers = p.trustedLayers ∧
      le32 p.slots = some (V33.Pinned.flatten (rebuild ws))
    then some (expected p ws) else none

variable {p : Pipeline} {h : ReleaseStream.History}

theorem history (ok : read p = some h) :
    p.trustedLayers = bytesOf fixed ∧ p.artifactLayers = bytesOf fixed ∧
    p.slots = bytesOf (V33.Pinned.flatten V33.Pinned.approved) ∧
    h.artifactState = p.state ∧ stateOf h.expectedState = some ⟨0,1,0,3⟩ ∧
    h.expectedDigest = List.ofFn key := by
  obtain ⟨ws,decode,guard⟩ := Option.bind_eq_some_iff.mp ok
  split at guard
  · rename_i tests
    obtain ⟨rfl,same,slots⟩ := tests
    cases Option.some.inj guard
    rw [ReleaseStream.le32_eq] at decode slots
    rw [rebuild_fixed] at slots
    have data := (NC4.Sparse.bytes_words decode).symm
    refine ⟨data,same.trans data,(NC4.Sparse.bytes_words slots).symm,rfl,
      raw_state (n := 1) (by decide),?_⟩
    simp only [expected,rebuild_fixed,← V33.Pinned.registered,V33.Guest.regs_bytes]
  contradiction

variable {α J K : Type} {wire : Buf} {f : Files} {b : Batch} {d : Report}
  {used : Bool} {xs : List (Reservation.Attempt α)} {t : Reservation.Output α}

def header (d : Report) := d.a.stream.take 271

def tailWords (d : Report) := d.tr.retained.drop (d.tr.retained.length - 64)

/-- The first Unified call consumes the bridge image. Later calls
consume the already filled image and must repeat the same program. -/
def before (n : Nat) : Image :=
  if n = 1 then {V33.Pinned.approved with unified := blank} else V33.Pinned.approved

def bins (u m : Nat) : List (Kind × Nat) :=
  [(.unified_reduced_machine,u),(.blake2_with_extended_control,m),
    (.bigint_with_extended_control,0),(.keccak_special5,0),(.keccak_theta_rho,0),
    (.keccak_column_parity,0),(.keccak_chi5,0)]

def programs (n : Nat) := (ids (.loop (n-4)) V33.Pinned.approved).map List.ofFn

/-- Read the actual last prior in CPU order. Compare the terminal layer
against the child registers and the two local families. The BLAKE count
is recovered by subtraction and proved exact below. No comparison with
ticket.final, d.totals or the claimed number of rounds is used. -/
def aligns (p : Pipeline) (d : Report) (t : Reservation.Output α) : Bool :=
  match t.layers, NC1.decode (child (header d)).wire with
  | l :: _, some (s,k) =>
    decide ((t.runs.map Matches.Capture.prior).reverse.head? = some (some (NC1.depth s,k)) ∧
      l.bins = bins (unified (header d)) (d.components - k - unified (header d)) ∧
      t.layers.map (fun a => List.ofFn a.program) = programs t.layers.length ∧
      List.ofFn l.program = List.ofFn (RetainedEpilogue.program V33.Pinned.digest (header d)) ∧
      p.state = rawState (t.layers.length - 3) ∧
      tailWords d = V33.Pinned.flatten (before d.rounds))
  | _, _ => false

private theorem recoverPrior {ls : List Layer} {r k : Nat}
    (nz : 0 < r)
    (eq : incoming (totals ls) = some (NC1.depth ⟨0,r-1,0,3⟩,k)) :
    ls.length = r + 2 ∧ (components ls).length = k := by
  unfold incoming at eq
  split at eq
  · contradiction
  have dep : NC1.depth ⟨0,r-1,0,3⟩ = r + 2 := by
    simp [NC1.depth,NC1.bits]
    omega
  rw [dep] at eq
  exact Prod.mk.inj (Option.some.inj eq)

private theorem head_id (n : Nat) :
    (programs n).head? = some (List.ofFn V33.Pinned.unified) := by
  rw [programs,ids,List.replicate_succ]
  rfl

/-- The child's NC1 pair is the full inherited bill. The delegation
count actually sits after the complete machine calls in the full input.
The last program is computed from the header, including the final PC. -/
theorem aligned (pass : ReleaseStream.check wire f = some d)
    (scope : Reservation.replay quota used xs = true)
    (hit : t ∈ Reservation.returned xs) (ok : aligns p d t = true) :
    t.final = d.totals ∧ t.layers.length = d.rounds + 3 ∧
    p.state = rawState d.rounds ∧ tailWords d = V33.Pinned.flatten (before d.rounds) ∧
    RetainedEpilogue.program V33.Pinned.digest (header d) = V33.Pinned.unified ∧
    t.layers.map (fun a => List.ofFn a.program) = programs (d.rounds + 3) ∧
    ∃ l ls k off w, t.layers = l :: ls ∧
      (t.runs.map Matches.Capture.prior).reverse.head? = some (some (totals ls)) ∧
      totals ls = (d.rounds + 2,k) ∧
      NC1.decode (child (header d)).wire = some (⟨0,d.rounds-1,0,3⟩,k) ∧
      d.a.stream[271 + off]? = some w ∧
      l = RetainedEpilogue.layer V33.Pinned.digest (header d) w ∧
      d.components = k + unified (header d) + w.toNat := by
  obtain ⟨_,_,_,_,_,matched,_⟩ := Reservation.sole_output scope hit
  obtain ⟨_,priors,final⟩ := (run_spec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp matched).2
  obtain ⟨s,us,bs,k,cut,_,head,_,nc,cursor,total,_⟩ := ReleaseStream.inherited pass
  obtain ⟨_,_,_,_,pos,_⟩ := ReleaseStream.counts pass
  change s.h = header d at head
  change NC1.decode (child (header d)).wire = _ at nc
  have amt : d.components = k + unified (header d) + s.b.toNat := by
    rw [total,cut.machineCount,cut.blakeCount,head]
  cases layers : t.layers with
  | nil => simp [aligns,layers] at ok
  | cons l ls =>
    rw [aligns,layers,nc] at ok
    obtain ⟨last,bin,order,actual,state,tail⟩ := of_decide_eq_true ok
    have rest := last
    rw [priors,List.reverse_reverse,layers,inherited,List.head?_cons,Option.some.injEq] at rest
    obtain ⟨num,count⟩ := recoverPrior pos rest
    have size : t.layers.length = d.rounds + 3 := by rw [layers,List.length_cons,num]
    have prog : l.program = RetainedEpilogue.program V33.Pinned.digest (header d) := Boundary.ofFn_eq actual
    have ord : t.layers.map (fun a => List.ofFn a.program) = programs (d.rounds + 3) := by
      rw [← size,layers]
      exact order
    have hi := congrArg List.head? ord
    rw [layers,List.map_cons,List.head?_cons,head_id] at hi
    have bind := prog.symm.trans (Boundary.ofFn_eq (Option.some.inj hi))
    have exactBins : l.bins = bins (unified (header d)) s.b.toNat := by
      rw [bin,show d.components - k - unified (header d) = s.b.toNat by omega]
    have sum : (expand l.bins).length = unified (header d) + s.b.toNat := by
      rw [exactBins,expand_length]
      simp [bins]
    have inheritedCount : totals ls = (d.rounds + 2,k) := Prod.ext num count
    rw [← layers]
    refine ⟨?_,size,?_,tail,bind,ord,l,ls,k,_,s.b,layers,?_,inheritedCount,nc,cursor,?_,amt⟩
    · rw [final,totals,size,layers]
      change (_, (expand l.bins ++ components ls).length) = _
      rw [List.length_append,sum,count,Report.totals]
      exact Prod.ext rfl (by dsimp only; omega)
    · rw [state,List.length_cons,num]
      congr 1
    · rw [priors,List.reverse_reverse,layers,inherited,List.head?_cons,incoming,
        inheritedCount,ite_eq_right (by simp)]
    · cases l
      exact congrArg₂ Layer.mk prog exactBins

open RetainedEpilogue (image observed endLink retained Slice)
open RetainedEpilogue.Unified.Statement (iterations)
open V33.Pinned (flatten imageHash)

private theorem sameImage {i j : Image} (eq : flatten i = flatten j) : i = j := by
  simp only [flatten,List.flatMap_cons,List.flatMap_nil] at eq
  obtain ⟨a,h⟩ := List.append_inj eq (by simp)
  obtain ⟨b,h⟩ := List.append_inj h (by simp)
  obtain ⟨c,h⟩ := List.append_inj h (by simp)
  obtain ⟨d,h⟩ := List.append_inj h (by simp)
  obtain ⟨e,h⟩ := List.append_inj h (by simp)
  obtain ⟨f,h⟩ := List.append_inj h (by simp)
  obtain ⟨g,h⟩ := List.append_inj h (by simp)
  obtain ⟨z,_⟩ := List.append_inj h (by simp)
  cases i
  cases j
  simp only [Image.mk.injEq]
  exact ⟨Boundary.ofFn_eq a,Boundary.ofFn_eq b,Boundary.ofFn_eq c,Boundary.ofFn_eq d,
    Boundary.ofFn_eq e,Boundary.ofFn_eq f,Boundary.ofFn_eq g,Boundary.ofFn_eq z⟩

theorem commit_image {n : Nat} (pos : 0 < n) :
    record (prev (n - 1)) (before n) V33.Pinned.unified = V33.Pinned.approved := by
  cases n with
  | zero => contradiction
  | succ n => cases n <;> rfl

/-- Extract the incoming digest, copied claim and updated digest from
the successful reader itself. The local witness is the observed walk
in NativeEpilogue, with no admission of the child or earlier proofs. -/
theorem transition (pass : ReleaseStream.check wire f = some d)
    (tail : tailWords d = flatten (before d.rounds))
    (code : RetainedEpilogue.program V33.Pinned.digest (header d) = V33.Pinned.unified) :
    (child (header d)).digest = imageHash (before d.rounds) ∧
    (child (header d)).statement = d.tr.answer.statement ∧
    d.tr.answer.digest = regs key := by
  have v := ReleaseStream.verified pass
  let g := RetainedEpilogue.Counted.components iterations
  have src : NC4.Wire.verify V33.NativeRoute.Settlement.cache
      (RetainedEpilogue.FinalImage.exactTerminal g ReturnBridge.outer V33.Pinned.digest)
      wire = some d.tr := v.source.1
  obtain ⟨_,_,_,run⟩ := NC4.Wire.verify_iff.mp src
  obtain ⟨walk,_,_,_⟩ := (NC4.Sidecar.accepted ..).mp run
  obtain ⟨s,matched,events,done⟩ := RetainedEpilogue.FinalImage.plan_iff.mp walk
  have rule := ((RetainedEpilogue.FinalImage.full_iff v.profile).mp done).1
  let trace := observed V33.NativeRoute.Settlement.cache g V33.Pinned.imageHash
    V33.Pinned.digest d.tr.events (d.rounds-1)
  have localCheck : trace.verified (.loop (d.rounds-1))
      (RetainedEpilogue.layer V33.Pinned.digest s.h s.b)
      (some (child s.h)) (child s.h).statement := ⟨s,matched,events,rfl,rfl,rfl,rfl⟩
  have link := endLink (c := trace) matched.headOK matched.cap rule v.profile localCheck
  obtain ⟨us,bs,cut⟩ := RetainedEpilogue.Counted.partition (v := iterations) matched
  have frame := cut.source events true
  change d.tr.full = _ at frame
  have head : header d = s.h := by
    rw [header,v.full,frame,List.append_assoc,List.append_assoc,List.append_assoc,
      List.take_left' matched.headlen]
  rw [tailWords,NC4.Sidecar.Receipt.retained,events,retained,Slice.last,← List.append_assoc,
    List.length_append,matched.tailLen,Nat.add_sub_cancel,List.drop_left] at tail
  have img : image s.xs = before d.rounds :=
    sameImage ((V33.Pinned.FinalImage.unpack_image matched.tailLen).trans tail)
  have got : imageHash (image s.xs) = (child s.h).digest := link.got
  have sent : d.tr.answer.digest = imageHash (record (prev (d.rounds-1)) (image s.xs)
      (RetainedEpilogue.program V33.Pinned.digest s.h)) := link.sent
  rw [head] at code ⊢
  rw [img,code,commit_image v.profile.1] at sent
  rw [img] at got
  exact ⟨got.symm,link.carried.symm,sent.trans V33.Pinned.registered.symm⟩

/-- This stage has no registration test. Registration is a consequence
of transition and the checks of the prior image and terminal program. -/
def cpu (p : Pipeline) (f : Files) (wire : Buf) (b : Batch)
    (used : Bool) (xs : List (Reservation.Attempt α)) :
    Option (Reservation.Output α × ReleaseStream.History × Report) := do
  let t ← (Reservation.returned xs).head?
  if !Reservation.replay quota used xs then none else
  let h ← read p
  let d ← ReleaseStream.check wire f
  if aligns p d t = true ∧ d.value.drop 32 = V33.Guest.outputBytes b ∧
      f.carrier ≠ typed V33.NativeRoute.zero then some (t,h,d) else none

theorem cpu_checked (ok : cpu p f wire b used xs = some (t,h,d)) :
    Reservation.replay quota used xs = true ∧ Reservation.returned xs = [t] ∧
    read p = some h ∧ aligns p d t = true ∧
    (child (header d)).digest = imageHash (before d.rounds) ∧
    (child (header d)).statement = d.tr.answer.statement ∧
    h.expectedDigest = f.registers.drop 32 ∧
    ReleaseStream.cpu wire f b h t.final = some d := by
  obtain ⟨ticket,first,go⟩ := Option.bind_eq_some_iff.mp ok
  split at go
  · contradiction
  rename_i replay
  have scope : Reservation.replay quota used xs = true := by simpa using replay
  obtain ⟨hh,info,rest⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨dd,pass,tests⟩ := Option.bind_eq_some_iff.mp rest
  split at tests
  · rename_i guard
    obtain ⟨et,eh,ed⟩ := Prod.mk.inj (Option.some.inj tests) |>.imp_right Prod.mk.inj
    subst ticket hh dd
    obtain ⟨align,low,nz⟩ := guard
    have hit := List.mem_of_mem_head? (show t ∈ (Reservation.returned xs).head? from first)
    have only := (Reservation.sole_output scope hit).2.2.1
    obtain ⟨sum,_,raw,tail,code,_⟩ := aligned pass scope hit align
    obtain ⟨incoming,copied,id⟩ := transition pass tail code
    obtain ⟨_,_,_,artifact,state,digest⟩ := history info
    have valid := ReleaseStream.validate_iff.mpr ⟨pass,id,low,nz⟩
    have hi : d.value.take 32 = List.ofFn key :=
      of_decide_eq_true ((ReleaseStream.registered_iff d).mpr id)
    have size : (f.registers.drop 32).length = 32 := by
      rw [List.length_drop,(ReleaseStream.byte_sizes (ReleaseStream.verified pass).parsed).2.1]
    rw [(ReleaseStream.layout pass).2.1,List.take_left' size] at hi
    have high := digest.trans hi.symm
    obtain ⟨_,_,_,_,pos,_,bound,_⟩ := ReleaseStream.counts pass
    refine ⟨scope,only,info,align,incoming,copied,high,?_⟩
    simp only [ReleaseStream.cpu,valid,Bind.bind,Option.bind,state]
    apply ite_eq_left
    refine ⟨?_,?_,high,sum.symm⟩
    · rw [artifact,raw,raw_state (by omega)]
      rfl
    · simp [ReleaseStream.adjusted,Report.state,Nat.max_eq_left pos]
  contradiction

theorem reserved (ok : cpu p f wire b used xs = some (t,h,d)) :
    (NC4.Sidecar.replay V33.NativeRoute.Settlement.cache true V33.NativeRoute.Release.plan
      d.a.stream).map (fun tr => tr.answer.wire) = some d.a.meter ∧
    ReturnBridge.totalsOf d.a.meter = some t.final ∧
    Reservation.jobs xs = d.components ∧ d.components ≤ 54 ∧ d.rounds + 3 ≤ 5 ∧
    t.final = d.totals ∧ t.layers.length = d.rounds + 3 ∧
    (d.rounds = 1 ∨ d.rounds = 2) ∧
    p.state = rawState d.rounds ∧ h.expectedDigest = List.ofFn key := by
  obtain ⟨scope,only,info,align,_,_,_,run⟩ := cpu_checked ok
  have hit : t ∈ Reservation.returned xs := by rw [only]; simp
  obtain ⟨meter,final,jobs,small,limit⟩ := ReleaseStream.reserved run scope hit
  have pass := (ReleaseStream.validate_iff.mp (ReleaseStream.cpu_checked run).1).1
  obtain ⟨sum,size,raw,_⟩ := aligned pass scope hit align
  have pos := (ReleaseStream.verified pass).profile.1
  exact ⟨meter,final,jobs,small,limit,sum,size,by omega,raw,(history info).2.2.2.2.2⟩

open V33.NativeRoute (uint uint_bytes)
open V33.NativeRoute.Finalized (wide openCall proveCall intoStored packedOutput eraCall
  eligible direct contract parseBool Configured Provider runtime)

/-- This constructor checks that the caller chose batch_id equal to the
pending number. The public statement omits that label. tapeLE is the input before
the move into nd_words. calldata is the complete singleton prove call. -/
structure Runtime where
  requestId : BitVec 64
  proofId : BitVec 64
  workId : BitVec 64
  tapeLE : Buf
  old : Stored
  pending : Pending
  addresses : V33.NativeRoute.Finalized.Deployment
  calldata : Buf
  adapterInput : Buf
  adapterReply : Buf
  core : Buf

variable {a : Runtime} {g : GuestInput.Data} {x : Input K}

def batchOK (g : GuestInput.Data) (a : Runtime) (b : Batch) : Bool :=
  let n := wide a.pending.number
  match openCall a.addresses.diamond n n a.calldata with
  | none => false
  | some op =>
    decide (a.requestId = a.proofId ∧ a.workId = a.proofId ∧
      a.requestId = a.pending.number ∧ a.old.number.toNat + 1 = a.requestId.toNat ∧
      le32 a.tapeLE = some g.tape ∧ a.addresses.diamond ≠ 0 ∧
      a.calldata = proveCall a.addresses.diamond a.old (intoStored a.pending) ∧
      uint b.prior = op.prior ∧ uint b.next = op.next ∧
      V33.Guest.out b = packedOutput a.pending)

private theorem uint_unique {u v : Boundary.Hash} (same : uint u = uint v) : u = v := by
  apply Boundary.ofFn_eq
  rw [← uint_bytes u,← uint_bytes v,same]

/-- Recover both state words from the decoded call. Comparing all
304 output bytes determines the other fields without hash injectivity. -/
theorem batch (ok : batchOK g a b = true) :
    a.workId = a.requestId ∧ a.proofId = a.requestId ∧ a.requestId = a.pending.number ∧
    a.old.number.toNat + 1 = a.requestId.toNat ∧
    a.tapeLE = g.raw ∧ wordsOf a.tapeLE = some g.tape ∧
    eligible a.addresses.diamond a.old a.pending ∧
    a.calldata = proveCall a.addresses.diamond a.old (intoStored a.pending) ∧
    b.prior = a.old.state ∧ b.next = a.pending.state ∧
    b = guestBatch a.old a.pending := by
  unfold batchOK at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i op seen
  obtain ⟨req,work,job,adjacent,tape,nonzero,encoded,old,new,fields⟩ := of_decide_eq_true ok
  rw [encoded] at seen
  have proj := V33.NativeRoute.Finalized.call_projection a.addresses.diamond a.old
    (intoStored a.pending)
  have eq := Option.some.inj (seen.symm.trans proj)
  rw [eq] at old new
  have p : b.prior = a.old.state := uint_unique old
  have q : b.next = a.pending.state := uint_unique new
  rw [ReleaseStream.le32_eq] at tape
  have raw := (NC4.Sparse.bytes_words tape).symm.trans (NC4.Sparse.bytes_words g.decoded)
  have out := fields.trans (V33.NativeRoute.Finalized.output_fields a.old a.pending).1
  exact ⟨work.trans req.symm,req.symm,job,adjacent,raw,tape,
    ⟨nonzero,adjacent.trans (congrArg BitVec.toNat job)⟩,encoded,p,q,
    V33.Guest.encoded_eq _ _ p q out⟩

open V33.NativeRoute (selected)
open V33.NativeRoute.Finalized (word keyMaterial)

variable {r : Provider} {bits : Nat}

/-- The execution-block configuration and the parent receipt lookup are
different observations. Compare all deployed bytes with the pinned runtime.
The adapter input and ABI reply are separate from Core's 64 bytes. -/
def routeOK (r : Provider) (x : Input K) (a : Runtime) : Bool :=
  let v := selected x.ctx
  let diamond := a.addresses.diamond
  let adapter := a.addresses.adapter
  let n := wide a.pending.number
  decide (0 < x.ctx.number ∧
    r.view v diamond [0x34,0x08,0xe4,0x70] = some (word 5757) ∧
    r.view v diamond [0x46,0x65,0x7f,0xe9] = some (word adapter.toNat) ∧
    r.code v adapter = some (runtime key) ∧
    r.view v adapter [0x9e,0x89,0x45,0xd2] = some (List.ofFn (keccak (keyMaterial key))) ∧
    eraCall diamond n n a.calldata = some a.adapterInput ∧
    contract keccak x.db (prior x.ctx) x.ctx.active key a.adapterInput = some a.adapterReply ∧
    parseBool a.adapterReply = some true ∧
    a.core = List.ofFn key ++ V33.Guest.outputBytes x.batch)

/-- No premise that activation is true, that the index responds positively,
or that a selected eth_call also succeeded in a later transaction. -/
theorem route (bo : batchOK g a x.batch = true) (go : routeOK r x a = true) :
    0 < x.ctx.number ∧ Configured r a.addresses (selected x.ctx) ∧
    r.code (selected x.ctx) a.addresses.adapter = some (runtime key) ∧
    a.adapterInput = direct (outputStatement x.batch) ∧
    V33.NativeRoute.Finalized.execution x.db x.ctx a.addresses.diamond a.old a.pending =
      some true ∧
    x.ctx.active = true ∧ V33.NativeRoute.readAt x.db (prior x.ctx) (typed (receiptId x.batch)) = some true ∧
    a.core = queryBytes x.batch := by
  obtain ⟨_,_,_,_,_,_,adj,encoded,_,_,fields⟩ := batch bo
  unfold routeOK at go
  dsimp only at go
  obtain ⟨pos,chain,target,code,vk,invoke,ret,parsed,core⟩ := of_decide_eq_true go
  have installed := V33.NativeRoute.Finalized.installed r a.addresses (selected x.ctx)
    chain target code vk
  rw [encoded,V33.NativeRoute.Finalized.era_calldata,← fields] at invoke
  have args := (Option.some.inj invoke).symm
  have yes : V33.NativeRoute.Finalized.result keccak x.db (prior x.ctx) x.ctx.active
      key a.adapterInput = some true := by
    rw [V33.NativeRoute.Finalized.result,ret]
    exact parsed
  rw [args] at yes
  have checked := (V33.NativeRoute.Finalized.success ..).mp yes
  obtain ⟨_,active,entry⟩ := (V33.NativeRoute.verify_iff ..).mp checked
  refine ⟨pos,(V33.NativeRoute.Finalized.preflight_iff ..).mp installed,code,args,
    (V33.NativeRoute.Finalized.execution_iff ..).mpr ⟨adj,?_⟩,active,entry,?_⟩
  · rw [← fields]
    exact checked
  · rw [core,V33.Guest.outputBytes_eq]
    rfl

/-- The external Core return is in identity-first order. Project only
a successful, complete return. Neither the ABI bool nor NC1 is a payload. -/
def fromCore (bs : Buf) := ReleaseReadback.project (bs.drop 32 ++ bs.take 32)

theorem core_order (pass : ReleaseStream.check wire f = some d) :
    fromCore d.value = some d.pair := by
  obtain ⟨pair,swap,_⟩ := ReleaseStream.layout pass
  have len : (f.registers.drop 32).length = 32 := by
    rw [List.length_drop,(ReleaseStream.byte_sizes (ReleaseStream.verified pass).parsed).2.1]
  rw [fromCore,swap,List.drop_left' len,List.take_left' len,List.take_append_drop,pair]

/-- This also covers an independently observed pair serialized in Core
order. Equality is obtained by decoding bytes, before hashing. -/
theorem paired {z : Option (Digest × Digest)} {bs : Buf}
    (observed : z.map (fun v => payload v.1 v.2) = some bs) : z = fromCore bs := by
  obtain ⟨⟨id,claim⟩,rfl,rfl⟩ := Option.map_eq_some_iff.mp observed
  have parts : payload id claim = bytesOf (List.ofFn id) ++ bytesOf (List.ofFn claim) :=
    List.flatMap_append
  change some (id,claim) = fromCore (payload id claim)
  rw [fromCore,parts,List.drop_left' (V33.NativeRoute.digest_length id),
    List.take_left' (V33.NativeRoute.digest_length id)]
  exact (ReleaseReadback.project_raw id claim).symm

/-- One buffer per successful prove call in CPU order. Project the
ProveRequest.batch_id as u64 LE, followed by the eight compute_end_params
words as u32 LE. Append exactly the four tagged recursion_chain_state()
words read by record_work on recursive calls only. Nothing is appended
for the App. These 40/56-byte frames are an audit projection. -/
def launchWords (id : BitVec 64) (l : Layer) : Words :=
  BitVec.ofNat 32 id.toNat :: BitVec.ofNat 32 (id.toNat / 2^32) :: List.ofFn l.program

def previous : Nat → NC1.Regs
  | 0 | 1 => Stage.app.state
  | 2 => Stage.unrolled.state
  | n+3 => (prev n).state

def launchOK (id : BitVec 64) (bs : Buf) (l : Layer) (c : Matches.Capture α) : Bool :=
  decide (le32 (bs.take 40) = some (launchWords id l)) &&
    match c.prior with
    | none => decide (bs.drop 40 = [])
    | some (n,k) => decide (NC1.depth (previous n) = n ∧
        (stateOf (bs.drop 40)).bind NC1.decode = some (previous n,k))

/-- Include the machine-width reconstruction used by Count::decode and
Count::programs. An absent prior and an invalid prior cannot coincide. -/
def Launched (id : BitVec 64) (bs : Buf) (pair : Layer × Matches.Capture α) : Prop :=
  bs.take 40 = bytesOf (launchWords id pair.1) ∧
  match pair.2.prior with
  | none => bs.drop 40 = []
  | some (n,k) => ∃ w, stateOf (bs.drop 40) = some w ∧
      w = NC1.encoded (previous n) k ∧ NC1.decode w = some (previous n,k) ∧
      (NC1.U32.decode (NC1.U32.narrow w)).map NC1.U32.pair = some (previous n,k) ∧
      (NC1.U32.programs (NC1.U32.narrow (previous n))).map BitVec.toNat = some n

theorem launch {id : BitVec 64} {bs : Buf} {l : Layer} {c : Matches.Capture α}
    (ok : launchOK id bs l c = true) : Launched id bs (l,c) := by
  obtain ⟨data,tag⟩ := Bool.and_eq_true_iff.mp ok
  rw [decide_eq_true_eq,ReleaseStream.le32_eq] at data
  refine ⟨(NC4.Sparse.bytes_words data).symm,?_⟩
  dsimp only
  cases prior : c.prior with
  | none =>
    rw [prior] at tag
    exact of_decide_eq_true tag
  | some z =>
    obtain ⟨n,k⟩ := z
    rw [prior] at tag
    obtain ⟨depth,dec⟩ := of_decide_eq_true tag
    obtain ⟨w,read,nc⟩ := Option.bind_eq_some_iff.mp dec
    obtain ⟨first,count,_⟩ := NC1.U32.backed nc
    rw [depth] at count
    exact ⟨w,read,((NC1.decode_spec ..).mp nc).1,nc,first,count⟩

def framesOK (id : BitVec 64) :
    List Buf → List Layer → List (Matches.Capture α) → Bool
  | [], [], [] => true
  | bs :: fs, l :: ls, c :: cs => launchOK id bs l c && framesOK id fs ls cs
  | _, _, _ => false

theorem frames {id : BitVec 64} {fs : List Buf} {ls : List Layer}
    {cs : List (Matches.Capture α)} (ok : framesOK id fs ls cs = true) :
    fs.length = ls.length ∧ fs.length = cs.length ∧
    List.Forall₂ (Launched id) fs (ls.zip cs) := by
  induction fs generalizing ls cs with
  | nil =>
    cases ls <;> cases cs <;> try contradiction
    exact ⟨rfl,rfl,.nil⟩
  | cons bs fs ih =>
    cases ls <;> cases cs <;> try contradiction
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨size,num,more⟩ := ih rest
    exact ⟨congrArg Nat.succ size,congrArg Nat.succ num,.cons (launch here) more⟩

/-- One capture bundle. attempts includes all contenders in the protected
scope, with typed dispatches, responses and per-launch inherited totals.
The sole ticket is selected from this scope, never supplied separately. -/
structure Observation (α : Type) where
  used : Bool
  attempts : List (Reservation.Attempt α)
  frames : List Buf
  files : Files
  pipeline : Pipeline
  call : Runtime

variable [DecidableEq J] {s : Scenario J K} {plan : Plan J}
  {rs : List (Chronology.Record J)} {o : Observation α}

/-- Entry point. Read the same finish input for the chronology, batch,
terminal verifier and deployed route. Failed or absent outputs supply
no evidence for this constructor. -/
def check (s : Scenario J K) (plan : Plan J) (rs : List (Chronology.Record J))
    (g : GuestInput.Data) (r : Provider) (o : Observation α) :=
  let y := s.finish (Chronology.seen rs)
  if ReadCheck.audit s plan rs = true ∧ Chronology.events rs = Reservation.observed o.attempts ∧
     batchOK g o.call y.batch = true ∧ routeOK r y o.call = true
  then (cpu o.pipeline o.files y.wire y.batch o.used o.attempts).filter fun v =>
    framesOK o.call.requestId o.frames.reverse v.1.layers v.1.runs.reverse
  else none

theorem checks (ok : check s plan rs g r o = some (t,h,d)) :
    let y := s.finish (Chronology.seen rs)
    ReadCheck.audit s plan rs = true ∧ Chronology.events rs = Reservation.observed o.attempts ∧
    batchOK g o.call y.batch = true ∧ routeOK r y o.call = true ∧
    cpu o.pipeline o.files y.wire y.batch o.used o.attempts = some (t,h,d) ∧
    framesOK o.call.requestId o.frames.reverse t.layers t.runs.reverse = true := by
  unfold check at ok
  dsimp only at ok ⊢
  split at ok
  · rename_i tests
    exact ⟨tests.1,tests.2.1,tests.2.2.1,tests.2.2.2,Option.filter_eq_some_iff.mp ok⟩
  contradiction

/-- Every frame belongs to the same batch and corresponds positionally
to one checked dispatch. The last prior is exactly the child's complete
tagged wire, including the original milestone and repeat counters. -/
theorem launches (ok : check s plan rs g r o = some (t,h,d)) :
    o.frames.length = d.rounds + 3 ∧ o.frames.length = t.runs.length ∧
    List.Forall₂ (Launched o.call.pending.number) o.frames.reverse
      (t.layers.zip t.runs.reverse) ∧
    List.Forall₂ Dispatch.Linked (t.runs.map Matches.Capture.dispatch).reverse t.layers ∧
    ∃ bs l c, o.frames.reverse.head? = some bs ∧ t.layers.head? = some l ∧
      t.runs.reverse.head? = some c ∧
      bs.take 40 = bytesOf (launchWords o.call.pending.number l) ∧
      l.program = V33.Pinned.unified ∧
      stateOf (bs.drop 40) = some (child (header d)).wire ∧
      dispatchOK c.dispatch (Matches.results c) l = true := by
  obtain ⟨_,_,bo,_,cpuOK,fs⟩ := checks ok
  obtain ⟨_,_,number,_⟩ := batch bo
  rw [number] at fs
  obtain ⟨len,num,all⟩ := frames fs
  rw [List.length_reverse] at len
  rw [List.length_reverse,List.length_reverse] at num
  obtain ⟨scope,only,_,align,_,_,_,run⟩ := cpu_checked cpuOK
  have hit : t ∈ Reservation.returned o.attempts := by rw [only]; simp
  have pass := (ReleaseStream.validate_iff.mp (ReleaseStream.cpu_checked run).1).1
  obtain ⟨_,size,_,_,code,_,l,ls,k,_,w,layers,last,count,nc,_,layer,_⟩ :=
    aligned pass scope hit align
  obtain ⟨_,_,_,_,_,matched,_⟩ := Reservation.sole_output scope hit
  have jobs := ((run_spec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp matched).2).1
  refine ⟨len.trans size,num,all,(chain_coverage jobs).1,?_⟩
  rw [← List.map_reverse,← List.map_reverse,layers] at jobs
  rw [← List.map_reverse,count] at last
  rw [layers] at fs
  cases cs : t.runs.reverse with
  | nil => simp [cs] at last
  | cons c cs' =>
    rw [cs,List.map_cons,List.head?_cons,Option.some.injEq] at last
    rw [cs,List.map_cons,List.map_cons,chainOK] at jobs
    rw [cs] at fs
    cases bufs : o.frames.reverse with
    | nil => simp [bufs,framesOK] at fs
    | cons bs rest =>
      rw [bufs] at fs
      obtain ⟨head,tag⟩ := launch (Bool.and_eq_true_iff.mp fs).1
      refine ⟨bs,l,c,rfl,by rw [layers]; rfl,rfl,head,?_,?_,(Bool.and_eq_true_iff.mp jobs).1⟩
      · rw [layer]
        exact code
      · dsimp only at tag
        rw [last] at tag
        obtain ⟨v,raw,enc,_⟩ := tag
        have pos := (ReleaseStream.verified pass).profile.1
        have expect : previous (d.rounds + 2) = ⟨0,d.rounds-1,0,3⟩ := by
          cases rounds : d.rounds with
          | zero => omega
          | succ r => exact RetainedEpilogue.prev_state r
        rw [raw,enc,expect,((NC1.decode_spec ..).mp nc).1]

/-- The native register, Core and guest projections agree at the same
return. The equivalence identifies the guest execution still required.
A halt remains a separate obligation. -/
theorem correspondence (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : check s plan rs g r o = some (t,h,d)) :
    let y := s.finish (Chronology.seen rs)
    let j := guestBatch o.call.old o.call.pending
    Reservation.returned o.attempts = [t] ∧
    ReleaseStream.cpu y.wire o.files y.batch h t.final = some d ∧
    y.batch = j ∧ y.batch.prior = o.call.old.state ∧
    o.call.workId = o.call.pending.number ∧ o.call.tapeLE = g.raw ∧
    y.ctx.active = true ∧ V33.NativeRoute.readAt y.db (prior y.ctx) o.files.carrier = some true ∧
    V33.NativeRoute.Release.output bits fallback y.wire = some o.call.core ∧
    o.call.core = d.value ∧ fromCore o.call.core = some d.pair ∧
    d.pair = (regs key,regs (outputStatement j)) ∧
    (child (header d)).statement = regs (outputStatement j) ∧
    List.ofFn d.a.output = List.ofFn (regs (outputStatement j)) ++ List.ofFn (regs key) ∧
    (GuestInput.runs g d.pair.2 ↔ V33.Guest.Boot.InputExecution g.image g.text
      g.budget o.call.tapeLE j) := by
  obtain ⟨_,_,bo,go,cpuOK,_⟩ := checks ok
  obtain ⟨_,only,_,_,_,claim,_,run⟩ := cpu_checked cpuOK
  obtain ⟨work,_,number,_,tape,_,_,_,old,_,fields⟩ := batch bo
  obtain ⟨_,_,_,_,_,active,entry,core⟩ := route bo go
  have valid := (ReleaseStream.cpu_checked run).1
  have pass := (ReleaseStream.validate_iff.mp valid).1
  have inspect := (ReleaseStream.inspect_stream width fallback valid).1
  obtain ⟨reply,tag,_,project,regsEq,_⟩ := ReleaseReadback.layout inspect
  have eq := Option.some.inj ((ReleaseStream.layout pass).1.symm.trans project)
  have value := core.trans
    (Option.some.inj (reply.symm.trans (ReleaseStream.returned_bytes width fallback pass).1))
  rw [← tag] at entry
  rw [← core] at reply
  rw [fields] at eq regsEq
  dsimp only
  refine ⟨only,run,fields,old,work.trans number,tape,active,entry,reply,value,?_,eq,
    claim.trans (congrArg Prod.snd eq),regsEq,?_⟩
  · rw [value,core_order pass]
  · rw [eq,tape]
    exact GuestInput.input_iff _ _

/-- A constructor for the existing certificate over this concrete return.
Origins of observations, completeness across coins and real execution
remain outside this per-return checker. -/
theorem capture (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : check s plan rs g r o = some (t,h,d)) :
    ReleaseCertificate.Capture s plan bits fallback rs (fromCore o.call.core) := by
  obtain ⟨audit,events,_,_,okCPU,_⟩ := checks ok
  obtain ⟨scope,only,_⟩ := cpu_checked okCPU
  have hit : t ∈ Reservation.returned o.attempts := by rw [only]; simp
  obtain ⟨_,run,_,_,_,_,active,entry,_,_,pair,_⟩ := correspondence width fallback ok
  exact ReleaseStream.capture width fallback audit events scope hit run active entry pair

theorem capture_for {z : Option (Digest × Digest)} (width : 32 ≤ bits)
    (fallback : Adapter.Reader) (ok : check s plan rs g r o = some (t,h,d))
    (bytes : z.map (fun v => payload v.1 v.2) = some o.call.core) :
    ReleaseCertificate.Capture s plan bits fallback rs z := by
  rw [paired bytes]
  exact capture width fallback ok

#print axioms rebuild_fixed
#print axioms raw_state
#print axioms history
#print axioms aligned
#print axioms commit_image
#print axioms transition
#print axioms cpu_checked
#print axioms reserved
#print axioms batch
#print axioms route
#print axioms core_order
#print axioms paired
#print axioms launch
#print axioms frames
#print axioms checks
#print axioms launches
#print axioms correspondence
#print axioms capture
#print axioms capture_for

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.HistoryRead
