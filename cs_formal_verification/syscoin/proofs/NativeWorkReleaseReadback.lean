import NativeWorkReturnBridge
import NativeWorkGuestInput
import NativeWorkCertified
import NativeRelease

/-!
Positive correspondence for the registered FF09 outer reader. Compare the
same call's native x10..25 dump, NC4 wire, typed carrier and batch bytes.
The four NC1 counters are separate. No inference of a batch, an opening
or an application run from a hash or from an accepted wire is made here.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseReadback
open NativeChain NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (iterations)
open V33.NativeRoute (prior echo_iff zero)
open V33.Guest (Batch Buf key regs keccak receiptId outputStatement queryBytes outputBytes)
open NC4.Sparse (bytesOf wordsOf words_bytes)
open ReturnBridge (Native Deployment Readback)
open WorkView WorkStops.CPU

variable {K J : Type} {bits : Nat} {fallback : Adapter.Reader} {x : Input K}
  {a : Native} {dump carrier wire : Buf} {b : Batch}

/-- Decode the observed little-endian half only at its exact width. -/
def half (bs : Buf) : Option Digest := do
  let ws ← wordsOf bs
  if h : ws.length = 8 then
    some (fun i => ws[i.val]'(by rw [h]; exact i.isLt))
  else none

/-- External pair projection from the native register file, before Core's
swap. The high half comes first in Outcome.result. No default words. -/
def project (bs : Buf) : Option (Digest × Digest) := do
  let lo ← half (bs.take 32)
  let hi ← half (bs.drop 32)
  return (hi,lo)

private theorem split_bytes (lo hi : Digest) :
    bytesOf (List.ofFn lo ++ List.ofFn hi) =
      bytesOf (List.ofFn lo) ++ bytesOf (List.ofFn hi) := List.flatMap_append

theorem project_raw (id claim : Digest) :
    project (bytesOf (List.ofFn claim ++ List.ofFn id)) = some (id,claim) := by
  have dec (d : Digest) : half (bytesOf (List.ofFn d)) = some d := by
    simp only [half,words_bytes,Bind.bind,Option.bind,List.length_ofFn,dite_true]
    congr 1
    funext i
    rw [List.getElem_ofFn]
  rw [project,split_bytes,List.take_left' (V33.NativeRoute.digest_length _),
    List.drop_left' (V33.NativeRoute.digest_length _),dec,dec]
  rfl

/-- Exact footprint of a positive projection. A 20-word archive including
x26..29 cannot be used as the 16-word result file. -/
theorem project_iff {id claim : Digest} :
    project dump = some (id,claim) ↔
      dump.length = 64 ∧ wordsOf dump = some (List.ofFn claim ++ List.ofFn id) := by
  have recover {bs : Buf} {d : Digest} (ok : half bs = some d) :
      bytesOf (List.ofFn d) = bs := by
    simp only [half,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ws,read,decoded⟩ := ok
    split at decoded
    · rename_i len
      have packed : List.ofFn d = ws := by
        rw [← Option.some.inj decoded]
        apply List.ext_getElem
        · rw [List.length_ofFn,len]
        intro i _ _
        rw [List.getElem_ofFn]
      rw [packed]
      exact NC4.Sparse.bytes_words read
    contradiction
  constructor
  · intro ok
    simp only [project,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨lo,readLo,hi,readHi,rfl,rfl⟩ := ok
    have data : bytesOf (List.ofFn lo ++ List.ofFn hi) = dump := by
      rw [split_bytes,recover readLo,recover readHi,List.take_append_drop]
    rw [← data,words_bytes]
    exact ⟨(lengths lo hi zero).1,rfl⟩
  · rintro ⟨_,words⟩
    rw [← NC4.Sparse.bytes_words words]
    exact project_raw id claim

/-- Byte tests at the release boundary. In addition to the checks in
inspect_nc4.lean, compare to the actual call, expected chain, and this
batch's full statement bytes. A zero receipt ID is excluded. -/
def inspect (bits : Nat) (fallback : Adapter.Reader) (wire : Buf) (b : Batch)
    (a : Native) (dump carrier : Buf) : Bool :=
  match V33.NativeRoute.Release.output bits fallback wire with
  | none => false
  | some value => decide (
      dump.length = 64 ∧ carrier.length = 33 ∧
      wordsOf dump = some (List.ofFn a.output) ∧
      dump.drop 32 = bytesOf (List.ofFn a.expected) ∧
      value = dump.drop 32 ++ dump.take 32 ∧
      typed (keccak value) = carrier ∧ carrier ≠ typed zero ∧
      value.take 32 = List.ofFn key ∧ value.drop 32 = outputBytes b)

/-- Read the same retained words on the two sides. Neither an export nor
the equality of the two expanded streams is supplied. -/
def sameStream (wire : Buf) (a : Native) : Bool :=
  match NC4.Sidecar.replay V33.NativeRoute.Settlement.cache true
      V33.NativeRoute.Release.plan a.stream with
  | none => false
  | some tr => decide (NC4.Sparse.ManyPilot.decode (wire.drop 4) = some tr.retained)

noncomputable section
attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak

/-- The receipt experiment uses the normalized reader. The positive
check above still runs the guarded, fast-table reader. -/
def model (valid : Digest → Prop) : Release where
  app := V33.Pinned.app
  unrolled := V33.Pinned.unrolled
  bridge := V33.Pinned.bridge
  unified := V33.Pinned.unified
  chainHash := V33.Pinned.imageHash
  carrierHash := keccak
  setup := V33.NativeRoute.Settlement.cache
  reader := terminal (Counted.components iterations) ReturnBridge.outer V33.Pinned.digest
  valid := valid

variable (valid : Digest → Prop)

theorem deployment (width : 32 ≤ bits) :
    Deployment (model valid) key bits iterations :=
  ⟨width,V33.NativeRoute.Settlement.limits V33.NativeRoute.Settlement.cache Unified.Statement.fixed,
    rfl,rfl,rfl,V33.Pinned.registered⟩

/-- This equality uses both 32-byte comparisons, before hashing. The
inverse swap recovers the exact native order, including leading zeros. -/
theorem layout (ok : inspect bits fallback wire b a dump carrier = true) :
    V33.NativeRoute.Release.output bits fallback wire = some (queryBytes b) ∧
    carrier = typed (receiptId b) ∧ receiptId b ≠ zero ∧
    project dump = some (regs key,regs (outputStatement b)) ∧
    List.ofFn a.output = List.ofFn (regs (outputStatement b)) ++ List.ofFn (regs key) ∧
    a.expected = regs key := by
  unfold inspect at ok
  cases ret : V33.NativeRoute.Release.output bits fallback wire with
  | none => rw [ret] at ok; contradiction
  | some value =>
    rw [ret] at ok
    obtain ⟨len,_,words,chain,swap,tag,nz,hi,lo⟩ := of_decide_eq_true ok
    rw [V33.Guest.outputBytes_eq] at lo
    have val : value = queryBytes b := by
      calc
        _ = value.take 32 ++ value.drop 32 := (List.take_append_drop 32 value).symm
        _ = _ := congrArg₂ List.append hi lo
    have size : (dump.drop 32).length = 32 := by rw [List.length_drop,len]
    rw [swap,List.take_left' size] at hi
    rw [swap,List.drop_left' size] at lo
    have data : dump = bytesOf (List.ofFn (regs (outputStatement b)) ++ List.ofFn (regs key)) := by
      calc
        _ = dump.take 32 ++ dump.drop 32 := (List.take_append_drop 32 dump).symm
        _ = _ := (congrArg₂ List.append lo hi).trans (V33.Guest.abi_input _ _).symm
    have eq : carrier = typed (receiptId b) := by rw [← tag,val]; rfl
    rw [data,words_bytes] at words
    refine ⟨congrArg some val,eq,fun z => nz (eq.trans (congrArg typed z)),
      project_iff.mpr ⟨len,by rw [data,words_bytes]⟩,(Option.some.inj words).symm,?_⟩
    apply Boundary.ofFn_eq
    apply Option.some.inj
    rw [← words_bytes,← words_bytes (List.ofFn (regs key)),V33.Guest.regs_bytes,← hi,chain]

theorem export_stream {tr : NC4.Sidecar.Receipt Receipt}
    (src : NC4.Wire.verify V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      wire = some tr) (same : sameStream wire a = true) :
    tr.full = a.stream ∧
    NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      a.stream = some wire := by
  unfold sameStream at same
  split at same
  · contradiction
  rename_i u run
  obtain ⟨enc,play,_⟩ := NC4.Wire.project src
  have eq := Option.some.inj ((NC4.Sparse.ManyPilot.retained src).1.symm.trans
    (of_decide_eq_true same))
  have full := (NC4.Sidecar.full_unique play run eq).1
  exact ⟨full,by rw [← full,enc]⟩

/-- A positive guarded result on this wire fixes the normalized trial
record itself. Exclude Different by equality of its two input buffers.
The shape of the NC1 return comes from Entry.check_iff. -/
theorem checked_output (width : 32 ≤ bits)
    (ok : V33.NativeRoute.Release.output bits fallback x.wire = some (queryBytes x.batch)) :
    let v := model valid
    let t := trial v x
    ReturnBridge.passes iterations v key bits fallback x ∧
    checked v.setup (ReturnBridge.guarded iterations) keccak x.wire
      (typed (receiptId x.batch)) t.record ∧
    t.record.answer.digest = regs key ∧ t.record.answer.statement = t.claim ∧
    ¬ Different v.carrierHash t.record.answer v.id t.claim := by
  rw [V33.NativeRoute.Release.all_outputs width,V33.NativeRoute.Release.evidence,
    Entry.check_iff] at ok
  obtain ⟨tr,r,n,verified,shape,bytes⟩ := ok
  have src : checked (model valid).setup (ReturnBridge.guarded iterations) keccak
      x.wire (typed (receiptId x.batch)) tr := by
    refine ⟨verified,⟨r,n,shape⟩,?_⟩
    rw [← bytes]
    rfl
  have normal : NC4.Wire.verify (model valid).setup (model valid).reader x.wire = some tr :=
    (FinalImage.to_checked src).1
  have same : (trial (model valid) x).record = tr := by
    simp only [trial,normal,Option.getD_some]
  have eq : payload tr.answer.digest tr.answer.statement =
      payload (regs key) (trial (model valid) x).claim :=
    bytes.symm.trans (V33.Guest.abi_input key (outputStatement x.batch)).symm
  obtain ⟨hi,lo⟩ := payload_eq eq
  dsimp only
  rw [same]
  refine ⟨?_,src,hi,lo,?_⟩
  · exact (FinalImage.machine_checked width (deployment valid width).limit).mpr ⟨tr,src⟩
  · have idEq : (model valid).id = regs key := V33.Pinned.registered.symm
    rw [idEq]
    exact fun clash => clash.1 eq

/-- Link the independent parent lookup to the very same typed bytes.
The normalized input slots of the selected wire supply all eight loads.
The trusted high half uses the registered image. -/
theorem readback (width : 32 ≤ bits)
    (ok : inspect bits fallback x.wire x.batch a dump carrier = true)
    (stream : sameStream x.wire a = true)
    (active : x.ctx.active = true)
    (entry : V33.NativeRoute.readAt x.db (prior x.ctx) carrier = some true) :
    let v := model valid
    let t := trial v x
    Readback iterations v key bits fallback x a ∧
    project dump = some (regs key,t.claim) ∧
    List.ofFn a.output = List.ofFn t.claim ++ List.ofFn (regs key) ∧
    ¬ Different v.carrierHash t.record.answer v.id t.claim := by
  obtain ⟨result,tag,nz,pair,words,expected⟩ := layout ok
  obtain ⟨core,src,_,low,bind⟩ := checked_output valid (x := x) width result
  obtain ⟨full,enc⟩ := export_stream src.1 stream
  rw [tag] at entry
  refine ⟨⟨core,enc,?_,?_,expected.trans V33.Pinned.registered,nz,?_⟩,pair,words,bind⟩
  · intro i
    have slot := ReturnBridge.statement_slots (v := model valid) (it := iterations)
      (FinalImage.to_checked src) i
    rw [full,low] at slot
    have word := congrArg (fun ws => ws[i.val]?) words
    have pos : i.val < (List.ofFn (regs (outputStatement x.batch))).length := by
      rw [List.length_ofFn]; exact i.isLt
    rw [List.getElem?_append_left pos,List.getElem?_ofFn,List.getElem?_ofFn,
      dite_eq_left i.isLt,dite_eq_left (show i.val < 16 by omega)] at word
    exact slot.trans word.symm
  · rw [words,List.drop_left' List.length_ofFn,expected]
  · exact (echo_iff _ _ _ (receiptId x.batch) nz).mpr ⟨active,entry⟩

open GuestInput (Data fixedInput)
open Integrated (quota)

variable [DecidableEq J] {s : Scenario J K} {plan : Plan J} {p : Data}
  {rs : List (Chronology.Record J)} {out : Outcome}

/-- The remaining observations per covered return. The records and
reservation scope are unchanged. The projection refers to the actual
Outcome. Execution is required only in the direction from a bounded run
on the preselected guest input to the external semantics. -/
structure Evidence (s : Scenario J K) (plan : Plan J) (bits : Nat)
    (fallback : Adapter.Reader) (p : Data) (rs : List (Chronology.Record J))
    (out : Outcome) : Prop where
  scan : Chronology.scan (fixedInput s p) plan [] rs = true
  reads : ∀ r ∈ rs, HashRead.Matches (fixedInput s p) r.read
  fuel : rs.length ≤ (fixedInput s p).fuel
  reserved : ∃ (α : Type) (used : Bool) (xs : List (Reservation.Attempt α))
      (ticket : Reservation.Output α),
    Chronology.events rs = Reservation.observed xs ∧
    Reservation.replay quota used xs = true ∧ ticket ∈ Reservation.returned xs
  capture :
    let x := s.finish (Chronology.seen rs)
    ∃ a dump carrier, inspect bits fallback x.wire x.batch a dump carrier = true ∧
      sameStream x.wire a = true ∧ x.ctx.active = true ∧
      V33.NativeRoute.readAt x.db (prior x.ctx) carrier = some true ∧
      out.result = project dump
  realize :
    let b := (s.finish (Chronology.seen rs)).batch
    V33.Guest.Boot.InputExecution p.image p.text p.budget p.raw b →
      out.executes (regs (outputStatement b))

/-- Recover the identity and claim for the actual pair. The
application input is independent of the verifier stream. -/
theorem returned (width : 32 ≤ bits) (ev : Evidence s plan bits fallback p rs out)
    {id claim : Digest} (actual : out.result = some (id,claim)) :
    id = (model valid).id ∧ claim = (trial (model valid) (s.finish (Chronology.seen rs))).claim ∧
    Certificates.Returned iterations s plan (model valid) key bits fallback p rs out id claim := by
  let x := s.finish (Chronology.seen rs)
  obtain ⟨a,dump,carrier,ok,stream,active,entry,observed⟩ := ev.capture
  obtain ⟨read,pair,words,bind⟩ :=
    readback valid (x := x) width ok stream active entry
  have same := Option.some.inj (actual.symm.trans (observed.trans pair))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  refine ⟨V33.Pinned.registered,rfl,ev.scan,ev.reads,ev.fuel,ev.reserved,
    ⟨a,read,words⟩,bind,?_⟩
  exact fun run => ev.realize ((GuestInput.input_iff p x.batch).mp run)

/-- Exactly the returns premise of Certificates.receipt_140. Rejected
coins require no dump. Exceptional returns keep their original charge. -/
theorem returns {C L : Type} (width : 32 ≤ bits)
    (coins : Finset C) (game : C → Scenario J K) (plans : C → Plan J)
    (logs : C → List (Chronology.Record J)) (impl : C → Outcome)
    (exception : C → Prop) (tag : C → L) (input : L → Data)
    (covered : ∀ c ∈ coins, ¬ exception c → (impl c).result ≠ none →
      Evidence (game c) (plans c) bits fallback (input (tag c)) (logs c) (impl c)) :
    ∀ c ∈ coins, ¬ exception c → ∀ id claim, (impl c).result = some (id,claim) →
      Certificates.Returned iterations (game c) (plans c) (model valid) key bits fallback
        (input (tag c)) (logs c) (impl c) id claim := by
  intro c mem good id claim actual
  have hit : (impl c).result ≠ none := by rw [actual]; exact Option.some_ne_none _
  exact (returned valid width (covered c mem good hit) actual).2.2

#print axioms project_raw
#print axioms project_iff
#print axioms deployment
#print axioms layout
#print axioms export_stream
#print axioms checked_output
#print axioms readback
#print axioms returned
#print axioms returns
end
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseReadback
