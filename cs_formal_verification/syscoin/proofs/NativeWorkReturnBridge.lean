import NativeWorkGate
import NativeWorkWidths
import NativeFinalABI
import NativeProgram
import NativeWorkHashRead

/-!
FF09. Compare a non-base unified return with the normalized receipt model.
The source projection must use the very same artifact, stream, NC4 export,
parent view and application input. A successful verifier call does not by
itself provide an export, a published carrier, an index hit or a guest run.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReturnBridge
open NativeChain NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open WorkView WorkStops.CPU RetainedEpilogue V33.NativeRoute
open V33.Guest (Buf regs)
open NC4.Sidecar (Word Words)
open scoped Classical

variable {U B J K σ α : Type} {v : Release} {key : Boundary.Hash} {bits : Nat}
  {it : Counted.Iterations U B} {fallback : Adapter.Reader} {x : Input K}

/-- Same outer checks as Settlement.release with unopened children. -/
def outer : Checks := ⟨V33.Pinned.imageHash, fun _ _ _ _ => False⟩

def guarded (it : Counted.Iterations U B) :=
  FinalImage.exactTerminal (Counted.components it) outer V33.Pinned.digest

/-- Instantiate with the deployed tables and iterations. For the registered
v33 key the last field is V33.Pinned.registered. The hash used for the
typed carrier and the application semantics are still fields of v. -/
structure Deployment (v : Release) (key : Boundary.Hash) (bits : Nat)
    (it : Counted.Iterations U B) : Prop where
  width : 32 ≤ bits
  limit : ABI.LocalBounds v.setup it
  reader : v.reader = terminal (Counted.components it) outer V33.Pinned.digest
  image : v.image = V33.Pinned.approved
  hash : v.chainHash = V33.Pinned.imageHash
  registered : regs key = V33.Pinned.imageHash V33.Pinned.approved

theorem profile (d : Deployment v key bits it) : Profile v key bits := by
  refine ⟨?_,d.width,U,B,it,outer,V33.Pinned.digest,d.reader,d.limit⟩
  rw [Release.id,d.hash,d.image,d.registered]

def passes (it : Counted.Iterations U B) (v : Release) (key : Boundary.Hash)
    (bits : Nat) (fallback : Adapter.Reader) (x : Input K) : Prop :=
  ABI.accepts (· % 2^bits) v.carrierHash fallback v.setup (guarded it) x.wire
    (typed (identifier v key x)) = true

/-- Positive direction only. Never remove the final image guards from the
implementation. Both readers have the same trace on a guarded success. -/
theorem carrier_of_pass (d : Deployment v key bits it)
    (ok : passes it v key bits fallback x) : carrier v key bits fallback x := by
  rw [carrier,d.reader]
  exact FinalImage.accepts_to_normal ok

/-- The native verifier returns a pair, not a 20-word Core payload.
x10..25 are the low statement and high recursion identity. The four
additional x26..29 words go to Count::decode. The stream is the input
of native_verify_unified_in_mode, not the application's input_words. -/
structure Native where
  stream : Words
  output : Fin 16 → Word
  counts : Fin 4 → Word
  expected : Digest

def Native.meter (a : Native) : NC1.Regs :=
  ⟨(a.counts 0).toNat,(a.counts 1).toNat,(a.counts 2).toNat,(a.counts 3).toNat⟩

/-- Projection obligations for the same call. In particular the parent
echo is an independent observation at 0x67. The CLI never supplies it. -/
structure Readback (it : Counted.Iterations U B) (v : Release) (key : Boundary.Hash)
    (bits : Nat) (fallback : Adapter.Reader) (x : Input K) (a : Native) : Prop where
  core : passes it v key bits fallback x
  exportWire : NC4.Wire.encode v.setup (guarded it) a.stream = some x.wire
  -- unified_circuit_statement.rs:215-219, register values with two timestamp limbs.
  copied : ∀ i : Fin 8, a.stream[128 + 3 * (10 + i.val)]? =
    some (a.output ⟨i.val,by omega⟩)
  -- prover_pipeline/src/lib.rs:2251-2261 and the trusted chain reconstruction.
  checkedHigh : (List.ofFn a.output).drop 8 = List.ofFn a.expected
  trustedHigh : a.expected = V33.Pinned.imageHash V33.Pinned.approved
  nonzero : identifier v key x ≠ zero
  echo : invoke x.db (prior x.ctx) x.ctx.active 0x67
    (V33.NativeRoute.query (identifier v key x)) = some (List.ofFn (identifier v key x))

variable {a : Native}

/-- The first 271 words of the full stream are explicit. The eight loads
are in bounds, so none can obtain the default of the Lean word accessor. -/
theorem statement_slots {wire tag : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (src : checked v.setup (terminal (Counted.components it) outer V33.Pinned.digest)
      v.carrierHash wire tag tr) (i : Fin 8) :
    tr.full[128 + 3 * (10 + i.val)]? = some (tr.answer.statement i) := by
  obtain ⟨z,_,_,_,matched,events,_,_,_,_,_,_,carry,_⟩ := fromChecked src
  obtain ⟨us,bs,part⟩ := Counted.partition matched
  have tape := part.source events true
  rw [List.append_assoc,List.append_assoc,List.append_assoc] at tape
  have pos : 128 + 3 * (10 + i.val) < z.h.length := by rw [matched.headlen]; omega
  change (tr.source true)[128 + 3 * (10 + i.val)]? = _
  rw [carry,tape,List.getElem?_append_left pos]
  simp only [child,value,atWord,List.getElem?_eq_getElem pos,Option.getD_some]

theorem reader (d : Deployment v key bits it) (r : Readback it v key bits fallback x a) :
    let t := trial v x
    accepted v t ∧ t.record.full = a.stream ∧
    NC4.Sparse.ManyPilot.decode (x.wire.drop 4) = some t.record.retained ∧
    (List.ofFn a.output).take 8 = List.ofFn t.record.answer.statement ∧
    (List.ofFn a.output).drop 8 = List.ofFn v.id ∧
    returnBytes (· % 2^bits) v.setup fallback v.reader x.wire =
      some (copyOut (raw t.record.answer)) ∧
    NC4.Sidecar.replay v.setup true (guarded it) a.stream = some t.record := by
  have p := profile d
  have yes : hit v key x :=
    (verify_iff ..).mpr ⟨r.nonzero,(echo_iff _ _ _ _ r.nonzero).mp r.echo⟩
  have ok := (Machine.selected fallback p x).mpr ⟨yes,carrier_of_pass d r.core⟩
  obtain ⟨tr,src⟩ := (FinalImage.machine_checked d.width d.limit).mp r.core
  have normal : NC4.Wire.verify v.setup v.reader x.wire = some tr := by
    rw [d.reader]
    exact (FinalImage.to_checked src).1
  have same : (trial v x).record = tr := by
    simp only [trial,normal,Option.getD_some]
  obtain ⟨u,read,full,stream,_,_⟩ := NC4.Wire.round_trip r.exportWire
    (fun _ h => NC4.Wire.first_word h)
  have eq : u = tr := Option.some.inj (read.symm.trans src.1)
  subst u
  have exactRead := FinalImage.to_checked src
  have low : (List.ofFn a.output).take 8 = List.ofFn tr.answer.statement := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.length_ofFn] at hj
    have slot := statement_slots (v := v) (it := it) exactRead ⟨i,hj⟩
    rw [stream,r.copied] at slot
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    exact Option.some.inj slot
  have high : (List.ofFn a.output).drop 8 = List.ofFn v.id := by
    rw [r.checkedHigh,r.trustedHigh,Release.id,d.hash,d.image]
  refine ⟨ok,?_,?_,?_,high,Machine.returned fallback p x ok,?_⟩
  · rw [same,stream]
  · rw [same]
    exact (NC4.Sparse.ManyPilot.retained normal).1
  · rw [same,low]
  · rw [same,full]

/-- Neither hash injectivity nor equality of the full return is assumed. -/
theorem payload_cases (d : Deployment v key bits it)
    (r : Readback it v key bits fallback x a) :
    let t := trial v x
    Different v.carrierHash t.record.answer v.id t.claim ∨
      (raw t.record.answer = List.ofFn a.output ∧
       copyOut (List.ofFn a.output) = payload v.id t.claim) := by
  obtain ⟨ok,_,_,low,high,_⟩ := reader d r
  rcases match_or_collision ok.1 ok.2 with clash | ⟨ident,statement⟩
  · exact .inl clash
  right
  have same : raw (trial v x).record.answer = List.ofFn a.output := by
    rw [raw,ident,← low,← high,List.take_append_drop]
  exact ⟨same,by rw [← same,copy_exact,ident,statement]⟩

/-- Use Exit.run n (boot image ws), Exit.stopped and Exit.result for the
guest interpretation. The input is the decoded prover input handled by
prove_words, distinct from the stream in Native. -/
structure Application (σ : Type) where
  inputWords : Words
  proverInput : Buf
  budget : Nat
  run : Words → Nat → Option σ
  stopped : σ → Prop
  result : σ → Nat → Digest

def Application.finishes (app : Application σ) (ws : Words) (c : Digest) : Prop :=
  ∃ n st, n ≤ app.budget ∧ app.run ws n = some st ∧ app.stopped st ∧
    app.result st 10 = c ∧ app.result st 18 = blank

/-- Specialize model to the witness in Guest.Boot.InputExecution.
Realization concerns the actual application and the same tape. There is no
implication from receipt acceptance to the existence of an execution. -/
structure ExecutionLink (app : Application σ) (runs : Digest → Prop)
    (out : Outcome) (c : Digest) : Prop where
  decoded : NC4.Sparse.wordsOf app.proverInput = some app.inputWords
  model : runs c → ∃ ws, NC4.Sparse.bytesOf ws = app.proverInput ∧ app.finishes ws c
  realize : app.finishes app.inputWords c → out.executes c

variable {app : Application σ} {s : Scenario J K} {h : Seen J} {out : Outcome}

theorem execution {runs : Digest → Prop} {c : Digest}
    (e : ExecutionLink app runs out c) : runs c → out.executes c := by
  intro run
  obtain ⟨ws,bytes,done⟩ := e.model run
  have eq := e.decoded
  rw [← bytes,NC4.Sparse.words_bytes,Option.some.injEq] at eq
  exact e.realize (eq ▸ done)

/-- The result projection concerns an external Outcome. It never equates
an artifact or a batch ID to an adapter hit. Only the two specific
payloads must be bound. A byte comparison can discharge binding. -/
structure Comparison (it : Counted.Iterations U B) (v : Release) (key : Boundary.Hash)
    (bits : Nat) (fallback : Adapter.Reader) (s : Scenario J K) (h : Seen J)
    (out : Outcome) (a : Native) (app : Application σ) : Prop where
  log : authentic s h
  fuel : h.length ≤ s.fuel
  stop : s.next h = none
  read : Readback it v key bits fallback (s.finish h) a
  projected : ∀ id c, out.result = some (id,c) →
    List.ofFn a.output = List.ofFn c ++ List.ofFn id
  binding : ¬ Different v.carrierHash (trial v (s.finish h)).record.answer
    v.id (trial v (s.finish h)).claim
  application : ExecutionLink app (s.executes h) out (trial v (s.finish h)).claim

theorem conforms_of_return (d : Deployment v key bits it)
    (w : Comparison it v key bits fallback s h out a app) :
    conforms s v key h out := by
  refine ⟨⟨w.log,w.fuel,w.stop⟩,?_⟩
  intro id c real
  have packed : copyOut (List.ofFn a.output) = payload id c := by
    rw [w.projected id c real]
    exact copy_exact ⟨c,id,NC1.start⟩
  have pair := payload_eq (packed.symm.trans ((payload_cases d w.read).resolve_left w.binding).2)
  have yes := ((Machine.selected fallback (profile d) (s.finish h)).mp (reader d w.read).1).1
  rw [pair.1,pair.2,(profile d).keyEq]
  exact ⟨ite_eq_left yes,execution w.application⟩

variable {b : Quota} {plan : Plan J}

/-- A post-run check, including every issued occurrence. -/
theorem certified_of_return (d : Deployment v key bits it)
    (w : Comparison it v key bits fallback s h out a app)
    {lookups : Nat} {sizes : List Nat}
    (matched : (issued plan h).Perm (grouped lookups sizes))
    (passed : outputCheck b lookups sizes = true) :
    certified b plan s v key h out :=
  fun _ => ⟨(output_spec b _ _ _ matched).mp passed,conforms_of_return d w⟩

def totalsOf (w : NC1.Regs) : Option Totals := do
  let (state,n) ← NC1.decode w
  let programs ← NC1.programs state
  return (programs,n)

/-- Separate reserved CPU application. The inventory must be linked to
the same verifier call and to actual starts, including discarded work.
The four synthetic programs in pow_chain.rs cannot supply the width
premise for the full schedule. The bound counts WHIR starts only. -/
theorem reserved (d : Deployment v key bits it)
    (w : Comparison it v key bits fallback s h out a app)
    {used : Bool} {xs : List (Reservation.Attempt α)} {ticket : Reservation.Output α}
    {logs : List (List Widths.Entry)}
    (scope : Reservation.replay ⟨54,54,5⟩ used xs = true)
    (returned : ticket ∈ Reservation.returned xs)
    (meter : (NC4.Sidecar.replay v.setup true (guarded it) a.stream).map
      (fun tr => tr.answer.wire) = some a.meter)
    (counted : totalsOf a.meter = some ticket.final)
    (starts : (issued plan h).Perm (Reservation.launches xs))
    (widths : List.Forall₂ (fun run es => Widths.captureOK Widths.ff09 run es = true)
      ticket.runs.reverse logs.reverse) :
    certified ⟨54,54,5⟩ plan s v key h out ∧
    totalsOf (trial v (s.finish h)).record.answer.wire = some ticket.final ∧
    ((Reservation.observed xs).filterMap Widths.whir).length ≤ 1890 := by
  obtain ⟨_,_,_,_,_,_,paid⟩ := Reservation.sole_output scope returned
  refine ⟨fun _ => ⟨(check_perm _ starts).mpr paid,conforms_of_return d w⟩,?_,
    Widths.ff09_scope scope returned widths⟩
  have replay := (reader d w.read).2.2.2.2.2.2
  rw [replay,Option.map_some,Option.some.injEq] at meter
  rw [meter,counted]

/-- Supply the correspondence premise of gated_140. Rejections need
no comparison. Exceptions are counted over the original sample space. -/
theorem correspondence {C : Type} (d : Deployment v key bits it)
    (coins exceptions : Finset C) (plans : C → Plan J) (game : C → Scenario J K)
    (book : C → Seen J) (impl : C → Outcome) (apps : C → Application σ)
    (fallback : Adapter.Reader) {m : Nat}
    (covered : ∀ c ∈ coins, c ∉ exceptions → (impl c).result ≠ none →
      ∃ a lookups sizes,
        Comparison it v key bits fallback (game c) (book c) (impl c) a (apps c) ∧
        (issued (plans c) (book c)).Perm (grouped lookups sizes) ∧
        outputCheck b lookups sizes = true)
    (cost : exceptions.card * 2^209 ≤ m * coins.card) :
    (coins.filter fun c =>
      ¬ certified b (plans c) (game c) v key (book c) (impl c)).card *
        2^209 ≤ m * coins.card := by
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans cost
  intro c hc
  obtain ⟨mem,no⟩ := Finset.mem_filter.mp hc
  by_contra outside
  apply no
  intro real
  obtain ⟨_,_,_,w,matched,passed⟩ := covered c mem outside real
  exact certified_of_return d w matched passed real

/-- Separate ideal-table transport. A guarded carrier covers the reader
part. The implication from validity to execution has a different direction
and domain from ExecutionLink. No per-table coverage follows from a run. -/
theorem transport {F : Type} (d : Deployment v key bits it) (space : Finset F)
    (input : F → Input K) (runs : F → Digest → Prop) (fallback : Adapter.Reader)
    {units : Nat}
    (cost : (space.filter fun f => hit v key (input f) ∧
      (¬ passes it v key bits fallback (input f) ∨
       (v.valid (trial v (input f)).claim ∧ ¬ runs f (trial v (input f)).claim))).card *
         2^209 ≤ units * space.card) :
    (space.filter fun f =>
      Adapter.discrepancy v key bits fallback (input f) (runs f)).card *
        2^209 ≤ units * space.card := by
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans cost
  intro f hf
  obtain ⟨mem,yes,gap⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨mem,yes,gap.imp_left (fun no ok => no (carrier_of_pass d ok))⟩

/-- Evidence for the pair actually returned on this call. The array is in
native order. ExecutionLink is indexed by the external claim, before its
equality to the trial claim has been proved. -/
structure OutputLink (it : Counted.Iterations U B) (v : Release) (key : Boundary.Hash)
    (bits : Nat) (fallback : Adapter.Reader) (s : Scenario J K) (h : Seen J)
    (out : Outcome) (a : Native) (app : Application σ) (id claim : Digest) : Prop where
  read : Readback it v key bits fallback (s.finish h) a
  words : List.ofFn a.output = List.ofFn claim ++ List.ofFn id
  binding : ¬ Different v.carrierHash (trial v (s.finish h)).record.answer
    v.id (trial v (s.finish h)).claim
  application : ExecutionLink app (s.executes h) out claim

/-- Use one recorded history for the caller, reader and application.
The paired conclusion also supplies the result field of the composition
interface. Publication and its inventory are checked separately. -/
theorem covered_return (d : Deployment v key bits it)
    (ev : HashRead.Evidence s h) (fuel : h.length ≤ s.fuel) (stop : s.next h = none)
    {id claim : Digest} (ret : out.result = some (id,claim))
    (link : OutputLink it v key bits fallback s h out a app id claim) :
    Comparison it v key bits fallback s h out a app ∧
    id = v.id ∧ claim = (trial v (s.finish h)).claim ∧ hit v key (s.finish h) ∧
    (s.executes h claim → out.executes claim) := by
  have log := HashRead.complete_log ev fuel stop
  have bytes : copyOut (List.ofFn a.output) = payload id claim := by
    rw [link.words]
    exact copy_exact ⟨claim,id,NC1.start⟩
  have same := (payload_cases d link.read).resolve_left link.binding
  obtain ⟨hi,lo⟩ := payload_eq (bytes.symm.trans same.2)
  have yes := ((Machine.selected fallback (profile d) (s.finish h)).mp (reader d link.read).1).1
  refine ⟨⟨log.1,log.2.1,log.2.2,link.read,?_,link.binding,?_⟩,
    hi,lo,yes,execution link.application⟩
  · intro ident c result
    have pair := Option.some.inj (result.symm.trans ret)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact link.words
  · rw [← lo]
    exact link.application

/-- The exception charge is for returns in the original ensemble. A
rejection needs no records or dummy output. Every covered success uses
the same coin for its log, paired result, application and issued starts. -/
theorem correspondence_of_records {C : Type} (d : Deployment v key bits it)
    (coins : Finset C) (exception : C → Prop) (plans : C → Plan J)
    (game : C → Scenario J K) (book : C → Seen J) (impl : C → Outcome)
    (apps : C → Application σ) (fallback : Adapter.Reader) {m : Nat}
    (covered : ∀ c ∈ coins, ¬ exception c → ∀ id claim,
      (impl c).result = some (id,claim) →
      HashRead.Evidence (game c) (book c) ∧
      (book c).length ≤ (game c).fuel ∧ (game c).next (book c) = none ∧
      ∃ a lookups sizes,
        OutputLink it v key bits fallback (game c) (book c) (impl c) a (apps c) id claim ∧
        (issued (plans c) (book c)).Perm (grouped lookups sizes) ∧
        outputCheck b lookups sizes = true)
    (cost : (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card *
      2^209 ≤ m * coins.card) :
    (coins.filter fun c =>
      ¬ certified b (plans c) (game c) v key (book c) (impl c)).card *
        2^209 ≤ m * coins.card := by
  refine correspondence d coins
    (coins.filter fun c => (impl c).result ≠ none ∧ exception c)
    plans game book impl apps fallback ?_ cost
  intro c mem outside returned
  have good : ¬ exception c :=
    fun bad => outside (Finset.mem_filter.mpr ⟨mem,returned,bad⟩)
  obtain ⟨⟨id,claim⟩,ret⟩ := Option.ne_none_iff_exists'.mp returned
  obtain ⟨ev,fuel,stop,a,lookups,sizes,link,matched,passed⟩ := covered c mem good id claim ret
  exact ⟨a,lookups,sizes,(covered_return d ev fuel stop ret link).1,matched,passed⟩

#print axioms profile
#print axioms carrier_of_pass
#print axioms statement_slots
#print axioms reader
#print axioms payload_cases
#print axioms execution
#print axioms conforms_of_return
#print axioms certified_of_return
#print axioms reserved
#print axioms correspondence
#print axioms transport
#print axioms covered_return
#print axioms correspondence_of_records
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReturnBridge
end
