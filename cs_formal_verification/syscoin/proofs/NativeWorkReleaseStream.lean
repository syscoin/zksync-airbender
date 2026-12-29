import NativeWorkReleaseCertificate
import NativeCounter

/-!
Check one FF09 Unified terminal call from five byte buffers. Replay the
guarded sparse reader once and compare its entire expansion with the
native verifier input. The NC1 result is separate from the 16 registers.
A replay can identify a historical program. Only `release` requires the
registered image, and `validate` also checks the selected batch.

The source of the buffers, the real call's expected chain reconstruction,
the parent database and the CPU reservation history remain external.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseStream
open NativeChain NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (iterations CompleteSlice)
open V33.NativeRoute (raw copyOut prior zero)
open V33.Guest (Buf Batch regs key outputBytes outputStatement keccak receiptId)
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf)
open ReturnBridge (Native Readback totalsOf)
open ReleaseReadback (model project)
open WorkStops.CPU

structure Files where
  full : Buf
  registers : Buf
  counts : Buf
  carrier : Buf

/-- Tail recursion for large uncompressed inputs. Reject a partial word. -/
private def collect : Buf → Words → Option Words
  | [], acc => some acc.reverse
  | a :: b :: c :: d :: rest, acc => collect rest (NC4.Sparse.quad a b c d :: acc)
  | _, _ => none

def le32 (bs : Buf) := collect bs []

def vector (n : Nat) (bs : Buf) : Option (Fin n → Word) := do
  let ws ← le32 bs
  if h : ws.length = n then some (fun i => ws[i.val]'(h.symm ▸ i.isLt))
  else none

/-- The target for a release comparison is fixed independently of the
dump. Parsing alone says nothing about whether the high words match it. -/
def parse (f : Files) : Option Native := do
  let ws ← le32 f.full
  let out ← vector 16 f.registers
  let cs ← vector 4 f.counts
  return ⟨ws,out,cs,regs key⟩

abbrev Trace := NC4.Sidecar.Receipt Receipt

def readWire (wire : Buf) : Option Trace :=
  NC4.Sparse.ManyPilot.verify V33.Pinned.Anchors.fastTables V33.NativeRoute.Release.plan wire

def decodeCount (a : Native) :=
  (NC1.U32.decode ⟨a.counts 0,a.counts 1,a.counts 2,a.counts 3⟩).map NC1.U32.pair

def copied (a : Native) : Bool :=
  decide (∀ i : Fin 8, a.stream[128 + 3 * (10 + i.val)]? =
    some (a.output ⟨i.val,by omega⟩))

structure Report where
  a : Native
  tr : Trace
  rounds : Nat
  components : Nat

def Report.value (d : Report) := copyOut (raw d.tr.answer)
def Report.totals (d : Report) : Totals := (d.rounds + 3,d.components)
def Report.pair (d : Report) := (d.tr.answer.digest,d.tr.answer.statement)

/-- Common replay, including the historical archive. Compare the COMPLETE
tagged count return before using the decoded program and component counts.
The explicit slot test concerns only x10..17. The higher words change. -/
def check (wire : Buf) (f : Files) : Option Report := do
  let a ← parse f
  let (s,n) ← decodeCount a
  if s ≠ ⟨0,s.unified,0,3⟩ ∨ s.unified = 0 ∨ copied a ≠ true then none else
    let tr ← readWire wire
    if a.meter = tr.answer.wire ∧ List.ofFn a.output = raw tr.answer ∧
        f.carrier = typed (keccak (copyOut (raw tr.answer))) ∧
        a.stream = tr.full then some ⟨a,tr,s.unified,n⟩ else none

def registered (d : Report) := decide (d.value.take 32 = List.ofFn key)

def release (wire : Buf) (f : Files) := (check wire f).filter registered

def validate (wire : Buf) (f : Files) (b : Batch) :=
  (release wire f).filter fun d =>
    decide (d.value.drop 32 = outputBytes b ∧ f.carrier ≠ typed zero)


variable {bs wire : Buf} {f : Files} {a : Native} {d : Report} {b : Batch}
  {bits : Nat} {K J : Type} {x : Input K}

/-- Executable decoder agrees on malformed lengths as well as successes. -/
theorem le32_eq (bs : Buf) : le32 bs = wordsOf bs := by
  have loop (acc : Words) : collect bs acc = (wordsOf bs).map (acc.reverse ++ ·) := by
    induction bs using NC4.Sparse.wordsOf.induct generalizing acc with
    | case1 => simp [collect,wordsOf]
    | case2 a b c d xs ih =>
      rw [collect,ih,wordsOf]
      cases wordsOf xs <;> simp
    | case3 xs _ bad =>
      match xs with
      | [] => simp [collect,wordsOf]
      | [_] => rfl
      | [_,_] => rfl
      | [_,_,_] => rfl
      | _::_::_::_::_ => exact False.elim (bad _ _ _ _ _ rfl)
  simpa [le32] using loop []

theorem vector_iff {n : Nat} {v : Fin n → Word} :
    vector n bs = some v ↔ wordsOf bs = some (List.ofFn v) := by
  simp only [vector,le32_eq,Bind.bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ws,read,ok⟩
    split at ok
    · rename_i len
      rw [read,← Option.some.inj ok]
      congr 1
      apply List.ext_getElem
      · rw [List.length_ofFn,len]
      intro i _ _
      rw [List.getElem_ofFn]
    contradiction
  · intro read
    refine ⟨_,read,?_⟩
    rw [dite_eq_left List.length_ofFn]
    congr 1
    funext i
    rw [List.getElem_ofFn]

structure Parsed (f : Files) (a : Native) : Prop where
  stream : wordsOf f.full = some a.stream
  output : wordsOf f.registers = some (List.ofFn a.output)
  counts : wordsOf f.counts = some (List.ofFn a.counts)
  target : a.expected = regs key

theorem parse_iff : parse f = some a ↔ Parsed f a := by
  simp only [parse,Bind.bind,Option.bind_eq_some_iff,vector_iff,le32_eq,pure,Option.some.injEq]
  constructor
  · rintro ⟨ws,full,out,regs,cs,meter,rfl⟩
    exact ⟨full,regs,meter,rfl⟩
  · intro p
    exact ⟨_,p.stream,_,p.output,_,p.counts,by rw [← p.target]⟩

theorem byte_sizes (p : Parsed f a) :
    f.full.length = 4 * a.stream.length ∧ f.registers.length = 64 ∧ f.counts.length = 16 := by
  have size (ws : Words) : (bytesOf ws).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      change (NC4.Sparse.le w ++ bytesOf ws).length = _
      rw [List.length_append,ih,List.length_cons]
      have four : (NC4.Sparse.le w).length = 4 := rfl
      omega
  rw [← NC4.Sparse.bytes_words p.stream,← NC4.Sparse.bytes_words p.output,
    ← NC4.Sparse.bytes_words p.counts,size,size,size,List.length_ofFn,List.length_ofFn]
  exact ⟨rfl,rfl,rfl⟩

theorem fast_reader (wire : Buf) :
    readWire wire = NC4.Wire.verify V33.NativeRoute.Settlement.cache
      V33.NativeRoute.Release.plan wire := by
  rw [readWire,V33.Pinned.Anchors.fast_eq,NC4.Sparse.ManyPilot.verify_exact]

theorem count_eq (a : Native) : decodeCount a = NC1.decode a.meter :=
  NC1.U32.decode_all _

structure Verified (wire : Buf) (f : Files) (d : Report) : Prop where
  parsed : Parsed f d.a
  copies : ∀ i : Fin 8, d.a.stream[128 + 3 * (10 + i.val)]? =
    some (d.a.output ⟨i.val,by omega⟩)
  source : checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
    keccak wire f.carrier d.tr
  full : d.a.stream = d.tr.full
  output : List.ofFn d.a.output = raw d.tr.answer
  meter : d.a.meter = d.tr.answer.wire
  profile : coreProfile d.tr.answer d.rounds d.components

attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak

theorem verified (ok : check wire f = some d) : Verified wire f d := by
  simp only [check,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,pa,⟨s,n⟩,nc,test⟩ := ok
  dsimp only at test
  split at test
  · contradiction
  rename_i pass
  simp only [not_or,ne_eq,Decidable.not_not] at pass
  simp only [Option.bind_eq_some_iff] at test
  obtain ⟨tr,read,ok⟩ := test
  split at ok
  · rename_i yes
    cases Option.some.inj ok
    obtain ⟨meter,out,tag,full⟩ := yes
    rw [fast_reader] at read
    rw [count_eq,meter] at nc
    have core : coreProfile tr.answer s.unified n :=
      ⟨Nat.pos_of_ne_zero pass.2.1,nc.trans (congrArg (fun z => some (z,n)) pass.1)⟩
    rw [V33.NativeRoute.copy_exact] at tag
    exact ⟨parse_iff.mp pa,of_decide_eq_true pass.2.2,⟨read,⟨_,_,core⟩,tag⟩,
      full,out,meter,core⟩
  contradiction


/-- One sparse verification suffices. Even omitted siblings and inferred
tails are bound by the comparison with the supplied full LE32 file. -/
theorem expansion (ok : check wire f = some d) :
    ReleaseReadback.sameStream wire d.a = true ∧
    NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      d.a.stream = some wire ∧
    NC4.Sidecar.replay V33.NativeRoute.Settlement.cache true V33.NativeRoute.Release.plan
      d.a.stream = some d.tr ∧
    bytesOf d.tr.full = f.full ∧ d.tr.rest = [] := by
  have v := verified ok
  obtain ⟨enc,play,_,_,rest⟩ := NC4.Wire.project v.source.1
  have bytes := NC4.Sparse.bytes_words v.parsed.stream
  rw [v.full] at bytes
  rw [v.full]
  refine ⟨?_,enc,play,bytes,rest⟩
  rw [ReleaseReadback.sameStream,v.full,play]
  exact decide_eq_true (NC4.Sparse.ManyPilot.retained v.source.1).1

/-- Recover the typed carrier and the native and Core byte orders.
Neither file includes any NC1 word. -/
theorem layout (ok : check wire f = some d) :
    project f.registers = some d.pair ∧
    d.value = f.registers.drop 32 ++ f.registers.take 32 ∧
    f.carrier = typed (keccak d.value) ∧ f.carrier.length = 33 := by
  have v := verified ok
  have words := v.parsed.output
  rw [v.output] at words
  have tag : f.carrier = typed (keccak d.value) := by
    rw [Report.value,V33.NativeRoute.copy_exact]
    exact v.source.2.2
  refine ⟨ReleaseReadback.project_iff.mpr ⟨(byte_sizes v.parsed).2.1,words⟩,?_,tag,?_⟩
  · rw [← NC4.Sparse.bytes_words words]
    exact (V33.NativeRoute.copy_halves d.tr.answer).2.2.2
  · rw [tag]
    exact (lengths d.pair.1 d.pair.2 _).2

/-- The guarded machine reader and the normalized return path both emit
these exact swapped bytes for every supported word size and error reader. -/
theorem returned_bytes (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : check wire f = some d) :
    V33.NativeRoute.Release.output bits fallback wire = some d.value ∧
    V33.NativeRoute.returnBytes (· % 2^bits) V33.NativeRoute.Settlement.cache fallback
      (terminal (Counted.components iterations) ReturnBridge.outer V33.Pinned.digest) wire =
      some (f.registers.drop 32 ++ f.registers.take 32) := by
  have ret := V33.NativeRoute.Release.payload_of_checked width fallback (verified ok).source
  refine ⟨ret,?_⟩
  rw [V33.NativeRoute.Release.output,V33.NativeRoute.return_exact,
    V33.Pinned.Anchors.fast_eq] at ret
  rw [← (layout ok).2.1,V33.NativeRoute.return_exact]
  exact FinalImage.output_to_normal ret

/-- The two count obligations in ReturnBridge.reserved use this same
native result. The pair is programs (including the application), components. -/
theorem counts (ok : check wire f = some d) :
    (NC4.Sidecar.replay V33.NativeRoute.Settlement.cache true V33.NativeRoute.Release.plan
      d.a.stream).map (fun tr => tr.answer.wire) = some d.a.meter ∧
    totalsOf d.a.meter = some d.totals ∧
    decodeCount d.a = some (⟨0,d.rounds,0,3⟩,d.components) ∧
    d.a.meter = NC1.encoded ⟨0,d.rounds,0,3⟩ d.components ∧
    0 < d.rounds ∧ 4 ≤ d.rounds + 3 ∧ d.rounds + 3 ≤ 10 ∧
    d.rounds + 3 ≤ d.components ∧ d.components ≤ 4095 := by
  have v := verified ok
  have decoded : NC1.decode d.a.meter = some (⟨0,d.rounds,0,3⟩,d.components) :=
    v.meter.symm ▸ v.profile.2
  obtain ⟨pack,allow,small,enough,cap⟩ := (NC1.decode_spec ..).mp decoded
  have depth : NC1.depth ⟨0,d.rounds,0,3⟩ = d.rounds + 3 := by
    simp [NC1.depth,NC1.bits]; omega
  rw [depth] at small enough
  have programs := (NC1.programs_spec _ _).mpr ⟨allow,depth.symm,small⟩
  have pos := v.profile.1
  refine ⟨?_,?_,by rw [count_eq,decoded],pack,pos,by omega,small,enough,cap⟩
  · rw [(expansion ok).2.2.1,Option.map_some,v.meter]
  · simp only [totalsOf,decoded,Bind.bind,Option.bind,programs]
    rfl


/-- Recover the incoming x26..29 state from the explicit 271-word
header of the captured input. The delegation count is read immediately
after the machine calls. No local or inherited total is supplied. -/
theorem inherited (ok : check wire f = some d) :
    ∃ (s : CompleteSlice), ∃ us bs k,
      Counted.Partition V33.NativeRoute.Settlement.cache iterations s us bs ∧
      d.tr.events = s.events ∧ s.h = d.a.stream.take 271 ∧ s.h.length = 271 ∧
      NC1.decode (child (d.a.stream.take 271)).wire = some (⟨0,d.rounds-1,0,3⟩,k) ∧
      d.a.stream[271 + (Counted.words true us).length]? = some s.b ∧
      d.components = k + us.length + bs.length ∧ k < d.components ∧
      d.components ≤ k + 6 ∧
      (NC1.U32.restore (BitVec.ofNat 32 (us.length + bs.length))
        (NC1.U32.narrow (child s.h).wire)).map NC1.U32.pair =
          some (⟨0,d.rounds-1,0,3⟩,d.components) ∧
      (NC1.U32.finish (BitVec.ofNat 32 d.components)
        (NC1.U32.narrow ⟨0,d.rounds,0,3⟩)).map NC1.U32.view = some d.a.meter := by
  have v := verified ok
  have src := FinalImage.to_checked v.source
  obtain ⟨s,us,bs,r,n,k,cut,ev,source,core,prior,total,lt,cap,_⟩ :=
    Counted.checkedCalls (v := iterations) src
  have eq := Option.some.inj (core.2.symm.trans v.profile.2)
  obtain ⟨state,rfl⟩ := Prod.mk.inj eq
  have round : r = d.rounds := congrArg NC1.Regs.unified state
  subst r
  have frame := source true
  change d.tr.full = _ at frame
  rw [List.append_assoc,List.append_assoc,List.append_assoc] at frame
  have header : s.h = d.a.stream.take 271 := by
    rw [v.full,frame,List.take_left' cut.matched.headlen]
  have meter := Unified.Delegation.Complete.meter (v := Unified.Statement.fixed) src.1 cut ev
  have step := NC1.U32.restored (amount := us.length + bs.length) prior
    (by rw [← Nat.add_assoc,← total]; exact cap)
  rw [← Nat.add_assoc,← total] at step
  have limit := meter.total
  refine ⟨s,us,bs,k,cut,ev,header,cut.matched.headlen,?_,?_,total,lt,by omega,step,?_⟩
  · rw [← header,prior]
  · rw [v.full]
    exact (cut.totals ev true).1
  · rw [v.meter]
    exact (NC1.U32.backed v.profile.2).2.2

/-- The release decision compares all 32 identity bytes. -/
theorem registered_iff (d : Report) :
    registered d = true ↔ d.tr.answer.digest = regs key := by
  have split : payload d.tr.answer.digest d.tr.answer.statement =
      bytesOf (List.ofFn d.tr.answer.digest) ++ bytesOf (List.ofFn d.tr.answer.statement) :=
    List.flatMap_append
  rw [registered,decide_eq_true_eq,Report.value,V33.NativeRoute.copy_exact,split,
    List.take_left' (V33.NativeRoute.digest_length _),← V33.Guest.regs_bytes key]
  constructor
  · intro h
    have words := congrArg wordsOf h
    rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes] at words
    exact Boundary.ofFn_eq (Option.some.inj words)
  · intro h
    rw [h]

theorem other_identity (ok : check wire f = some d) (other : d.tr.answer.digest ≠ regs key) :
    release wire f = none := by
  have no : registered d ≠ true := fun h => other ((registered_iff d).mp h)
  simp [release,ok,no]

theorem validate_iff :
    validate wire f b = some d ↔ check wire f = some d ∧
      d.tr.answer.digest = regs key ∧
      d.value.drop 32 = outputBytes b ∧ f.carrier ≠ typed zero := by
  simp only [validate,release,Option.filter_eq_some_iff,registered_iff,decide_eq_true_eq,and_assoc]

/-- Supply the two byte checks required by ReleaseCertificate.Capture,
without running the slow table, a second replay or a second reader. -/
theorem inspect_stream (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : validate wire f b = some d) :
    ReleaseReadback.inspect bits fallback wire b d.a f.registers f.carrier = true ∧
    ReleaseReadback.sameStream wire d.a = true := by
  obtain ⟨pass,identity,low,nz⟩ := validate_iff.mp ok
  have v := verified pass
  obtain ⟨_,swap,tag,len⟩ := layout pass
  have hi : d.value.take 32 = List.ofFn key :=
    of_decide_eq_true ((registered_iff d).mpr identity)
  refine ⟨?_,(expansion pass).1⟩
  rw [ReleaseReadback.inspect,(returned_bytes width fallback pass).1]
  have size := (byte_sizes v.parsed).2.1
  refine decide_eq_true ⟨size,len,v.parsed.output,?_,swap,tag.symm,nz,hi,low⟩
  have half : (f.registers.drop 32).length = 32 := by rw [List.length_drop,size]
  rw [swap,List.take_left' half] at hi
  rw [v.parsed.target,V33.Guest.regs_bytes,hi]


/-- No batch, active context or reservation is required to check the
program identity. Both comparisons are consequences of the release gate. -/
theorem release_layout (ok : release wire f = some d) :
    (List.ofFn d.a.output).drop 8 = List.ofFn d.a.expected ∧
    d.a.expected = V33.Pinned.imageHash V33.Pinned.approved ∧
    project f.registers = some (regs key,d.tr.answer.statement) := by
  obtain ⟨pass,yes⟩ := Option.filter_eq_some_iff.mp ok
  have id := (registered_iff d).mp yes
  have v := verified pass
  refine ⟨?_,v.parsed.target.trans V33.Pinned.registered,?_⟩
  · rw [v.output,raw,List.drop_left' List.length_ofFn,id,v.parsed.target]
  · rw [(layout pass).1,Report.pair,id]

/-- The parent lookup is independent of the files. Its key is exactly
the typed bytes that passed validation on this call. -/
theorem readback (valid : Digest → Prop) (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : validate x.wire f x.batch = some d)
    (active : x.ctx.active = true)
    (entry : V33.NativeRoute.readAt x.db (prior x.ctx) f.carrier = some true) :
    let v := model valid
    let t := trial v x
    Readback iterations v key bits fallback x d.a ∧ t.record = d.tr ∧
    d.pair = (v.id,t.claim) ∧
    List.ofFn d.a.output = List.ofFn t.claim ++ List.ofFn v.id ∧
    ¬ Different v.carrierHash t.record.answer v.id t.claim ∧
    totalsOf t.record.answer.wire = some d.totals := by
  have pass := (validate_iff.mp ok).1
  have checked := verified pass
  obtain ⟨inspect,stream⟩ := inspect_stream width fallback ok
  obtain ⟨read,pair,words,bind⟩ :=
    ReleaseReadback.readback valid (x := x) width inspect stream active entry
  have src : NC4.Wire.verify (model valid).setup (model valid).reader x.wire = some d.tr :=
    (FinalImage.to_checked checked.source).1
  have same : (trial (model valid) x).record = d.tr := by
    simp only [trial,src,Option.getD_some]
  have id : (model valid).id = regs key := V33.Pinned.registered.symm
  refine ⟨read,same,?_,?_,bind,?_⟩
  · rw [id]
    exact Option.some.inj ((layout pass).1.symm.trans pair)
  · rw [id,words]
  · rw [same,← checked.meter]
    exact (counts pass).2.1

/-- The untagged state bytes are an additional pipeline observation,
distinct from the four tagged NC1 words returned by the verifier. -/
def stateOf (bs : Buf) : Option NC1.Regs := do
  let c ← vector 4 bs
  return ⟨(c 0).toNat,(c 1).toNat,(c 2).toNat,(c 3).toNat⟩

def Report.state (d : Report) : NC1.Regs := ⟨0,d.rounds,0,3⟩

/-- prover_pipeline/src/lib.rs, ensure_recursion_chain_state. -/
def adjusted (expected proven : NC1.Regs) : NC1.Regs :=
  if expected.unified = 0 then expected else
    {expected with unified := max proven.unified expected.unified}

structure History where
  artifactState : Buf
  expectedState : Buf
  expectedDigest : Buf

/-- Check the separately recorded artifact and rebuilt history, and
link the NC1 pair to the final counts of the reservation ticket. -/
def cpu (wire : Buf) (f : Files) (b : Batch) (h : History) (final : Totals) : Option Report := do
  let d ← validate wire f b
  let expected ← stateOf h.expectedState
  if stateOf h.artifactState = some d.state ∧ d.state = adjusted expected d.state ∧
      h.expectedDigest = f.registers.drop 32 ∧ d.totals = final then some d else none

variable {h : History} {final : Totals}

/-- The callers must still associate these bytes with the two actual
record() calls. Their values are checked here, including the max rule. -/
theorem cpu_checked (ok : cpu wire f b h final = some d) :
    validate wire f b = some d ∧ totalsOf d.a.meter = some final ∧
    h.expectedDigest = List.ofFn key ∧
    ∃ artifact expected, stateOf h.artifactState = some artifact ∧
      stateOf h.expectedState = some expected ∧
      NC1.decode d.a.meter = some (d.state,d.components) ∧
      matchesProfile artifact d.state ∧ d.state = adjusted expected d.state := by
  simp only [cpu,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨r,yes,expected,state,test⟩ := ok
  split at test
  · rename_i good
    cases Option.some.inj test
    obtain ⟨artifact,adj,digest,eq⟩ := good
    obtain ⟨pass,id,_⟩ := validate_iff.mp yes
    have high : d.value.take 32 = List.ofFn key :=
      of_decide_eq_true ((registered_iff d).mpr id)
    have size : (f.registers.drop 32).length = 32 := by
      rw [List.length_drop,(byte_sizes (verified pass).parsed).2.1]
    rw [(layout pass).2.1,List.take_left' size] at high
    obtain ⟨_,tot,decode,_,pos,_⟩ := counts pass
    rw [count_eq] at decode
    refine ⟨yes,eq ▸ tot,digest.trans high,d.state,expected,artifact,state,decode,
      ⟨rfl,?_⟩,adj⟩
    simp only [Report.state,Nat.max_eq_left pos]
  contradiction


open Integrated (quota)

variable {α : Type} {used : Bool} {xs : List (Reservation.Attempt α)}
  {ticket : Reservation.Output α}

/-- The actual reserved scope constrains the observed counters in
addition to the general NC1 limits. An archive supplies no such scope. -/
theorem reserved (ok : cpu wire f b h ticket.final = some d)
    (scope : Reservation.replay quota used xs = true)
    (hit : ticket ∈ Reservation.returned xs) :
    (NC4.Sidecar.replay V33.NativeRoute.Settlement.cache true V33.NativeRoute.Release.plan
      d.a.stream).map (fun tr => tr.answer.wire) = some d.a.meter ∧
    totalsOf d.a.meter = some ticket.final ∧
    Reservation.jobs xs = d.components ∧ d.components ≤ 54 ∧ d.rounds + 3 ≤ 5 := by
  obtain ⟨yes,final,_⟩ := cpu_checked ok
  obtain ⟨meter,totals,_⟩ := counts (validate_iff.mp yes).1
  obtain ⟨_,_,_,jobs,_,_,paid⟩ := Reservation.sole_output scope hit
  have bounds := (Reservation.quota scope hit quota).mp paid
  have eq := Option.some.inj (final.symm.trans totals)
  rw [eq] at bounds jobs
  exact ⟨meter,final,jobs,bounds.2.1,bounds.2.2⟩

variable [DecidableEq J] {s : Scenario J K} {plan : Plan J}
  {rs : List (Chronology.Record J)} {result : Option (Digest × Digest)}

/-- Direct constructor for the covered-return premise of JointBound.
Use the real projected pair and the same terminal input, ticket and log.
Coverage of other coins and the meaning of external execution stay open. -/
theorem capture (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (audit : ReadCheck.audit s plan rs = true)
    (events : Chronology.events rs = Reservation.observed xs)
    (scope : Reservation.replay quota used xs = true)
    (hit : ticket ∈ Reservation.returned xs)
    (ok : let y := s.finish (Chronology.seen rs)
          cpu y.wire f y.batch h ticket.final = some d)
    (active : (s.finish (Chronology.seen rs)).ctx.active = true)
    (entry : let y := s.finish (Chronology.seen rs)
             V33.NativeRoute.readAt y.db (prior y.ctx) f.carrier = some true)
    (external : result = some d.pair) :
    ReleaseCertificate.Capture s plan bits fallback rs result := by
  obtain ⟨pass,_,_⟩ := cpu_checked ok
  obtain ⟨inspect,same⟩ := inspect_stream width fallback pass
  exact ⟨audit,⟨α,used,xs,ticket,events,scope,hit⟩,
    ⟨d.a,f.registers,f.carrier,inspect,same,active,entry,
      external.trans (layout (validate_iff.mp pass).1).1.symm⟩⟩

#print axioms le32_eq
#print axioms vector_iff
#print axioms parse_iff
#print axioms byte_sizes
#print axioms fast_reader
#print axioms count_eq
#print axioms verified
#print axioms expansion
#print axioms layout
#print axioms returned_bytes
#print axioms counts
#print axioms inherited
#print axioms registered_iff
#print axioms other_identity
#print axioms validate_iff
#print axioms inspect_stream
#print axioms release_layout
#print axioms readback
#print axioms cpu_checked
#print axioms reserved
#print axioms capture
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseStream
