import NC4ManyWire
import NativeCounted

/-! SYSCOIN. A return-value boundary for the modeled caller. Given success on a
particular wire, cache and plan, no separate NC1 count, event trace or
decompressed tape is supplied. Child admission remains a separate obligation.
See the accompanying notes for external implementation obligations. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace RetainedEpilogue.Entry
open NativeChain NativeChain.Boundary
open Counted
open NC4.Sidecar (Words Plan replay)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NC4.Sparse.ManyPilot (verify)

variable {A B : Type} {t : Cache} {p : Plan Receipt} {wire result : Bytes}

/-- Value projection of src/native/src/lib.rs:6–22. Only a qualifying
counter shape emits the encoded recursion identity and statement.
The modeled verifier runs the indexed group decoder, not the spec unpacker. -/
def check (t : Cache) (p : Plan Receipt) (wire : Bytes) : Option Bytes := do
  let recpt ← verify t p wire
  let (state, _) ← NC1.decode recpt.answer.wire
  if state.unrolled = 0 ∧ 0 < state.unified ∧ state.compression = 0 ∧ state.word = 3 then
    some (payload recpt.answer.digest recpt.answer.statement)
  else none

theorem check_iff : check t p wire = some result ↔
    ∃ trace rounds n, NC4.Wire.verify t p wire = some trace ∧
      coreProfile trace.answer rounds n ∧
      result = payload trace.answer.digest trace.answer.statement := by
  simp only [check, NC4.Sparse.ManyPilot.verify_exact, Bind.bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨trace,run,⟨⟨u,r,c,w⟩,n⟩,decoded,ok⟩
    dsimp only at ok
    split at ok
    · rename_i eq
      obtain ⟨rfl,pos,rfl,rfl⟩ := eq
      exact ⟨trace,r,n,run,⟨pos,decoded⟩,(Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨trace,r,n,run,⟨pos,decoded⟩,rfl⟩
    exact ⟨trace,run,_,decoded,ite_eq_left ⟨rfl,pos,rfl,rfl⟩⟩

/-- C++ checks a supplied identifier separately from the Rust return.
The hash here is a function parameter, not a proof about Keccak. -/
def accept (hash : Keccak) (t : Cache) (p : Plan Receipt) (wire carrier : Bytes) : Bool :=
  if carrier.length ≠ 33 ∨ carrier.head? ≠ some 2 then false else
  match check t p wire with
  | none => false
  | some b => decide (carrier.drop 1 = List.ofFn (hash b))

theorem accept_iff (hash : Keccak) (carrier : Bytes) :
    accept hash t p wire carrier = true ↔
    ∃ trace, checked t p hash wire carrier trace := by
  constructor
  · intro ok
    unfold accept at ok
    split at ok
    · contradiction
    rename_i guard
    simp only [not_or,ne_eq,Decidable.not_not] at guard
    cases run : check t p wire with
    | none => simp [run] at ok
    | some b =>
      simp only [run,decide_eq_true_eq] at ok
      obtain ⟨trace,r,n,v,prof,eq⟩ := check_iff.mp run
      refine ⟨trace,v,⟨r,n,prof⟩,?_⟩
      rw [← eq]
      cases carrier with
      | nil => simp at guard
      | cons h rest =>
        have hh : h = 2 := Option.some.inj guard.2
        change rest = _ at ok
        rw [hh,ok]
        rfl
  · rintro ⟨trace,v,⟨r,n,prof⟩,rfl⟩
    have ok : check t p wire = some (payload trace.answer.digest trace.answer.statement) :=
      check_iff.mpr ⟨trace,r,n,v,prof,rfl⟩
    simp [accept,ok,typed]

theorem no_extension (ok : check t p wire = some result) {more : Bytes} (ne : more ≠ []) :
    check t p (wire ++ more) = none := by
  obtain ⟨_,_,_,run,_,_⟩ := check_iff.mp ok
  simp only [check,NC4.Sparse.ManyPilot.verify_exact,NC4.Wire.no_suffix run ne]
  rfl

theorem no_truncation {more : Bytes} (ok : check t p (wire ++ more) = some result)
    (ne : more ≠ []) : check t p wire = none := by
  cases e : check t p wire with
  | none => rfl
  | some a =>
    rw [no_extension e ne] at ok
    contradiction

variable {v : Iterations A B} {c : Checks} {digest : Words → Digest}

/-- One observed 64-byte output on one wire yields the exact retained and
expanded tapes, the callback cursor and count, and a child count on the
same execution. No hash equality is inverted to manufacture a child. -/
theorem extract (hash : Keccak) (ok : check t (terminal (components v) c digest) wire = some result) :
    result.length = 64 ∧ (typed (hash result)).length = 33 ∧
    ∃ trace s us bs r n k, NC4.Wire.verify t (terminal (components v) c digest) wire = some trace ∧
      checked t (terminal (components v) c digest) hash wire (typed (hash result)) trace ∧
      result = payload trace.answer.digest trace.answer.statement ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      replay t true (terminal (components v) c digest) trace.full = some trace ∧
      trace.rest = [] ∧ trace.full.length ≤ 524288 ∧
      Partition t v s us bs ∧ trace.events = s.events ∧
      (∀ enc, trace.source enc = s.h ++ words enc us ++ [s.b] ++ words enc bs ++ s.last) ∧
      coreProfile trace.answer r n ∧ NC1.programs ⟨0,r,0,3⟩ = some (r + 3) ∧ r + 3 ≤ 10 ∧ r + 3 ≤ n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + us.length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨trace,rr,nn,run,profile,eq⟩ := check_iff.mp ok
  -- Form the expected carrier from the observed output. This is a local
  -- calculation only. No existence of an on-chain index entry is assumed.
  have modeled : checked t (terminal (components v) c digest) hash wire (typed (hash result)) trace :=
    ⟨run,⟨rr,nn,profile⟩,by rw [eq]⟩
  obtain ⟨s,us,bs,r,n,k,part,events,tapes,core,childEq,count,lt,cap,_⟩ := checkedCalls modeled
  obtain ⟨retained,_,full,rest⟩ := NC4.Sparse.ManyPilot.retained run
  have fullsize := (NC4.Wire.project run).2.2.2.1
  obtain ⟨_,allowed,depth,lo,_⟩ := (NC1.decode_spec ..).mp core.2
  have size : NC1.depth ⟨0,r,0,3⟩ = r + 3 := by
    simp [NC1.depth,NC1.bits]; omega
  exact ⟨eq ▸ (lengths trace.answer.digest trace.answer.statement (hash result)).1,
    (lengths trace.answer.digest trace.answer.statement (hash result)).2,
    trace,s,us,bs,r,n,k,run,modeled,eq,retained,full,rest,fullsize,part,events,tapes,core,
    (NC1.programs_spec ..).mpr ⟨allowed,size.symm,by omega⟩,size ▸ depth,size ▸ lo,childEq,count,lt,cap⟩

/-- The byte result pins both ABI words, without an injectivity
hypothesis on the digest. The equality below does not prove index provenance. -/
theorem at_query {hash : Keccak} {index : Hash → Hash} {id claim : Digest}
    (ok : check t p wire = some result)
    (hit : found hash index id claim)
    (agrees : typed (index (hash (payload id claim))) = typed (hash result)) :
    (result ≠ payload id claim ∧ hash result = hash (payload id claim)) ∨
    ∃ trace, NC4.Wire.verify t p wire = some trace ∧
      trace.answer.digest = id ∧ trace.answer.statement = claim ∧ result = payload id claim := by
  obtain ⟨trace,r,n,run,profile,eq⟩ := check_iff.mp ok
  have source : checked t p hash wire (typed (index (hash (payload id claim)))) trace :=
    ⟨run,⟨r,n,profile⟩,by rw [agrees,eq]⟩
  rcases match_or_collision hit source with clash | ⟨same,st⟩
  · left
    rw [eq]
    exact clash
  · exact .inr ⟨trace,run,same,st,by rw [eq,same,st]⟩

/-- The actual supplied identifier passes the separate model equality test.
Neither a receipt nor its counters are part of this hypothesis. -/
theorem carrier_count {hash : Keccak} {carrier : Bytes}
    (ok : accept hash t (terminal (components v) c digest) wire carrier = true) :
    ∃ trace s us bs r n k,
      checked t (terminal (components v) c digest) hash wire carrier trace ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t v s us bs ∧ trace.events = s.events ∧
      (∀ enc, trace.source enc = s.h ++ words enc us ++ [s.b] ++ words enc bs ++ s.last) ∧
      coreProfile trace.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n = k + us.length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨trace,verified⟩ := (accept_iff hash carrier).mp ok
  obtain ⟨s,us,bs,r,n,k,part,events,tapes,core,childEq,count,lt,cap,_⟩ := checkedCalls verified
  obtain ⟨_,_,depth,lo,_⟩ := (NC1.decode_spec ..).mp core.2
  have size : NC1.depth ⟨0,r,0,3⟩ = r + 3 := by
    simp [NC1.depth,NC1.bits]; omega
  exact ⟨trace,s,us,bs,r,n,k,verified,(NC4.Sparse.ManyPilot.retained verified.1).1,
    part,events,tapes,core,childEq,size ▸ depth,size ▸ lo,count,lt,cap⟩

#print axioms carrier_count
#print axioms accept_iff
#print axioms at_query
#print axioms check_iff
#print axioms no_extension
#print axioms no_truncation
#print axioms extract
end RetainedEpilogue.Entry
