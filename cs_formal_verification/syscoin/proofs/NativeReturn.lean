import NativeEntry
import NC4Return

/-! SYSCOIN. Start from a value-returning reader with a sticky validity bit.
Success in the model forces the observed output, both word tapes and counters.
For finite machine counters, reduce the remaining width obligation to an upper
bound *per generated callback* on implicit words. Cache misses add zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace RetainedEpilogue.ABI
open NativeChain NativeChain.Boundary
open Counted
open NC4.Sidecar (Word Words Event Plan Walk run run_sound replay stream)
open NC4.Sidecar.Setup (Cache)
open NC4.Sidecar.Cursor (readWire)
open NC4.Wire (Bytes)

variable {A B : Type} {t : Cache} {v : Iterations A B} {c : Checks}
    {digest : Words → Digest} {wire : Bytes} {p : Plan Receipt}

def implicitWords (es : List Event) : Nat :=
  6 * es.countP isTail + 8 * es.countP isHit

def Within (t : Cache) (f : Step A) : Prop :=
  ∀ i a es out, Walk t (f i a) es out → implicitWords es ≤ 1048576

structure LocalBounds (t : Cache) (v : Iterations A B) : Prop where
  machines : ∀ h, Within t (machineStep v h)
  blakes : ∀ h a b, Within t (v.blake h a b)

theorem series_width {f : Step A} (bound : Within t f) {i : Nat} {a out : A}
    {xs : List (Call A)} (seq : Series t f i a xs out) :
    (words true xs).length ≤ (words false xs).length + xs.length * 1048576 := by
  induction seq with
  | nil => simp [words,stream]
  | @step j before after last es rest walk _ ih =>
    have width := widths es
    have cap := bound _ _ _ _ walk
    unfold implicitWords at cap
    rw [words_cons, words_cons, List.length_append, List.length_append, List.length_cons]
    dsimp only
    omega

/-- At most 4095 callbacks. The input contributes at most 2^19 words,
leaving strictly more than 4095 times 2^20 words before u32 wraps. -/
theorem no_wrap (limit : LocalBounds t v)
    {ws : Words} (size : ws.length ≤ 524288)
    {r : NC4.Sidecar.Receipt Receipt}
    (trace : run t false (terminal (components v) c digest) ws = some r)
    (last : r.rest = []) : r.expanded < 2^32 := by
  obtain ⟨walk,input⟩ := run_sound trace
  obtain ⟨s,ok,events,_⟩ := splitTerminal walk
  obtain ⟨us,bs,parts⟩ := partition ok
  have hu := series_width (limit.machines _) parts.machines
  have hb := series_width (limit.blakes _ _ _) parts.blakes
  have bound : us.length + bs.length ≤ 4095 := by
    rw [parts.machineCount,parts.blakeCount]; exact ok.cap
  rw [last,List.append_nil] at input
  rw [input,(parts.totals events false).2.1] at size
  rw [← (NC4.Sidecar.sizes r).1]
  change (r.source true).length < _
  rw [(parts.totals events true).2.1]
  omega

theorem replay_decode (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (limit : LocalBounds t v) {ws : Words} (size : ws.length ≤ 524288) :
    NC4.Sidecar.Cursor.result (· % (2^bits)) t false bad (terminal (components v) c digest) ws =
    NC4.Sidecar.Cursor.result id t false bad (terminal (components v) c digest) ws := by
  rw [NC4.Sidecar.Cursor.result_run,NC4.Sidecar.Cursor.result_run]
  cases h : run t false (terminal (components v) c digest) ws with
  | none => rfl
  | some r =>
    by_cases last : r.rest = []
    · have lt := Nat.lt_of_lt_of_le (no_wrap limit size h last)
          (Nat.pow_le_pow_right (show 0 < 2 by decide) platform)
      simp [Nat.mod_eq_of_lt lt]
    · simp [last]

theorem machine_wire (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (limit : LocalBounds t v) (bs : Bytes) :
    readWire (· % (2^bits)) t bad (terminal (components v) c digest) bs =
    readWire id t bad (terminal (components v) c digest) bs := by
  unfold readWire
  split
  · rfl
  split
  · rfl
  cases e : NC4.Sparse.ManyPilot.decode (bs.drop 4) with
  | none => rfl
  | some ws =>
    have bound := ((NC4.Sparse.ManyPilot.canonical _ _).mp e).1
    simp only [Bind.bind,Option.bind]
    rw [replay_decode bits platform bad limit bound]

/-- Project just the Rust call's value and its NC1 status word. No tape or
expanded length appears in the interface. -/
def output (counter : Nat → Nat) (t : Cache) (bad : Word → Word)
    (p : Plan Receipt) (wire : Bytes) : Option Bytes := do
  let answer ← readWire counter t bad p wire
  let (state, _) ← NC1.decode answer.wire
  if state.unrolled = 0 ∧ 0 < state.unified ∧ state.compression = 0 ∧ state.word = 3 then
    some (payload answer.digest answer.statement)
  else none

theorem output_exact (bad : Word → Word) (t : Cache) (p : Plan Receipt) (bs : Bytes) :
    output id t bad p bs = Entry.check t p bs := by
  rw [output,NC4.Sidecar.Cursor.wire_eq,Entry.check,NC4.Sparse.ManyPilot.verify_exact]
  cases NC4.Wire.verify t p bs <;> rfl

def accepts (counter : Nat → Nat) (hash : Keccak) (bad : Word → Word)
    (t : Cache) (p : Plan Receipt) (wire carrier : Bytes) : Bool :=
  if carrier.length ≠ 33 ∨ carrier.head? ≠ some 2 then false else
  match output counter t bad p wire with
  | none => false
  | some b => decide (carrier.drop 1 = List.ofFn (hash b))

theorem accepts_exact (hash : Keccak) (bad : Word → Word) (t : Cache)
    (p : Plan Receipt) (bs carrier : Bytes) :
    accepts id hash bad t p bs carrier = Entry.accept hash t p bs carrier := by
  rw [accepts,output_exact,Entry.accept]
  cases Entry.check t p bs <;> rfl

theorem machine_accepts (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (limit : LocalBounds t v) (hash : Keccak) (bs carrier : Bytes) :
    accepts (· % (2^bits)) hash bad t (terminal (components v) c digest) bs carrier =
    Entry.accept hash t (terminal (components v) c digest) bs carrier := by
  rw [← accepts_exact hash bad, accepts, accepts]
  unfold output
  rw [machine_wire bits platform bad limit]

theorem receipt (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (limit : LocalBounds t v) {hash : Keccak} {carrier : Bytes}
    (ok : accepts (· % (2^bits)) hash bad t (terminal (components v) c digest) wire carrier = true) :
    ∃ trace s us bs r n k,
      checked t (terminal (components v) c digest) hash wire carrier trace ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t v s us bs ∧ trace.events = s.events ∧
      replay t true (terminal (components v) c digest) trace.full = some trace ∧
      trace.full.length = trace.retained.length + implicitWords trace.events ∧
      trace.full.length ≤ 524288 ∧
      (∀ enc, (trace.source enc)[271 + (words enc us).length]? = some s.b) ∧
      coreProfile trace.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n = k + us.length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  rw [machine_accepts bits platform bad limit] at ok
  obtain ⟨trace,s,us,bs,r,n,k,verified,retained,part,events,_,core,childEq,depth,lo,count,lt,cap⟩ :=
    Entry.carrier_count ok
  have width : trace.full.length = trace.retained.length + implicitWords trace.events := by
    have w := widths trace.events
    rw [NC4.Sidecar.stream_eq,NC4.Sidecar.stream_eq,Nat.add_assoc] at w
    exact w
  exact ⟨trace,s,us,bs,r,n,k,verified,retained,part,events,
    (NC4.Sparse.ManyPilot.retained verified.1).2.2.1,width,(NC4.Wire.project verified.1).2.2.2.1,
    fun enc => (part.totals events enc).1,core,childEq,depth,lo,count,lt,cap⟩

#print axioms output_exact
#print axioms accepts_exact
#print axioms machine_accepts
#print axioms receipt
#print axioms series_width
#print axioms no_wrap
#print axioms replay_decode
#print axioms machine_wire
end RetainedEpilogue.ABI
