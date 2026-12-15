import NC4

/-!
Ordered NC4 coefficient replay over a field, extending NC4.lean without changes.
Airbender e39610a689442d72f86576f8684bf3753fe11019.
See full_statement_verifier/src/native_sidecar/mod.rs:42–64,96–129 and
verifier/src/generated/common_native140/mod.rs:227–285,580–618.

One stream item is a complete canonical six-word extension coefficient before
sparse packing. We assume the correspondence conditions of NC4, the same
initial state and the same number of coefficient rounds. State includes the
verifier schedule, control data, transcript and any other inputs needed
between coefficient reads. Such inputs (including optional WHIR work data)
are assumed to agree. We do not model their encoding or verify their checks.
No claim about byte transport, Rust refinement, cryptographic binding or
soundness follows. The positive statement covers the full coefficient stream.
-/

set_option autoImplicit false
namespace NC4.Replay
open Lean.Grind

inductive Request (K : Type) where
  | whir (claim : K)
  | gkr (claim weight : K)

inductive Block (K : Type) where
  | whir (a b c : K)
  | gkr (a b c d : K)
  deriving DecidableEq

variable {K S : Type}

def Block.full : Block K → List K
  | .whir a b c => [a, b, c]
  | .gkr a b c d => [a, b, c, d]

section
variable [Field K]

-- The hypothesis refers only to the ordinary, uncompressed round equations.
def satisfies : Request K → Block K → Prop
  | .whir q, .whir a b c => a + (a + b + c) = q
  | .gkr q w, .gkr a b c d => (a + (a + b + c + d)) * w = q
  | _, _ => False

variable [DecidableEq K]

-- The exporter checks the omitted coefficient against the supplied original.
def emit : Request K → Block K → Option (List K)
  | .whir q, .whir a b c => if tail₂ q a b = c then some [a, b] else none
  | .gkr q w, .gkr a b c d =>
    if w = 0 then
      if q = 0 then some [a, b, c, d] else none
    else if tail₃ q w a b c = d then some [a, b, c] else none
  | _, _ => none

def read : Request K → List K → Option (Block K × List K)
  | .whir q, xs => do
    let ((a, b, c), rest) ← readWhir q xs
    if a + (a + b + c) = q then some (.whir a b c, rest) else none
  | .gkr q w, xs => do
    let ((a, b, c, d), rest) ← checkedGkr q w xs
    return (.gkr a b c d, rest)

theorem one {r : Request K} {b : Block K} (h : satisfies r b) :
    ∃ prefixData, emit r b = some prefixData ∧
      ∀ suffix, read r (prefixData ++ suffix) = some (b, suffix) := by
  cases r <;> cases b <;> simp only [satisfies] at h
  case whir.whir q a b c =>
    refine ⟨[a,b], by simp [emit, (quadratic ..).mpr h], fun rest => ?_⟩
    simp [read, (whir_exact q a b c rest).mpr h, h]
  case gkr.gkr q w a b c d =>
    refine ⟨retained w a b c d [], ?_, fun rest => ?_⟩
    · by_cases hw : w = 0
      · subst w
        simp [emit, retained, (zero_weight ..).mp h]
      · simp [emit, retained, hw, (cubic q w a b c d hw).mpr h]
    · have app : retained w a b c d [] ++ rest = retained w a b c d rest := by
        unfold retained
        split <;> rfl
      simp [app, read, (gkr_exact q w a b c d rest).mpr h]
  all_goals contradiction

theorem emit_satisfies {r : Request K} {b : Block K} {xs : List K}
    (e : emit r b = some xs) : satisfies r b := by
  cases r <;> cases b <;> simp only [emit, satisfies] at e ⊢
  case whir.whir q a b c =>
    rw [← quadratic]
    split at e <;> first | assumption | contradiction
  case gkr.gkr q w a b c d =>
    by_cases hw : w = 0
    · subst w
      rw [zero_weight]
      simp at e
      exact e.1
    · rw [← cubic q w a b c d hw]
      simp [hw] at e
      exact e.1
  all_goals contradiction
end

-- Commit the complete block first. Then draw the challenge, evaluate the
-- polynomial, update the GKR prefactor as appropriate, and proceed to the
-- next request. Both functions may depend on the full state and block.
structure Machine (K S : Type) where
  request : S → Request K
  commit : S → Block K → S
  advance : S → Block K → S

def Machine.tick (m : Machine K S) (s : S) (b : Block K) : S × S :=
  let committed := m.commit s b
  (committed, m.advance committed b)

abbrev Trace (K S : Type) := List (Block K × S × S)

-- Reference trace of the original, uncompressed rounds.
def trace (m : Machine K S) (s : S) : List (Block K) → Trace K S
  | [] => []
  | b :: bs => (b, m.tick s b) :: trace m (m.tick s b).2 bs

theorem trace_data (m : Machine K S) (s : S) (bs : List (Block K)) :
    (trace m s bs).map Prod.fst = bs := by
  induction bs generalizing s <;> simp_all [trace]

variable [Field K]

def valid (m : Machine K S) (s : S) : List (Block K) → Prop
  | [] => True
  | b :: bs => satisfies (m.request s) b ∧ valid m (m.tick s b).2 bs

variable [DecidableEq K]

def encode (m : Machine K S) (s : S) : List (Block K) → Option (List K)
  | [] => some []
  | b :: bs => do
    let chunk ← emit (m.request s) b
    let tail ← encode m (m.tick s b).2 bs
    return chunk ++ tail

-- No original blocks, per-round shapes, weights or lengths are given to replay.
def decode (m : Machine K S) (s : S) : Nat → List K → Option (Trace K S × List K)
  | 0, xs => some ([], xs)
  | n+1, xs => do
    let (b, rem) ← read (m.request s) xs
    let states := m.tick s b
    let (events, rest) ← decode m states.2 n rem
    return ((b, states) :: events, rest)

theorem ordered {m : Machine K S} {s : S} {bs : List (Block K)} (h : valid m s bs) :
    ∃ wire, encode m s bs = some wire ∧
      ∀ suffix, decode m s bs.length (wire ++ suffix) = some (trace m s bs, suffix) := by
  induction bs generalizing s with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨first, later⟩ := h
    obtain ⟨chunk, emitOK, readOK⟩ := one first
    obtain ⟨tail, encodeOK, decodeOK⟩ := ih later
    refine ⟨chunk ++ tail, by simp [encode, emitOK, encodeOK], fun suffix => ?_⟩
    simp [List.append_assoc, decode, readOK, decodeOK, trace]

theorem encode_valid {m : Machine K S} {s : S} {bs : List (Block K)} {wire : List K}
    (h : encode m s bs = some wire) : valid m s bs := by
  induction bs generalizing s wire with
  | nil => trivial
  | cons b bs ih =>
    cases first : emit (m.request s) b with
    | none => simp [encode, first] at h
    | some chunk =>
      cases rest : encode m (m.tick s b).2 bs with
      | none => simp [encode, first, rest] at h
      | some tail => exact ⟨emit_satisfies first, ih rest⟩

-- For any successful export, recover the original flat coefficient stream,
-- the state after every commitment and subsequent update, and the exact suffix.
theorem reconstructed {m : Machine K S} {s : S} {bs : List (Block K)} {wire : List K}
    (h : encode m s bs = some wire) (suffix : List K) :
    (decode m s bs.length (wire ++ suffix)).map (fun (events, rest) =>
       ((events.map Prod.fst).flatMap Block.full, events.map Prod.snd, rest)) =
      some (bs.flatMap Block.full, (trace m s bs).map Prod.snd, suffix) := by
  obtain ⟨w, e, replay⟩ := ordered (encode_valid h)
  have eq : w = wire := Option.some.inj (e.symm.trans h)
  subst w
  rw [replay]
  simp only [Option.map_some, trace_data]

#print axioms one
#print axioms emit_satisfies
#print axioms trace_data
#print axioms ordered
#print axioms encode_valid
#print axioms reconstructed

end NC4.Replay
