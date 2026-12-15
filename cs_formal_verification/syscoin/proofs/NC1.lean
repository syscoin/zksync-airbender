import Init
set_option autoImplicit false

/-!
Airbender e39610a689442d72f86576f8684bf3753fe11019, full_statement_verifier/src.
A natural-number model of native_count.rs. Inputs represent unsigned u32 words.
Failure of a checked assertion is none. The meter is initially zero and only
successful updates are reachable. The fourth register is x29.

Each list is assumed to contain exactly the charges for one successful
statement. Count standalone init/teardown in unrolled statements and no extra
charge for folded unified rows. The base contributes one program. Each wrapper,
including the last, contributes one more. The final pair is a shape assumption.
For unrolled_proof_statement.rs:337–364 and unified_circuit_statement.rs:268–295,
assume the recursive input is the exact child record and a successful advance
changes the registers as in Move below. NC1 alone does not verify provenance.
No Rust refinement, proof validity, digest binding, completeness of the caller's
checks, or cryptographic soundness is asserted here.
-/

namespace NC1

-- native_count.rs:16–29. Both loops check room before adding, including zero.
def charge (limit current n : Nat) : Option Nat :=
  if n ≤ limit - current then some (current + n) else none

def scan (limit : Nat) (current : Nat) : List Nat → Option Nat
  | [] => some current
  | x :: xs => (charge limit current x).bind fun next => scan limit next xs

theorem scan_spec {limit current total : Nat} (xs : List Nat) (h : current ≤ limit) :
    scan limit current xs = some total ↔ total = current + xs.sum ∧ total ≤ limit := by
  induction xs generalizing current with
  | nil => simp [scan]; omega
  | cons x xs ih =>
    simp only [scan, charge, List.sum_cons]
    split
    · rw [Option.bind_some, ih (by omega)]
      omega
    · simp; omega

structure Regs where
  unrolled : Nat
  unified : Nat
  compression : Nat
  word : Nat
  deriving DecidableEq, Repr

-- recursion_chain.rs:79–142,170–172,208–210. Only these masks are parseable.
abbrev allowed (m : Nat) :=
  m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 7 ∨ m = 14 ∨ m = 15

def bits (m : Nat) := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2

def depth (s : Regs) := 1 + bits s.word + s.unrolled + s.unified + s.compression

def programs (s : Regs) : Option Nat :=
  if allowed s.word then scan 10 (1 + bits s.word) [s.unrolled, s.unified, s.compression]
  else none

theorem programs_spec (s : Regs) (d : Nat) :
    programs s = some d ↔ allowed s.word ∧ d = depth s ∧ d ≤ 10 := by
  unfold programs
  split
  · rw [scan_spec _ (by unfold bits; omega)]
    simp only [List.sum_cons, List.sum_nil, depth]
    omega
  · simp_all [allowed]

-- Model the shifts and masks directly. The guard w < 2^32 expresses the u32 input type.
def tag : Nat := 0xe6010000
def pack (m n : Nat) := (tag ||| (n <<< 4)) ||| m
def unpack (w : Nat) := (w &&& 15, (w >>> 4) &&& 0xfff)
abbrev tagged (w : Nat) := w < 2^32 ∧ (w &&& 0xffff0000) = tag

theorem pack_eq {m n : Nat} (hm : m < 16) (hn : n ≤ 4095) :
    pack m n = 0xe6010000 + n * 16 + m := by
  unfold pack
  rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt (i := 4) hm]
  have hlo : (n <<< 4) + m < 2^16 := by rw [Nat.shiftLeft_eq]; omega
  rw [show tag = (0xe601 : Nat) <<< 16 by rfl,
    ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem unpack_eq (w : Nat) : unpack w = (w % 16, w / 16 % 4096) := by
  unfold unpack
  rw [Nat.shiftRight_eq_div_pow]
  exact Prod.ext (Nat.and_two_pow_sub_one_eq_mod w 4)
    (Nat.and_two_pow_sub_one_eq_mod (w / 16) 12)

theorem tagged_iff (w : Nat) : tagged w ↔ w / 65536 = 0xe601 := by
  have high : (w &&& 0xffff0000) >>> 16 = (w >>> 16) % 2^16 := by
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_two_pow_sub_one_eq_mod (w >>> 16) 16
  have low := Nat.and_mod_two_pow (a := w) (b := 0xffff0000) (n := 16)
  rw [show (0xffff0000 : Nat) % 2^16 = 0 by rfl, Nat.and_zero] at low
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at high
  unfold tagged tag
  omega

theorem fields (w m n : Nat) :
    tagged w ∧ unpack w = (m, n) ↔ m < 16 ∧ n ≤ 4095 ∧ w = pack m n := by
  rw [tagged_iff, unpack_eq, Prod.mk.injEq]
  constructor
  · intro h
    rw [pack_eq (m := m) (n := n) (by omega) (by omega)]
    omega
  · rintro ⟨hm, hn, hw⟩
    rw [pack_eq hm hn] at hw
    omega

abbrev admissible (s : Regs) (n : Nat) :=
  (programs s).any (fun d => decide (d ≤ n)) = true

theorem admissible_iff (s : Regs) (n : Nat) :
    admissible s n ↔ allowed s.word ∧ depth s ≤ 10 ∧ depth s ≤ n := by
  cases h : programs s with
  | none =>
    have no := programs_spec s (depth s)
    simp [admissible, h] at no ⊢
    omega
  | some d =>
    obtain ⟨ha, rfl, hb⟩ := (programs_spec s d).mp h
    simp [admissible, h, ha, hb]

def encoded (s : Regs) (n : Nat) := {s with word := pack s.word n}

def finish (s : Regs) (n : Nat) : Option Regs :=
  if admissible s n then some (encoded s n) else none

def decode (w : Regs) : Option (Regs × Nat) :=
  let n := (unpack w.word).2
  let s := {w with word := (unpack w.word).1}
  if tagged w.word ∧ admissible s n ∧ n ≤ 4095 then some (s, n) else none

theorem decode_spec (w s : Regs) (n : Nat) :
    decode w = some (s, n) ↔
    w = encoded s n ∧ allowed s.word ∧ depth s ≤ 10 ∧ depth s ≤ n ∧ n ≤ 4095 := by
  constructor
  · unfold decode
    dsimp only
    split
    · rename_i h
      intro eq
      cases Option.some.inj eq
      have a := (admissible_iff _ _).mp h.2.1
      refine ⟨?_, a.1, a.2.1, a.2.2, h.2.2⟩
      have bitsEq := ((fields w.word _ _).mp ⟨h.1, rfl⟩).2.2
      exact congrArg (fun m => {w with word := m}) bitsEq
    · simp
  · rintro ⟨rfl, ha, hd, hl, hn⟩
    have p := (fields (pack s.word n) s.word n).mpr ⟨by unfold allowed at ha; omega, hn, rfl⟩
    have ok := (admissible_iff s n).mpr ⟨ha, hd, hl⟩
    simp [decode, encoded, p.1, p.2, ok, hn]

-- Rust finish trusts the private meter. Derive the missing upper bound from successful
-- updates in Run.exact instead of introducing a stronger check here.
theorem finish_spec {s w : Regs} {n : Nat} (hn : n ≤ 4095) :
    finish s n = some w ↔ decode w = some (s, n) := by
  rw [decode_spec]
  unfold finish
  split
  · rename_i h
    obtain ⟨ha, hd, hl⟩ := (admissible_iff s n).mp h
    simp [ha, hd, hl, hn, eq_comm]
  · rename_i h
    rw [admissible_iff] at h
    simp; omega

def inherit (localCount : Nat) (child : Regs) : Option (Regs × Nat) := do
  let (s, prior) ← decode child
  let total ← charge 4095 localCount prior
  return (s, total)

theorem inherit_spec {xs : List Nat} {l n total : Nat} {child s origin : Regs}
    (localOK : scan 4095 0 xs = some l) (recorded : decode child = some (s, n))
    (ok : inherit l child = some (origin, total)) :
    origin = s ∧ total = n + xs.sum ∧ total ≤ 4095 := by
  have hl := (scan_spec xs (by decide : 0 ≤ 4095)).mp localOK
  simp [inherit, recorded, charge] at ok
  split at ok <;> simp at ok
  · obtain ⟨rfl, rfl⟩ := ok
    exact ⟨rfl, by omega, by omega⟩

-- Projection of a successful try_advance (recursion_chain.rs:410–534).
-- This overapproximates eligibility. Repeats need not have their side conditions here.
inductive Move : Regs → Regs → Prop where
  | unrolled (s) : Move s {s with unrolled := s.unrolled + 1}
  | unified (s) : Move s {s with unified := s.unified + 1}
  | compression (s) : Move s {s with compression := s.compression + 1}
  | milestone (s : Regs) (t : Nat)
      (edge : (s.word = 0 ∧ t = 1) ∨ (s.word = 0 ∧ t = 2) ∨
              (s.word = 1 ∧ t = 3) ∨ (s.word = 2 ∧ t = 6) ∨
              (s.word = 3 ∧ t = 7) ∨ (s.word = 6 ∧ t = 14) ∨
              (s.word = 7 ∧ t = 15)) : Move s {s with word := t}

theorem Move.depth_step {s t} (h : Move s t) : depth t = depth s + 1 := by
  cases h <;> simp only [depth, bits] <;> omega

-- Each innermost base statement begins at empty counters. Its depth is one.
-- The outermost program comes first in the list. Child data is recovered only by inherit.
def start : Regs := ⟨0, 0, 0, 0⟩

inductive Run : List (List Nat) → Regs → Prop where
  | base {xs count w}
      (charges : scan 4095 0 xs = some count) (done : finish start count = some w) :
      Run [xs] w
  | step {earlierLayers child xs count origin total target w}
      (earlier : Run earlierLayers child)
      (charges : scan 4095 0 xs = some count)
      (inherited : inherit count child = some (origin, total))
      (advanced : Move origin target)
      (done : finish target total = some w) :
      Run (xs :: earlierLayers) w

theorem Run.exact {layers wire} (run : Run layers wire) :
    ∃ s, decode wire = some (s, layers.flatten.sum) ∧ depth s = layers.length := by
  induction run with
  | @base xs count w charges done =>
    obtain ⟨eq, bound⟩ := (scan_spec xs (by decide : 0 ≤ 4095)).mp charges
    refine ⟨start, ?_, rfl⟩
    have h := (finish_spec bound).mp done
    simpa [eq] using h
  | @step earlierLayers child xs count origin total target w _ charges inherited advanced done ih =>
    obtain ⟨s, recorded, hd⟩ := ih
    obtain ⟨rfl, eq, bound⟩ := inherit_spec charges recorded inherited
    refine ⟨target, ?_, ?_⟩
    · have h := (finish_spec bound).mp done
      simpa [eq, Nat.add_comm] using h
    · rw [advanced.depth_step, hd, List.length_cons]

theorem Run.limits {layers wire} (run : Run layers wire) :
    layers.length ≤ layers.flatten.sum ∧ layers.flatten.sum ≤ 4095 ∧ layers.length ≤ 10 := by
  obtain ⟨s, decoded, hd⟩ := run.exact
  obtain ⟨_, _, a, b, c⟩ := (decode_spec ..).mp decoded
  omega

-- A unified final machine and one delegation. Extra zero family counts are harmless.
theorem last_pair {layers wire xs} (pair : List.sum xs = 2) (run : Run (xs :: layers) wire) :
    (∃ s, decode wire = some (s, layers.flatten.sum + 2) ∧ depth s = layers.length + 1) ∧
    layers.flatten.sum ≤ 4093 ∧ layers.length ≤ 9 := by
  have h := run.limits
  obtain ⟨s, d, hd⟩ := run.exact
  simp only [List.flatten_cons, List.sum_append, pair, List.length_cons] at h d hd
  refine ⟨⟨s, ?_, hd⟩, by omega⟩
  rwa [Nat.add_comm] at d

-- Necessary AND sufficient for the two count checks on a final pair, given the child
-- record and the projected advance. Other verifier checks are outside this equivalence.
theorem pair_fits {child s t n} (recorded : decode child = some (s, n)) (move : Move s t) :
    (∃ total wire, inherit 2 child = some (s, total) ∧ finish t total = some wire) ↔
    n ≤ 4093 ∧ depth s ≤ 9 := by
  obtain ⟨_, ha, _, hl, _⟩ := (decode_spec ..).mp recorded
  have ht : allowed t.word := by
    cases move <;> simp only [allowed] at * <;> omega
  have hd := move.depth_step
  constructor
  · rintro ⟨total, wire, i, f⟩
    have localOK : scan 4095 0 [1, 1] = some 2 := rfl
    obtain ⟨_, eq, bound⟩ := inherit_spec localOK recorded i
    have dec := (finish_spec bound).mp f
    have dep := ((decode_spec ..).mp dec).2.2.1
    change total = n + 2 at eq
    omega
  · rintro ⟨c, d⟩
    refine ⟨2 + n, encoded t (2 + n), ?_, ?_⟩
    · simp [inherit, recorded, charge, c]
    · have ok := (admissible_iff t (2 + n)).mpr ⟨ht, by omega, by omega⟩
      simp [finish, ok]

-- Non-vacuous arithmetic example from tests/native_count.rs:40–43.
example : Run [[1,0,1], [2,0,2], [3,0,3], [10,0,5], [12,1,8]] ⟨0,3,0,0xe6010302⟩ := by
  have a : Run [[12,1,8]] ⟨0,0,0,0xe6010150⟩ := .base (count := 21) rfl rfl
  have b : Run [[10,0,5], [12,1,8]] ⟨0,0,0,0xe6010242⟩ :=
    .step (count := 15) (total := 36) a rfl rfl (.milestone start 2 (by decide)) rfl
  have c : Run [[3,0,3], [10,0,5], [12,1,8]] ⟨0,1,0,0xe60102a2⟩ :=
    .step (count := 6) (total := 42) b rfl rfl (.unified ⟨0,0,0,2⟩) rfl
  have d : Run [[2,0,2], [3,0,3], [10,0,5], [12,1,8]] ⟨0,2,0,0xe60102e2⟩ :=
    .step (count := 4) (total := 46) c rfl rfl (.unified ⟨0,1,0,2⟩) rfl
  exact .step (count := 2) (total := 48) d rfl rfl (.unified ⟨0,2,0,2⟩) rfl

example : inherit 2 ⟨0,6,0,0xe601ffd3⟩ = some (⟨0,6,0,3⟩, 4095) := by decide
example : finish ⟨0,7,0,3⟩ 4095 = some ⟨0,7,0,0xe601fff3⟩ := by decide
example : decode ⟨0,7,0,0xe601fff3⟩ = some (⟨0,7,0,3⟩, 4095) := by decide
example : inherit 2 ⟨0,6,0,0xe601ffe3⟩ = none := by decide
example : finish ⟨0,8,0,3⟩ 4095 = none := by decide
example : decode ⟨0,0,0,0xe601fff4⟩ = none := by decide
example : decode ⟨0,0,0,0xe602fff3⟩ = none := by decide
example : decode ⟨0,0,0,0xe6010023⟩ = none := by decide

#print axioms scan_spec
#print axioms programs_spec
#print axioms Move.depth_step
#print axioms fields
#print axioms decode_spec
#print axioms finish_spec
#print axioms inherit_spec
#print axioms Run.exact
#print axioms Run.limits
#print axioms last_pair
#print axioms pair_fits
end NC1
