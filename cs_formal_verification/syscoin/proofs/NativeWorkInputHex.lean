import NativeWorkReleaseBinding

/-!
The default file path in tools/cli/src/main.rs:338–369 passes the trimmed
string to prover_pipeline/src/lib.rs:2691–2704. This module starts with
the bytes after successful UTF-8 reading and trimming. An observed read
failure is distinct from --input-file being absent. The RPC and JSON
decoders are separate paths.

Each chunk has eight bytes. Rust unsigned radix conversion permits an
initial plus and upper-case digits. A canonical string is sufficient to
recover the words, but it is not the only encoding. The bytes compared
with the guest are the little-endian serialization of the decoded words.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.InputHex
open V33.Guest (Buf)
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open ReleaseBinding (Switches start)
open FixedExecution (Bound Settlement Config Image Tape selection)

def digit (b : BitVec 8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n-55)
  else if 97 ≤ n ∧ n ≤ 102 then some (n-87)
  else none

def number : Buf → Option Nat
  | [] => some 0
  | b :: bs => do
    let n ← digit b
    let k ← number bs
    return n * 16^bs.length + k

theorem digit_lt {b : BitVec 8} {n : Nat} (h : digit b = some n) : n < 16 := by
  unfold digit at h
  dsimp only at h
  split_ifs at h <;> cases h <;> omega

theorem number_lt {bs : Buf} {k : Nat} (h : number bs = some k) :
    k < 16^bs.length := by
  induction bs generalizing k with
  | nil => cases h; decide
  | cons b bs ih =>
    rw [number] at h
    obtain ⟨a,da,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,dc,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.length_cons,pow_succ']
    have step := Nat.mul_le_mul_right (16^bs.length) (digit_lt da)
    rw [Nat.succ_mul] at step
    have := ih dc
    omega

def unsigned : Buf → Buf
  | [] => []
  | b :: bs => if b = 43 then bs else b :: bs

def parse (bs : Buf) : Option Word := do
  guard (bs.length = 8)
  let k ← number (unsigned bs)
  return BitVec.ofNat 32 k

theorem parse_iff (bs : Buf) (w : Word) :
    parse bs = some w ↔ bs.length = 8 ∧ number (unsigned bs) = some w.toNat := by
  have shrinks : (unsigned bs).length ≤ bs.length := by
    cases bs with
    | nil => exact Nat.le_refl _
    | cons b bs => rw [unsigned]; split <;> simp
  by_cases len : bs.length = 8
  · simp only [parse,len,guard,↓reduceIte,Bind.bind,pure,Option.bind_some,true_and]
    cases h : number (unsigned bs) with
    | none => simp
    | some n =>
      have bound : n < 2^32 := by
        have step := number_lt h
        have m : (unsigned bs).length ≤ 8 := by omega
        exact lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide : 0 < 16) m)
      simp only [Option.bind_some, Option.some.injEq]
      exact ⟨fun eq => by subst w; exact (Nat.mod_eq_of_lt bound).symm,
        fun eq => by rw [eq]; simp⟩
  · simp [parse,len,guard]

def decode : Buf → Option Words
  | [] => some []
  | a::b::c::d::e::f::g::h::xs => do
    let w ← parse [a,b,c,d,e,f,g,h]
    let ws ← decode xs
    return w :: ws
  | _ => none

inductive Chunks : Buf → Words → Prop where
  | nil : Chunks [] []
  | cons {bs tail : Buf} {w : Word} {ws : Words} :
      bs.length = 8 → number (unsigned bs) = some w.toNat →
      Chunks tail ws → Chunks (bs ++ tail) (w :: ws)

theorem eight {bs : Buf} (len : bs.length = 8) (xs : Buf) :
    decode (bs ++ xs) = (parse bs).bind fun w => (decode xs).map (w :: ·) := by
  rcases bs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨h,_|tail⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp only [List.cons_append,List.nil_append,decode,Bind.bind,pure]
  cases parse [a,b,c,d,e,f,g,h] <;> cases decode xs <;> rfl

theorem decode_iff (bs : Buf) (ws : Words) :
    decode bs = some ws ↔ Chunks bs ws := by
  constructor
  · induction bs using decode.induct generalizing ws with
    | case1 => intro eq; cases eq; exact .nil
    | case2 a b c d e f g h xs ih =>
      rw [decode]
      intro ok
      obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨vs,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      have claim := (parse_iff _ _).mp read
      exact Chunks.cons claim.1 claim.2 (ih _ tail)
    | case3 xs h =>
      intro eq
      rw [decode] at eq <;> first | assumption | contradiction
  · intro hs
    induction hs with
    | nil => rfl
    | cons len val _ ih =>
      rw [eight len,(parse_iff _ _).mpr ⟨len,val⟩,ih]
      rfl

theorem exact_size {bs : Buf} {ws : Words} (h : decode bs = some ws) :
    bs.length = 8 * ws.length := by
  replace h := (decode_iff bs ws).mp h
  induction h with
  | nil => rfl
  | cons len _ _ ih => rw [List.length_append, List.length_cons,len,ih]; omega

def symbol (n : Nat) : BitVec 8 := BitVec.ofNat 8 (if n < 10 then 48+n else 87+n)

theorem symbol_spec {n : Nat} (small : n < 16) :
    digit (symbol n) = some n ∧ symbol n ≠ 43 := by
  have low : (if n < 10 then 48+n else 87+n) < 2^8 := by split <;> omega
  have val : (symbol n).toNat = (if n < 10 then 48+n else 87+n) :=
    Nat.mod_eq_of_lt low
  constructor
  · simp only [digit,val]
    split_ifs <;> first | omega | (apply congrArg some; omega)
  · intro eq
    rw [eq] at val
    change 43 = _ at val
    split at val <;> omega

def render : Nat → Nat → Buf
  | 0, _ => []
  | k+1, n => symbol (n / 16^k) :: render k (n % 16^k)

theorem rendered (k n : Nat) (ok : n < 16^k) :
    (render k n).length = k ∧ unsigned (render k n) = render k n ∧
      number (render k n) = some n := by
  induction k generalizing n with
  | zero => have : n = 0 := by simpa using ok
            subst n; exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have pos : 0 < 16^k := Nat.pow_pos (by decide)
    obtain ⟨len,_,read⟩ := ih (n % 16^k) (Nat.mod_lt _ pos)
    have quot : n / 16^k < 16 := by rw [Nat.div_lt_iff_lt_mul pos]; rwa [pow_succ'] at ok
    obtain ⟨hit,ne⟩ := symbol_spec quot
    rw [render,List.length_cons,len,unsigned,ite_eq_right ne,number]
    simp only [hit,read,len,Bind.bind,pure,Option.bind_some,Option.some.injEq,true_and]
    rw [Nat.mul_comm,Nat.div_add_mod]

def encode (ws : Words) := ws.flatMap fun w => render 8 w.toNat

theorem roundtrip (ws : Words) : decode (encode ws) = some ws := by
  apply (decode_iff _ _).mpr
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    obtain ⟨len,u,v⟩ := rendered 8 w.toNat w.isLt
    exact Chunks.cons len (u ▸ v) ih

inductive File where
  | noArgument
  | failed
  | trimmed (bytes : Buf)

def observed : File → Tape
  | .noArgument => .absent
  | .failed => .unknown
  | .trimmed bs => match decode bs with
    | none => .unknown
    | some ws => .hex ws

theorem input_iff (bs : Buf) (ws : Words) :
    (observed (.trimmed bs)).words = some ws ↔ Chunks bs ws := by
  rw [← decode_iff]
  rw [observed]
  cases decode bs <;> rfl

variable {U : Type} (x : Switches) (s : Settlement) (scope : Nat) (cfg : Config U)
  (im : Image)

theorem unreadable : start x s scope cfg im (observed .failed) = none := by
  unfold start
  split <;> rfl

theorem no_default {bs : Buf} (miss : decode bs = none) :
    start x s scope cfg im (observed (.trimmed bs)) = none := by
  simp only [observed,miss]
  exact unreadable x s scope cfg im

/-- This criterion concerns admission only. The actual proving attempt can
still fail after reservation, even if the input parses and the pins agree. -/
theorem preflight (bs : Buf) :
    (start x s scope cfg im (observed (.trimmed bs))).isSome = true ↔
      ReleaseBinding.route x = .audited ∧ (∃ ws, Chunks bs ws) ∧ cfg.ok = true ∧
      x.id = s.pending.number ∧ s.old.number.toNat + 1 = x.id.toNat ∧
      V33.Group4.Guest.accepts im.bin im.text = true := by
  rw [ReleaseBinding.start_iff]
  have input : (observed (.trimmed bs)).words.isSome = true ↔ ∃ ws, Chunks bs ws := by
    rw [Option.isSome_iff_exists]
    exact exists_congr fun ws => input_iff bs ws
  rw [input]

theorem selected {bs : Buf} {b : Bound U}
    (ok : start x s scope cfg im (observed (.trimmed bs)) = some b) :
    Chunks bs b.app.nd ∧ bs.length = 8*b.app.nd.length ∧ b.guest.raw = bytesOf b.app.nd ∧
    (selection b).batchId = s.pending.number ∧ s.old.number.toNat + 1 = x.id.toNat := by
  have pass := (ReleaseBinding.start_iff s scope cfg im (observed (.trimmed bs)) x).mp
    (Option.isSome_iff_exists.mpr ⟨b,ok⟩)
  rw [start, ite_eq_left pass.1] at ok
  obtain ⟨words,_,_,raw,id,_⟩ := FixedExecution.admission b ok
  have chunks := (input_iff _ _).mp words
  exact ⟨chunks,exact_size ((decode_iff _ _).mpr chunks),raw,id,pass.2.2.2.2.1⟩

theorem same_json (ws : Words) :
    (observed (.trimmed (encode ws))).words = (Tape.json (bytesOf ws)).words := by
  rw [observed,roundtrip,(FixedExecution.json_exact _ _).mpr rfl]
  rfl

theorem same_selection (ws : Words) :
    start x s scope cfg im (observed (.trimmed (encode ws))) =
      start x s scope cfg im (.json (bytesOf ws)) := by
  unfold start
  split
  · simp only [FixedExecution.bind,same_json]
  · rfl

theorem controls :
    decode [] = some [] ∧ decode [48] = none ∧
    decode [43,48,48,48,48,48,48,70] = some [15] ∧
    decode [48,120,48,48,48,48,48,70] = none ∧
    decode [102,102,102,102,102,102,102,102] = some [4294967295] := by
  decide +kernel

#print axioms digit_lt
#print axioms number_lt
#print axioms parse_iff
#print axioms eight
#print axioms decode_iff
#print axioms exact_size
#print axioms symbol_spec
#print axioms rendered
#print axioms roundtrip
#print axioms input_iff
#print axioms unreadable
#print axioms no_default
#print axioms preflight
#print axioms selected
#print axioms same_json
#print axioms same_selection
#print axioms controls

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.InputHex
