import NC4Path
import NC4Bitmap
set_option autoImplicit false

/-!
SYSCOIN. The NC4 header and bounds compose the sparse bytes with the replay.
This is functional equivalence for one given verifier and setup. A Plan
describes its interaction, including checks on the supplied words. The result
says nothing about whether that Plan checks the intended circuit, whether the
accepted statement is true, or whether a caller checks the two returned digests.
-/

namespace NC4.Wire
open Sidecar
open Sidecar.Setup
abbrev Bytes := List Byte
def header : Bytes := [0x4e, 0x43, 0x0c, 0x04]
def limit := maxWords * 4

variable {R : Type} {t : Cache} {p : Plan R} {src : Words} {r : Receipt R}
    {bs : Bytes}

def frame (words : Words) := header ++ Sparse.pack words

def encode (t : Cache) (p : Plan R) (words : Words) : Option Bytes :=
  if words = [] ∨ maxWords < words.length then none else
  Option.bind (replay t true p words) fun a =>
  let packed := Sparse.pack a.retained
  if packed = [] ∨ limit < packed.length + header.length then none else
  some (header ++ packed)

def verify (t : Cache) (p : Plan R) (bytes : Bytes) : Option (Receipt R) :=
  if bytes.length < 9 ∨ limit < bytes.length then none else
  if bytes.take 4 ≠ header then none else
  Option.bind (Sparse.unpack (bytes.drop 4)) fun xs =>
  replay t false p xs

theorem bounds : header.length = 4 ∧ limit = 2097152 ∧ maxWords = Sparse.maxWords := by
  decide

theorem frame_size {words : Words} (cap : words.length ≤ maxWords) :
    (frame words).length =
      8 + (words.length / 32 + 3) / 4 + 4 * (Sparse.body words).2.length := by
  rw [frame, List.length_append, bounds.1, Sparse.pack_length cap]
  omega

theorem min_frame {words : Words} (cap : words.length ≤ maxWords) (ne : words ≠ []) :
    9 ≤ (frame words).length := by
  rw [frame_size cap]
  by_cases small : words.length < 32
  · have nz : 0 < words.length := List.length_pos_iff.mpr ne
    have u : words.length / 32 = 0 := by omega
    have b : (Sparse.body words).2 = words := by rw [Sparse.body,u]; rfl
    rw [b]
    omega
  · omega

private theorem guard_eq {A : Type} {a : A} {x : Option A} {c : Prop} [Decidable c] :
    (if c then none else x) = some a ↔ ¬ c ∧ x = some a := by
  by_cases h : c <;> simp [h]

theorem encode_iff : encode t p src = some bs ↔
    ∃ a, replay t true p src = some a ∧ src ≠ [] ∧
      frame a.retained = bs ∧ bs.length ≤ limit := by
  rw [encode]
  simp only [Option.bind_eq_some_iff,guard_eq,not_or,Nat.not_lt,
    Option.some.injEq]
  constructor
  · rintro ⟨⟨ne,_⟩,a,h,⟨_,le⟩,rfl⟩
    exact ⟨a,h,ne,rfl,by rw [List.length_append,Nat.add_comm]; exact le⟩
  · rintro ⟨a,h,ne,rfl,le⟩
    obtain ⟨_,ha,_,_,cap⟩ := reconstruct h
    have nz : Sparse.pack a.retained ≠ [] := by
      have len := Sparse.pack_length cap
      intro he
      rw [he,List.length_nil] at len
      omega
    refine ⟨⟨ne,ha ▸ (retained_bound h).2⟩,a,h,⟨nz,?_⟩,rfl⟩
    rw [Nat.add_comm]
    rwa [frame,List.length_append] at le

theorem verify_iff : verify t p bs = some r ↔
    bs = frame r.retained ∧ 9 ≤ bs.length ∧ bs.length ≤ limit ∧
    replay t true p r.full = some r := by
  rw [verify]
  simp only [guard_eq,not_or,Nat.not_lt,ne_eq,Decidable.not_not,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨lo,hi⟩,head,xs,bytes,run⟩
    obtain ⟨full,eq,_⟩ := recover run
    refine ⟨?_,lo,hi,full⟩
    rw [frame,eq,(Sparse.pack_unpack bytes).1,← head,List.take_append_drop]
  · rintro ⟨rfl,lo,hi,h⟩
    obtain ⟨run,_,_,_,cap⟩ := reconstruct h
    refine ⟨⟨lo,hi⟩,?_,r.retained,?_,run⟩
    · rfl
    · exact Sparse.unpack_pack cap

/-- A verifier that reads an explicit word first cannot complete without
    retaining at least one word. This rules out the eight-byte empty case. -/
theorem first_word {valid : Word → Bool} {next : Word → Plan R} {mode : Bool}
    (h : replay t mode (.read valid next) src = some r) : r.retained ≠ [] := by
  have w := ((accepted _ _ _ _ _).mp h).1
  cases r with
  | mk ans events rest =>
    cases w
    simp [Receipt.retained,Event.kept]

theorem round_trip (h : encode t p src = some bs)
    (nonempty : ∀ a, replay t true p src = some a → a.retained ≠ []) :
    ∃ a, verify t p bs = some a ∧ replay t true p src = some a ∧
      a.full = src ∧ a.expanded = src.length ∧ a.rest = [] := by
  obtain ⟨a,ha,_,rfl,hi⟩ := encode_iff.mp h
  obtain ⟨_,eq,empty,cost,cap⟩ := reconstruct ha
  refine ⟨a,verify_iff.mpr ⟨rfl,min_frame cap (nonempty a ha),hi,?_⟩,ha,eq,cost,empty⟩
  rwa [eq]

theorem project (h : verify t p bs = some r) :
    encode t p r.full = some bs ∧ replay t true p r.full = some r ∧
      r.expanded = r.full.length ∧ r.full.length ≤ maxWords ∧ r.rest = [] := by
  obtain ⟨eq,lo,hi,full⟩ := verify_iff.mp h
  obtain ⟨small,cap⟩ := retained_bound full
  have ne : r.full ≠ [] := by
    intro zero
    rw [zero,List.length_nil] at small
    have e : r.retained = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [eq,e] at lo
    exact absurd lo (by decide)
  exact ⟨encode_iff.mpr ⟨r,full,ne,eq.symm,hi⟩,full,(sizes r).1.symm,cap,
    (reconstruct full).2.2.1⟩

theorem no_alias {more : Bytes} {s : Receipt R} (h : verify t p bs = some r)
    (k : verify t p more = some s) (same : r.full = s.full) : bs = more ∧ r = s := by
  obtain ⟨a,b,_⟩ := project h
  obtain ⟨c,d,_⟩ := project k
  rw [same,c] at a
  rw [same,d] at b
  exact ⟨(Option.some.inj a).symm,(Option.some.inj b).symm⟩

theorem no_suffix {extra : Bytes} (h : verify t p bs = some r) (ne : extra ≠ []) :
    verify t p (bs ++ extra) = none := by
  cases ok : verify t p (bs ++ extra) with
  | none => rfl
  | some a =>
    have e := (verify_iff.mp h).1
    have f := (verify_iff.mp ok).1
    have first := (reconstruct (project h).2.1).2.2.2.2
    have other := (reconstruct (project ok).2.1).2.2.2.2
    rw [e,frame,frame,List.append_assoc] at f
    have g := List.append_cancel_left f
    have bad := Sparse.reject_trailing (Sparse.unpack_pack first) ne
    rw [g,Sparse.unpack_pack other] at bad
    contradiction

theorem no_prefix {extra : Bytes} (h : verify t p (bs ++ extra) = some r)
    (ne : extra ≠ []) : verify t p bs = none := by
  cases ok : verify t p bs with
  | none => rfl
  | some => rw [no_suffix ok ne] at h; contradiction

/-- For an explicit first read, the wire relation is precisely the accepted
    full stream and the same result, subject to the outer byte cap. -/
theorem exact {valid : Word → Bool} {next : Word → Plan R} :
    encode t (.read valid next) src = some bs ↔
    ∃ a, verify t (.read valid next) bs = some a ∧ a.full = src := by
  constructor
  · intro ok
    obtain ⟨a,h,_,eq,_⟩ := round_trip ok (fun _ w => first_word w)
    exact ⟨a,h,eq⟩
  · rintro ⟨a,ok,rfl⟩
    exact (project ok).1

#print axioms bounds
#print axioms frame_size
#print axioms min_frame
#print axioms encode_iff
#print axioms verify_iff
#print axioms first_word
#print axioms round_trip
#print axioms project
#print axioms no_alias
#print axioms no_suffix
#print axioms no_prefix
#print axioms exact
end NC4.Wire
