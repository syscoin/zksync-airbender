import NativeUnwind
import NC4Wire

/-!
SYSCOIN. Modeled receipt boundary at Core 6d0deb02 and Era 03ddca08.
The NC4 plan, extraction of its invocation and origin of the selected
0x67 value are external premises. The expected ABI words must be the raw
32-byte encodings specified below. No hash injectivity is presumed.
-/
set_option autoImplicit false
namespace NativeChain.Boundary

open NC4

abbrev Hash := Fin 32 → Sparse.Byte
abbrev Keccak := Wire.Bytes → Hash

/-- Core serializes x18–x25 first, then x10–x17. Each word is little endian.
The counters x26–x29 are checked separately and are outside these bytes. -/
def payload (id claim : Digest) : Wire.Bytes :=
  Sparse.bytesOf (List.ofFn id ++ List.ofFn claim)

def typed (id : Hash) : Wire.Bytes := 2 :: List.ofFn id

theorem lengths (id claim : Digest) (h : Hash) :
    (payload id claim).length = 64 ∧ (typed h).length = 33 := by
  have size : ∀ words, (Sparse.bytesOf words).length = 4 * words.length := by
    intro words
    induction words with
    | nil => rfl
    | cons w ws ih =>
      change (Sparse.le w ++ Sparse.bytesOf ws).length = _
      rw [List.length_append, ih, List.length_cons]
      have leLen : (Sparse.le w).length = 4 := rfl
      omega
  simp [payload, typed, size]

theorem ofFn_eq {α : Type} {n : Nat} {f g : Fin n → α}
    (e : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have h := congrArg (fun xs => xs[i.val]?) e
  simpa [List.getElem?_ofFn, i.isLt] using h

theorem payload_eq {id claim id' claim' : Digest}
    (eq : payload id claim = payload id' claim') : id = id' ∧ claim = claim' := by
  unfold payload at eq
  have same := congrArg Sparse.wordsOf eq
  rw [Sparse.words_bytes, Sparse.words_bytes] at same
  obtain ⟨a,b⟩ := List.append_inj (Option.some.inj same) (by simp)
  exact ⟨ofFn_eq a, ofFn_eq b⟩

def checked (cache : Sidecar.Setup.Cache) (plan : Sidecar.Plan Receipt)
    (hash : Keccak) (wire carrier : Wire.Bytes) (rec : Sidecar.Receipt Receipt) : Prop :=
  Wire.verify cache plan wire = some rec ∧
  (∃ rounds n, 0 < rounds ∧ NC1.decode rec.answer.wire = some (⟨0,rounds,0,3⟩, n)) ∧
  carrier = typed (hash (payload rec.answer.digest rec.answer.statement))

/-- A matching, nonzero result at the selected block. The inputs are
already decoded ABI words. The actual call also checks the array lengths. -/
def found (hash : Keccak) (index : Hash → Hash) (id claim : Digest) : Prop :=
  let key := hash (payload id claim)
  key ≠ (fun _ => 0) ∧ index key = key

variable {cache : Sidecar.Setup.Cache} {plan : Sidecar.Plan Receipt}
  {hash : Keccak} {index : Hash → Hash} {id claim : Digest}
  {wire : Wire.Bytes} {rec : Sidecar.Receipt Receipt}

/-- A collision between the indexed Core output and this exact ABI query.
The digest function is left abstract. -/
def Different (hash : Keccak) (answer : Receipt) (id claim : Digest) : Prop :=
  let a := payload answer.digest answer.statement
  let b := payload id claim
  a ≠ b ∧ hash a = hash b

theorem match_or_collision
    (hit : found hash index id claim)
    (source : checked cache plan hash wire (typed (index (hash (payload id claim)))) rec) :
    Different hash rec.answer id claim ∨
    (rec.answer.digest = id ∧ rec.answer.statement = claim) := by
  have same := source.2.2
  rw [hit.2] at same
  have tag := ofFn_eq (List.cons.inj same).2
  by_cases eq : payload rec.answer.digest rec.answer.statement = payload id claim
  · exact .inr (payload_eq eq)
  · exact .inl ⟨eq,tag.symm⟩

/-- Relate an actual modeled byte stream and the output of the projected
root. Neither merely reading an index nor parsing NC4 provides this premise. -/
theorem indexed {K : Type} {p : Projection K} {root : K}
    {c : Checks} {app unrolled bridge unified : Digest}
    (hit : found hash index id claim)
    (source : checked cache plan hash wire (typed (index (hash (payload id claim)))) rec)
    (expected : id = c.hash (trusted app unrolled bridge unified))
    (a : p.admitted root) (rootEq : p.receipt root = rec.answer) :
    (Wire.encode cache plan rec.full = some wire ∧
      Sidecar.replay cache true plan rec.full = some rec ∧ rec.rest = []) ∧
    (Different hash rec.answer id claim ∨ Missing c p root ∨
      Collision c (trusted app unrolled bridge unified) p root ∨
      (BaseChecked c app claim ∧ ∃ artifact count,
        Complete c (trusted app unrolled bridge unified) p root artifact count)) := by
  obtain ⟨enc, replay, _, _, rest⟩ := Wire.project source.1
  refine ⟨⟨enc,replay,rest⟩, ?_⟩
  rcases match_or_collision hit source with diff | ⟨dig,statement⟩
  · exact .inl diff
  obtain ⟨r,n,pos,dec⟩ := source.2.1
  have profile : matchesProfile ⟨0,r,0,3⟩ ⟨0,r,0,3⟩ :=
    ⟨rfl, by simp [Nat.max_eq_left pos]⟩
  rw [← rootEq] at dig statement dec
  rcases outer_alternatives a (dig.trans expected) statement dec profile with miss | clash | ok
  · exact .inr (.inl miss)
  · exact .inr (.inr (.inl clash))
  · exact .inr (.inr (.inr ⟨ok.1, _, n, ok.2⟩))

#print axioms lengths
#print axioms ofFn_eq
#print axioms payload_eq
#print axioms match_or_collision
#print axioms indexed
end NativeChain.Boundary
