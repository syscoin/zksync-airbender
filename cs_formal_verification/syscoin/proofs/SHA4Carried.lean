import SHA4Caller
import Sha256Group4Carry

/-! Decoded SHA-256 arithmetic for the active four-round invocation.
    Composition of the selector, caller and two-limb addition models. -/
namespace SHA4.Carried

open Syscoin.SHA256Group4.E39610A6
open Selected Caller

def limbs (x : W) : Carry.Word := (x.toNat % 65536, x.toNat / 65536)
def word32 (w : Carry.Word) : W := BitVec.ofNat 32 (Carry.pack w)

theorem split_valid (x : W) : Carry.valid (limbs x) := by
  have := x.isLt
  unfold Carry.valid limbs
  dsimp only
  omega

theorem packed (x : W) : word32 (limbs x) = x := by
  unfold word32 Carry.pack limbs
  simp only [Nat.mod_add_div, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem split_back {w : Carry.Word} (v : Carry.valid w) : limbs (word32 w) = w := by
  unfold Carry.valid at v
  unfold limbs word32 Carry.pack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w.1 + 65536 * w.2 < 2^32 by omega)]
  apply Prod.ext <;> dsimp only <;> omega

/-- The selected constant enters the adder with exactly the two weighted
    selector limbs. No value is lost or added by decoding and splitting it. -/
theorem selector_limbs {s : Nat → Bool} {lo hi : Nat} (hr : Row s lo hi) (j : Fin 4) :
    limbs (rowWord s j) = (rowLimb s j.val 0, rowLimb s j.val 1) := by
  obtain ⟨_, hg, eq⟩ := indexedConstant hr
  obtain ⟨el, eh, _⟩ := eq j
  obtain ⟨hl, hh, _⟩ := Syscoin.SHA256Group4.E39610A6.table ⟨lo,hg⟩ j
  have inv (u v : Nat) (hu : u < 65536) (hv : v < 65536) :
      limbs (joinLimbs u v) = (u, v) := by
    unfold limbs
    rw [join_exact hu hv]
    apply Prod.ext <;> dsimp only <;> omega
  rw [rowWord, el, eh]
  exact inv _ _ hl hh

/-- The output is connected to the next input by the exact same two limbs. -/
def SumRow (xs : List W) (z : W) : Prop :=
  ∃ carry, Carry.Row (xs.map limbs) (limbs z) carry

theorem sum_iff (xs : List W) (z : W) (lo : 2 ≤ xs.length) (hi : xs.length ≤ 5) :
    SumRow xs z ↔ z = xs.sum := by
  have hx : Carry.Inputs (xs.map limbs) := by
    refine ⟨by simpa using lo, by simpa using hi, ?_⟩
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact split_valid x
  have value {o c : Carry.Word} (h : Carry.Row (xs.map limbs) o c) :
      xs.sum = word32 o := by
    have eq := Carry.addWords32 hx h
    change ((xs.map limbs).map word32).sum = word32 o at eq
    simpa [List.map_map, Function.comp_def, packed] using eq
  constructor
  · rintro ⟨c,h⟩
    exact (packed z).symm.trans (value h).symm
  · rintro rfl
    let r := Carry.reference (xs.map limbs)
    have h : Carry.Row (xs.map limbs) r.1 r.2 := (Carry.row_iff hx).mpr rfl
    exact ⟨r.2, by rw [value h, split_back h.output]; exact h⟩

/-- One of the four stages. Each stage forms one extended message word,
    t1, the next a and the next e using exactly the four Rust adder lists. -/
def Round (k : W) (x y : Pair) : Prop :=
  let s := x.1
  let w := x.2
  ∃ u t a e,
    SumRow [w 0, byteSigma (w 1) 7 18 3 true, w 9, byteSigma (w 14) 17 19 10 true] u ∧
    SumRow [s.h, byteSigma s.e 6 11 25 false, byteChoice s.e s.f s.g, k, w 0] t ∧
    SumRow [t, byteSigma s.a 2 13 22 false, byteMajority s.a s.b s.c] a ∧
    SumRow [s.d, t] e ∧
    y = (⟨a,s.a,s.b,s.c,e,s.e,s.f,s.g⟩, fun j =>
      if h : j.val+1 < 16 then w ⟨j.val+1,h⟩ else u)

theorem round_iff (k : W) (x y : Pair) : Round k x y ↔ y = vmRound k x := by
  obtain ⟨⟨a,b,c,d,e,f,g,h⟩,w⟩ := x
  have z (x : W) : x + 0 = x := BitVec.add_zero x
  unfold Round vmRound slide
  simp (disch := simp only [List.length_cons, List.length_nil]; decide) only
    [sum_iff, List.sum_cons, List.sum_nil, z, BitVec.add_assoc, ← step_eq, step, appendWord]
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, rfl, rfl, ho⟩
    simpa only [BitVec.add_assoc] using ho
  · rintro rfl
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by simp only [BitVec.add_assoc]⟩

/-- Interleaving the four schedule additions and the state rounds is valid
    because only the old window's first four words are consumed. -/
def Four (s : Nat → Bool) (x y : Pair) : Prop :=
  ∃ x1 x2 x3, Round (rowWord s 0) x x1 ∧ Round (rowWord s 1) x1 x2 ∧
    Round (rowWord s 2) x2 x3 ∧ Round (rowWord s 3) x3 y

theorem four_iff (s : Nat → Bool) (x y : Pair) :
    Four s x y ↔ y = rowStep s x := by
  cases x
  simp only [Four, round_iff, rowStep, step_eq, appendFour_eq, vmRound]
  constructor
  · rintro ⟨_, _, _, rfl, rfl, rfl, hy⟩
    exact hy
  · rintro rfl
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

def Trace (m : Window) (iv : State) (t : Path) : Prop :=
  t 0 = (iv, m) ∧ ∀ g : Fin 16, ∃ s lo hi, Row s lo hi ∧ lo + 65536*hi = g.val ∧
    Four s (t g.castSucc) (t g.succ)

theorem trace_iff (m : Window) (iv : State) (t : Path) :
    Trace m iv t ↔ Legal m iv t := by
  simp only [Trace, four_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.start,h.next⟩⟩

/-- Every chain of 16 selector rows and 256 valid arithmetic rows has
    exactly these group states and schedules, including the last window. -/
theorem unique (m : Window) (iv : State) (t : Path) :
    Trace m iv t ↔ t = expected m iv :=
  (trace_iff m iv t).trans (paths_iff m iv t)

variable {p : Layout} {rom ram a : Nat} {raw : Block} {r : RAM}

/-- The exact before/after words from the replayer support all sixteen
    addition rows in a group for any selector admitted at that group. -/
theorem replay_rows (v : Valid p rom ram) (r : RAM) (tick : Nat) (g : Fin 16)
    {s : Nat → Bool} {lo hi : Nat} (hr : Row s lo hi) (hid : lo + 65536*hi = g.val) :
    Four s (inputs p g.val tick r)
      (decode fun j => (replaySlot p g.val tick r j).new) := by
  rw [four_iff]
  change decode (encode (apply4 g.val (inputs p g.val tick r))) = _
  rw [read_back, replay_load v]
  have h := row_compatible v g.val tick r hr hid
  rw [invoke, load_store v] at h
  exact h

theorem caller_trace (v : Valid p rom ram) (ready : Prepared p a raw r) (tick : Clock) :
    Trace (parse raw) (original a r) (observed p r tick) :=
  (trace_iff _ _ _).mpr (guest_path v ready tick)

theorem trace_result {m : Window} {iv : State} {t : Path} (h : Trace m iv t) :
    (feed iv (t 16).1, (t 16).2) =
      (compress constants m iv, fun i => expanded m (64+i.val)) :=
  selected_compression ((trace_iff _ _ _).mp h)

#print axioms selector_limbs
#print axioms sum_iff
#print axioms round_iff
#print axioms four_iff
#print axioms unique
#print axioms replay_rows
#print axioms caller_trace
#print axioms trace_result

end SHA4.Carried
