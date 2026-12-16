import BabyBear6Encoding
import NC4Replay
import NC4Stream

/-!
SYSCOIN. Canonical raw Montgomery input for the NC4 native sidecar. Each of
the six stored field words is a residue, in the established tower ordering.
The ordinary generated reduced read calls the same stream read as the hook.
-/
set_option autoImplicit false
namespace NC4.Raw
open Sidecar Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

def base (w : Word) : F := fromRaw w.toNat
def store (x : F) : Word := BitVec.ofNat 32 (raw x)
def check (w : Word) : Bool := decide (store (base w) = w)

/-- This is exactly the result of the two conditional subtractions on a u32. -/
theorem reduced (w : Word) : (store (base w)).toNat = NativeSampler.reduce w.toNat := by
  unfold base store
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt,raw_fromRaw _ w.isLt]
  exact Nat.lt_trans (raw_bound _) (by decide : NativeSampler.p < 2^32)

theorem checked (w : Word) : check w = true ↔ w.toNat < NativeSampler.p := by
  rw [check,decide_eq_true_eq]
  have h := NativeSampler.reduction w.toNat w.isLt
  constructor
  · intro eq
    have same := reduced w
    rw [eq] at same
    exact same.symm ▸ h.2.1
  · intro small
    apply BitVec.eq_of_toNat_eq
    rw [reduced,h.1,Nat.mod_eq_of_lt small]

theorem base_store (x : F) : base (store x) = x := by
  rw [base,store,BitVec.toNat_ofNat,Nat.mod_eq_of_lt,fromRaw_raw]
  exact Nat.lt_trans (raw_bound _) (by decide : NativeSampler.p < 2^32)

def packet (x : L) : Words := (coeffs x).map (BitVec.ofNat 32)
def value (ws : Words) : L := point (ws.map BitVec.toNat)
def canonical (ws : Words) := ws.length = 6 ∧ ∀ w ∈ ws, check w = true

theorem six (x : L) : (packet x).length = 6 := by
  rw [packet,List.length_map]
  exact encoding.width x

theorem coordinates (x : L) : (packet x).map BitVec.toNat = coeffs x := by
  rw [packet,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro n hn
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
    (Nat.lt_trans (coeffs_range x n hn) (by decide : NativeSampler.p < 2^32)))

theorem always_canonical (x : L) : canonical (packet x) := by
  refine ⟨six x,?_⟩
  intro w hw
  apply (checked w).mpr
  exact coeffs_range x _ ((coordinates x) ▸ (List.mem_map_of_mem (f := BitVec.toNat) hw))

theorem decode_packet (x : L) : value (packet x) = x := by
  rw [value,coordinates,point_coeffs]

theorem packet_decode (ws : Words) (ok : canonical ws) : packet (value ws) = ws := by
  have width : (ws.map BitVec.toNat).length = 6 := by rw [List.length_map,ok.1]
  have limit : ∀ n ∈ ws.map BitVec.toNat, n < NativeSampler.p := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    exact (checked w).mp (ok.2 _ hw)
  have clean : coeffs (point (ws.map BitVec.toNat)) = ws.map BitVec.toNat :=
    normalized_left _ width limit
  rw [packet,value,clean,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro w _
  exact BitVec.ofNat_toNat 32 w

theorem packet_iff (ws : Words) (x : L) :
    ws = packet x ↔ canonical ws ∧ value ws = x := by
  constructor
  · rintro rfl
    exact ⟨always_canonical _,decode_packet _⟩
  · rintro ⟨ok,rfl⟩
    exact (packet_decode _ ok).symm

theorem packet_injective {x y : L} : packet x = packet y ↔ x = y := by
  constructor
  · intro e
    simpa only [decode_packet] using congrArg value e
  · exact congrArg packet

def inferred (x : L) : Tail := fun i => (packet x).get (Fin.cast (six x).symm i)

theorem inferred_words (x : L) : List.ofFn (inferred x) = packet x := by
  rw [← List.ofFn_get (packet x),List.ofFn_congr (six x)]
  rfl

/-- A tail with arbitrary original words is compared literally. Passing the
    comparison itself ensures all six coordinates are canonical. -/
theorem exact_tail (x : L) (ws extra : Words) :
    skip (List.ofFn (inferred x)) (ws ++ extra) = some extra ↔
      canonical ws ∧ x = value ws := by
  rw [skip_iff,inferred_words,List.append_cancel_right_eq,packet_iff,eq_comm]

theorem quadratic_raw (q a b : L) (ws extra : Words) :
    skip (List.ofFn (inferred (tail₂ q a b))) (ws ++ extra) = some extra ↔
      canonical ws ∧ a + (a + b + value ws) = q := by
  rw [exact_tail,quadratic]

theorem cubic_raw (q w a b c : L) (nz : w ≠ 0) (ws extra : Words) :
    skip (List.ofFn (inferred (tail₃ q w a b c))) (ws ++ extra) = some extra ↔
      canonical ws ∧ (a + (a + b + c + value ws)) * w = q := by
  rw [exact_tail,cubic _ _ _ _ _ _ nz]

#print axioms exact_tail
#print axioms quadratic_raw
#print axioms cubic_raw
#print axioms reduced
#print axioms checked
#print axioms base_store
#print axioms coordinates
#print axioms packet_iff
#print axioms packet_injective
#print axioms inferred_words
end
end NC4.Raw
