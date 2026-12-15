import MainStage
import MLEJoint

/-!
SYSCOIN. Trailing constraints have zero claims, even when all live
claims are correct. Count simultaneous vanishing of their actual values
before applying the layer budget. The earlier history and the table
discrepancy are fixed before the fresh draws.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.MLE
open scoped Classical
attribute [local irreducible] support
variable {K : Type} [Field K]

/-- All the claimed implicit zeros agree at this point. -/
def vanish (slots : List (Table K)) (live : Nat) (p : List K) : Prop :=
  valuesAt (slots.drop live) p = List.replicate (slots.length - live) 0

theorem vanish_at {slots : List (Table K)} {live : Nat} {p : List K}
    {row : Table K} (mem : row ∈ slots.drop live) (all : vanish slots live p) :
    interp row p = 0 := by
  have h : interp row p ∈ valuesAt (slots.drop live) p := List.mem_map_of_mem mem
  rw [show valuesAt (slots.drop live) p = _ from all] at h
  exact (List.mem_replicate.mp h).2

omit [Field K] in
theorem tail_mem (slots : List (Table K)) (live i : Nat)
    (hi : i < slots.length) (hl : live ≤ i) : slots[i] ∈ slots.drop live := by
  have bound : i - live < (slots.drop live).length := by rw [List.length_drop]; omega
  have h := List.getElem_mem bound
  simpa only [List.getElem_drop,Nat.add_sub_of_le hl] using h

theorem prefix_degree (row : Table K) (pre : List K) :
    Along 1 (fun point => interp row (pre ++ point)) := by
  intro first last
  simpa only [List.append_assoc] using interp_degree row (pre ++ first) last

variable (e : Encoding K)

/-- The suffix witness must survive restriction to pre. No assumption
about the distribution of pre or the earlier transcript is needed. -/
theorem vanish_joint (slots : List (Table K)) (live : Nat) (pre : List K)
    (row : Table K) (mem : row ∈ slots.drop live) (b : List Bool)
    (nz : interp row (pre ++ vertex b) ≠ 0)
    (t c : Nat) (run : History → Nat)
    (cap : ∀ raw, run raw ≤ t)
    (other : ∀ raw, ¬ vanish slots live (pre ++ raw.map e.point) →
      run raw * (support limit).card ≤ c*t) :
    drawSum (support limit) b.length run * 2^192 ≤
      (b.length*729+c) * ((2^192)^b.length*t) := by
  have bound := along_count (support limit) e (fun _ hx => hx) (vertex (K := K) b)
    (prefix_degree row pre) (Along.constant 0 1) nz
  have r := lift_count (support limit) e b.length t c
    (fun point => interp row (pre ++ point)) (fun _ => 0) run cap
    (fun raw ne => other raw (fun h => ne (vanish_at mem h)))
  simp only [vertex,List.length_map,size,ext6_scale] at bound
  rw [size,ext6_scale] at r
  exact r.trans ((Nat.add_le_add
    (Nat.mul_le_mul_right t bound) (Nat.le_refl _)).trans_eq (by ring))

private theorem indicator_cap (p : Prop) [Decidable p] :
    (if p then 1 else 0 : Nat) ≤ 1 := by
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem indicator_other (p : Prop) [Decidable p] (d : Nat) (miss : ¬ p) :
    (if p then 1 else 0 : Nat) * d ≤ 0*1 := by
  rw [ite_eq_right miss,zero_mul,zero_mul]

def vanishCount (slots : List (Table K)) (live : Nat) (pre : List K) (n : Nat) :=
  drawSum (support limit) n fun raw =>
    if vanish slots live (pre ++ raw.map e.point) then 1 else 0

theorem vanish_count (slots : List (Table K)) (live : Nat) (pre : List K)
    (row : Table K) (mem : row ∈ slots.drop live) (b : List Bool)
    (nz : interp row (pre ++ vertex b) ≠ 0) :
    vanishCount e slots live pre b.length * 2^192 ≤ b.length*729 * (2^192)^b.length := by
  have h := vanish_joint e slots live pre row mem b nz 1 0
    (fun raw => if vanish slots live (pre ++ raw.map e.point) then 1 else 0)
    (fun _ => indicator_cap _)
    (fun _ miss => indicator_other _ _ miss)
  rw [Nat.add_zero, Nat.mul_one] at h
  exact h

theorem trailing_count (slots : List (Table K)) (live i : Nat)
    (hi : i < slots.length) (hl : live ≤ i) (b : List Bool) (nz : slots[i] b ≠ 0) :
    vanishCount e slots live [] b.length * 2^192 ≤ b.length*729 * (2^192)^b.length := by
  exact vanish_count e slots live [] slots[i] (tail_mem slots live i hi hl) b
    (by rwa [List.nil_append,at_vertex])

theorem padded_miss (s : Main K) (p xs : List K) (hw : xs.length = s.live)
    (bad : ¬ vanish s.slots s.live p) : s.padded xs ≠ valuesAt s.slots p := by
  intro eq
  apply bad
  rw [vanish,valuesAt,List.map_drop]
  change (valuesAt s.slots p).drop s.live = _
  rw [← eq,Main.padded,← hw,List.drop_left]

#print axioms vanish_at
#print axioms tail_mem
#print axioms prefix_degree
#print axioms vanish_joint
#print axioms vanish_count
#print axioms trailing_count
#print axioms padded_miss

variable [DecidableEq K]

theorem main_other (D : Finset (List Nat)) (hd : D ⊆ support limit)
    (s : Main K) (v : s.Valid) (m : Responses K) (rest : Next K)
    (n t c : Nat) (rb : Budgeted D s.inputs t c rest)
    (h : History) (ps xs : List K) (bad : ¬ vanish s.slots s.live ps) :
    s.run D e m rest n h ps xs * D.card ≤ (s.price n+c)*(D.card^(n+1)*t) := by
  by_cases hw : xs.length = s.live
  · exact s.all_wrong D e hd v m rest n t c rb h ps xs (padded_miss s ps xs hw bad)
  · simp [Main.run,hw]

#print axioms main_other

/-- The claims may depend on all fresh coordinates as well as the
earlier history. The layer itself checks their length. -/
def earlyGame (s : Main K) (m : Responses K) (rest : Next K) (h : History)
    (pre : List K) (n : Nat) (claims : History → List K → List K) :=
  drawSum (support limit) n fun raw =>
    let ps := pre ++ raw.map e.point
    s.run (support limit) e m rest (pre.length+n) (raw ++ h) ps (claims (raw ++ h) ps)

theorem early_prefix (s : Main K) (v : s.Valid) (m : Responses K)
    (rest : Next K) (t c : Nat) (rb : Budgeted (support limit) s.inputs t c rest)
    (h : History) (pre : List K) (claims : History → List K → List K)
    (row : Table K) (mem : row ∈ s.slots.drop s.live) (b : List Bool)
    (nz : interp row (pre ++ vertex b) ≠ 0) :
    earlyGame e s m rest h pre b.length claims * 2^192 ≤
      (b.length*729+(s.price (pre.length+b.length)+c)) *
      ((2^192)^b.length*((2^192)^(pre.length+b.length+1)*t)) := by
  let n := pre.length + b.length
  let run := fun raw : History =>
    let ps := pre ++ raw.map e.point
    s.run (support limit) e m rest n (raw ++ h) ps (claims (raw ++ h) ps)
  have cap : ∀ raw, run raw ≤ (support limit).card^(n+1) * t :=
    fun _ => s.all_cap (support limit) e m rest n t c rb _ _ _
  have other : ∀ raw, ¬ vanish s.slots s.live (pre ++ raw.map e.point) →
      run raw * (support limit).card ≤ (s.price n+c)*((support limit).card^(n+1)*t) := by
    intro raw bad
    exact main_other e (support limit) (fun _ hx => hx) s v m rest n t c rb _ _ _ bad
  have r := vanish_joint e s.slots s.live pre row mem b nz _ _ run cap other
  rw [size,ext6_scale] at r
  exact r

theorem implicit_zero (s : Main K) (v : s.Valid) (m : Responses K)
    (rest : Next K) (t c : Nat) (rb : Budgeted (support limit) s.inputs t c rest)
    (h : History) (claims : History → List K → List K)
    (i : Nat) (hi : i < s.slots.length) (hl : s.live ≤ i)
    (b : List Bool) (nz : s.slots[i] b ≠ 0) :
    earlyGame e s m rest h [] b.length claims * 2^192 ≤
      (b.length*729+(s.price b.length+c)) *
      ((2^192)^b.length*((2^192)^(b.length+1)*t)) := by
  have r := early_prefix e s v m rest t c rb h [] claims s.slots[i]
    (tail_mem s.slots s.live i hi hl) b (by rwa [List.nil_append,at_vertex])
  simpa only [List.length_nil,zero_add] using r

#print axioms early_prefix
#print axioms implicit_zero
end NativeSampler.Layer.MLE

namespace Syscoin.BabyBear6.E39610A6.Native
open NativeSampler NativeSampler.Layer NativeSampler.Layer.MLE
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

theorem native_implicit_zero (s : Main L) (v : s.Valid) (m : Responses L)
    (rest : Next L) (t c : Nat) (rb : Budgeted (support limit) s.inputs t c rest)
    (h : History) (claims : History → List L → List L)
    (i : Nat) (hi : i < s.slots.length) (hl : s.live ≤ i)
    (b : List Bool) (nz : s.slots[i] b ≠ 0) :
    earlyGame encoding s m rest h [] b.length claims * 2^192 ≤
      (b.length*729+(s.price b.length+c)) *
      ((2^192)^b.length*((2^192)^(b.length+1)*t)) :=
  implicit_zero encoding s v m rest t c rb h claims i hi hl b nz

#print axioms native_implicit_zero
end Syscoin.BabyBear6.E39610A6.Native
end
