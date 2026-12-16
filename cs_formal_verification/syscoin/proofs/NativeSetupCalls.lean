import NativeAnchorTerminal
import PublicationEvents

/-!
SYSCOIN. Charge the two full Unified end-parameter inputs in the
existing typed Blake domain. The registered input need not be queried
by the verifier at runtime. Coverage of its exact result, like that of
the header-derived result, is explicit. No additional hash domain,
truncated key, independence or hash-hardness premise is used.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
noncomputable section
namespace V33.Pinned.Anchors.SetupCalls
open NC4.Sidecar (Words)
open NativeSampler.DrawLayout NativeSampler.Joint
open Ledger Ledger.QueryOracle Ledger.QueryOracle.History Finset
open scoped Classical
attribute [local irreducible] Fintype.card V33.Pinned.digest

variable {extra : Nat} {D : Type} {h : Words}

theorem header_size (len : h.length = 271) : (parameters h).length = 144 := by
  simp [parameters,endWords,List.length_take,len]

theorem registered_size : Unified.words.length = 144 := by
  rw [← material,endWords,List.length_append,widths]
  simp

/-- The 64-word image-key budget cannot represent this setup input. -/
theorem capacity (ws : Words) (size : ws.length = 144) :
    (∃ k : Paired.Key extra, Paired.unpack k = ws.map word) ↔ 134 ≤ extra := by
  constructor
  · rintro ⟨k,eq⟩
    have len := congrArg List.length eq
    rw [Paired.unpack,List.length_ofFn,List.length_map,size] at len
    have lim := k.1.isLt
    omega
  · intro room
    have fit : (ws.map word).length ≤ extra+10 := by rw [List.length_map,size]; omega
    exact ⟨_,Paired.recover extra _ fit⟩

theorem image_space (len : h.length = 271) :
    (¬ ∃ k : Paired.Key 54, Paired.unpack k = (parameters h).map word) ∧
    (¬ ∃ k : Paired.Key 54, Paired.unpack k = Unified.words.map word) := by
  rw [capacity _ (header_size len),capacity _ registered_size]
  decide

variable (space : 134 ≤ extra)

def input (D : Type) (ws : Words) (size : ws.length = 144) : Address extra D :=
  .inl (Paired.key extra (ws.map word) (by rw [List.length_map,size]; omega))

theorem input_injective {xs ys : Words} {x : xs.length = 144} {y : ys.length = 144}
    (eq : input space D xs x = input space D ys y) : xs = ys := by
  have limbs := congrArg Paired.unpack (Sum.inl.inj eq)
  simp only [Paired.recover] at limbs
  have inj : Function.Injective word := fun _ _ e => BitVec.eq_of_toFin_eq e
  exact List.map_injective_iff.mpr inj limbs

def pair (D : Type) (ws : Words) (size : ws.length = 144) : Address extra D × Digest :=
  (input space D ws size,toWords (digest ws))

def required (D : Type) (len : h.length = 271) :=
  [pair space D (parameters h) (header_size len),pair space D Unified.words registered_size]

variable [DecidableEq D] (ask : Strategy (Address extra D) Digest) (q : Nat) (f : Table extra D)

def missed (ws : Words) (size : ws.length = 144) :=
  input space D ws size ∉ seen ask f q [] ∨
  ∃ j : Fin 8, f (input space D ws size) j ≠ word (digest ws j)

theorem missed_iff (ws : Words) (size : ws.length = 144) :
    missed space ask q f ws size ↔
      pair space D ws size ∉ QueryOracle.Joint.issued ask f q [] := by
  rw [pair,QueryOracle.Joint.issued_pair,not_and_or]
  apply or_congr_right
  constructor
  · rintro ⟨j,ne⟩ same
    exact ne (congrFun same j)
  · intro ne
    by_contra no
    exact ne (funext fun j => not_ne_iff.mp (fun hj => no ⟨j,hj⟩))

def Gap (h : Words) : Prop :=
  ∃ len : h.length = 271, SetupDisagreement h ∧
    (missed space ask q f (parameters h) (header_size len) ∨
     missed space ask q f Unified.words registered_size)

variable [Fintype D]

/-- A sublog is sufficient when both pairs agree with actual calls.
No ordering or adjacency of these two calls is required. -/
theorem pay_recorded (len : h.length = 271) (clash : SetupDisagreement h)
    {past : Past (Address extra D) Digest} (recorded : QueryOracle.Joint.Recorded ask f q past)
    (included : required space D len ⊆ past) :
    f ∈ QueryOracle.Joint.firstHits ask q localDup := by
  have left : pair space D (parameters h) (header_size len) ∈ past :=
    included (List.mem_cons_self)
  have right : pair space D Unified.words registered_size ∈ past :=
    included (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨sx,ax⟩ := QueryOracle.Joint.agrees ask f recorded left
  obtain ⟨sy,ay⟩ := QueryOracle.Joint.agrees ask f recorded right
  have distinct : input space D (parameters h) (header_size len) ≠
      input space D Unified.words registered_size :=
    fun eq => clash.2 (input_injective space eq)
  have paid : f ∈ QueryOracle.Joint.firstHits ask q
      (QueryOracle.Joint.duplicate (firstDomain extra D)) :=
    (QueryOracle.Joint.collision_event ..).mpr
      ⟨_,mem_inter.mpr ⟨sx,by simp [firstDomain,input]⟩,
       _,mem_inter.mpr ⟨sy,by simp [firstDomain,input]⟩,distinct,
       ax.trans ((congrArg toWords clash.1).trans ay.symm)⟩
  obtain ⟨k,used,dup⟩ := (QueryOracle.Joint.membership ..).mp paid
  exact (QueryOracle.Joint.membership ..).mpr ⟨k,used,Or.inl dup⟩

theorem pay (len : h.length = 271) (clash : SetupDisagreement h)
    (included : required space D len ⊆ QueryOracle.Joint.issued ask f q []) :
    f ∈ QueryOracle.Joint.firstHits ask q localDup :=
  pay_recorded space ask q f len clash (List.Subset.refl _) included

theorem exact_gap (len : h.length = 271) (clash : SetupDisagreement h)
    (outside : f ∉ QueryOracle.Joint.firstHits ask q localDup) :
    Gap space ask q f h := by
  refine ⟨len,clash,?_⟩
  rw [missed_iff,missed_iff]
  by_contra no
  obtain ⟨left,right⟩ := not_or.mp no
  apply outside
  apply pay space ask q f len clash
  intro x hx
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact not_not.mp left
  · exact not_not.mp right

#print axioms header_size
#print axioms registered_size
#print axioms capacity
#print axioms image_space
#print axioms input_injective
#print axioms missed_iff
#print axioms pay_recorded
#print axioms pay
#print axioms exact_gap
end V33.Pinned.Anchors.SetupCalls
end
