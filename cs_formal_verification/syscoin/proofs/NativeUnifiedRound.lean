import NativeUnifiedHash
import NativeUnifiedExt
import NativeUnifiedBind

/-! SYSCOIN. Recover the first nonlinear claim and the initial sumcheck
input without reading either one from an execution log. Coef.tail3 uses
the exact sidecar subtraction order. Each sumcheck round resets, rather
than multiplies, its equality factor for the next round. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words Tail Event Walk Plan)
open NC4.Sidecar.Setup (Cache)
open NC4.Sidecar.Coef (valid)
open RetainedEpilogue.Unified.Ext
open NC4.Sidecar

/-- Repeated draw blocks, retaining the last digest as future seed. -/
def draw (h : Hashes) (seed : Seed) : Nat → Words × Seed
  | 0 => ([],seed)
  | k+1 =>
    let rest := if k = 0 then ([],seed) else draw h (h.hash (List.ofFn seed)) k
    (List.ofFn seed ++ rest.1,rest.2)

structure Layer where
  seed : Seed
  point : List Elem
  claims : List Elem
  base : Elem

def initial (h : Hashes) (seed : Seed) (evals : Words) : Layer :=
  let blocks := draw h seed 4
  let raw := (blocks.1.take 30).map reduceRaw
  let point := group 4 raw
  let eq := eqs point
  let claims := (List.range 10).map fun i => dot (group 16 (evals.drop (96*i))) eq
  ⟨blocks.2,point,claims,get raw 4⟩

def Layer.total (s : Layer) := horner s.claims s.base

theorem initial_shapes (h : Hashes) (seed : Seed) (evals : Words) :
    let l := initial h seed evals
    l.point.length = 4 ∧ (eqs l.point).length = 16 ∧ l.claims.length = 10 ∧
    valid l.total := by
  dsimp only
  refine ⟨?_,?_,?_,horner_valid _ _⟩
  · simp only [initial,group,List.length_map,List.length_range]
  · simp only [initial,group,eqs_len,List.length_map,List.length_range]
  · simp only [initial,List.length_map,List.length_range]

structure Request where
  claim : Elem
  weight : Elem

def Layer.request (l : Layer) : Request := ⟨l.total,one⟩

theorem weight_one (l : Layer) :
    List.ofFn l.request.weight = [268435454,0,0,0,0,0] := by
  change List.ofFn one = _
  decide +kernel

def normalize (req : Request) : Option Elem :=
  if equal req.weight zero then none
  else if equal req.weight one then some req.claim
  else (inv req.weight).map fun x => mul req.claim x

theorem norm_first (l : Layer) : normalize l.request = some l.total := by
  have h : equal one zero = false := by decide +kernel
  have ho : equal one one = true := by decide +kernel
  simp only [normalize,Layer.request,h,ho,Bool.false_eq_true,↓reduceIte]

def inferTail (q : Elem) (xs : Words) :=
  Coef.tail3 q (get xs 0) (get xs 1) (get xs 2)

def coefficients {A : Type} (req : Request) (k : Words → Plan A) : Plan A :=
  match normalize req with
  | none => readFields 24 k
  | some q => readFields 18 fun xs =>
      let fin := inferTail q xs
      .infer fin (k (xs ++ List.ofFn fin))

theorem weighted_zero {A : Type} (claim : Elem) (k : Words → Plan A) :
    coefficients ⟨claim,zero⟩ k = readFields 24 k := by
  have h : equal zero zero = true := by decide +kernel
  simp only [coefficients,normalize,h,↓reduceIte]

theorem valid_get {j : Nat} {xs : Words} (ok : xs.all canonical = true) :
    valid (get xs j) := by
  unfold Ext.get
  rw [packed_raw]
  intro i
  change (xs[6*j+i.val]?.getD 0#32).toNat < Coef.p
  cases atIndex : xs[6*j+i.val]? with
  | none => exact Nat.zero_lt_succ _
  | some w =>
    have accepted := List.all_eq_true.mp ok w (List.mem_of_getElem? atIndex)
    exact of_decide_eq_true accepted

/-- The first round of any layer always uses the six-word inferred tail.
The equality check is unique on all canonical alternative tails. -/
theorem first_coefficients {A : Type} {t : Cache} {l : Layer}
    {k : Words → Plan A} {es : List Event} {out : A}
    (walk : Walk t (coefficients l.request k) es out) :
    ∃ xs tail,
      xs.length = 18 ∧ xs.all canonical = true ∧
      valid (inferTail l.total xs) ∧
      (∀ d, valid d → (inferTail l.total xs = d ↔
        Coef.add (get xs 0) (Coef.add (Coef.add (Coef.add (get xs 0) (get xs 1)) (get xs 2)) d) = l.total)) ∧
      es = xs.map Event.explicit ++ Event.inferred (inferTail l.total xs) :: tail ∧
      Walk t (k (xs ++ List.ofFn (inferTail l.total xs))) tail out := by
  rw [coefficients,norm_first] at walk
  obtain ⟨xs,_,len,can,rfl,w⟩ := fields_iff.mp walk
  cases w with
  | inferred next =>
    have hq : valid l.total := horner_valid _ _
    exact ⟨xs,_,len,can,Coef.valid3 hq (valid_get can) (valid_get can) (valid_get can),
      fun d hd => Coef.unit_iff _ _ _ _ d hq (valid_get can) (valid_get can) (valid_get can) hd,rfl,next⟩

def roundOK (req : Request) (xs : Words) :=
  let c0 := get xs 0
  let p1 := add (add (add c0 (get xs 1)) (get xs 2)) (get xs 3)
  equal (mul (add c0 p1) req.weight) req.claim

def equalityFactor (p r : Elem) :=
  let t := mul r p
  add (sub (sub (add t t) r) p) one

def step (h : Hashes) (seed : Seed) (p : Elem) (xs : Words) : Seed × Elem × Request :=
  let next := h.chain seed xs
  let r := get ((List.ofFn next).map reduceRaw) 0
  let claim := horner (group 4 xs) r
  (next,r,⟨claim,equalityFactor p r⟩)

#print axioms initial_shapes
#print axioms first_coefficients
#print axioms weighted_zero
#print axioms weight_one
end RetainedEpilogue.Unified.Gkr
