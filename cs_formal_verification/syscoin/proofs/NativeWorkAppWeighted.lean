import NativeWorkAppCompiled
import NativeWorkGkrLocal

/-!
Connect the adjacent products in the CPU memory reduction to the product
terms of the local GKR proof. The two child tables are interpolated
separately. Their product is only used on the Boolean cube when computing
the parent's claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24576
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Weighted
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NativeSampler.Layer
open Cells (Slot)
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open Reduction
attribute [local instance] pPrime quadFact cubicFact
noncomputable section

def index : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * index bs + b.toNat

theorem bound (bs : List Bool) : index bs < 2^bs.length := by
  induction bs with
  | nil => simp [index]
  | cons b bs ih =>
    rw [index,List.length_cons,pow_succ]
    have h : b.toNat ≤ 1 := by cases b <;> decide
    omega

def series (f : Nat → L) : List L → L
  | [] => 0
  | w :: ws => f 0 * w + series (fun i => f (i+1)) ws

theorem finite (f : Nat → L) (ws : List L) :
    series f ws = dot (List.ofFn fun j : Fin ws.length => f j.val) ws := by
  induction ws generalizing f with
  | nil => simp [series,dot]
  | cons w ws ih =>
    rw [series,ih]
    simp only [List.length_cons,List.ofFn_succ,dot,Fin.val_zero,Fin.val_succ,
      List.zip_cons_cons,List.map_cons,List.sum_cons]

theorem pair_weights (f : Nat → L) (ws : List L) (a : L) :
    series f (ws.flatMap fun w => [w*(1-a),w*a]) =
      (1-a) * series (fun j => f (2*j)) ws + a * series (fun j => f (2*j+1)) ws := by
  induction ws generalizing f with
  | nil => simp [series]
  | cons w ws ih =>
    rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append,series,series,ih,
        series,series]
    simp only [Nat.mul_zero, Nat.mul_add, Nat.mul_one]
    ring

theorem coefficients (f : Nat → L) (p : List L) :
    series f (weights p) = interp (fun bs => f (index bs)) p := by
  induction p generalizing f with
  | nil => simp [weights,series,interp,index]
  | cons a p ih =>
    rw [weights,pair_weights,ih,ih,interp]
    rfl

def bits (j : Fin 16) := (List.range 4).map (fun k => j.val.testBit k)

def basis (j : Fin 16) := (bits j).map fun b => if b then Ext.one else Ext.zero

theorem positions : ∀ j : Fin 16, index (bits j) = j.val ∧ (basis j).length = 4 := by
  decide +kernel

theorem select (f : List Bool → L) (bs : List Bool) :
    interp f (bs.map fun b => if b then 1 else 0) = f bs := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [interp,ih]

private theorem sixteen (f : Fin 16 → L) (ws : List L) (len : ws.length = 16) :
    dot (List.ofFn f) ws = series (fun n => f ⟨n%16,Nat.mod_lt _ (by decide)⟩) ws := by
  rw [finite]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn,len]
  intro k left right
  rw [List.getElem_ofFn,List.getElem_ofFn]
  have small : k < 16 := by simpa using left
  simp only [Nat.mod_eq_of_lt small]

/-- A deterministic order check on arbitrary slices. The sixteen basis
points are test inputs. They are never substituted for transcript draws. -/
theorem basis_claim (xs : Words) (wr : Bool) (j : Fin 16) :
    Host.Tower.decode (claim xs wr (basis j)) = Host.Tower.decode (element xs wr j) := by
  let f := fun n : Nat => Host.Tower.decode (element xs wr ⟨n%16,Nat.mod_lt _ (by decide)⟩)
  obtain ⟨len,eq⟩ := initial_claim xs wr (basis j) (positions j).2
  have h : Host.Tower.decode (claim xs wr (basis j)) =
      series f (weights ((basis j).map Host.Tower.decode)) := by
    exact eq.trans (sixteen _ _ len)
  have vals : (basis j).map Host.Tower.decode = (bits j).map (fun b => if b then 1 else 0) := by
    unfold basis
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> simp [Reduction.model_zero,Reduction.model_one]
  rw [h,coefficients,vals,select,(positions j).1]
  simp [f,Nat.mod_eq_of_lt j.isLt]

theorem vertices (f g : List Bool → L) (p : List L) :
    NativeSampler.Layer.weighted p (fun xs => interp f xs * interp g xs) =
      interp (fun bs => f bs * g bs) p := by
  induction p generalizing f g with
  | nil => simp [NativeSampler.Layer.weighted,interp]
  | cons a p ih =>
    rw [NativeSampler.Layer.weighted,interp]
    apply congrArg₂ (· + ·)
    · apply congrArg ((1-a) * ·)
      rw [← ih]
      apply congrArg (NativeSampler.Layer.weighted p)
      funext xs
      simp [fixHead,interp]
    · apply congrArg (a * ·)
      rw [← ih]
      apply congrArg (NativeSampler.Layer.weighted p)
      funext xs
      simp [fixHead,interp]

def child (f : Nat → L) (k : Nat) (b : Bool) (bs : List Bool) :=
  foldRows f k (index (b::bs))

def terms (f : Nat → L) (k : Nat) : Local.Terms :=
  [(1,child f k false,child f k true)]

theorem weighted_step (f : Nat → L) (k : Nat) (p : List L) :
    series (foldRows f (k+1)) (weights p) =
      NativeSampler.Layer.weighted p (Local.remainingFn (terms f k) []) := by
  rw [coefficients]
  have h : Local.remainingFn (terms f k) [] =
      (fun xs => interp (child f k false) xs * interp (child f k true) xs) := by
    funext xs
    simp [Local.remainingFn,terms,relation]
  rw [h,vertices]
  rfl

theorem depths : ∀ i : Slot, Reduction.depth i = Reduction.depth i - 1 + 1 := by
  decide +kernel

def leaf (d : Masks.Jobs) (tops e : Words) (i : Slot) (wr : Bool) :=
  extend (Products.result d tops e wr i)

def memoryTerms (d : Masks.Jobs) (tops e : Words) (i : Slot) (wr : Bool) :=
  terms (leaf d tops e i wr) (Reduction.depth i - 1)

variable {d : Masks.Jobs} {tops e : Words} {xs : Slot → Words} {cols : Column}

def Matches (d : Masks.Jobs) (tops e : Words) (i : Slot) (s : Words) :=
  ∀ wr j, Host.Tower.decode (element s wr j) = table16 d tops e wr i j

theorem matches_reference {s : Words} {i : Slot} (rows : RowsMatch d tops e cols)
    (ok : ∀ wr, check s i wr (reference i (cols i wr)) = true) :
    Matches d tops e i s := by
  intro wr j
  rw [checked (ok wr),reference_value,table16]
  exact congrArg (fun f => reduced i f j) (funext (rows i wr))

theorem component_of_match {s : Words} {i : Slot} (ok : Matches d tops e i s)
    (wr : Bool) (p : List Ext.Elem) (len : p.length = 4) :
    Host.Tower.decode (claim s wr p) =
      NativeSampler.Layer.weighted (p.map Host.Tower.decode) (Local.remainingFn (memoryTerms d tops e i wr) []) := by
  rw [(initial_claim s wr p len).2, show (fun j => Host.Tower.decode (element s wr j)) =
    table16 d tops e wr i from funext (ok wr),memoryTerms,← weighted_step,← depths i,finite]
  have n := (initial_claim s wr p len).1
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn,n]
  intro j left right
  rw [List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem component (ok : compareSlices xs cols = true) (rows : RowsMatch d tops e cols)
    (i : Slot) (wr : Bool) (p : List Ext.Elem) (len : p.length = 4) :
    Host.Tower.decode (claim (xs i) wr p) =
      NativeSampler.Layer.weighted (p.map Host.Tower.decode) (Local.remainingFn (memoryTerms d tops e i wr) []) :=
  component_of_match (at_slot ok rows i) wr p len

/-- The two memory claims are consecutive. Keep other claims separate
when this is the prefix of a wider batch. -/
def batch (d : Masks.Jobs) (tops e : Words) (i : Slot) (b : Ext.Elem) : Local.Terms :=
  let k := Reduction.depth i - 1
  let rd := child (leaf d tops e i false) k
  let wr := child (leaf d tops e i true) k
  [(1,rd false,rd true),(Host.Tower.decode b,wr false,wr true)]

def request (s : Words) (p : List Ext.Elem) (b : Ext.Elem) : Request :=
  ⟨Ext.horner [claim s false p,claim s true p] b,Ext.one⟩

theorem combine (p : List L) (f g : List L → L) (z : L) :
    NativeSampler.Layer.weighted p (fun x => f x + g x * z) =
      NativeSampler.Layer.weighted p f + NativeSampler.Layer.weighted p g * z := by
  induction p generalizing f g with
  | nil => rfl
  | cons a p ih =>
    simp only [NativeSampler.Layer.weighted]
    have step (c : L) :
        NativeSampler.Layer.weighted p (fixHead (fun x => f x + g x * z) c) =
          NativeSampler.Layer.weighted p (fixHead f c) +
            NativeSampler.Layer.weighted p (fixHead g c) * z := ih (fixHead f c) (fixHead g c)
    rw [step,step]
    ring

theorem pair_of_match {s : Words} {i : Slot} (ok : Matches d tops e i s)
    (p : List Ext.Elem) (len : p.length = 4) (b : Ext.Elem) :
    Local.correct (batch d tops e i b) [] p (request s p b) := by
  have split : Local.remainingFn (batch d tops e i b) [] =
      fun x => Local.remainingFn (memoryTerms d tops e i false) [] x +
        Local.remainingFn (memoryTerms d tops e i true) [] x * Host.Tower.decode b := by
    funext x
    simp only [batch,Local.remainingFn,List.nil_append,memoryTerms,terms,relation]
    ring
  unfold Local.correct
  rw [split,combine]
  simp only [request,Ext.horner,List.foldr_cons,List.foldr_nil,Reduction.model_add,
    Host.Tower.model_mul,Reduction.model_zero,Reduction.model_one,zero_mul,add_zero,mul_one]
  rw [component_of_match ok false p len,component_of_match ok true p len]

theorem pair (ok : compareSlices xs cols = true) (rows : RowsMatch d tops e cols)
    (i : Slot) (p : List Ext.Elem) (len : p.length = 4) (b : Ext.Elem) :
    Local.correct (batch d tops e i b) [] p (request (xs i) p b) :=
  pair_of_match (at_slot ok rows i) p len b

theorem dense_pair {ws : Words} (cap : Masks.capture ws tops d = true)
    (issued : Compiled.Emits d tops e cols) (ok : compareSlices xs cols = true)
    (p : List Ext.Elem) (len : p.length = 4) (b : Ext.Elem) :
    width 6 = 2 ∧ Local.correct (batch d tops e 6 b) [] p (request (xs 6) p b) :=
  ⟨by decide +kernel,pair ok (Compiled.rows_match cap issued) 6 p len b⟩

/-- Link the actual first two dots to the reference polynomial.
The equality line stays outside the next unweighted claim, including
when it vanishes. No assertion about a received cubic is made here. -/
theorem first_round (ok : compareSlices xs cols = true) (rows : RowsMatch d tops e cols)
    (i : Slot) (p : Ext.Elem) (ps : List Ext.Elem) (len : ps.length = 3) (b : Ext.Elem) :
    ∃ u : Polynomial L, u.natDegree ≤ 3 ∧
      u.eval 0 + u.eval 1 = Host.Tower.decode (request (xs i) (p::ps) b).claim ∧
      ∀ x, u.eval x =
        NativeSampler.Layer.weighted (ps.map Host.Tower.decode)
          (Local.remainingFn (batch d tops e i b) [x]) *
        NativeSampler.Layer.factor (Host.Tower.decode p) x := by
  have start := pair ok rows i (p::ps) (by simp [len]) b
  unfold Local.correct at start
  rw [show (request (xs i) (p::ps) b).weight = Ext.one from rfl,Reduction.model_one,
    mul_one,List.map_cons] at start
  obtain ⟨u,deg,ends,vals⟩ := honest_cubic (relation_degree (batch d tops e i b))
    (Host.Tower.decode p) (ps.map Host.Tower.decode)
  exact ⟨u,deg,ends.trans start.symm,vals⟩

end
#print axioms first_round
#print axioms dense_pair
#print axioms pair
#print axioms combine
#print axioms component
#print axioms pair_of_match
#print axioms component_of_match
#print axioms matches_reference
#print axioms depths
#print axioms weighted_step
#print axioms basis_claim
#print axioms select
#print axioms positions
#print axioms vertices
#print axioms coefficients
#print axioms pair_weights
#print axioms finite
#print axioms bound
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Weighted
