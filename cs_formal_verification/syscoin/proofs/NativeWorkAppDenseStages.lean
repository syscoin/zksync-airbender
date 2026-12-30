import NativeWorkAppDenseSteps
import NativeWorkAppDenseHeader

/-!
Produce an arbitrary number of paired layers. Custom-IV calls use the
fixed compression function. Each successful split performs exactly one
ordinary digest continuation. Its answer feeds the next layer directly.
No coefficient or terminal payload comes from the verifier tape.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStages
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseSteps (generate Report Trace)
open DenseJournal (Call Checked nextCall)
open DenseDispatch (Oracle)
open DenseChildren (children pack)
open DenseCascade (hashes)
local notation "dec6" => Host.Tower.decode

inductive Status where
  | stopped (remaining : Nat) (why : DenseCubic.Halt)
  | ready (a : Layer)

structure Output where
  sent : Words
  status : Status

def Output.prepend (a : Output) (w : Words) : Output := ⟨w ++ a.sent,a.status⟩

def lifted (point : List Elem) (ch : Words × Seed) (xs : Words) : Layer :=
  let raw := (ch.1.take 12).map reduceRaw
  let last := Ext.get raw 0
  let claims := [0,1].map fun j => Ext.dot (Ext.group 2 (xs.drop (12*j))) (Ext.eqs [last])
  ⟨ch.2,last::point,claims,Ext.get raw 1⟩

def stage (x y : Nat → Elem) (k : Nat) (a : Layer) :=
  generate Blake.hashes a.base a.point a.seed a.request (children x y k)

def produce (x y : Nat → Elem) : Nat → Layer → Call Output
  | 0, a => DenseJournal.fixed ⟨[],.ready a⟩
  | k+1, a =>
    let r := stage x y k a
    match r.result with
    | .stopped why => DenseJournal.fixed ⟨r.sent,.stopped (k+1) why⟩
    | .done v =>
      let xs := pack v
      nextCall (DenseCascade.draw (Blake.hashes.chain r.seed xs) 2) fun ch =>
      nextCall (produce x y k (lifted r.draws ch xs)) fun out =>
      DenseJournal.fixed (out.prepend (r.sent ++ xs))

variable (x y : Nat → Elem)

theorem checked (e n : Nat) (a : Layer) : Checked e (produce x y n a) := by
  induction n generalizing a with
  | zero => rw [produce]; exact DenseJournal.constant ..
  | succ k ih =>
    rw [produce]
    dsimp only
    split
    · exact DenseJournal.constant ..
    · apply DenseJournal.compose (DenseCascade.drawn ..)
      intro
      exact DenseJournal.compose (ih _) (fun _ => DenseJournal.constant ..)

def advance (H : Oracle) (r : Report) (v : DenseChildren.Quad) : Layer :=
  DenseGkr.splitPair (hashes H) r.atSplit (pack v)

theorem produced (k : Nat) (a : Layer) (H : Oracle) :
    let r := stage x y k a
    let out := produce x y (k+1) a H
    match r.result with
    | .stopped why => out.value = ⟨r.sent,.stopped (k+1) why⟩ ∧ out.log = []
    | .done v =>
      let tail := produce x y k (advance H r v) H
      out.value = tail.value.prepend (r.sent ++ pack v) ∧
        out.log.length = 1 + tail.log.length := by
  dsimp only
  rw [produce]
  dsimp only
  cases e : (stage x y k a).result with
  | stopped => exact ⟨rfl,rfl⟩
  | done v =>
    have dr := DenseCascade.drawn_value
      (Blake.hashes.chain (stage x y k a).seed (pack v)) 2 H
    simp only [nextCall,DenseJournal.fixed,List.append_nil,List.length_append,dr.1,dr.2]
    exact ⟨rfl,rfl⟩

def width : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d => 24*d+24+width k (d+1)

noncomputable section

def Ready (x y : Nat → Elem) := DenseProduct.RightAt (dec6 ∘ x) (dec6 ∘ y)

inductive Witness (H : Oracle) : Nat → Layer → Output → Nat → Prop
  | endAt (a : Layer) (ok : Ready x y 0 a) : Witness H 0 a ⟨[],.ready a⟩ 0
  | abort (k a r why)
      (tr : Trace Blake.hashes a.base a.point a.seed a.request r)
      (halt : r.result = .stopped why) :
      Witness H (k+1) a ⟨r.sent,.stopped (k+1) why⟩ 0
  | step (k a r v out calls)
      (tr : Trace Blake.hashes a.base a.point a.seed a.request r)
      (done : r.result = .done v) (truth : DenseSteps.Exact (dec6 ∘ x) (dec6 ∘ y) k [] r)
      (more : Witness H k (advance H r v) out calls) :
      Witness H (k+1) a (out.prepend (r.sent ++ pack v)) (1+calls)

theorem certified (n : Nat) (a : Layer) (ok : Ready x y n a) (H : Oracle) :
    let r := produce x y n a H
    Witness x y H n a r.value r.log.length := by
  induction n generalizing a with
  | zero => rw [produce]; exact .endAt _ ok
  | succ k ih =>
    unfold Ready at ok
    rw [DenseProduct.RightAt] at ok
    obtain ⟨tr,truth⟩ := DenseSteps.generated Blake.hashes a.seed
      (DenseChildren.initial x y k) ok (Ext.horner_valid _ _)
    have h := produced x y k a H
    dsimp only at h ⊢
    cases he : (stage x y k a).result with
    | stopped why =>
      rw [he] at h
      rw [h.1,h.2]
      exact .abort _ _ _ _ tr he
    | done v =>
      rw [he] at h
      rw [h.1,h.2]
      exact .step _ _ _ _ _ _ tr he truth
        (ih _ (DenseSteps.split truth he (hashes H)))


theorem boundary {H : Oracle} {n : Nat} {a : Layer} {out : Output} {calls : Nat}
    (ok : Witness x y H n a out calls) :
    match out.status with
    | .ready z => Ready x y 0 z ∧ z.point.length = a.point.length+n ∧
        calls = n ∧ out.sent.length = width n a.point.length
    | .stopped rem _ => 0 < rem ∧ calls+rem = n ∧ out.sent.length < width n a.point.length := by
  induction ok with
  | endAt a ok => exact ⟨ok,rfl,rfl,rfl⟩
  | abort k a r why tr halt =>
    obtain ⟨size,count⟩ := DenseSteps.extent tr
    rw [halt] at count
    simp only [width] at count ⊢
    exact ⟨Nat.succ_pos _,Nat.zero_add _,by omega⟩
  | step k a r v out calls tr done _ _ ih =>
    obtain ⟨size,count⟩ := DenseSteps.extent tr
    rw [done] at count
    have len : (advance H r v).point.length = a.point.length+1 := by
      change r.draws.length + 1 = _
      rw [count]
    simp only [Output.prepend,List.length_append,DenseChildren.width,width]
    rw [len] at ih
    cases he : out.status with
    | ready z =>
      rw [he] at ih
      exact ⟨ih.1,by omega,by omega,by omega⟩
    | stopped rem why =>
      rw [he] at ih
      exact ⟨ih.1,by omega,by omega⟩

#print axioms checked
#print axioms produced
#print axioms certified
#print axioms boundary

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStages
