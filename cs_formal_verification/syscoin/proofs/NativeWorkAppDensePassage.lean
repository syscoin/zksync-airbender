import NativeWorkAppDenseSeal

/-!
Preserve the partial transcript on every stop. On success the three
standard layers add 2004 words without any ordinary table lookup.
The last 34 claims have the original 32 physical columns in order.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePassage
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseHierarchy (Job input)
open DenseVectors (Gate)
open DenseStandard (Context Refers)
open DenseSeal (rounds)
open DensePackets (pack claims)
open DenseStages (Status)
local notation "dec6" => Host.Tower.decode

abbrev Return := DenseStages.Output

def one (gs : List Gate) (send : List Elem → List Elem) (a : Layer) : Return :=
  let r := rounds gs a
  match r.stop with
  | some why => ⟨r.sent,.stopped 0 why⟩
  | none =>
    let xs := send r.point
    ⟨r.sent ++ pack xs,.ready (DenseSeal.next r xs)⟩

def chain (r : Return) (k : Layer → Return) : Return :=
  match r.status with
  | .stopped .. => r
  | .ready a => (k a).prepend r.sent

def start (j : Job) := one (DenseHierarchy.first j) (claims (DenseHierarchy.second j))
def middle (j : Job) := one (DenseHierarchy.second j) (claims (DenseHierarchy.third j))
def endAt (j : Job) := one (DenseHierarchy.third j) (DensePackets.terminal j.source)

def complete (j : Job) (r : Return) :=
  chain (chain (chain r (start j)) (middle j)) (endAt j)

noncomputable section

def Reaches (r : Return) (n : Nat) (q : Layer → Prop) : Prop :=
  match r.status with
  | .ready a => r.sent.length = n ∧ a.point.length = 24 ∧ q a
  | .stopped .. => r.sent.length < n

theorem extend {r : Return} {n m : Nat} {p q : Layer → Prop} {k : Layer → Return}
    (ok : Reaches r n p) (step : ∀ a, a.point.length = 24 → p a → Reaches (k a) m q) :
    Reaches (chain r k) (n+m) q := by
  unfold Reaches at ok ⊢
  unfold chain
  cases e : r.status with
  | stopped =>
    rw [e] at ok
    simp only [e]
    omega
  | ready a =>
    rw [e] at ok
    have pass := step a ok.2.1 ok.2.2
    unfold Reaches at pass
    simp only [DenseStages.Output.prepend,List.length_append,ok.1]
    cases he : (k a).status with
    | stopped => rw [he] at pass; omega
    | ready => rw [he] at pass; exact ⟨by omega,pass.2⟩

variable {a : Layer} {gs : List Gate} {ts : List DenseStandard.Pair}

theorem pass (send : List Elem → List Elem) (len : a.point.length = 24)
    (eq : gs.map DenseVectors.pair = ts) (ok : Refers ts a)
    (n : Nat) (count : ∀ z, (send z).length = n) (q : Layer → Prop)
    (step : (rounds gs a).stop = none →
      q (DenseSeal.next (rounds gs a) (send (rounds gs a).point))) :
    Reaches (one gs send a) (576+6*n) q := by
  have size := DenseSeal.shape eq ok len
  dsimp only at size
  simp only [one,Reaches]
  cases e : (rounds gs a).stop with
  | some why =>
    rw [e] at size
    dsimp only
    omega
  | none =>
    rw [e] at size
    exact ⟨by rw [List.length_append,size.2,DensePackets.length,count],size.1,step e⟩

def Physical (c : Context) (a : Layer) :=
  a.claims.length = 34 ∧
    ∀ i : Fin 32, dec6 (a.claims[i.val]?.getD Ext.zero) =
      NativeSampler.Layer.interp (DenseAddress.physical c.d i.val) (a.point.map dec6)

variable {c : Context}

theorem first (len : a.point.length = 24) (ok : Refers (DenseStandard.two c) a) :
    Reaches (start (input c) a) 600 (Refers (DenseStandard.four c)) :=
  pass _ len (DenseHierarchy.two c) ok 4 (fun _ => rfl) _ fun d => (DenseSeal.step2 ok d).2

theorem second (len : a.point.length = 24) (ok : Refers (DenseStandard.four c) a) :
    Reaches (middle (input c) a) 624 (Refers (DenseStandard.eight c)) :=
  pass _ len (DenseHierarchy.four c) ok 8 (fun _ => rfl) _ fun d => (DenseSeal.step4 ok d).2

theorem third (top : Masks.TopOK c.tops = true)
    (len : a.point.length = 24) (ok : Refers (DenseStandard.eight c) a) :
    Reaches (endAt (input c) a) 780 (Physical c) := by
  apply pass _ len (DenseHierarchy.eight c) ok 34 (DensePackets.count _) _
  intro done
  obtain ⟨_,opens⟩ := DenseSeal.step8 top ok len done
  simp only [Physical,DenseSeal.next,Ext.group,List.length_map,List.length_range,
    DensePackets.count]
  refine ⟨trivial,?_⟩
  intro i
  have hi : i.val < 34 := by omega
  simp only [List.getElem?_map,List.getElem?_range,hi,Option.map_some,
    Option.getD_some]
  exact opens i

theorem all {r : Return} (top : Masks.TopOK c.tops = true)
    (ok : Reaches r 7290 (Refers (DenseStandard.two c))) :
    Reaches (complete (input c) r) 9294 (Physical c) :=
  extend (extend (extend ok (fun _ => first)) (fun _ => second)) (fun _ => third top)

#print axioms extend
#print axioms pass
#print axioms first
#print axioms second
#print axioms third
#print axioms all

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePassage
