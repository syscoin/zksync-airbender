import NativeLaterFold
import NativeWorkAppDenseAddress
import NativeWorkAppDenseChildren

/-!
Two arithmetic changes in verifier_common/src/whir/mod.rs. The power table
uses eight least-significant-first radix-16 positions. The later reader
applies two pairs of challenges to previously accumulated base entries.
Compare the decoded result with one scalar update per challenge. This
covers the arithmetic, leaving the Rust execution and challenge origins
to their separate correspondence checks.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace RetainedEpilogue.Unified.Whir.Later.Arithmetic
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Syscoin.BabyBear6.E39610A6
open NC4.Sidecar
open Ext (Elem)
open Host.Tower (model_mul)
open DenseChildren (model_sub)
open Reduction (model_one model_zero model_add)
attribute [local instance] pPrime quadFact cubicFact

section Windows
variable {R : Type} [Monoid R]

/-- Slot zero is the identity. After writing slot fifteen, the loop
multiplies once more to obtain the next row's generator. -/
def power (g : R) : Nat → R
  | 0 => 1
  | d+1 => power g d * g

def window : Nat → R → Nat → R
  | 0, _, _ => 1
  | rows+1, g, i => power g (i%16) * window rows (power g 16) (i/16)

theorem slot (g : R) (d : Nat) : power g d = g^d := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [power,ih,pow_succ]

theorem queries (n : Nat) (g : R) (i : Nat) (lt : i < 16^n) :
    window n g i = g^i := by
  induction n generalizing g i with
  | zero =>
    rw [pow_zero] at lt
    rw [show i = 0 by omega,window,pow_zero]
  | succ n ih =>
    have bound : i/16 < 16^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
      exact lt
    rw [window,ih _ _ bound,slot,slot,← pow_mul,← pow_add,Nat.mod_add_div]

theorem all_words (g : R) (i : UInt32) : window 8 g i.toNat = g^i.toNat := by
  exact queries 8 g _ i.toNat_lt

end Windows

noncomputable section

def view (e : Entry) : L × L × L := (Host.Tower.decode e.point,Host.Tower.decode e.factor,Host.Tower.decode e.coefficient)

def advanceOne (x : L × L × L) (alpha : Elem) : L × L × L :=
  let a := Host.Tower.decode alpha
  (x.1*x.1,x.2.1 * ((1-a) + (a+a-1)*x.1),x.2.2)

theorem two_factors (a b x : Elem) :
    Host.Tower.decode (Ext.horner (extendPair (extendPair [Ext.one] a) b) x) =
      ((1-Host.Tower.decode a) + (Host.Tower.decode a+Host.Tower.decode a-1)*Host.Tower.decode x) *
        ((1-Host.Tower.decode b) + (Host.Tower.decode b+Host.Tower.decode b-1)*(Host.Tower.decode x*Host.Tower.decode x)) := by
  simp only [extendPair,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Ext.horner,List.foldr_cons,List.foldr_nil,model_add,model_mul,model_sub,model_one,model_zero]
  ring

theorem two (a b : Elem) (es : List Entry) :
    (basePair a b es).map view =
      (es.map view).map (fun x => advanceOne (advanceOne x a) b) := by
  rw [basePair,List.map_map,List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,view,advanceOne,Whir.Later.square,model_mul,two_factors,
    mul_assoc]

theorem four (s : State) (a b c d : Elem) :
    (batch s [a,b,c,d]).acc.base.map view =
      (s.acc.base.map view).map (fun x => [a,b,c,d].foldl advanceOne x) := by
  change (basePair c d (basePair a b s.acc.base)).map view = _
  rw [two,two,List.map_map]
  rfl

theorem run {t : NC4.Sidecar.Setup.Cache} {p : Phase}
    {s : State} {es : List Event} {out : State × List Elem}
    (ok : Walk t (folds p 4 s) es out) :
    (batch out.1 out.2).acc.base.map view =
      (out.1.acc.base.map view).map (fun x => out.2.foldl advanceOne x) := by
  have len := (folds_width ok).2.2.1
  generalize out.2 = xs at len ⊢
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    first | exact four _ _ _ _ _ | simp at len

end
#print axioms slot
#print axioms queries
#print axioms all_words
#print axioms two_factors
#print axioms two
#print axioms four
#print axioms run
end RetainedEpilogue.Unified.Whir.Later.Arithmetic
