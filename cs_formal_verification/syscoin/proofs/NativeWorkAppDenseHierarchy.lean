import NativeWorkAppDensePackets

/-!
Construct the ordered gates of the three standard layers from the
physical windows. Match each generated terminal packet against the
verifier's own parent wiring, including the middle permutation.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHierarchy
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseVectors (Gate Col)
open DensePackets (pack claims terminal)
open DenseStandard (Context)
local notation "dec6" => Host.Tower.decode

structure Job where
  source : Masks.Job
  tops : Words
  e : Words

def input (c : Context) : Job := ⟨c.d 6,c.tops,c.e⟩

def window (a : Job) (k : Nat) (t : Bool) : Col := fun bs =>
  DenseWindow.factorAt a.source a.tops a.e (DenseChildren.address bs) k (!t)

def row (g : Gate) : Col := fun bs => Ext.mul (g.1 bs) (g.2 bs)

def bottom (a : Job) (i : Nat) (t : Bool) : Gate :=
  (window a (2*i) t,window a (2*i+1) t)

def middle (a : Job) (i : Nat) (t : Bool) : Gate :=
  (row (bottom a (2*i) t),row (bottom a (2*i+1) t))

def upper (a : Job) (t : Bool) : Gate :=
  (row (middle a 0 t),row (middle a 1 t))

def first (a : Job) := [upper a true,upper a false]

def second (a : Job) :=
  [middle a 0 true,middle a 1 true,middle a 0 false,middle a 1 false]

def third (a : Job) :=
  (List.range 4).flatMap fun i => [false,true].map (bottom a i)

noncomputable section
variable (c : Context)

theorem row_eq (g : Gate) :
    dec6 ∘ row g = DenseStandard.row (DenseVectors.pair g) := by
  funext bs
  exact model_mul _ _

theorem window_eq (i : Nat) (t : Bool) :
    dec6 ∘ window (input c) i t = DenseStandard.window c i t := by
  funext bs
  simp only [Function.comp_apply,window,input,DenseChildren.address_eq,
    DenseWindow.factor_value,DenseStandard.window]

theorem bottom_eq (i : Nat) (t : Bool) :
    DenseVectors.pair (bottom (input c) i t) = DenseStandard.bottom c i t := by
  simp only [DenseVectors.pair,bottom,window_eq,DenseStandard.bottom]

theorem middle_eq (i : Nat) (t : Bool) :
    DenseVectors.pair (middle (input c) i t) = DenseStandard.middle c i t := by
  rw [DenseVectors.pair,middle]
  simp only [row_eq,bottom_eq,DenseStandard.middle]

theorem upper_eq (t : Bool) :
    DenseVectors.pair (upper (input c) t) = DenseStandard.top c t := by
  rw [DenseVectors.pair,upper]
  simp only [row_eq,middle_eq,DenseStandard.top]

theorem two : (first (input c)).map DenseVectors.pair = DenseStandard.two c := by
  simp only [first,List.map_cons,List.map_nil,upper_eq,DenseStandard.two]

theorem four : (second (input c)).map DenseVectors.pair = DenseStandard.four c := by
  simp only [second,List.map_cons,List.map_nil,middle_eq,DenseStandard.four]

theorem eight : (third (input c)).map DenseVectors.pair = DenseStandard.eight c := by
  simp only [third,DenseStandard.eight,List.map_flatMap,List.map_cons,List.map_nil,bottom_eq]

def Wired (c : Context) (n : Nat) (gs : List DenseStandard.Pair) (z : List Elem) (xs : Words) :=
  (DenseWhir.gates n c.tops c.e xs).map dec6 = DenseStandard.expanded gs (z.map dec6)

theorem packet4 (z : List Elem) :
    Wired c 2 (DenseStandard.two c) z (pack (claims (second (input c)) z)) := by
  apply DenseStandard.routes2 c
  have eq := DensePackets.offer (second (input c)) z
  rw [four] at eq
  exact eq

theorem packet8 (z : List Elem) :
    Wired c 4 (DenseStandard.four c) z (pack (claims (third (input c)) z)) := by
  apply DenseStandard.routes4 c
  have eq := DensePackets.offer (third (input c)) z
  rw [eight] at eq
  exact eq

theorem packet34 (top : Masks.TopOK c.tops = true) (z : List Elem) (len : z.length = 24) :
    Wired c 8 (DenseStandard.eight c) z (pack (terminal (c.d 6) z)) := by
  rw [Wired,DenseStandard.bottom_eq]
  exact DenseAddress.eight (DensePackets.virtual _ z len) top _ _ (DensePackets.opens c.d z)

#print axioms row_eq
#print axioms window_eq
#print axioms bottom_eq
#print axioms middle_eq
#print axioms upper_eq
#print axioms two
#print axioms four
#print axioms eight
#print axioms packet4
#print axioms packet8
#print axioms packet34

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHierarchy
