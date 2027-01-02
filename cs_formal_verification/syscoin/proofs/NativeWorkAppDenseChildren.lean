import NativeWorkAppDenseProduct

/-!
Direct child evaluation for a two-output pairwise-product layer.
A Boolean argument selects the low coordinate first. Establish the
fold invariant for arbitrary disclosed coordinates before drawing the
next one. The four child values are retained separately.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseChildren
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open NativeSampler.Layer (interp)
open DenseGkr (Four)

private theorem cast_diff (a b : Nat) : ((a + prime - b % prime : Nat) : F) = (a : F) - b := by
  have hb : b % prime ≤ a + prime :=
    le_trans (Nat.mod_lt b (by decide +kernel : 0 < prime)).le (Nat.le_add_left _ _)
  rw [Nat.cast_sub hb,Nat.cast_add,Host.Tower.cast_limb,show (prime : F) = 0 from ZMod.natCast_self _,add_zero]

theorem model_sub (x y : Elem) : Host.Tower.decode (Ext.sub x y) = Host.Tower.decode x - Host.Tower.decode y := by
  have sub (a b c d e f : K) :
      Native.triple (a-d) (b-e) (c-f) = Native.triple a b c - Native.triple d e f := by
    simp only [Native.triple_eq,map_sub]
    ring
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.sub
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,Host.Tower.cast_limb,cast_diff,
    sub_mul,Host.Tower.pair_sub,sub]

structure Quad where
  a : Elem
  b : Elem
  c : Elem
  d : Elem

abbrev Table := List Bool → Quad

def mix (a b x : Elem) := Ext.add a (Ext.mul x (Ext.sub b a))

def plug (t : Table) (x : Elem) : Table := fun bs =>
  let l := t (false::bs)
  let r := t (true::bs)
  ⟨mix l.a r.a x,mix l.b r.b x,mix l.c r.c x,mix l.d r.d x⟩

def pack (q : Quad) : Words :=
  Ext.toList q.a ++ Ext.toList q.b ++ Ext.toList q.c ++ Ext.toList q.d

def address : List Bool → Nat
  | [] => 0
  | b::bs => 2 * address bs + b.toNat

def children (x y : Nat → Elem) (k : Nat) : Table := fun bs =>
  let i := 2 * address bs
  ⟨Reduction.collapse x k i,Reduction.collapse x k (i+1),
    Reduction.collapse y k i,Reduction.collapse y k (i+1)⟩

noncomputable section

def point (bs : List Bool) : List L := bs.map fun b => if b then 1 else 0

def value (q : Quad) : Four :=
  ((Host.Tower.decode q.a,Host.Tower.decode q.b),(Host.Tower.decode q.c,Host.Tower.decode q.d))

def Holds (t : Table) (f g : Nat → L) (k : Nat) (z : List L) :=
  ∀ bs, value (t bs) = DenseGkr.expected f g k (z ++ point bs)

theorem mix_value (a b x : Elem) :
    Host.Tower.decode (mix a b x) = (1-Host.Tower.decode x)*Host.Tower.decode a + Host.Tower.decode x*Host.Tower.decode b := by
  rw [mix,model_add,model_mul,model_sub]
  ring

theorem interpolation (a : List Bool → L) (z : List L) (x : L) (ps : List L) :
    interp a (z ++ x::ps) =
      (1-x) * interp a (z ++ 0::ps) + x * interp a (z ++ 1::ps) := by
  induction z generalizing a with
  | nil => simp [interp]
  | cons p zs ih =>
    simp only [List.cons_append,interp]
    rw [ih,ih (fun bs => a (true::bs))]
    ring

def merge (x : L) (l r : Four) : Four :=
  (((1-x)*l.1.1+x*r.1.1,(1-x)*l.1.2+x*r.1.2),
   ((1-x)*l.2.1+x*r.2.1,(1-x)*l.2.2+x*r.2.2))

theorem fold_value (t : Table) (x : Elem) (bs : List Bool) :
    value (plug t x bs) = merge (Host.Tower.decode x) (value (t (false::bs))) (value (t (true::bs))) := by
  simp only [value,merge,plug,mix_value]

theorem bind_point (f g : Nat → L) (k : Nat) (z : List L) (x : L) (bs : List Bool) :
    DenseGkr.expected f g k (z ++ [x] ++ point bs) =
      merge x (DenseGkr.expected f g k (z ++ point (false::bs)))
        (DenseGkr.expected f g k (z ++ point (true::bs))) := by
  simp only [List.append_assoc,List.singleton_append,point,List.map_cons,Bool.false_eq_true,
    ↓reduceIte,DenseGkr.expected,DenseGkr.interpolate,merge]
  exact congrArg₂ Prod.mk
    (congrArg₂ Prod.mk (interpolation _ _ _ _) (interpolation _ _ _ _))
    (congrArg₂ Prod.mk (interpolation _ _ _ _) (interpolation _ _ _ _))

variable {t : Table} {f g : Nat → L} {k : Nat} {z : List L}

theorem fold (ok : Holds t f g k z) (x : Elem) :
    Holds (plug t x) f g k (z ++ [Host.Tower.decode x]) := by
  intro bs
  rw [fold_value,ok,ok,bind_point]

theorem at_end (ok : Holds t f g k z) :
    value (t []) = DenseGkr.expected f g k z := by simpa [point] using ok []


theorem address_eq (bs : List Bool) : address bs = Weighted.index bs := by
  induction bs <;> simp_all [address,Weighted.index]

theorem initial (x y : Nat → Elem) (d : Nat) :
    Holds (children x y d) (Host.Tower.decode ∘ x) (Host.Tower.decode ∘ y) d [] := by
  intro bs
  simp only [value,children,Reduction.collapse_value,address_eq,DenseGkr.expected,
    DenseGkr.interpolate,List.nil_append,point,Weighted.select,Weighted.child]
  simp [Weighted.index]

theorem width (q : Quad) : (pack q).length = 24 := by
  simp [pack,Ext.toList]

theorem recover (q : Quad) : DenseGkr.received (pack q) = value q := by
  have h (x y : Elem) (e : x.raw = y.raw) : Host.Tower.decode x = Host.Tower.decode y :=
    congrArg (fun z => Native.point ((List.ofFn z).map BitVec.toNat)) e
  simp only [DenseGkr.received,value]
  refine congrArg₂ Prod.mk (congrArg₂ Prod.mk (h _ _ ?_) (h _ _ ?_))
    (congrArg₂ Prod.mk (h _ _ ?_) (h _ _ ?_))
  all_goals
    rw [Ext.get,Ext.packed_raw]
    funext i
    fin_cases i <;> rfl

#print axioms model_sub
#print axioms mix_value
#print axioms interpolation
#print axioms fold_value
#print axioms bind_point
#print axioms fold
#print axioms at_end
#print axioms address_eq
#print axioms initial
#print axioms width
#print axioms recover

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseChildren
