import NativeWorkAppDenseAbsorbs

/-!
Reconstruct the GKR layer from the proof prefix without auxiliary
logs. This projection has no acceptance predicate. It only computes
values that a successful reader must have used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixOnly
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseGkr (Cursor)
attribute [local irreducible] DenseGkr.plan DenseWhir.front Gkr.draw Gkr.step
attribute [local irreducible] DenseGkr.splitPair DenseGkr.validRound DenseGkr.start
local notation "dec6" => Host.Tower.decode
def points (h : Hashes) : Nat → Seed → Words → Seed × List Elem
  | 0,s,_ => (s,[])
  | n+1,s,xs =>
    let u := Gkr.step h s Ext.zero (xs.take 24)
    let a := points h n u.1 (xs.drop 24)
    (a.1,u.2.1 :: a.2)

def width (k : DenseGkr.Kind) := 24*k.size + k.count

def layer (h : Hashes) (s : Seed) (k : DenseGkr.Kind) (xs : Words) : Layer :=
  let a := points h k.size s (xs.take (24*k.size))
  let ys := xs.drop (24*k.size)
  match k with
  | .product _ =>
    DenseGkr.splitPair h ⟨a.1,⟨Ext.zero,Ext.zero⟩,a.2,⟨0,[],[],0,[],[]⟩⟩ ys
  | .standard _ n =>
    let seed := h.chain a.1 ys
    ⟨seed,a.2,Ext.group n ys,Ext.get ((List.ofFn seed).map reduceRaw) 0⟩

def run (h : Hashes) : List DenseGkr.Kind → Layer → Words → Layer
  | [],l,_ => l
  | k::ks,l,xs => run h ks (layer h l.seed k (xs.take (width k))) (xs.drop (width k))

def recover (v : View) (e xs : Words) : Layer :=
  let ys := xs.take 9294
  let init := DenseGkr.start v e (ys[136]?.getD 0) (ys[137]?.getD 0) ((ys.drop 138).take 192)
  run Blake.hashes DenseGkr.plan init (ys.drop 330)

variable {h : Hashes} {ps : List Elem} {s : Seed} {q : Gkr.Request}
    {c : Cursor} {m : DenseGkr.End}

theorem walk (ok : DenseGkr.consume h ps s q c = some m) :
    points h ps.length s (c.tape.take (24*ps.length)) = (m.seed,m.point) := by
  induction ps generalizing s q c m with
  | nil =>
    rw [DenseGkr.consume] at ok
    cases ok
    rfl
  | cons p ps ih =>
    rw [DenseGkr.consume] at ok
    split at ok <;> try contradiction
    obtain ⟨y,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
    have eq := ih tail
    rw [List.length_cons,points,List.take_take,Nat.min_eq_left (by omega),List.drop_take,
      show 24*(ps.length+1)-24 = 24*ps.length by omega]
    unfold Gkr.step at eq ⊢
    rw [show c.next.tape = c.tape.drop 24 by rfl] at eq
    rw [eq]

variable {k : DenseGkr.Kind} {a b : DenseGkr.State}

theorem single (ok : DenseGkr.runLayer h a k = some b) :
    layer h a.layer.seed k (a.rest.tape.take (width k)) = b.layer := by
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
  obtain ⟨_,shape,m,read,_,_,l,stepped,_,_,rfl⟩ := ok
  split at shape
  · rename_i dim
    simp only [Bool.and_eq_true,beq_iff_eq] at dim
    have eq := walk read
    have tape := (DenseGkr.consume_width read).2.2.1
    rw [dim.1] at eq tape
    rw [tape] at stepped
    unfold layer width
    simp only [List.take_take,Nat.min_eq_left (Nat.le_add_right _ _),List.drop_take,
      Nat.add_sub_cancel_left,eq]
    cases k with
    | product n =>
      simp only [DenseGkr.transition,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at stepped
      obtain ⟨_,_,rfl⟩ := stepped
      unfold DenseGkr.splitPair
      rfl
    | standard i o =>
      simp only [DenseGkr.transition,pure,Option.some.injEq] at stepped
      exact stepped
  · contradiction
#print axioms walk
#print axioms single

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixOnly
