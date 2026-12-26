import DomainLedger
import NativeUnwind

/-!
SYSCOIN. Encode the eight recursion slots as the same sequence of 64
words used by V33.Pinned.flatten. A collision on any supplied list maps
to a collision in the shared Blake scope if those image calls are in the
observed transcript and their answers agree with the projection.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 1500
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle
open NativeChain (Image)
open scoped Classical

def flatten (i : Image) : List (BitVec 32) :=
  [i.app, i.unrolled, i.moreUnrolled, i.bridge, i.unified, i.firstCompression,
    i.moreCompression, i.finalCompression].flatMap List.ofFn

theorem stored_length (i : Image) : (flatten i).length = 64 := by simp [flatten]

private theorem peel {x y : NativeChain.Digest} {xs ys : List (BitVec 32)}
    (eq : List.ofFn x ++ xs = List.ofFn y ++ ys) : x = y ∧ xs = ys := by
  obtain ⟨fst,snd⟩ := List.append_inj eq (by simp)
  exact ⟨List.ofFn_injective fst,snd⟩

theorem flatten_injective : Function.Injective flatten := by
  rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨j,k,l,m,n,o,p,q⟩ eq
  simp only [flatten,List.flatMap_cons,List.flatMap_nil] at eq
  obtain ⟨h1,t1⟩ := peel eq
  obtain ⟨h2,t2⟩ := peel t1
  obtain ⟨h3,t3⟩ := peel t2
  obtain ⟨h4,t4⟩ := peel t3
  obtain ⟨h5,t5⟩ := peel t4
  obtain ⟨h6,t6⟩ := peel t5
  obtain ⟨h7,t7⟩ := peel t6
  obtain ⟨h8,t8⟩ := peel t7
  rw [h1,h2,h3,h4,h5,h6,h7,h8]

def word (x : BitVec 32) : Word := x.toFin

variable {extra : Nat} {B : Type}

def imageInput (B : Type) (room : 54 ≤ extra) (i : Image) : Address extra B :=
  .inl (Paired.key extra ((flatten i).map word) (by
    rw [List.length_map,stored_length]
    omega))

variable (room : 54 ≤ extra)

theorem image_injective : Function.Injective (imageInput B room) := by
  intro x y eq
  have limbs := congrArg Paired.unpack (Sum.inl.inj eq)
  simp only [Paired.recover] at limbs
  exact flatten_injective ((List.map_injective_iff.mpr (fun _ _ e =>
    BitVec.eq_of_toFin_eq e)) limbs)

def toWords (d : NativeChain.Digest) : Digest := fun i => (d i).toFin

variable [DecidableEq B] [Fintype B]
variable (ask : Strategy (Address extra B) Digest) (q : Nat) (f : Table extra B)

def Realized (c : NativeChain.Checks) (scope : List Image) : Prop :=
  ∀ i ∈ scope, imageInput B room i ∈ seen ask f q [] ∧
    f (imageInput B room i) = toWords (c.hash i)

omit [DecidableEq B] in
theorem in_blake (i : Image) : imageInput B room i ∈ firstDomain extra B := by
  simp [firstDomain,imageInput]

theorem image_event {c : NativeChain.Checks} {scope : List Image}
    (real : Realized room ask q f c scope)
    (collision : ∃ x ∈ scope, ∃ y ∈ scope, c.hash x = c.hash y ∧ x ≠ y) :
    f ∈ QueryOracle.Joint.firstHits ask q localDup := by
  obtain ⟨x,xs,y,ys,e,ne⟩ := collision
  obtain ⟨sx,fx⟩ := real x xs
  obtain ⟨sy,fy⟩ := real y ys
  have paid : f ∈ QueryOracle.Joint.firstHits ask q
      (QueryOracle.Joint.duplicate (firstDomain extra B)) :=
    (QueryOracle.Joint.collision_event _ _ _ _).mpr
      ⟨_,mem_inter.mpr ⟨sx,in_blake room x⟩,_,mem_inter.mpr ⟨sy,in_blake room y⟩,
        (fun eq => ne (image_injective room eq)),fx.trans ((congrArg toWords e).trans fy.symm)⟩
  obtain ⟨k,used,old⟩ := (QueryOracle.Joint.membership _ _ _ _).mp paid
  exact (QueryOracle.Joint.membership _ _ _ _).mpr ⟨k,used,Or.inl old⟩

theorem image_projection {N : Type} {c : NativeChain.Checks} {p : NativeChain.Projection N}
    {i : Image} {root : N} (real : Realized room ask q f c (i :: NativeChain.images p 10 root))
    (bad : NativeChain.Collision c i p root) :
    f ∈ QueryOracle.Joint.firstHits ask q localDup := image_event room ask q f real bad.2

#print axioms stored_length
#print axioms flatten_injective
#print axioms image_injective
#print axioms in_blake
#print axioms image_event
#print axioms image_projection
end NativeSampler.Joint
end
