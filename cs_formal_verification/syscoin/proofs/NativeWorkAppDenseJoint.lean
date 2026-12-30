import NativeWorkAppDenseLinks

/-!
Count table completions preserving the bounded worker run and the
gated draws for a fixed plan of full-key occurrences. The plan stores
the number of blocks after each root, allowing zero continuations.
This is a joint observation count, not a causal production caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJoint
open RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits Controller drive)
open DenseExposure (Cell seen Same)
open DenseDomain (domain oracle encode restore)
open DenseLinks (Plan full children)
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card

variable {e : Nat} {H G : Oracle} {ctl : Controller} {fuel : Nat} {p : Plan}

def keys (H : Oracle) (p : Plan) := (p.map Prod.fst) ++ children H p

theorem addresses (H : Oracle) (p : Plan) (r : Exposure) :
    r ∈ (full H p).flatten ↔ ∃ k ∈ keys H p, r = .full k (H k) := by
  simp only [full,keys,DenseLinks.children,List.mem_flatten,List.mem_append,List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,m⟩
    rw [DenseLinks.itinerary,List.mem_cons,List.mem_map] at m
    obtain a|⟨k,h,v⟩ := m
    · exact ⟨_,.inl ⟨x,hx,rfl⟩,a⟩
    · exact ⟨k,.inr ⟨x,hx,h⟩,v.symm⟩
  · rintro ⟨k,⟨x,hx,rfl⟩|⟨x,hx,h⟩,rfl⟩
    · refine ⟨_,⟨x,hx,rfl⟩,?_⟩
      rw [DenseLinks.itinerary]
      exact List.mem_cons_self
    · refine ⟨_,⟨x,hx,rfl⟩,?_⟩
      rw [DenseLinks.itinerary,List.mem_cons]
      exact .inr (List.mem_map_of_mem (f := fun k => Exposure.full k (H k)) h)

theorem stable :
    full G p = full H p ↔ ∀ k ∈ keys H p, H k = G k := by
  rw [DenseLinks.full_eq]
  constructor
  · intro fit k m
    exact Eq.symm (show G k = H k from fit _ ((addresses _ _ _).mpr ⟨k,m,rfl⟩))
  · intro eq r mem
    obtain ⟨k,m,rfl⟩ := (addresses _ _ _).mp mem
    exact (eq k m).symm

def cells (H : Oracle) (ctl : Controller) (fuel : Nat) (p : Plan) :=
  seen (drive H ctl fuel).reads ∪ ((children H p).toFinset ×ˢ (univ : Finset (Fin 8)))

def Covered (H : Oracle) (ctl : Controller) (fuel : Nat) (p : Plan) :=
  ∀ k ∈ p.map Prod.fst, k ∈ DenseCharges.fullKeys (drive H ctl fuel).reads

def Agree (H G : Oracle) (ctl : Controller) (fuel : Nat) (p : Plan) :=
  drive G ctl fuel = drive H ctl fuel ∧ full G p = full H p

theorem root (cover : Covered H ctl fuel p) (k : Words) (mem : k ∈ p.map Prod.fst) (i : Fin 8) :
    (k,i) ∈ seen (drive H ctl fuel).reads := by
  have m := cover k mem
  rw [DenseCharges.fullKeys,List.mem_toFinset,List.mem_filterMap] at m
  obtain ⟨r,h,eq⟩ := m
  refine mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr h,?_⟩
  cases r with
  | partialWord => contradiction
  | full a d =>
    cases eq
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem observed (cover : Covered H ctl fuel p) :
    Agree H G ctl fuel p ↔ Same H G (cells H ctl fuel p) := by
  rw [Agree,DenseExposure.determined,stable]
  constructor
  · rintro ⟨a,b⟩ ⟨k,i⟩ m
    obtain left|right := mem_union.mp m
    · exact a _ left
    · have h := List.mem_toFinset.mp (mem_product.mp right).1
      exact congrFun (b k (List.mem_append.mpr (.inr h))) i
  · intro a
    refine ⟨fun x hx => a x (mem_union.mpr (.inl hx)),?_⟩
    intro k hk
    funext i
    apply a (k,i)
    obtain h|h := List.mem_append.mp hk
    · exact mem_union.mpr (.inl (root cover k h i))
    · exact mem_union.mpr (.inr (mem_product.mpr ⟨List.mem_toFinset.mpr h,mem_univ _⟩))

theorem sub (e : Nat) (H : Oracle) (ctl : Controller) (fuel : Nat) (p : Plan) :
    cells H ctl fuel p ⊆ domain e := by
  rintro ⟨k,i⟩ h
  apply DenseDomain.mem_iff.mpr
  obtain a|b := mem_union.mp h
  · have width : k.length = 10 := DenseDomain.bounded _ _ _ _ a
    omega
  · have width : k.length = 8 :=
      (DenseLinks.lengths _ _).2 _ (List.mem_toFinset.mp (mem_product.mp b).1)
    omega

theorem size (H : Oracle) (ctl : Controller) (fuel : Nat) (p : Plan) :
    (cells H ctl fuel p).card = (seen (drive H ctl fuel).reads).card +
      (children H p).toFinset.card * 8 := by
  rw [cells,card_union_of_disjoint]
  · rw [card_product,card_univ,Fintype.card_fin]
  · apply disjoint_left.mpr
    intro c ha hb
    have a := DenseDomain.bounded _ _ _ c ha
    have b := (DenseLinks.lengths _ _).2 _ (List.mem_toFinset.mp (mem_product.mp hb).1)
    omega

def tables (e : Nat) (H : Oracle) (T : Finset Cell) :=
  univ.filter fun f : Blocks.Table e => Same H (oracle f) T

theorem selected {T : Finset Cell} (bounded : T ⊆ domain e) (H : Oracle) (f : Blocks.Table e) :
    f ∈ tables e H T ↔ encode f ∈ Fintype.piFinset
      (fun i : domain e => DenseExposure.choices H T i) := by
  rw [tables,mem_filter,Fintype.mem_piFinset,← DenseExposure.selected,and_iff_right (mem_univ _)]
  have eq : ∀ p ∈ T, DenseExposure.replace H (domain e) (encode f) p.1 p.2 = oracle f p.1 p.2 := by
    rintro ⟨k,i⟩ mem
    simp only [DenseExposure.replace,dite_eq_left (bounded mem),encode,BitVec.ofFin_toFin]
  exact ⟨fun h c m => (h c m).trans (eq c m).symm,fun h c m => (h c m).trans (eq c m)⟩

theorem mass {T : Finset Cell} (bounded : T ⊆ domain e) (H : Oracle) :
    (tables e H T).card * (2^32)^T.card = Fintype.card (Blocks.Table e) := by
  have rect : (tables e H T).card =
      (Fintype.piFinset (fun i : domain e => DenseExposure.choices H T i)).card := by
    apply card_bij (fun g _ => encode g)
    · exact fun g h => (selected bounded H g).mp h
    · intro a _ b _ eq
      simpa only [DenseDomain.restore_encode] using congrArg restore eq
    · intro a h
      have eq := DenseDomain.encode_restore a
      refine ⟨restore a,(selected bounded H _).mpr ?_,eq⟩
      rwa [eq]
  have free : (tables e H T).card = (2^32)^((domain e \ T).card) := by
    rw [rect,Fintype.card_piFinset,← DenseExposure.free_count,← prod_const,prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h : i.val ∈ T
    · rw [DenseExposure.choices,ite_eq_left h,ite_eq_right (not_not.mpr h),card_singleton]
    · rw [DenseExposure.choices,ite_eq_right h,ite_eq_left h,card_univ,Fintype.card_fin]
  rw [free,DenseDomain.total,← pow_add,card_sdiff_add_card_eq_card bounded]

def matchesPlan (e : Nat) (H : Oracle) (ctl : Controller) (fuel : Nat) (p : Plan) :=
  univ.filter fun g : Blocks.Table e => Agree H (oracle g) ctl fuel p

theorem count (e : Nat) (cover : Covered H ctl fuel p) :
    (matchesPlan e H ctl fuel p).card *
      (2^32)^((seen (drive H ctl fuel).reads).card + (children H p).toFinset.card * 8) =
      Fintype.card (Blocks.Table e) := by
  have eq : matchesPlan e H ctl fuel p = tables e H (cells H ctl fuel p) := by
    ext g
    simp only [matchesPlan,tables,mem_filter,observed cover]
  rw [eq,← size]
  exact mass (sub _ _ _ _ _) _

#print axioms addresses
#print axioms stable
#print axioms root
#print axioms observed
#print axioms sub
#print axioms size
#print axioms selected
#print axioms mass
#print axioms count

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseJoint
