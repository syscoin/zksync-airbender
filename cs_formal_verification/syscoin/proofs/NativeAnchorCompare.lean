import NativeAnchorCallbacks

/-! SYSCOIN. MerkleTreeCap<16>::compare_single_with_flattened compares
all eight limbs in each row. Model the two accumulated boolean passes and
prove that they implement the flat comparisons used by both readers. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace V33.Pinned.Anchors
open NC4.Sidecar (Words Word)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified

def cell (ws : Words) (r : Fin 16) (k : Fin 8) := atWord ws (r.val*8+k.val)

def compare (a b : Words) : Bool :=
  (List.finRange 16).foldl (fun eq r =>
    (List.finRange 8).foldl (fun prev k => prev && cell a r k == cell b r k) eq) true

theorem cell_read (ws : Words) (ok : ws.length = 128) (r : Fin 16) (k : Fin 8) :
    let i := r.val*8+k.val
    i < 128 ∧ i/8 = r.val ∧ i%8 = k.val ∧ ws[i]? = some (cell ws r k) := by
  intro i
  have lt : i < 128 := by dsimp only [i]; omega
  have pos : i < ws.length := lt.trans_eq ok.symm
  refine ⟨lt,by dsimp only [i];omega,by dsimp only [i];omega,?_⟩
  simp only [cell,atWord,i,List.getElem?_eq_getElem pos,Option.getD_some]

private theorem inner (a b : Words) (r : Fin 16) (ks : List (Fin 8)) (start : Bool) :
    ks.foldl (fun prev k => prev && cell a r k == cell b r k) start = true ↔
    start = true ∧ ∀ k ∈ ks, cell a r k = cell b r k := by
  induction ks generalizing start with
  | nil => simp
  | cons k ks ih => simp only [List.foldl_cons,ih,Bool.and_eq_true,beq_iff_eq,
      List.forall_mem_cons,and_assoc]

private theorem outer (a b : Words) (rs : List (Fin 16)) (start : Bool) :
    rs.foldl (fun eq r =>
      (List.finRange 8).foldl (fun prev k => prev && cell a r k == cell b r k) eq)
      start = true ↔ start = true ∧ ∀ r ∈ rs, ∀ k, cell a r k = cell b r k := by
  induction rs generalizing start with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons,ih,inner,List.forall_mem_cons,List.mem_finRange,
      forall_const,and_assoc]

theorem compare_exact {a b : Words} (la : a.length = 128) (lb : b.length = 128) :
    compare a b = (a == b) := by
  rw [Bool.eq_iff_iff,compare,outer,beq_iff_eq]
  constructor
  · rintro ⟨_,rows⟩
    apply List.ext_getElem?
    intro i
    by_cases pos : i < 128
    · let r : Fin 16 := ⟨i/8,by omega⟩
      let k : Fin 8 := ⟨i%8,by omega⟩
      have ix : r.val*8+k.val = i := by dsimp [r,k];omega
      obtain ⟨_,_,_,u⟩ := cell_read a la r k
      obtain ⟨_,_,_,v⟩ := cell_read b lb r k
      rw [ix] at u v
      rw [u,v,rows r (List.mem_finRange r) k]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  · rintro rfl
    exact ⟨rfl,fun _ _ _ => rfl⟩

theorem comparison {A B : Type} {v : Delegation.Complete.Values A B}
    {t : Cache} {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    (part : Partition t (Delegation.Complete.model v) sl us bs) (enc : Bool) :
    (∀ x ∈ us, compare (sl.h.take 128) (setupSlice 2 enc x.events) = true) ∧
    (∀ y ∈ bs, compare Delegation.releaseSetup (setupSlice 0 enc y.events) = true) := by
  have size : (sl.h.take 128).length = 128 := by
    rw [List.length_take,part.matched.headlen]; rfl
  have bsLen := Delegation.setup_source.2.2.1
  obtain ⟨u,b⟩ := for_each part enc
  constructor
  · intro x hx
    rw [u x hx,compare_exact size size,beq_self_eq_true]
  · intro y hy
    rw [b y hy,compare_exact bsLen bsLen,beq_self_eq_true]

#print axioms cell_read
#print axioms compare_exact
#print axioms comparison
end V33.Pinned.Anchors
