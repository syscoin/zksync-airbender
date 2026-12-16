import Sampler

/-! SYSCOIN. Exact raw-u32 multiplicities supplement Sampler's uniform
worst-case bound. Every list here is finite and duplicate-free. The
enumeration makes no assertion about which hash outputs are realizable. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NativeSampler.Residue

def cutoff := limit - 2*p
def small (x : Nat) := decide (x < cutoff)

def choices (y : Nat) : List Nat :=
  if y < p then if small y then [y,y+p,y+2*p] else [y,y+p] else []

theorem split_count : cutoff = 268435454 ∧ p - cutoff = 1744830467 ∧
    3*cutoff + 2*(p-cutoff) = limit := by decide +kernel

theorem choices_iff {x y : Nat} : x ∈ choices y ↔ x < limit ∧ reduce x = y := by
  constructor
  · intro mem
    have top : x < limit := by
      unfold choices small cutoff p limit at mem
      split at mem <;> try split at mem
      all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at *
      all_goals unfold limit; omega
    refine ⟨top,?_⟩
    rw [(reduction x top).1]
    unfold choices small cutoff p limit at mem
    unfold p
    split at mem <;> try split at mem
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    all_goals omega
  · rintro ⟨h,rfl⟩
    obtain ⟨_,v,b⟩ := reduction x h
    rw [choices,ite_eq_left v]
    simp only [small,decide_eq_true_eq]
    split
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using b
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      unfold cutoff at *
      unfold p limit at *
      omega

theorem choices_nodup (y : Nat) : (choices y).Nodup := by
  unfold choices
  split <;> try split
  all_goals simp [p]

theorem choices_count {y : Nat} (hy : y < p) :
    (choices y).length = if small y then 3 else 2 := by
  rw [choices,ite_eq_left hy]
  split <;> rfl

def lifts : List Nat → List (List Nat)
  | [] => [[]]
  | y::ys => (choices y).flatMap fun x => (lifts ys).map (x :: ·)

theorem all_lifts {xs ys : List Nat} :
    xs ∈ lifts ys ↔ (∀ x ∈ xs, x < limit) ∧ xs.map reduce = ys := by
  induction ys generalizing xs with
  | nil => simp [lifts]; intro eq; subst xs; simp
  | cons y ys ih =>
    cases xs with
    | nil => simp [lifts]
    | cons x xs =>
      simp only [lifts,List.mem_flatMap,List.mem_map,List.cons.injEq,choices_iff,
        List.map_cons,List.forall_mem_cons]
      constructor
      · rintro ⟨a,⟨hx,hy⟩,b,mem,rfl,rfl⟩
        exact ⟨⟨hx,(ih.mp mem).1⟩,hy,(ih.mp mem).2⟩
      · rintro ⟨⟨hx,rest⟩,hy,map⟩
        exact ⟨x,⟨hx,hy⟩,xs,ih.mpr ⟨rest,map⟩,rfl,rfl⟩

theorem distinct (ys : List Nat) : (lifts ys).Nodup := by
  induction ys with
  | nil => simp [lifts]
  | cons y ys ih =>
    rw [lifts,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) ih
    · refine List.Pairwise.imp ?_ (choices_nodup y)
      intro a b ne v hv w hw
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      exact fun eq => ne (List.cons.inj eq).1

theorem exact_count (ys : List Nat) (h : ∀ y ∈ ys, y < p) :
    (lifts ys).length = 3 ^ ys.countP small * 2 ^ ys.countP (fun y => !small y) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [lifts,List.length_flatMap]
    simp only [List.length_map,List.map_const',List.sum_replicate_nat,choices_count
      (h _ (List.mem_cons_self ..)),ih (fun z mem => h z (List.mem_cons_of_mem _ mem))]
    rw [List.countP_cons,List.countP_cons]
    cases small y <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
      Nat.add_zero,Nat.pow_succ] <;> ac_rfl

theorem tight :
    (lifts (List.replicate 6 0)).length = 729 ∧
    (lifts (List.replicate 6 cutoff)).length = 64 := by
  rw [exact_count _ (by simp [p]),exact_count _ (by simp [cutoff,p,limit])]
  decide +kernel

#print axioms split_count
#print axioms choices_iff
#print axioms choices_count
#print axioms distinct
#print axioms all_lifts
#print axioms exact_count
#print axioms tight
end NativeSampler.Residue
