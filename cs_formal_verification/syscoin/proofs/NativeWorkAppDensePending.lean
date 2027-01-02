import NativeWorkAppDenseSavedWidth

/-!
Follow actual sibling reads back to a projection from the prior
journal. Unlike a proof for a supplied full tree, no commitment
precondition is imposed. A read is justified locally at its recorded
message. A sibling used later on a different path may be deferred.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePending
open NC4.Sidecar (Words)
open DenseWhir (Round Stack digest path authenticate)
open DensePaths (Saved Compression sibling above Uses defer reuse recurse)
open DenseLabels (Source label matchesLog)
open DenseSavedWidth (Well)
attribute [local irreducible] DenseWhir.digest DenseLabels.label
def Demand (f : Source) (depth i l : Nat) : Saved → Prop
  | [] => True
  | (k,v)::xs => l ≤ k → k < depth → i/2^k % 2 = 1 →
      v = DenseLabels.label f k (i/2^k - 1) ∧ Demand f depth i (k+1) xs

variable {f : Source} {depth i j l n : Nat} {xs : Saved} {multi : Bool}
  {s t : Stack} {v w cap : Words} {next : Option Nat}

private theorem transfer (eq : i/2^l = j/2^l) (ok : Demand f depth j l xs) :
    Demand f depth i l xs := by
  induction xs generalizing l with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨k,d⟩ := x
    intro lo hi right
    have same := above eq lo
    rw [same] at right ⊢
    obtain ⟨a,b⟩ := ok lo hi right
    exact ⟨a,ih (above same (Nat.le_succ _)) b⟩

private theorem previous (no : ¬ (i/2^l % 2 = 1 ∧ xs.head?.map Prod.fst = some l))
    (ok : Demand f depth i (l+1) xs) : Demand f depth i l xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨k,d⟩ := x
    intro lo hi right
    have ne : k ≠ l := fun h => no ⟨h ▸ right,congrArg some h⟩
    exact ok (by omega) hi right

private theorem read_back (h : DensePaths.read multi l (i/2^l) s = some (w,t))
    (eq : w = DenseLabels.label f l (sibling (i/2^l)))
    (after : multi = true → Demand f depth i (l+1) t.saved)
    (enabled : multi = true) : Demand f depth i l s.saved := by
  unfold DensePaths.read at h
  split at h
  · rename_i pop
    simp only [reuse,Bool.and_eq_true,beq_iff_eq] at pop
    split at h
    · rename_i k d tail shape
      cases Option.some.inj h
      rw [shape] at pop
      have level : k = l := Option.some.inj pop.2
      subst k
      rw [shape]
      intro _ _ right
      rw [sibling,ite_eq_right (by omega)] at eq
      exact ⟨eq,after enabled⟩
    · contradiction
  · rename_i pop
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,eq⟩ := h
    cases eq
    refine previous ?_ (after enabled)
    rintro ⟨side,top⟩
    exact pop (by simp [reuse,side,enabled,top])

private theorem pushed (future : defer multi next l (i/2^l) = true)
    (level : l < depth)
    (post : ∀ j, next = some j → multi = true → Demand f depth j 0 ((l,v)::xs)) :
    v = DenseLabels.label f l (i/2^l) ∧ Demand f depth i l xs := by
  simp only [defer,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.map_eq_some_iff] at future
  obtain ⟨⟨even,on⟩,j,key,step⟩ := future
  have high : i/2^(l+1) = j/2^(l+1) := by
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    omega
  obtain ⟨h,tail⟩ := post j key on (Nat.zero_le l) level (by omega)
  rw [step,Nat.add_sub_cancel] at h
  exact ⟨h,previous (fun eq => by have := eq.1; omega) (transfer high tail)⟩

def message (c : Compression) := DensePaths.pair c.index c.current c.other

theorem back (bound : depth = f.depth) (height : l+n = depth)
    (len : v.length = 8)
    (well : Well s)
    (ok : path f.cap multi next n l (i/2^l) v s = some t)
    (post : ∀ j, next = some j → multi = true → Demand f depth j 0 t.saved)
    (clear : ∀ c, Uses multi next n l (i/2^l) v s c → matchesLog f (message c)) :
    v = DenseLabels.label f l (i/2^l) ∧ (multi = true → Demand f depth i l s.saved) := by
  induction n generalizing l s v with
  | zero =>
    rw [path] at ok
    split at ok <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    rw [Nat.add_zero] at height
    subst depth
    refine ⟨test.2.symm.trans (by rw [height,DenseLabels.top]),?_⟩
    intro _
    cases s.saved with
    | nil => trivial
    | cons x xs =>
      obtain ⟨_,_⟩ := x
      intro lo hi
      omega
  | succ n ih =>
    rw [recurse] at ok
    split at ok
    · rename_i save
      cases ok
      have result := pushed (f := f) save (by omega : l < depth) post
      exact ⟨result.1,fun _ => result.2⟩
    · rename_i no
      have pass := Bool.eq_false_iff.mpr no
      obtain ⟨⟨w,u⟩,rs,nextStep⟩ := Option.bind_eq_some_iff.mp ok
      let parent := digest (DensePaths.pair (i/2^l) v w)
      have up : i/2^l/2 = i/2^(l+1) := by rw [pow_succ,Nat.div_div_eq_div_mul]
      have step : path f.cap multi next n (l+1) (i/2^l/2) parent u = some t := nextStep
      have safe (c : Compression) (used : Uses multi next n (l+1) (i/2^l/2) parent u c) :
          matchesLog f (message c) := clear c ⟨pass,w,u,rs,.inr used⟩
      rw [up] at step safe
      obtain ⟨width,good⟩ := DenseSavedWidth.word rs well
      obtain ⟨eq,tail⟩ := ih (v := parent) (by omega)
        (by simp only [parent,digest,List.length_ofFn]) good step safe
      rw [← up] at eq
      obtain ⟨a,b⟩ := DenseLabels.children (a := f) (by omega) len eq
        (clear _ ⟨pass,w,u,rs,.inl rfl⟩) width
      exact ⟨a,read_back rs b tail⟩

#print axioms back

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePending
