import NativeWorkGeometry

/-!
Project each non-application layer onto its charged occurrences, keeping
the order of repeated circuits. Scan initialization windows in that same
order. Each tested trace supplies its own projection and top words.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open NativeChain NativeSampler Positions

namespace Positions

theorem in_recursion {s : Stage} {l : Layer} (later : s ≠ .app) (layout : shape s l)
    {k : Kind} (hk : k ∈ expand l.bins) : recursive k = true := by
  obtain ⟨⟨j,n⟩,bin,copy⟩ := List.mem_flatMap.mp hk
  obtain ⟨pos,rfl⟩ := List.mem_replicate.mp copy
  have family : k ∈ families s := by
    rw [← layout.1]
    exact List.mem_map.mpr ⟨_,bin,rfl⟩
  have only : k ∈ delegates → k = .blake2_with_extended_control := by
    intro h
    exact Classical.byContradiction fun ne => pos ((layout.2 _ _ bin).2 later h ne)
  cases s <;> cases k <;> simp [families,delegates,recursive] at later family only ⊢

variable {m : Nat} (cs : Fin m → Component)

def order : List (Window cs) :=
  (List.ofFn fun i => List.ofFn fun j => (⟨i,j⟩ : Window cs)).flatten

theorem enumerated (x : Window cs) : x ∈ order cs :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨x.1,rfl⟩,List.mem_ofFn.mpr ⟨x.2,rfl⟩⟩

/-- Standalone initialization has eight sets per circuit and at most
eight circuits. Standard Unified uses its smaller high-address range.
The next floor is the previous top word plus one across circuit boundaries. -/
def ceiling : Kind → Nat
  | .unified_reduced_machine => RetainedEpilogue.Unified.topLimit
  | _ => (2^30 / (8 * 2^24)) * 8

variable (top : Window cs → BitVec 32)

def scan (floor : Nat) : List (Window cs) → Bool
  | [] => true
  | x :: xs => decide (floor ≤ (top x).toNat ∧ (top x).toNat < ceiling (cs x.1).kind) &&
      scan ((top x).toNat + 1) xs

theorem scan_spec {xs : List (Window cs)} {floor : Nat} (ok : scan cs top floor xs = true) :
    (∀ x ∈ xs, floor ≤ (top x).toNat ∧ (top x).toNat < 64) ∧
    (∀ x ∈ xs, ∀ y ∈ xs, top x = top y → x = y) := by
  induction xs generalizing floor with
  | nil => simp
  | cons a xs ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rest,unique⟩ := ih ok.2
    have limit : ∀ k, ceiling k ≤ 64 := by intro k; cases k <;> decide +kernel
    have fresh (x) (h : x ∈ xs) : top a ≠ top x := by
      have := (rest x h).1
      intro eq
      rw [eq] at this
      omega
    constructor
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨ok.1.1,ok.1.2.trans_le (limit _)⟩
      · exact ⟨ok.1.1.trans ((Nat.le_succ _).trans (rest x h).1),(rest x h).2⟩
    · intro x hx y hy eq
      rcases List.mem_cons.mp hx with rfl | px <;> rcases List.mem_cons.mp hy with rfl | py
      · rfl
      · exact (fresh _ py eq).elim
      · exact (fresh _ px eq.symm).elim
      · exact unique _ px _ py eq

theorem layer_length {l : Layer} {ls : List Layer} (mem : l ∈ ls) :
    (expand l.bins).length ≤ (components ls).length := by
  induction ls with
  | nil => cases mem
  | cons a ls ih =>
    change _ ≤ (expand a.bins ++ components ls).length
    rw [List.length_append]
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

end Positions

def LayerGeometry (t : Memory.Trace) (l : Layer) : Prop :=
  ∃ (m : Nat) (cs : Fin m → Component) (top : Window cs → BitVec 32),
    List.ofFn (fun i => (cs i).kind) = expand l.bins ∧ Both cs t ∧
      scan cs top 0 (order cs) = true

variable {t : Memory.Trace} {s : Stage} {l : Layer} {ls : List Layer}

theorem layer_geometry (later : s ≠ .app) (layout : shape s l) (mem : l ∈ ls)
    (g : LayerGeometry t l) : RecursiveGeometry t (components ls).length := by
  obtain ⟨m,cs,top,ordered,both,ok⟩ := g
  obtain ⟨bound,unique⟩ := scan_spec cs top ok
  have size := layer_length mem
  rw [← ordered,List.length_ofFn] at size
  refine ⟨m,cs,size,both,fun i => in_recursion later layout ?_,
    fun x => ⟨(top x).toNat,(bound x (enumerated cs x)).2⟩,?_⟩
  · rw [← ordered]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro x y eq
    have same : (top x).toNat = (top y).toNat := congrArg (fun p : Fin 64 => p.val) eq
    exact unique x (enumerated cs x) y (enumerated cs y) (BitVec.eq_of_toNat_eq same)

variable {c : Checks} {out : Receipt} {seen : List Image}

theorem recursive_stage (a : Accepted c s ls out seen) (mem : l ∈ ls.dropLast) :
    ∃ j, j ≠ Stage.app ∧ shape j l := by
  induction a with
  | app => simp at mem
  | @step s ls _ _ _ _ _ _ _ prior layout _ _ _ _ _ _ _ _ _ ih =>
    have ne : ls ≠ [] := by intro eq; subst ls; cases prior
    rw [List.dropLast_cons_of_ne_nil ne] at mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨s.next,by cases s <;> simp [Stage.next],layout⟩
    · exact ih h

/-- The chain runs newest first. Dropping its last layer excludes just
the application, leaving every recursive occurrence eligible. -/
theorem accepted_layer_limit {n : Nat} (a : Accepted c s ls out seen)
    (decoded : NC1.decode out.wire = some (s.state,n)) (mem : l ∈ ls.dropLast)
    (g : LayerGeometry t l) : rows t ≤ recursionRows n := by
  obtain ⟨j,later,layout⟩ := recursive_stage a mem
  rw [a.decoded,Option.some.injEq,Prod.mk.injEq] at decoded
  rw [← decoded.2]
  exact recursive_geometry_limit _ _ (layer_geometry later layout (List.mem_of_mem_dropLast mem) g)

#print axioms Positions.in_recursion
#print axioms Positions.enumerated
#print axioms Positions.scan_spec
#print axioms Positions.layer_length
#print axioms layer_geometry
#print axioms recursive_stage
#print axioms accepted_layer_limit
end Ledger.NativeAdaptiveOracle.WorkStops
end
