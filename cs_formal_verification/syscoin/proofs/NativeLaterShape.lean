import NativeLaterMeasure
import NativeWhirRound

/-! SYSCOIN. Derive the debug-asserted final dimensions from the reads.
The initial point and evaluated columns are the output of the actual
four main layers, rather than independent length assumptions. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace RetainedEpilogue.Unified
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext

namespace Gkr
theorem output_dims {t : Cache} {es : List Event} {h : Hashes} {g : Checks} {seed : Seed}
    {evals : Words} {o : Output} (w : Walk t (gkr h g seed evals Plan.done) es o) :
    o.point.length = 24 ∧ o.claims.length = 126 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,w1⟩ := compression_width w
  simp only [stages,mainLayers] at w1
  obtain ⟨_,_,_,_,_,_,_,_,w2⟩ := stage_width w1
  obtain ⟨_,_,_,_,_,_,_,_,w3⟩ := stage_width w2
  obtain ⟨_,_,_,_,_,_,_,_,w4⟩ := stage_width w3
  obtain ⟨guard,w5⟩ := splitGuard w4
  rw [Bool.and_eq_true,beq_iff_eq] at guard
  obtain ⟨_,_,m,_,_,len,_,_,_,w6⟩ := rounds_width w5
  obtain ⟨_,_,_,_,_,w7⟩ := fields_iff.mp w6
  obtain ⟨_,w8⟩ := splitGuard w7
  obtain ⟨_,_,_,_,_,w9⟩ := fields_iff.mp w8
  obtain ⟨_,w10⟩ := splitGuard w9
  obtain ⟨_,_,_,_,w11⟩ := splitRead w10
  obtain ⟨_,w12⟩ := splitGuard w11
  obtain ⟨_,last⟩ := splitGuard w12
  cases last
  exact ⟨len.trans guard.1,by simp only [finishStage,List.length_map];rfl⟩
#print axioms output_dims
end Gkr

namespace Whir.Later
variable {t : Cache} {p : Phase} {s v : State} {es : List Event}

def Advanced (a b : Accumulator) (n stages queries : Nat) :=
  b.remaining.length = a.remaining.length - n ∧
  b.ood.length = a.ood.length + stages ∧ b.base.length = a.base.length + queries

theorem advanced_folds {n : Nat} {x : State × List Elem}
    (w : Walk t (folds p n s) es x) : Advanced s.acc x.1.acc n 0 0 := by
  induction n generalizing s es x with
  | zero => rw [folds] at w; cases w; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [folds] at w
    obtain ⟨_,_,_,_,wa,wb⟩ := splitBind w
    obtain ⟨b,_,_,_,wc,wd⟩ := splitBind wb
    cases wd
    obtain ⟨xs,nonce,_,_,_,_,_,rfl,_⟩ := step_accept wa
    have h := ih wc
    simp only [Advanced,update,advance,List.length_drop,List.length_map] at h ⊢
    exact ⟨by omega,h.2⟩

theorem advanced_batch (a : State) (xs : List Elem) : Advanced a.acc (batch a xs).acc 0 0 0 := by
  simp [Advanced,batch,basePair]

theorem advanced_internal (ok : p.room) (w : Walk t (internal p s) es v) :
    Advanced s.acc v.acc 4 1 p.n := by
  obtain ⟨f,_,_,_,w0,w1⟩ := splitBind w
  obtain ⟨_,_,_,_,_,w2⟩ := splitBind w1
  obtain ⟨xs,_,_,_,w3,w4⟩ := splitBind w2
  cases w4
  have fs := advanced_folds w0
  have bs := advanced_batch f.1 f.2
  have len := (samples_shape ok w3).2.2.1
  simp only [Advanced,next,List.length_append,List.length_map,List.length_cons,List.length_nil] at fs bs ⊢
  exact ⟨by omega,by omega,by omega⟩

theorem advanced_rounds {ps : List Phase} (ok : ps.all Phase.room)
    (w : Walk t (rounds ps s) es v) :
    Advanced s.acc v.acc (4*ps.length) ps.length (ps.map Phase.n).sum := by
  induction ps generalizing s es with
  | nil => rw [rounds] at w; cases w; simp [Advanced]
  | cons p ps ih =>
    rw [rounds] at w
    obtain ⟨_,_,_,_,wa,wb⟩ := splitBind w
    obtain ⟨ok0,ok1⟩ := Bool.and_eq_true_iff.mp (show p.room && ps.all Phase.room = true by exact ok)
    have a := advanced_internal ok0 wa
    have b := ih ok1 wb
    simp only [Advanced,List.length_cons,List.map_cons,List.sum_cons] at a b ⊢
    exact ⟨by omega,by omega,by omega⟩

structure Closing (t : Cache) (s : Scheme) (point : List Elem) (r : Result)
    (es : List Event) (a : State) (alphas mono : List Elem) (qs : Seed) (xs : List Opened) : Prop where
  sequence : ∃ v f e0 e1 e2 e3, es = e0 ++ (e1 ++ (e2 ++ e3)) ∧
    Walk t (rounds s.inner (init s point r)) e0 v ∧
    Walk t (folds s.last 4 v) e1 (f,alphas) ∧ a = batch f alphas ∧
    Walk t (coeffs s a) e2 (mono,qs) ∧ Walk t (samples s.last a.cap qs) e3 xs
  coordinates : a.acc.remaining.length = s.monomials.log2
  entries : a.acc.ood.length + a.acc.base.length = s.maxEntries
  scalarEntries : a.acc.ood.length = 5
  finalCoefficients : mono.length = s.monomials
  folds : alphas.length = 4
  queries : xs.map Opened.query = ordered s.last qs
  count : xs.length = s.last.n
  leaves : ∀ x ∈ xs, x.data.length = 96 ∧ x.data.all canonical = true
  agreement : agree s.last mono alphas xs = true
  finalConstraint : equal (expected a.acc mono) a.claim = true

theorem closing {scheme : Scheme} {point : List Elem} {r : Result}
    (hp : point.length = scheme.coordinates) (hr : r.baseEntries.length = scheme.initialQueries)
    (w : Walk t (verify scheme point r) es ()) :
    ∃ a alphas mono qs xs, Closing t scheme point r es a alphas mono qs xs := by
  obtain ⟨guard,w0⟩ := splitGuard w
  obtain ⟨count,sizes,_,dims,entries⟩ := of_decide_eq_true guard
  simp only [Scheme.phases,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true] at sizes
  obtain ⟨v,u,_,rfl,w1,w2⟩ := splitBind w0
  obtain ⟨⟨f,alphas⟩,⟨mono,qs⟩,xs,e1,e2,e3,rfl,w3,w4,w5,ag,term⟩ := final_checks w2
  obtain ⟨_,idx,len,leaves⟩ := samples_shape sizes.2 w5
  obtain ⟨_,_,n,_⟩ := folds_width w3
  have shape0 := advanced_rounds sizes.1 w1
  have shape1 := advanced_folds w3
  have shape2 := advanced_batch f alphas
  simp only [Advanced,init,List.length_drop,List.length_cons,List.length_nil,List.length_map] at shape0 shape1 shape2
  refine ⟨batch f alphas,alphas,mono,qs,xs,⟨v,f,u,e1,e2,e3,rfl,w1,w3,rfl,w4,w5⟩,
    ?_,?_,?_,(coeffs_shape w4).2,n,idx,len,leaves,ag,term⟩ <;> omega

#print axioms advanced_rounds
#print axioms closing
end Whir.Later
end RetainedEpilogue.Unified
