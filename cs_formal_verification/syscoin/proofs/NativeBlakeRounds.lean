import NativeBlakeGkr

/-! SYSCOIN. Separate the generated sumcheck continuation, retaining the
whole read plan. Inferred limbs depend on the current request. The
zero-weight branch must keep all 24 explicit words. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Words Event Plan Walk)
open NC4.Sidecar.Setup (Cache)
open Gkr (Request EndRounds)
variable {A : Type} {t : Cache} {es : List Event} {out : A}
    {h : Hashes} {q : Request} {pt : List Ext.Elem} {seed : Seed}

theorem take_coeff {k : Words → Plan A} (w : Walk t (Gkr.coefficients q k) es out) :
    ∃ f tail ws, es = f ++ tail ∧ Walk t (k ws) tail out ∧
      ∀ {B : Type} (next : Words → Plan B) {suffix : List Event} {z : B},
        Walk t (next ws) suffix z → Walk t (Gkr.coefficients q next) (f ++ suffix) z := by
  unfold Gkr.coefficients at w
  cases d : Gkr.normalize q with
  | none =>
    rw [d] at w
    obtain ⟨ws,_,len,ok,rfl,after⟩ := fields_iff.mp w
    refine ⟨_,_,ws,rfl,after,?_⟩
    intro B next suffix z last
    rw [Gkr.coefficients,d]
    exact fields_iff.mpr ⟨ws,suffix,len,ok,rfl,last⟩
  | some p =>
    rw [d] at w
    obtain ⟨ws,_,len,ok,rfl,after⟩ := fields_iff.mp w
    cases after with
    | inferred tail =>
      refine ⟨ws.map Event.explicit ++ [.inferred (Gkr.inferTail p ws)],_,_,
        by rw [List.append_assoc];rfl,tail,?_⟩
      intro B next suffix z last
      rw [Gkr.coefficients,d,List.append_assoc]
      exact fields_iff.mpr ⟨ws,_,len,ok,rfl,.inferred last⟩

theorem take_rounds {k : EndRounds → Plan A} (w : Walk t (Gkr.rounds h pt seed q k) es out) :
    ∃ f tail m, es = f ++ tail ∧ Walk t (k m) tail out ∧
      ∀ {B : Type} (next : EndRounds → Plan B) {suffix : List Event} {z : B},
        Walk t (next m) suffix z → Walk t (Gkr.rounds h pt seed q next) (f ++ suffix) z := by
  induction pt generalizing seed q k es with
  | nil => exact ⟨[],_,⟨seed,q,[],[]⟩,rfl,w,by intro B next suffix z last;exact last⟩
  | cons p ps ih =>
    rw [Gkr.rounds] at w
    obtain ⟨f,_,ws,rfl,w1,rd⟩ := take_coeff w
    obtain ⟨ok,w2⟩ := splitGuard w1
    obtain ⟨g,_,m,rfl,after,body⟩ := ih w2
    refine ⟨f++g,_,{m with point := (Gkr.step h seed p ws).2.1::m.point,calls := q::m.calls},
      (List.append_assoc ..).symm,after,?_⟩
    intro B next suffix z last
    rw [List.append_assoc,Gkr.rounds]
    apply rd
    simp only [requireOK,ok,↓reduceIte]
    exact body _ last

theorem cut_rounds {k : EndRounds → Plan A} (w : Walk t (Gkr.rounds h pt seed q k) es out) :
    ∃ f tail m, es = f ++ tail ∧ Walk t (Gkr.rounds h pt seed q Plan.done) f m ∧
      Walk t (k m) tail out := by
  obtain ⟨f,tail,m,rfl,after,body⟩ := take_rounds w
  have yes := body Plan.done (.done _)
  rw [List.append_nil] at yes
  exact ⟨f,tail,m,rfl,yes,after⟩

#print axioms take_coeff
#print axioms take_rounds
#print axioms cut_rounds
end RetainedEpilogue.Unified.Delegation.Gate
