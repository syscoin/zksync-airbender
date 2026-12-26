import NativeBlakeRounds
import NativeBlakeFinal
import NativeBlakeBudget

/-! SYSCOIN. Cut the CPS implementation at each layer, preserving the
rounds, regular evaluations, extra evaluations, claims and guards. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Words Event Walk Plan)
open NC4.Sidecar.Setup (Cache)
open Gkr (Layer Segment EndRounds Output Checks Config)
variable {A : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes} {g : Checks}
    {z : Level} {zs : List Level} {s : Layer} {k : Segment → Plan A}

structure View where
  level : Level
  start : Layer
  result : EndRounds
  regular : Words
  extra : Words
  body : List Event

def View.next (x : View) (h : Hashes) :=
  if x.level.reducing then reduceLayer h x.result x.regular
  else mainLayer h x.level.config x.result (x.regular ++ x.extra)

def View.events (x : View) :=
  x.body ++ (x.regular.map Event.explicit ++ x.extra.map Event.explicit)

structure Valid (t : Cache) (h : Hashes) (g : Checks) (x : View) : Prop where
  point : x.start.point.length = x.level.degree
  inputs : x.start.claims.length = x.level.config.inputs
  rounds : Walk t (Gkr.rounds h x.start.point x.start.seed x.start.request Plan.done) x.body x.result
  regular : x.regular.length = x.level.config.regular * 6
  canonicalRegular : x.regular.all canonical = true
  extra : x.extra.length = x.level.config.extra * 6
  canonicalExtra : x.extra.all canonical = true
  checked : (if x.level.reducing then
    reducedCheck x.level.config.idx x.start.base x.result.req x.regular
    else g.finalStep x.level.config.idx x.start x.result x.regular) = true
  cached : (x.level.reducing || g.cached x.level.config.idx (x.next h)) = true

theorem visit_step (w : Walk t (stage h g z s k) es out) :
    ∃ x tail, x.level = z ∧ x.start = s ∧ es = x.events ++ tail ∧ Valid t h g x ∧
      Walk t (k ⟨x.next h,x.result.calls⟩) tail out := by
  obtain ⟨shape,w1⟩ := splitGuard w
  simp only [Bool.and_eq_true,beq_iff_eq] at shape
  obtain ⟨body,_,m,rfl,rd,w2⟩ := cut_rounds w1
  obtain ⟨ws,_,n,canon,rfl,w3⟩ := fields_iff.mp w2
  obtain ⟨checked,w4⟩ := splitGuard w3
  obtain ⟨ys,tail,ny,cy,rfl,w5⟩ := fields_iff.mp w4
  obtain ⟨cached,last⟩ := splitGuard w5
  exact ⟨⟨z,s,m,ws,ys,body⟩,tail,rfl,rfl,by simp only [View.events,List.append_assoc],
    ⟨shape.1,shape.2,rd,n,canon,ny,cy,checked,cached⟩,last⟩

inductive Sequence (t : Cache) (h : Hashes) (g : Checks) : List Level → Layer → List View → Segment → Prop
  | nil (s : Layer) : Sequence t h g [] s [] ⟨s,[]⟩
  | cons {x : View} {zs : List Level} {xs : List View} {m : Segment}
      (head : Valid t h g x) (rest : Sequence t h g zs (x.next h) xs m) :
      Sequence t h g (x.level::zs) x.start (x::xs) ⟨m.layer,x.result.calls ++ m.calls⟩

theorem visit (w : Walk t (stages h g zs s k) es out) :
    ∃ xs m tail, Sequence t h g zs s xs m ∧ es = xs.flatMap View.events ++ tail ∧
      Walk t (k m) tail out := by
  induction zs generalizing s es k with
  | nil => exact ⟨[],_,_,.nil s,rfl,w⟩
  | cons z zs ih =>
    rw [stages] at w
    obtain ⟨x,_,rfl,rfl,rfl,head,body⟩ := visit_step w
    obtain ⟨xs,m,tail,proof,rfl,last⟩ := ih body
    exact ⟨x::xs,_,tail,.cons head proof,by rw [List.flatMap_cons,List.append_assoc],last⟩

theorem Sequence.shape {xs : List View} {m : Segment} (sc : Sequence t h g zs s xs m) :
    xs.map View.level = zs ∧ m.calls = xs.flatMap (fun x => x.result.calls) ∧
    ∀ x ∈ xs, Valid t h g x := by
  induction sc with
  | nil => exact ⟨rfl,rfl,by simp⟩
  | cons head _ ih =>
    refine ⟨by rw [List.map_cons,ih.1],by simp only [List.flatMap_cons,ih.2.1],?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact head
    · exact ih.2.2 _ later

#print axioms visit_step
#print axioms visit
#print axioms Sequence.shape
end RetainedEpilogue.Unified.Delegation.Gate
