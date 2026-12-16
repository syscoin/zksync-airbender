import NativeWhirBound

/-! SYSCOIN. The terminal GKR layer supplies every base claim and point
read by initial WHIR. Every scheduled raw query and unfolded leaf pair is
within its associated sequence. These facts are derived from a successful
walk, rather than assumed by the continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext
variable {A B : Type} {h : Hashes} {g : Gkr.Checks} {t : Cache} {es : List Event}
  {o : Gkr.Output} {a : Gkr.Layer} {c : Gkr.Config} {cs : List Gkr.Config}
  {k : Gkr.Segment → Plan A} {out : A}

theorem stage_output (w : Walk t (Gkr.stage h g c a k) es out) :
    ∃ m tail, m.layer.point.length = 24 ∧ m.layer.claims.length = (Gkr.placement c.idx).length ∧
      Walk t (k m) tail out := by
  obtain ⟨gate,w0⟩ := splitGuard w
  rw [Bool.and_eq_true,beq_iff_eq] at gate
  obtain ⟨_,_,m,_,_,pt,_,_,_,w1⟩ := Gkr.rounds_width w0
  obtain ⟨xs,_,_,_,_,w2⟩ := fields_iff.mp w1
  obtain ⟨_,w3⟩ := splitGuard w2
  obtain ⟨ys,tail,_,_,_,w4⟩ := fields_iff.mp w3
  obtain ⟨_,next⟩ := splitGuard w4
  exact ⟨⟨Gkr.finishStage h c m (xs++ys),m.calls⟩,tail,pt.trans gate.1,List.length_map _,next⟩

theorem final_output (w : Walk t (Gkr.mainLayers h g (cs ++ [c]) a k) es out) :
    ∃ m tail, m.layer.point.length = 24 ∧ m.layer.claims.length = (Gkr.placement c.idx).length ∧
      Walk t (k m) tail out := by
  induction cs generalizing a k es with
  | nil =>
    rw [List.nil_append,Gkr.mainLayers] at w
    obtain ⟨m,tail,pt,cols,after⟩ := stage_output w
    exact ⟨⟨m.layer,m.calls++[]⟩,tail,pt,cols,after⟩
  | cons c' cs ih =>
    rw [List.cons_append,Gkr.mainLayers] at w
    obtain ⟨m,_,_,_,rest⟩ := stage_output w
    obtain ⟨last,tail,pt,cols,after⟩ := ih rest
    exact ⟨⟨last.layer,m.calls++last.calls⟩,tail,pt,cols,after⟩

theorem gkr_shape {seed : Seed} {evals : Words}
    (w0 : Walk t (Gkr.gkr h g seed evals Plan.done) es o) :
    o.point.length = 24 ∧ o.claims.length = 126 ∧ (o.claims.take cfg.cols).length = 106 := by
  unfold Gkr.gkr at w0
  obtain ⟨_,_,_,_,_,_,_,_,_,w1⟩ := Gkr.compression_width w0
  have eq : Gkr.stages = Gkr.stages.take 3 ++ [⟨0,111,15,77,72⟩] := rfl
  try dsimp only at w1
  rw [eq] at w1
  obtain ⟨m,_,pt,cols,w2⟩ := final_output (cs:=Gkr.stages.take 3) (c:=⟨0,111,15,77,72⟩) w1
  obtain ⟨_,_,_,_,w3⟩ := splitRead w2
  obtain ⟨_,w4⟩ := splitGuard w3
  obtain ⟨_,w5⟩ := splitGuard w4
  cases w5
  change m.layer.point.length = 24 ∧ m.layer.claims.length = 126 ∧
    (m.layer.claims.take cfg.cols).length = 106
  exact ⟨pt,cols,by rw [List.length_take,cols];rfl⟩

theorem output_shape {v : Gkr.Full.Remaining A B} {hdr : Words}
    (w : Walk t (Gkr.Full.reader v hdr) es o) :
    o.point.length = 24 ∧ o.claims.length = 126 ∧ (o.claims.take cfg.cols).length = 106 := by
  rw [Gkr.Full.reader] at w
  obtain ⟨_,_,_,_,_,w0⟩ := start_iff.mp w
  unfold Gkr.Full.compute at w0
  exact gkr_shape w0

theorem power_count (gamma : Elem) (n : Nat) : (powers gamma n).length = n := by
  let next : Nat → StateM Elem Elem := fun _ => do
    let p ← MonadState.get
    MonadState.set (mul p gamma)
    return p
  have aux (xs : List Nat) (a : Elem) : ((xs.mapM next).run' a).length = xs.length := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons]
      exact congrArg Nat.succ (ih (mul a gamma))
  exact (aux (List.range n) one).trans List.length_range

theorem covered (o : Gkr.Output) (x : Input) :
    let s := setupRound o x
    s.gamma.length = 106 ∧ s.weights.length = 201 ∧ s.alphas.length = 1 ∧
    ∀ q ∈ s.queries, q.q < s.weights.length ∧ q.tree < 2^25 ∧ q.raw < 2^25 ∧
      recover q.tree = q.raw := by
  let s := setupRound o x
  have wg : s.weights.length = 201 := by
    change ((powers s.delta (cfg.count+2)).drop 2).length = 201
    rw [List.length_drop,power_count]
    rfl
  refine ⟨power_count _ _,wg,rfl,?_⟩
  intro q mem
  obtain ⟨hq,_,_,raw,tree,rev⟩ := within (queryWords Blake.hashes o x) q mem
  exact ⟨wg.symm ▸ hq,tree,raw,rev⟩

theorem pairs {p : Initial} {i j : Nat} {prev : Option Nat} {s : Paths}
    {x : Triple} (h : Interleave t p i j prev s es x) :
    ∀ col < cfg.cols, 2*col < x.words.length ∧ 2*col+1 < x.words.length := by
  intro col bound
  rw [h.width]
  change col < 106 at bound
  omega

#print axioms output_shape
#print axioms power_count
#print axioms covered
#print axioms pairs
end RetainedEpilogue.Unified.Whir
