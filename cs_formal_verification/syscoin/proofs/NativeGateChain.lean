import NativeGateBoundary

/-! SYSCOIN. Every projected GKR computation returning normally carries
the four checked stages in order. The split includes every actual event,
and the final point and cache entries are those passed to WHIR. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace RetainedEpilogue.Unified.Gkr.Generated
open NC4.Sidecar (Words Plan Walk Event stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext

inductive Chain (t : Cache) (h : Hashes) (q : Context) :
    List Config → Layer → List Event → Segment → Prop where
  | empty (s : Layer) : Chain t h q [] s [] ⟨s,[]⟩
  | step {c : Config} {s : Layer} {front : List Event} {m : EndRounds} {xs ys : Words}
      {post : Layer} {cs : List Config} {tail : List Event} {last : Segment}
      (gate : Checked t h q c s front m xs ys post)
      (next : Chain t h q cs post tail last) :
      Chain t h q (c::cs) s (front ++ ((xs ++ ys).map Event.explicit ++ tail))
        ⟨last.layer,m.calls ++ last.calls⟩

variable {A : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes}
  {q : Context} {s : Layer} {cs : List Config} {last : Segment}

theorem ordered {k : Segment → Plan A} (mem : ∀ c ∈ cs, c ∈ stages)
    (w : Walk t (mainLayers h q.gates cs s k) es out) :
    ∃ head tail finalState, es = head ++ tail ∧
      Chain t h q cs s head finalState ∧ Walk t (k finalState) tail out := by
  induction cs generalizing es k s with
  | nil => exact ⟨[],es,_,rfl,.empty s,w⟩
  | cons c cs ih =>
    rw [mainLayers] at w
    obtain ⟨front,m,xs,ys,post,_,rfl,gate,w1⟩ := checked_stage
      (mem c List.mem_cons_self) w
    obtain ⟨more,tail,y,rfl,next,w2⟩ := ih (fun x hx => mem x (List.mem_cons_of_mem _ hx)) w1
    exact ⟨_,tail,_,by simp only [List.append_assoc],.step gate next,w2⟩

def CacheFacts (q : Context) (s : Layer) :=
  (∀ c ∈ relations.l0, ∃ x, s.claims[c.target]? = some x ∧
    equal (Lookup.expected c.columns q.alpha s.claims) x = true) ∧
  (∀ c ∈ relations.perm, ∃ x, s.claims[c.target]? = some x ∧
    equal (Permutation.expected q.external s.claims c) x = true) ∧
  virtuals s = true

theorem final_cache (seq : Chain t h q stages s es last) :
    last.layer.claims.length = 126 ∧ last.layer.point.length = 24 ∧ CacheFacts q last.layer := by
  unfold stages at seq
  cases seq with
  | step _ p2 =>
    cases p2 with
    | step _ p1 =>
      cases p1 with
      | step _ p0 =>
        cases p0 with
        | @step _ _ _ _ _ _ post _ _ _ gate done =>
          cases done
          have len : post.claims.length = 126 := by
            rw [gate.next]
            simp only [finishStage,List.length_map]
            rfl
          obtain ⟨h0,p⟩ := Bool.and_eq_true_iff.mp gate.cache
          obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h0
          have left := cache_bounds.2.1
          have right := cache_bounds.2.2
          rw [←len] at left right
          exact ⟨len,by change post.point.length = 24; rw [gate.next]; exact gate.dim,
            Lookup.satisfied left l,Permutation.satisfied right r,p⟩


theorem reduction_bind {B : Type} (i n : Nat) (k : Segment → Plan A) (l : A → Plan B) :
    bind (layer h i n s k) l = layer h i n s (fun seg => bind (k seg) l) := by
  unfold layer
  simp only [guard_bind,rounds_bind,read_bind]

theorem reductions_bind {B : Type} (pairs : List (Nat × Nat)) (k : Segment → Plan A) (l : A → Plan B) :
    bind (Gkr.layers h pairs s k) l = Gkr.layers h pairs s (fun seg => bind (k seg) l) := by
  induction pairs generalizing s k with
  | nil => rfl
  | cons p ps ih =>
    cases p
    rw [Gkr.layers,Gkr.layers,reduction_bind]
    congr 1
    funext val
    exact ih (s:=val.layer) _

theorem split_reductions {d : Seed} {evals : Words} {k : Segment → Plan A}
    (w : Walk t (compression h d evals k) es out) :
    ∃ a before tail, es = before ++ tail ∧
      Walk t (compression h d evals Plan.done) before a ∧ Walk t (k a) tail out := by
  have eq : bind (compression h d evals Plan.done) k = compression h d evals k := by
    rw [compression,reductions_bind]; rfl
  rw [←eq] at w
  exact splitBind w

structure MainResult (t : Cache) (h : Hashes) (q : Context) (d : Seed) (evals : Words)
    (es : List Event) (o : Output) : Prop where
  chain : ∃ before portion after first finalState,
    es = before ++ (portion ++ after) ∧
    Walk t (compression h d evals Plan.done) before first ∧
    Chain t h q stages first.layer portion finalState ∧
    Walk t (closeGkr h evals first finalState Plan.done) after o ∧
    o.claims = finalState.layer.claims ∧ o.point = finalState.layer.point ∧
    o.calls = first.calls ++ finalState.calls ∧
    CacheFacts q finalState.layer ∧ (stream true before).length = 8880 ∧
    (stream true after).length = 2

theorem main_result {d : Seed} {evals : Words} {o : Output}
    (w : Walk t (gkr h q.gates d evals Plan.done) es o) : MainResult t h q d evals es o := by
  obtain ⟨a,f,_,rfl,comp,w1⟩ := split_reductions w
  have fl : (stream true f).length = 8880 := by
    obtain ⟨_,_,_,rfl,_,fl,_,_,_,done⟩ := compression_width comp
    cases done
    rw [List.append_nil]
    exact fl
  obtain ⟨front,_,last,rfl,seq,w2⟩ := ordered (fun _ mem => mem) w1
  have close := w2
  obtain ⟨ns,_,len,rfl,w3⟩ := splitRead w2
  obtain ⟨_,w4⟩ := splitGuard w3
  obtain ⟨_,w5⟩ := splitGuard w4
  cases w5
  exact ⟨f,front,ns.map Event.explicit ++ [],a,last,rfl,comp,seq,close,rfl,rfl,rfl,(final_cache seq).2.2,
    fl,by rw [List.append_nil,Counted.explicit_stream,len]⟩

#print axioms ordered
#print axioms final_cache
#print axioms split_reductions
#print axioms main_result
end RetainedEpilogue.Unified.Gkr.Generated
