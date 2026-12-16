import NativeTowerSpan

/-! SYSCOIN. The first committed evaluation words in each callback
determine the permutation products. Both encodings have the same prefix.
No reader output or uncompressed transcript is supplied as a premise. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower.Replay
open NC4.Sidecar (Word Words Event Walk Plan stream)
open NC4.Sidecar.Setup (Cache)
open Counted
open Statement (Totals Main iterations fixed)
attribute [local irreducible] Ext.mul mul span advance Gkr.rangeProduct

variable {t : Cache} {h : Words} {j : Nat} {s z : Main} {es : List Event}
    {m d : Totals} {n : Word} {p : Initial} {o : Gkr.Output}

def unifiedWords (enc : Bool) (es : List Event) : Words :=
  ((stream enc es).drop 388).take 960

def blakeWords (enc : Bool) (es : List Event) : Words :=
  ((stream enc es).drop 386).take 576

private theorem sliceWords {x : Batch} {tail : List Event} {k len : Nat}
    (enc : Bool) (pre : (x.init.reads ++ x.nonce).length = k)
    (width : x.evals.length = len) (trace : es = x.reads.map Event.explicit ++ tail) :
    ((stream enc es).drop k).take len = x.evals := by
  rw [trace,stream_cat,explicit_stream,Batch.reads,List.append_assoc,
    ← pre,List.drop_left,← width,List.take_left]

theorem unified_input {x : Batch} {tail : List Event} (enc : Bool)
    (valid : x.shape) (trace : es = x.reads.map Event.explicit ++ tail) :
    unifiedWords enc es = x.evals := by
  unfold unifiedWords
  refine sliceWords (x:=x) enc ?_ valid.2.2.1 trace
  simp only [Initial.reads,List.length_append,valid.1.1,valid.1.2.1,valid.1.2.2.1,
    valid.1.2.2.2,valid.2.1]
  rfl

theorem blake_input {x : Batch} {tail : List Event} (enc : Bool)
    (valid : Delegation.Preamble Blake.hashes h x)
    (trace : es = x.reads.map Event.explicit ++ tail) :
    blakeWords enc es = x.evals := by
  unfold blakeWords
  refine sliceWords (x:=x) enc ?_ valid.evaluations trace
  simp only [Initial.reads,List.length_append,valid.tops,List.length_nil,valid.setup,
    valid.memory,valid.witness,valid.nonce]

private theorem unified_outputs {hashes : Hashes} {gates : Gkr.Checks} {seed : Seed} {vs : Words}
    (w : Walk t (Gkr.gkr hashes gates seed vs Plan.done) es o) :
    o.permRead = Gkr.rangeProduct vs 0 ∧ o.permWrite = Gkr.rangeProduct vs 16 ∧
    o.itRead = Gkr.rangeProduct vs 128 ∧ o.itWrite = Gkr.rangeProduct vs 144 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,w1⟩ := Gkr.compression_width w
  obtain ⟨_,_,_,_,_,_,_,_,w2⟩ := Gkr.main_width w1
  obtain ⟨_,_,_,_,w3⟩ := splitRead w2
  obtain ⟨_,w4⟩ := splitGuard w3
  obtain ⟨_,after⟩ := splitGuard w4
  cases after
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem blake_outputs {gates : Delegation.Gates}
    (w : Walk t (Delegation.reader gates h) es (p,o)) :
    ∃ (x : Batch) (tail : List Event), es = x.reads.map Event.explicit ++ tail ∧
      Delegation.Preamble Blake.hashes h x ∧
      o.permRead = Gkr.rangeProduct x.evals 0 ∧ o.permWrite = Gkr.rangeProduct x.evals 16 := by
  unfold Delegation.reader Delegation.gkr at w
  obtain ⟨x,_,rfl,pre,_,body⟩ := Delegation.starts_size (h:=Blake.hashes) (header:=h) w
  obtain ⟨pos,_⟩ := Delegation.layout_counts
  obtain ⟨_,_,_,rfl,_,_,_,_,_,last⟩ := Delegation.stages_size pos body
  obtain ⟨_,_,_,rfl,w1⟩ := splitRead last
  obtain ⟨_,w2⟩ := splitGuard w1
  obtain ⟨_,after⟩ := splitGuard w2
  cases after
  exact ⟨x,_,rfl,pre,rfl,rfl⟩

theorem unified_step (enc : Bool)
    (w : Walk t (machineStep iterations h j s) es z) (ok : admissible s.data) :
    advance (folded h j) (pairOf s.data) (unifiedWords enc es) = pairOf z.data := by
  let v := Whir.remaining (Whir.Complete.inject (Delegation.Complete.join fixed))
  obtain ⟨x,_,front⟩ := observe (hashes:=Blake.hashes) (v:=Gkr.Full.callback v) w
  obtain ⟨out,_,_,_,read,done⟩ := splitBind front.rest
  obtain ⟨_,eq⟩ := Gkr.Full.end_after (b:=x) done
  obtain ⟨r,u,i,a⟩ := unified_outputs read
  rw [unified_input enc front.shape front.reads,eq]
  exact same_update front.shape.2.2.2 ok (Statement.machineTag x.init) x.init r u
    (fun _ => ⟨i,a⟩)

theorem blake_step (enc : Bool)
    (w : Walk t (iterations.blake h s n j m) es d) (ok : admissible m) :
    advance false (pairOf m) (blakeWords enc es) = pairOf d := by
  obtain ⟨_,_,_,x,o,_,rfl,_,_,read,_,_,_,eq⟩ :=
    Delegation.decompose (v:=fixed.delegation) (hdr:=h) w
  obtain ⟨y,_,rfl,pre,r,u⟩ := blake_outputs read
  rw [List.append_assoc,blake_input enc pre rfl,eq]
  exact same_update pre.fields ok [] x.init r u (by simp)

#print axioms unified_input
#print axioms blake_input
#print axioms unified_step
#print axioms blake_step
end RetainedEpilogue.Unified.Host.Tower.Replay
