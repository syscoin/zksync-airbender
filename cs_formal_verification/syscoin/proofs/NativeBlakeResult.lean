import NativeBlakeStages

/-! SYSCOIN. Recover the checked layers and the last cache equations
of the generated Blake delegation from one successful reader walk. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Words Event Plan Walk)
open NC4.Sidecar.Setup (Cache)
open Gkr (Layer Segment Output Checks)

variable {t : Cache} {h : Hashes} {g : Checks} {s : Layer} {levels' : List Level}
    {views : List View} {m : Segment} {z : Level}

theorem Sequence.final_view (seq : Sequence t h g levels' s views m)
    (last : levels'.getLast? = some z) :
    ∃ x ∈ views, x.level = z ∧ x.next h = m.layer ∧ Valid t h g x := by
  induction seq with
  | nil => contradiction
  | @cons x zs xs endState head rest ih =>
    cases zs with
    | nil =>
      cases rest
      exact ⟨x,List.mem_cons_self,Option.some.inj last,rfl,head⟩
    | cons y ys =>
      rw [List.getLast?_cons_cons] at last
      obtain ⟨v,mem,level,next,valid⟩ := ih last
      exact ⟨v,List.mem_cons_of_mem _ mem,level,next,valid⟩

def bottomLevel : Level := ⟨20,⟨0,707,432,328,328⟩,false⟩

theorem bottom_index : levels.getLast? = some bottomLevel := rfl

theorem Sequence.final_cache {ext ch : Words} {p : Initial}
    (seq : Sequence t h (emitted ext p ch) levels s views m) :
    Verified ext (Ext.get ch 0) m.layer := by
  obtain ⟨x,_,level,next,ok⟩ := seq.final_view bottom_index
  have hit := ok.cached
  rw [level,next] at hit
  exact cache_relation (ext:=ext) (p:=p) (ch:=ch) hit

def schedule (hdr : Words) (b : Batch) :=
  emitted (externalWords hdr) b.init (b.challenges Blake.hashes hdr)

structure Result (t : Cache) (hdr : Words) (p : Initial) (es : List Event)
    (o : Output) : Prop where
  layers : ∃ b xs last tail,
    b.init = p ∧ Preamble Blake.hashes hdr b ∧
    (b.challenges Blake.hashes hdr).length = 12 ∧
    (b.challenges Blake.hashes hdr).all canonical = true ∧
    es = b.reads.map Event.explicit ++ (xs.flatMap View.events ++ tail) ∧
    Sequence t Blake.hashes (schedule hdr b) levels
      (base Blake.hashes (b.nextSeed Blake.hashes hdr) b.evals) xs last ∧
    xs.map View.level = levels ∧ xs.length = 24 ∧
    (∀ x ∈ xs, Valid t Blake.hashes (schedule hdr b) x) ∧
    o.calls = xs.flatMap (fun x => x.result.calls) ∧
    Verified (externalWords hdr) (Ext.get (b.challenges Blake.hashes hdr) 0) last.layer ∧
    Walk t (close Blake.hashes b.evals last (fun q => Plan.done (b.init,q))) tail (p,o)

theorem result {hdr : Words} {p : Initial} {es : List Event} {o : Output}
    (w : Walk t (reader emitted hdr) es (p,o)) : Result t hdr p es o := by
  unfold reader gkr at w
  obtain ⟨b,_,rfl,pre,_,body⟩ := starts_size (h:=Blake.hashes) (header:=hdr) w
  obtain ⟨xs,last,tail,seq,rfl,final⟩ := visit body
  have cache := seq.final_cache
  obtain ⟨shape,calls,valid⟩ := seq.shape
  have len : xs.length = 24 := by
    have eq := congrArg List.length shape
    rw [List.length_map] at eq
    exact eq.trans layout_counts.2.2.2
  have closing := final
  obtain ⟨_,_,_,rfl,w1⟩ := splitRead final
  obtain ⟨_,w2⟩ := splitGuard w1
  obtain ⟨_,done⟩ := splitGuard w2
  cases done
  exact ⟨b,xs,last,_,rfl,pre,challenge_length,challenge_reduced,rfl,seq,
    shape,len,valid,calls,cache,closing⟩

#print axioms Sequence.final_view
#print axioms bottom_index
#print axioms Sequence.final_cache
#print axioms result
end RetainedEpilogue.Unified.Delegation.Gate
