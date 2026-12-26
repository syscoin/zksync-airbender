import NativeGateChain
import NativeLaterAccepted

/-! SYSCOIN. Apply the generated equations at any position returned by the
counted retained entry. The same callback result feeds the computed
initial and final WHIR openings. The caller sets v.gates to checks. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace RetainedEpilogue.Unified.Gkr.Generated
open NC4.Sidecar (Word Words Event Walk stream run Plan)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted Whir Whir.Complete

def derive (hdr : Words) (b : Batch) : Context :=
  ⟨externalWords hdr,b.init.tops,b.challenges Blake.hashes hdr⟩

variable {A B : Type} {v : Callbacks A B} {t : Cache} {s z : State A}
  {j : Nat} {es : List Event} {hdr : Words}

def Verified (t : Cache) (v : Callbacks A B) (hdr : Words) (j : Nat)
    (s z : State A) (es : List Event) :=
  ∃ b front w tail o value input groups last a alphas mono qs xs,
    Prefix t Blake.hashes (Full.callback (remaining (inject v))) hdr j (folded hdr j)
      s z es b (front ++ (w ++ tail)) ∧
    (derive hdr b).lookup.length = 12 ∧ (derive hdr b).lookup.all canonical = true ∧
    Walk t (gkr Blake.hashes (derive hdr b).gates (b.nextSeed Blake.hashes hdr)
      b.evals Plan.done) front o ∧
    MainResult t Blake.hashes (derive hdr b) (b.nextSeed Blake.hashes hdr) b.evals front o ∧
    Evidence t b.init o w value input groups last ∧
    groups.length = 201 ∧
    Walk t (Later.verify Later.unified o.point value) tail () ∧
    Later.Closing t Later.unified o.point value tail a alphas mono qs xs ∧
    xs.length = 30 ∧ Later.agree Later.unified.last mono alphas xs = true ∧
    Ext.equal (Later.expected a.acc mono) a.claim = true ∧
    z.data = v.update j (folded hdr j) s.data b.init o

theorem verify (g : v.gates = checks) (walk : Walk t (machineStep (model v) hdr j s) es z) :
    Verified t v hdr j s z es := by
  obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=Full.callback (remaining (inject v))) walk
  obtain ⟨o,front,_,rfl,read,done⟩ := splitBind p.rest
  have exactRead : Walk t (gkr Blake.hashes (derive hdr b).gates (b.nextSeed Blake.hashes hdr)
      b.evals Plan.done) front o := by
    simp only [Full.compute,remaining,inject,g] at read
    exact read
  obtain ⟨whir,updated⟩ := Full.end_after (b:=b) done
  obtain ⟨value,w,tail,rfl,stage,after⟩ := splitBind whir
  obtain ⟨input,groups,last,hist⟩ := round_iff.mp stage
  obtain ⟨cnt,_,base,_,_,_⟩ := measured hist
  have pt := (output_dims exactRead).1
  simp only [inject] at after
  obtain ⟨a,alphas,mono,qs,xs,closed⟩ := Later.closing pt base after
  exact ⟨b,front,w,tail,o,value,input,groups,last,a,alphas,mono,qs,xs,p,
    challenge_length,challenge_reduced,exactRead,main_result exactRead,hist,cnt,after,closed,
    closed.count,closed.agreement,closed.finalConstraint,updated⟩

theorem accepted_one {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt} (g : v.gates = checks)
    (q : Partition t (model v) sl us bs) (ev : trace.events = sl.events)
    {left right : List (Call (State A))} {x : Call (State A)} (pos : us = left ++ x :: right) :
    x.index = left.length ∧ Verified t v sl.h x.index x.before x.after x.events ∧
    ∀ enc, run t enc (machineStep (model v) sl.h x.index x.before)
      ((trace.source enc).drop (271 + (words enc left).length)) =
      some ⟨x.after,x.events,words enc right ++ ([sl.b] ++ words enc bs ++ sl.last)⟩ := by
  subst us
  exact ⟨(q.machineAt ev rfl true).1,verify g (focus q.machines).2.1,
    fun enc => (q.machineAt ev rfl enc).2⟩

#print axioms verify
#print axioms accepted_one
end RetainedEpilogue.Unified.Gkr.Generated
