import NativeLaterBound
import NativeLaterShape

/-! SYSCOIN. The positive retained-entry result reaches the last WHIR
equation for every standard unified invocation. The 4,095 count includes
previously proved components, while the six-call bound applies here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace RetainedEpilogue.Unified.Whir.Complete
open NC4.Sidecar (Word Words Event Walk stream run)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted ABI

variable {A B : Type} {v : Callbacks A B} {t : Cache} {s z : State A}
  {j : Nat} {es : List Event} {hdr : Words}

/-- All these witnesses are obtained from a single walk. In particular
the verified fold agreement uses the actual later-round samples after
the GKR and initial-WHIR events on the same two streams. -/
def Inspection (t : Cache) (v : Callbacks A B) (hdr : Words) (j : Nat)
    (s z : State A) (es : List Event) : Prop :=
  ∃ b front w tail o value input groups last a alphas mono qs xs,
    Prefix t Blake.hashes (Gkr.Full.callback (remaining (inject v))) hdr j (folded hdr j)
      s z es b (front ++ (w ++ tail)) ∧
    Gkr.Readout front o ∧ Gkr.lookupOK b.evals = true ∧
    o.point.length = 24 ∧ o.claims.length = 126 ∧
    Walk t (Gkr.Full.reader (remaining (inject v)) hdr)
      (b.reads.map Event.explicit ++ front) o ∧
    Evidence t b.init o w value input groups last ∧
    groups.length = 201 ∧ (groups.map Opening.width).sum = 42612 ∧
    Walk t (Later.verify Later.unified o.point value) tail () ∧
    Later.Extent tail 24210 120 270 3792 ∧
    Later.Closing t Later.unified o.point value tail a alphas mono qs xs ∧
    a.acc.remaining.length = 3 ∧ a.acc.ood.length = 5 ∧ a.acc.base.length = 414 ∧
    mono.length = 8 ∧ xs.length = 30 ∧
    Later.agree Later.unified.last mono alphas xs = true ∧
    Ext.equal (Later.expected a.acc mono) a.claim = true ∧
    z.data = v.update j (folded hdr j) s.data b.init o ∧
    83258 ≤ (stream true es).length ∧ 80936 ≤ (stream false es).length ∧ implicitWords es ≤ 60210

theorem inspect (walk : Walk t (machineStep (model v) hdr j s) es z) :
    Inspection t v hdr j s z es := by
  obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=Gkr.Full.callback (remaining (inject v))) walk
  obtain ⟨o,front,_,rfl,read,done⟩ := splitBind p.rest
  have joined : Walk t (Gkr.Full.reader (remaining (inject v)) hdr)
      (b.reads.map Event.explicit ++ front) o := by
    have work : b.powOK Blake.hashes hdr = true := by
      rw [Batch.powOK,decide_eq_true_eq]
      exact p.work
    exact start_iff.mpr ⟨b,front,p.shape,work,rfl,read⟩
  have resultOk : Gkr.Readout front o ∧ Gkr.lookupOK b.evals = true := by
    obtain ⟨left,right,y,rfl,shape,look,last⟩ := Gkr.gkr_width read
    cases last
    exact ⟨by simpa using shape,look⟩
  obtain ⟨pt,cols⟩ := Gkr.output_dims read
  obtain ⟨whir,updated⟩ := Gkr.Full.end_after (b:=b) done
  obtain ⟨value,w,tail,rfl,stage,after⟩ := splitBind whir
  obtain ⟨input,groups,last,hist⟩ := round_iff.mp stage
  obtain ⟨cnt,width,base,_,_,_⟩ := measured hist
  simp only [inject] at after
  obtain ⟨a,alphas,mono,qs,xs,closed⟩ := Later.closing pt base after
  have all : a.acc.ood.length + a.acc.base.length = 419 := closed.entries
  have scalar := closed.scalarEntries
  obtain ⟨hi,lo⟩ := every_call walk
  exact ⟨b,front,w,tail,o,value,input,groups,last,a,alphas,mono,qs,xs,
    p,resultOk.1,resultOk.2,pt,cols,joined,hist,cnt,width,after,Later.unified_extent after,closed,
    closed.coordinates,scalar,by omega,closed.finalCoefficients,closed.count,closed.agreement,
    closed.finalConstraint,updated,hi,lo,callback_limit walk⟩

def Replays (t : Cache) (v : Callbacks A B) (sl : Slice (State A) B)
    (us : List (Call (State A))) (bs : List (Call B)) (trace : NC4.Sidecar.Receipt Receipt) :=
  ∀ left x right, us = left ++ x :: right →
    x.index = left.length ∧ Inspection t v sl.h x.index x.before x.after x.events ∧
    ∀ enc, run t enc (machineStep (model v) sl.h x.index x.before)
      ((trace.source enc).drop (271 + (words enc left).length)) =
      some ⟨x.after,x.events,words enc right ++ ([sl.b] ++ words enc bs ++ sl.last)⟩

theorem inspect_all {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt}
    (q : Partition t (model v) sl us bs) (ev : trace.events = sl.events) :
    Replays t v sl us bs trace := by
  intro left x right cut
  subst us
  obtain ⟨_,walk,_⟩ := focus q.machines
  exact ⟨(q.machineAt ev rfl true).1,inspect walk,fun enc => (q.machineAt ev rfl enc).2⟩

theorem accepted {c : NativeChain.Checks} {digest : Words → Digest}
    {hash : Keccak} {wire carrier : Bytes}
    (ok : Entry.accept hash t (terminal (components (model v)) c digest) wire carrier = true) :
    ∃ trace sl us bs r n k,
      checked t (terminal (components (model v)) c digest) hash wire carrier trace ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t (model v) sl us bs ∧ trace.events = sl.events ∧
      Replays t v sl us bs trace ∧
      1 ≤ trailing sl.h ∧ trailing sl.h ≤ us.length ∧ us.length ≤ 6 ∧
      coreProfile trace.answer r n ∧
      NC1.decode (child sl.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n = k + us.length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨trace,sl,us,bs,r,n,k,chk,dec,q,ev,_,prof,childEq,dep,le,cnt,lt,cap⟩ :=
    Entry.carrier_count ok
  obtain ⟨lo,a,b⟩ := local_limit (v:=v) chk.1 q ev
  rw [←q.machineCount] at a b
  exact ⟨trace,sl,us,bs,r,n,k,chk,dec,q,ev,inspect_all q ev,lo,a,b,prof,childEq,dep,le,cnt,lt,cap⟩

theorem accepted_abi {c : NativeChain.Checks} {digest : Words → Digest}
    {hash : Keccak} {wire carrier : Bytes} (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (blake : ∀ hdr a b, Within t (v.blake hdr a b))
    (ok : ABI.accepts (· % (2^bits)) hash bad t
      (terminal (components (model v)) c digest) wire carrier = true) :
    ∃ trace sl us bs,
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t (model v) sl us bs ∧ trace.events = sl.events ∧
      Replays t v sl us bs trace ∧ 1 ≤ us.length ∧ us.length ≤ 6 := by
  rw [refinement bits platform bad blake] at ok
  obtain ⟨trace,sl,us,bs,_,_,_,_,dec,q,ev,replays,lo,a,b,_⟩ := accepted ok
  exact ⟨trace,sl,us,bs,dec,q,ev,replays,by omega,b⟩

#print axioms inspect
#print axioms inspect_all
#print axioms accepted
#print axioms accepted_abi
end RetainedEpilogue.Unified.Whir.Complete
