import NativeWhirRound

/-! SYSCOIN. The remaining plan begins with internal WHIR round one.
Counting the initial WHIR leaf payloads alone strengthens the maximum
number of concurrent standard callbacks on this final wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Plan Walk stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted

structure Remaining (A B : Type) where
  init : Words → A
  gates : Words → Initial → Words → Gkr.Checks
  internal : Initial → Gkr.Output → Result → Plan Unit
  update : Nat → Bool → A → Initial → Gkr.Output → A
  initBlake : Words → A → Word → B
  blake : Words → A → Word → Step B
  memory : Words → A → Word → B → Word → Word → Bool

variable {A B : Type} {v : Remaining A B} {t : Cache} {s z : State A}
  {j : Nat} {es : List Event} {hdr : Words}

def remaining (v : Remaining A B) : Gkr.Full.Remaining A B where
  init := v.init
  gates := v.gates
  whir p o := bind (round p o) (v.internal p o)
  update := v.update
  initBlake := v.initBlake
  blake := v.blake
  memory := v.memory

def verified (v : Remaining A B) := Gkr.Full.verified (remaining v)

theorem every_call (w : Walk t (machineStep (verified v) hdr j s) es z) :
    56768 ≤ (stream true es).length ∧ 54566 ≤ (stream false es).length := by
  obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=Gkr.Full.callback (remaining v)) w
  obtain ⟨m,e,tail,split,read,rest⟩ := splitBind p.rest
  obtain ⟨front,_,o,split',shape,_,last⟩ := Gkr.gkr_width read
  cases last
  have whir := (Gkr.Full.end_after (b:=b) rest).1
  obtain ⟨r,left,right,split'',stage,_⟩ := splitBind whir
  obtain ⟨x,xs,a,facts⟩ := round_iff.mp stage
  obtain ⟨_,_,_,lo,lo',_⟩ := measured facts
  rw [p.reads,split,split',List.append_nil,split'']
  simp only [stream_cat,List.length_append,explicit_stream,read_length p.shape,shape.full]
  have bound := shape.lower
  omega

theorem all_calls {xs : List (Call (State A))}
    (seq : Series t (machineStep (verified v) hdr) j s xs z) :
    56768 * xs.length ≤ (words true xs).length ∧
    54566 * xs.length ≤ (words false xs).length := by
  induction seq with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step w _ ih =>
    have lo := every_call w
    rw [words_cons,words_cons,List.length_append,List.length_append,List.length_cons]
    dsimp only
    omega

theorem local_limit {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt} {c : NativeChain.Checks} {digest : Words → Digest} {wire : Bytes}
    (ok : NC4.Wire.verify t (terminal (components (verified v)) c digest) wire = some trace)
    (q : Partition t (verified v) sl us bs) (ev : trace.events = sl.events) :
    1 ≤ trailing sl.h ∧ trailing sl.h ≤ unified sl.h ∧ unified sl.h ≤ 9 := by
  have cap : trace.full.length ≤ 524288 :=
    (NC4.Sidecar.recover (NC4.Sparse.ManyPilot.retained ok).2.1).2.2.2.2
  have total : trace.full.length = 343 + (words true us).length + (words true bs).length :=
    (q.totals ev true).2.1
  have lo := (all_calls q.machines).1
  have pos := localCounts q.matched.headOK
  rw [q.machineCount] at lo
  omega

theorem accepted {c : NativeChain.Checks} {digest : Words → Digest}
    {hash : Keccak} {wire carrier : Bytes}
    (ok : Entry.accept hash t (terminal (components (verified v)) c digest) wire carrier = true) :
    ∃ trace sl x xs bs r n k b front w tail o value input groups last,
      checked t (terminal (components (verified v)) c digest) hash wire carrier trace ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t (verified v) sl (x :: xs) bs ∧ trace.events = sl.events ∧
      x.index = 0 ∧ x.before = ⟨0,v.init sl.h⟩ ∧
      Prefix t Blake.hashes (Gkr.Full.callback (remaining v)) sl.h 0 (folded sl.h 0)
        x.before x.after x.events b (front ++ (w ++ tail)) ∧
      Gkr.Readout front o ∧ Gkr.lookupOK b.evals = true ∧
      Walk t (Gkr.Full.reader (remaining v) sl.h) (b.reads.map Event.explicit ++ front) o ∧
      Evidence t b.init o w value input groups last ∧
      groups.length = 201 ∧ (groups.map Opening.width).sum = 42612 ∧
      (∀ enc, ∃ suffix, run t enc (round b.init o)
        ((trace.source enc).drop (1619 + (stream enc front).length)) =
        some ⟨value,w,suffix⟩) ∧
      Walk t (v.internal b.init o value) tail () ∧
      x.after.data = v.update 0 (folded sl.h 0) x.before.data b.init o ∧
      1 ≤ trailing sl.h ∧ trailing sl.h ≤ unified sl.h ∧ unified sl.h ≤ 9 ∧
      coreProfile trace.answer r n ∧
      NC1.decode (child sl.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ n = k + (x :: xs).length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨trace,sl,x,xs,bs,r,n,k,b,front,_,o,chk,dec,q,ev,idx,init,p,shape,look,read,
    _,whir,updated,_,_,_,_,_,profile,childEq,dep,cnt,lt,cap⟩ :=
    Gkr.Full.accepted_callback (v:=remaining v) ok
  obtain ⟨value,w,tail,rfl,stage,next⟩ := splitBind whir
  obtain ⟨input,groups,last,hist⟩ := round_iff.mp stage
  obtain ⟨cnt',width,_,_,_,runOn⟩ := measured hist
  obtain ⟨lp,ord,hi⟩ := local_limit (v:=v) chk.1 q ev
  refine ⟨trace,sl,x,xs,bs,r,n,k,b,front,w,tail,o,value,input,groups,last,chk,dec,q,ev,idx,
    init,p,shape,look,read,hist,cnt',width,?_,next,updated,lp,ord,hi,profile,childEq,dep,cnt,lt,cap⟩
  intro enc
  have len : 1619 = sl.h.length + b.reads.length := by rw [q.matched.headlen,read_length p.shape]
  rw [q.source ev enc,words_cons,p.reads,stream_cat,stream_cat,stream_cat,explicit_stream,len,
      Nat.add_assoc,← List.drop_drop,← List.drop_drop]
  simp only [List.append_assoc,List.drop_left]
  exact ⟨_,runOn _ _⟩

#print axioms every_call
#print axioms local_limit
#print axioms accepted
end RetainedEpilogue.Unified.Whir
