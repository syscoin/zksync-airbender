import NativeLaterBudget

/-! SYSCOIN. A lower bound for complete unified callbacks computed
from data that must be consumed even on duplicate leaves or cache
hits. The bound for the count concerns the final wire only. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Whir.Complete
open NC4.Sidecar (Word Words Event Plan Walk stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted

variable {A B : Type} {v : Callbacks A B} {t : Cache} {s z : State A}
  {j : Nat} {es : List Event} {hdr : Words}

theorem every_call (w : Walk t (machineStep (model v) hdr j s) es z) :
    83258 ≤ (stream true es).length ∧ 80936 ≤ (stream false es).length := by
  obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=Gkr.Full.callback (remaining (inject v))) w
  obtain ⟨m,e,tail,split,read,rest⟩ := splitBind p.rest
  obtain ⟨front,_,o,split',shape,_,last⟩ := Gkr.gkr_width read
  cases last
  have whir := (Gkr.Full.end_after (b:=b) rest).1
  obtain ⟨r,left,right,split'',stage,after⟩ := splitBind whir
  obtain ⟨x,xs,a,facts⟩ := round_iff.mp stage
  obtain ⟨_,_,_,lo,lo',_⟩ := measured facts
  simp only [inject] at after
  obtain ⟨n,l,_,a',b'⟩ := Later.unified_extent after
  rw [p.reads,split,split',List.append_nil,split'']
  simp only [stream_cat,List.length_append,explicit_stream,read_length p.shape,shape.full]
  have bound := shape.lower
  omega

theorem all_calls {xs : List (Call (State A))}
    (seq : Series t (machineStep (model v) hdr) j s xs z) :
    83258 * xs.length ≤ (words true xs).length ∧
    80936 * xs.length ≤ (words false xs).length := by
  induction seq with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step w _ ih =>
    have lo := every_call w
    rw [words_cons,words_cons,List.length_append,List.length_append,List.length_cons]
    dsimp only
    omega

theorem local_limit {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt} {c : NativeChain.Checks} {digest : Words → Digest} {wire : Bytes}
    (ok : NC4.Wire.verify t (terminal (components (model v)) c digest) wire = some trace)
    (q : Partition t (model v) sl us bs) (ev : trace.events = sl.events) :
    1 ≤ trailing sl.h ∧ trailing sl.h ≤ unified sl.h ∧ unified sl.h ≤ 6 := by
  have cap : trace.full.length ≤ 524288 :=
    (NC4.Sidecar.recover (NC4.Sparse.ManyPilot.retained ok).2.1).2.2.2.2
  have total : trace.full.length = 343 + (words true us).length + (words true bs).length :=
    (q.totals ev true).2.1
  have lo := (all_calls q.machines).1
  have pos := localCounts q.matched.headOK
  rw [q.machineCount] at lo
  omega

#print axioms every_call
#print axioms all_calls
#print axioms local_limit
end RetainedEpilogue.Unified.Whir.Complete
