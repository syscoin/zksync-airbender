import NativeStatement

/-!
SYSCOIN. The memory transcript can be reconstructed from either side
of the exact partition. The callback boundaries come from the reader,
without hard-coded fixture offsets or externally supplied cap values.
-/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words Event Walk stream)
open NC4.Sidecar.Setup (Cache)
open Counted
open Delegation.Complete (model join)

variable {check : Challenge} {init : Initials} {t : Cache} {h : Words} {j : Nat}
  {s z : State Totals} {a d : Totals} {b : Word} {es : List Event}

def machineBlock (enc : Bool) (es : List Event) : Words :=
  let fields := stream enc es
  let tops := fields.take 2
  [128,atWord tops 0,atWord tops 1] ++ List.replicate 13 0 ++ (fields.drop 130).take 128

def delegationBlock (enc : Bool) (es : List Event) : Words :=
  ((stream enc es).drop 128).take 128

private theorem cap_slice (front cap tail : Words) (len : cap.length = 128) :
    (((front ++ cap) ++ tail).drop front.length).take 128 = cap := by
  rw [List.append_assoc,List.drop_left,← len,List.take_left]

private theorem first {enc : Bool} {x : Batch} {tail : List Event}
    (valid : x.shape) (trace : es = x.reads.map Event.explicit ++ tail) :
    machineBlock enc es = machineTag x.init ++ x.init.memory ∧
      (machineBlock enc es).length = 144 := by
  have t0 : x.init.tops.length = 2 := valid.1.1
  have k0 : (x.init.tops ++ x.init.setup).length = 130 := by
    rw [List.length_append,t0,valid.1.2.1]; rfl
  have m0 : x.init.memory.length = 128 := valid.1.2.2.1
  have top : (stream enc es).take 2 = x.init.tops := by
    rw [trace,stream_cat,explicit_stream,Batch.reads,Initial.reads]
    simp only [List.append_assoc]
    rw [← t0, List.take_left]
  have cap : ((stream enc es).drop 130).take 128 = x.init.memory := by
    rw [trace,stream_cat,explicit_stream,Batch.reads,Initial.reads,← k0]
    rw [List.append_assoc _ x.evals,List.append_assoc _ x.nonce,
      List.append_assoc _ x.init.witness,cap_slice _ _ _ m0]
  have eq : machineBlock enc es = machineTag x.init ++ x.init.memory := by
    simp only [machineBlock,machineTag,top,cap]
  exact ⟨eq,by rw [eq,List.length_append,(block_width x.init).1,m0]⟩

theorem machine_step (enc : Bool)
    (w : Walk t (machineStep (model (values check init)) h j s) es z) :
    z.data.message = s.data.message ++ machineBlock enc es ∧
      (machineBlock enc es).length = 144 := by
  obtain ⟨x,front,wi,tail,o,_, _, _, _, _, _, _, _, _, p,_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq,_⟩ :=
    Whir.Complete.inspect (v:=join (values check init)) w
  obtain ⟨block,width⟩ := first (enc:=enc) p.shape p.reads
  refine ⟨?_,width⟩
  rw [eq,block]
  exact List.append_assoc s.data.message (machineTag x.init) x.init.memory

private theorem readout {p : Initial} {o : Gkr.Output} {gates : Delegation.Gates}
    {front : List Event} (w : Walk t (Delegation.reader gates h) front (p,o)) :
    ∃ (x : Batch) (tail : List Event), front = x.reads.map Event.explicit ++ tail ∧
      Delegation.Preamble Blake.hashes h x ∧ x.init = p := by
  unfold Delegation.reader Delegation.gkr at w
  obtain ⟨x,_,rfl,pre,_,body⟩ := Delegation.starts_size (h:=Blake.hashes) (header:=h) w
  obtain ⟨pos,_⟩ := Delegation.layout_counts
  obtain ⟨_,_,_,rfl,_,_,_,_,_,last⟩ := Delegation.stages_size pos body
  obtain ⟨_,_,_,rfl,w1⟩ := splitRead last
  obtain ⟨_,w2⟩ := splitGuard w1
  obtain ⟨_,after⟩ := splitGuard w2
  cases after
  exact ⟨x,_,rfl,pre,rfl⟩

theorem delegation_step (enc : Bool)
    (w : Walk t ((model (values check init)).blake h s b j a) es d) :
    d.message = a.message ++ delegationBlock enc es ∧
      (delegationBlock enc es).length = 128 := by
  obtain ⟨_,_,_,x,o,_,rfl,_,_,read,_,_,_,eq⟩ :=
    Delegation.decompose (v:=(values check init).delegation) (hdr:=h) w
  obtain ⟨y,_,rfl,pre,id⟩ := readout read
  have cap : ∀ tail, delegationBlock enc (y.reads.map Event.explicit ++ tail) = y.init.memory := by
    intro tail
    rw [delegationBlock,stream_cat,explicit_stream,Batch.reads,Initial.reads,pre.tops,List.nil_append]
    have result := cap_slice y.init.setup y.init.memory
      (y.init.witness ++ (y.nonce ++ (y.evals ++ stream enc tail))) pre.memory
    rw [pre.setup] at result
    rw [List.append_assoc _ y.evals,List.append_assoc _ y.nonce,
      List.append_assoc _ y.init.witness,result]
  rw [List.append_assoc,cap,eq,← id]
  exact ⟨by change a.message ++ [] ++ _ = _; rw [List.append_nil],pre.memory⟩

#print axioms machine_step
#print axioms delegation_step
end RetainedEpilogue.Unified.Statement
