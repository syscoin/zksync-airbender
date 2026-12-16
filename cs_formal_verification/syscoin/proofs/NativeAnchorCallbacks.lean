import NativeBlakeAccepted

/-! SYSCOIN. Extract just the setup caps on either stream of the same
partition. Unified reads two top bits first. Delegation starts directly
at the setup cap. Neither the memory nor witness cap can be substituted. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
namespace V33.Pinned.Anchors
open NC4.Sidecar (Word Words Event Walk stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Counted
open RetainedEpilogue.Unified.Delegation.Complete (model join Values)

def setupSlice (offset : Nat) (enc : Bool) (es : List Event) : Words :=
  ((stream enc es).drop offset).take 128

private theorem slice {b : Batch} {es tail : List Event}
    (enc : Bool) (offset : Nat) (tops : b.init.tops.length = offset)
    (len : b.init.setup.length = 128)
    (ev : es = b.reads.map Event.explicit ++ tail) :
    setupSlice offset enc es = b.init.setup := by
  rw [setupSlice, ev, stream_cat, explicit_stream, Batch.reads, Initial.reads, ← tops]
  simp only [List.append_assoc]
  rw [List.drop_left, ← len, List.take_left]

variable {A B : Type} {v : Values A B} {hdr : Words} {t : Cache}
    {j : Nat} {es : List Event} {s z : State A} {a d : B} {b : Word}

theorem unified_cap (enc : Bool)
    (w : Walk t (machineStep (model v) hdr j s) es z) :
    setupSlice 2 enc es = hdr.take 128 := by
  obtain ⟨x,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_⟩ := Whir.Complete.inspect (v:=join v) w
  have tops : x.init.tops.length = 2 := p.shape.1.1
  have len : x.init.setup.length = 128 := p.shape.1.2.1
  exact (slice enc 2 tops len p.reads).trans p.setup

private theorem done_eq {α : Type} {x y : α} (endWalk : Walk t (.done x) es y) : x = y := by
  cases endWalk; rfl

theorem delegation_cap (enc : Bool)
    (w : Walk t ((model v).blake hdr s b j a) es d) :
    setupSlice 0 enc es = Delegation.releaseSetup := by
  obtain ⟨_,first,later,x,_,_,rfl,_,_,read,_,_,eq,_⟩ :=
    Delegation.decompose (v:=v.delegation) (hdr:=hdr) w
  unfold Delegation.reader Delegation.gkr at read
  obtain ⟨y,rest,rfl,pre,_,body⟩ := Delegation.starts_size read
  obtain ⟨pos,_⟩ := Delegation.layout_counts
  obtain ⟨_,_,_,rfl,_,_,_,_,_,last⟩ := Delegation.stages_size pos body
  obtain ⟨_,_,_,rfl,w1⟩ := splitRead last
  obtain ⟨_,w2⟩ := splitGuard w1
  obtain ⟨_,after⟩ := splitGuard w2
  have same : y.init = x.init := congrArg Prod.fst (done_eq after)
  have tops : y.init.tops.length = 0 := by rw [pre.tops]; rfl
  rw [List.append_assoc]
  apply Eq.trans _ (congrArg Initial.setup same |>.trans eq)
  apply slice (b:=y) enc 0 tops pre.setup
  rfl

theorem for_each {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    (part : Partition t (model v) sl us bs) (enc : Bool) :
    (∀ x ∈ us, setupSlice 2 enc x.events = sl.h.take 128) ∧
    (∀ y ∈ bs, setupSlice 0 enc y.events = Delegation.releaseSetup) := by
  constructor
  · intro x mem
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    exact unified_cap (v:=v) enc (focus part.machines).2.1
  · intro x mem
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    exact delegation_cap (v:=v) (s:=sl.a) (b:=sl.b) enc (focus part.blakes).2.1

#print axioms unified_cap
#print axioms delegation_cap
#print axioms for_each
end V33.Pinned.Anchors
