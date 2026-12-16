import NativeBlakeGkr
import NativePacing

/-! SYSCOIN. Every successful Blake GKR walk has this schedule. The
mandatory saving per level is independent of the later weight-zero
fallback. The count and final point length are derived from the reader. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace RetainedEpilogue.Unified.Delegation
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open Gkr (Layer Segment Config Output Checks expense expense_app)
open Counted (explicit_stream)
open ABI (implicitWords)
variable {A : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes}
  {header : Words} {z : Level} {s : Layer} {g : Checks} {k : Segment → Plan A}

def arity (z : Level) := z.degree + if z.reducing then 1 else 0

theorem stage_size (pos : 0 < z.degree) (w : Walk t (stage h g z s k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = z.degree ∧
      m.layer.point.length = arity z ∧
      (stream true front).length = 24*z.degree + z.config.count ∧
      (stream false front).length = expense m.calls + z.config.count ∧
      expense m.calls + 6 ≤ 24*z.degree ∧ Walk t (k m) tail out := by
  obtain ⟨guard,w1⟩ := splitGuard w
  rw [Bool.and_eq_true,beq_iff_eq] at guard
  obtain ⟨f,_,m,rfl,count,pc,fl,kl,first,next⟩ := Gkr.rounds_width w1
  obtain ⟨xs,_,lx,_,rfl,w2⟩ := fields_iff.mp next
  obtain ⟨_,w3⟩ := splitGuard w2
  obtain ⟨ys,tail,ly,_,rfl,w4⟩ := fields_iff.mp w3
  obtain ⟨_,after⟩ := splitGuard w4
  have ne : s.point ≠ [] := by intro e; rw [e,List.length_nil] at guard; omega
  have save := Gkr.first_saves (first ne)
  rw [count,guard.1] at save
  let layer' := if z.reducing then reduceLayer h m xs else mainLayer h z.config m (xs++ys)
  refine ⟨f++(xs.map Event.explicit ++ ys.map Event.explicit),tail,
    ⟨layer',m.calls⟩,by simp only [List.append_assoc],count.trans guard.1,
    ?_,?_,?_,save,after⟩
  · change layer'.point.length = _
    unfold layer' arity
    split
    · change m.point.length+1 = _
      rw [pc,guard.1]
    · exact pc.trans guard.1
  · rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,
      explicit_stream,fl,guard.1,lx,ly,Config.count]
    omega
  · dsimp only
    rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,
      explicit_stream,kl,lx,ly,Config.count]
    omega

def roundCount (zs : List Level) := (zs.map Level.degree).sum
def explicitCount (zs : List Level) := (zs.map fun c => c.config.count).sum
def pointSize : List Level → Nat → Nat
  | [],n => n
  | z::zs,_ => pointSize zs (arity z)

theorem stages_size {zs : List Level} (pos : ∀ z ∈ zs, 0 < z.degree)
    (w : Walk t (stages h g zs s k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = roundCount zs ∧
      m.layer.point.length = pointSize zs s.point.length ∧
      (stream true front).length = 24*roundCount zs + explicitCount zs ∧
      (stream false front).length = expense m.calls + explicitCount zs ∧
      expense m.calls + 6*zs.length ≤ 24*roundCount zs ∧ Walk t (k m) tail out := by
  induction zs generalizing es s k with
  | nil => exact ⟨[],_,⟨s,[]⟩,rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,w⟩
  | cons c cs ih =>
    rw [stages] at w
    rw [List.forall_mem_cons] at pos
    obtain ⟨f,_,m,rfl,count,pc,fl,kl,bound,next⟩ := stage_size pos.1 w
    obtain ⟨f',tail,m',rfl,count',pc',fl',kl',bound',after⟩ := ih pos.2 next
    have nr : roundCount (c::cs) = c.degree + roundCount cs := by simp [roundCount]
    have ne : explicitCount (c::cs) = c.config.count + explicitCount cs := by simp [explicitCount]
    refine ⟨f ++ f',tail,⟨m'.layer,m.calls++m'.calls⟩,
      (List.append_assoc ..).symm,?_,?_,?_,?_,?_,after⟩
    · simp only [List.length_append,count,count',nr]
    · rw [pc] at pc'
      exact pc'
    · rw [stream_cat,List.length_append,fl,fl',ne,nr]
      omega
    · dsimp only
      rw [stream_cat,List.length_append,kl,kl',ne,expense_app]
      omega
    · dsimp only
      rw [expense_app,List.length_cons,nr]
      omega

structure Preamble (h : Hashes) (hdr : Words) (b : Batch) : Prop where
  tops : b.init.tops = []
  setup : b.init.setup.length = 128
  memory : b.init.memory.length = 128
  witness : b.init.witness.length = 128
  nonce : b.nonce.length = 2
  evaluations : b.evals.length = 576
  fields : b.evals.all canonical = true
  work : Whir.work 3 (b.powSeed h hdr) = true

theorem starts_size {next : Batch → Plan A}
    (w : Walk t (starts h header next) es out) :
    ∃ b tail, es = b.reads.map Event.explicit ++ tail ∧ Preamble h header b ∧
      b.reads.length = 962 ∧ Walk t (next b) tail out := by
  obtain ⟨u,_,ls,rfl,w0⟩ := splitRead w
  obtain ⟨m,_,lm,rfl,w1⟩ := splitRead w0
  obtain ⟨v,_,lw,rfl,w2⟩ := splitRead w1
  obtain ⟨n,_,ln,rfl,w3⟩ := splitRead w2
  obtain ⟨pow,w4⟩ := splitGuard w3
  obtain ⟨xs,tail,lx,fields,rfl,last⟩ := fields_iff.mp w4
  refine ⟨⟨⟨[],u,m,v⟩,n,xs⟩,tail,?_,⟨rfl,ls,lm,lw,ln,lx,fields,pow⟩,?_,last⟩
  · simp only [Batch.reads,Initial.reads,List.map_append,List.append_assoc,List.nil_append]
  · simp only [Batch.reads,Initial.reads,List.length_append,List.length_nil,ls,lm,lw,ln,lx]
    rfl

theorem layout_counts :
    (∀ z ∈ levels, 0 < z.degree) ∧ roundCount levels = 344 ∧
    explicitCount levels = 12036 ∧ levels.length = 24 := by decide +kernel

structure Readout (front : List Event) (o : Output) : Prop where
  rounds : o.calls.length = 344
  coordinates : o.point.length = 22
  columns : o.claims.length = 194
  full : (stream true front).length = 21256
  kept : (stream false front).length = expense o.calls + 13000
  lower : 19192 ≤ (stream false front).length
  upper : (stream false front).length ≤ 21112
  batching : Whir.work 10 o.seed = true

theorem gkr_size {gates : Gates} {next : Initial → Output → Plan A}
    (w : Walk t (gkr h gates header next) es out) :
    ∃ front tail b o, es = front ++ tail ∧ Preamble h header b ∧ Readout front o ∧
      Walk t (next b.init o) tail out := by
  obtain ⟨b,_,rfl,init,len,body⟩ := starts_size w
  obtain ⟨pos,rc,ec,nl⟩ := layout_counts
  obtain ⟨f,_,m,rfl,ct,pc,fl,kl,bound,last⟩ := stages_size pos body
  rw [rc] at ct fl bound
  rw [ec] at fl kl
  rw [nl] at bound
  have point : m.layer.point.length = 20 := pc
  obtain ⟨nonce,tail,ln,rfl,w1⟩ := splitRead last
  obtain ⟨pow,w2⟩ := splitGuard w1
  obtain ⟨_,after⟩ := splitGuard w2
  let coords := Gkr.draw h (h.hash (List.ofFn m.layer.seed)) 2
  let raw := (coords.1.take 12).map reduceRaw
  let x := Ext.get raw 0
  let y := Ext.get raw 1
  let seed := Gkr.proofSeed h coords.2 nonce
  let o : Output := ⟨seed,m.layer.point ++ [x,y],pack m.layer x y,Whir.afterPow seed,
    Gkr.rangeProduct b.evals 0,Gkr.rangeProduct b.evals 16,Ext.one,Ext.one,m.calls⟩
  let front := b.reads.map Event.explicit ++ (f ++ nonce.map Event.explicit)
  have kept : (stream false front).length = expense m.calls + 13000 := by
    unfold front
    rw [stream_cat,stream_cat,List.length_append,List.length_append,
      explicit_stream,explicit_stream,len,kl,ln]
    omega
  have lo := (Gkr.expense_bounds m.calls).1
  rw [ct] at lo
  refine ⟨front,tail,b,o,by simp only [front,List.append_assoc],init,
    ⟨ct,?_,packed_size _ _ _,?_,kept,by omega,by omega,pow⟩,after⟩
  · change (m.layer.point ++ [x,y]).length = _
    rw [List.length_append,point]
    rfl
  · unfold front
    rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,
      explicit_stream,len,fl,ln]

theorem charge {o : Output} (r : Readout es o) :
    144 ≤ implicitWords es ∧ implicitWords es ≤ 2064 := by
  have w := Counted.widths es
  have lo := r.lower
  have hi := r.upper
  rw [r.full] at w
  unfold implicitWords
  omega

#print axioms stage_size
#print axioms stages_size
#print axioms starts_size
#print axioms layout_counts
#print axioms gkr_size
#print axioms charge
end RetainedEpilogue.Unified.Delegation
