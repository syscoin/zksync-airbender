import NativeUnified

/-! SYSCOIN. Standard native140 unified callback at the retained entry.
Specialize the counted machine step. Leave the GKR arithmetic following
commitment to the 160 evaluations and later verifiers as continuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

namespace RetainedEpilogue.Unified
open NC4.Sidecar (Word Words Plan Walk Event stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open NativeChain NativeChain.Boundary Counted
open NC4.Wire (Bytes)

variable {A B : Type} {t : Cache} {p : Batch} {h : Words} {hashes : Hashes}

theorem read_length (shape : p.shape) : p.reads.length = 1348 := by
  rcases shape with ⟨⟨a,b,c,d⟩,e,f,_⟩
  rw [Batch.reads,Initial.reads,List.length_append,List.length_append,
      List.length_append,List.length_append,List.length_append,a,b,c,d,e,f]
  rfl

theorem msg_length (shape : p.shape) (hl : h.length = 271) :
    (p.init.message h).length = 428 := by
  rcases shape with ⟨⟨a,b,c,d⟩,_⟩
  simp only [Initial.message,externalWords,List.length_append,List.length_take,List.length_drop,hl,a,b,c,d]
  rfl

theorem challenge_length : (p.challenges hashes h).length = 12 := by
  simp only [Batch.challenges,List.length_map,List.length_take,List.length_drop,
    List.length_append,List.length_ofFn]
  rfl

theorem challenge_reduced : (p.challenges hashes h).all canonical = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
  rw [canonical,decide_eq_true_eq,(reduce_raw x).1]
  exact Nat.mod_lt _ (by decide +kernel)

def cycleGuard (j : Nat) : Bool :=
  decide ((j+1) * 2^dims.traceLog < 2^(2*19-2))

theorem cycle_iff {j : Nat} : cycleGuard j = true ↔ j+1 ≤ 4095 := by
  change decide ((j+1) * 16777216 < 68719476736) = true ↔ _
  rw [decide_eq_true_eq]
  omega

/-- Zero is the initial floor corresponding to prev_top_bit = -1. -/
structure State (A : Type) where
  floor : Nat
  data : A

def left (b : Batch) := (atWord b.init.tops 0).toNat
def right (b : Batch) := (atWord b.init.tops 1).toNat

def tops (b : Batch) (floor : Nat) (it : Bool) : Prop :=
  if it then floor ≤ left b ∧ left b < right b ∧ right b < topLimit
  else left b = 0 ∧ right b = 0

instance (b : Batch) (floor : Nat) (it : Bool) : Decidable (tops b floor it) := by
  unfold tops; split <;> infer_instance

def advance (b : Batch) (floor : Nat) (it : Bool) :=
  if it then right b + 1 else floor

structure Rest (A B : Type) where
  init : Words → A
  body : Words → Nat → Bool → A → Batch → Words → Seed → Plan A
  initBlake : Words → A → Word → B
  blake : Words → A → Word → Step B
  memory : Words → A → Word → B → Word → Word → Bool

def finishBody (h : Words) (it : Bool) (a : State A) (b : Batch) (next : A) : Plan (State A) :=
  requireOK (b.init.setup == h.take setupWords && decide (tops b a.floor it)) <|
  .done ⟨advance b a.floor it,next⟩

def machine (hashes : Hashes) (v : Rest A B) (h : Words) (j : Nat) (it : Bool)
    (a : State A) : Plan (State A) :=
  requireOK (cycleGuard j) <|
  start hashes h fun b =>
  bind (v.body h j it a.data b (b.challenges hashes h) (b.nextSeed hashes h))
    (finishBody h it a b)

def specialize (hashes : Hashes) (v : Rest A B) : Iterations (State A) B where
  initMachine h := ⟨0,v.init h⟩
  machine := machine hashes v
  initBlake h a := v.initBlake h a.data
  blake h a := v.blake h a.data
  memory h a := v.memory h a.data

variable {v : Rest A B} {j : Nat} {it : Bool} {a z : State A} {es : List Event}

structure Prefix (t : Cache) (hashes : Hashes) (v : Rest A B) (h : Words) (j : Nat)
    (it : Bool) (a z : State A) (es : List Event) (b : Batch) (tail : List Event) : Prop where
  cycles : j + 1 ≤ 4095
  shape : b.shape
  work : (b.powSeed hashes h 0).toNat ≤ 134217727
  setup : b.init.setup = h.take 128
  windows : tops b a.floor it
  cursor : z.floor = advance b a.floor it
  reads : es = b.reads.map Event.explicit ++ tail
  rest : Walk t (v.body h j it a.data b (b.challenges hashes h) (b.nextSeed hashes h)) tail z.data

theorem observe (w : Walk t (machine hashes v h j it a) es z) :
    ∃ b tail, Prefix t hashes v h j it a z es b tail := by
  obtain ⟨cycles,w1⟩ := splitGuard w
  obtain ⟨b,_,shape,pow,rfl,w2⟩ := start_iff.mp w1
  obtain ⟨next,tail,_,rfl,body,w3⟩ := splitBind w2
  obtain ⟨post,w4⟩ := splitGuard w3
  rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at post
  rw [Batch.powOK,decide_eq_true_eq] at pow
  cases w4
  exact ⟨b,tail,(cycle_iff.mp cycles),shape,pow,post.1,post.2,rfl,by rw [List.append_nil],body⟩

theorem stream_cat (enc : Bool) (x y : List Event) :
    stream enc (x ++ y) = stream enc x ++ stream enc y := by
  rw [stream,List.flatMap_append]; rfl

theorem tape_lower {xs : List (Call (State A))} (enc : Bool)
    (seq : Series t (machineStep (specialize hashes v) h) j a xs z) :
    1348 * xs.length ≤ (words enc xs).length := by
  induction seq with
  | nil => exact Nat.zero_le _
  | step w _ ih =>
    obtain ⟨b,tail,e⟩ := observe w
    rw [words_cons]
    dsimp only
    rw [e.reads,stream_cat,explicit_stream,List.length_append,List.length_append,read_length e.shape,
        List.length_cons]
    omega

/-- A carried NC4 wire and a successful retained entry suffice to expose
the first machine's read prefix on both source tapes. Neither a decoded
tape nor a callback count is an input. The very same execution drives the
receipt and the child charge. -/
theorem first {c : Checks} {digest : Words → Digest} {hash : Keccak} {wire carrier : Bytes}
    (ok : Entry.accept hash t (terminal (components (specialize hashes v)) c digest) wire carrier = true) :
    ∃ trace s x xs bs r n k b tail,
      checked t (terminal (components (specialize hashes v)) c digest) hash wire carrier trace ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t (specialize hashes v) s (x :: xs) bs ∧ trace.events = s.events ∧
      x.index = 0 ∧ x.before = ⟨0,v.init s.h⟩ ∧
      Prefix t hashes v s.h 0 (folded s.h 0) x.before x.after x.events b tail ∧
      b.reads.length = 1348 ∧ (b.init.message s.h).length = 428 ∧
      (b.challenges hashes s.h).length = 12 ∧ (b.challenges hashes s.h).all canonical = true ∧
      (∀ enc, ((trace.source enc).drop 271).take 1348 = b.reads) ∧
      (∀ enc, 1348 * unified s.h ≤ (words enc (x::xs)).length) ∧
      coreProfile trace.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ n = k + (x :: xs).length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨trace,s,us,bs,r,n,k,chk,dec,q,ev,tapes,profile,childEq,dep,_,count,lt,cap⟩ :=
    Entry.carrier_count ok
  cases us with
  | nil =>
    have pos := (localCounts q.matched.headOK).1
    rw [← q.machineCount] at pos
    exact False.elim ((Nat.lt_irrefl 0) pos)
  | cons x xs =>
    have pos : x.index = 0 ∧ x.before = ⟨0,v.init s.h⟩ := by
      have seq := q.machines
      cases seq
      exact ⟨rfl,rfl⟩
    have w : Walk t (machine hashes v s.h x.index (folded s.h x.index) x.before) x.events x.after :=
      (focus (left:=[]) (right:=xs) (x:=x) q.machines).2.1
    rw [pos.1] at w
    obtain ⟨b,tail,f⟩ := observe w
    have len := read_length f.shape
    refine ⟨trace,s,x,xs,bs,r,n,k,b,tail,chk,dec,q,ev,pos.1,pos.2,f,len,msg_length f.shape
      q.matched.headlen,challenge_length,challenge_reduced,?_,?_,profile,childEq,dep,count,lt,cap⟩
    · intro enc
      rw [tapes enc,words_cons,f.reads,stream_cat,explicit_stream,← q.matched.headlen]
      simp only [List.append_assoc,List.drop_left]
      rw [← len,List.take_left]
    · intro enc
      rw [← q.machineCount]
      exact tape_lower enc q.machines

#print axioms observe
#print axioms tape_lower
#print axioms first
end RetainedEpilogue.Unified
