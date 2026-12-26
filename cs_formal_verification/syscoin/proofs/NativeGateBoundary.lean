import NativeGateValues

/-! SYSCOIN. Cut out the precise last sumcheck state and the openings
fed to each generated gate program. No extra weight, claim, point,
cache or challenge may be supplied at these internal boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace RetainedEpilogue.Unified.Gkr.Generated
open NC4.Sidecar (Words Plan Walk Event stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext

variable {A B : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes}
  {q : Context} {c : Config} {s : Layer}

theorem read_bind (n : Nat) (k : Words → Plan A) (l : A → Plan B) :
    bind (readFields n k) l = readFields n (fun ws => bind (k ws) l) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [readFields,bind,readFields]
    congr 1
    funext w
    exact ih (fun xs => k (w::xs))

theorem coeff_bind (r : Request) (k : Words → Plan A) (l : A → Plan B) :
    bind (coefficients r k) l = coefficients r (fun ws => bind (k ws) l) := by
  unfold coefficients
  cases normalize r with
  | none => exact read_bind 24 k l
  | some f =>
    simp only [read_bind,bind]

theorem guard_bind (b : Bool) (k : Plan A) (l : A → Plan B) :
    bind (requireOK b k) l = requireOK b (bind k l) := by
  cases b <;> rfl

theorem rounds_bind (ps : List Elem) (d : Seed) (r : Request) (k : EndRounds → Plan A)
    (l : A → Plan B) :
    bind (rounds h ps d r k) l = rounds h ps d r (fun m => bind (k m) l) := by
  induction ps generalizing d r k with
  | nil => rfl
  | cons p ps ih =>
    rw [rounds,coeff_bind,rounds]
    congr 1
    funext ws
    rw [guard_bind,ih]

theorem isolate (ps : List Elem) (d : Seed) (r : Request) (k : EndRounds → Plan A)
    (w : Walk t (rounds h ps d r k) es out) :
    ∃ m front tail, es = front ++ tail ∧
      Walk t (rounds h ps d r Plan.done) front m ∧ Walk t (k m) tail out := by
  have eq : bind (rounds h ps d r Plan.done) k = rounds h ps d r k := by
    rw [rounds_bind]; rfl
  rw [←eq] at w
  exact splitBind w

def Context.gates (q : Context) : Checks := ⟨finalCheck q,cacheCheck q⟩

structure Checked (t : Cache) (h : Hashes) (q : Context) (c : Config) (s : Layer)
    (front : List Event) (m : EndRounds) (xs ys : Words) (post : Layer) : Prop where
  config : c ∈ stages
  inputPoint : s.point.length = 24
  inputWidth : s.claims.length = c.inputs
  order : claims[c.idx]? = some (List.range c.used)
  transcript : Walk t (rounds h s.point s.seed (select c s).request Plan.done) front m
  dim : m.point.length = 24
  requests : m.calls.length = 24
  regular : xs.length = c.regular*6
  extra : ys.length = c.extra*6
  canonicalInputs : (xs ++ ys).all canonical = true
  noFallback : (blocks c.idx).all (Block.fits c.regular) = true
  count : (values q c.idx xs).length = c.used + if c.idx = 0 then 79 else 0
  equation : (mul (accumulator q c.idx s.base xs) m.req.weight).raw = m.req.claim.raw
  next : post = finishStage h c m (xs ++ ys)
  cache : cacheCheck q c.idx post = true

theorem checked_stage {k : Segment → Plan A} (mem : c ∈ stages)
    (w : Walk t (stage h q.gates c s k) es out) :
    ∃ front m xs ys post tail,
      es = front ++ ((xs ++ ys).map Event.explicit ++ tail) ∧
      Checked t h q c s front m xs ys post ∧ Walk t (k ⟨post,m.calls⟩) tail out := by
  obtain ⟨start,w1⟩ := splitGuard w
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at start
  obtain ⟨m,front,_,rfl,cut,w2⟩ := isolate _ _ _ _ w1
  obtain ⟨_,_,_,_,n,dim,_,_,_,done⟩ := rounds_width cut
  cases done
  obtain ⟨xs,_,len,good,rfl,w3⟩ := fields_iff.mp w2
  obtain ⟨polynomial,w4⟩ := splitGuard w3
  obtain ⟨ys,tail,len',good',rfl,w5⟩ := fields_iff.mp w4
  obtain ⟨cache,last⟩ := splitGuard w5
  obtain ⟨indices,order,_⟩ := profile c mem
  exact ⟨front,m,xs,ys,_,tail,by rw [List.map_append,List.append_assoc (xs.map Event.explicit)],
    ⟨mem,start.1,start.2,order,cut,dim.trans start.1,n.trans start.1,len,len',
      by simp only [List.all_append,good,good',Bool.and_true],indices,
      lane_count q xs c mem,opening q _ _ _ _ polynomial,rfl,cache⟩,last⟩

#print axioms isolate
#print axioms checked_stage
end RetainedEpilogue.Unified.Gkr.Generated
