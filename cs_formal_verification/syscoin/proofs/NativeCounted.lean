import NativeEpilogueBoundary

/-!
A counted specialization of the modeled terminal path at 1aff7a2a.
Each callback is a single iteration. No fixed iteration width is required.
The accumulator types may carry the entire local transcript or prior output.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
namespace RetainedEpilogue.Counted
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Event Plan Walk stream run run_complete)
open NC4.Sidecar.Setup (Cache)
variable {A B : Type} {t : Cache}

abbrev Step (A : Type) := Nat → A → Plan A

/-- The bound and the step number come from the outer control flow. A
successful callback cannot select its own successor index or remaining bound. -/
def loop (f : Step A) : Nat → Nat → A → Plan A
  | _, 0, a => .done a
  | i, n+1, a => bind (f i a) fun b => loop f (i+1) n b

structure Call (A : Type) where
  index : Nat
  before : A
  after : A
  events : List Event

inductive Series (t : Cache) (f : Step A) : Nat → A → List (Call A) → A → Prop where
  | nil (i : Nat) (a : A) : Series t f i a [] a
  | step {i : Nat} {a b out : A} {es : List Event} {xs : List (Call A)}
      (walk : Walk t (f i a) es b) (next : Series t f (i+1) b xs out) :
      Series t f i a (⟨i,a,b,es⟩ :: xs) out

variable {f : Step A} {i n : Nat} {a out : A} {xs : List (Call A)}

theorem cut {es : List Event} (walk : Walk t (loop f i n a) es out) :
    ∃ xs, Series t f i a xs out ∧ xs.length = n ∧ xs.flatMap Call.events = es := by
  induction n generalizing i a es with
  | zero => rw [loop] at walk; cases walk; exact ⟨[],.nil _ _,rfl,rfl⟩
  | succ n ih =>
    rw [loop] at walk
    obtain ⟨b,front,tail,rfl,first,rest⟩ := splitBind walk
    obtain ⟨xs,seq,len,rfl⟩ := ih rest
    exact ⟨_,.step first seq,congrArg Nat.succ len,rfl⟩

theorem Series.indices (seq : Series t f i a xs out) :
    xs.map Call.index = List.range' i xs.length := by
  induction seq with
  | nil => rfl
  | step _ _ ih => rw [List.map_cons,List.length_cons,List.range'_succ,ih]

/-- Both modes consume the very same callback with its original input,
output and events. The suffix is arbitrary, including an empty sequence of
explicit reads in this iteration or a continuation with omitted words. -/
theorem focus {left right : List (Call A)} {x : Call A}
    (seq : Series t f i a (left ++ x :: right) out) :
    x.index = i + left.length ∧
    Walk t (f x.index x.before) x.events x.after ∧
    ∀ enc suffix, run t enc (f x.index x.before) (stream enc x.events ++ suffix) =
      some ⟨x.after,x.events,suffix⟩ := by
  induction left generalizing i a with
  | nil =>
    cases seq with
    | step h _ => exact ⟨rfl,h,run_complete h⟩
  | cons y ys ih =>
    cases seq with
    | step _ rest =>
      obtain ⟨idx,ok⟩ := ih rest
      exact ⟨by rw [idx,List.length_cons]; omega,ok⟩

def words (enc : Bool) (xs : List (Call A)) := stream enc (xs.flatMap Call.events)

theorem words_cons (enc : Bool) (x : Call A) (xs : List (Call A)) :
    words enc (x::xs) = stream enc x.events ++ words enc xs := by
  rw [words, List.flatMap_cons, stream,List.flatMap_append]; rfl

/-- The exact boundaries are forced by the callbacks, even for adjacent
iterations that both omit every word. A matching retained stream suffices. -/
theorem Series.unique (seq : Series t f i a xs out) {ys : List (Call A)} {other : A}
    (seq' : Series t f i a ys other) (len : xs.length = ys.length)
    {suffix suffix' : Words}
    (kept : words false xs ++ suffix = words false ys ++ suffix') :
    xs = ys ∧ out = other ∧ suffix = suffix' := by
  induction seq generalizing ys other with
  | nil => cases seq' with
    | nil => exact ⟨rfl,rfl,kept⟩
    | step => cases len
  | @step i a b out es xs walk rest ih =>
    cases seq' with
    | nil => cases len
    | @step _ _ b' _ es' ys walk' rest' =>
      rw [words_cons,words_cons,List.append_assoc,List.append_assoc] at kept
      have first := run_complete walk false (words false xs ++ suffix)
      rw [kept,run_complete walk'] at first
      obtain ⟨rfl,rfl,rem⟩ := NC4.Sidecar.Receipt.mk.inj (Option.some.inj first)
      obtain ⟨rfl,rfl,eq⟩ := ih rest' (Nat.succ.inj len) rem.symm
      exact ⟨rfl,rfl,eq⟩

structure Iterations (A B : Type) where
  initMachine : Words → A
  machine : Words → Nat → Bool → A → Plan A
  initBlake : Words → A → Word → B
  blake : Words → A → Word → Step B
  memory : Words → A → Word → B → Word → Word → Bool

def folded (h : Words) (j : Nat) : Bool := decide (unified h - trailing h ≤ j)
def machineStep (v : Iterations A B) (h : Words) : Step A :=
  fun j => v.machine h j (folded h j)

def components (v : Iterations A B) : ComponentChecks A B where
  machines h := loop (machineStep v h) 0 (unified h) (v.initMachine h)
  blake h a b := loop (v.blake h a b) 0 b.toNat (v.initBlake h a b)
  memory := v.memory

/-- This is the exact sequence of Boolean arguments passed to the unified
callback. Trailing I/T affects those calls, not the number of calls. -/
theorem flags {h : Words} {v : Iterations A B}
    (head : validHead h = true)
    (seq : Series t (machineStep v h) 0 a xs out) (len : xs.length = unified h) :
    (xs.map Call.index).map (folded h) =
      List.replicate (unified h - trailing h) false ++ List.replicate (trailing h) true := by
  have le := (localCounts head).2.1
  have split : List.range' 0 (unified h) =
      List.range' 0 (unified h - trailing h) ++ List.range' (unified h - trailing h) (trailing h) := by
    simpa only [Nat.one_mul,Nat.zero_add,Nat.sub_add_cancel le] using
      (List.range'_append (s := 0) (m := unified h - trailing h) (n := trailing h) (step := 1)).symm
  rw [seq.indices,len,split,List.map_append]
  have left : (List.range' 0 (unified h - trailing h)).map (folded h) =
      List.replicate (unified h - trailing h) false := by
    refine ((List.map_eq_replicate_iff (l := List.range' 0 (unified h - trailing h))
      (f := folded h) (b := false)).mpr ?_).trans (by rw [List.length_range'])
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_range'.mp hj
    simp [folded]; omega
  have right : (List.range' (unified h - trailing h) (trailing h)).map (folded h) =
      List.replicate (trailing h) true := by
    refine ((List.map_eq_replicate_iff (l := List.range' (unified h - trailing h) (trailing h))
      (f := folded h) (b := true)).mpr ?_).trans (by rw [List.length_range'])
    intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp hj
    simp [folded]
  rw [left,right]

def isTail : Event → Bool
  | .inferred _ => true
  | _ => false

def isHit : Event → Bool
  | .cached _ (some _) => true
  | _ => false

/-- Cache misses contribute no implicit words. Their continuation's ordinary
reads, when present, are already part of the retained stream. -/
theorem widths (es : List Event) :
    (stream true es).length = (stream false es).length +
      6 * es.countP isTail + 8 * es.countP isHit := by
  unfold stream
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.countP_cons]
    cases e with
    | explicit _ => simp only [Event.source,Event.all,Event.kept,isTail,isHit,List.length_cons,
        List.length_nil,Bool.false_eq_true,↓reduceIte]; omega
    | inferred _ => simp only [Event.source,Event.all,Event.kept,isTail,isHit,List.length_ofFn,
        List.length_nil,Bool.false_eq_true,↓reduceIte]; omega
    | cached _ opt =>
      cases opt <;> simp only [Event.source,Event.all,Event.kept,isTail,isHit,List.length_ofFn,
        List.length_nil,Bool.false_eq_true,↓reduceIte] <;> omega

theorem words_append (enc : Bool) (xs ys : List (Call A)) :
    words enc (xs ++ ys) = words enc xs ++ words enc ys := by
  rw [words, List.flatMap_append, stream,List.flatMap_append]; rfl

/-- In either source take the cursor after the preceding calls. Running just
this callback returns its exact event list and leaves the remaining calls
and surrounding continuation untouched. -/
theorem focusAt {left right : List (Call A)} {x : Call A}
    (seq : Series t f i a (left ++ x :: right) out)
    {enc : Bool} {src pre post : Words}
    (input : src = pre ++ words enc (left ++ x::right) ++ post) :
    x.index = i + left.length ∧
    run t enc (f x.index x.before) (src.drop (pre.length + (words enc left).length)) =
      some ⟨x.after,x.events,words enc right ++ post⟩ := by
  obtain ⟨idx,_,consumes⟩ := focus seq
  refine ⟨idx,?_⟩
  rw [input,words_append,words_cons,← List.append_assoc,← List.length_append,
      List.append_assoc, List.drop_left,List.append_assoc]
  exact consumes enc _

structure Partition (t : Cache) (v : Iterations A B) (s : Slice A B)
    (us : List (Call A)) (bs : List (Call B)) : Prop where
  matched : Matched t (components v) s
  machines : Series t (machineStep v s.h) 0 (v.initMachine s.h) us s.a
  machineCount : us.length = unified s.h
  machineEvents : us.flatMap Call.events = s.uWalk
  blakes : Series t (v.blake s.h s.a s.b) 0 (v.initBlake s.h s.a s.b) bs s.d
  blakeCount : bs.length = s.b.toNat
  blakeEvents : bs.flatMap Call.events = s.bWalk

variable {v : Iterations A B} {s : Slice A B} {us : List (Call A)} {bs : List (Call B)}

theorem partition (ok : Matched t (components v) s) :
    ∃ us bs, Partition t v s us bs := by
  obtain ⟨us,u,ul,ue⟩ := cut (f := machineStep v s.h) (n := unified s.h) (i := 0)
    (a := v.initMachine s.h) ok.first
  obtain ⟨bs,b,bl,be⟩ := cut (f := v.blake s.h s.a s.b) (n := s.b.toNat) (i := 0)
    (a := v.initBlake s.h s.a s.b) ok.second
  exact ⟨us,bs,ok,u,ul,ue,b,bl,be⟩

theorem explicit_stream (enc : Bool) (ws : Words) :
    stream enc (ws.map Event.explicit) = ws := by
  cases enc
  · exact explicitKept ws
  · induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.map_cons,stream,List.flatMap_cons,← stream,ih]; rfl

variable {rec : NC4.Sidecar.Receipt Receipt}

theorem Partition.source (p : Partition t v s us bs) (eq : rec.events = s.events) (enc : Bool) :
    rec.source enc = s.h ++ words enc us ++ [s.b] ++ words enc bs ++ s.last := by
  rw [← NC4.Sidecar.stream_eq,eq,Slice.events,words,words,p.machineEvents,p.blakeEvents]
  have concat (x y : List Event) : stream enc (x ++ y) = stream enc x ++ stream enc y := by
    rw [stream,List.flatMap_append]; rfl
  have one : stream enc [.explicit s.b] = [s.b] := by cases enc <;> rfl
  rw [concat,concat,concat,concat,explicit_stream,explicit_stream,one]

theorem Partition.machineAt (p : Partition t v s us bs) (eq : rec.events = s.events)
    {left right : List (Call A)} {x : Call A} (atCall : us = left ++ x :: right) (enc : Bool) :
    x.index = left.length ∧
    run t enc (v.machine s.h x.index (folded s.h x.index) x.before)
      ((rec.source enc).drop (271 + (words enc left).length)) =
      some ⟨x.after,x.events,words enc right ++ ([s.b] ++ words enc bs ++ s.last)⟩ := by
  subst us
  have layout := p.source eq enc
  rw [List.append_assoc,List.append_assoc] at layout
  obtain ⟨idx,ok⟩ := focusAt p.machines layout
  rw [p.matched.headlen] at ok
  exact ⟨by simpa using idx,ok⟩

theorem Partition.blakeAt (p : Partition t v s us bs) (eq : rec.events = s.events)
    {left right : List (Call B)} {x : Call B} (atCall : bs = left ++ x :: right) (enc : Bool) :
    x.index = left.length ∧
    run t enc (v.blake s.h s.a s.b x.index x.before)
      ((rec.source enc).drop (271 + (words enc us).length + 1 + (words enc left).length)) =
      some ⟨x.after,x.events,words enc right ++ s.last⟩ := by
  subst bs
  obtain ⟨idx,ok⟩ := focusAt p.blakes (p.source eq enc)
  rw [List.length_append,List.length_append,p.matched.headlen] at ok
  exact ⟨by simpa using idx,ok⟩

theorem Partition.totals (p : Partition t v s us bs) (eq : rec.events = s.events)
    (enc : Bool) :
    (rec.source enc)[271 + (words enc us).length]? = some s.b ∧
    (rec.source enc).length = 343 + (words enc us).length + (words enc bs).length ∧
    (us.map Call.index).map (folded s.h) =
      List.replicate (us.length - trailing s.h) false ++ List.replicate (trailing s.h) true := by
  rw [p.source eq]
  refine ⟨?_,?_,?_⟩
  · rw [List.append_assoc,List.append_assoc,← p.matched.headlen,← List.length_append,
        List.getElem?_append_right (Nat.le_refl _)]
    simp
  · simp only [List.length_append,List.length_cons,List.length_nil,Slice.last,
      List.length_replicate,p.matched.headlen,p.matched.tailLen]
    omega
  · rw [p.machineCount]
    exact flags p.matched.headOK p.machines p.machineCount

/-- For the same retained source both partitions have the same initial
header. Deterministic loop consumption then determines the count separating
the two families, the calls including accumulator states and their suffix. -/
theorem Partition.unique (p : Partition t v s us bs)
    {s' : Slice A B} {us' : List (Call A)} {bs' : List (Call B)}
    (q : Partition t v s' us' bs')
    (same : s.h ++ words false us ++ [s.b] ++ words false bs ++ s.last =
      s'.h ++ words false us' ++ [s'.b] ++ words false bs' ++ s'.last) :
    us = us' ∧ s.b = s'.b ∧ bs = bs' ∧ s.last = s'.last := by
  simp only [List.append_assoc] at same
  obtain ⟨heads,rest⟩ := List.append_inj same (p.matched.headlen.trans q.matched.headlen.symm)
  have second := q.machines
  rw [← heads] at second
  obtain ⟨sameU,after,rest⟩ := p.machines.unique second
    (by rw [p.machineCount,q.machineCount,heads]) rest
  obtain ⟨count,more⟩ := List.cons.inj rest
  have last := q.blakes
  rw [← heads,← after,← count] at last
  obtain ⟨sameB,_,tail⟩ := p.blakes.unique last
    (by rw [p.blakeCount,q.blakeCount,count]) more
  exact ⟨sameU,count,sameB,tail⟩

variable {c : Checks} {digest : Words → Digest} {wire carrier : NC4.Wire.Bytes}

/-- No assertion of per-component soundness or child execution is needed to
obtain a unique pair of call lists and their precise source partition. -/
theorem fromWire (ok : NC4.Wire.verify t (terminal (components v) c digest) wire = some rec) :
    ∃ s us bs, Partition t v s us bs ∧ rec.events = s.events ∧
      (∀ enc, rec.source enc = s.h ++ words enc us ++ [s.b] ++ words enc bs ++ s.last) ∧
      finish c digest s.h s.b s.xs = some rec.answer := by
  obtain ⟨s,matched,events,_,_,_,_,_,_,done⟩ := splitWire ok
  obtain ⟨us,bs,p⟩ := partition matched
  exact ⟨s,us,bs,p,events,p.source events,done⟩

/-- Relate the decoded counter change to the number of iterations of these
same callbacks. A semantic interpretation of the results is still required
for a Link, and the Link does not assert child admission. -/
theorem checkedCalls {keccak : Keccak}
    (ok : checked t (terminal (components v) c digest) keccak wire carrier rec) :
    ∃ s us bs r n k, Partition t v s us bs ∧ rec.events = s.events ∧
      (∀ enc, rec.source enc = s.h ++ words enc us ++ [s.b] ++ words enc bs ++ s.last) ∧
      coreProfile rec.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + us.length + bs.length ∧ k < n ∧ n ≤ 4095 ∧
      (c.verified (.loop (r-1)) (layer digest s.h s.b) (some (child s.h)) (child s.h).statement →
       Link c rec.answer (child s.h) (prev (r-1)) (layer digest s.h s.b)
         (image s.xs) (us.length + bs.length) n) := by
  obtain ⟨s,r,n,k,matched,events,_,profile,decoded,total,lt,cap,_,_,_,link⟩ := fromChecked ok
  obtain ⟨us,bs,p⟩ := partition matched
  rw [← p.machineCount,← p.blakeCount] at total link
  exact ⟨s,us,bs,r,n,k,p,events,p.source events,profile,decoded,total,lt,cap,link⟩

/-- A second evaluator can inspect the events of one invocation. It receives
neither a claimed output state nor a preselected next index. Its input state
is computed from preceding invocations. -/
abbrev Judge (A : Type) := Nat → A → List Event → Option A

def evaluate (judge : Judge A) : Nat → A → List (List Event) → Option A
  | _, a, [] => some a
  | i, a, es::rest => (judge i a es).bind fun b => evaluate judge (i+1) b rest

def Agrees (t : Cache) (f : Step A) (judge : Judge A) : Prop :=
  ∀ j start events result, Walk t (f j start) events result →
    judge j start events = some result

theorem Series.evaluate {judge : Judge A} (seq : Series t f i a xs out)
    (one : Agrees t f judge) :
    Counted.evaluate judge i a (xs.map Call.events) = some out := by
  induction seq with
  | nil => rfl
  | step walk _ ih =>
    rw [List.map_cons,Counted.evaluate,one _ _ _ _ walk,Option.bind_some]
    exact ih

structure Checkers (A B : Type) where
  machine : Words → Nat → Bool → A → List Event → Option A
  blake : Words → A → Word → Judge B
  memory : Words → A → Word → B → Word → Word → Bool

def judgeMachine (z : Checkers A B) (h : Words) : Judge A :=
  fun j => z.machine h j (folded h j)

def recheck (v : Iterations A B) (z : Checkers A B) (h : Words)
    (machines : List (List Event)) (b : Word) (blakes : List (List Event))
    (lo hi : Word) : Option (A × B) := do
  let a ← evaluate (judgeMachine z h) 0 (v.initMachine h) machines
  let d ← evaluate (z.blake h a b) 0 (v.initBlake h a b) blakes
  if z.memory h a b d lo hi then some (a,d) else none

/-- Compose separate local checks over the actual two lists, preserving the
accumulator passed from unified to BLAKE. There is no whole-loop agreement
premise. Neither evaluator is given the original intermediate states. -/
theorem Partition.recheck {z : Checkers A B} (p : Partition t v s us bs)
    (machine : Agrees t (machineStep v s.h) (judgeMachine z s.h))
    (blake : ∀ a, Agrees t (v.blake s.h a s.b) (z.blake s.h a s.b))
    (memory : ∀ a b lo hi, v.memory s.h a s.b b lo hi = true →
      z.memory s.h a s.b b lo hi = true) :
    Counted.recheck v z s.h (us.map Call.events) s.b (bs.map Call.events) s.lo s.hi =
      some (s.a,s.d) := by
  have m := p.machines.evaluate machine
  have d := p.blakes.evaluate (blake s.a)
  have final := memory _ _ _ _ p.matched.memory
  simp [Counted.recheck,m,d,final]

theorem Partition.zeroBlake (p : Partition t v s us bs) (zero : s.b.toNat = 0) :
    bs = [] ∧ s.bWalk = [] ∧ s.d = v.initBlake s.h s.a s.b := by
  have nil : bs = [] := List.length_eq_zero_iff.mp (p.blakeCount.trans zero)
  have seq := p.blakes
  rw [nil] at seq
  refine ⟨nil,by rw [← p.blakeEvents,nil];rfl,?_⟩
  generalize s.d = d at seq ⊢
  cases seq
  rfl

#print axioms cut
#print axioms Series.indices
#print axioms focus
#print axioms words_cons
#print axioms Series.unique
#print axioms flags
#print axioms widths
#print axioms words_append
#print axioms focusAt
#print axioms partition
#print axioms explicit_stream
#print axioms Partition.source
#print axioms Partition.machineAt
#print axioms Partition.blakeAt
#print axioms Partition.totals
#print axioms Partition.unique
#print axioms fromWire
#print axioms checkedCalls
#print axioms Series.evaluate
#print axioms Partition.recheck
#print axioms Partition.zeroBlake

end RetainedEpilogue.Counted
