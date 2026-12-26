import NativeUnifiedMain

/-! SYSCOIN. Conditional retained-entry refinement through every GKR read
of the first standard native140 unified invocation. The first free Plan in
each such invocation is WHIR. The main-layer guards are pure parameters.
No decoded source, count, intermediate claim or sumcheck weight is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace RetainedEpilogue.Unified.Gkr.Full
open NC4.Sidecar (Word Words Event Walk Plan stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted

structure Remaining (A B : Type) where
  init : Words → A
  gates : Words → Initial → Words → Gkr.Checks
  whir : Initial → Output → Plan Unit
  update : Nat → Bool → A → Initial → Output → A
  initBlake : Words → A → Word → B
  blake : Words → A → Word → Step B
  memory : Words → A → Word → B → Word → Word → Bool

variable {A B : Type} {t : Cache} {v : Remaining A B} {header : Words}
  {a z : State A} {i : Nat} {es : List Event}

def after (v : Remaining A B) (j : Nat) (it : Bool) (a : A) (p : Initial) (out : Output) :=
  bind (v.whir p out) fun _ => Plan.done (v.update j it a p out)

def compute (v : Remaining A B) (hdr : Words) (b : Batch) (lookup : Words) (seed : Seed) : Plan Output :=
  gkr Blake.hashes (v.gates (externalWords hdr) b.init lookup) seed b.evals Plan.done

def reader (v : Remaining A B) (hdr : Words) : Plan Output :=
  start Blake.hashes hdr fun b =>
    compute v hdr b (b.challenges Blake.hashes hdr) (b.nextSeed Blake.hashes hdr)

def callback (v : Remaining A B) : Rest A B where
  init := v.init
  body hdr j it a b lookup seed :=
    bind (compute v hdr b lookup seed) (after v j it a b.init)
  initBlake := v.initBlake
  blake := v.blake
  memory := v.memory

def verified (v : Remaining A B) := specialize Blake.hashes (callback v)

theorem every_call (w : Walk t (machineStep (verified v) header i a) es z) :
    13998 ≤ (stream true es).length ∧ 11802 ≤ (stream false es).length := by
  obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=callback v) w
  obtain ⟨_,e,tail,split,read,_⟩ := splitBind p.rest
  obtain ⟨front,_,m,split',shape,_,last⟩ := gkr_width read
  cases last
  rw [p.reads,split,split',List.append_nil,stream_cat,stream_cat,stream_cat,stream_cat,
    explicit_stream,explicit_stream,List.length_append,List.length_append,
    List.length_append,List.length_append,read_length p.shape,shape.full]
  have lo := shape.lower
  omega

def folds (hdr : Words) (xs : List (Call (State A))) :=
  ((xs.map Call.index).map (folded hdr)).count true

theorem windows {xs : List (Call (State A))}
    (seq : Series t (machineStep (verified v) header) i a xs z)
    (start : a.floor ≤ 32) :
    a.floor + 2 * folds header xs ≤ z.floor ∧ z.floor ≤ 32 := by
  induction seq with
  | nil => exact ⟨Nat.le_refl _,start⟩
  | @step j a q z ev xs w _ ih =>
    obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=callback v) w
    have win := p.windows
    have next := p.cursor
    change tops b a.floor (folded header j) at win
    change q.floor = advance b a.floor (folded header j) at next
    have limit : topLimit = 32 := by decide +kernel
    cases flag : folded header j with
    | false =>
      simp only [advance,flag,Bool.false_eq_true,↓reduceIte] at next
      have bounds := ih (by omega)
      simp only [folds,List.map_cons,List.count_cons,flag] at *
      simp at *
      omega
    | true =>
      simp only [advance,tops,flag,limit,↓reduceIte] at win next
      have bounds := ih (by omega)
      simp only [folds,List.map_cons,List.count_cons,flag] at *
      simp at *
      omega

theorem all_calls {xs : List (Call (State A))}
    (seq : Series t (machineStep (verified v) header) i a xs z) :
    13998 * xs.length ≤ (words true xs).length ∧
    11802 * xs.length ≤ (words false xs).length := by
  induction seq with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step w _ ih =>
    have lo := every_call w
    rw [words_cons,words_cons,List.length_append,List.length_append,List.length_cons]
    dsimp only
    omega

/-- A derived limit on the standard unified invocations inside the final
wire. Not a limit on the earlier programs, adversarial trials or each
invocation's actual WHIR requirements. The expansion cap counts the full
source even when the carrier omits coefficients. -/
theorem local_limit {s : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt} {c : NativeChain.Checks} {digest : Words → Digest} {wire : Bytes}
    (ok : NC4.Wire.verify t (terminal (components (verified v)) c digest) wire = some trace)
    (q : Partition t (verified v) s us bs) (ev : trace.events = s.events) :
    1 ≤ trailing s.h ∧ trailing s.h ≤ 16 ∧ trailing s.h ≤ unified s.h ∧ unified s.h ≤ 37 := by
  have cap : trace.full.length ≤ 524288 :=
    (NC4.Sidecar.recover (NC4.Sparse.ManyPilot.retained ok).2.1).2.2.2.2
  have total : trace.full.length = 343 + (words true us).length + (words true bs).length :=
    (q.totals ev true).2.1
  have lo := (all_calls q.machines).1
  have pos := localCounts q.matched.headOK
  have win := windows q.machines (by exact Nat.zero_le _)
  have flags := (q.totals ev true).2.2
  unfold folds at win
  rw [flags,List.count_append] at win
  simp only [List.count_replicate] at win
  simp at win
  rw [q.machineCount] at lo
  omega

theorem end_after {b : Batch} {m : Output} {j : Nat} {it : Bool} {r x : A}
    (ok : Walk t (after v j it r b.init m) es x) :
    Walk t (v.whir b.init m) es () ∧ x = v.update j it r b.init m := by
  obtain ⟨_,front,tail,rfl,read,last⟩ := splitBind ok
  cases last
  exact ⟨by simpa using read,rfl⟩

/-- The matching receipt and NC1 counters, all GKR requests, the actual
first WHIR suffix and the source split belong to this one execution. -/
theorem accepted_callback {c : NativeChain.Checks} {digest : Words → Digest}
    {hash : Keccak} {wire carrier : Bytes}
    (ok : Entry.accept hash t (terminal (components (verified v)) c digest) wire carrier = true) :
    ∃ trace s x xs bs r n k b front tail result,
      checked t (terminal (components (verified v)) c digest) hash wire carrier trace ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some trace.retained ∧
      Partition t (verified v) s (x :: xs) bs ∧ trace.events = s.events ∧
      x.index = 0 ∧ x.before = ⟨0,v.init s.h⟩ ∧
      Prefix t Blake.hashes (callback v) s.h 0 (folded s.h 0) x.before x.after x.events b
        (front ++ tail) ∧ Readout front result ∧ lookupOK b.evals = true ∧
      Walk t (reader v s.h) (b.reads.map Event.explicit ++ front) result ∧
      (∀ enc, ∃ suffix, run t enc (reader v s.h) ((trace.source enc).drop 271) =
        some ⟨result,b.reads.map Event.explicit ++ front,suffix⟩) ∧
      Walk t (v.whir b.init result) tail () ∧
      x.after.data = v.update 0 (folded s.h 0) x.before.data b.init result ∧
      (∀ enc, ((trace.source enc).drop 271).take (1348 + (stream enc front).length) =
        b.reads ++ stream enc front) ∧
      1 ≤ trailing s.h ∧ trailing s.h ≤ 16 ∧ trailing s.h ≤ unified s.h ∧ unified s.h ≤ 37 ∧
      coreProfile trace.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ n = k + (x :: xs).length + bs.length ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨trace,s,x,xs,bs,r,n,k,b,e,chk,dec,q,ev,idx,init,p,len,_,_,_,_,_,prof,childEq,dep,count,lt,cap⟩ :=
    first (v:=callback v) (hashes:=Blake.hashes) ok
  obtain ⟨result,front,tail,rfl,read,done⟩ := splitBind p.rest
  have joined : Walk t (reader v s.h) (b.reads.map Event.explicit ++ front) result := by
    have work : b.powOK Blake.hashes s.h = true := by
      rw [Batch.powOK,decide_eq_true_eq]
      exact p.work
    exact start_iff.mpr ⟨b,front,p.shape,work,rfl,read⟩
  have resultOk : Readout front result ∧ lookupOK b.evals = true := by
    obtain ⟨left,right,y,rfl,shape,look,last⟩ := gkr_width read
    cases last
    exact ⟨by simpa using shape,look⟩
  obtain ⟨whir,updated⟩ := end_after (b:=b) done
  obtain ⟨lo,maxIt,order,hi⟩ := local_limit chk.1 q ev
  refine ⟨trace,s,x,xs,bs,r,n,k,b,front,tail,result,chk,dec,q,ev,idx,init,p,resultOk.1,resultOk.2,joined,?_,whir,updated,
    ?_,lo,maxIt,order,hi,prof,childEq,dep,count,lt,cap⟩
  · intro enc
    rw [q.source ev enc,words_cons,p.reads,stream_cat,stream_cat,explicit_stream,← q.matched.headlen]
    simp only [List.append_assoc,List.drop_left]
    have runOn := run_complete joined enc (stream enc tail ++
      (words enc xs ++ ([s.b] ++ (words enc bs ++ s.last))))
    rw [stream_cat,explicit_stream,List.append_assoc] at runOn
    exact ⟨_,runOn⟩
  intro enc
  rw [q.source ev enc,words_cons,p.reads,stream_cat,stream_cat,explicit_stream,← q.matched.headlen]
  simp only [List.append_assoc,List.drop_left]
  rw [← len,← List.length_append,← List.append_assoc,List.take_left]

#print axioms accepted_callback
#print axioms local_limit
#print axioms windows
end RetainedEpilogue.Unified.Gkr.Full
