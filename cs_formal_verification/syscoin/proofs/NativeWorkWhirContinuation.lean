import NativeWorkWhirDraws

/-!
Continuation of the two terminal WHIR readers. Run the generated plans with
a local recorder on just the short messages absorbed by the transcript.
The same events work for NC4 and the expanded stream. The recorder uses
the inferred coefficient in the hash even when that word range is absent
from the input. Queries retain the verifier's original ordinal.

The client calls decode false on the accepted retained stream, then
check on that stream, the decoded pair and the verifier-read bytes.
terminal proves the match with the expanded input and Aligned records
both paths through the schedule. Section.queries and Checked.wire_positions
specialize to a later query at any chronological split. Aligned.delegation
supplies the initial delegated opening history.

This proves a correspondence to the bytes supplied to the checker.
Capture provenance, work-search history, the two pre-WHIR GKR origins,
commitment realization and probability estimates remain separate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 370000

namespace Ledger.NativeAdaptiveOracle.WhirLocal.Continuation
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Whir (bind_join)
open RetainedEpilogue.Unified.Whir.Later
open RetainedEpilogue.Unified.Blake (hashes)
open RetainedEpilogue.Counted (explicit_stream)
open NC4.Sidecar (Word Words Event Plan Walk stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open NC4.Sparse (Byte bytesOf)
open Blocks.Concrete hiding Plan
open V33.NativeRoute.Settlement (cache)

attribute [local irreducible] hashes Gkr.draw

private abbrev seqP {A B : Type} := @RetainedEpilogue.bind A B

variable {t : Cache} {es : List Event} {p : Phase} {s : Whir.Later.State}
  {n : Nat} {scheme : Scheme}

def heard {A : Type} : Plan A → List Event → Plan (A × Words)
  | .done a, rev => .done (a,stream true rev.reverse)
  | .reject, _ => .reject
  | .read v k, rev => .read v fun w => heard (k w) (.explicit w :: rev)
  | .infer l k, rev => .infer l (heard k (.inferred l :: rev))
  | .cache q k, rev => .cache q fun m => heard (k m) (.cached q m :: rev)

theorem listen {A : Type} {plan : Plan A} {a : A}
    (w : Walk t plan es a) (rev : List Event) :
    Walk t (heard plan rev) es (a,stream true (rev.reverse ++ es)) := by
  induction w generalizing rev with
  | done => rw [heard,List.append_nil]; exact .done _
  | explicit valid _ ih =>
    rw [heard]
    apply Walk.explicit valid
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (.explicit _ :: rev)
  | inferred _ ih =>
    rw [heard]
    apply Walk.inferred
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (.inferred _ :: rev)
  | cached _ ih =>
    rw [heard]
    apply Walk.cached
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (.cached _ _ :: rev)

structure Job where
  prior : Seed
  message : Words
  nonce : Words
  bits : Nat
  blocks : Nat
  extra : Bool

def Job.source (j : Job) := hashes.chain j.prior j.message
def Job.digest (j : Job) := Gkr.proofSeed hashes j.source j.nonce
def Job.next (j : Job) :=
  if j.extra then hashes.hash (List.ofFn (Gkr.draw hashes j.digest j.blocks).2) else j.digest
def Job.entry (j : Job) : VerifierReads.Entry :=
  ⟨Draws.row j.source j.nonce j.bits,j.blocks,if j.extra then [⟨1,j.next.get⟩] else []⟩
def Job.good (j : Job) := j.nonce.length = 2 ∧ Whir.work j.bits j.digest = true

inductive Linked : Seed → List Job → Seed → Prop
  | nil (a) : Linked a [] a
  | cons {j : Job} {js out} (ok : j.good) (tail : Linked j.next js out) :
      Linked j.prior (j::js) out

theorem Linked.append {a b c : Seed} {js ks : List Job}
    (h : Linked a js b) (k : Linked b ks c) : Linked a (js ++ ks) c := by
  induction h with
  | nil => exact k
  | cons ok _ ih => exact .cons ok (ih k)

def takeJob (start : Seed) (bits blocks : Nat) (extra : Bool) (len : Nat) (ws : Words) : Job :=
  ⟨start,ws.take len,(ws.drop len).take 2,bits,blocks,extra⟩

theorem read_job {msg nonce : Words} {len : Nat} (a : Seed) (bits blocks : Nat)
    (extra : Bool) (h : msg.length = len) (k : nonce.length = 2) (tail : Words) :
    takeJob a bits blocks extra len (msg ++ (nonce ++ tail)) =
      ⟨a,msg,nonce,bits,blocks,extra⟩ := by
  rw [takeJob,List.take_left' h,List.drop_left' h,List.take_left' k]

def markFolds (phase : Phase) : Nat → Whir.Later.State →
    Plan ((Whir.Later.State × List Ext.Elem) × List Job)
  | 0, st => .done ((st,[]),[])
  | m+1, st => seqP (heard (Whir.Later.step phase st) []) fun a =>
      seqP (markFolds phase m a.1.1) fun b =>
      .done ((b.1.1,a.1.2::b.1.2),takeJob st.seed phase.foldBits 1 false 18 a.2 :: b.2)


/-- Both representations of the fold are recovered from one verifier step.
Only the expanded message is committed. -/
theorem fold_origin {a : Whir.Later.State × Ext.Elem}
    (w : Walk t (Whir.Later.step p s) es a) :
    let j := takeJob s.seed p.foldBits 1 false 18 (stream true es)
    j.good ∧ j.next = a.1.seed ∧ a.2 = Whir.afterPow j.digest ∧
    j.message ++ j.nonce = stream true es ∧
    j.message.take 12 ++ j.nonce = stream false es ∧ j.message.length = 18 := by
  obtain ⟨xs,nonce,lx,_,ln,_,pow,rfl,rfl⟩ := step_accept w
  have one (enc : Bool) (e : Event) (tail : List Event) :
      stream enc (e::tail) = e.source enc ++ stream enc tail := by
    rw [stream,List.flatMap_cons]; rfl
  have len : (xs ++ List.ofFn (omitted s xs)).length = 18 := by simp [lx]
  have hj := read_job s.seed p.foldBits 1 false len ln []
  rw [List.append_nil] at hj
  simp only [stream_cat,one,explicit_stream,Event.source,Event.all,Event.kept,
    ite_true,Bool.false_eq_true,ite_false,List.nil_append,← List.append_assoc,hj,List.take_left' lx]
  exact ⟨⟨ln,pow⟩,rfl,rfl,trivial,trivial,len⟩

def FoldShape (p : Phase) (j : Job) : Prop :=
  j.bits = p.foldBits ∧ j.blocks = 1 ∧ j.extra = false ∧ j.message.length = 18

theorem fold_trace {f : Whir.Later.State × List Ext.Elem}
    (w : Walk t (folds p n s) es f) :
    ∃ js, Walk t (markFolds p n s) es (f,js) ∧ Linked s.seed js f.1.seed ∧
      js.length = n ∧ js.map (fun j => Whir.afterPow j.digest) = f.2 ∧
      js.flatMap (fun j => j.message ++ j.nonce) = stream true es ∧
      js.flatMap (fun j => j.message.take 12 ++ j.nonce) = stream false es ∧
      ∀ j ∈ js, FoldShape p j := by
  induction n generalizing s es f with
  | zero =>
    rw [folds] at w
    cases w
    exact ⟨[],by rw [markFolds]; exact .done _,.nil _,rfl,rfl,rfl,rfl,by simp⟩
  | succ m ih =>
    rw [folds] at w
    obtain ⟨a,ea,_,rfl,wa,wb⟩ := splitBind w
    obtain ⟨b,eb,_,rfl,wc,wd⟩ := splitBind wb
    cases wd
    obtain ⟨js,hw,hl,hn,hf,he,hr,foldShape⟩ := ih wc
    obtain ⟨ok,hseed,ha,exp,ret,width⟩ := fold_origin wa
    let j := takeJob s.seed p.foldBits 1 false 18 (stream true ea)
    refine ⟨j::js,?_,.cons ok (hseed.symm ▸ hl),by simp [hn],?_,?_,?_,?_⟩
    · rw [markFolds]
      exact bind_join (listen wa []) (bind_join hw (.done _))
    · rw [List.map_cons,hf,ha]
    · rw [List.flatMap_cons,he,stream_cat,List.append_nil,← exp]
    · rw [List.flatMap_cons,hr,stream_cat,List.append_nil,← ret]
    · exact List.forall_mem_cons.mpr ⟨⟨rfl,rfl,rfl,width⟩,foldShape⟩

def pair (start : Seed) (oodBits bits blocks : Nat) (ws : Words) : Job × Job :=
  let a := takeJob start oodBits 1 false 128 ws
  (a,takeJob a.digest bits blocks true 6 (ws.drop 130))

theorem pair_read (start : Seed) (oodBits bits blocks : Nat)
    {cap nc value nq : Words} (lc : cap.length = 128) (ln : nc.length = 2)
    (lv : value.length = 6) (lq : nq.length = 2) (tail : Words) :
    pair start oodBits bits blocks (cap ++ (nc ++ (value ++ (nq ++ tail)))) =
      let a : Job := ⟨start,cap,nc,oodBits,1,false⟩
      (a,⟨a.digest,value,nq,bits,blocks,true⟩) := by
  simp only [pair,read_job _ _ _ _ lc ln,show (130 : Nat) = 128 + 2 from rfl,
    ← List.drop_drop,List.drop_left' lc,List.drop_left' ln,read_job _ _ _ _ lv lq]


def sampleJobs (phase : Phase) (st : Whir.Later.State) :=
  pair st.seed phase.oodBits phase.bits (phase.draws/8)

theorem sample_origin {r : Whir.Later.Sample} (w : Walk t (sample p s) es r) :
    let z := sampleJobs p s (stream true es)
    Linked s.seed [z.1,z.2] z.2.next ∧ z.1.message = r.newCap ∧
      z.2.digest = r.querySeed ∧ z.2.message.length = 6 ∧
      r.point = Whir.afterPow z.1.digest ∧ r.value = Ext.get z.2.message 0 := by
  obtain ⟨cap,_,lc,rfl,w0⟩ := splitRead w
  obtain ⟨nc,_,ln,rfl,w1⟩ := splitRead w0
  obtain ⟨ok,w2⟩ := splitGuard w1
  obtain ⟨vs,_,lv,_,rfl,w3⟩ := fields_iff.mp w2
  obtain ⟨nq,_,lq,rfl,w4⟩ := splitRead w3
  obtain ⟨passed,w5⟩ := splitGuard w4
  cases w5
  simp only [stream_cat,explicit_stream,sampleJobs,pair_read _ _ _ _ lc ln lv lq]
  let a : Job := ⟨s.seed,cap,nc,p.oodBits,1,false⟩
  let b : Job := ⟨a.digest,vs,nq,p.bits,p.draws/8,true⟩
  have h : a.good := ⟨ln,ok⟩
  have k : b.good := ⟨lq,passed⟩
  exact ⟨.cons h (.cons k (.nil _)),trivial,rfl,lv,rfl,trivial⟩

structure Frame where
  phase : Phase
  cap : Words
  folds : List Job
  ood : Option Job
  query : Job
  opened : List Opened

def Frame.jobs (f : Frame) := f.folds ++ (f.ood.toList ++ [f.query])
def Frame.nextCap (f : Frame) := (f.ood.map Job.message).getD f.cap

structure Checked (t : Cache) (f : Frame) : Prop where
  count : f.folds.length = 4
  folding : ∀ j ∈ f.folds, FoldShape f.phase j
  outside : ∀ j ∈ f.ood, j.bits = f.phase.oodBits ∧ j.blocks = 1 ∧ j.extra = false ∧
    j.message.length = 128 ∧ f.query.prior = j.digest ∧ f.query.message.length = 6
  width : f.query.bits = f.phase.bits
  blocks : f.query.blocks = f.phase.draws/8
  delta : f.query.extra = f.ood.isSome
  paths : ∃ ev, Walk t (samples f.phase f.cap f.query.digest) ev f.opened

def markInternal (phase : Phase) (st : Whir.Later.State) : Plan (Whir.Later.State × Frame) :=
  seqP (markFolds phase 4 st) fun b =>
  let a := batch b.1.1 b.1.2
  seqP (heard (sample phase a) []) fun c =>
  seqP (samples phase a.cap c.1.querySeed) fun xs =>
  let z := sampleJobs phase a c.2
  .done (next phase a b.1.2 c.1 xs,⟨phase,a.cap,b.2,some z.1,z.2,xs⟩)

theorem internal_trace {out : Whir.Later.State}
    (w : Walk t (internal p s) es out) :
    ∃ f, Walk t (markInternal p s) es (out,f) ∧ Checked t f ∧ f.phase = p ∧
      f.cap = s.cap ∧ f.nextCap = out.cap ∧ f.jobs.length = 6 ∧ f.query.extra = true ∧
      Linked s.seed f.jobs out.seed := by
  obtain ⟨b,ea,_,rfl,wa,wb⟩ := splitBind w
  obtain ⟨c,eb,_,rfl,wc,wd⟩ := splitBind wb
  obtain ⟨xs,ec,_,rfl,wx,wy⟩ := splitBind wd
  cases wy
  obtain ⟨js,hw,hl,len,_,_,_,shape⟩ := fold_trace wa
  obtain ⟨chain,cap,seed,width,_⟩ := sample_origin wc
  let a := batch b.1 b.2
  let z := sampleJobs p a (stream true eb)
  refine ⟨⟨p,a.cap,js,some z.1,z.2,xs⟩,?_,⟨len,shape,?_,rfl,rfl,rfl,ec,?_⟩,rfl,
    (folds_width wa).2.2.2,cap,?_,rfl,?_⟩
  · exact bind_join hw (bind_join (listen wc []) (bind_join wx (.done _)))
  · intro j hj
    change j ∈ some z.1 at hj
    have h : z.1 = j := by simpa using hj
    subst j
    exact ⟨rfl,rfl,rfl,cap ▸ (sample_shape wc).2,rfl,width⟩
  · change Walk t (samples p _ z.2.digest) ec xs
    rw [show z.2.digest = c.querySeed from seed]
    exact wx
  · simp [Frame.jobs,len]
  · have h : z.2.next = (next p a b.2 c xs).seed := by
      change hashes.hash (List.ofFn (draws p z.2.digest).2) = hashes.hash (List.ofFn (draws p c.querySeed).2)
      rw [show z.2.digest = c.querySeed from seed]
    rw [← h]
    exact hl.append chain


def markRounds : List Phase → Whir.Later.State → Plan (Whir.Later.State × List Frame)
  | [],st => .done (st,[])
  | phase::ps,st => seqP (markInternal phase st) fun a =>
      seqP (markRounds ps a.1) fun b => .done (b.1,a.2::b.2)

def markFinish (sc : Scheme) (st : Whir.Later.State) : Plan Frame :=
  seqP (markFolds sc.last 4 st) fun b =>
  let a := batch b.1.1 b.1.2
  seqP (heard (coeffs sc a) []) fun c =>
  seqP (samples sc.last a.cap c.1.2) fun xs =>
  requireOK (agree sc.last c.1.1 b.1.2 xs) <|
  requireOK (Ext.equal (expected a.acc c.1.1) a.claim) <|
  .done ⟨sc.last,a.cap,b.2,none,
    takeJob a.seed sc.last.bits (sc.last.draws/8) false (sc.monomials*6) c.2,xs⟩

def marked (sc : Scheme) (point : List Ext.Elem) (r : Whir.Result) : Plan (List Frame) :=
  requireOK (decide sc.sized) <|
  seqP (markRounds sc.inner (Whir.Later.init sc point r)) fun a =>
  seqP (markFinish sc a.1) fun f => .done (a.2 ++ [f])

inductive Caps : Words → List Frame → Words → Prop
  | nil (cap) : Caps cap [] cap
  | cons {f : Frame} {fs out} (tail : Caps f.nextCap fs out) : Caps f.cap (f::fs) out

theorem Caps.append {a b c : Words} {fs gs : List Frame}
    (h : Caps a fs b) (k : Caps b gs c) : Caps a (fs ++ gs) c := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem rounds_trace {ps : List Phase} {out : Whir.Later.State}
    (w : Walk t (rounds ps s) es out) :
    ∃ fs, Walk t (markRounds ps s) es (out,fs) ∧
      fs.map Frame.phase = ps ∧ (∀ f ∈ fs, Checked t f) ∧ Caps s.cap fs out.cap ∧
      Linked s.seed (fs.flatMap Frame.jobs) out.seed ∧
      (fs.flatMap Frame.jobs).length = 6 * ps.length ∧
      fs.map (fun f => f.query.extra) = List.replicate ps.length true := by
  induction ps generalizing s es with
  | nil =>
    rw [rounds] at w
    cases w
    exact ⟨[],by rw [markRounds]; exact .done _,rfl,by simp,.nil _,.nil _,rfl,rfl⟩
  | cons phase ps ih =>
    rw [rounds] at w
    obtain ⟨a,ea,eb,rfl,wa,wb⟩ := splitBind w
    obtain ⟨f,hf,cf,pf,cin,cout,len,delta,lf⟩ := internal_trace wa
    obtain ⟨fs,hw,hp,hc,hcap,hl,hn,deltas⟩ := ih wb
    refine ⟨f::fs,?_,by rw [List.map_cons,pf,hp],?_,?_,?_,?_,?_⟩
    · rw [markRounds]
      apply bind_join hf
      exact (List.append_nil eb) ▸ bind_join hw (Walk.done (out,f::fs))
    · exact List.forall_mem_cons.mpr ⟨cf,hc⟩
    · rw [← cin]
      apply Caps.cons
      rw [cout]
      exact hcap
    · rw [List.flatMap_cons]; exact lf.append hl
    · rw [List.flatMap_cons,List.length_append,len,hn,List.length_cons]; omega
    · rw [List.map_cons,deltas,List.length_cons,List.replicate_succ,delta]


theorem coeff_origin {c : List Ext.Elem × Seed} (w : Walk t (coeffs scheme s) es c) :
    let j := takeJob s.seed scheme.last.bits (scheme.last.draws/8) false
      (scheme.monomials*6) (stream true es)
    j.good ∧ j.digest = c.2 ∧ j.message.length = scheme.monomials*6 ∧
      j.message ++ j.nonce = stream true es := by
  obtain ⟨xs,_,lx,_,rfl,w0⟩ := fields_iff.mp w
  obtain ⟨nonce,_,ln,rfl,w1⟩ := splitRead w0
  obtain ⟨passed,w2⟩ := splitGuard w1
  cases w2
  simp only [stream_cat,explicit_stream,read_job _ _ _ _ lx ln]
  exact ⟨⟨ln,passed⟩,rfl,lx,by rw [show stream true [] = [] from rfl,List.append_nil]⟩

theorem finish_trace (w : Walk t (finish scheme s) es ()) :
    ∃ f, Walk t (markFinish scheme s) es f ∧ Checked t f ∧
      f.phase = scheme.last ∧ f.cap = s.cap ∧ f.jobs.length = 5 ∧
      f.ood = none ∧ f.query.message.length = scheme.monomials*6 ∧
      Linked s.seed f.jobs f.query.digest := by
  obtain ⟨b,c,xs,ea,eb,ec,rfl,wa,wb,wx,agreeOk,finalOk⟩ := final_checks w
  obtain ⟨js,hw,hl,len,_,_,_,shape⟩ := fold_trace wa
  obtain ⟨good,digest,width,_⟩ := coeff_origin wb
  let a := batch b.1 b.2
  let j := takeJob a.seed scheme.last.bits (scheme.last.draws/8) false
    (scheme.monomials*6) (stream true eb)
  refine ⟨⟨scheme.last,a.cap,js,none,j,xs⟩,?_,⟨len,shape,by simp,rfl,rfl,rfl,ec,?_⟩,rfl,
    (folds_width wa).2.2.2,?_,rfl,width,hl.append (.cons good (.nil _))⟩
  · unfold markFinish
    apply bind_join hw
    apply bind_join (listen wb [])
    rw [← List.append_nil ec]
    apply bind_join wx
    dsimp only
    rw [agreeOk,finalOk]
    exact .done _
  · change Walk t (samples scheme.last _ j.digest) ec xs
    rw [show j.digest = c.2 from digest]
    exact wx
  · simp [Frame.jobs,len]

structure Coverage (t : Cache) (sc : Scheme) (r : Whir.Result) (fs : List Frame) : Prop where
  phases : fs.map Frame.phase = sc.phases
  checked : ∀ f ∈ fs, Checked t f ∧ f.phase.room
  caps : ∃ last, Caps r.cap fs last
  chain : ∃ last, Linked r.seed (fs.flatMap Frame.jobs) last
  count : (fs.flatMap Frame.jobs).length = 29
  deltas : fs.map (fun f => f.query.extra) = [true,true,true,true,false]
  last : ∃ front f, fs = front ++ [f] ∧ f.query.message.length = sc.monomials*6

theorem trace {point : List Ext.Elem} {r : Whir.Result}
    (w : Walk t (verify scheme point r) es ()) :
    ∃ fs, Walk t (marked scheme point r) es fs ∧ Coverage t scheme r fs := by
  obtain ⟨valid,v⟩ := splitGuard w
  have size := of_decide_eq_true valid
  obtain ⟨a,ea,eb,rfl,wa,wb⟩ := splitBind v
  obtain ⟨fs,hf,phases,checked,caps,chain,len,deltas⟩ := rounds_trace wa
  obtain ⟨f,h,ok,last,cap,flen,noneLast,finalWidth,link⟩ := finish_trace wb
  have exactPhases : (fs ++ [f]).map Frame.phase = scheme.phases := by
    rw [List.map_append,phases,List.map_cons,last,List.map_nil]; rfl
  refine ⟨fs ++ [f],?_,exactPhases,?_,⟨f.nextCap,?_⟩,⟨f.query.digest,?_⟩,?_,?_,⟨fs,f,rfl,finalWidth⟩⟩
  · rw [marked,valid,requireOK]
    apply bind_join hf
    rw [← List.append_nil eb]
    exact bind_join h (.done _)
  · intro g hg
    have mem := List.mem_map_of_mem (f := Frame.phase) hg
    rw [exactPhases] at mem
    refine ⟨?_,List.all_eq_true.mp size.2.1 _ mem⟩
    rcases List.mem_append.mp hg with h | h
    · exact checked g h
    · exact (List.mem_singleton.mp h).symm ▸ ok
  · apply caps.append
    rw [← cap]
    exact .cons (.nil _)
  · rw [List.flatMap_append,List.flatMap_singleton]
    exact chain.append link
  · rw [List.flatMap_append,List.flatMap_singleton,List.length_append,len,flen,size.1]
  · rw [List.map_append,deltas,size.1,List.map_cons,ok.delta,noneLast]; rfl


open V33.Pinned.Anchors (fastTables fast_eq)
open V33.NativeRoute.Finalized
open RetainedEpilogue.Counted (Call words words_cons)
open Blocks.Concrete.ReleaseStream (Report)

attribute [local irreducible] Openings.frontPlan Whir.round Delegation.reader Delegation.initial
  marked Statement.fixed fastTables

/-- Parse each callback up to its *own* end, ignoring the host suffix. -/
def readMain (enc : Bool) (hdr src : Words) : Option (List Frame × Words) := do
  let i ← run fastTables enc (readInitial Plan.done) src
  let g ← run fastTables enc (Openings.frontPlan hdr) src
  let a ← run fastTables enc (Whir.round i.answer g.answer) g.rest
  let b ← run fastTables enc (marked Whir.Later.unified g.answer.point a.answer) a.rest
  return (b.answer,b.rest)

structure Second where
  start : Seed
  early : Job × Job
  phases : List Frame

def readSecond (enc : Bool) (hdr src : Words) : Option Second := do
  let g ← run fastTables enc (Delegation.reader Statement.fixed.blakeGates hdr) src
  let a ← run fastTables enc (Delegation.initial g.answer.1 g.answer.2) g.rest
  let b ← run fastTables enc (marked blake g.answer.2.point a.answer) a.rest
  let start := g.answer.2.seed
  return ⟨start,pair start 9 19 17 g.rest,b.answer⟩

structure Both where
  main : List Frame
  delegated : Second

def afterMain (enc : Bool) (hdr : Words) (x : List Frame × Words) : Option Both := do
  let marker::rest := x.2 | none
  if marker.toNat = 1 then
    let b ← readSecond enc hdr rest
    return ⟨x.1,b⟩
  else none

def decode (enc : Bool) (src : Words) : Option Both :=
  let hdr := src.take 271
  if RetainedEpilogue.unified hdr = 1 then
    (readMain enc hdr (src.drop 271)).bind (afterMain enc hdr)
  else none

def Both.firstJobs (d : Both) := d.main.flatMap Frame.jobs
def Both.secondJobs (d : Both) :=
  d.delegated.early.1 :: d.delegated.early.2 :: d.delegated.phases.flatMap Frame.jobs

/-- Reuse only the two lookup entries, the GKR work rows and the memory
entry. In particular, every intervening RAW start inside WHIR is rebuilt.
The second batch row ends at the seed returned by the delegation reader. -/
def rebuild (d : Both) (c : Draws.Surround) (lookup : VerifierReads.Entry)
    (batch : FinalizeRead.Row) : Draws.Surround :=
  { c with later := d.firstJobs.map Job.entry ++
    (lookup :: Draws.single batch :: d.secondJobs.map Job.entry) }

def check (src : Words) (d : Both) (bs : List Byte) : Bool :=
  match Draws.surround bs with
  | none => false
  | some c =>
    match c.later[29]?, c.later[30]? with
    | some l, some b => ReadCheck.block b.row.output d.delegated.start.get &&
        Draws.check src (rebuild d c l b.row) bs
    | _,_ => false


variable {hdr src : Words} {a : Openings.Segment}

theorem main_origin (h : Openings.Located src 271 a) :
    ∃ fs, Coverage cache Whir.Later.unified a.r fs ∧
      Walk cache (marked Whir.Later.unified a.o.point a.r) a.later fs ∧
      ∀ enc tail, readMain enc (src.take 271)
        (stream enc (a.leading ++ (a.events ++ a.later)) ++ tail) = some (fs,tail) := by
  obtain ⟨fs,walk,ok⟩ := trace h.following
  refine ⟨fs,ok,walk,?_⟩
  intro enc tail
  have ini : Walk cache (readInitial Plan.done)
      (a.batch.init.reads.map Event.explicit) a.batch.init :=
    initial_iff.mpr ⟨_,[],h.shape.1,(List.append_nil _).symm,.done _⟩
  have iniOk := run_complete ini enc (a.batch.nonce ++ (a.batch.evals ++
    (stream enc a.front ++ (stream enc a.events ++ (stream enc a.later ++ tail)))))
  have eq : stream enc (a.batch.init.reads.map Event.explicit) ++
      (a.batch.nonce ++ (a.batch.evals ++
      (stream enc a.front ++ (stream enc a.events ++ (stream enc a.later ++ tail))))) =
      stream enc a.leading ++ (stream enc a.events ++ (stream enc a.later ++ tail)) := by
    simp only [Openings.Segment.leading,stream_cat,explicit_stream,Batch.reads,List.append_assoc]
  rw [eq] at iniOk
  have roundOk := Whir.round_iff.mpr ⟨_,_,_,h.evidence⟩
  simp only [readMain,fast_eq,stream_cat,List.append_assoc,iniOk,run_complete h.front,
    run_complete roundOk,run_complete walk,Bind.bind,Option.bind]
  rfl

def initialJobs (o : Gkr.Output) (x : Delegation.Input) : Job × Job :=
  let a : Job := ⟨o.seed,x.cap,x.oodNonce,9,1,false⟩
  (a,⟨a.digest,x.value,x.queryNonce,19,17,true⟩)

theorem initial_draw (h : Hashes) (o : Gkr.Output) (x : Delegation.Input) :
    let q := Gkr.draw h (x.querySeed h o) 17
    (Delegation.beginRound h o x).seed = h.hash (List.ofFn q.2) ∧
    (Delegation.beginRound h o x).queries = Delegation.ordered (q.1.drop 1) := by
  unfold Delegation.beginRound
  generalize Gkr.draw h (x.querySeed h o) 17 = z
  cases z
  exact ⟨rfl,rfl⟩

attribute [local irreducible] Delegation.beginRound

theorem delegation_origin {o : Gkr.Output} {x : Delegation.Input}
    (h : Delegation.PreambleRead hashes o x) :
    let j := initialJobs o x
    (∀ tail, pair o.seed 9 19 17 (x.words ++ tail) = j) ∧
      Linked o.seed [j.1,j.2] (Delegation.beginRound hashes o x).seed ∧
      j.2.digest = x.querySeed hashes o := by
  let j := initialJobs o x
  have ok : j.1.good := ⟨h.ood,h.powOod⟩
  have pass : j.2.good := ⟨h.query,h.powQuery⟩
  rw [(initial_draw hashes o x).1]
  refine ⟨?_,.cons ok (.cons pass (.nil _)),rfl⟩
  intro tail
  simp only [Delegation.Input.words,List.append_assoc]
  exact pair_read _ _ _ _ h.cap h.ood h.value h.query _

/-- The first two delegated work rows absorb the new cap and the OOD
value. The initial openings, in contrast, are against the reader input. -/
def Second.Origin (b : Second) (header : Words) (events : List Event) : Prop :=
  ∃ i o x groups acc front first later,
    let st := Delegation.beginRound hashes o x
    let r := Delegation.finish st acc
    b.start = o.seed ∧ b.early = initialJobs o x ∧
    events = front ++ (first ++ later) ∧
    Walk cache (Delegation.reader Statement.fixed.blakeGates header) front (i,o) ∧
    Walk cache (Delegation.initial i o) first r ∧
    Delegation.PreambleRead hashes o x ∧
    Delegation.History cache i st st.queries (Delegation.startScan st) groups acc ∧
    first = x.words.map Event.explicit ++ groups.flatMap Whir.Opening.events ∧
    groups.map Whir.Opening.query = Delegation.ordered
      ((Gkr.draw hashes b.early.2.digest 17).1.drop 1) ∧
    Linked b.start [b.early.1,b.early.2] r.seed ∧
    Walk cache (marked blake o.point r) later b.phases ∧ Coverage cache blake r b.phases

theorem second_origin {idx : Nat} {u v : Statement.Totals}
    (h : Delegation.Complete.Inspection cache Statement.fixed hdr idx u v es) :
    ∃ b, b.Origin hdr es ∧ ∀ enc tail,
      readSecond enc hdr (stream enc es ++ tail) = some b := by
  obtain ⟨front,initial,later,b,o,r,x,groups,acc,_,_,_,_,_,split,_,_,reader,ini,sh,
    hist,ev,ord,_,_,_,fin,_,after,_⟩ := h
  obtain ⟨fs,walk,ok⟩ := trace after
  obtain ⟨pairEq,link,_⟩ := delegation_origin sh
  subst r
  rw [(initial_draw hashes o x).2] at ord
  refine ⟨⟨o.seed,initialJobs o x,fs⟩,
    ⟨b.init,o,x,groups,acc,front,initial,later,rfl,rfl,split,reader,ini,sh,hist,ev,
      ord,link,walk,ok⟩,?_⟩
  intro enc tail
  rw [split,stream_cat,stream_cat,List.append_assoc,List.append_assoc]
  simp only [readSecond,fast_eq,run_complete reader,run_complete ini,run_complete walk,
    Bind.bind,Option.bind]
  rw [ev,stream_cat,explicit_stream,List.append_assoc,pairEq]
  rfl


/-- Gkr.draw on the row reconstructed from the wire gives the very same
padded words as the draw in the callback, even at a one-block draw. -/
theorem Job.padded (j : Job) :
    j.entry.padded = (Gkr.draw hashes j.digest j.blocks).1 := by
  have eq : j.entry.row.post.get = j.digest.get := FinalizeRead.post_words _
  change (Gkr.draw hashes j.entry.row.post j.blocks).1 = _
  generalize j.blocks = k
  cases k with
  | zero => rw [Gkr.draw,Gkr.draw]
  | succ n =>
    rw [Gkr.draw,Gkr.draw.eq_2 hashes j.digest n]
    simp only [eq]
    split <;> rfl

theorem Job.serialized (j : Job) :
    j.entry.words false =
      (0 :: j.entry.row.words) ++
        VerifierReads.raw j.blocks (Gkr.draw hashes j.digest j.blocks).1 ++
        (if j.extra then VerifierReads.raw 1 (List.ofFn j.next) else []) := by
  have extra : j.entry.rest.flatMap VerifierReads.Extra.words =
      if j.extra then VerifierReads.raw 1 (List.ofFn j.next) else [] := by
    have words (x : HashRead.Block) : (VerifierReads.seedOf x).get = x := by
      funext k
      simp only [VerifierReads.seedOf,Seed.get,List.getElem?_toArray,List.getElem?_ofFn,
        dite_eq_left k.isLt,Option.getD_some]
    have one (x : Seed) : (Gkr.draw hashes x 1).1 = List.ofFn x := by
      rw [Gkr.draw]; simp only [ite_true,List.append_nil]
    unfold Job.entry
    split <;> simp only [List.flatMap_nil,List.flatMap_cons,VerifierReads.Extra.words,
      one,words,List.append_nil]
  rw [VerifierReads.Entry.words,extra,VerifierReads.Entry.body,j.padded]; rfl

theorem Checked.positions {f : Frame} (h : Checked t f) (room : f.phase.room) :
    let qs := f.opened.map Opened.query
    let raw := f.query.entry.padded.drop 1
    qs = ((List.range f.phase.n).map (readQuery f.phase raw)).mergeSort Whir.first ∧
    (qs.map Whir.Query.q).Perm (List.range f.phase.n) ∧
    qs.Pairwise (fun x y => x.tree < y.tree ∨ (x.tree = y.tree ∧ x.q ≤ y.q)) ∧
    f.opened.length = f.phase.n ∧
    ∀ x ∈ f.opened, x.data.length = 96 ∧ x.data.all canonical = true ∧
      x.query.q < f.phase.n ∧ x.query.raw = bitsAt f.phase raw x.query.q ∧
      x.query.tree = treeIndex f.phase x.query.raw ∧
      x.query.q * f.phase.width + f.phase.width ≤ 32 * raw.length := by
  obtain ⟨_,walk⟩ := h.paths
  obtain ⟨_,ord,len,all⟩ := samples_shape room walk
  have same : f.query.entry.padded.drop 1 = drawWords f.phase f.query.digest := by
    rw [f.query.padded,h.blocks]; rfl
  dsimp only
  rw [same,ord]
  refine ⟨rfl,indices _ _,sorted _ _,len,?_⟩
  intro x hx
  have mem := List.mem_map_of_mem (f := Opened.query) hx
  rw [ord,ordered,List.mem_mergeSort] at mem
  obtain ⟨q,hq,e⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hq
  obtain ⟨size,fields⟩ := all x hx
  rw [← e]
  exact ⟨size,fields,lt,rfl,rfl,(covered room _ lt).1⟩


variable {r : Report} {d : Both} {sl : Statement.CompleteSlice}
  {us : List (Call Statement.Main)} {bl : List (Call Statement.Totals)}
  {m k : Nat} {enc : Bool} {bs : List Byte}
  {wire : V33.Guest.Buf} {files : ReleaseStream.Files}

def Origin (r : Report) (d : Both) (a : Openings.Segment) : Prop :=
  Openings.Located r.tr.retained 271 a ∧
  Coverage cache Whir.Later.unified a.r d.main ∧
  Walk cache (marked Whir.Later.unified a.o.point a.r) a.later d.main ∧
  ∃ sl u b m n k, Submission.Replay r.tr sl [u] [b] m n k ∧
    u.events = a.leading ++ (a.events ++ a.later) ∧ d.delegated.Origin sl.h b.events

attribute [local irreducible] readMain readSecond

/-- Neither the callback-end offset nor the number of delegation calls
is supplied. The latter is read after consuming the Unified continuation. -/
theorem replay (rp : Submission.Replay r.tr sl us bl m n k)
    (hit : decode enc (r.tr.source enc) = some d) :
    us.length = 1 ∧ bl.length = 1 ∧ (∃ a, Origin r d a) ∧
      ∀ mode, decode mode (r.tr.source mode) = some d := by
  have header : r.tr.retained.take 271 = sl.h := by
    rw [rp.kept,List.append_assoc,List.take_left' rp.calls.matched.headlen]
  have start (mode : Bool) :
      decode mode (r.tr.source mode) =
        if us.length = 1 then
          (readMain mode sl.h (words mode us ++ ([sl.b] ++ (words mode bl ++ sl.last)))).bind
            (afterMain mode sl.h)
        else none := by
    rw [decode,rp.calls.source rp.events]
    simp only [List.append_assoc,List.take_left' rp.calls.matched.headlen,
      List.drop_left' rp.calls.matched.headlen,rp.calls.machineCount]
  have ulen : us.length = 1 := by
    rw [start] at hit
    split at hit
    · assumption
    · contradiction
  have singleton {A : Type} (l : List A) (e : l.length = 1) : ∃ a, l = [a] := by
    cases l with
    | nil => contradiction
    | cons a l =>
      rw [List.length_cons,Nat.succ.injEq,List.length_eq_zero_iff] at e
      exact ⟨a,by rw [e]⟩
  obtain ⟨u,rfl⟩ := singleton us ulen
  obtain ⟨_,a,h,cut⟩ := Openings.fromReplay (d := r) rp ⟨0,by simp⟩
  change Openings.Located _ 271 a at h
  change u.events = _ at cut
  obtain ⟨fs,good,walk,main⟩ := main_origin h
  rw [header] at main
  have middle (mode : Bool) :
      decode mode (r.tr.source mode) =
        if bl.length = 1 then
          (readSecond mode sl.h (words mode bl ++ sl.last)).bind
            (fun b => some ⟨fs,b⟩)
        else none := by
    rw [start,ite_eq_left ulen,words_cons,show words mode ([] : List (Call Statement.Main)) = [] from rfl,
      List.append_nil,cut,main,rp.calls.blakeCount]
    rfl
  have blen : bl.length = 1 := by
    rw [middle] at hit
    split at hit
    · assumption
    · contradiction
  obtain ⟨b,rfl⟩ := singleton bl blen
  obtain ⟨_,ins,_⟩ := rp.delegated _ _ _ (Submission.splitAtCall [b] ⟨0,by simp⟩)
  obtain ⟨second,origin,rd⟩ := second_origin ins
  change ∀ mode tail, readSecond mode sl.h (stream mode b.events ++ tail) = some second at rd
  have result (mode : Bool) : decode mode (r.tr.source mode) = some ⟨fs,second⟩ := by
    rw [middle,ite_eq_left blen,words_cons,show words mode ([] : List (Call Statement.Totals)) = [] from rfl,
      List.append_nil,rd]
    rfl
  rw [result] at hit
  cases hit
  exact ⟨ulen,blen,⟨a,h,good,walk,sl,u,b,m,n,k,rp,cut,origin⟩,result⟩

theorem readback (file : ReleaseStream.check wire files = some r)
    (hit : decode false r.tr.retained = some d) :
    (∃ a, Origin r d a) ∧ decode true r.a.stream = some d := by
  have v := ReleaseStream.verified file
  obtain ⟨_,_,_,_,_,_,rp⟩ := Submission.replay v.source
  obtain ⟨_,_,ok,both⟩ := replay (r := r) (enc := false) rp hit
  rw [v.full]
  exact ⟨ok,both true⟩


/-- Read the row and its payload after the *serialized* prefix. The
optional delta has its own RAW tag and a fresh block counter. -/
def preWords (pre : List VerifierReads.Entry) := pre.flatMap fun e => e.words false

def fromBytes (pre : List VerifierReads.Entry) (blocks : Nat) (extra : Bool)
    (bs : List Byte) : Words × Words × Words :=
  let ws := ((NC4.Sparse.wordsOf bs).getD []).drop (preWords pre).length
  let body := ws.drop 20
  (ws.take 20,Draws.payload blocks body,
    if extra then Draws.payload 1 (body.drop (11*blocks)) else [])

/-- Generalize the R6 fixed-width unframing to arbitrary WHIR block
counts. Tags and counters are already checked by the full wire audit. -/
private theorem payload_read (ws rest : Words) (len : ws.length = 8*n) :
    (VerifierReads.raw n ws).length = 11*n ∧
    Draws.payload n (VerifierReads.raw n ws ++ rest) = ws := by
  let data (i : Nat) := (ws.drop (8*i)).take 8
  let block (i : Nat) := [1,BitVec.ofNat 32 i,BitVec.ofNat 32 n] ++ data i
  have chunks (k : Nat) : (List.range k).flatMap data = ws.take (8*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,ih,Nat.mul_succ,List.take_add]
      simp [data]
  have parse (l : List Nat) (small : ∀ i ∈ l, i < n) :
      (l.flatMap block).length = 11*l.length ∧
      Draws.payload l.length (l.flatMap block ++ rest) = l.flatMap data := by
    induction l with
    | nil => simp [Draws.payload]
    | cons i is ih =>
      obtain ⟨size,read⟩ := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
      have lt := small i List.mem_cons_self
      have eight : (data i).length = 8 := by
        unfold data
        rw [List.length_take,List.length_drop,len]; omega
      have width : (block i).length = 11 := by simp [block,eight]
      rw [List.flatMap_cons,List.length_cons,List.length_append,width,size]
      constructor
      · omega
      rw [List.append_assoc,Draws.payload,List.drop_left' width,read,List.flatMap_cons]
      have hdrLen : [1,BitVec.ofNat 32 i,BitVec.ofNat 32 n].length = 3 := rfl
      unfold block
      rw [List.append_assoc,List.drop_left' hdrLen,List.take_left' eight]
  have h := parse (List.range n) fun i hi => List.mem_range.mp hi
  rw [List.length_range,chunks,← len,List.take_length] at h
  exact h

def Job.Recorded (j : Job) (pre : List VerifierReads.Entry) (bs : List Byte) : Prop :=
  fromBytes pre j.blocks j.extra bs =
    (0 :: j.entry.row.words,(Gkr.draw hashes j.digest j.blocks).1,
      if j.extra then List.ofFn j.next else [])

theorem recorded {entries : List VerifierReads.Entry} {mem : VerifierReads.Entry}
    (log : VerifierReads.audit entries mem bs = true) (pre post : List VerifierReads.Entry)
    (j : Job) (pos : entries = pre ++ j.entry :: post) : j.Recorded pre bs := by
  have wireEq := (VerifierReads.accounted log).2.2.2.2.1
  rw [pos,VerifierReads.wire,List.flatMap_append,List.flatMap_cons,j.serialized] at wireEq
  let payload := (Gkr.draw hashes j.digest j.blocks).1
  let tail := preWords post ++ mem.words true
  let delta := if j.extra then VerifierReads.raw 1 (List.ofFn j.next) else []
  have full : bs = bytesOf (preWords pre ++ ((0 :: j.entry.row.words) ++
      (VerifierReads.raw j.blocks payload ++ (delta ++ tail)))) := by
    rw [wireEq]; simp only [preWords,List.append_assoc,tail,delta,payload]
  have width : (0 :: j.entry.row.words).length = 20 := by
    rw [List.length_cons,(FinalizeRead.size _).1]
  obtain ⟨size,read⟩ := payload_read payload (delta ++ tail) (Whir.drawn _ _ _)
  unfold Job.Recorded fromBytes
  rw [full,NC4.Sparse.words_bytes,Option.getD_some,List.drop_left]
  dsimp only
  rw [List.take_left' width,List.drop_left' width,read,List.drop_left' size]
  by_cases h : j.extra = true
  · simp only [delta,h,ite_true]
    rw [(payload_read (List.ofFn j.next) tail (n := 1) (by rw [List.length_ofFn])).2]
  · simp only [h]; rfl


/-- A split is positional. No search by digest, nonce, or address is used. -/
def Section (pre : List VerifierReads.Entry) (jobs : List Job) (bs : List Byte) : Prop :=
  ∀ left j right, jobs = left ++ j :: right → j.Recorded (pre ++ left.map Job.entry) bs

theorem section_read {entries : List VerifierReads.Entry} {mem : VerifierReads.Entry}
    (log : VerifierReads.audit entries mem bs = true)
    (pre post : List VerifierReads.Entry) (js : List Job)
    (pos : entries = pre ++ (js.map Job.entry ++ post)) : Section pre js bs := by
  intro left j right cut
  apply recorded log _ (right.map Job.entry ++ post)
  rw [pos,cut,List.map_append,List.map_cons]
  simp only [List.append_assoc,List.cons_append]

def beforeQuery (pre : List VerifierReads.Entry) (prior : List Frame) (f : Frame) :=
  pre ++ ((prior.flatMap Frame.jobs) ++ (f.folds ++ f.ood.toList)).map Job.entry

theorem Section.queries {pre : List VerifierReads.Entry} {fs : List Frame}
    (h : Section pre (fs.flatMap Frame.jobs) bs)
    (prior : List Frame) (f : Frame) (rest : List Frame) (pos : fs = prior ++ f::rest) :
    f.query.Recorded (beforeQuery pre prior f) bs := by
  apply h _ _ (rest.flatMap Frame.jobs)
  rw [pos,List.flatMap_append,List.flatMap_cons]
  simp only [Frame.jobs,List.append_assoc,List.cons_append,List.nil_append]

/-- Index the actual RAW payload after dropping the work word. All
original ordinals occur once, including ordinals at equal addresses. -/
theorem Checked.wire_positions {f : Frame} {pre : List VerifierReads.Entry}
    (h : Checked t f) (room : f.phase.room) (log : f.query.Recorded pre bs) :
    let got := fromBytes pre f.query.blocks f.query.extra bs
    got.1 = 0 :: f.query.entry.row.words ∧
    got.2.1.length = f.phase.draws ∧
    got.2.2 = (if f.ood.isSome then List.ofFn f.query.next else []) ∧
    f.opened.map Opened.query =
      ((List.range f.phase.n).map (readQuery f.phase (got.2.1.drop 1))).mergeSort Whir.first ∧
    ((f.opened.map Opened.query).map Whir.Query.q).Perm (List.range f.phase.n) ∧
    ∀ x ∈ f.opened, x.query.raw = bitsAt f.phase (got.2.1.drop 1) x.query.q ∧
      x.query.tree = treeIndex f.phase x.query.raw := by
  obtain ⟨order,perm,_,_,each⟩ := h.positions room
  unfold Job.Recorded at log
  dsimp only
  rw [log,← f.query.padded]
  refine ⟨rfl,?_,?_,order,perm,?_⟩
  · rw [f.query.padded,Whir.drawn,h.blocks]
    simp only [Phase.room,decide_eq_true_eq] at room
    omega
  · rw [h.delta]
  · intro x hx
    obtain ⟨_,_,_,raw,tree,_⟩ := each x hx
    exact ⟨raw,tree⟩

def firstFive (c : Draws.Surround) (a : Openings.Segment) :=
  ({c with later := []} : Draws.Surround).entries a.o a.x

def beforeSecond (c : Draws.Surround) (a : Openings.Segment) (d : Both)
    (l : VerifierReads.Entry) (b : FinalizeRead.Row) :=
  firstFive c a ++ (d.firstJobs.map Job.entry ++ [l,Draws.single b])

theorem check_read (h : Openings.Located src 271 a) (good : check src d bs = true) :
    ∃ c l b, Draws.surround bs = some c ∧ c.later[29]? = some l ∧
      c.later[30]? = some b ∧ b.row.output = d.delegated.start.get ∧
      Draws.Verified (rebuild d c l b.row) bs a.o a.x ∧
      Section (firstFive c a) d.firstJobs bs ∧
      Section (beforeSecond c a d l b.row) d.secondJobs bs := by
  unfold check at good
  split at good
  · contradiction
  next c hc =>
    split at good
    · rename_i l b hl hb
      rw [Bool.and_eq_true] at good
      obtain ⟨out,checked⟩ := good
      have v := Draws.verified h checked
      refine ⟨c,l,b,hc,hl,hb,?_,v,?_,?_⟩
      · simpa only [ReadCheck.block,decide_eq_true_eq,List.ofFn_inj] using out
      · exact section_read v.log _ (l :: Draws.single b.row :: d.secondJobs.map Job.entry) _ rfl
      · apply section_read v.log _ []
        simp only [beforeSecond,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
        rfl
    · contradiction


theorem Coverage.openings {sc : Scheme} {value : Whir.Result} {fs : List Frame}
    (c : Coverage t sc value fs) :
    (fs.flatMap Frame.opened).length = sc.queries := by
  have same : fs.map (fun f => f.opened.length) = (fs.map Frame.phase).map Phase.n := by
    rw [List.map_map]
    apply List.map_congr_left
    intro f hf
    obtain ⟨h,room⟩ := c.checked f hf
    exact (h.positions room).2.2.2.1
  rw [List.length_flatMap,Scheme.queries]
  simpa only [List.map_map,Function.comp_def] using
    congrArg List.sum (same.trans (congrArg (List.map Phase.n) c.phases))

theorem Section.tail {pre : List VerifierReads.Entry} {js ks : List Job}
    (h : Section pre (js ++ ks) bs) : Section (pre ++ js.map Job.entry) ks bs := by
  intro left j right eq
  have got := h (js ++ left) j right (by rw [eq,List.append_assoc])
  rw [List.map_append,← List.append_assoc] at got
  exact got

def afterPair (pre : List VerifierReads.Entry) (b : Second) :=
  pre ++ [b.early.1.entry,b.early.2.entry]

/-- Terminal scope only. The second batch output is the starting point
of the delegated chain, not an assumption about the origin of the batch. -/
structure Aligned (r : Report) (d : Both) (a : Openings.Segment)
    (c : Draws.Surround) (l b : VerifierReads.Entry) (bs : List Byte) : Prop where
  source : Origin r d a
  expanded : decode true r.a.stream = some d
  surrounding : Draws.surround bs = some c
  lookup : c.later[29]? = some l
  batch : c.later[30]? = some b
  batchOut : b.row.output = d.delegated.start.get
  audit : Draws.Verified (rebuild d c l b.row) bs a.o a.x
  initial : Draws.Positions r.tr.retained a (Draws.read c bs)
  bridge : (Draws.read c bs).delta = List.ofFn a.r.seed
  firstCount : d.firstJobs.length = 29
  secondCount : d.secondJobs.length = 31
  laterOpenings : (d.main.flatMap Frame.opened).length = 243 ∧
    (d.delegated.phases.flatMap Frame.opened).length = 239
  firstChain : ∃ last, Linked a.r.seed d.firstJobs last
  secondChain : ∃ last, Linked d.delegated.start d.secondJobs last
  firstOffset : (firstFive c a).length = 5
  secondOffset : (beforeSecond c a d l b.row).length = 36
  firstRead : Section (firstFive c a) d.firstJobs bs
  secondRead : Section (beforeSecond c a d l b.row) d.secondJobs bs
  laterRead : Section (afterPair (beforeSecond c a d l b.row) d.delegated)
    (d.delegated.phases.flatMap Frame.jobs) bs

theorem terminal (file : ReleaseStream.check wire files = some r)
    (hit : decode false r.tr.retained = some d) (log : check r.tr.retained d bs = true) :
    ∃ a c l b, Aligned r d a c l b bs := by
  obtain ⟨⟨a,origin⟩,full⟩ := readback file hit
  have source := origin
  obtain ⟨h,main,_,_,_,_,_,_,_,_,_,del⟩ := origin
  obtain ⟨c,l,b,parse,lookup,batch,out,audit,firstRead,secondRead⟩ := check_read h log
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,early,_,sec⟩ := del
  obtain ⟨last,chain⟩ := sec.chain
  have count : d.firstJobs.length = 29 := main.count
  refine ⟨a,c,l,b,source,full,parse,lookup,batch,out,audit,Draws.positions (c := rebuild d c l b.row) h audit,?_,
    count,?_,⟨main.openings.trans validated.2.2.1,sec.openings.trans validated.2.2.2.1⟩,
    main.chain,⟨last,early.append chain⟩,rfl,?_,firstRead,secondRead,?_⟩
  · rw [h.evidence.output]
    exact audit.words.2
  · rw [Both.secondJobs,List.length_cons,List.length_cons,sec.count]
  · rw [beforeSecond,List.length_append,List.length_append,List.length_map,count]
    rfl
  · exact Section.tail (js := [d.delegated.early.1,d.delegated.early.2]) secondRead

/-- The coordinator may retain an existing R6 inspect result verbatim. -/
theorem Aligned.first {c : Draws.Surround} {l b : VerifierReads.Entry}
    {raw : Draws.WordsRead} (v : Aligned r d a c l b bs)
    (old : Draws.inspect r.tr.retained bs = some raw) :
    Draws.Positions r.tr.retained a raw ∧ raw.delta = List.ofFn a.r.seed := by
  obtain ⟨other,found,_,rfl⟩ := Draws.inspected v.source.1 old
  rw [v.surrounding] at found
  cases found
  exact ⟨v.initial,v.bridge⟩


/-- At work entry 37 (zero based), the delegated reader consumes 17
blocks after the OOD response. Its fresh block seeds the first four
folds. The 164 positions come from the very same opening history. -/
theorem Aligned.delegation {c : Draws.Surround} {l b : VerifierReads.Entry}
    (v : Aligned r d a c l b bs) :
    let sec := d.delegated
    let pre := beforeSecond c a d l b.row ++ [sec.early.1.entry]
    let got := fromBytes pre 17 true bs
    ∃ i o x groups acc,
      let st := Delegation.beginRound hashes o x
      Delegation.PreambleRead hashes o x ∧ sec.start = o.seed ∧
      sec.early = initialJobs o x ∧
      Delegation.History cache i st st.queries (Delegation.startScan st) groups acc ∧
      got.2.1 = (Gkr.draw hashes (x.querySeed hashes o) 17).1 ∧
      got.2.2 = List.ofFn st.seed ∧
      groups.map Whir.Opening.query = Delegation.ordered (got.2.1.drop 1) ∧
      ((groups.map Whir.Opening.query).map Whir.Query.q).Perm (List.range 164) ∧
      (∀ y ∈ groups, y.query.q < 164 ∧ y.query.raw = Whir.bitsAt (got.2.1.drop 1) y.query.q ∧
        y.query.tree = Delegation.treeIndex y.query.raw) ∧
      Coverage cache blake (Delegation.finish st acc) sec.phases := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,del⟩ := v.source
  obtain ⟨i,o,x,groups,acc,_,_,_,start,early,_,_,_,sh,hist,_,ord,_,_,cov⟩ := del
  have row := v.secondRead [d.delegated.early.1] d.delegated.early.2
    (d.delegated.phases.flatMap Frame.jobs) rfl
  have query : d.delegated.early.2.digest = x.querySeed hashes o := by rw [early]; rfl
  have blocks : d.delegated.early.2.blocks = 17 := by rw [early]; rfl
  have delta : d.delegated.early.2.extra = true := by rw [early]; rfl
  have fresh : d.delegated.early.2.next = (Delegation.beginRound hashes o x).seed := by
    rw [Job.next,ite_eq_left delta,query,blocks,(initial_draw hashes o x).1]
  unfold Job.Recorded at row
  rw [blocks,ite_eq_left delta,delta,query,fresh,List.map_cons,List.map_nil] at row
  rw [query] at ord
  dsimp only
  rw [row]
  refine ⟨i,o,x,groups,acc,sh,start,early,hist,rfl,rfl,ord,?_,?_,cov⟩
  · rw [ord]; exact Delegation.query_positions _
  · intro y hy
    have mem := List.mem_map_of_mem (f := Whir.Opening.query) hy
    rw [ord] at mem
    obtain ⟨lt,_,raw,tree,_⟩ := Delegation.query_data hashes _ _ mem
    exact ⟨lt,raw,tree⟩

#print axioms listen
#print axioms Linked.append
#print axioms read_job
#print axioms fold_origin
#print axioms fold_trace
#print axioms pair_read
#print axioms sample_origin
#print axioms internal_trace
#print axioms Caps.append
#print axioms rounds_trace
#print axioms coeff_origin
#print axioms finish_trace
#print axioms trace
#print axioms main_origin
#print axioms initial_draw
#print axioms delegation_origin
#print axioms second_origin
#print axioms Job.padded
#print axioms Job.serialized
#print axioms Checked.positions
#print axioms replay
#print axioms readback
#print axioms recorded
#print axioms section_read
#print axioms Section.queries
#print axioms Checked.wire_positions
#print axioms check_read
#print axioms Coverage.openings
#print axioms Section.tail
#print axioms terminal
#print axioms Aligned.first
#print axioms Aligned.delegation
end Ledger.NativeAdaptiveOracle.WhirLocal.Continuation
