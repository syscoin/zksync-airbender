import NativeWorkGkrOrigin
import NativeWorkVerifierReads

/-!
FF09 fce21ff. First Unified machine, first main stage (generated index 3).
The native log records draw_raw and iterator copies. verify_sumcheck_rounds
in verifier_generator/src/gkr/mod.rs uses commit followed by draw_digest
for its 24 challenges. That accessor in transcript/src/blake2s.rs returns
the current state without advancing or logging it. We replay the checked
expanded words between the observed boundaries. The reconstruction and
the separate correspondence needed for an external caller are explicit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrReads
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Counted (explicit_stream)
open NC4.Sidecar (Word Words Event Walk stream)
open NC4.Sparse (Byte bytesOf)
open GkrOrigin (Site Feed Packet placed)
open V33.NativeRoute.Settlement (cache)
open StageBinding (config)
open VerifierReads (Extra Entry seedOf)
open HashRead (Block)
open FreshTrials (Reply)
open NativeMemoryTrials (Draw)
open scoped Classical

/-- Raw chain input. No occurrence index is included in the key. -/
abbrev Key := Block × Words
abbrev Call := Key × Block
abbrev Past := List Call

def commits : Nat → Seed → Words → Seed
  | 0,d,_ => d
  | n+1,d,ws => commits n (Blake.hashes.chain d (ws.take 24)) (ws.drop 24)

/-- Chronological challenge calls, using the expanded verifier input.
Each commit consumes four Ext6 coefficients. No PoW word is skipped. -/
def calls : Nat → Seed → Words → List Call
  | 0,_,_ => []
  | n+1,d,ws =>
    let msg := ws.take 24
    let next := Blake.hashes.chain d msg
    ((d.get,msg),next.get) :: calls n next (ws.drop 24)

theorem count (n : Nat) (d : Seed) (ws : Words) : (calls n d ws).length = n := by
  induction n generalizing d ws with
  | zero => rfl
  | succ n ih => rw [calls,List.length_cons,ih]

/-- The ith key is fixed by the preceding commits and the next 24
expanded words. This formula also applies when two keys are equal. -/
theorem at_round (n i : Nat) (d : Seed) (ws : Words) (hi : i < n) :
    let seed := commits i d ws
    let msg := (ws.drop (24*i)).take 24
    (calls n d ws)[i]? = some ((seed.get,msg),(Blake.hashes.chain seed msg).get) := by
  induction n generalizing d ws i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      dsimp only
      rw [calls,List.getElem?_cons_succ,ih i _ _ (by omega),commits,List.drop_drop,
        Nat.mul_succ,Nat.add_comm 24]

def rawLane (b : Block) : NativeSampler.Memory.Lane :=
  fun i => (b ⟨i.val,by omega⟩).toFin

def point (b : Block) := GkrVisit.pointOf (rawLane b)

/-- Compute the request for the next marker exclusively from the
initial layer and the most recent previous commit and reply. -/
def request (s : Gkr.Layer) : Past → Gkr.Request
  | [] => (Gkr.select (config 0) s).request
  | ((_,msg),b)::older =>
    let r := point b
    let p := s.point[older.length]?.getD Ext.zero
    ⟨Ext.horner (Ext.group 4 msg) r,Gkr.equalityFactor p r⟩

def chunk (s : Gkr.Layer) (past : Past) (k : Key) : Words :=
  k.2.take (Gkr.kept (request s past))

def packets (s : Gkr.Layer) : Past → List Packet
  | [] => []
  | (k,b)::past => packets s past ++ [(chunk s past k,Array.ofFn b)]

variable {es : List Event} {ps : List Ext.Elem} {d : Seed} {q : Gkr.Request}
  {m : Gkr.EndRounds} {s : Gkr.Layer} {prior : Nat}

private theorem take_kept (q : Gkr.Request) (ws : Words) (len : ws.length = Gkr.kept q) :
    (StageBinding.expand q ws).take (Gkr.kept q) = ws := by
  rw [← len,StageBinding.expand]
  split
  · exact List.take_length
  · exact List.take_left

private theorem request_cons (s : Gkr.Layer) (past : Past) (p : Ext.Elem) (ps : List Ext.Elem)
    (atPt : s.point.drop past.length = p::ps) (d : Seed) (msg : Words) :
    let next := Blake.hashes.chain d msg
    request s (((d.get,msg),next.get)::past) = (Gkr.step Blake.hashes d p msg).2.2 := by
  have pos : s.point[past.length]? = some p := by
    have h := congrArg List.head? atPt
    simpa only [List.head?_drop,List.head?_cons] using h
  dsimp only
  rw [request,pos,Option.getD_some]
  have pt : point (Blake.hashes.chain d msg).get =
      Ext.get ((List.ofFn (Blake.hashes.chain d msg)).map reduceRaw) 0 := GkrVisit.raw_point _
  rw [pt]
  rfl

private theorem compress_size (h m : Array UInt32) (n : Nat) (last : Bool) :
    (Blake.compress h m n last).size = 8 := by
  cases last <;> simp only [Blake.compress,Id.run,Bind.bind,Pure.pure,Array.size_ofFn,
    Bool.false_eq_true,↓reduceIte]

private theorem fold_size (l : List Nat) (a : Array UInt32)
    (f : Array UInt32 → Nat → Array UInt32)
    (start : a.size = 8) (step : ∀ s j, (f s j).size = 8) :
    (l.foldl f a).size = 8 := by
  induction l generalizing a with
  | nil => exact start
  | cons j js ih => exact ih _ (step a j)

theorem chain_size (d : Seed) (ws : Words) :
    (Blake.hashes.chain d ws).words.size = 8 := by
  simp only [Blake.hashes,Blake.absorb,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  simp only [Id.run,Bind.bind,Pure.pure,Array.size_map]
  apply fold_size
  · exact Array.size_ofFn
  · intros
    exact compress_size ..

private theorem array_of_seed (d : Seed) (size : d.words.size = 8) :
    Array.ofFn d.get = d.words := by
  apply Array.ext
  · rw [Array.size_ofFn,size]
  intro j _ hj
  rw [Array.getElem_ofFn,Seed.get,Array.getElem?_eq_getElem hj,Option.getD_some]

attribute [local irreducible] Blake.hashes

/-- Read exactly the expanded round transcript. Any continuation is
permitted. The resulting list of challenges is the verifier's point. -/
theorem commits_walk
    (w : Walk cache (Gkr.rounds Blake.hashes ps d q NC4.Sidecar.Plan.done) es m)
    (tail : Words) :
    let ws := stream true es ++ tail
    commits ps.length d ws = m.seed ∧
    (calls ps.length d ws).map (fun c => point c.2) = m.point ∧
    ws.drop (24*ps.length) = tail := by
  induction ps generalizing d q es m with
  | nil =>
    rw [Gkr.rounds] at w
    cases w
    exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [Gkr.rounds] at w
    obtain ⟨front,_,rfl,_,_,len,next⟩ := StageBinding.coefficient_reads w
    obtain ⟨_,after⟩ := splitGuard next
    obtain ⟨last,part,_,rfl,more,finish⟩ := Gkr.Generated.isolate _ _ _ _ after
    cases finish
    obtain ⟨endEq,points,rest⟩ := ih more
    dsimp only
    rw [List.append_nil,stream_cat,List.append_assoc,List.length_cons,commits,calls,
      List.take_left' len,List.drop_left' len,Nat.mul_succ,Nat.add_comm _ 24,
      ← List.drop_drop,List.drop_left' len,List.map_cons]
    exact ⟨endEq,congrArg₂ List.cons (GkrVisit.raw_point _) points,rest⟩

/-- The raw (seed, message) keys and their eight returned words
reconstruct the indexed compact packets, including inferred tails.
The prior log is newest first. No current answer is used by chunk. -/
theorem packets_walk (s : Gkr.Layer)
    (w : Walk cache (Gkr.rounds Blake.hashes ps d q NC4.Sidecar.Plan.done) es m)
    (past : Past) (pos : s.point.drop past.length = ps) (req : request s past = q)
    (wide compact : Words) :
    packets s ((calls ps.length d (stream true es ++ wide)).reverse ++ past) =
      packets s past ++ (GkrOrigin.play ps d q (stream false es ++ compact)).packets := by
  induction ps generalizing d q es m past with
  | nil =>
    rw [Gkr.rounds] at w
    cases w
    simp only [List.length_nil,calls,List.reverse_nil,List.nil_append,GkrOrigin.play,List.append_nil]
  | cons p ps ih =>
    rw [Gkr.rounds] at w
    obtain ⟨front,_,rfl,len,full,big,next⟩ := StageBinding.coefficient_reads w
    obtain ⟨_,after⟩ := splitGuard next
    obtain ⟨last,part,_,rfl,more,finish⟩ := Gkr.Generated.isolate _ _ _ _ after
    cases finish
    let msg := stream true front
    let out := Blake.hashes.chain d msg
    let k : Key := (d.get,msg)
    have nextPos : s.point.drop ((k,out.get)::past).length = ps := by
      rw [List.length_cons,← List.drop_drop,pos,List.drop_succ_cons,List.drop_zero]
    have got : chunk s past k = stream false front := by
      change msg.take (Gkr.kept (request s past)) = _
      rw [req,show msg = _ from full,take_kept q _ len]
    have step := ih more ((k,out.get)::past) nextPos (request_cons s past p ps pos d msg)
    rw [List.append_nil,stream_cat,stream_cat,List.append_assoc,List.append_assoc,
      List.length_cons,calls,List.take_left' big,List.drop_left' big,List.reverse_cons,
      List.append_assoc,List.singleton_append,GkrOrigin.play,List.take_left' len,
      List.drop_left' len,← full]
    rw [step,packets,got,array_of_seed out (chain_size d msg),List.append_assoc,
      List.singleton_append]
    rfl

/-- An external trace chooses an occurrence solely from older calls
and the current key. Only the two residual words may consult its
returned value. Unselected keys stay in the actual log for eligibility. -/
structure Route (J : Type) where
  select : Log J → J → Option Key
  suffix : J → Reply Draw → Fin 2 → Word

variable {J : Type}

def block (r : Route J) (k : J) (v : Reply Draw) : Block :=
  fun i => if h : i.val < 6 then BitVec.ofFin (v.2.2.2 ⟨i.val,h⟩)
    else r.suffix k v ⟨i.val-6,by omega⟩

def project (r : Route J) : Log J → Past
  | [] => []
  | (k,v)::h =>
    match r.select h k with
    | none => project r h
    | some key => (key,block r k v) :: project r h

def feed (r : Route J) (pre : Words) (s : Gkr.Layer) : Feed J where
  beginTape _ _ := pre
  marked h k := (r.select h k).map (chunk s (project r h))
  suffix := r.suffix

theorem routed (r : Route J) (pre : Words) (s : Gkr.Layer) (h : Log J) :
    let u := feed r pre s
    (GkrOrigin.visits u h).map (GkrOrigin.observed u) = packets s (project r h) := by
  induction h with
  | nil => rfl
  | cons z h ih =>
    obtain ⟨k,v⟩ := z
    dsimp only at ih ⊢
    rw [GkrOrigin.visits,project]
    cases e : r.select h k with
    | none =>
      simp only [feed,e,Option.map_none]
      exact ih
    | some key =>
      have tag : (feed r pre s).marked h k = some (chunk s (project r h) key) := by
        simp only [feed,e,Option.map_some]
      rw [tag]
      simp only [List.map_append,List.map_cons,List.map_nil,ih,packets]
      rfl

/-- A deterministic representation for the eight digest words. The
unused fields of Reply carry no claim about a work or memory trial. -/
def answer (b : Block) : Reply Draw :=
  ((0,[],[]),0,(fun _ i => (b ⟨i.val+2,by omega⟩).toFin),rawLane b)

def localRoute : Route Key where
  select _ k := some k
  suffix _ v i := BitVec.ofFin (v.2.2.1 0 ⟨i.val+4,by omega⟩)

def encode (a : Past) : Log Key := a.map fun c => (c.1,answer c.2)

theorem encoded (a : Past) : project localRoute (encode a) = a := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    obtain ⟨k,b⟩ := c
    change (k,block localRoute k (answer b)) :: project localRoute (encode a) = _
    have same : block localRoute k (answer b) = b := by
      funext i
      fin_cases i <;> rfl
    rw [same,ih]

variable {wire : V33.Guest.Buf} {files : ReleaseStream.Files} {report : ReleaseStream.Report}

/-- No entry-layer data are taken from the proposed reply trace. -/
def history (a : GkrOrigin.Entry) (expanded : Words) : Past :=
  (calls 24 a.compressed.layer.seed (expanded.drop 10499)).reverse

def window (x : Site es prior) : Words :=
  stream true x.cut.front ++ stream true x.suffix

def ordered (x : Site es prior) := calls 24 x.cut.s.seed (window x)

theorem coordinates (x : Site es prior) :
    (ordered x).length = 24 ∧
    (ordered x).map (fun c => point c.2) = x.cut.post.point ∧
    commits 24 x.cut.s.seed (window x) = x.cut.last.seed ∧
    (window x).drop 576 = stream true x.suffix := by
  have h := commits_walk x.cut.gate.transcript (stream true x.suffix)
  rw [x.cut.gate.inputPoint] at h
  refine ⟨count ..,?_,h.1,h.2.2⟩
  rw [x.cut.gate.next]
  exact h.2.1

theorem ordered_packets (x : Site es prior) :
    packets x.cut.s (ordered x).reverse = x.calls.packets := by
  have e := packets_walk x.cut.s x.cut.gate.transcript [] rfl rfl
    (stream true x.suffix) (stream false x.suffix)
  rw [x.cut.gate.inputPoint,List.append_nil,packets,List.nil_append] at e
  exact e

theorem feed_from_calls (x : Site report.tr.events prior)
    (ok : ReleaseStream.check wire files = some report) (r : Route J) (h : Log J)
    (link : project r h = (ordered x).reverse) :
    GkrOrigin.checkFeed (feed r x.pre x.cut.s) h prior wire = true := by
  let u := feed r x.pre x.cut.s
  have same := routed r x.pre x.cut.s h
  rw [link,ordered_packets] at same
  rw [GkrOrigin.feed_eq x ok]
  change placed u h x.pre x.calls.packets = true
  change (GkrOrigin.visits u h).map (GkrOrigin.observed u) = x.calls.packets at same
  unfold placed
  cases l : GkrOrigin.visits u h with
  | nil =>
    have n := congrArg List.length same
    rw [l,List.map_nil,List.length_nil,(GkrOrigin.replay_stage x).2.1] at n
    contradiction
  | cons a vs =>
    rw [l] at same
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true rfl,decide_eq_true same⟩

/-- Closed local reconstruction. The global caller need only identify
the ordered raw chain inputs and eight-word results as in feed_from_calls.
No Origin, placed or checkFeed assumption is required. -/
theorem reconstructed (x : Site report.tr.events prior)
    (ok : ReleaseStream.check wire files = some report) (cols : GkrOrigin.Columns) :
    let h := encode (ordered x).reverse
    let u := feed localRoute x.pre x.cut.s
    GkrOrigin.checkFeed u h prior wire = true ∧
    StageBinding.Origin (GkrOrigin.reader prior cols u) h x.cut.s (GkrOrigin.terms x.cut.s cols) ∧
    StageBinding.checkWire (config 0) x.cut.s (GkrOrigin.reader prior cols u)
      h wire x.pre.length = true := by
  have yes := feed_from_calls x ok localRoute _ (encoded _)
  refine ⟨yes,?_⟩
  rw [GkrOrigin.feed_eq x ok] at yes
  exact GkrOrigin.bind_wire x cols ok yes

/-- One recorded raw draw after the coefficient commits and opening
commit of a generated layer. Raw block counts differ on the two paths. -/
structure Span where
  rounds : Nat
  words : Nat
  blocks : Nat

def reduction (x : Nat × Nat) : Span := ⟨x.2,120,2⟩
def mainSpan (c : Gkr.Config) : Span := ⟨24,c.count,1⟩

def scan : List Span → Seed → Words → List Extra
  | [],_,_ => []
  | c::cs,d,ws =>
    let rest := ws.drop (24*c.rounds)
    let start := Blake.hashes.chain (commits c.rounds d ws) (rest.take c.words)
    ⟨c.blocks,start.get⟩ ::
      scan cs (Gkr.draw Blake.hashes start c.blocks).2 (rest.drop c.words)

def resume (d : Seed) : List Extra → Seed
  | [] => d
  | e::es => resume (Gkr.draw Blake.hashes (seedOf e.start) e.count).2 es

theorem scan_counts (cs : List Span) (d : Seed) (ws : Words) :
    (scan cs d ws).map Extra.count = cs.map Span.blocks := by
  induction cs generalizing d ws with
  | nil => rfl
  | cons c cs ih => rw [scan,List.map_cons,List.map_cons,ih]

theorem seed_get (b : Block) : (seedOf b).get = b := by
  funext i
  simp only [seedOf,Seed.get,List.getElem?_toArray,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some]

private theorem seed_chain (d : Seed) (xs : Words) :
    seedOf (Blake.hashes.chain d xs).get = Blake.hashes.chain d xs := by
  have eq := array_of_seed _ (chain_size d xs)
  rw [seedOf,List.toArray_ofFn,eq]

theorem resume_append (xs ys : List Extra) (d : Seed) :
    resume d (xs ++ ys) = resume (resume d xs) ys := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,resume,resume,ih]

private theorem scan_step
    (w : Walk cache (Gkr.rounds Blake.hashes ps d q NC4.Sidecar.Plan.done) es m)
    (xs ws : Words) (n k b : Nat) (nEq : ps.length = n) (sz : xs.length = k)
    (more : List Span) :
    scan (⟨n,k,b⟩::more) d (stream true es ++ (xs ++ ws)) =
      ⟨b,(Blake.hashes.chain m.seed xs).get⟩ ::
      scan more (Gkr.draw Blake.hashes (Blake.hashes.chain m.seed xs) b).2 ws := by
  obtain ⟨eq,_,rest⟩ := commits_walk w (xs ++ ws)
  rw [nEq] at eq rest
  simp only [scan,eq,rest,List.take_left' sz,List.drop_left' sz]

/-- Every two-block compression draw, including its first seed, is
obtained from the checked intervening 24-word commits and 120-word
openings. There is no starting digest supplied per layer. -/
theorem reductions {pairs : List (Nat × Nat)} {z : Gkr.Segment}
    {k : Gkr.Segment → NC4.Sidecar.Plan Gkr.Segment}
    (keep : ∀ y, ∀ events, Walk cache (k y) events z → events = [] ∧ z.layer = y.layer)
    (w : Walk cache (Gkr.layers Blake.hashes pairs s k) es z) (tail : Words) :
    resume s.seed (scan (pairs.map reduction) s.seed (stream true es ++ tail)) = z.layer.seed := by
  induction pairs generalizing es s k with
  | nil =>
    rw [Gkr.layers] at w
    obtain ⟨_,layer⟩ := keep _ _ w
    rw [layer]
    rfl
  | cons pair rest ih =>
    obtain ⟨i,n⟩ := pair
    rw [Gkr.layers,Gkr.layer] at w
    obtain ⟨guard,rounds⟩ := splitGuard w
    rw [beq_iff_eq] at guard
    obtain ⟨m,front,_,rfl,trace,fields⟩ := Gkr.Generated.isolate _ _ _ _ rounds
    obtain ⟨vals,_,len,_,rfl,gate⟩ := fields_iff.mp fields
    obtain ⟨_,later⟩ := splitGuard gate
    have result := ih (k:=fun r => k ⟨r.layer,m.calls ++ r.calls⟩)
      (fun r _ h => keep ⟨r.layer,m.calls ++ r.calls⟩ _ h) later
    rw [List.map_cons,reduction,stream_cat,stream_cat,explicit_stream,List.append_assoc,
      List.append_assoc,scan_step trace vals _ n 120 2 guard len,resume,seed_chain]
    exact result

variable {ctx : Gkr.Generated.Context} {c : Gkr.Config} {xs ys : Words} {post : Gkr.Layer}

theorem main_step
    (gate : Gkr.Generated.Checked cache Blake.hashes ctx c s es m xs ys post)
    (tail : Words) (more : List Span) :
    scan (mainSpan c :: more) s.seed (stream true es ++ ((xs ++ ys) ++ tail)) =
      ⟨1,post.seed.get⟩ :: scan more post.seed tail := by
  have size : (xs ++ ys).length = c.count := by
    rw [List.length_append,gate.regular,gate.extra,Gkr.Config.count,Nat.add_mul]
  rw [mainSpan,scan_step gate.transcript (xs ++ ys) _ 24 c.count 1 gate.inputPoint size,
    gate.next]
  rfl

/-- The last of the four recorded single-block draws yields the
same seed as the final checked generated layer. -/
theorem main_chain {cs : List Gkr.Config} {z : Gkr.Segment}
    (chain : Gkr.Generated.Chain cache Blake.hashes ctx cs s es z) (tail : Words) :
    resume s.seed (scan (cs.map mainSpan) s.seed (stream true es ++ tail)) = z.layer.seed := by
  induction chain with
  | empty => rfl
  | @step c s front m xs ys post cs rest last gate more ih =>
    have eq : seedOf post.seed.get = post.seed := by
      rw [gate.next]
      exact seed_chain _ _
    rw [List.map_cons,stream_cat,stream_cat,explicit_stream,List.append_assoc,List.append_assoc,
      main_step gate,resume,eq]
    exact ih

/-- The offsets are in the expanded LE32 file. The first raw batch
starts from the 160 evaluations committed after the lookup draw. -/
def headSeed (hdr : Words) (b : Batch) := b.nextSeed Blake.hashes hdr

def reductionsOf (hdr : Words) (b : Batch) (ws : Words) :=
  scan (Gkr.schedule.map reduction)
    (Gkr.initial Blake.hashes (headSeed hdr b) b.evals).seed (ws.drop 1619)

def startOf (hdr : Words) (b : Batch) (ws : Words) :=
  resume (Gkr.initial Blake.hashes (headSeed hdr b) b.evals).seed (reductionsOf hdr b ws)

def mainsOf (hdr : Words) (b : Batch) (ws : Words) :=
  scan (Gkr.stages.map mainSpan) (startOf hdr b ws) (ws.drop 10499)

def whirSeed (hdr : Words) (b : Batch) (ws : Words) :=
  resume (startOf hdr b ws) (mainsOf hdr b ws)

/-- Build observation zero and all 50 following raw block records.
In particular, none of the 25 Extra inputs come from the reader file. -/
def expected (hdr : Words) (b : Batch) (ws : Words) : Entry :=
  let row : FinalizeRead.Row :=
    ⟨(Blake.hashes.hash (b.init.message hdr)).get,atWord b.nonce 0,atWord b.nonce 1,
      5,(b.powSeed Blake.hashes hdr).get⟩
  ⟨row,2,⟨4,(headSeed hdr b).get⟩ :: (reductionsOf hdr b ws ++ mainsOf hdr b ws)⟩

theorem chunks (hdr : Words) (b : Batch) (ws : Words) :
    (expected hdr b ws).chunks = [2,4] ++ List.replicate 20 2 ++ List.replicate 4 1 := by
  simp only [Entry.chunks,expected,List.map_cons,List.map_append,reductionsOf,mainsOf,scan_counts]
  rfl

theorem start_eq (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499) :
    startOf x.header x.batch report.a.stream = x.cut.s.seed ∧
    report.a.stream.drop 10499 = window x := by
  have streamEq := (GkrOrigin.tape x ok).2
  have part := streamEq
  rw [x.startAt,GkrOrigin.lead,stream_cat] at part
  have len := atMain
  rw [x.startAt,GkrOrigin.lead,stream_cat,List.length_append,x.expanded] at len
  have size : (stream true (x.header.map Event.explicit ++ x.previous ++
      x.batch.reads.map Event.explicit)).length = 1619 := by omega
  have step := reductions (fun _ _ h => by cases h; exact ⟨rfl,rfl⟩)
    x.reductions (window x)
  constructor
  · rw [startOf,reductionsOf,part,List.append_assoc,List.drop_left' size,x.layer]
    exact step
  · rw [streamEq,List.drop_left' atMain]
    rfl

theorem first_draw (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499) :
    mainsOf x.header x.batch report.a.stream =
      ⟨1,x.cut.post.seed.get⟩ ::
        scan ((Gkr.stages.drop 1).map mainSpan) x.cut.post.seed (stream true x.cut.rest) := by
  obtain ⟨start,rest⟩ := start_eq x ok atMain
  rw [mainsOf,start,rest,window,GkrOrigin.Site.suffix,stream_cat,explicit_stream]
  exact main_step x.cut.gate _ _

/-- Exact handoff at the end of the four checked main stages, before
the first WHIR work verification on this layout. -/
theorem handoff (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499) :
    ∃ portion stop final, x.cut.rest = portion ++ stop ∧
      Gkr.Generated.Chain cache Blake.hashes (Gkr.Generated.derive x.header x.batch)
        (Gkr.stages.drop 1) x.cut.post portion final ∧
      whirSeed x.header x.batch report.a.stream = final.layer.seed := by
  obtain ⟨portion,stop,final,split,more⟩ := x.continuation
  refine ⟨portion,stop,final,split,more,?_⟩
  have back : seedOf x.cut.post.seed.get = x.cut.post.seed := by
    rw [x.cut.gate.next]
    exact seed_chain _ _
  rw [whirSeed,first_draw x ok atMain,resume,back,split,stream_cat]
  exact main_chain more _

theorem reconstructed_input (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499) :
    let ws := report.a.stream
    calls 24 (startOf x.header x.batch ws) (ws.drop 10499) = ordered x ∧
    (GkrOrigin.enter 0 report.tr.retained).map (fun a => history a ws) =
      some (ordered x).reverse := by
  obtain ⟨start,rest⟩ := start_eq x ok atMain
  have compact := Option.some.inj
    ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified ok).source.1).1.symm.trans
      (GkrOrigin.tape x ok).1)
  dsimp only
  rw [start,rest,compact,GkrOrigin.recover,Option.map_some,history,rest,ordered,x.layer]
  exact ⟨rfl,rfl⟩

private theorem packets_size (s : Gkr.Layer) (p : Past) :
    (packets s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨k,b⟩ := c
    rw [packets,List.length_append,ih,List.length_cons]
    rfl

private theorem packets_left (s : Gkr.Layer) (a b : List Call) :
    ∃ rest, packets s (a ++ b).reverse = packets s a.reverse ++ rest := by
  induction b using List.reverseRecOn with
  | nil => exact ⟨[],by rw [List.append_nil,List.append_nil]⟩
  | append_singleton b c ih =>
    obtain ⟨k,v⟩ := c
    obtain ⟨rest,h⟩ := ih
    rw [← List.append_assoc,List.reverse_append,List.reverse_singleton,List.singleton_append,
      packets,h,List.append_assoc]
    exact ⟨_,rfl⟩

private theorem packet_prefix (s : Gkr.Layer) (a : List Call) (i : Nat) :
    (packets s a.reverse).take i = packets s (a.take i).reverse := by
  by_cases le : i ≤ a.length
  · obtain ⟨rest,h⟩ := packets_left s (a.take i) (a.drop i)
    rw [List.take_append_drop] at h
    rw [h,List.take_left' (by rw [packets_size,List.length_reverse,List.length_take,
      Nat.min_eq_left le])]
  · rw [List.take_of_length_le (by rw [packets_size,List.length_reverse]; omega),
      List.take_of_length_le (by omega)]

private theorem flat_take (a : List Packet) (i : Nat) :
    let xs := a.take i
    let n := ((a.map (fun c => c.1.length)).take i).sum
    (xs.flatMap Prod.fst).length = n ∧
    xs.flatMap Prod.fst = (a.flatMap Prod.fst).take n := by
  have len : ((a.take i).flatMap Prod.fst).length =
      ((a.map (fun c => c.1.length)).take i).sum := by
    rw [List.length_flatMap,← List.map_take]
  have total : a.flatMap Prod.fst =
      (a.take i).flatMap Prod.fst ++ (a.drop i).flatMap Prod.fst := by
    rw [← List.flatMap_append,List.take_append_drop]
  exact ⟨len,by rw [total,List.take_left' len]⟩

/-- Before reply i the accumulated compact prefix has exactly the
verifier's previous words. Its length uses the actual sequence of
normalization decisions, never a blanket 18-word assumption. -/
theorem prefixes (x : Site es prior) (i : Nat) :
    let past := ((ordered x).take i).reverse
    let used := Gkr.expense (x.cut.last.calls.take i)
    let raw := (packets x.cut.s past).flatMap Prod.fst
    raw.length = used ∧ raw = (stream false x.cut.front).take used ∧
      (x.pre ++ raw).length = x.pre.length + used := by
  obtain ⟨_,_,whole,lens,_⟩ := GkrOrigin.replay_stage x
  have eq := flat_take x.calls.packets i
  dsimp only at eq ⊢
  rw [whole,lens,← List.map_take,← ordered_packets x,packet_prefix] at eq
  exact ⟨eq.1,eq.2,by rw [List.length_append,eq.1]; rfl⟩

theorem indexed (x : Site es prior) (i : Fin 24) :
    let past := ((ordered x).take i.val).reverse
    let seed := commits i.val x.cut.s.seed (window x)
    let msg := ((window x).drop (24*i.val)).take 24
    let key : Key := (seed.get,msg)
    let answer := Blake.hashes.chain seed msg
    x.calls.packets[i.val]? = some (chunk x.cut.s past key,answer.words) ∧
      x.cut.post.point[i.val]? = some (point answer.get) := by
  have atKey := at_round 24 i.val x.cut.s.seed (window x) i.isLt
  change (ordered x)[i.val]? = _ at atKey
  have pkt := packet_prefix x.cut.s (ordered x) (i.val + 1)
  rw [ordered_packets,List.take_add_one,List.take_add_one,atKey,Option.toList_some,
    List.reverse_append,List.reverse_singleton,List.singleton_append,packets,
    array_of_seed _ (chain_size _ _),← packet_prefix,ordered_packets] at pkt
  have one := List.append_cancel_left pkt
  dsimp only
  constructor
  · cases e : x.calls.packets[i.val]? with
    | none => rw [e] at one; contradiction
    | some p =>
      rw [e,Option.toList_some,List.cons.injEq] at one
      exact congrArg some one.1
  · rw [← (coordinates x).2.1,List.getElem?_map,atKey,Option.map_some]

private theorem draw_length (n : Nat) (s : Seed) :
    (Gkr.draw Blake.hashes s n).1.length = 8*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Gkr.draw,List.length_append,List.length_ofFn]
    by_cases h : n = 0
    · subst n; rfl
    · rw [ite_eq_right h,ih,Nat.mul_succ,Nat.add_comm]

private theorem raw_length (n : Nat) (ws : Words) (len : ws.length = 8*n) :
    (VerifierReads.raw n ws).length = 11*n := by
  have size (k : Nat) (h : k ∈ List.range n) :
      ([1,BitVec.ofNat 32 k,BitVec.ofNat 32 n] ++ (ws.drop (8*k)).take 8).length = 11 := by
    rw [List.length_append,List.length_take,List.length_drop,len]
    rw [List.mem_range] at h
    rw [Nat.min_eq_left (by omega)]
    rfl
  rw [VerifierReads.raw,List.length_flatMap]
  have eq := List.map_congr_left size
  rw [eq,List.map_const',List.length_range,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

private theorem extra_length (xs : List Extra) :
    (xs.flatMap Extra.words).length = 11 * (xs.map Extra.count).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,Extra.words,raw_length _ _ (draw_length ..),
      List.map_cons,List.sum_cons,Nat.mul_add]

private theorem body_length (e : Entry) : (e.body false).length = 20 + 11*e.first := by
  simp only [Entry.body,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_append,
    (FinalizeRead.size e.row).1,Entry.padded,raw_length _ _ (draw_length ..)]
  omega

private theorem bytes_length (ws : Words) : (bytesOf ws).length = 4*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem pair_words (b : Block) :
    (Extra.mk 2 b).words =
      [1,0,2] ++ List.ofFn b ++ [1,1,2] ++
        List.ofFn (Blake.hashes.hash (List.ofFn b)).get := by
  simp only [Extra.words,Gkr.draw,seed_get,VerifierReads.raw,
    List.range_succ,List.range_zero,List.append_nil,List.nil_append,List.cons_append,
    List.flatMap_cons,List.flatMap_nil,Nat.mul_zero,Nat.mul_one,List.drop_zero,
    List.take_left' (List.length_ofFn (f:=b)),List.drop_left' (List.length_ofFn (f:=b)),
    List.append_assoc]
  rfl

theorem single_words (b : Block) :
    (Extra.mk 1 b).words = [1,0,1] ++ List.ofFn b := by
  simp only [Extra.words,Gkr.draw,seed_get,VerifierReads.raw,
    List.range_succ,List.range_zero,List.append_nil,List.nil_append,List.cons_append,
    List.flatMap_cons,List.flatMap_nil,Nat.mul_zero,List.drop_zero,
    List.take_left' (List.length_ofFn (f:=b))]
  rfl

private theorem last_pair (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499) :
    ∃ xs b, reductionsOf x.header x.batch report.a.stream = xs ++ [⟨2,b⟩] ∧
      xs.map Extra.count = List.replicate 19 2 ∧
      Blake.hashes.hash (List.ofFn b) = x.cut.s.seed := by
  have size : (reductionsOf x.header x.batch report.a.stream).map Extra.count =
      List.replicate 20 2 := by
    rw [reductionsOf,scan_counts]
    rfl
  have start := (start_eq x ok atMain).1
  unfold startOf at start
  cases h : reductionsOf x.header x.batch report.a.stream using List.reverseRecOn with
  | nil => rw [h] at size; contradiction
  | append_singleton xs e =>
    obtain ⟨n,b⟩ := e
    rw [h,List.map_append,List.map_singleton] at size
    change xs.map Extra.count ++ [n] = List.replicate 19 2 ++ [2] at size
    have back := congrArg List.getLast? size
    simp only [List.getLast?_concat,Option.some.injEq] at back
    subst n
    rw [h,resume_append,resume,resume] at start
    refine ⟨xs,b,rfl,List.append_cancel_right size,?_⟩
    change Blake.hashes.hash (List.ofFn (seedOf b).get) = _ at start
    rw [seed_get] at start
    exact start

/-- Records 45, 46 and 47 (zero based) at byte offsets 2016,
2060 and 2104. The middle payload gives the seed before round zero.
The third payload is after the 24 commits and the 96 words encoding 16 openings. -/
theorem boundaries (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499)
    {rest : List Entry} {mem : Entry} {bs : List Byte}
    (log : VerifierReads.audit
      (expected x.header x.batch report.a.stream :: rest) mem bs = true) :
    ∃ b : Block,
      x.cut.s.seed = Blake.hashes.hash (List.ofFn b) ∧
      (bs.drop 2016).take 132 =
        bytesOf ([1,0,2] ++ List.ofFn b ++ [1,1,2] ++ List.ofFn x.cut.s.seed.get ++
          [1,0,1] ++ List.ofFn x.cut.post.seed.get) := by
  obtain ⟨xs,b,red,sz,link⟩ := last_pair x ok atMain
  let e := expected x.header x.batch report.a.stream
  let first : Extra := ⟨4,(headSeed x.header x.batch).get⟩
  let pre := e.body false ++ (first::xs).flatMap Extra.words
  let middle := (Extra.mk 2 b).words ++ (Extra.mk 1 x.cut.post.seed.get).words
  have left : (bytesOf pre).length = 2016 := by
    rw [bytes_length,List.length_append,body_length,extra_length,List.map_cons,sz]
    rfl
  have mid : (bytesOf middle).length = 132 := by
    rw [bytes_length,List.length_append,Extra.words,Extra.words,raw_length _ _ (draw_length ..),
      raw_length _ _ (draw_length ..)]
    rfl
  have r := VerifierReads.located log [] rest e rfl
  let more := scan ((Gkr.stages.drop 1).map mainSpan) x.cut.post.seed (stream true x.cut.rest)
  have eq : e.rest = first :: ((xs ++ [⟨2,b⟩]) ++ (⟨1,x.cut.post.seed.get⟩ :: more)) := by
    dsimp only [e,expected]
    rw [red,first_draw x ok atMain]
  rw [eq] at r
  have frame : ∃ tail, bs = bytesOf pre ++ (bytesOf middle ++ tail) := by
    refine ⟨bytesOf (more.flatMap Extra.words ++ rest.flatMap (fun z => z.words false) ++
      mem.words true),?_⟩
    rw [r]
    simp only [pre,middle,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,
      List.nil_append,List.append_nil,bytesOf,List.append_assoc]
  obtain ⟨tail,eq⟩ := frame
  refine ⟨b,link.symm,?_⟩
  rw [eq,List.drop_left' left,List.take_left' mid]
  simp only [middle,pair_words,single_words,link,List.append_assoc]

/-- On the pinned Unified / BLAKE2s terminal schedule the next row is
the first WHIR work check. Supply only the remaining reader entries.
The original audit reserializes and compares the entire byte stream. -/
def audit (hdr : Words) (b : Batch) (ws : Words) (next : Entry) (later : List Entry)
    (mem : Entry) (bs : List Byte) : Bool :=
  VerifierReads.audit (expected hdr b ws :: next :: later) mem bs &&
    decide (List.ofFn next.row.seed = List.ofFn (whirSeed hdr b ws).get)

def check (wire : V33.Guest.Buf) (files : ReleaseStream.Files)
    (next : Entry) (later : List Entry) (mem : Entry) (bs : List Byte) :
    Option ReleaseStream.Report := do
  let r ← ReleaseStream.check wire files
  let a ← GkrOrigin.enter 0 r.tr.retained
  if audit a.header a.batch r.a.stream next later mem bs then some r else none

variable {next mem : Entry} {later : List Entry} {bs : List Byte}

/-- Common replay suffices. Registration and table authentication
are deliberately outside this deterministic transcript result. -/
theorem checked (ok : check wire files next later mem bs = some report) :
    ReleaseStream.check wire files = some report ∧ later.length = 65 ∧
    ∃ x : Site report.tr.events 0, (stream true x.cut.pre).length = 10499 ∧
      VerifierReads.audit (expected x.header x.batch report.a.stream :: next :: later)
        mem bs = true ∧
      next.row.seed = (whirSeed x.header x.batch report.a.stream).get := by
  simp only [check,Bind.bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq,audit,Bool.and_eq_true,
    decide_eq_true_eq,List.ofFn_inj] at ok
  obtain ⟨r,common,a,entered,⟨full,matchSeed⟩,rfl⟩ := ok
  obtain ⟨x,_,pos,_,_,got,_⟩ := GkrOrigin.first_site common
  have len := (VerifierReads.accounted full).1
  rw [List.length_cons,List.length_cons] at len
  rw [got] at entered
  cases Option.some.inj entered
  exact ⟨common,by omega,x,pos,full,matchSeed⟩

/-- Payload of the second block in the final compression draw and
the following single-block draw. The surrounding audit checks the
two tags, indices and counts along with the rest of the file. -/
def anchors (data : List Byte) : Option (Seed × Seed) := do
  let w ← NC4.Sparse.wordsOf ((data.drop 2016).take 132)
  return (⟨((w.drop 14).take 8).toArray⟩,⟨(w.drop 25).toArray⟩)

/-- The last eight words copied before the main stage. Offset 2072
is the last compression block's payload after its three-word header.
This decoder does not inspect the subsequent batching draw. -/
def preSeed (data : List Byte) : Option Seed :=
  (NC4.Sparse.wordsOf ((data.drop 2072).take 32)).map (fun ws => ⟨ws.toArray⟩)

theorem preSeed_eq (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499)
    (log : VerifierReads.audit
      (expected x.header x.batch report.a.stream :: next :: later) mem bs = true) :
    preSeed bs = some (seedOf x.cut.s.seed.get) := by
  obtain ⟨b,_,eq⟩ := boundaries x ok atMain log
  have slice : (bs.drop 2072).take 32 = (((bs.drop 2016).take 132).drop 56).take 32 := by
    rw [List.drop_take,List.drop_drop,List.take_take]
    rfl
  let tag : Words := [1,0,2] ++ List.ofFn b ++ [1,1,2]
  have plen : (bytesOf tag).length = 56 := by
    rw [bytes_length]
    simp [tag]
  have blen : (bytesOf (List.ofFn x.cut.s.seed.get)).length = 32 := by
    rw [bytes_length,List.length_ofFn]
  let tail : Words := [1,0,1] ++ List.ofFn x.cut.post.seed.get
  have split : (bs.drop 2016).take 132 =
      bytesOf tag ++ (bytesOf (List.ofFn x.cut.s.seed.get) ++ bytesOf tail) := by
    rw [eq]
    simp only [tag,tail,bytesOf,List.flatMap_append,List.append_assoc]
  rw [preSeed,slice,split,List.drop_left' plen,List.take_left' blen,
    NC4.Sparse.words_bytes,Option.map_some]
  rfl

/-- This consumes only the pre-stage block and the expanded stream.
The later block never selects a challenge, key or marker. -/
def recover (data : List Byte) (ws : Words) :=
  (preSeed data).map fun d => calls 24 d (ws.drop 10499)

theorem anchor_eq (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499)
    (log : VerifierReads.audit
      (expected x.header x.batch report.a.stream :: next :: later) mem bs = true) :
    anchors bs = some (seedOf x.cut.s.seed.get,seedOf x.cut.post.seed.get) := by
  obtain ⟨b,_,eq⟩ := boundaries x ok atMain log
  let l : Words := [1,0,2] ++ List.ofFn b ++ [1,1,2]
  have n : l.length = 14 := by simp [l]
  have z : (l ++ List.ofFn x.cut.s.seed.get ++ [1,0,1]).length = 25 := by
    rw [List.length_append,List.length_append,n,List.length_ofFn]
    rfl
  simp only [anchors,eq,NC4.Sparse.words_bytes,Bind.bind,Option.bind,pure]
  rw [List.drop_left' z,
    List.append_assoc (l ++ List.ofFn x.cut.s.seed.get),
    List.append_assoc l,List.drop_left' n,List.take_left' List.length_ofFn]
  rfl

private theorem calls_seed (n : Nat) (s : Seed) (ws : Words) :
    calls n (seedOf s.get) ws = calls n s ws := by
  cases n with
  | zero => rfl
  | succ n =>
    have same (xs : Words) : Blake.hashes.chain (seedOf s.get) xs =
        Blake.hashes.chain s xs := by
      simp only [Blake.hashes,seed_get]
    rw [calls,calls,seed_get,same]

theorem recover_eq (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499)
    (log : VerifierReads.audit
      (expected x.header x.batch report.a.stream :: next :: later) mem bs = true) :
    recover bs report.a.stream = some (ordered x) := by
  simp only [recover,preSeed_eq x ok atMain log,Option.map_some,calls_seed,
    (start_eq x ok atMain).2,ordered]

/-- Construct the feed directly from the retained and expanded files
and the read log. Use check first for the independent acceptance and
record comparisons. -/
def localCheck (wire : V33.Guest.Buf) (r : ReleaseStream.Report) (data : List Byte) : Bool :=
  match GkrOrigin.enter 0 r.tr.retained, recover data r.a.stream with
  | some a,some rows =>
    let u := feed localRoute (r.tr.retained.take a.offset) a.compressed.layer
    GkrOrigin.checkFeed u (encode rows.reverse) 0 wire
  | _,_ => false

theorem local_pass (ok : check wire files next later mem bs = some report) :
    localCheck wire report bs = true := by
  obtain ⟨common,_,x,pos,full,_⟩ := checked ok
  have compact := Option.some.inj
    ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified common).source.1).1.symm.trans
      (GkrOrigin.tape x common).1)
  rw [localCheck,compact,GkrOrigin.recover,recover_eq x common pos full]
  simp only [List.take_left,← x.layer]
  exact feed_from_calls x common localRoute _ (encoded _)

/-- Only completed messages determine the starting seed and history
for the next step. In particular the rest of the proof may change. -/
theorem previous (ws : Words) (n i : Nat) (hi : i ≤ n) (d : Seed) :
    let used := ws.take (24*i)
    (calls n d ws).take i = calls i d used ∧ commits i d ws = commits i d used := by
  induction i generalizing n ws d with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      dsimp only
      have le : 24 ≤ 24 * (i+1) := by omega
      rw [calls,List.take_succ_cons,calls,commits,commits,List.take_take,
        Nat.min_eq_left le,List.drop_take,Nat.mul_succ,Nat.add_sub_cancel]
      obtain ⟨a,b⟩ := ih (ws.drop 24) n (by omega) (Blake.hashes.chain d (ws.take 24))
      exact ⟨congrArg (List.cons _) a,b⟩

/-- Prefix noninterference at the data boundary. Through the first i
replies, changing every byte from record 47 on, or any expanded word
past that prefix, leaves the reconstructed observations unchanged. -/
theorem stable {bs' : List Byte} {ws ws' : Words} (i : Nat) (hi : i ≤ 24)
    (before : bs.take 2104 = bs'.take 2104)
    (data : ws.take (10499 + 24*i) = ws'.take (10499 + 24*i)) :
    (recover bs ws).map (List.take i) = (recover bs' ws').map (List.take i) := by
  have start : preSeed bs = preSeed bs' := by
    unfold preSeed
    rw [List.take_drop,List.take_drop]
    rw [show 2072 + 32 = 2104 by rfl,before]
  have part : (ws.drop 10499).take (24*i) = (ws'.drop 10499).take (24*i) := by
    rw [List.take_drop,List.take_drop,data]
  rw [recover,recover,start]
  cases preSeed bs' with
  | none => rfl
  | some d =>
    simp only [Option.map_some]
    rw [(previous _ 24 i hi d).1,(previous (ws'.drop 10499) 24 i hi d).1,part]

/-- Use this constructor before issuing the first selected query.
Only the compact prefix consumed through compression is required. -/
def prepare (r : Route J) (pre : Words) : Option (Feed J) :=
  (GkrOrigin.enter 0 pre).map fun a => feed r pre a.compressed.layer

theorem prepare_eq (x : Site es 0) (r : Route J) :
    prepare r x.pre = some (feed r x.pre x.cut.s) := by
  have eq := GkrOrigin.recover x []
  rw [List.append_nil] at eq
  rw [prepare,eq,Option.map_some,x.layer]

/-- The observed verifier stream determines the ordered assignments
for this deterministic replay. For a surrounding caller the remaining
interface is equality of projected raw calls, preserving duplicates.
The actual full past is still used for first-visit eligibility. -/
theorem binding (ok : check wire files next later mem bs = some report) :
    ∃ (x : Site report.tr.events 0) (rows : List Call),
      recover bs report.a.stream = some rows ∧ rows = ordered x ∧ rows.length = 24 ∧
      rows.map (fun c => point c.2) = x.cut.post.point ∧
      (∃ portion stop final, x.cut.rest = portion ++ stop ∧
        Gkr.Generated.Chain cache Blake.hashes (Gkr.Generated.derive x.header x.batch)
          (Gkr.stages.drop 1) x.cut.post portion final ∧ next.row.seed = final.layer.seed.get) ∧
      ∀ (r : Route J) (h : Log J), project r h = rows.reverse →
        ∃ u, prepare r x.pre = some u ∧ GkrOrigin.checkFeed u h 0 wire = true ∧
        ∀ cols : GkrOrigin.Columns,
          StageBinding.Origin (GkrOrigin.reader 0 cols u) h x.cut.s (GkrOrigin.terms x.cut.s cols) ∧
          StageBinding.checkWire (config 0) x.cut.s (GkrOrigin.reader 0 cols u) h wire
            x.pre.length = true := by
  obtain ⟨common,_,x,pos,full,seed⟩ := checked ok
  obtain ⟨size,points,_⟩ := coordinates x
  obtain ⟨portion,stop,final,split,chain,last⟩ := handoff x common pos
  refine ⟨x,ordered x,recover_eq x common pos full,rfl,size,points,
    ⟨portion,stop,final,split,chain,seed.trans (congrArg Seed.get last)⟩,?_⟩
  intro r h link
  have yes := feed_from_calls x common r h link
  refine ⟨_,prepare_eq x r,yes,fun cols => ?_⟩
  rw [GkrOrigin.feed_eq x common] at yes
  exact GkrOrigin.bind_wire x cols common yes

/-- Absolute positions for every scheduled reply, including the
compact prefix before this message. The 24 expanded words, tape
prefix and request suffice to compute the key and retained chunk. -/
theorem slices (x : Site report.tr.events 0)
    (ok : ReleaseStream.check wire files = some report)
    (atMain : (stream true x.cut.pre).length = 10499) (i : Fin 24) :
    let ws := report.a.stream.drop 10499
    let msg := (report.a.stream.drop (10499 + 24*i.val)).take 24
    let seed := commits i.val x.cut.s.seed ws
    let key : Key := (seed.get,msg)
    let past := ((ordered x).take i.val).reverse
    let raw := chunk x.cut.s past key
    let beforeMsg := x.pre ++ (packets x.cut.s past).flatMap Prod.fst
    let off := x.pre.length + Gkr.expense (x.cut.last.calls.take i.val)
    msg.length = 24 ∧ raw.length = Gkr.kept (request x.cut.s past) ∧
    report.tr.retained.take off = beforeMsg ∧
    (report.tr.retained.drop off).take raw.length = raw ∧
    (ordered x)[i.val]? = some (key,(Blake.hashes.chain seed msg).get) ∧
    x.cut.post.point[i.val]? = some (point (Blake.hashes.chain seed msg).get) := by
  have compact := Option.some.inj
    ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified ok).source.1).1.symm.trans
      (GkrOrigin.tape x ok).1)
  obtain ⟨_,_,_,split,_,_,big,_,_,endW⟩ := Gkr.rounds_width x.cut.gate.transcript
  cases endW
  rw [List.append_nil] at split
  rw [← split,x.cut.gate.inputPoint] at big
  let msg := ((window x).drop (24*i.val)).take 24
  have length : msg.length = 24 := by
    unfold msg
    rw [List.length_take,List.length_drop,window,List.length_append,big]
    omega
  let past := ((ordered x).take i.val).reverse
  let k : Key := ((commits i.val x.cut.s.seed (window x)).get,msg)
  have width : (chunk x.cut.s past k).length = Gkr.kept (request x.cut.s past) := by
    change (msg.take _).length = _
    rw [List.length_take,length,Gkr.kept]
    split <;> rfl
  obtain ⟨pkt,pt⟩ := indexed x i
  let beforeMsg := x.pre ++ (packets x.cut.s past).flatMap Prod.fst
  have pieces : ∃ tail, report.tr.retained = beforeMsg ++ (chunk x.cut.s past k ++ tail) := by
    obtain ⟨_,_,flat,_⟩ := GkrOrigin.replay_stage x
    have splitAt : x.calls.packets = x.calls.packets.take i.val ++
        (chunk x.cut.s past k,(Blake.hashes.chain (commits i.val x.cut.s.seed (window x)) msg).words) ::
          x.calls.packets.drop (i.val+1) := by
      have h := List.take_append_drop (i.val+1) x.calls.packets
      rw [List.take_add_one,pkt,Option.toList_some,List.append_assoc,List.singleton_append] at h
      exact h.symm
    have left : x.calls.packets.take i.val = packets x.cut.s past := by
      rw [← ordered_packets,packet_prefix]
    rw [splitAt,left,List.flatMap_append,List.flatMap_cons] at flat
    rw [compact,← flat]
    exact ⟨(x.calls.packets.drop (i.val+1)).flatMap Prod.fst ++ stream false x.suffix,
      by simp only [beforeMsg,List.append_assoc]⟩
  obtain ⟨tail,arr⟩ := pieces
  have n : beforeMsg.length = _ := (prefixes x i.val).2.2
  dsimp only
  rw [← List.drop_drop,(start_eq x ok atMain).2]
  refine ⟨length,width,?_,?_,at_round 24 i.val _ _ i.isLt,pt⟩
  · rw [arr,List.take_left' n]
  · rw [arr,List.drop_left' n,List.take_left]

/-- The very next work verification after the regenerated prefix
is at byte 2280. Its nonce and bit count remain the WHIR reader's. -/
theorem whir_record (ok : check wire files next later mem bs = some report) :
    (bs.drop 2280).take 80 = bytesOf (0 :: next.row.words) ∧
    ∃ x : Site report.tr.events 0, ∃ portion stop final,
      x.cut.rest = portion ++ stop ∧
      Gkr.Generated.Chain cache Blake.hashes (Gkr.Generated.derive x.header x.batch)
        (Gkr.stages.drop 1) x.cut.post portion final ∧
      next.row.seed = final.layer.seed.get := by
  obtain ⟨common,_,x,pos,full,seed⟩ := checked ok
  obtain ⟨portion,stop,final,split,chain,last⟩ := handoff x common pos
  refine ⟨?_,x,portion,stop,final,split,chain,seed.trans (congrArg Seed.get last)⟩
  let e := expected x.header x.batch report.a.stream
  have sum : e.first + (e.rest.map Extra.count).sum = 50 := by
    have eq : e.chunks.sum = 50 := by
      rw [show e.chunks = _ from chunks x.header x.batch report.a.stream]
      rfl
    exact eq
  have len : (bytesOf (e.words false)).length = 2280 := by
    rw [bytes_length,Entry.words,List.length_append,body_length,extra_length]
    omega
  have n : (bytesOf (0 :: next.row.words)).length = 80 := by
    rw [bytes_length,List.length_cons,(FinalizeRead.size next.row).1]
  have data := (VerifierReads.accounted full).2.2.2.2.1
  have parts : ∃ tail, bs =
      bytesOf (e.words false) ++ (bytesOf (0 :: next.row.words) ++ tail) := by
    refine ⟨bytesOf (VerifierReads.raw next.first next.padded ++ next.rest.flatMap Extra.words ++
      later.flatMap (fun z => z.words false) ++ mem.words true),?_⟩
    rw [data,VerifierReads.wire]
    simp only [e,List.flatMap_cons,Entry.words,Entry.body,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.append_assoc,bytesOf,List.flatMap_append]
  obtain ⟨tail,eq⟩ := parts
  rw [eq,List.drop_left' len,List.take_left' n]

namespace Archive

/- Parse the part after byte 2280, leaving the first 51 observations
entirely to the generated replay. These size checks are specific to
the 350-record fixture. The equality in VerifierReads.audit covers
all skipped payload bytes, including block padding. -/
private def groups : Nat → Words → Option (List Extra × Words)
  | 0,_ => none
  | fuel+1,ws => do
    let tag :: _ := ws | none
    if tag == 0 then return ([],ws)
    let _ :: index :: count :: data := ws | none
    let n := count.toNat
    guard (tag == 1 && index == 0 && n > 0 && 11*n ≤ ws.length)
    let block : Block := fun j => atWord data j.val
    let (more,tail) ← groups fuel (ws.drop (11*n))
    return (⟨n,block⟩ :: more,tail)

private def rows : Nat → Words → Option (List Entry × Entry)
  | 0,ws => do
    let tag::tail := ws | none
    guard (tag == 0 && tail.length == 19 + 43*10)
    let row ← FinalizeRead.unpack (tail.take 19)
    return ([],⟨row,6,[]⟩)
  | n+1,ws => do
    let tag::tail := ws | none
    guard (tag == 0)
    let row ← FinalizeRead.unpack (tail.take 19)
    let (first::extras,rest) ← groups 240 (tail.drop 19) | none
    let (others,memory) ← rows n rest
    return (⟨row,first.count,extras⟩ :: others,memory)

def decode (data : List Byte) : Option (Entry × List Entry × Entry) := do
  guard (data.length == 17676)
  let words ← NC4.Sparse.wordsOf (data.drop 2280)
  let (first::others,memory) ← rows 66 words | none
  return (first,others,memory)

/-- Byte-only client. The historical fixture is checked by the
common replay, without adding a registered-identity premise. -/
def read (wire : V33.Guest.Buf) (files : ReleaseStream.Files) (data : List Byte) :
    Option ReleaseStream.Report := do
  let (first,others,memory) ← decode data
  check wire files first others memory data

theorem read_iff :
    read wire files bs = some report ↔
      ∃ first others memory, decode bs = some (first,others,memory) ∧
        check wire files first others memory bs = some report := by
  simp only [read,Bind.bind,Option.bind_eq_some_iff,Prod.exists]

theorem feed_checked (ok : read wire files bs = some report) :
    ReleaseStream.check wire files = some report ∧ localCheck wire report bs = true ∧
      ∃ x : Site report.tr.events 0,
        recover bs report.a.stream = some (ordered x) ∧
        (ordered x).length = 24 ∧
        (ordered x).map (fun c => point c.2) = x.cut.post.point ∧
        (∀ cols : GkrOrigin.Columns,
          let h := encode (ordered x).reverse
          let u := feed localRoute x.pre x.cut.s
          StageBinding.Origin (GkrOrigin.reader 0 cols u) h x.cut.s (GkrOrigin.terms x.cut.s cols) ∧
          StageBinding.checkWire (config 0) x.cut.s (GkrOrigin.reader 0 cols u)
            h wire x.pre.length = true) := by
  obtain ⟨_,_,_,_,pass⟩ := read_iff.mp ok
  obtain ⟨common,_,x,pos,full,_⟩ := checked pass
  obtain ⟨n,pts,_⟩ := coordinates x
  exact ⟨common,local_pass pass,x,recover_eq x common pos full,n,pts,
    fun cols => (reconstructed x common cols).2⟩

/-- Positive archive control, expressly requiring the different identity. -/
def regression (wire : V33.Guest.Buf) (files : ReleaseStream.Files) (data : List Byte) : Bool :=
  match read wire files data with
  | none => false
  | some r => !ReleaseStream.registered r && localCheck wire r data

theorem regression_sound (ok : regression wire files bs = true) :
    ∃ r, read wire files bs = some r ∧ ReleaseStream.release wire files = none ∧
      localCheck wire r bs = true := by
  unfold regression at ok
  cases e : read wire files bs with
  | none => rw [e] at ok; contradiction
  | some r =>
    rw [e] at ok
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
    refine ⟨r,rfl,?_,ok.2⟩
    rw [ReleaseStream.release,(feed_checked e).1]
    simp [Option.filter,ok.1]

end Archive

#print axioms count
#print axioms at_round
#print axioms chain_size
#print axioms commits_walk
#print axioms packets_walk
#print axioms routed
#print axioms encoded
#print axioms coordinates
#print axioms ordered_packets
#print axioms feed_from_calls
#print axioms reconstructed
#print axioms scan_counts
#print axioms seed_get
#print axioms resume_append
#print axioms reductions
#print axioms main_step
#print axioms main_chain
#print axioms chunks
#print axioms start_eq
#print axioms first_draw
#print axioms handoff
#print axioms reconstructed_input
#print axioms prefixes
#print axioms indexed
#print axioms pair_words
#print axioms single_words
#print axioms boundaries
#print axioms checked
#print axioms preSeed_eq
#print axioms anchor_eq
#print axioms recover_eq
#print axioms local_pass
#print axioms previous
#print axioms stable
#print axioms prepare_eq
#print axioms binding
#print axioms slices
#print axioms whir_record
#print axioms Archive.read_iff
#print axioms Archive.feed_checked
#print axioms Archive.regression_sound

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrReads
end
