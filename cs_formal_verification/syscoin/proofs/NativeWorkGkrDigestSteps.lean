import NativeWorkTranscriptRead

/-!
FF09, 7fef656 plus the independently checked GKR / WHIR reader.
Check the public terminal Unified transcript through the first commit
of the second main stage. TranscriptLog in transcript/src/pow/audit/reader.rs
and the unpadded CommitBuf and draw_digest hooks in transcript/src/blake2s.rs
use LE32 [tag, priorReadCount, payloadLength, seed[8], payload...].

The 24 pairs are read at fixed positions. Selection never searches for
a seed or output. The first 561 steps are regenerated from the checked
batch and compression schedule. Later transcript steps after the next
commit are outside the window. A matching pair of files is a value
comparison. Capture fidelity and reference authentication are separate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrDigestSteps
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words stream)
open NC4.Sparse (bytesOf wordsOf)
open V33.Guest (Buf)
open ReleaseStream (Report Files)
open HashRead (Block)
open GkrOrigin (Site)
open GkrReads (Key Call Route Past encode project localRoute block)
open WhirLocal.Draws (WordsRead)
open scoped Classical
attribute [local irreducible] Blake.hashes ReleaseStream.check TranscriptRead.run GkrReads.Archive.read

def commit (prior : Nat) (k : Key) : Words :=
  [0,BitVec.ofNat 32 prior,BitVec.ofNat 32 k.2.length] ++ List.ofFn k.1 ++ k.2

def digest (prior : Nat) (b : Block) : Words :=
  [1,BitVec.ofNat 32 prior,0] ++ List.ofFn b

def pair (prior : Nat) (c : Call) : List Words :=
  [commit prior c.1,digest prior c.2]

def wireOf (rs : List Words) := bytesOf rs.flatten

theorem wire_append (a b : List Words) :
    wireOf (a ++ b) = wireOf a ++ wireOf b := by
  rw [wireOf,List.flatten_append,bytesOf,List.flatMap_append]
  rfl

private theorem length_bytes (xs : Words) : (bytesOf xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change (NC4.Sparse.le w ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le w).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem lengths (c : Call) (size : c.1.2.length = 24) :
    (bytesOf (commit 47 c.1)).length = 140 ∧
    (bytesOf (digest 47 c.2)).length = 44 ∧
    (wireOf (pair 47 c)).length = 184 := by
  simp [wireOf,pair,length_bytes,commit,digest,size]

/-- The decoder reads the two physical states in order. The byte
comparison below independently checks the two headers, all limbs
and exact frame boundaries. -/
def readBlock (ws : Words) : Block := fun i => atWord ws i.val

def unpack (ws : Words) : Call :=
  ((readBlock (ws.drop 3),(ws.drop 11).take 24),readBlock (ws.drop 38))

def parse : Nat → Words → List Call
  | 0,_ => []
  | n+1,ws => unpack (ws.take 46) :: parse n (ws.drop 46)

theorem parse_count (n : Nat) (ws : Words) : (parse n ws).length = n := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih => rw [parse,List.length_cons,ih]

def frames (rows : List Call) := rows.flatMap (pair 47)

def extract (steps : Buf) : Option (List Call) := do
  let raw ← wordsOf ((steps.drop 64044).take 4416)
  let rows := parse 24 raw
  if rows.all (fun c => decide (c.1.2.length = 24)) &&
      decide ((steps.drop 64044).take 4416 = wireOf (frames rows)) then
    some rows
  else none

variable {steps reads wire : Buf} {files : Files} {rows : List Call}
  {release : Bool} {r : Report} {w : WordsRead}

theorem extracted (ok : extract steps = some rows) :
    rows.length = 24 ∧ (∀ c ∈ rows, c.1.2.length = 24) ∧
    (steps.drop 64044).take 4416 = wireOf (frames rows) := by
  simp only [extract,Bind.bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
    Option.some.injEq,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ws,_,⟨size,exactBytes⟩,rfl⟩ := ok
  exact ⟨parse_count _ _,size,exactBytes⟩

/-- Each observed seed and payload are checked before advancing.
The output comparison uses all eight words returned by draw_digest. -/
def links : Seed → Words → List Call → Bool
  | _,_,[] => true
  | d,ws,c::cs =>
    let msg := ws.take 24
    let next := Blake.hashes.chain d msg
    decide (List.ofFn c.1.1 = List.ofFn d.get) && decide (c.1.2 = msg) &&
      decide (List.ofFn c.2 = List.ofFn next.get) && links next (ws.drop 24) cs

theorem links_iff (d : Seed) (ws : Words) (cs : List Call) :
    links d ws cs = true ↔ cs = GkrReads.calls cs.length d ws := by
  induction cs generalizing d ws with
  | nil => exact iff_of_true rfl rfl
  | cons c cs ih =>
    obtain ⟨⟨seed,msg⟩,out⟩ := c
    simp only [links,Bool.and_eq_true,decide_eq_true_eq,List.ofFn_inj,ih,
      List.length_cons,GkrReads.calls,List.cons.injEq,Prod.mk.injEq,and_assoc]

/-- A compression round issues a commit followed by a direct digest
view. An opening issues a single commit and uses the separate block
reader. Both count as one chain key, regardless of payload width. -/
structure Earlier where
  prior : Nat
  direct : Bool
  call : Call

def Earlier.records (e : Earlier) : List Words :=
  if e.direct then pair e.prior e.call else [commit e.prior e.call.1]

def reductions : List (Nat × Nat) → Nat → Seed → Words → List Earlier
  | [],_,_,_ => []
  | (_,n)::rest,anchor,d,ws =>
    let direct := GkrReads.calls n d ws
    let last := GkrReads.commits n d ws
    let after := ws.drop (24*n)
    let data := after.take 120
    let z := Blake.hashes.chain last data
    let batch : Earlier := ⟨anchor,false,((last.get,data),z.get)⟩
    direct.map (fun c => Earlier.mk anchor true c) ++
      batch :: reductions rest (anchor+2) (Gkr.draw Blake.hashes z 2).2 (after.drop 120)

def leading (hdr : Words) (b : Batch) (ws : Words) : List Earlier :=
  let d := b.nextSeed Blake.hashes hdr
  let first : Earlier := ⟨3,false,(((b.afterPow Blake.hashes hdr).get,b.evals),d.get)⟩
  first :: reductions Gkr.schedule 7 (Gkr.initial Blake.hashes d b.evals).seed (ws.drop 1619)

theorem frames_count (cs : List Call) : (frames cs).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (pair 47 c ++ frames cs).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

private theorem direct_count (cs : List Call) (anchor : Nat) :
    ((cs.map (Earlier.mk anchor true)).flatMap Earlier.records).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]
    rfl

private theorem sizes (sch : List (Nat × Nat)) (anchor : Nat) (d : Seed) (ws : Words) :
    let es := reductions sch anchor d ws
    es.length = Gkr.width sch + sch.length ∧
    (es.flatMap Earlier.records).length = 2 * Gkr.width sch + sch.length := by
  induction sch generalizing anchor d ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons p sch ih =>
    obtain ⟨j,n⟩ := p
    have width : Gkr.width ((j,n)::sch) = n + Gkr.width sch := by simp [Gkr.width]
    dsimp only at ih ⊢
    rw [reductions,List.length_append,List.length_map,List.length_cons,List.length_cons,
      List.flatMap_append,List.length_append,List.flatMap_cons,List.length_append,direct_count,
      GkrReads.count,width]
    rw [(ih _ _ _).1,(ih _ _ _).2]
    simp only [Earlier.records,Bool.false_eq_true,↓reduceIte,List.length_singleton]
    omega

theorem leading_count (hdr : Words) (b : Batch) (ws : Words) :
    (leading hdr b ws).length = 291 ∧
    ((leading hdr b ws).flatMap Earlier.records).length = 561 := by
  unfold leading
  rw [List.length_cons,List.flatMap_cons,List.length_append,(sizes _ _ _ _).1,
    (sizes _ _ _ _).2,Gkr.schedule_charge.1,Gkr.schedule_charge.2]
  exact ⟨rfl,rfl⟩

/-- The opening commitment is the 49th step with priorReadCount=47.
After its single-block raw draw, the next layer starts at count 48. -/
def following (last : Seed) (xs : Words) (next : Seed) (ws : Words) : List Words :=
  [commit 47 (last.get,xs),commit 48 (next.get,(ws.drop 11171).take 24)]

def ahead (a : GkrOrigin.Entry) (ws : Words) := leading a.header a.batch ws

def beyond (a : GkrOrigin.Entry) (ws : Words) :=
  following a.rounds.last.seed (a.rounds.rest.take 96) (GkrOrigin.transition a.rounds).seed ws

/-- Prefix and two final records delimit the local check. No property
of bytes at or after offset 69028 is needed. -/
def compare (a : GkrOrigin.Entry) (ws : Words) (reads steps : Buf) : Option (List Call) := do
  let cs ← extract steps
  let seed ← GkrReads.preSeed reads
  let pre := wireOf ((ahead a ws).flatMap Earlier.records)
  let back := wireOf (beyond a ws)
  if decide (pre.length = 64044) && decide (steps.take 64044 = pre) &&
      links seed (ws.drop 10499) cs &&
      decide (back.length = 568) && decide ((steps.drop 68460).take 568 = back) then
    some cs
  else none

def inspect (r : Report) (reads steps : Buf) : Option (List Call) := do
  let a ← GkrOrigin.enter 0 r.tr.retained
  compare a r.a.stream reads steps

/-- Operational interface. The release flag has exactly the meaning
of TranscriptRead.run. A historical success is not a registration. -/
def run (release : Bool) (wire : Buf) (files : Files) (reads steps : Buf) :
    Option (Report × WordsRead × List Call) := do
  let (r,w) ← TranscriptRead.run release wire files reads
  let cs ← inspect r reads steps
  return (r,w,cs)

theorem accepted (ok : run release wire files reads steps = some (r,w,rows)) :
    TranscriptRead.run release wire files reads = some (r,w) ∧ inspect r reads steps = some rows := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨a,b,reader,cs,step,last⟩ := ok
  change some (a,b,cs) = some (r,w,rows) at last
  cases Option.some.inj last
  exact ⟨reader,step⟩

theorem registered (ok : run true wire files reads steps = some (r,w,rows)) :
    ReleaseStream.release wire files = some r :=
  TranscriptRead.registered (accepted ok).1

private theorem compared {a : GkrOrigin.Entry} {ws : Words}
    (ok : compare a ws reads steps = some rows) :
    let pre := wireOf ((ahead a ws).flatMap Earlier.records)
    let back := wireOf (beyond a ws)
    extract steps = some rows ∧ pre.length = 64044 ∧ steps.take 64044 = pre ∧
    GkrReads.recover reads ws = some rows ∧
    back.length = 568 ∧ (steps.drop 68460).take 568 = back := by
  simp only [compare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cs,raw,d,seed,⟨⟨⟨⟨n,pre⟩,link⟩,len⟩,back⟩,rfl⟩ := ok
  have eq := (links_iff _ _ _).mp link
  rw [(extracted raw).1] at eq
  refine ⟨raw,n,pre,?_,len,back⟩
  rw [GkrReads.recover,seed,Option.map_some,← eq]

def pastOf (x : Site r.tr.events 0) :=
  leading x.header x.batch r.a.stream

def afterOf (x : Site r.tr.events 0) :=
  following x.cut.last.seed x.cut.xs x.cut.post.seed r.a.stream

/-- One source for the actual byte window, the 24 ordered GKR
coordinates and the WHIR reader. No assumption about the digest
outputs of this window appears among the inputs. -/
structure Bound (r : Report) (reads steps : Buf) (rows : List Call)
    (x : Site r.tr.events 0) : Prop where
  pos : (stream true x.cut.pre).length = 10499
  captured : extract steps = some rows
  preSize : (wireOf ((pastOf (r:=r) x).flatMap Earlier.records)).length = 64044
  pre : steps.take 64044 = wireOf ((pastOf (r:=r) x).flatMap Earlier.records)
  audit : ∃ (next : VerifierReads.Entry) (later : List VerifierReads.Entry) (mem : VerifierReads.Entry),
    VerifierReads.audit (GkrReads.expected x.header x.batch r.a.stream :: next :: later)
      mem reads = true ∧ next.row.seed = (GkrReads.whirSeed x.header x.batch r.a.stream).get
  anchors : GkrReads.anchors reads =
    some (VerifierReads.seedOf x.cut.s.seed.get,VerifierReads.seedOf x.cut.post.seed.get)
  matchesRead : GkrReads.recover reads r.a.stream = some rows
  agrees : rows = GkrReads.ordered x
  backSize : (wireOf (afterOf (r:=r) x)).length = 568
  back : (steps.drop 68460).take 568 = wireOf (afterOf (r:=r) x)

theorem bind (ok : run release wire files reads steps = some (r,w,rows)) :
    ReleaseStream.check wire files = some r ∧
      ∃ x : Site r.tr.events 0, Bound r reads steps rows x := by
  obtain ⟨reader,step⟩ := accepted ok
  have arch := (TranscriptRead.accepted reader).1
  obtain ⟨_,_,_,_,checked⟩ := GkrReads.Archive.read_iff.mp arch
  obtain ⟨common,_,x,pos,full,whir⟩ := GkrReads.checked checked
  have compact := Option.some.inj
    ((NC4.Sparse.ManyPilot.retained (ReleaseStream.verified common).source.1).1.symm.trans
      (GkrOrigin.tape x common).1)
  rw [inspect,compact,GkrOrigin.recover] at step
  simp only [Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨raw,n,pre,read,len,back⟩ := compared step
  have eq := Option.some.inj (read.symm.trans (GkrReads.recover_eq x common pos full))
  obtain ⟨last,_,_,_,xs,_,post⟩ := GkrOrigin.replay_stage x
  have after : beyond ⟨x.header,x.batch,x.result,x.pre.length,
      stream false x.cut.front ++ stream false x.suffix⟩ r.a.stream = afterOf (r:=r) x := by
    have calls : GkrOrigin.Entry.rounds ⟨x.header,x.batch,x.result,x.pre.length,
        stream false x.cut.front ++ stream false x.suffix⟩ = x.calls := by
      simp only [GkrOrigin.Entry.rounds,GkrOrigin.Site.calls,x.layer]
    rw [beyond,calls,last,xs,post]
    rfl
  rw [after] at len back
  exact ⟨common,x,pos,raw,n,pre,⟨_,_,_,full,whir⟩,GkrReads.anchor_eq x common pos full,
    read,eq,len,back⟩

/-- Number commit requests using only the length of the older log.
No step number, read anchor or response is added to the raw key. -/
def selectAt (offset : Nat) : Route Key := { localRoute with
  select := fun h k => if offset ≤ h.length ∧ h.length < offset+24 then some k else none }

private theorem before (n : Nat) (old : Log Key) (h : old.length ≤ n) :
    project (selectAt n) old = [] := by
  induction old with
  | nil => rfl
  | cons z old ih =>
    obtain ⟨k,v⟩ := z
    rw [List.length_cons] at h
    have e : (selectAt n).select old k = none := by
      simp [selectAt,show ¬ n ≤ old.length by omega]
    rw [project,e]
    exact ih (by omega)

private theorem middle (a h : Log Key) (le : h.length ≤ 24) :
    project (selectAt a.length) (h ++ a) = project localRoute h := by
  induction h with
  | nil => exact before _ _ (Nat.le_refl _)
  | cons z h ih =>
    obtain ⟨k,v⟩ := z
    rw [List.length_cons] at le
    have tag : (selectAt a.length).select (h ++ a) k = some k := by
      simp only [selectAt,List.length_append]
      rw [ite_eq_left (by omega)]
    rw [List.cons_append,project,tag]
    change (k,block localRoute k v) :: project (selectAt a.length) (h ++ a) =
      (k,block localRoute k v) :: project localRoute h
    rw [ih (by omega)]

/-- Arbitrary older and newer calls remain in the physical log.
Calls in the selected interval contribute once per occurrence. -/
theorem projection (a z h : Log Key) (size : h.length = 24) :
    project (selectAt a.length) (z ++ (h ++ a)) = project localRoute h := by
  induction z with
  | nil => exact middle _ _ size.le
  | cons p z ih =>
    obtain ⟨k,v⟩ := p
    have tag : (selectAt a.length).select (z ++ (h ++ a)) k = none := by
      simp only [selectAt,List.length_append,size]
      rw [ite_eq_right (by omega)]
    rw [List.cons_append,project,tag]
    exact ih

theorem projected (a z : Log Key) (size : rows.length = 24) :
    project (selectAt a.length) (z ++ (encode rows.reverse ++ a)) = rows.reverse := by
  rw [projection a z _ (by simp [encode,size]),GkrReads.encoded]

def priorLog (es : List Earlier) : Log Key :=
  encode (es.map Earlier.call).reverse

def history (es : List Earlier) (cs : List Call) := encode cs.reverse ++ priorLog es

/-- Prior commitments include the initial evaluation commit, the 270
direct compression rounds and 20 opening commits. For the 24 selected
calls, even the response is read from the separate digest record. -/
theorem assign (x : Site r.tr.events 0) (h : Bound r reads steps rows x) :
    let es := pastOf (r:=r) x
    (priorLog es).length = 291 ∧
    project (selectAt 291) (history es rows) = (GkrReads.ordered x).reverse := by
  have n : (priorLog (pastOf (r:=r) x)).length = 291 := by
    rw [priorLog,encode,List.length_map,List.length_reverse,List.length_map]
    exact (leading_count ..).1
  have eq := projected (priorLog (pastOf (r:=r) x)) [] (extracted h.captured).1
  rw [n,List.nil_append,h.agrees] at eq
  exact ⟨n,by rw [h.agrees]; exact eq⟩

/-- Discharge R6 binding's projection premise for the actual observed
pair slice. In particular the check on the compact wire is a conclusion. -/
theorem attached (ok : run release wire files reads steps = some (r,w,rows)) :
    ∃ x : Site r.tr.events 0, Bound r reads steps rows x ∧
      let h := history (pastOf (r:=r) x) rows
      let route := selectAt 291
      let u := GkrReads.feed route x.pre x.cut.s
      project route h = rows.reverse ∧
      GkrReads.prepare route x.pre = some u ∧
      GkrOrigin.checkFeed u h 0 wire = true ∧
      ∀ cols : GkrOrigin.Columns,
        StageBinding.Origin (GkrOrigin.reader 0 cols u) h x.cut.s (GkrOrigin.terms x.cut.s cols) ∧
        StageBinding.checkWire (StageBinding.config 0) x.cut.s (GkrOrigin.reader 0 cols u) h
          wire x.pre.length = true := by
  obtain ⟨common,x,h⟩ := bind ok
  have link := (assign x h).2
  have yes := GkrReads.feed_from_calls x common _ _ link
  refine ⟨x,h,link.trans (congrArg List.reverse h.agrees.symm),GkrReads.prepare_eq x _,yes,
    fun cols => ?_⟩
  rw [GkrOrigin.feed_eq x common] at yes
  exact GkrOrigin.bind_wire x cols common yes

/-- Step numbers refer to records, not to raw blocks of the other reader. -/
def ledger (x : Site r.tr.events 0) (cs : List Call) :=
  (pastOf (r:=r) x).flatMap Earlier.records ++ (frames cs ++ afterOf (r:=r) x)

variable {x : Site r.tr.events 0}

theorem Bound.framing (h : Bound r reads steps rows x) :
    steps = wireOf (ledger (r:=r) x rows) ++ steps.drop 69028 := by
  have a := List.take_append_drop 64044 steps
  have b := List.take_append_drop 4416 (steps.drop 64044)
  have c := List.take_append_drop 568 (steps.drop 68460)
  rw [h.pre] at a
  rw [(extracted h.captured).2.2,List.drop_drop] at b
  rw [h.back,List.drop_drop] at c
  rw [ledger,wire_append,wire_append,List.append_assoc,List.append_assoc]
  exact a.symm.trans (congrArg (_ ++ ·)
    (b.symm.trans (congrArg (_ ++ ·) c.symm)))

private theorem frame_width (cs : List Call) (width : ∀ c ∈ cs, c.1.2.length = 24) :
    (wireOf (frames cs)).length = 184 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (wireOf (pair 47 c ++ frames cs)).length = _
    rw [wire_append,List.length_append,(lengths c (width c List.mem_cons_self)).2.2,
      ih (fun p hp => width p (List.mem_cons_of_mem _ hp)),List.length_cons,Nat.mul_succ,
      Nat.add_comm]

private theorem split_frames {i : Nat} {c : Call} (atI : rows[i]? = some c) :
    frames rows = frames (rows.take i) ++ (pair 47 c ++ frames (rows.drop (i+1))) := by
  have d := List.take_append_drop (i+1) rows
  rw [List.take_add_one,atI,Option.toList_some,List.append_assoc,List.singleton_append] at d
  exact (congrArg frames d.symm).trans (List.flatMap_append.trans
    (congrArg (_ ++ ·) List.flatMap_cons))

private theorem wire_cons (a : Words) (rs : List Words) :
    wireOf (a :: rs) = bytesOf a ++ wireOf rs := by
  rw [wireOf,List.flatten_cons,bytesOf,List.flatMap_append]
  rfl

/-- Absolute positions in both units. Each index describes the same
incoming seed, unpadded payload and all eight direct output limbs. -/
theorem Bound.occurrence (h : Bound r reads steps rows x) (i : Fin 24) {c : Call}
    (atI : rows[i.val]? = some c) :
    let log := ledger (r:=r) x rows
    log[561+2*i.val]? = some (commit 47 c.1) ∧
    log[562+2*i.val]? = some (digest 47 c.2) ∧
    (steps.drop (64044+184*i.val)).take 140 = bytesOf (commit 47 c.1) ∧
    (steps.drop (64184+184*i.val)).take 44 = bytesOf (digest 47 c.2) := by
  let left := (pastOf (r:=r) x).flatMap Earlier.records ++ frames (rows.take i.val)
  let right := frames (rows.drop (i.val+1)) ++ afterOf (r:=r) x
  have split : ledger (r:=r) x rows =
      left ++ commit 47 c.1 :: digest 47 c.2 :: right := by
    rw [ledger,split_frames atI]
    simp only [left,right,pair,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨len,width,_⟩ := extracted h.captured
  have count : (rows.take i.val).length = i.val := by
    rw [List.length_take,len,Nat.min_eq_left i.isLt.le]
  have n : left.length = 561 + 2*i.val := by
    unfold left
    rw [List.length_append,frames_count,count]
    rw [pastOf,(leading_count ..).2]
  have m : (wireOf left).length = 64044 + 184*i.val := by
    unfold left
    rw [wire_append,List.length_append,h.preSize,
      frame_width _ (fun c hmem => width c (List.mem_of_mem_take hmem)),count]
  have bytes := h.framing
  rw [split,wire_append,wire_cons,wire_cons,List.append_assoc,List.append_assoc,
    List.append_assoc] at bytes
  obtain ⟨m1,m2,_⟩ := lengths c (width c (List.mem_of_getElem? atI))
  dsimp only
  rw [split, List.getElem?_append_right n.le,
    List.getElem?_append_right (show left.length ≤ 562 + 2*i.val by omega), n,
    Nat.sub_self,show 562+2*i.val - (561+2*i.val) = 1 by omega]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [bytes,List.drop_left' m,List.take_left' m1]
  · rw [bytes,show 64184+184*i.val = 64044+184*i.val+140 by omega,
      ← List.drop_drop,List.drop_left' m,List.drop_left' m1,List.take_left' m2]

/-- Local decoders for the pre-reply prefix. These functions are
total. Their values are used only on certified slices. -/
def keyAt (data : Buf) (j : Nat) : Key :=
  let ws := ((wordsOf ((data.drop (64044+184*j)).take 140)).getD []).drop 3
  (readBlock ws,ws.drop 8)

def outAt (data : Buf) (j : Nat) : Block :=
  readBlock (((wordsOf ((data.drop (64184+184*j)).take 44)).getD []).drop 3)

def older (data : Buf) (n : Nat) : List Call :=
  List.ofFn fun j : Fin n => (keyAt data j.val,outAt data j.val)

private theorem block_read (b : Block) (tail : Words) :
    readBlock (List.ofFn b ++ tail) = b := by
  funext i
  have lt : i.val < (List.ofFn b).length := by rw [List.length_ofFn]; exact i.isLt
  rw [readBlock,atWord,List.getElem?_append_left lt,List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

private theorem decode_key (k : Key) (data : Buf) (j : Nat)
    (h : (data.drop (64044+184*j)).take 140 = bytesOf (commit 47 k)) :
    keyAt data j = k := by
  have len : (List.ofFn k.1).length = 8 := List.length_ofFn
  rw [keyAt,h,NC4.Sparse.words_bytes]
  change (readBlock (List.ofFn k.1 ++ k.2),(List.ofFn k.1 ++ k.2).drop 8) = k
  rw [block_read,List.drop_left' len]

private theorem decode_out (b : Block) (data : Buf) (j : Nat)
    (h : (data.drop (64184+184*j)).take 44 = bytesOf (digest 47 b)) :
    outAt data j = b := by
  rw [outAt,h,NC4.Sparse.words_bytes]
  change readBlock (List.ofFn b) = b
  simpa using block_read b []

private theorem slice_prefix {u v : Buf} {n a b : Nat}
    (eq : u.take n = v.take n) (le : a + b ≤ n) :
    (u.drop a).take b = (v.drop a).take b := by
  have e := congrArg (List.take (a+b)) eq
  rw [List.take_take,List.take_take,Nat.min_eq_left le] at e
  rw [List.take_drop,List.take_drop,e]

/-- Arbitrary continuation from the start of this digest, even a
truncation or an invalid suffix. No current reply is inspected. -/
theorem Bound.before_reply (h : Bound r reads steps rows x)
    (i : Fin 24) {c : Call} (atI : rows[i.val]? = some c)
    (other : Buf) (same : other.take (64184+184*i.val) = steps.take (64184+184*i.val)) :
    older other i.val = rows.take i.val ∧ keyAt other i.val = c.1 := by
  have n : (rows.take i.val).length = i.val := by
    rw [List.length_take,(extracted h.captured).1,Nat.min_eq_left i.isLt.le]
  refine ⟨?_,decode_key _ _ _ ((slice_prefix same (by omega)).trans
    (h.occurrence i atI).2.2.1)⟩
  apply List.ext_getElem
  · rw [n,older,List.length_ofFn]
  intro j _ hj
  rw [n] at hj
  have lt : j < rows.length := (extracted h.captured).1.symm ▸ (hj.trans i.isLt)
  have e := (h.occurrence ⟨j,hj.trans i.isLt⟩ (List.getElem?_eq_getElem lt)).2.2
  dsimp only at e
  simp only [older,List.getElem_ofFn,List.getElem_take]
  exact Prod.ext (decode_key _ _ _ ((slice_prefix same (by omega)).trans e.1))
    (decode_out _ _ _ ((slice_prefix same (by omega)).trans e.2))

/-- This is the R6 marker at the actual request, with the repeat
history preserved. It is determined by the prefix ending just
before the tag-1 record. -/
theorem Bound.marker (h : Bound r reads steps rows x)
    (i : Fin 24) {c : Call} (atI : rows[i.val]? = some c)
    (other : Buf) (same : other.take (64184+184*i.val) = steps.take (64184+184*i.val)) :
    let es := pastOf (r:=r) x
    let log := history es (older other i.val)
    let route := selectAt 291
    let u := GkrReads.feed route x.pre x.cut.s
    log.length = 291+i.val ∧
    project route log = (rows.take i.val).reverse ∧
    u.marked log (keyAt other i.val) =
      some (GkrReads.chunk x.cut.s (rows.take i.val).reverse c.1) := by
  obtain ⟨a,b⟩ := h.before_reply i atI other same
  have len := (assign x h).1
  dsimp only
  rw [a,b]
  have n : (rows.take i.val).length = i.val := by
    rw [List.length_take,(extracted h.captured).1,Nat.min_eq_left i.isLt.le]
  have m : (encode (rows.take i.val).reverse).length = i.val := by
    rw [encode,List.length_map,List.length_reverse,n]
  have k : (history (pastOf (r:=r) x) (rows.take i.val)).length = 291+i.val := by
    rw [history,List.length_append,m,len,Nat.add_comm]
  have eq := middle (priorLog (pastOf (r:=r) x)) (encode (rows.take i.val).reverse)
    (by rw [m]; exact i.isLt.le)
  rw [len,GkrReads.encoded] at eq
  refine ⟨k,eq,?_⟩
  simp only [GkrReads.feed,selectAt,k]
  rw [ite_eq_left (by omega),Option.map_some,history]
  exact congrArg (fun p => some (GkrReads.chunk x.cut.s p c.1)) eq

/-- Coupled association at every absolute round. The columns and the
compact chunk can be consumed using the same site as the WHIR run. -/
theorem associated (ok : run release wire files reads steps = some (r,w,rows)) :
    ∃ x : Site r.tr.events 0, Bound r reads steps rows x ∧
    ∀ i : Fin 24,
      let seed := GkrReads.commits i.val x.cut.s.seed (r.a.stream.drop 10499)
      let msg := (r.a.stream.drop (10499+24*i.val)).take 24
      let k : Key := (seed.get,msg)
      let d := (Blake.hashes.chain seed msg).get
      let log := ledger (r:=r) x rows
      let past := (rows.take i.val).reverse
      let raw := GkrReads.chunk x.cut.s past k
      let off := x.pre.length + Gkr.expense (x.cut.last.calls.take i.val)
      msg.length = 24 ∧ rows[i.val]? = some (k,d) ∧
      log[561+2*i.val]? = some (commit 47 k) ∧ log[562+2*i.val]? = some (digest 47 d) ∧
      (steps.drop (64044+184*i.val)).take 140 = bytesOf (commit 47 k) ∧
      (steps.drop (64184+184*i.val)).take 44 = bytesOf (digest 47 d) ∧
      keyAt steps i.val = k ∧ outAt steps i.val = d ∧
      raw.length = Gkr.kept (GkrReads.request x.cut.s past) ∧
      r.tr.retained.take off = x.pre ++ (GkrReads.packets x.cut.s past).flatMap Prod.fst ∧
      (r.tr.retained.drop off).take raw.length = raw ∧
      x.cut.post.point[i.val]? = some (GkrReads.point d) := by
  obtain ⟨common,x,h⟩ := bind ok
  refine ⟨x,h,fun i => ?_⟩
  have e := GkrReads.slices x common h.pos i
  rw [← h.agrees] at e
  obtain ⟨width,len,prior,tape,atI,point⟩ := e
  obtain ⟨pos,resp,b1,b2⟩ := h.occurrence i atI
  exact ⟨width,atI,pos,resp,b1,b2,decode_key _ _ _ b1,decode_out _ _ _ b2,
    len,prior,tape,point⟩

theorem Bound.direct (h : Bound r reads steps rows x) : older steps 24 = rows := by
  have n := (extracted h.captured).1
  apply List.ext_getElem
  · rw [older,List.length_ofFn,n]
  intro j _ hj
  have e := (h.occurrence ⟨j,by omega⟩ (List.getElem?_eq_getElem hj)).2.2
  simp only [older,List.getElem_ofFn]
  exact Prod.ext (decode_key _ _ _ e.1) (decode_out _ _ _ e.2)

/-- A caller may supply an arbitrary prior and subsequent history.
The direct records alone supply the middle 24 calls. The offset counts
older *chain requests*, including repeated ones. -/
theorem supplied (ok : run release wire files reads steps = some (r,w,rows))
    (a z : Log Key) :
    ∃ x : Site r.tr.events 0, Bound r reads steps rows x ∧
    let log := z ++ (encode (older steps 24).reverse ++ a)
    let route := selectAt a.length
    project route log = rows.reverse ∧
      GkrOrigin.checkFeed (GkrReads.feed route x.pre x.cut.s) log 0 wire = true := by
  obtain ⟨common,x,h⟩ := bind ok
  have eq := projected a z (extracted h.captured).1
  refine ⟨x,h,?_⟩
  rw [h.direct]
  exact ⟨eq,GkrReads.feed_from_calls x common _ _
    (eq.trans (congrArg List.reverse h.agrees))⟩

open GkrOrigin (Columns)
open NC4.Sidecar (Event)
open FreshTrials (Reply)
open NativeMemoryTrials (Draw)
variable {es : List Event}

def readerAt (s : Site es 0) (cols : Columns) (n : Nat) :=
  GkrOrigin.reader 0 cols (GkrReads.feed (selectAt n) s.pre s.cut.s)

private theorem tap (s : Site es 0) (cols : Columns) (n : Nat) (h : Log Key) (k : Key) :
    (readerAt s cols n).tap h k =
    if n ≤ h.length ∧ h.length < n+24 then some
     (GkrOrigin.make s.result.layer cols (s.pre ++
       (GkrOrigin.visits (GkrReads.feed (selectAt n) s.pre s.cut.s) h).flatMap GkrOrigin.Visit.chunk)
       (GkrReads.chunk s.cut.s (project (selectAt n) h) k)) else none := by
  have start : GkrOrigin.startOf (GkrReads.feed (selectAt n) s.pre s.cut.s)
      (GkrOrigin.visits (GkrReads.feed (selectAt n) s.pre s.cut.s) h) h k = s.pre := by
    unfold GkrOrigin.startOf
    split <;> rfl
  have ok := GkrOrigin.recover s []
  rw [List.append_nil] at ok
  let u := GkrReads.feed (selectAt n) s.pre s.cut.s
  have mark : u.marked h k =
      if n ≤ h.length ∧ h.length < n+24 then some (GkrReads.chunk s.cut.s (project (selectAt n) h) k)
      else none := by
    simp only [u,GkrReads.feed,selectAt]
    split <;> rfl
  change GkrOrigin.startOf u (GkrOrigin.visits u h) h k = s.pre at start
  unfold readerAt
  change (GkrOrigin.reader 0 cols u).tap h k = _
  simp only [GkrOrigin.reader,mark,start,ok]
  split <;> rfl

private theorem reads_length (s : Site es 0) (cols : Columns) (n : Nat) (h : Log Key)
    (len : h.length ≤ n+24) :
    (StageBinding.indexed (readerAt s cols n) h).length = h.length - n := by
  induction h with
  | nil => simp [StageBinding.indexed]
  | cons z h ih =>
    obtain ⟨k,v⟩ := z
    rw [List.length_cons] at len
    rw [StageBinding.indexed_cons,List.length_append,tap,ih (by omega),List.length_cons]
    split <;> simp only [Option.map_some,Option.toList_some,Option.map_none,Option.toList_none,
      List.length_cons,List.length_nil] <;> omega

private theorem keep_index (u : StageBinding.Reader Key) (a h : Log Key) (i : Nat)
    (z : StageBinding.Read Key) (e : (StageBinding.indexed u h)[i]? = some z) :
    (StageBinding.indexed u (a ++ h))[i]? = some z := by
  induction a with
  | nil => exact e
  | cons p a ih =>
    obtain ⟨k,v⟩ := p
    rw [List.cons_append,StageBinding.indexed_cons,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).choose]
    exact ih

/-- Selection is positional. A key already seen before the window or
in an earlier selected round still incurs the existing reuse residual. -/
theorem reuse (s : Site es 0) (cols : Columns) (old earlier late : Log Key)
    (k : Key) (v : Reply Draw) (pos : earlier.length < 24)
    (dup : k ∈ (earlier ++ old).map Prod.fst) :
    StageBinding.Reused (readerAt s cols old.length) (late ++ ((k,v) :: earlier ++ old)) := by
  rw [List.cons_append]
  let u := readerAt s cols old.length
  have len : (StageBinding.indexed u (earlier ++ old)).length = earlier.length := by
    rw [reads_length, List.length_append]
    · omega
    · rw [List.length_append]
      omega
  have tag : ∃ i, u.tap (earlier ++ old) k = some i := by
    simp only [u,tap,List.length_append,ite_eq_left (show old.length ≤ earlier.length + old.length ∧
        earlier.length + old.length < old.length + 24 by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨i,tag⟩ := tag
  refine ⟨⟨earlier.length,pos⟩,⟨earlier ++ old,k,i,v⟩,keep_index u late _ _ _ ?_,dup⟩
  simp only [StageBinding.indexed_cons,tag,Option.map_some,Option.toList_some,
    List.getElem?_append_right len.le,len,Nat.sub_self]
  rfl

/-- Optional adapter for an independently supplied log of requests.
Read its keys and eight used reply words at each physical index.
All unused fields of Reply are unconstrained. -/
def Observed (steps : Buf) (h : Log Key) : Prop :=
  h.length = 24 ∧ ∀ i : Fin 24, ∃ v : Reply Draw,
    h.reverse[i.val]? = some (keyAt steps i.val,v) ∧
    block localRoute (keyAt steps i.val) v = outAt steps i.val

private theorem plain (h : Log Key) :
    project localRoute h = h.map (fun p => (p.1, block localRoute p.1 p.2)) := by
  induction h with
  | nil => rfl
  | cons z h ih =>
    obtain ⟨k,v⟩ := z
    change (k,block localRoute k v) :: project localRoute h = _ :: _
    rw [ih]

theorem Observed.projected {h : Log Key} (obs : Observed steps h) (a z : Log Key) :
    project (selectAt a.length) (z ++ (h ++ a)) = (older steps 24).reverse := by
  rw [projection _ _ _ obs.1,plain,← List.reverse_inj,List.reverse_reverse,
    ← List.map_reverse]
  apply List.ext_getElem
  · rw [List.length_map,List.length_reverse,obs.1,older,List.length_ofFn]
  intro j hj hj'
  rw [List.length_map] at hj
  have lt : j < 24 := by simpa only [older,List.length_ofFn] using hj'
  obtain ⟨v,eq,hv⟩ := obs.2 ⟨j,lt⟩
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at eq
  simp only [List.getElem_map,eq,hv,older,List.getElem_ofFn]

theorem observed_feed (ok : run release wire files reads steps = some (r,w,rows))
    (a z h : Log Key) (obs : Observed steps h) :
    ∃ x : Site r.tr.events 0, Bound r reads steps rows x ∧
      project (selectAt a.length) (z ++ (h ++ a)) = rows.reverse ∧
      GkrOrigin.checkFeed (GkrReads.feed (selectAt a.length) x.pre x.cut.s)
        (z ++ (h ++ a)) 0 wire = true := by
  obtain ⟨common,s,b⟩ := bind ok
  have eq := obs.projected a z
  rw [b.direct] at eq
  exact ⟨s,b,eq,GkrReads.feed_from_calls s common _ _
    (eq.trans (congrArg List.reverse b.agrees))⟩

/-- The embedded R6 log satisfies the positional observation test
without an external-log hypothesis. -/
theorem Bound.observed (h : Bound r reads steps rows x) :
    Observed steps (encode rows.reverse) := by
  refine ⟨by rw [encode,List.length_map,List.length_reverse,(extracted h.captured).1],?_⟩
  intro i
  let k := keyAt steps i.val
  let d := outAt steps i.val
  have e : rows[i.val]? = some (k,d) := by
    rw [← h.direct,older,List.getElem?_ofFn,dite_eq_left i.isLt]
  refine ⟨GkrReads.answer d,?_,?_⟩
  · rw [encode,← List.map_reverse,List.reverse_reverse,List.getElem?_map,e]
    rfl
  · have one := GkrReads.encoded [(k,d)]
    change [(k,block localRoute k (GkrReads.answer d))] = [(k,d)] at one
    exact congrArg Prod.snd (List.cons.inj one).1

/-- The header count 47 is one verification plus the first 22 chunks
of the very entry used by the audited reader. The 23rd chunk is
the single raw draw after committing the opening evaluations. -/
theorem Bound.counted (h : Bound r reads steps rows x)
    (ok : ReleaseStream.check wire files = some r) :
    let e := GkrReads.expected x.header x.batch r.a.stream
    1 + (e.chunks.take 22).sum = 47 ∧
    1 + (e.chunks.take 23).sum = 48 ∧
    ∃ b : Block, x.cut.s.seed = Blake.hashes.hash (List.ofFn b) ∧
      (reads.drop 2016).take 132 =
        bytesOf ([1,0,2] ++ List.ofFn b ++ [1,1,2] ++ List.ofFn x.cut.s.seed.get ++
          [1,0,1] ++ List.ofFn x.cut.post.seed.get) := by
  obtain ⟨_,_,_,audit,_⟩ := h.audit
  refine ⟨?_,?_,GkrReads.boundaries x ok h.pos audit⟩ <;> rw [GkrReads.chunks] <;> rfl

#print axioms wire_append
#print axioms lengths
#print axioms parse_count
#print axioms extracted
#print axioms links_iff
#print axioms frames_count
#print axioms leading_count
#print axioms accepted
#print axioms registered
#print axioms bind
#print axioms projection
#print axioms projected
#print axioms assign
#print axioms attached
#print axioms Bound.framing
#print axioms Bound.occurrence
#print axioms Bound.before_reply
#print axioms Bound.marker
#print axioms associated
#print axioms Bound.direct
#print axioms supplied
#print axioms reuse
#print axioms Observed.projected
#print axioms observed_feed
#print axioms Bound.observed
#print axioms Bound.counted

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrDigestSteps
end
