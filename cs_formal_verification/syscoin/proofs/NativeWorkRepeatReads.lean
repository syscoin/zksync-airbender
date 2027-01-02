import NativeWorkCompleteLaunch
import NativeWorkTableMass

/-!
FF09. Ordered rechecks of issued CPU candidates under one launch.
Pinned interfaces at 3b4dd225f20529c3f67062e94a64d6a9741a1642.
Each descriptor consumes one exact 19-word verification row. An
independently observed challenge draw consumes a second read at the
same key. A failed assertion can never license one. The exhaustion
sentinel has its own start and is handled separately below.

The public driver's finalizer and explicit host draw are already in
RecordedRun.finish. Pass only additional verification invocations to
replay. For each launch keep the ordered site, intended nonce, disposition
and optional draw with its form and extent. Join each verification to its
pre-assertion digest by event id before serializing. If both the padded
buffer and iterator are captured at one draw, check the second view with
Draw.withIterator. Do not emit a second Call for that view.
Replaying the same bytes at two positions
does not prove that both calls happened. No scheduler, deployment or
distributional conclusion follows from this value check.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.RepeatReads
open WorkView FinalizeRead RetainedEpilogue.Unified
open WorkStops.CPU.Bridge Worker.RecordedRun
open ProbePacket (Launch Packet)
open HashRead (Block Reading)
open Chronology (Record seen)
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf bytes_words words_bytes)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

/-- Padded draws expose 16 or 48 words. A demand-driven iterator may
stop after 13 or 43, including work. Both retain the last eight lanes. -/
inductive Form where
  | padded
  | iterator
  deriving DecidableEq

structure Draw where
  form : Form
  raw : Words
  reduced : Words
  last : Block

def Draw.decode (f : Form) (raw reduced last : List Byte) : Option Draw := do
  let x ← wordsOf raw
  let y ← wordsOf reduced
  let z ← wordsOf last
  if h : z.length = 8 then
    some ⟨f,x,y,fun i => z[i.val]'(by rw [h]; exact i.isLt)⟩
  else none

theorem draw_decode (f : Form) (x y z : List Byte) (d : Draw) :
    Draw.decode f x y z = some d ↔ f = d.form ∧ x = bytesOf d.raw ∧
      y = bytesOf d.reduced ∧ z = bytesOf (List.ofFn d.last) := by
  simp only [Draw.decode,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a,ha,b,hb,t,ht,ok⟩
    split at ok
    · rename_i len
      cases Option.some.inj ok
      refine ⟨rfl,(bytes_words ha).symm,(bytes_words hb).symm,?_⟩
      rw [← bytes_words ht]
      apply congrArg bytesOf
      apply List.ext_getElem
      · rw [List.length_ofFn,len]
      intro i _ _
      rw [List.getElem_ofFn]
    contradiction
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨_,words_bytes _,_,words_bytes _,_,words_bytes _,?_⟩
    rw [dite_eq_left List.length_ofFn]
    have eq : (fun i : Fin 8 => (List.ofFn d.last)[i.val]'(by simp)) = d.last := by
      funext i
      rw [List.getElem_ofFn]
    rw [eq]

def Form.words (f : Form) (r : FinalizeRead.Row) (a : Sample) : Words :=
  match f with
  | .padded => a.padded
  | .iterator => r.output 0 :: a.raw

def Draw.Faithful (d : Draw) (l : Launch) (r : FinalizeRead.Row) : Prop :=
  ∃ a, r.sample? l = some a ∧ d.raw = d.form.words r a ∧
    d.reduced = a.reduced ∧ d.last = a.last

def Draw.check (d : Draw) (l : Launch) (r : FinalizeRead.Row) : Bool :=
  match d.form with
  | .padded => checkDraw l r d.raw d.reduced d.last
  | .iterator =>
    match r.sample? l with
    | none => false
    | some a => decide (d.raw = r.output 0 :: a.raw) &&
        decide (d.reduced = a.reduced) && ReadCheck.block d.last a.last

theorem draw_iff (d : Draw) (l : Launch) (r : FinalizeRead.Row) :
    d.check l r = true ↔ d.Faithful l r := by
  unfold Draw.check Draw.Faithful
  cases d.form with
  | padded => exact checkDraw_iff _ _ _ _ _
  | iterator =>
    cases r.sample? l <;>
      simp only [Form.words,Bool.and_eq_true,ReadCheck.block,decide_eq_true_eq,
        List.ofFn_inj,Option.some.injEq,reduceCtorEq,false_and,exists_false,
        exists_eq_left',Bool.false_eq_true,and_assoc]

inductive Site where
  | host
  | verifier
  deriving DecidableEq

/-- External call order and intended candidate. A passing verifier may
stop without requesting any challenges. No extra start is charged here. -/
structure Call where
  site : Site
  nonce : UInt64
  discarded : Bool
  draw : Option Draw

structure Visit where
  call : Call
  row : FinalizeRead.Row

variable {J K : Type} {c : Worker.Config J} {s : Scenario J K} {width : Nat}
  {l : Launch} {ns : List Nat} {ps : List Packet} {v : Visit} {vs : List Visit}
  {r : FinalizeRead.Row} {n : UInt64} {d : Draw} {calls : List Call} {bs : List Byte}

structure Valid (l : Launch) (ns : List Nat) (v : Visit) : Prop where
  issued : NativeWorkSchedule.issued ns v.call.nonce.toNat = true
  row : Rechecked l v.call.nonce v.row
  draw : ∀ d, v.call.draw = some d → d.Faithful l v.row

def Visit.check (l : Launch) (ns : List Nat) (v : Visit) : Bool :=
  NativeWorkSchedule.issued ns v.call.nonce.toNat && FinalizeRead.check l v.call.nonce v.row &&
    match v.call.draw with
    | none => true
    | some d => d.check l v.row

theorem visit_iff (h : l.Valid) (ns : List Nat) (v : Visit) :
    v.check l ns = true ↔ Valid l ns v := by
  rw [Visit.check,Bool.and_eq_true,Bool.and_eq_true,FinalizeRead.check_iff h]
  constructor
  · rintro ⟨⟨a,b⟩,y⟩
    refine ⟨a,b,fun d eq => ?_⟩
    rw [eq] at y
    exact (draw_iff _ _ _).mp y
  · intro ok
    refine ⟨⟨ok.issued,ok.row⟩,?_⟩
    cases eq : v.call.draw with
    | none => rfl
    | some d => exact (draw_iff _ _ _).mpr (ok.draw d eq)

def wire (vs : List Visit) := vs.flatMap fun v => v.row.bytes

/-- Positional join. Do not look up rows by seed or nonce. -/
def parse : List Call → List Byte → Option (List Visit)
  | [], bs => if bs = [] then some [] else none
  | a :: tail, bs => do
    let row ← FinalizeRead.decode (bs.take 76)
    let rest ← parse tail (bs.drop 76)
    some (⟨a,row⟩ :: rest)

theorem parse_iff (cs : List Call) (bs : List Byte) (vs : List Visit) :
    parse cs bs = some vs ↔ cs = vs.map Visit.call ∧ bs = wire vs := by
  induction cs generalizing vs bs with
  | nil =>
    cases vs <;> simp [parse,wire]
  | cons a cs ih =>
    simp only [parse,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
      FinalizeRead.decode_iff,ih]
    constructor
    · rintro ⟨r,head,tail,⟨rfl,rest⟩,rfl⟩
      have eq := List.take_append_drop 76 bs
      rw [head,rest] at eq
      exact ⟨rfl,eq.symm⟩
    · cases vs with
      | nil => simp
      | cons v vs =>
        rintro ⟨eq,rfl⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        change ∃ r : FinalizeRead.Row, (v.row.bytes ++ wire vs).take 76 = r.bytes ∧ _
        refine ⟨v.row,List.take_left' (FinalizeRead.size v.row).2,vs,
          ⟨rfl,List.drop_left' (FinalizeRead.size v.row).2⟩,rfl⟩

/-- Check the preimage once, and the complete digest at every occurrence. -/
def replay (l : Launch) (ns : List Nat) (cs : List Call) (bs : List Byte) :=
  if ProbePacket.header l then (parse cs bs).filter (List.all · (Visit.check l ns)) else none

theorem replay_iff (l : Launch) (ns : List Nat) (cs : List Call) (bs : List Byte)
    (vs : List Visit) :
    replay l ns cs bs = some vs ↔ l.Valid ∧ cs = vs.map Visit.call ∧
      bs = wire vs ∧ ∀ v ∈ vs, Valid l ns v := by
  rw [replay,Option.ite_none_right_eq_some,ProbePacket.header_iff,Option.filter_eq_some_iff,
    parse_iff,List.all_eq_true]
  exact and_congr_right fun h => by simp only [visit_iff h,and_assoc]

theorem boundaries (ok : replay l ns calls bs = some vs) :
    vs.length = calls.length ∧ bs.length = 76 * calls.length := by
  obtain ⟨_,rfl,rfl,hv⟩ := (replay_iff _ _ _ _ _).mp ok
  rw [List.length_map]
  refine ⟨rfl,?_⟩
  clear ok hv
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (v.row.bytes ++ wire vs).length = _
    rw [List.length_append,(FinalizeRead.size _).2,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- No injectivity assumption about the hash. Both rows are determined
by the checked launch and the two limbs of the intended nonce. -/
theorem same_row {r' : FinalizeRead.Row} (x : Rechecked l n r) (y : Rechecked l n r') :
    r = r' := by
  obtain ⟨seed,lo,hi,bits,out⟩ := x.fields
  obtain ⟨seed',lo',hi',bits',out'⟩ := y.fields
  have low := BitVec.eq_of_toNat_eq (lo.trans lo'.symm)
  have high := BitVec.eq_of_toNat_eq (hi.trans hi'.symm)
  rw [low,high] at out
  cases r
  cases r'
  exact FinalizeRead.Row.mk.injEq .. |>.mpr
    ⟨seed.trans seed'.symm,low,high,BitVec.eq_of_toNat_eq (bits.trans bits'.symm),
      out.trans out'.symm⟩

theorem Valid.paid (ok : Valid l ns v) (has : v.call.draw = some d) :
    v.row.passed = true := by
  obtain ⟨_,got,_⟩ := ok.draw d has
  exact (ok.row.sampler got).1

theorem Valid.native (ok : Valid l ns v) :
    let req := (Statement.digest l.src.seed,v.call.nonce.toFin)
    NativeRead req l.src.isMemory .probe v.row.verify.view ∧
    (∀ d, v.call.draw = some d →
      NativeRead req l.src.isMemory .full (v.row.project l).view) ∧
    (v.row.passed = false → v.call.draw = none) := by
  refine ⟨ok.row.native,fun _ has => (ok.row.full (ok.paid has)).2,fun fail => ?_⟩
  cases eq : v.call.draw with
  | none => rfl
  | some d => exact False.elim (Bool.false_ne_true (fail.symm.trans (ok.paid eq)))

/-- Raw-only sites. Reduced words and retained state here are derived,
not observations. Use Draw.decode to check independently captured values. -/
def Draw.fromRaw (l : Launch) (r : FinalizeRead.Row) (f : Form) (raw : List Byte) :
    Option Draw := do
  let a ← r.sample? l
  let ws := f.words r a
  if raw = bytesOf ws then some ⟨f,ws,a.reduced,a.last⟩ else none

theorem fromRaw_iff (l : Launch) (r : FinalizeRead.Row) (f : Form) (raw : List Byte)
    (d : Draw) :
    Draw.fromRaw l r f raw = some d ↔
      d.Faithful l r ∧ d.form = f ∧ raw = bytesOf d.raw := by
  simp only [Draw.fromRaw,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨a,got,bytes,rfl⟩
    exact ⟨⟨a,got,rfl,rfl,rfl⟩,rfl,bytes⟩
  · rintro ⟨⟨a,got,ws,y,z⟩,rfl,rfl⟩
    refine ⟨a,got,congrArg bytesOf ws,?_⟩
    rw [← ws,← y,← z]

def used (l : Launch) : Nat := if l.src.isMemory then 43 else 13

/-- The iterator starts at work and skips that word for challenges.
This extra comparison is for two views of *one* draw. It introduces no
additional read. A second invocation must instead get a separate Call. -/
def Draw.withIterator (l : Launch) (d : Draw) (it : List Byte) : Bool :=
  decide (it = bytesOf (d.raw.take (used l)))

theorem Valid.consumed (ok : Valid l ns v) (has : v.call.draw = some d) :
    let r := v.row
    let k := if l.src.isMemory then 7 else 2
    let result := Statement.result l.src.seed r.lo r.hi
    let ws := d.raw.take (used l)
    ws.take 8 = List.ofFn r.output ∧
    ws.map BitVec.toNat = exposed (r.project l).view ∧
    d.reduced = ws.tail.map reduceRaw ∧
    NativeSampler.DrawLayout.consume result (1 + k * 6) 0 0 =
      (ws.map BitVec.toNat,fun j => Statement.encode (d.last j)) := by
  obtain ⟨a,got,raw,red,last⟩ := ok.draw d has
  obtain ⟨_,len,_,take,_,state⟩ := ok.row.sampler got
  obtain ⟨first,_,view,_⟩ := ok.row.exposed_words got
  have count : used l = 1 + (if l.src.isMemory then 7 else 2) * 6 := by
    unfold used
    cases l.src.isMemory <;> rfl
  have prefixEq : d.raw.take (used l) = v.row.output 0 :: a.raw := by
    rw [raw,count]
    cases d.form
    · exact take
    · rw [Form.words,List.take_of_length_le (by rw [List.length_cons,len,Nat.add_comm])]
  dsimp only
  rw [prefixEq,red,last,view]
  refine ⟨?_,rfl,rfl,state⟩
  rw [← take,List.take_take,← count,min_eq_left (by unfold used; split <;> decide)]
  exact first

theorem iterator_iff (ok : Valid l ns v) (has : v.call.draw = some d) (it : List Byte) :
    d.withIterator l it = true ↔
    ∃ ws, it = bytesOf ws ∧ ws.map BitVec.toNat = exposed (v.row.project l).view := by
  rw [Draw.withIterator,decide_eq_true_eq,← (ok.consumed has).2.1]
  constructor
  · intro eq
    exact ⟨_,eq,rfl⟩
  · rintro ⟨ws,rfl,h⟩
    exact congrArg bytesOf (List.map_injective_iff.mpr
      (fun _ _ t => BitVec.eq_of_toNat_eq t) h)

/-- Host and verifier can expose different buffer sizes. Compare the
used words and the final iterator state even in this mixed case. -/
theorem agree {v' : Visit} {d' : Draw} (x : Valid l ns v) (y : Valid l ns v')
    (same : v.call.nonce = v'.call.nonce)
    (hx : v.call.draw = some d) (hy : v'.call.draw = some d') :
    let k := if l.src.isMemory then 43 else 13
    v.row = v'.row ∧ v.row.post = v'.row.post ∧
    d.raw.take k = d'.raw.take k ∧ d.reduced = d'.reduced ∧ d.last = d'.last := by
  have h := x.row
  rw [same] at h
  have eq := same_row h y.row
  have left := (x.consumed hx).2.1
  have right := (y.consumed hy).2.1
  rw [eq] at left
  have words := List.map_injective_iff.mpr (fun _ _ t => BitVec.eq_of_toNat_eq t)
    (left.trans right.symm)
  obtain ⟨a,aa,_,ra,la⟩ := x.draw d hx
  obtain ⟨b,bb,_,rb,lb⟩ := y.draw d' hy
  rw [eq,bb] at aa
  cases Option.some.inj aa
  exact ⟨eq,congrArg FinalizeRead.Row.post eq,words,ra.trans rb.symm,la.trans lb.symm⟩

theorem Valid.issued_probe (ok : Valid l ns v) (log : ProbePacket.Checked l ns ps) :
    v.call.nonce.toNat < NativeWorkSchedule.limit ∧
    ∃ p ∈ ps, p.value = v.call.nonce.toNat ∧ p.lo = v.row.lo ∧ p.hi = v.row.hi ∧
      p.raw = v.row.output 0 ∧ p.passed = v.row.passed := by
  obtain ⟨p,hp,hit⟩ := List.mem_map.mp
    (log.order.mem_iff.mpr ((NativeWorkSchedule.issued_iff ns _).mp ok.issued))
  obtain ⟨pre,post,cut⟩ := List.mem_iff_append.mp hp
  have probe := (log.packets pre p post cut).1
  exact ⟨hit ▸ probe.below_limit,p,hp,hit,ok.row.agreement probe hit⟩

theorem binding_at (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (place : n.toNat < NativeWorkSchedule.limit ∨
      n.toNat = Worker.sentinel ∧ Worker.serial c.header.slot = false) :
    let j := c.header.key n.toNat
    s.req j = (Statement.digest l.src.seed,n.toFin) ∧ (s.test j).slot = some l.src.slot := by
  have atKey : c.header.bound s n.toNat ∧ (s.req (c.header.key n.toNat)).1 = c.seed ∧
      (s.req (c.header.key n.toNat)).2.val = n.toNat := by
    rcases place with small | ⟨eq,parallel⟩
    · exact bind.candidate _ small
    rw [eq]
    obtain ⟨bound,more⟩ := bind.exhaustion parallel
    refine ⟨?_,more⟩
    unfold Header.bound at *
    cases tag : c.header.slot <;> simp only [Worker.Config.unmatched,tag] at bound ⊢ <;> exact bound
  obtain ⟨bound,req,idx⟩ := atKey
  refine ⟨Prod.ext (req.trans root) (Fin.ext idx),?_⟩
  unfold Header.bound at bound
  rw [← role]
  cases tag : c.header.slot with
  | lookup k => rw [tag] at bound; exact bound
  | memory => rw [tag] at bound; rw [bound.1]; rfl

theorem pass_eq (ok : Rechecked l n r) (role : c.header.slot = l.src.slot) :
    c.pass (r.output 0).toNat = r.passed := by
  rw [Worker.Config.pass,role,FinalizeRead.Row.passed,HashRead.passes,
    ok.fields.2.2.2.1,ok.launch.width]
  cases l.src <;> rfl

def Visit.key (c : Worker.Config J) (v : Visit) := c.header.key v.call.nonce.toNat

/-- On this launch, distinct issued nonce positions cannot accidentally
be treated as one key. Only the existing per-candidate binding is used. -/
theorem key_iff {w : Visit} (bind : Worker.Binding c s width)
    (log : ProbePacket.Checked l ns ps) (x : Valid l ns v) (y : Valid l ns w) :
    v.key c = w.key c ↔ v.call.nonce = w.call.nonce := by
  have read (z : Visit) (ok : Valid l ns z) :
      (s.req (z.key c)).2.val = z.call.nonce.toNat :=
    (bind.candidate _ (ok.issued_probe log).1).2.2
  constructor
  · intro same
    apply UInt64.toNat_inj.mp
    rw [← read v x,← read w y,same]
  · intro same
    rw [Visit.key,Visit.key,same]

def Visit.one (c : Worker.Config J) (l : Launch) (v : Visit) (x : Reading) : Record J :=
  ⟨⟨v.key c,v.row.args l,x,v.call.discarded⟩,[]⟩

def Visit.records (c : Worker.Config J) (l : Launch) (v : Visit) : List (Record J) :=
  v.one c l v.row.verify ::
    if v.call.draw.isSome then [v.one c l (v.row.project l)] else []

def records (c : Worker.Config J) (l : Launch) (vs : List Visit) :=
  vs.flatMap (Visit.records c l)

def Call.ops (a : Call) : List Worker.Events.Operation :=
  .verify a.nonce.toNat :: if a.draw.isSome then [.full a.nonce.toNat] else []

theorem rejected_only (c : Worker.Config J) (ok : Valid l ns v)
    (fail : v.row.passed = false) :
    v.records c l = [v.one c l v.row.verify] ∧
    v.call.ops = [.verify v.call.nonce.toNat] ∧ v.row.sample? l = none := by
  rw [Visit.records,Call.ops,ok.native.2.2 fail]
  exact ⟨rfl,rfl,(rejected ok.row fail).2.2.2.1⟩

theorem physical (c : Worker.Config J) (ok : replay l ns calls bs = some vs) :
    (records c l vs).map Worker.Events.expected = calls.flatMap Call.ops ∧
    (seen (records c l vs)).length = calls.length + (calls.filterMap Call.draw).length ∧
    Chronology.events (records c l vs) = [] := by
  obtain ⟨_,rfl,rfl,all⟩ := (replay_iff _ _ _ _ _).mp ok
  unfold seen
  rw [(HashRead.occurrences _).1,List.length_map]
  clear ok
  induction vs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨ops,len,events⟩ := ih (fun w hw => all w (List.mem_cons_of_mem _ hw))
    have val := all v (List.mem_cons_self ..)
    have head : (v.records c l).map Worker.Events.expected = v.call.ops := by
      cases eq : v.call.draw with
      | none =>
        simp only [Visit.records,Call.ops,eq,Option.isSome_none,Bool.false_eq_true,ite_false]
        change [Worker.Events.Operation.verify v.row.nonce.toNat] = _
        rw [val.row.nonce]
      | some d =>
        simp only [Visit.records,Call.ops,eq,Option.isSome_some,ite_true,
          FinalizeRead.Row.project,ite_eq_left (val.paid eq)]
        cases l.src.isMemory <;>
          change [Worker.Events.Operation.verify v.row.nonce.toNat,.full v.row.nonce.toNat] = _
        all_goals rw [val.row.nonce]
    change ((v.records c l ++ records c l vs).map _ = _) ∧
      (v.records c l ++ records c l vs).length = _ ∧
      Chronology.events (v.records c l ++ records c l vs) = _
    rw [List.map_append,head,ops,List.map_cons,List.flatMap_cons,List.length_append,len,
      Chronology.events,List.flatMap_append,show (records c l vs).flatMap Record.starts = [] from events]
    refine ⟨rfl,?_,?_⟩
    · cases eq : v.call.draw <;>
        simp only [Visit.records,List.filterMap_cons,eq,Option.isSome_none,Option.isSome_some,
          ite_true,Bool.false_eq_true,ite_false,List.length_cons,List.length_nil] <;> omega
    · cases eq : v.call.draw <;> rw [Visit.records,eq] <;> rfl

theorem matching_records (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (log : ProbePacket.Checked l ns ps) (ok : replay l ns calls bs = some vs) :
    ∀ z ∈ records c l vs, HashRead.Matches s z.read := by
  intro z hz
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
  have val := ((replay_iff _ _ _ _ _).mp ok).2.2.2 v hv
  obtain ⟨req,slot⟩ := binding_at bind role root (n := v.call.nonce)
    (Or.inl (val.issued_probe log).1)
  rw [Visit.records] at hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact val.row.toMatches s _ _ req slot
  split at hz
  · cases List.mem_singleton.mp hz
    exact ⟨val.row.args,val.row.projection.1,req.trans val.row.request.symm,slot⟩
  contradiction

theorem native_records (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (log : ProbePacket.Checked l ns ps) (ok : replay l ns calls bs = some vs) :
    ReadCheck.records s (records c l vs) = true ∧
    ∀ z ∈ records c l vs, NativeRead (s.req z.read.key) (mode s z.read.key)
      z.read.reading.depth z.read.reading.view := by
  have valid := matching_records bind role root log ok
  exact ⟨(ReadCheck.records_iff _ _).mpr valid,fun z hz => HashRead.read_at_key (valid z hz)⟩

/- A suffix caller driven only by the nonce and draw-request schedule.
The scheduler for the original worker job has already stopped. Never
extend its journal with fabricated worker turns. -/
def Call.commands (c : Worker.Config J) (a : Call) : List (J × Read) :=
  let j := c.header.key a.nonce.toNat
  (j,.probe) :: if a.draw.isSome then [(j,.full)] else []

def commands (c : Worker.Config J) (calls : List Call) :=
  calls.flatMap (Call.commands c)

def route (c : Worker.Config J) (h : Seen J) : List (J × Read) → Option (J × Read)
  | [] => none
  | (j,.probe) :: _ => some (j,.probe)
  | (j,.full) :: _ =>
    match h with
    | (_, .word x) :: _ => if c.pass x then some (j,.full) else none
    | _ => none

def segment (c : Worker.Config J) (s : Scenario J K) (calls : List Call) : Scenario J K :=
  {s with
    next := fun h => route c h ((commands c calls).drop h.length)
    fuel := (commands c calls).length}

private theorem length_eq (c : Worker.Config J) (l : Launch) (vs : List Visit) :
    (records c l vs).length = (commands c (vs.map Visit.call)).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (v.records c l ++ records c l vs).length =
      (v.call.commands c ++ commands c (vs.map Visit.call)).length
    rw [List.length_append,List.length_append,ih]
    cases eq : v.call.draw <;> rw [Visit.records,Call.commands,eq] <;> rfl

section Scan
variable [DecidableEq J]

private theorem scanning (s : Scenario J K) (calls : List Call)
    (role : c.header.slot = l.src.slot) (valid : ∀ v ∈ vs, Valid l ns v)
    (h : Seen J) (rest : (commands c calls).drop h.length = commands c (vs.map Visit.call)) :
    Chronology.scan (segment c s calls) (fun _ => []) h (records c l vs) = true := by
  induction vs generalizing h with
  | nil =>
    change (route c h ((commands c calls).drop h.length)).isNone = true
    rw [rest]
    rfl
  | cons v vs ih =>
    have ok := valid v (List.mem_cons_self ..)
    have tail := ih (fun w hw => valid w (List.mem_cons_of_mem _ hw))
    let z := v.one c l v.row.verify
    let h' := z.read.pair :: h
    let more := commands c (vs.map Visit.call)
    change (commands c calls).drop h.length = v.call.commands c ++ more at rest
    have hd : (segment c s calls).next h = some (z.read.key,z.read.reading.depth) := by
      change route c h ((commands c calls).drop h.length) = _
      rw [rest]
      rfl
    change Chronology.scan _ _ h (v.records c l ++ records c l vs) = true
    rw [Visit.records,List.cons_append,Chronology.step]
    refine ⟨⟨hd,rfl⟩,?_⟩
    have shift : (commands c calls).drop h'.length = (v.call.commands c ++ more).drop 1 := by
      change (commands c calls).drop (h.length+1) = _
      rw [← List.drop_drop,rest]
    cases eq : v.call.draw with
    | none =>
      rw [Call.commands,eq] at shift
      exact tail h' shift
    | some d =>
      have paid := ok.paid eq
      have advance := ok.row.projection.2.1
      rw [ite_eq_left paid] at advance
      rw [Call.commands,eq] at shift
      let w := v.one c l (v.row.project l)
      change Chronology.scan _ _ h' (w :: records c l vs) = true
      rw [Chronology.step]
      refine ⟨⟨?_,rfl⟩,tail _ ?_⟩
      · change route c h' ((commands c calls).drop h'.length) =
          some (v.key c,(v.row.project l).depth)
        rw [shift,advance]
        change (if c.pass (v.row.output 0).toNat then some (v.key c,Read.full) else none) = _
        rw [pass_eq ok.row role,ite_eq_left paid]
      · rw [List.length_cons,← List.drop_drop,shift]
        rfl

theorem chronology (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (log : ProbePacket.Checked l ns ps) (ok : replay l ns calls bs = some vs) :
    let t := segment c s calls
    let rs := records c l vs
    ReadCheck.audit t (fun _ => []) rs = true ∧
    HashRead.Evidence t (seen rs) ∧ complete t (seen rs) ∧ seen rs = fixed t := by
  intro t rs
  obtain ⟨_,eq,_,all⟩ := (replay_iff _ _ _ _ _).mp ok
  have scan : Chronology.scan t (fun _ => []) [] rs = true :=
    scanning s calls role all [] (by rw [List.length_nil,List.drop_zero,eq])
  have valid : ∀ z ∈ rs, HashRead.Matches t z.read := by
    intro z hz
    have h := matching_records bind role root log ok z hz
    exact ⟨h.args,h.words,h.request,h.slot⟩
  have fuel : rs.length ≤ t.fuel := by
    change (records c l vs).length ≤ (commands c calls).length
    rw [length_eq,eq]
  have ev : HashRead.Evidence t (seen rs) := by
    refine ⟨_,rfl,?_,Chronology.ordered _ _ scan⟩
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    exact valid z hz
  have bound : (seen rs).length ≤ t.fuel := by
    unfold seen
    rw [(HashRead.occurrences _).1,List.length_map]
    exact fuel
  have done := HashRead.complete_log ev bound (Chronology.aligned _ _ scan).2
  exact ⟨(ReadCheck.audit_iff _ _ _).mpr ⟨scan,valid,fuel⟩,ev,done,full_play _ _ done⟩

end Scan

/- A worker final verification is a different site from a subsequent
host or verifier call. This section also covers the parallel sentinel,
which has no matching issued packet and incurs its own charge. -/
section WorkerEnd
open Worker.Events
variable {sched : Schedule} {q : Machine} {h : Seen J}

theorem events_verify (v : Rechecked l n r) (role : c.header.slot = l.src.slot)
    (past : boundary c sched h = some q)
    (atCheck : (demand c sched q).finalNonce = some n.toNat)
    (record : sched (.verify n.toNat :: q.history) = .join) :
    let j := c.header.key n.toNat
    let h' := (j,r.verify.view) :: h
    let events := Event.digest (r.output 0).toNat :: Event.verify n.toNat :: q.history
    Worker.Events.next c sched h = some (j,.probe) ∧
    journal c sched h' = events ∧
    Worker.Events.next c sched h' =
      (if r.passed && decide (sched events = .join) then some (j,.full) else none) ∧
    legalEnd c sched h' = (!r.passed || decide (sched events = .abort)) := by
  intro j h' events
  have req : request c (demand c sched q) = some (j,.probe) := by
    cases d : demand c sched q <;> rw [d] at atCheck <;> try contradiction
    all_goals dsimp only [j]; rw [← Option.some.inj atCheck]; rfl
  have endb : boundary c sched h' = none := by
    change boundary c sched ((j,.word (r.output 0).toNat) :: h) = _
    rw [boundary,past]
    simp only [Option.bind_eq_bind,Option.bind]
    cases d : demand c sched q <;> rw [d] at atCheck
    contradiction
  have done : verified c sched h' = some ⟨n.toNat,(r.output 0).toNat,q.history⟩ := by
    change verified c sched ((j,.word (r.output 0).toNat) :: h) = _
    simp only [verified,past,Option.bind_eq_bind,Option.bind,atCheck]; rfl
  have pay := pass_eq v role
  constructor
  · rw [Worker.Events.next,past]; exact req
  simp only [journal,endb,done,Worker.Events.next,Final.recorded,Final.requested,unlock,legalEnd,
    Option.bind_eq_bind,Option.bind,record,pay,ite_true,decide_true,Bool.true_and,j,events]
  exact ⟨trivial,rfl,trivial⟩

theorem sentinel_binding (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (past : boundary c sched h = some q) (exhausted : demand c sched q = .unmatched)
    (nonce : n.toNat = Worker.sentinel) :
    let j := c.header.key n.toNat
    s.req j = (Statement.digest l.src.seed,n.toFin) ∧
    (s.test j).slot = some l.src.slot ∧
    Worker.Events.plan c sched h =
      (if h.isEmpty then [c.header.charge] else []) ++ [c.unmatched.charge] := by
  have parallel : Worker.serial c.header.slot = false := by
    unfold demand at exhausted
    split at exhausted <;> try contradiction
    · split at exhausted <;> try contradiction
      split at exhausted <;> try contradiction
      split at exhausted
      · contradiction
      · rename_i h
        exact Bool.not_eq_true _ |>.mp h
    · split at exhausted <;> contradiction
  obtain ⟨req,slot⟩ := binding_at bind role root (Or.inr ⟨nonce,parallel⟩)
  exact ⟨req,slot,by simp only [Worker.Events.plan,past,exhausted,bill]⟩

variable [DecidableEq J]

/-- The chronological scan through a prefix, with no stopping test yet. -/
def pending (t : Scenario J K) (p : Plan J) : Seen J → List (Record J) → Bool
  | _,[] => true
  | u,z :: zs => decide (t.next u = some (z.read.key,z.read.reading.depth)) &&
      decide (z.starts.filterMap WorkStops.CPU.Matches.charge = p u) &&
      pending t p (z.read.pair :: u) zs

theorem append_scan (t : Scenario J K) (p : Plan J) (u : Seen J) (zs ys : List (Record J)) :
    Chronology.scan t p u (zs ++ ys) = true ↔ pending t p u zs = true ∧
      Chronology.scan t p (seen zs ++ u) ys = true := by
  induction zs generalizing u with
  | nil => simp [pending,seen,HashRead.history]
  | cons z zs ih =>
    simp only [List.cons_append,Chronology.step,ih,pending,Bool.and_eq_true,
      seen,HashRead.history,List.map_cons,List.reverse_cons,List.append_assoc,
      List.nil_append,decide_eq_true_eq,and_assoc]

def verification (c : Worker.Config J) (l : Launch) (n : UInt64) (r : FinalizeRead.Row)
    (starts : List WorkStops.CPU.Matches.Event) : Record J :=
  ⟨⟨c.header.key n.toNat,r.args l,r.verify,true⟩,starts⟩

/-- Complete an open, checked worker prefix with a failed verification.
No full operation is added. The observed starts still have to match the
pre-reply plan, including the extra unmatched charge on exhaustion. -/
theorem failed_audit {zs : List (Record J)} {starts : List WorkStops.CPU.Matches.Event}
    (bind : Worker.Binding c s width) (role : c.header.slot = l.src.slot)
    (root : c.seed = Statement.digest l.src.seed)
    (v : Rechecked l n r) (fail : r.passed = false)
    (past : boundary c sched (seen zs) = some q)
    (atCheck : (demand c sched q).finalNonce = some n.toNat)
    (place : n.toNat < NativeWorkSchedule.limit ∨ demand c sched q = .unmatched)
    (record : sched (.verify n.toNat :: q.history) = .join)
    (pre : pending (job c sched s) (Worker.Events.plan c sched) [] zs = true)
    (reads : ReadCheck.records (job c sched s) zs = true)
    (ops : q.history.reverse.filterMap operation = zs.map expected)
    (charge : starts.filterMap WorkStops.CPU.Matches.charge = Worker.Events.plan c sched (seen zs))
    (room : zs.length + 1 ≤ (job c sched s).fuel) :
    Worker.Events.audit c sched s
      (q.history.reverse ++ [.verify n.toNat,.digest (r.output 0).toNat])
      (zs ++ [verification c l n r starts]) = true := by
  let t := job c sched s
  let z := verification c l n r starts
  let h' := z.read.pair :: seen zs
  have addr : s.req (c.header.key n.toNat) = (Statement.digest l.src.seed,n.toFin) ∧
      (s.test (c.header.key n.toNat)).slot = some l.src.slot := by
    rcases place with small | exhausted
    · exact binding_at bind role root (Or.inl small)
    rw [exhausted] at atCheck
    obtain ⟨x,y,_⟩ := sentinel_binding bind role root past exhausted
      (n := n) (Option.some.inj atCheck).symm
    exact ⟨x,y⟩
  have single : HashRead.Matches t z.read :=
    v.toMatches t _ _ addr.1 addr.2
  obtain ⟨step,log,stop,legal⟩ := events_verify v role past atCheck record
  rw [fail] at stop legal
  have scan : Chronology.scan t (Worker.Events.plan c sched) [] (zs ++ [z]) = true := by
    rw [append_scan,List.append_nil,Chronology.step]
    exact ⟨pre,⟨step,charge⟩,by
      change (Worker.Events.next c sched h').isNone = true
      rw [show Worker.Events.next c sched h' = none from stop]; rfl⟩
  have tail : seen (zs ++ [z]) = h' := by
    simp only [seen,HashRead.history,List.map_append,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    rfl
  simp only [Worker.Events.audit,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨scan,(ReadCheck.records_iff _ _).mpr ?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with old | last
    · exact (ReadCheck.records_iff _ _).mp reads a old
    cases List.mem_singleton.mp last
    exact single
  · rw [List.length_append]; exact room
  · rw [tail]; exact legal
  · rw [tail,show journal c sched h' = _ from log,List.reverse_cons,List.reverse_cons,
      List.append_assoc]
    rfl
  · rw [List.filterMap_append,ops,List.map_append]
    change _ ++ [Operation.verify n.toNat] = _ ++ [Operation.verify r.nonce.toNat]
    rw [v.nonce]

end WorkerEnd

/- Join two *observed* segments. The cut is the length of the supplied
launch trace. The result is a fixed replay caller for these observations.
It supplies no all-table resource bound for an adaptive pipeline. -/
def joined (c : Worker.Config J) (t : Scenario J K) (cut : Nat) (cs : List Call) :
    Scenario J K :=
  {t with
    next := fun h => if h.length < cut then t.next h
      else (segment c t cs).next (h.take (h.length - cut))
    fuel := cut + (segment c t cs).fuel}

private theorem before_cut (c : Worker.Config J) (cs : List Call) (cut : Nat)
    {u : Seen J} (a : authentic s u) (le : u.length ≤ cut) :
    authentic (joined c s cut cs) u := by
  induction u with
  | nil => trivial
  | cons p u ih =>
    obtain ⟨j,x⟩ := p
    obtain ⟨a,k,step,read⟩ := a
    rw [List.length_cons] at le
    exact ⟨ih a (by omega),k,by rw [joined]; exact (ite_eq_left le).trans step,read⟩

private theorem after_cut (c : Worker.Config J) (s : Scenario J K) (cs : List Call)
    (u h : Seen J) :
    (joined c s u.length cs).next (h ++ u) = (segment c s cs).next h := by
  simp only [joined,List.length_append,Nat.add_sub_cancel,List.take_left]
  exact ite_eq_right (by omega)

theorem joined_complete {u h : Seen J} (base : complete s u)
    (extra : complete (segment c s calls) h) :
    complete (joined c s u.length calls) (h ++ u) := by
  refine ⟨?_,?_,(after_cut _ _ _ _ _).trans extra.2.2⟩
  · have ok := extra.1
    clear extra
    induction h with
    | nil => exact before_cut c calls u.length base.1 le_rfl
    | cons p h ih =>
      obtain ⟨j,x⟩ := p
      obtain ⟨a,k,step,read⟩ := ok
      exact ⟨ih a,k,(after_cut _ _ _ _ _).trans step,read⟩
  · rw [List.length_append,Nat.add_comm]
    exact Nat.add_le_add_left extra.2.1 _

/-- A recheck of an issued candidate carries no new CPU start. Leave
all earlier starts in their original position, including WHIR entries. -/
def priorPlan (p : Plan J) (cut : Nat) : Plan J :=
  fun h => if h.length < cut then p h else []

section Append
variable [DecidableEq J]

private theorem pending_left (c : Worker.Config J) (cs : List Call) (s : Scenario J K)
    (p : Plan J) (cut : Nat) (h : Seen J) (rs : List (Record J))
    (size : h.length + rs.length = cut) (ok : Chronology.scan s p h rs = true) :
    pending (joined c s cut cs) (priorPlan p cut) h rs = true := by
  induction rs generalizing h with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨⟨step,starts⟩,rest⟩ := (Chronology.step s p).mp ok
    rw [List.length_cons] at size
    have early : h.length < cut := by omega
    rw [pending,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    refine ⟨⟨?_,?_⟩,ih _ (by rw [List.length_cons]; omega) rest⟩
    · exact (show (joined c s cut cs).next h = s.next h from ite_eq_left early).trans step
    · exact starts.trans (ite_eq_left early).symm

private theorem scan_right (c : Worker.Config J) (cs : List Call) (s : Scenario J K)
    (p : Plan J) (u h : Seen J) (rs : List (Record J))
    (ok : Chronology.scan (segment c s cs) (fun _ => []) h rs = true) :
    Chronology.scan (joined c s u.length cs) (priorPlan p u.length) (h ++ u) rs = true := by
  induction rs generalizing h with
  | nil => rw [Chronology.scan,after_cut]; exact ok
  | cons z zs ih =>
    obtain ⟨⟨step,starts⟩,rest⟩ := (Chronology.step _ _).mp ok
    rw [Chronology.step,after_cut,priorPlan,ite_eq_right (by rw [List.length_append]; omega)]
    exact ⟨⟨step,starts⟩,ih _ rest⟩

/-- When the worker records themselves are supplied, splice both scans,
including the command and starts checks across the cut. The same proof
works with a prefix accepted by Worker.Events.audit. -/
theorem append_audit {zs : List (Record J)} {p : Plan J}
    (prior : ReadCheck.audit s p zs = true)
    (suffix : ReadCheck.audit (segment c s calls) (fun _ => []) (records c l vs) = true) :
    let cut := (seen zs).length
    let all := zs ++ records c l vs
    ReadCheck.audit (joined c s cut calls) (priorPlan p cut) all = true ∧
    seen all = seen (records c l vs) ++ seen zs ∧
    Chronology.events all = Chronology.events zs ++ Chronology.events (records c l vs) := by
  intro cut all
  obtain ⟨left,hleft,_⟩ := (ReadCheck.audit_iff _ _ _).mp prior
  obtain ⟨right,hright,room⟩ := (ReadCheck.audit_iff _ _ _).mp suffix
  have len : cut = zs.length := by
    dsimp only [cut,seen]
    rw [(HashRead.occurrences _).1,List.length_map]
  refine ⟨(ReadCheck.audit_iff _ _ _).mpr ⟨?_,?_,?_⟩,?_,List.flatMap_append⟩
  · rw [show all = zs ++ records c l vs from rfl,append_scan,List.append_nil]
    exact ⟨pending_left c calls s p cut [] zs (by simp [len]) left,
      scan_right c calls s p (seen zs) [] _ right⟩
  · intro z hz
    rcases List.mem_append.mp hz with old | fresh
    · have m := hleft z old
      exact ⟨m.args,m.words,m.request,m.slot⟩
    · have m := hright z fresh
      exact ⟨m.args,m.words,m.request,m.slot⟩
  · change (zs ++ records c l vs).length ≤ cut + (segment c s calls).fuel
    rw [List.length_append,len]
    exact Nat.add_le_add_left room _
  · simp only [all,seen,HashRead.history,List.map_append,List.reverse_append]

theorem extend_audit {zs : List (Record J)} {sched : Worker.Events.Schedule}
    {obs : List Worker.Events.Event} (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (log : ProbePacket.Checked l ns ps)
    (prior : Worker.Events.audit c sched s obs zs = true)
    (ok : replay l ns calls bs = some vs) :
    let t := Worker.Events.job c sched s
    let cut := (seen zs).length
    let all := zs ++ records c l vs
    ReadCheck.audit (joined c t cut calls) (priorPlan (Worker.Events.plan c sched) cut) all = true ∧
    seen all = seen (records c l vs) ++ seen zs ∧
    Chronology.events all = Chronology.events zs := by
  intro t cut all
  simp only [Worker.Events.audit,Bool.and_eq_true,decide_eq_true_eq] at prior
  obtain ⟨⟨⟨⟨⟨scan,reads⟩,fuel⟩,_⟩,_⟩,_⟩ := prior
  have first : ReadCheck.audit t (Worker.Events.plan c sched) zs = true :=
    (ReadCheck.audit_iff _ _ _).mpr ⟨scan,(ReadCheck.records_iff _ _).mp reads,fuel⟩
  have second : ReadCheck.audit (segment c t calls) (fun _ => []) (records c l vs) = true :=
    (chronology bind role root log ok).1
  obtain ⟨check,hist,starts⟩ := append_audit first second
  rw [(physical c ok).2.2,List.append_nil] at starts
  exact ⟨check,hist,starts⟩

end Append

variable {xs : List Input} {winner : UInt64} {packets verify : List Byte}
  {padded reduced : Words} {last : Block}

def initialReads (c : Worker.Config J) (l : Launch) (xs : List Input) (winner : UInt64)
    (r : FinalizeRead.Row) : Seen J :=
  let j := c.header.key winner.toNat
  (j,(r.project l).view) :: (j,r.verify.view) :: feed c [] xs

theorem finished (done : finish c l ns ps packets xs winner verify padded reduced last = some r) :
    ProbePacket.Checked l ns ps ∧ onlyIssues xs = ps.map packetInput ∧
    Rechecked l winner r ∧ r.passed = true ∧
    (⟨.padded,padded,reduced,last⟩ : Draw).Faithful l r := by
  unfold finish at done
  split at done
  · rename_i gate
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at done
    obtain ⟨row,final,ok⟩ := done
    split at ok
    · rename_i draw
      cases Option.some.inj ok
      simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at gate
      obtain ⟨⟨⟨_,audit⟩,rfl⟩,order⟩ := gate
      have log := (ProbePacket.audit_iff l ns ps).mp audit
      obtain ⟨_,_,_,_,_,win⟩ := (finalize_iff log _ _ _).mp final
      exact ⟨log,order,win.checked,win.agreement.2.2.2,
        (checkDraw_iff _ _ _ _ _).mp draw⟩
    contradiction
  contradiction

/-- Every return to the winner uses the original finalizer post-state.
For the iterator compare only the consumed prefix of the host buffer.
Rejected or otherwise distinct issued positions use their own post-state. -/
theorem post_state (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (ok : replay l ns calls bs = some vs) (mem : v ∈ vs) (same : v.call.nonce = winner) :
    v.row = r ∧ v.row.post = r.post ∧ v.row.passed = true ∧
    ∀ d, v.call.draw = some d →
      d.raw = (match d.form with
        | .padded => padded
        | .iterator => padded.take (if l.src.isMemory then 43 else 13)) ∧
      d.reduced = reduced ∧ d.last = last ∧
      (v.row.project l).view = (r.project l).view := by
  obtain ⟨_,_,win,paid,a,draw,pad,red,final⟩ := finished done
  have val := ((replay_iff _ _ _ _ _).mp ok).2.2.2 v mem
  have row := val.row
  rw [same] at row
  have eq := same_row row win
  refine ⟨eq,congrArg FinalizeRead.Row.post eq,eq.symm ▸ paid,fun d hd => ?_⟩
  obtain ⟨b,got,raw,rwds,state⟩ := val.draw d hd
  rw [eq,draw] at got
  cases Option.some.inj got
  rw [raw,eq,rwds,state]
  refine ⟨?_,red.symm,final.symm,rfl⟩
  cases d.form with
  | padded => exact pad.symm
  | iterator =>
    change r.output 0 :: a.raw = padded.take (if l.src.isMemory then 43 else 13)
    have used := (win.sampler draw).2.2.2.1
    rw [show padded = a.padded from pad]
    cases tag : l.src.isMemory <;> rw [tag] at used <;> exact used.symm

/-- End-to-end fixed replay. The later calls are chronological, whereas
the caller receives their newest-first history before the launch history. -/
theorem recorded_rechecks [DecidableEq J] (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (ok : replay l ns calls bs = some vs) :
    let t := Worker.Events.job c (scheduler xs) s
    let u := initialReads c l xs winner r
    let rs := records c l vs
    let combined := joined c t u.length calls
    let history := seen rs ++ u
    complete t u ∧ u = fixed t ∧ verify = r.bytes ∧
    ReadCheck.audit (segment c s calls) (fun _ => []) rs = true ∧
    complete combined history ∧ history = fixed combined ∧
    history.length = calls.length + (calls.filterMap Call.draw).length + u.length := by
  intro t u rs combined history
  obtain ⟨cpu,base,bytes,_⟩ := recorded c bind role root cores done
  obtain ⟨audit,_,extra,_⟩ := chronology bind role root (finished done).1 ok
  have prior : complete t u := cpu
  have endSegment : complete (segment c t calls) (seen rs) := extra
  have total := joined_complete prior endSegment
  exact ⟨prior,base,bytes,audit,total,full_play _ _ total,
    List.length_append.trans (congrArg (· + u.length) (physical c ok).2.1)⟩

/-- The worker log from Events.audit and the one reconstructed from
the packet run agree by determinism. No equality of histories is an
input. Keep the worker starts unchanged when appending the new reads. -/
theorem recorded_audit [DecidableEq J] {zs : List (Record J)} {obs : List Worker.Events.Event}
    (bind : Worker.Binding c s width) (role : c.header.slot = l.src.slot)
    (root : c.seed = Statement.digest l.src.seed) (cores : c.cores = l.cores)
    (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (prior : Worker.Events.audit c (scheduler xs) s obs zs = true)
    (ok : replay l ns calls bs = some vs) :
    let t := Worker.Events.job c (scheduler xs) s
    let u := initialReads c l xs winner r
    let combined := joined c t u.length calls
    let plan := priorPlan (Worker.Events.plan c (scheduler xs)) u.length
    let all := zs ++ records c l vs
    seen zs = u ∧ ReadCheck.audit combined plan all = true ∧
    seen all = fixed combined ∧ Chronology.events all = Chronology.events zs := by
  intro t u combined plan all
  obtain ⟨_,base,_,_,_,total,_⟩ := recorded_rechecks bind role root cores done ok
  have fixedPrefix := (Worker.Events.audit_sound c (scheduler xs) prior).2.2.1
  have same : seen zs = u := fixedPrefix.trans base.symm
  obtain ⟨whole,history,starts⟩ := extend_audit bind role root (finished done).1 prior ok
  rw [same] at whole history
  exact ⟨same,whole,history.trans total,starts⟩

/- Distinguish physical calls, issued request keys and the table addresses
used by a full challenge. A first draw for a different issued position
can add links even though its probe key was already present. -/
private def emitted (c : Worker.Config J) : Input → Option (J × Visible)
  | .quiet .. => none
  | .issue _ n w => some (c.header.key n,.word w)

private theorem feed_eq (c : Worker.Config J) (h : Seen J) (xs : List Input) :
    feed c h xs = (xs.filterMap (emitted c)).reverse ++ h := by
  induction xs generalizing h with
  | nil => simp [feed]
  | cons a xs ih =>
    rw [feed,ih]
    cases a <;> simp only [Input.feed,emitted,List.filterMap_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]

theorem already (c : Worker.Config J) (checked : ProbePacket.Checked l ns ps)
    (order : onlyIssues xs = ps.map packetInput)
    {m : Nat} (old : NativeWorkSchedule.issued ns m = true) :
    ∃ w, (c.header.key m,Visible.word w) ∈ feed c [] xs := by
  have inside := checked.order.mem_iff.mpr ((NativeWorkSchedule.issued_iff ns m).mp old)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inside
  have found : packetInput p ∈ onlyIssues xs := order.symm ▸ List.mem_map_of_mem hp
  rw [feed_eq,List.append_nil]
  exact ⟨p.raw.toNat,List.mem_reverse.mpr (List.mem_filterMap.mpr
    ⟨packetInput p,(List.mem_filter.mp found).1,rfl⟩)⟩

private theorem seen_entry {p : J × Visible} (hp : p ∈ seen (records c l vs)) :
    ∃ v ∈ vs, p.1 = v.key c ∧
      (p.2 = v.row.verify.view ∨ v.call.draw.isSome = true ∧ p.2 = (v.row.project l).view) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
  refine ⟨v,hv,?_⟩
  rw [Visit.records] at hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨rfl,Or.inl rfl⟩
  split at hz
  · rename_i has
    cases List.mem_singleton.mp hz
    exact ⟨rfl,Or.inr ⟨has,rfl⟩⟩
  contradiction

theorem no_new_requests [DecidableEq J]
    (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (ok : replay l ns calls bs = some vs) :
    let u := initialReads c l xs winner r
    let h := seen (records c l vs) ++ u
    (h.map Prod.fst).toFinset = (u.map Prod.fst).toFinset ∧
    ∀ (A : Type) [DecidableEq A] (key : J → A),
      (h.map (fun p => key p.1)).toFinset = (u.map (fun p => key p.1)).toFinset := by
  intro u h
  obtain ⟨log,order,_⟩ := finished done
  have keys : (h.map Prod.fst).toFinset = (u.map Prod.fst).toFinset := by
    dsimp only [h]
    rw [List.map_append,List.toFinset_append,Finset.union_eq_right]
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    obtain ⟨v,hv,eq,_⟩ := seen_entry hp
    have issued := (((replay_iff _ _ _ _ _).mp ok).2.2.2 v hv).issued
    obtain ⟨w,hw⟩ := already c log order issued
    rw [eq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),rfl⟩)
  refine ⟨keys,fun A _ key => ?_⟩
  have image (xs : Seen J) :
      (xs.map (fun p => key p.1)).toFinset = (xs.map Prod.fst).toFinset.image key := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,eq⟩
      exact ⟨_,⟨p,hp,rfl⟩,eq⟩
    · rintro ⟨j,⟨p,hp,rfl⟩,eq⟩
      exact ⟨p,hp,eq⟩
  rw [image,image,keys]

/-- Exactly the keys used by Adaptive's fresh/reread split, on the
underlying padded BLAKE logs. This is equality of key sets, with the
increase in physical read count retained on those same logs. -/
theorem billed [DecidableEq J] (bind : Worker.Binding c s width)
    (role : c.header.slot = l.src.slot) (root : c.seed = Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (ok : replay l ns calls bs = some vs) (extra : Nat) (z : J → Raw) :
    let t := Worker.Events.job c (scheduler xs) s
    let u := initialReads c l xs winner r
    let combined := joined c t u.length calls
    let prior := blakeLog t.req t.test (ask t) t.fuel extra z
    let total := blakeLog combined.req combined.test (ask combined) combined.fuel extra z
    Adaptive.keys total = Adaptive.keys prior ∧
    total.length = calls.length + (calls.filterMap Call.draw).length + prior.length := by
  intro t u combined prior total
  obtain ⟨cpu,_,_,_,full,_,len⟩ := recorded_rechecks bind role root cores done ok
  have old : u = visible t prior := recorded_blake t u cpu extra z
  have both : seen (records c l vs) ++ u = visible combined total :=
    recorded_blake combined _ full extra z
  have first := WorkView.shape (mode t) t.next prior
  have second := WorkView.shape (mode combined) combined.next total
  have keys := (no_new_requests done ok).1
  change ((seen (records c l vs) ++ u).map Prod.fst).toFinset = (u.map Prod.fst).toFinset at keys
  change (seen (records c l vs) ++ u).length = _ + u.length at len
  rw [both,old] at keys len
  unfold visible at keys len
  rw [first.1,second.1] at keys
  rw [first.2,second.2] at len
  refine ⟨?_,len⟩
  ext j
  have same := Finset.ext_iff.mp keys j
  simpa only [Adaptive.keys,List.mem_toFinset] using same

open NativeSampler.DrawLayout.Paired (Key tableHash)
variable {e : Nat}

def raw (s : Scenario J K) (f : Table e) : Seen J → Finset (Key e)
  | [] => ∅
  | (j,v)::h => TableMass.keys (mode s j) (s.req j) f (Worker.Events.depth v) ∪ raw s f h

theorem raw_play (s : Scenario J K) (f : Table e) (m : Nat) (h : Seen J) :
    raw s f (play s.next (atHash s.req (mode s) (tableHash f)) m h) =
      TableMass.visitsRaw s f m h ∪ raw s f h := by
  induction m generalizing h with
  | zero => simp only [play,TableMass.visitsRaw,Finset.empty_union]
  | succ m ih =>
    rw [play,TableMass.visitsRaw]
    cases step : s.next h with
    | none => simp only [Finset.empty_union]
    | some p =>
      obtain ⟨j,k⟩ := p
      have depth : Worker.Events.depth (atHash s.req (mode s) (tableHash f) j k) = k := by
        unfold atHash
        cases k <;> cases mode s j <;> rfl
      simp only [ih,raw,depth,Finset.union_assoc]
      rw [Finset.union_left_comm]

theorem raw_touched (s : Scenario J K) (f : Table e) :
    raw s f (DecisionTransfer.tablePlay e s f) = TableMass.touched s f := by
  rw [DecisionTransfer.tablePlay,raw_play,raw,Finset.union_empty]
  rfl

theorem raw_reread (s : Scenario J K) (f : Table e)
    {j : J} {v w : Visible} {h : Seen J} (old : (j,w) ∈ h)
    (depth : Worker.Events.depth v = .probe ∨ Worker.Events.depth w = .full) :
    raw s f ((j,v) :: h) = raw s f h := by
  have sub : TableMass.keys (mode s j) (s.req j) f (Worker.Events.depth v) ⊆
      TableMass.keys (mode s j) (s.req j) f (Worker.Events.depth w) := by
    cases a : Worker.Events.depth v <;> cases b : Worker.Events.depth w
    · exact Finset.Subset.refl _
    · rw [TableMass.keys,TableMass.keys,Finset.singleton_subset_iff]
      exact Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Or.inr (by decide)⟩,rfl⟩
    · simp [a,b] at depth
    · exact Finset.Subset.refl _
  rw [raw,Finset.union_eq_right]
  induction h with
  | nil => contradiction
  | cons p h ih =>
    obtain ⟨j',x⟩ := p
    rw [raw]
    rcases List.mem_cons.mp old with eq | mem
    · cases eq
      exact Finset.Subset.trans sub Finset.subset_union_left
    · exact Finset.Subset.trans (ih mem) Finset.subset_union_right

theorem raw_repeats (s : Scenario J K) (f : Table e) (h extra : Seen J)
    (old : ∀ p ∈ extra, ∃ w, (p.1,w) ∈ h ∧
      (Worker.Events.depth p.2 = .probe ∨ Worker.Events.depth w = .full)) :
    raw s f (extra ++ h) = raw s f h := by
  induction extra with
  | nil => rfl
  | cons p extra ih =>
    obtain ⟨j,v⟩ := p
    obtain ⟨w,hw,same⟩ := old _ (List.mem_cons_self ..)
    rw [List.cons_append,raw_reread s f (List.mem_append_right extra hw) same]
    exact ih (fun q hq => old _ (List.mem_cons_of_mem _ hq))

/-- Arbitrary work-only rechecks and repeated draws on the winner add
no table addresses to the original footprint, for each fixed table. -/
theorem same_footprint (s : Scenario J K) (f : Table e)
    (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (ok : replay l ns calls bs = some vs)
    (only : ∀ a ∈ calls, a.draw.isSome = true → a.nonce = winner) :
    let u := initialReads c l xs winner r
    raw s f (seen (records c l vs) ++ u) = raw s f u := by
  intro u
  obtain ⟨log,order,_,paid,_⟩ := finished done
  obtain ⟨_,map,_,valid⟩ := (replay_iff _ _ _ _ _).mp ok
  apply raw_repeats
  intro p hp
  obtain ⟨v,hv,eq,how⟩ := seen_entry hp
  rw [eq]
  rcases how with work | ⟨has,_⟩
  · obtain ⟨w,hw⟩ := already c log order (valid v hv).issued
    exact ⟨.word w,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),
      Or.inl (by rw [work]; rfl)⟩
  · have same := only v.call (by rw [map]; exact List.mem_map_of_mem hv) has
    rw [Visit.key,same]
    refine ⟨(r.project l).view,List.mem_cons_self ..,Or.inr ?_⟩
    rw [FinalizeRead.Row.project,ite_eq_left paid]
    cases l.src.isMemory <;> rfl

private theorem raw_append (s : Scenario J K) (f : Table e) (a b : Seen J) :
    raw s f (a ++ b) = raw s f a ∪ raw s f b := by
  induction a with
  | nil => simp [raw]
  | cons p a ih =>
    obtain ⟨j,v⟩ := p
    rw [List.cons_append,raw,ih,raw,Finset.union_assoc]

def drawPositions (cs : List Call) : Finset UInt64 :=
  (cs.filterMap (fun a => if a.draw.isSome then some a.nonce else none)).toFinset

/-- General footprint identity, including multiple draws at a different
passing position. Take the union over distinct draw nonces. Root and
link aliases, including the winner's original links, count only once. -/
theorem footprint (s : Scenario J K) (f : Table e)
    (done : finish c l ns ps packets xs winner verify padded reduced last = some r)
    (ok : replay l ns calls bs = some vs) :
    let u := initialReads c l xs winner r
    raw s f (seen (records c l vs) ++ u) = raw s f u ∪
      (drawPositions calls).biUnion (fun m =>
        let j := c.header.key m.toNat
        TableMass.keys (mode s j) (s.req j) f .full) := by
  intro u
  obtain ⟨log,order,_⟩ := finished done
  obtain ⟨_,rfl,rfl,valid⟩ := (replay_iff _ _ _ _ _).mp ok
  clear ok
  induction vs with
  | nil => simp [records,drawPositions,seen,HashRead.history]
  | cons v vs ih =>
    have val := valid v (List.mem_cons_self ..)
    obtain ⟨w,hw⟩ := already c log order val.issued
    have old : (v.key c,Visible.word w) ∈ u :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    let pre := seen (records c l vs)
    let work := (v.key c,v.row.verify.view)
    have workFree : raw s f (work :: u) = raw s f u :=
      raw_reread s f old (Or.inl rfl)
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    rw [raw_append] at tail
    have splitHistory : seen (records c l (v :: vs)) = pre ++ seen (v.records c l) := by
      simp only [pre,records,List.flatMap_cons,seen,HashRead.history,List.map_append,
        List.reverse_append]
    rw [splitHistory,List.append_assoc,raw_append]
    cases eq : v.call.draw with
    | none =>
      have head : seen (v.records c l) = [work] := by rw [Visit.records,eq]; rfl
      have draws : drawPositions ((v :: vs).map Visit.call) =
          drawPositions (vs.map Visit.call) := by simp [drawPositions,eq]
      rw [head,List.singleton_append,workFree,draws]
      exact tail
    | some d =>
      have head : seen (v.records c l) = [(v.key c,(v.row.project l).view),work] := by
        rw [Visit.records,eq]; rfl
      have full : Worker.Events.depth (v.row.project l).view = .full := by
        rw [FinalizeRead.Row.project,ite_eq_left (val.paid eq)]
        cases l.src.isMemory <;> rfl
      have draws : drawPositions ((v :: vs).map Visit.call) =
          insert v.call.nonce (drawPositions (vs.map Visit.call)) := by simp [drawPositions,eq]
      rw [head,List.cons_append,List.singleton_append,raw,workFree,full,draws,
        Finset.biUnion_insert,Finset.union_left_comm]
      dsimp only [pre,Visit.key]
      rw [tail,Finset.union_left_comm]

#print axioms draw_decode
#print axioms draw_iff
#print axioms visit_iff
#print axioms parse_iff
#print axioms replay_iff
#print axioms boundaries
#print axioms same_row
#print axioms Valid.paid
#print axioms Valid.native
#print axioms fromRaw_iff
#print axioms Valid.consumed
#print axioms iterator_iff
#print axioms agree
#print axioms Valid.issued_probe
#print axioms binding_at
#print axioms pass_eq
#print axioms key_iff
#print axioms rejected_only
#print axioms physical
#print axioms matching_records
#print axioms native_records
#print axioms chronology
#print axioms events_verify
#print axioms sentinel_binding
#print axioms append_scan
#print axioms failed_audit
#print axioms joined_complete
#print axioms append_audit
#print axioms extend_audit
#print axioms finished
#print axioms post_state
#print axioms recorded_rechecks
#print axioms recorded_audit
#print axioms already
#print axioms no_new_requests
#print axioms billed
#print axioms raw_play
#print axioms raw_touched
#print axioms raw_reread
#print axioms raw_repeats
#print axioms same_footprint
#print axioms footprint

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.RepeatReads
