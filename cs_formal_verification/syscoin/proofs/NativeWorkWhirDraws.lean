import NativeWorkWhirOpenings
import NativeWorkVerifierReads

/-!
First Unified shift of the FF09 retained reader. Rebuild the three WHIR
work rows and the independent post-query block from the callback's actual
commitments and nonce limbs. Parse the surrounding observations from
the same reader file.
Project the raw data out of the audited bytes, before sorting or dropping
any positions. Binding residuals use the original opening interface.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.WhirLocal.Draws
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Whir
open RetainedEpilogue.Unified.Blake (hashes)
open RetainedEpilogue.Unified.Gkr (Output)
open NC4.Sidecar (Word Words Plan Walk stream run run_complete)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes)
open Blocks.Concrete
open VerifierReads (Entry Extra)
open Openings (Located Segment frontPlan)
open V33.NativeRoute.Settlement (cache)

attribute [local irreducible] hashes Gkr.draw drawWords bitsAt frontPlan

/-- The first callback begins after 271 retained header words. The
generated front reader determines its own length. -/
def recoverInput (src : Words) : Option (Output × Input) := do
  let g ← run V33.Pinned.Anchors.fastTables false (frontPlan (src.take 271)) (src.drop 271)
  let p ← run V33.Pinned.Anchors.fastTables false (preamble hashes g.answer Plan.done) g.rest
  return (g.answer,p.answer)

variable {src : Words} {a : Segment} {o : Output} {x : Input}

theorem recovered (h : Located src 271 a) :
    recoverInput src = some (a.o,a.x) ∧
    (Openings.window src 271 a.width).read =
      some (a.batch.init,a.o,{ a.x with queryNonce := [] }) := by
  refine ⟨?_,h.window_read⟩
  obtain ⟨rest,eq⟩ := h.split
  have w : Walk cache (preamble hashes a.o Plan.done) (a.x.events a.o) a.x :=
    preamble_iff.mpr ⟨_,[],h.evidence.input,h.evidence.work,(List.append_nil _).symm,.done _⟩
  rw [recoverInput,V33.Pinned.Anchors.fast_eq,eq,run_complete h.front]
  simp only [Bind.bind,Option.bind]
  rw [h.evidence.trace,stream_cat,List.append_assoc,run_complete w]
  rfl

/-- Only the lookup, the terminal GKR work check and the observations
following this shift are supplied. No WHIR row, draw or index is input. -/
structure Surround where
  lookup : Entry
  batch : FinalizeRead.Row
  later : List Entry
  memory : Entry

def single (r : FinalizeRead.Row) : Entry := ⟨r,1,[]⟩

def row (seed : Seed) (nonce : Words) (bits : Nat) : FinalizeRead.Row :=
  ⟨seed.get,nonce[0]?.getD 0,nonce[1]?.getD 0,BitVec.ofNat 32 bits,
    (Gkr.proofSeed hashes seed nonce).get⟩

def foldSource (o : Output) (x : Input) :=
  hashes.chain o.seed (x.coeff ++ List.ofFn (omitted o x.coeff))

def oodSource (o : Output) (x : Input) := hashes.chain (x.alphaSeed hashes o) x.cap
def querySource (o : Output) (x : Input) := hashes.chain (x.oodSeed hashes o) x.value

def folding (o : Output) (x : Input) :=
  single (row (foldSource o x) x.nonce cfg.foldBits)

def outside (o : Output) (x : Input) :=
  single (row (oodSource o x) x.oodNonce cfg.oodBits)

/-- The query digest is block zero. Block 19 is the last returned
state, then a separate one-block draw starts after one more hash. -/
def fresh (o : Output) (x : Input) :=
  hashes.hash (List.ofFn (drawWords hashes (x.querySeed hashes o)).2)

def queries (o : Output) (x : Input) : Entry :=
  ⟨row (querySource o x) x.queryNonce cfg.queryBits,
    cfg.drawWords / dims.digest,[⟨1,(fresh o x).get⟩]⟩

def Surround.entries (c : Surround) (o : Output) (x : Input) :=
  c.lookup :: single c.batch :: folding o x :: outside o x :: queries o x :: c.later

/-- Exact comparison to the full serialized log. The batch digest is
the bridge to GKR. Its earlier origin is a separate obligation. -/
def check (src : Words) (c : Surround) (bs : List Byte) : Bool :=
  match recoverInput src with
  | none => false
  | some (o,x) =>
    ReadCheck.block c.batch.output o.seed.get &&
      VerifierReads.audit (c.entries o x) c.memory bs

variable {c : Surround} {bs : List Byte}

structure Verified (c : Surround) (bs : List Byte) (o : Output) (x : Input) : Prop where
  shape : x.shape
  batch : c.batch.output = o.seed.get
  log : VerifierReads.audit (c.entries o x) c.memory bs = true

theorem verified (h : Located src 271 a) (ok : check src c bs = true) :
    Verified c bs a.o a.x := by
  simp only [check,(recovered h).1,ReadCheck.block,Bool.and_eq_true,
    decide_eq_true_eq,List.ofFn_inj] at ok
  exact ⟨h.evidence.input,ok.1,ok.2⟩

theorem profile :
    VerifierReads.schedule.take 5 = [5,10,cfg.foldBits,cfg.oodBits,cfg.queryBits] ∧
    cfg.foldBits = 6 ∧ cfg.oodBits = 10 ∧ cfg.queryBits = 19 ∧
    cfg.drawWords / dims.digest = 20 ∧ cfg.count = 201 ∧ cfg.width = 25 ∧
    ((2:Nat)^32-1) >>> cfg.queryBits = 8191 := by decide +kernel

/-- Raw work observation in Rust order. In particular both nonce limbs
precede the width. -/
def verifyWords (s : Seed) (nonce : Words) (bits : Nat) : Words :=
  [0] ++ List.ofFn s ++ nonce ++ [BitVec.ofNat 32 bits] ++
    List.ofFn (Gkr.proofSeed hashes s nonce)

def oneBlock (s : Seed) (nonce : Words) (bits : Nat) : Words :=
  verifyWords s nonce bits ++ VerifierReads.raw 1 (List.ofFn (Gkr.proofSeed hashes s nonce))

/-- The lookup can contain other draws. Its actual length determines
the offset of the first query RAW tag in u32s. -/
def Surround.start (c : Surround) := (c.lookup.words false).length + 113

def leading (c : Surround) (o : Output) (x : Input) : Words :=
  c.lookup.words false ++ (single c.batch).words false ++
    oneBlock (foldSource o x) x.nonce 6 ++ oneBlock (oodSource o x) x.oodNonce 10 ++
    verifyWords (querySource o x) x.queryNonce 19

private theorem draw_one (s : Seed) : (Gkr.draw hashes s 1).1 = List.ofFn s := by
  rw [Gkr.draw]; simp only [ite_true,List.append_nil]

private theorem draw_same {s t : Seed} (eq : s.get = t.get) (n : Nat) :
    Gkr.draw hashes s (n+2) = Gkr.draw hashes t (n+2) := by
  rw [Gkr.draw,Gkr.draw.eq_2 hashes t (n+1)]
  simp only [Nat.succ_ne_zero,↓reduceIte,eq]

private theorem block_get (b : HashRead.Block) : (VerifierReads.seedOf b).get = b := by
  funext j
  simp only [VerifierReads.seedOf,Seed.get,List.getElem?_toArray,List.getElem?_ofFn,
    dite_eq_left j.isLt,Option.getD_some]

private theorem verify_row (s : Seed) (v : Words) (bits : Nat) (len : v.length = 2) :
    0 :: (row s v bits).words = verifyWords s v bits := by
  obtain ⟨lo,hi,rfl⟩ := List.length_eq_two.mp len
  simp only [row,FinalizeRead.Row.words,verifyWords,List.append_assoc,List.cons_append,
    List.nil_append]
  rfl

private theorem single_words (r : FinalizeRead.Row) :
    (single r).words false = (0 :: r.words) ++ VerifierReads.raw 1 (List.ofFn r.output) := by
  simp only [single,Entry.words,Entry.body,Entry.padded,draw_one,FinalizeRead.post_words,
    Bool.false_eq_true,↓reduceIte,List.flatMap_nil,List.append_nil,List.cons_append]

private theorem one_eq (s : Seed) (v : Words) (bits : Nat) (len : v.length = 2) :
    (single (row s v bits)).words false = oneBlock s v bits := by
  rw [single_words,verify_row s v bits len]
  rfl

private theorem query_eq (h : x.queryNonce.length = 2) :
    (queries o x).words false = verifyWords (querySource o x) x.queryNonce 19 ++
      VerifierReads.raw 20 (drawWords hashes (x.querySeed hashes o)).1 ++
      VerifierReads.raw 1 (List.ofFn (fresh o x)) := by
  let r := row (querySource o x) x.queryNonce 19
  have same : r.post.get = (x.querySeed hashes o).get := FinalizeRead.post_words r
  have draw : (Gkr.draw hashes r.post 20).1 = (drawWords hashes (x.querySeed hashes o)).1 := by
    rw [draw_same same 18,drawWords]; rfl
  change ((0 :: (r.words ++ VerifierReads.raw 20 (Gkr.draw hashes r.post 20).1)) ++
    [Extra.mk 1 (fresh o x).get].flatMap Extra.words) = _
  rw [draw,← List.cons_append,show 0 :: r.words =
    verifyWords (querySource o x) x.queryNonce 19 from verify_row _ _ _ h]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Extra.words,draw_one,block_get]

private theorem raw_one_len (b : HashRead.Block) :
    (VerifierReads.raw 1 (List.ofFn b)).length = 11 := by
  simp [VerifierReads.raw,List.range_succ]

private theorem record_len (s : Seed) (v : Words) (bits : Nat) (h : v.length = 2) :
    (verifyWords s v bits).length = 20 := by
  simp [verifyWords,h]

private theorem one_len (s : Seed) (v : Words) (bits : Nat) (h : v.length = 2) :
    (oneBlock s v bits).length = 31 := by
  rw [oneBlock,List.length_append,record_len _ _ _ h,raw_one_len]

theorem Verified.framing (v : Verified c bs o x) :
    (leading c o x).length = c.start ∧
    bs = bytesOf (leading c o x ++
      (VerifierReads.raw 20 (drawWords hashes (x.querySeed hashes o)).1 ++
      (VerifierReads.raw 1 (List.ofFn (fresh o x)) ++
      (c.later.flatMap (fun e => e.words false) ++ c.memory.words true)))) := by
  obtain ⟨_,_,f,_,d,_,_,q⟩ := v.shape
  constructor
  · have len : ((single c.batch).words false).length = 31 := by
      rw [single_words,List.length_append,List.length_cons,(FinalizeRead.size _).1,raw_one_len]
    simp only [leading,Surround.start,List.length_append,len,one_len _ _ _ f,one_len _ _ _ d,
      record_len _ _ _ q]
  · have wire := (VerifierReads.accounted v.log).2.2.2.2.1
    rw [wire,VerifierReads.wire,Surround.entries]
    simp only [List.flatMap_cons,folding,outside,one_eq _ _ _ f,one_eq _ _ _ d,
      query_eq q,leading,List.append_assoc]
    rfl

/-- Remove the three framing words of each raw observation only after
checking the entire byte sequence, including its tags, indices and counts. -/
def payload : Nat → Words → Words
  | 0, _ => []
  | n+1, ws => (ws.drop 3).take 8 ++ payload n (ws.drop 11)

private def chunk (ws : Words) (k : Nat) := (ws.drop (8*k)).take 8

private theorem chunks (n : Nat) (ws : Words) :
    (List.range n).flatMap (chunk ws) = ws.take (8*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,Nat.mul_succ,List.take_add]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,chunk]

private theorem unframe (n : Nat) (ws tail : Words) (hw : ws.length = 8*n) :
    (VerifierReads.raw n ws).length = 11*n ∧
      payload n (VerifierReads.raw n ws ++ tail) = ws := by
  let block := fun k => [1,BitVec.ofNat 32 k,BitVec.ofNat 32 n] ++ chunk ws k
  have split (ks : List Nat) (small : ∀ i ∈ ks, i < n) :
      (ks.flatMap block).length = 11*ks.length ∧
        payload ks.length (ks.flatMap block ++ tail) = ks.flatMap (chunk ws) := by
    induction ks with
    | nil => simp [payload]
    | cons k ks ih =>
      obtain ⟨len,read⟩ := ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
      have inside := small k List.mem_cons_self
      have eight : (chunk ws k).length = 8 := by
        rw [chunk,List.length_take,List.length_drop,hw]; omega
      have width : (block k).length = 11 := by
        rw [show block k = [1,BitVec.ofNat 32 k,BitVec.ofNat 32 n] ++ chunk ws k from rfl,
          List.length_append,eight]; rfl
      rw [List.flatMap_cons,List.length_cons,List.length_append,width,len]
      constructor
      · omega
      rw [List.append_assoc,payload,List.drop_left' width,read,List.flatMap_cons]
      have hdr : [1,BitVec.ofNat 32 k,BitVec.ofNat 32 n].length = 3 := rfl
      unfold block
      rw [List.append_assoc,List.drop_left' hdr,List.take_left' eight]
  have h := split (List.range n) (fun _ h => List.mem_range.mp h)
  rw [List.length_range,chunks,← hw,List.take_length] at h
  exact h

structure WordsRead where
  raw : Words
  delta : Words

/-- Read the 20 query blocks and then the independent delta block
directly from the byte file. The latter begins 220 words later. -/
def read (c : Surround) (bs : List Byte) : WordsRead :=
  let start := ((wordsOf bs).getD []).drop c.start
  ⟨payload 20 start,payload 1 (start.drop 220)⟩

def WordsRead.tail (d : WordsRead) := d.raw.drop 1

private theorem fresh_eq (h : Hashes) (o : Output) (x : Input) :
    (beginRound h o x).seed = h.hash (List.ofFn (drawWords h (x.querySeed h o)).2) ∧
    (beginRound h o x).delta =
      Ext.get ((List.ofFn (beginRound h o x).seed).map reduceRaw) 0 ∧
    (beginRound h o x).queries = ordered (queryWords h o x) := by
  unfold beginRound queryWords
  generalize drawWords h (x.querySeed h o) = pair
  cases pair
  exact ⟨rfl,rfl,rfl⟩

private theorem draw_twenty (h : Hashes) (s : Seed) :
    drawWords h s = Gkr.draw h s 20 := by unfold drawWords; rfl

attribute [local irreducible] Input.querySeed beginRound

theorem Verified.words (v : Verified c bs o x) :
    (read c bs).raw = (drawWords hashes (x.querySeed hashes o)).1 ∧
    (read c bs).delta = List.ofFn (setupRound o x).seed := by
  obtain ⟨len,eq⟩ := v.framing
  let ds := List.ofFn (fresh o x)
  let tail := c.later.flatMap (fun e => e.words false) ++ c.memory.words true
  have full := unframe 20 (drawWords hashes (x.querySeed hashes o)).1
    (VerifierReads.raw 1 ds ++ tail) (by rw [draw_twenty,drawn])
  have last := unframe 1 ds tail (by rw [show ds = List.ofFn (fresh o x) from rfl,
    List.length_ofFn])
  have endSeed : (setupRound o x).seed = fresh o x := (fresh_eq hashes o x).1
  rw [eq,read,words_bytes,Option.getD_some,List.drop_left' len]
  dsimp only
  rw [List.drop_left' full.1,endSeed]
  exact ⟨full.2,last.2⟩

theorem Verified.blocks (v : Verified c bs o x) :
    (∀ b < 20, ∀ j : Fin 8, (read c bs).raw[8*b + j.val]? =
      some (Transcript.digest (x.querySeed hashes o) b j)) ∧
    ∀ j : Fin 8, (read c bs).delta[j.val]? =
      some (Transcript.digest (x.querySeed hashes o) 20 j) := by
  let z := Transcript.digest (x.querySeed hashes o)
  have hd := Transcript.draw_blocks hashes z 19 (fun _ _ => rfl)
  rw [show z 0 = x.querySeed hashes o from rfl,← draw_twenty] at hd
  rw [v.words.1,v.words.2]
  refine ⟨fun b hb j => hd.2 b (Nat.le_of_lt_succ hb) j,?_⟩
  intro j
  rw [List.getElem?_ofFn,dite_eq_left j.isLt,(fresh_eq hashes o x).1,hd.1]
  rfl

/-- The two one-block draws before the queries. The batch, fold and OOD
records each occupy 20 verification words followed by an 11-word RAW. -/
def prior (c : Surround) (bs : List Byte) : Words × Words :=
  let ws := ((wordsOf bs).getD []).drop ((c.lookup.words false).length + 31)
  (payload 1 (ws.drop 20),payload 1 ((ws.drop 31).drop 20))

private theorem read_one (s : Seed) (nonce tail : Words) (n : Nat) (h : nonce.length = 2) :
    payload 1 ((oneBlock s nonce n ++ tail).drop 20) =
      List.ofFn (Gkr.proofSeed hashes s nonce) := by
  rw [oneBlock,List.append_assoc,List.drop_left' (record_len s nonce n h)]
  exact (unframe 1 _ tail (by rw [List.length_ofFn])).2

theorem Verified.prior (v : Verified c bs o x) :
    (Draws.prior c bs).1 = List.ofFn (x.alphaSeed hashes o) ∧
    (Draws.prior c bs).2 = List.ofFn (x.oodSeed hashes o) := by
  obtain ⟨_,_,fold,_,ood,_⟩ := v.shape
  have pre : (c.lookup.words false ++ (single c.batch).words false).length =
      (c.lookup.words false).length + 31 := by
    rw [List.length_append,single_words,List.length_append,List.length_cons,
      (FinalizeRead.size _).1,raw_one_len]
  rw [Draws.prior,v.framing.2,words_bytes,Option.getD_some,leading]
  simp only [List.append_assoc]
  rw [← List.append_assoc (c.lookup.words false),List.drop_left' pre,
    List.drop_left' (one_len _ _ _ fold),read_one _ _ _ _ fold,read_one _ _ _ _ ood]
  exact ⟨rfl,rfl⟩

private theorem chain (s t : Seed) (v : Words) (eq : s.get = t.get) :
    hashes.chain s v = hashes.chain t v := by
  unfold hashes
  dsimp only
  rw [eq]

/-- Read the preceding states from the recorded blocks, in order.
The OOD commitment uses the cap. The query commitment uses the OOD
value. The fold absorbs the inferred coefficient as well as the two
explicit ones. -/
theorem Verified.origins (v : Verified c bs o x) :
    foldSource o x = hashes.chain c.batch.post (x.coeff ++ List.ofFn (omitted o x.coeff)) ∧
    oodSource o x = hashes.chain ⟨(Draws.prior c bs).1.toArray⟩ x.cap ∧
    querySource o x = hashes.chain ⟨(Draws.prior c bs).2.toArray⟩ x.value ∧
    (setupRound o x).alphas = [Ext.get (((Draws.prior c bs).1.drop 1).map reduceRaw) 0] ∧
    (setupRound o x).oodPoint = Ext.get (((Draws.prior c bs).2.drop 1).map reduceRaw) 0 := by
  rw [v.prior.1,v.prior.2]
  refine ⟨chain o.seed c.batch.post _ (by rw [FinalizeRead.post_words,v.batch]),
    chain _ _ _ (block_get _).symm,chain _ _ _ (block_get _).symm,?_⟩
  unfold setupRound beginRound
  generalize drawWords hashes (x.querySeed hashes o) = pair
  cases pair
  exact ⟨rfl,rfl⟩

/-- Widths come from the pinned entry schedule. Each pass follows from
the adjacent digest in the physical audit, independently of the guards
on the reconstructed WHIR preamble. -/
theorem Verified.work (v : Verified c bs o x) :
    (x.alphaSeed hashes o 0).toNat ≤ 67108863 ∧
    (x.oodSeed hashes o 0).toNat ≤ 4194303 ∧
    (x.querySeed hashes o 0).toNat ≤ 8191 := by
  have pass := (VerifierReads.accounted v.log).2.2.2.2.2
  have fold := (pass (folding o x) (by simp [Surround.entries])).2.1
  have ood := (pass (outside o x) (by simp [Surround.entries])).2.1
  have query := (pass (queries o x) (by simp [Surround.entries])).2.1
  unfold Input.querySeed
  exact ⟨of_decide_eq_true fold,of_decide_eq_true ood,of_decide_eq_true query⟩

theorem Verified.skipped (v : Verified c bs o x) :
    (read c bs).raw = x.querySeed hashes o 0 :: queryWords hashes o x ∧
    (read c bs).tail = queryWords hashes o x ∧ (read c bs).tail.length = 159 := by
  have first : (read c bs).raw[0]? = some (x.querySeed hashes o 0) := v.blocks.1 0 (by decide) 0
  have tail : (read c bs).tail = queryWords hashes o x := by
    rw [WordsRead.tail,v.words.1,queryWords]
  refine ⟨?_,tail,tail ▸ words_available hashes (x.querySeed hashes o)⟩
  rw [← tail,WordsRead.tail]
  generalize (read c bs).raw = ws at *
  cases ws with
  | nil => contradiction
  | cons w ws =>
    have eq : w = x.querySeed hashes o 0 := Option.some.inj first
    rw [eq]; rfl

/-- Exactly six words of the separate eight-word block enter Ext6.
There is no skipped word on this draw. -/
theorem Verified.delta (v : Verified c bs o x) :
    (read c bs).delta.length = 8 ∧
    (setupRound o x).delta = Ext.get (((read c bs).delta.take 6).map reduceRaw) 0 := by
  rw [v.words.2,List.length_ofFn]
  refine ⟨rfl,((fresh_eq hashes o x).2.1).trans ?_⟩
  unfold Ext.get
  apply congrArg Ext.packed
  funext j
  simp only [RetainedEpilogue.atWord,Nat.mul_zero,Nat.zero_add,List.getElem?_map,List.getElem?_take,
    ite_eq_left j.isLt]

/-- The verifier's two-u32 bit source, 64-bit shift and mask. -/
def rustIndex (lo hi : Word) (j : Nat) :=
  let w := lo.setWidth 64 ||| ((hi.setWidth 64) <<< (32 : Nat))
  ((w >>> (25*j%32)) &&& (BitVec.ofNat 64 (2^25-1))).toNat

theorem rust_bits (lo hi : Word) (j : Nat) :
    rustIndex lo hi j = (lo.toNat + hi.toNat*2^32) / 2^(startBit j % 32) % 2^25 := by
  have hlo : lo.toNat < 2^64 := by have := lo.isLt; omega
  have hhi : hi.toNat < 2^64 := by have := hi.isLt; omega
  have hh : hi.toNat <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq]; have := hi.isLt; omega
  have mask : (BitVec.ofNat 64 (2^25-1)).toNat = 2^25 - 1 := by decide
  unfold rustIndex
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_or,BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.mod_eq_of_lt hlo,Nat.mod_eq_of_lt hhi,
    Nat.mod_eq_of_lt hh,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt hi.toNat,
    Nat.shiftLeft_eq,Nat.add_comm,mask,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    Nat.mul_comm 25 j]
  rfl

def WordsRead.index (d : WordsRead) (j : Nat) :=
  rustIndex (d.tail[25*j/32]?.getD 0) (d.tail[25*j/32+1]?.getD 0) j

theorem Verified.index (v : Verified c bs o x) (j : Nat) (hj : j < 201) :
    (read c bs).index j = bitsAt (queryWords hashes o x) j ∧
      ∃ lo hi, (read c bs).raw[1+25*j/32]? = some lo ∧
        (read c bs).raw[1+(25*j/32+1)]? = some hi ∧ (read c bs).index j = rustIndex lo hi j := by
  obtain ⟨lo,hi,l,h,_,bits⟩ := draw_exact hashes (x.querySeed hashes o) j hj
  have pos : offset j = 25*j/32 := by rw [Nat.mul_comm 25 j]; rfl
  have tail := v.skipped.2.1
  change (queryWords hashes o x)[offset j]? = some lo at l
  change (queryWords hashes o x)[offset j+1]? = some hi at h
  rw [← tail,pos] at l h
  have eq : (read c bs).index j = rustIndex lo hi j := by
    rw [WordsRead.index,l,h]; rfl
  refine ⟨eq.trans ((rust_bits lo hi j).trans bits.symm),lo,hi,?_,?_,eq⟩
  · rw [WordsRead.tail,List.getElem?_drop] at l; exact l
  · rw [WordsRead.tail,List.getElem?_drop] at h; exact h

-- Reconstruct the untrusted surrounding entries to run the existing
-- whole-file audit. The equality to the regenerated wire in that audit
-- validates tags, block numbering, skipped material and the final suffix.
private def rowAt (ws : Words) : Option (FinalizeRead.Row × Words) := do
  let tag :: rest := ws | none
  guard (tag == 0)
  let r ← FinalizeRead.unpack (rest.take 19)
  return (r,rest.drop 19)

private def extras : Nat → Words → Option (List Extra × Words)
  | 0, _ => none
  | fuel+1, ws => do
    let tag :: _ :: count :: rest := ws | none
    if tag != 1 then return ([],ws)
    guard (count.toNat > 0)
    let words := rest.take 8
    let (xs,tail) ← extras fuel (ws.drop (11*count.toNat))
    return (⟨count.toNat,fun j => (words[j.val]?).getD 0⟩ :: xs,tail)

private def entryAt (ws : Words) : Option (Entry × Words) := do
  let (r,blocks) ← rowAt ws
  let (headBlock :: more,tail) ← extras blocks.length blocks | none
  return (⟨r,headBlock.count,more⟩,tail)

/-- Propose only the surrounding rows. Jump across the three WHIR
checks and all 23 raw blocks without copying any of them into the
comparison data. The lengths here are in u32 words. -/
def surround (bs : List Byte) : Option Surround := do
  let ws ← wordsOf bs
  let (lookup,rest) ← entryAt ws
  let (batch,afterBatch) ← entryAt rest
  let mut tail := afterBatch.drop (3 * 20 + 23 * 11)
  let mut later := #[]
  for _ in [:62] do
    let (e,next) ← entryAt tail
    later := later.push e
    tail := next
  let (memory,_) ← rowAt tail
  return ⟨lookup,batch.row,later.toList,⟨memory,6,[]⟩⟩

/-- Executable client for the pinned two-slot reader format. No parsed
work row, block count, opening index or GKR offset is supplied. -/
def inspect (src : Words) (bs : List Byte) : Option WordsRead := do
  let c ← surround bs
  if check src c bs then some (read c bs) else none

variable {d : WordsRead}

theorem inspected (h : Located src 271 a) (ok : inspect src bs = some d) :
    ∃ c, surround bs = some c ∧ Verified c bs a.o a.x ∧ d = read c bs := by
  simp only [inspect,Bind.bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
    Option.some.injEq] at ok
  obtain ⟨c,found,good,rfl⟩ := ok
  exact ⟨c,found,verified h good,rfl⟩

/-- Original draw order is kept in q even for equal addresses. -/
def WordsRead.schedule (d : WordsRead) : List Query :=
  ((List.range 201).map fun j =>
    let raw := d.index j
    Query.mk j raw (treeIndex raw)).mergeSort Whir.first

theorem Verified.order (v : Verified c bs o x) :
    (read c bs).schedule = ordered (queryWords hashes o x) := by
  unfold WordsRead.schedule ordered
  apply congrArg (fun qs : List Query => qs.mergeSort Whir.first)
  apply List.map_congr_left
  intro j hj
  rw [(v.index j (List.mem_range.mp hj)).1]
  rfl

/-- A checked invocation at original position k. The retained offset
uses the preceding *sorted* openings including all repetitions. The
proof does not require an oracle selection to locate the invocation. -/
def AtPosition (src : Words) (a : Segment) (d : WordsRead) (k : Fin 201) : Prop :=
  ∃ before y after, a.xs = before ++ y :: after ∧ y.query.q = k.val ∧
    y.query.raw = d.index k.val ∧ y.query.tree = treeIndex (d.index k.val) ∧
    recover y.query.tree = d.index k.val ∧
    (∀ C, Openings.Bound C a.batch.init →
      y.proof.words = C.leaf (d.index k.val) ∨ Openings.Residual src 271 a C) ∧
    ∃ rest, run cache false (openThree a.batch.init y.query.tree y.next y.state.prev y.state.paths)
      (src.drop (271 + a.width + 152 + (stream false (before.flatMap Opening.events)).length)) =
        some ⟨y.proof,y.events,stream false (after.flatMap Opening.events) ++ rest⟩

structure Positions (src : Words) (a : Segment) (d : WordsRead) : Prop where
  schedule : a.xs.map Opening.query = d.schedule
  perm : ((a.xs.map Opening.query).map Query.q).Perm (List.range 201)
  orderedAt : (a.xs.map Opening.query).Pairwise fun u v =>
    u.tree < v.tree ∨ (u.tree = v.tree ∧ u.q ≤ v.q)
  each : ∀ y ∈ a.xs, y.query.q < 201 ∧ y.query.raw = d.index y.query.q ∧
    y.query.tree = treeIndex y.query.raw
  actual : ∀ k, AtPosition src a d k

theorem positions (h : Located src 271 a) (v : Verified c bs a.o a.x) :
    Positions src a (read c bs) := by
  let ws := queryWords hashes a.o a.x
  have ord : a.xs.map Opening.query = ordered ws :=
    h.evidence.openings.order.1.trans (fresh_eq hashes a.o a.x).2.2
  have perm := (congrArg (List.map Query.q) ord).symm ▸ indices ws
  have each (y : Whir.Opening) (hy : y ∈ a.xs) :
      y.query.q < 201 ∧ y.query.raw = (read c bs).index y.query.q ∧
      y.query.tree = treeIndex y.query.raw ∧ recover y.query.tree = y.query.raw := by
    have mem : y.query ∈ ordered ws := ord ▸ List.mem_map_of_mem hy
    obtain ⟨lt,raw,tree,_,_,inv⟩ := within ws _ mem
    exact ⟨lt,raw.trans (v.index _ lt).1.symm,tree,inv⟩
  refine ⟨ord.trans v.order.symm,perm,ord.symm ▸ sorted ws,?_,?_⟩
  · intro y hy
    obtain ⟨lt,raw,tree,_⟩ := each y hy
    exact ⟨lt,raw,tree⟩
  intro k
  have present := perm.mem_iff.mpr (List.mem_range.mpr k.isLt)
  obtain ⟨q,hq,hk⟩ := List.mem_map.mp present
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨left,right,split⟩ := List.mem_iff_append.mp hy
  obtain ⟨_,raw,tree,inv⟩ := each y hy
  rw [hk] at raw
  refine ⟨left,y,right,split,hk,raw,tree.trans (congrArg treeIndex raw),inv.trans raw,
    ?_,h.opening split⟩
  intro C cap
  rcases h.bind cap with auth | bad
  · exact .inl ((auth.bind y hy).trans (congrArg C.leaf raw))
  · exact .inr bad

/-- Both byte files pass their respective pinned readers. This conclusion
does not need release identity or a table-caller association. -/
theorem fromFiles {wire : V33.Guest.Buf} {files : ReleaseStream.Files}
    {r : ReleaseStream.Report} (report : ReleaseStream.check wire files = some r)
    (ok : inspect r.tr.retained bs = some d) :
    ∃ a c, Located r.tr.retained 271 a ∧ Verified c bs a.o a.x ∧ d = read c bs ∧
      Positions r.tr.retained a d ∧
      d.raw = a.x.querySeed hashes a.o 0 :: queryWords hashes a.o a.x ∧
      (a.x.querySeed hashes a.o 0).toNat ≤ 8191 ∧
      (setupRound a.o a.x).delta = Ext.get ((d.delta.take 6).map reduceRaw) 0 := by
  obtain ⟨a,h⟩ := Openings.fromReadback report
  obtain ⟨c,_,v,rfl⟩ := inspected h ok
  exact ⟨a,c,h,v,rfl,positions h v,v.skipped.1,v.work.2.2,v.delta.2⟩

open Packing (Slots)
open Transcript (Port)
variable {J : Type} [DecidableEq J] {s : Slots J} {log : Blocks.Log J}

/-- A deterministic comparison against the caller's existing log. The
same key uses the same answer, including when delta shares a word key.
No seed, hash recurrence or query index occurs in this check. -/
def recordedWord (log : Blocks.Log J) (p : Port J) : Option Nat :=
  (log.find? fun e => decide (e.1 = p.key)).map fun e => p.select e.2

def wordPorts (s : Slots J) : List (Port J) :=
  .word (s.key none) :: List.ofFn fun j : Fin 159 => .word (s.key (some j))

def lanePorts (s : Slots J) : List (Port J) :=
  List.ofFn fun j : Fin 6 => .limb s.delta j

def compareLog (s : Slots J) (log : Blocks.Log J) (d : WordsRead) : Bool :=
  decide ((wordPorts s).map (recordedWord log) = d.raw.map fun w => some w.toNat) &&
  decide ((lanePorts s).map (recordedWord log) = (d.delta.take 6).map fun w => some w.toNat)

private theorem found {ports : List (Port J)} {ws : Words} {k : Nat} {p : Port J} {w : Word}
    (eq : ports.map (recordedWord log) = ws.map fun u => some u.toNat)
    (port : ports[k]? = some p) (word : ws[k]? = some w) :
    ∃ ans, (p.key,ans) ∈ log ∧ p.select ans = w.toNat := by
  have atK := congrArg (fun l => l[k]?) eq
  simp only [List.getElem?_map,port,word,Option.map_some,Option.some.injEq] at atK
  obtain ⟨⟨key,ans⟩,mem,value⟩ := Option.map_eq_some_iff.mp atK
  have foundKey := List.find?_some mem
  have same : key = p.key := of_decide_eq_true foundKey
  subst key
  exact ⟨ans,List.mem_of_find?_eq_some mem,value⟩

omit [DecidableEq J] in
private theorem word_route {k : Nat} (lt : k < 160) :
    (wordPorts s)[k]? = Transcript.route s k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [wordPorts,List.getElem?_cons_succ,List.getElem?_ofFn,dite_eq_left (by omega),
      Transcript.route,ite_eq_right (by omega),dite_eq_left lt]
    rfl

omit [DecidableEq J] in
private theorem lane_route (j : Fin 8) :
    (lanePorts s)[j.val]? = Transcript.route s (8*20+j.val) := by
  rw [Transcript.route,ite_eq_right (by omega),dite_eq_right (by omega),
    lanePorts,List.getElem?_ofFn]
  by_cases h : j.val < 6
  · rw [dite_eq_left h,dite_eq_left (by omega)]
    congr 2
    exact Fin.ext (by simp)
  · rw [dite_eq_right h,dite_eq_right (by omega)]

/-- Discharge the R5 Recorded input from a comparison of actual payload
words with recorded caller replies. The two unused delta words remain
checked by the physical audit alone. -/
theorem Verified.recorded (v : Verified c bs o x)
    (hit : compareLog s log (read c bs) = true) : Transcript.Recorded s log o x := by
  simp only [compareLog,Bool.and_eq_true,decide_eq_true_eq] at hit
  intro b hb j p atPort
  by_cases early : b < 20
  · exact found hit.1 ((word_route (by omega : 8*b+j.val < 160)).trans atPort)
      (v.blocks.1 b early j)
  have eq : b = 20 := by omega
  subst b
  have lane := (lane_route (s := s) j).trans atPort
  have used : j.val < 6 := by
    by_contra no
    rw [lanePorts,List.getElem?_ofFn,dite_eq_right no] at lane
    contradiction
  exact found hit.2 lane (by rw [List.getElem?_take,ite_eq_left used,v.blocks.2 j])

open WorkStops.CPU
open Blocks.Concrete.Composition (VectorTable)
open Syscoin.BabyBear6.E39610A6 Polynomial
attribute [local irreducible] NativeMemoryTrials.space FreshTrials.draws Fintype.card

variable {κ ι : Type} {n : Nat} {game : Scenario J κ} {f : VectorTable J}

private theorem six (z : Seed) :
    deltaWords z = ((List.ofFn z.get).take 6).map BitVec.toNat := by
  apply List.ext_getElem
  · simp [deltaWords,NativeSampler.words]
  · intro i h1 h2
    simp only [deltaWords,NativeSampler.words,List.getElem_ofFn,List.getElem_map,
      List.getElem_take]
    rfl

/-- The ideal sample has the observed work word, all extracted fields at
their original indices and exactly the first six words of the final block.
This equality makes no distributional claim for a fixed reader file. -/
theorem sample (h : Located src 271 a) (ok : inspect src bs = some d)
    (hit : compareLog s (Bridge.trace game f) d = true)
    (lists : Packing.Lists (Packing.Context s)) :
    let q := Packing.sample s lists f
    passes q ∧ d.raw[0]?.map BitVec.toNat = some q.workWord ∧
      (∀ j < 201, q.raw j = d.index j) ∧
      q.block = (d.delta.take 6).map BitVec.toNat ∧
      (∀ j : Fin 201, (Packing.field (Packing.productTable s) j f).val = d.index j.val) ∧
      (∀ y ∈ a.xs, y.query.raw = q.raw y.query.q) := by
  obtain ⟨c,_,v,rfl⟩ := inspected h ok
  have e := (v.recorded hit).emission
  obtain ⟨work,raw,block⟩ := e.projections lists
  dsimp only
  refine ⟨?_,?_,fun j hj => (raw j hj).trans (v.index j hj).1.symm,?_,?_,?_⟩
  · rw [passes,work]
    exact v.work.2.2
  · rw [v.skipped.1,work]; rfl
  · rw [block,v.words.2,six]
  · intro j
    exact (e.field j).trans (v.index j.val j.isLt).1.symm
  · intro y hy
    obtain ⟨lt,eq,_⟩ := (positions h v).each y hy
    exact eq.trans ((v.index _ lt).1.trans (raw _ lt).symm)

/-- Direct composition with the R5 opening and list proofs. Caller
association and pre-query capture stay explicit. The former Recorded
premise is derived from the byte checker and the word-level log check. -/
theorem compose {sched : TraceEvents.Schedule J ι n} {id : ι}
    {origin : Blocks.Log J → Option (V33.Guest.Buf × ReleaseStream.Files)}
    {wire : V33.Guest.Buf} {files : ReleaseStream.Files} {r : ReleaseStream.Report}
    (file : origin (Bridge.trace game f) = some (wire,files))
    (report : ReleaseStream.check wire files = some r)
    (ok : inspect r.tr.retained bs = some d)
    (hit : compareLog (sched.slots id) (Bridge.trace game f) d = true)
    (D : Openings.Selection) (R : Openings.Projection (sched.slots id))
    (layout : sched.lists id = ShiftLists.lists (R.support D).before) :
    ∃ a, Located r.tr.retained 271 a ∧ Positions r.tr.retained a d ∧
      ∀ P : L[X], Openings.Captured R game f (Openings.window r.tr.retained 271 a.width) →
        Openings.Bound (D.trees a.batch.init) a.batch.init →
        (D.frame a).Separated →
        (D.source a.batch.init a.o a.x).oracle.Close P →
        (D.source a.batch.init a.o a.x).scope P →
        Host.Tower.decode a.r.claim = ShiftLists.accumulator a.o a.r P →
        ResidualRows.Shift game sched id f ∨
          Openings.Residual r.tr.retained 271 a (D.trees a.batch.init) := by
  obtain ⟨a,h,link,_⟩ := Openings.checked file report
  obtain ⟨c,_,v,rfl⟩ := inspected h ok
  refine ⟨a,h,positions h v,?_⟩
  intro P prior cap sep close sel eq
  exact (Openings.firstShift (link := Openings.readbackLink origin) h D R layout prior link
    (v.recorded hit) cap sep close sel eq).imp_left RoundCases.shift

#print axioms recovered
#print axioms verified
#print axioms profile
#print axioms Verified.framing
#print axioms Verified.words
#print axioms Verified.blocks
#print axioms Verified.prior
#print axioms Verified.origins
#print axioms Verified.work
#print axioms Verified.skipped
#print axioms Verified.delta
#print axioms rust_bits
#print axioms Verified.index
#print axioms inspected
#print axioms Verified.order
#print axioms positions
#print axioms fromFiles
#print axioms Verified.recorded
#print axioms sample
#print axioms compose

end Ledger.NativeAdaptiveOracle.WhirLocal.Draws
