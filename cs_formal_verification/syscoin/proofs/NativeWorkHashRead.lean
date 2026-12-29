import NativeWorkConcrete
import NativeStatementFold

/-! SYSCOIN. Deterministic FF09 lookup/memory replay. Chronological
entries include losses and rechecks. No distributional assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.HashRead

open WorkView NativeAttempts
open NativeSampler.DrawLayout (work stream)
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

abbrev Block := Fin 8 → Word

inductive Source where
  | lookup (kind : Kind) (init : Initial) (hdr : Words)
  | memory (hdr : Words) (count : Word) (machines delegations : Words)

def Source.message : Source → Words
  | .lookup _ init hdr => init.message hdr
  | .memory hdr b ms ds => Statement.header hdr ++ ms ++ Statement.tag b ++ ds

def Source.seed (src : Source) : Seed := Blake.hashes.hash src.message

def Source.slot : Source → Slot
  | .lookup k .. => .lookup k
  | .memory .. => .memory

def Source.isMemory : Source → Bool
  | .lookup .. => false
  | .memory .. => true

def Source.width : Source → Nat
  | .lookup k .. => (table .ff09 k).work
  | .memory .. => Statement.workBits

theorem lookup_seed (k : Kind) (b : Batch) (hdr : Words) :
    (Source.lookup k b.init hdr).seed = NativeLookupHash.seed b hdr ∧
    (Source.lookup k b.init hdr).message =
      b.init.tops ++ externalWords hdr ++ b.init.setup ++ b.init.memory ++ b.init.witness :=
  ⟨rfl,rfl⟩

open Counted in
def fromPartition (sl : Statement.CompleteSlice) (enc : Bool)
    (us : List (Call Statement.Main)) (bs : List (Call Statement.Totals)) :=
  Source.memory sl.h sl.b (Statement.machines enc us) (Statement.blakes enc bs)

open Counted in
theorem memory_seed {t : NC4.Sidecar.Setup.Cache} {sl : Statement.CompleteSlice}
    {us : List (Call Statement.Main)} {bs : List (Call Statement.Totals)}
    (part : Partition t Statement.iterations sl us bs) (enc : Bool) :
    let src := fromPartition sl enc us bs
    src.message = sl.d.message ∧ src.seed = Blake.hashes.hash sl.d.message ∧
    Statement.challengeOK sl.h src.seed sl.lo sl.hi = true ∧
    ∀ j : Fin 7, (Statement.sample src.seed sl.lo sl.hi j).map NativeSampler.reduce =
      Statement.stored sl.h j := by
  let src := fromPartition sl enc us bs
  have msg : src.message = sl.d.message := (Statement.exact_message enc part).1.symm
  obtain ⟨paid,cols,_⟩ := Statement.agreement enc part
  have ok : Statement.challengeOK sl.h src.seed sl.lo sl.hi = true :=
    Statement.challengeOK_iff.mpr ⟨paid,cols⟩
  exact ⟨msg,congrArg Blake.hashes.hash msg,ok,Statement.coefficient_words ok⟩

structure Args where
  src : Source
  seed : Block
  nonce : UInt64
  lo : Word
  hi : Word
  bits : Nat

def Args.request (a : Args) : Request :=
  (fun i => Statement.encode (a.seed i), a.nonce.toFin)

def Args.message (a : Args) : Words := List.ofFn a.seed ++ [a.lo,a.hi]
def Args.root (a : Args) : Seed := Blake.hashes.hash a.message

structure Args.Valid (a : Args) : Prop where
  seed : a.seed = a.src.seed.get
  low : a.lo.toNat = a.nonce.toNat % 2^32
  high : a.hi.toNat = a.nonce.toNat / 2^32
  width : a.bits = a.src.width

variable {a : Args}

theorem encoding (h : a.Valid) :
    a.request = (Statement.digest a.src.seed,Statement.nonce a.lo a.hi) ∧
    (NativeSampler.DrawLayout.input a.request.1 a.request.2).map Statement.asWord =
      a.message ∧ a.message.length = 10 ∧
    a.root = Statement.workSeed a.src.seed a.lo a.hi := by
  have n : a.nonce.toFin = Statement.nonce a.lo a.hi := by
    apply Fin.ext
    change a.nonce.toNat = Statement.packedNonce a.lo a.hi
    rw [Statement.packedNonce,h.low,h.high,Nat.mul_comm _ (2^32)]
    exact (Nat.mod_add_div _ _).symm
  have r : a.request = (Statement.digest a.src.seed,Statement.nonce a.lo a.hi) := by
    rw [Args.request,h.seed,n]
    rfl
  refine ⟨r,?_,by simp [Args.message],?_⟩
  · rw [r,Args.message,h.seed]
    exact Statement.input _ _ _
  · rw [Args.root,Args.message,h.seed]
    rfl

/-- Check adjacent eight-word hashes, starting with the ten-word root. -/
def Chain (a : Args) {n : Nat} (d : Fin (n+1) → Block) : Prop :=
  d 0 = a.root.get ∧ ∀ i : Fin n,
    d i.succ = (Blake.hashes.hash (List.ofFn (d i.castSucc))).get

theorem chain_words {n : Nat} {d : Fin (n+1) → Block} (h : a.Valid) (links : Chain a d)
    (i : Fin (n+1)) :
    d i = (Statement.advance (Statement.workSeed a.src.seed a.lo a.hi) i.val).get := by
  induction i using Fin.induction with
  | zero => rw [links.1,(encoding h).2.2.2]; rfl
  | succ i ih =>
    rw [links.2 i,ih,Fin.val_succ,Statement.step]
    rfl

def lookupValue (d : Fin 2 → Block) : Nat × NativeSampler.LookupWork.Pair :=
  ((d 0 0).toNat,
   [(d 0 1).toNat,(d 0 2).toNat,(d 0 3).toNat,(d 0 4).toNat,(d 0 5).toNat,(d 0 6).toNat],
   [(d 0 7).toNat,(d 1 0).toNat,(d 1 1).toNat,(d 1 2).toNat,(d 1 3).toNat,(d 1 4).toNat])

-- Address, timestamp, value (low then high), then the additive column.
def column (d : Fin 6 → Block) (j : Fin 7) : NativeSampler.Memory.Lane :=
  fun i =>
    let pos := 1 + j.val * 6 + i.val
    Statement.encode (d ⟨pos / 8,by unfold pos; omega⟩ ⟨pos % 8,by omega⟩)

def memoryValue (d : Fin 6 → Block) : Nat × NativeMemoryTrials.Draw :=
  ((d 0 0).toNat,fun i => column d i.castSucc,column d 6)

private theorem digest_eq {n : Nat} {d : Fin (n+1) → Block} (h : a.Valid)
    (links : Chain a d) (i : Fin (n+1)) :
    (fun j => Statement.encode (d i j)) = Statement.result a.src.seed a.lo a.hi i.val := by
  rw [Statement.concrete,chain_words h links]
  rfl

theorem lookup_lanes {d : Fin 2 → Block} (h : a.Valid) (links : Chain a d) :
    let t := Statement.result a.src.seed a.lo a.hi
    lookupValue d = (work t,NativeSampler.DrawLayout.lookup t) := by
  dsimp only
  rw [work,NativeSampler.DrawLayout.lookup_words,
      ← show _ = Statement.result a.src.seed a.lo a.hi 0 from digest_eq h links 0,
      ← show _ = Statement.result a.src.seed a.lo a.hi 1 from digest_eq h links 1]
  rfl

theorem lookup_stored {d : Fin 2 → Block} (h : a.Valid) (links : Chain a d)
    {k : Kind} {b : Batch} {hdr : Words} (src : a.src = .lookup k b.init hdr)
    (nonce : b.nonce = [a.lo,a.hi]) :
    (lookupValue d).2.1.map NativeSampler.reduce = NativeLookupHash.stored b hdr 0 ∧
    (lookupValue d).2.2.map NativeSampler.reduce = NativeLookupHash.stored b hdr 1 := by
  rw [lookup_lanes h links,src,(lookup_seed k b hdr).1,
    NativeLookupHash.slot hdr nonce,NativeLookupHash.slot hdr nonce]
  exact ⟨rfl,rfl⟩

theorem memory_lanes {d : Fin 6 → Block} (h : a.Valid) (links : Chain a d) :
    memoryValue d =
      (NativeSampler.Memory.view (NativeMemoryStream.batch a.src.seed a.lo a.hi)).1 ∧
    ∀ j : Fin 7, column d j =
      NativeSampler.DrawLayout.sample (Statement.result a.src.seed a.lo a.hi) j.val := by
  have col (j : Fin 7) : column d j =
      NativeSampler.DrawLayout.sample (Statement.result a.src.seed a.lo a.hi) j.val := by
    funext i
    let pos := 1 + j.val * 6 + i.val
    exact congrFun (digest_eq h links ⟨pos / 8,by unfold pos; omega⟩) ⟨pos % 8,by omega⟩
  refine ⟨Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_),col⟩
  · exact congrArg Fin.val (congrFun (digest_eq h links 0) 0)
  · exact (col i.castSucc).trans (NativeMemoryStream.sampled _ _ _ i.castSucc).symm
  · exact (col 6).trans (NativeMemoryStream.sampled _ _ _ 6).symm

-- Verification records the state before the assertion. Only a separate
-- full read exposes challenges to the caller.
inductive Reading where
  | probe (word : Word) (passed : Bool)
  | verify (digest : Block) (passed : Bool)
  | lookup (blocks : Fin 2 → Block)
  | memory (blocks : Fin 6 → Block)

def Reading.depth : Reading → Read
  | .probe .. | .verify .. => .probe
  | .lookup .. | .memory .. => .full

def Reading.view : Reading → Visible
  | .probe w _ => .word w.toNat
  | .verify d _ => .word (d 0).toNat
  | .lookup d => .lookup (lookupValue d)
  | .memory d => .memory (memoryValue d)

def passes (w : Word) (bits : Nat) : Bool := decide (w.toNat ≤ (2^32-1 : Nat) >>> bits)

def Reading.Checked (a : Args) : Reading → Prop
  | .probe w ok => w = a.root 0 ∧ ok = passes w a.bits
  | .verify d ok => d = a.root.get ∧ ok = passes (d 0) a.bits
  | .lookup d => a.src.isMemory = false ∧ Chain a d
  | .memory d => a.src.isMemory = true ∧ Chain a d

theorem verification {b : Args} {w : Word} {ok ok' : Bool} {d : Block}
    (p : Reading.Checked a (.probe w ok)) (v : Reading.Checked b (.verify d ok'))
    (ha : a.Valid) (hb : b.Valid) (key : a.request = b.request) (width : a.bits = b.bits) :
    w = d 0 ∧ ok = ok' ∧ d = (Statement.workSeed b.src.seed b.lo b.hi).get := by
  have msg := (encoding ha).2.1
  rw [key,(encoding hb).2.1] at msg
  obtain ⟨pw,pk⟩ := p
  obtain ⟨vd,vk⟩ := v
  have same : w = d 0 := by rw [pw,vd,Args.root,← msg]; rfl
  exact ⟨same,by rw [pk,vk,same,width],by rw [vd,(encoding hb).2.2.2]⟩

private theorem root_word (h : a.Valid) :
    (a.root 0).toNat = work (Statement.result a.src.seed a.lo a.hi) := by
  rw [(encoding h).2.2.2,work,Statement.concrete]
  rfl

private theorem exposes {x : Reading} (h : a.Valid) (ok : Reading.Checked a x) :
    x.view = active a.src.isMemory x.depth (Statement.result a.src.seed a.lo a.hi) := by
  cases x with
  | probe w passed =>
    rw [Reading.view,ok.1,root_word h]
    rfl
  | verify d passed =>
    rw [Reading.view,ok.1]
    exact congrArg Visible.word (root_word h)
  | lookup d =>
    rw [Reading.view,ok.1,lookup_lanes h ok.2]
    rfl
  | memory d =>
    rw [Reading.view,ok.1,(memory_lanes h ok.2).1,NativeMemoryStream.batch_eq]
    rfl

private theorem realize (src : Source) (lo hi : Word) (k : Read) :
    NativeRead (Statement.digest src.seed,Statement.nonce lo hi) src.isMemory k
      (active src.isMemory k (Statement.result src.seed lo hi)) := by
  cases src with
  | lookup kind init hdr =>
    have rd := NativeRead.lookup k ⟨init,[lo,hi],[]⟩ hdr lo hi rfl
    exact (native_read rd) ▸ rd
  | memory hdr b ms ds =>
    have rd := NativeRead.memory k (Source.memory hdr b ms ds).seed lo hi
    exact (native_read rd) ▸ rd

theorem native {x : Reading} (h : a.Valid) (ok : Reading.Checked a x) :
    NativeRead a.request a.src.isMemory x.depth x.view := by
  rw [(encoding h).1,exposes h ok]
  exact realize _ _ _ _

def first : Visible → Nat
  | .word w => w
  | .lookup x => x.1
  | .memory x => x.1

private theorem work_eq (m : Bool) (k : Read) (r : Request) :
    first (active m k (stream Statement.hash r.1 r.2)) =
      work (stream Statement.hash r.1 r.2) := by
  cases m <;> cases k <;> rfl

theorem same_key {r : Request} {m m' : Bool} {k k' : Read} {x y : Visible}
    (hx : NativeRead r m k x) (hy : NativeRead r m' k' y) :
    first x = first y ∧ (m = m' → k = k' → x = y) := by
  rw [native_read hx,native_read hy,work_eq,work_eq]
  exact ⟨rfl,fun hm hk => by rw [hm,hk]⟩

variable {J K : Type}

structure Entry (J : Type) where
  key : J
  args : Args
  reading : Reading
  discarded : Bool

def Entry.pair (e : Entry J) : J × Visible := (e.key,e.reading.view)

def history (es : List (Entry J)) : Seen J := (es.map Entry.pair).reverse

theorem occurrences (es : List (Entry J)) :
    (history es).length = es.length ∧
    (history es).map Prod.fst = (es.map Entry.key).reverse := by
  simp only [history,List.length_reverse,List.length_map,List.map_reverse,List.map_map]
  exact ⟨trivial,rfl⟩

theorem at_read (before : List (Entry J)) (e : Entry J) (after : List (Entry J)) :
    history (before ++ e :: after) = history after ++ e.pair :: history before := by
  simp [history]

variable {s : Scenario J K} {es : List (Entry J)}

structure Matches (s : Scenario J K) (e : Entry J) : Prop where
  args : e.args.Valid
  words : Reading.Checked e.args e.reading
  request : s.req e.key = e.args.request
  slot : (s.test e.key).slot = some e.args.src.slot

private theorem mode_slot {src : Source} {t : Action NativeMemoryTrials.space}
    (eq : t.slot = some src.slot) : modeOf t = src.isMemory := by
  let tag : Option Slot → Bool := fun x => match x with
    | some .memory => true
    | _ => false
  have left : modeOf t = tag t.slot := by cases t <;> rfl
  rw [left,eq]
  cases src <;> rfl

theorem read_at_key {e : Entry J} (h : Matches s e) :
    NativeRead (s.req e.key) (mode s e.key) e.reading.depth e.reading.view := by
  have tag : mode s e.key = e.args.src.isMemory := mode_slot h.slot
  rw [h.request,tag]
  exact native h.args h.words

theorem repeated {e f : Entry J} (he : Matches s e) (hf : Matches s f)
    (key : e.key = f.key) :
    first e.reading.view = first f.reading.view ∧
    (e.reading.depth = f.reading.depth → e.reading.view = f.reading.view) := by
  have x := read_at_key he
  rw [key] at x
  have same := same_key x (read_at_key hf)
  exact ⟨same.1,same.2 rfl⟩

-- Use the real interleaving. Worker prefix counts do not determine it.
def Ordered (s : Scenario J K) (es : List (Entry J)) : Prop :=
  ∀ before e after, es = before ++ e :: after →
    s.next (history before) = some (e.key,e.reading.depth)

theorem authentic_log (valid : ∀ e ∈ es, Matches s e) (order : Ordered s es) :
    authentic s (history es) := by
  have go (before rest : List (Entry J)) (cut : es = before ++ rest)
      (prior : authentic s (history before)) : authentic s (history es) := by
    induction rest generalizing before with
    | nil => rw [List.append_nil] at cut; rw [cut]; exact prior
    | cons e rest ih =>
      have atKey := read_at_key (valid e (by rw [cut]; simp))
      have step := order before e rest cut
      apply ih (before ++ [e]) (by rw [List.append_assoc]; exact cut)
      rw [at_read]
      exact ⟨prior,e.reading.depth,step,atKey⟩
  exact go [] es rfl trivial

/-- Exact occurrence order, including repeats and discarded reads. -/
def Evidence (s : Scenario J K) (h : Seen J) : Prop :=
  ∃ es : List (Entry J), h = history es ∧ (∀ e ∈ es, Matches s e) ∧ Ordered s es

theorem authentic_of_records {J K : Type} (s : Scenario J K) (h : WorkView.Seen J)
    (ev : Evidence s h) : Concrete.authentic s h := by
  obtain ⟨es,rfl,valid,order⟩ := ev
  exact authentic_log valid order

theorem complete_log {h : Seen J} (ev : Evidence s h)
    (fuel : h.length ≤ s.fuel) (stop : s.next h = none) : complete s h :=
  ⟨authentic_of_records s h ev,fuel,stop⟩

theorem replay {h : Seen J} (ev : Evidence s h)
    (fuel : h.length ≤ s.fuel) (stop : s.next h = none)
    (extra : Nat) (z : J → Raw) :
    h = visible s (blakeLog s.req s.test (ask s) s.fuel extra z) :=
  recorded_blake s h (complete_log ev fuel stop) extra z

-- Reconstruct a canonical record when only the inputs are available.
inductive Op where
  | probe
  | verify
  | full

structure Visit (J : Type) where
  key : J
  src : Source
  nonce : UInt64
  op : Op
  discarded : Bool

def Visit.args (v : Visit J) : Args :=
  ⟨v.src,v.src.seed.get,v.nonce,
    Statement.asWord (NativeSampler.DrawLayout.lo v.nonce.toFin),
    Statement.asWord (NativeSampler.DrawLayout.hi v.nonce.toFin),v.src.width⟩

def draw (a : Args) (n : Nat) : Fin (n+1) → Block :=
  fun i => (Statement.advance a.root i.val).get

private theorem draw_chain (a : Args) (n : Nat) : Chain a (draw a n) := by
  refine ⟨rfl,fun i => ?_⟩
  rw [draw,Fin.val_succ,Statement.step]
  rfl

def render (a : Args) : Op → Reading
  | .probe => .probe (a.root 0) (passes (a.root 0) a.bits)
  | .verify => .verify a.root.get (passes (a.root 0) a.bits)
  | .full => if a.src.isMemory then .memory (draw a 5) else .lookup (draw a 1)

def Visit.entry (v : Visit J) : Entry J :=
  ⟨v.key,v.args,render v.args v.op,v.discarded⟩

theorem reconstructed (v : Visit J) :
    v.args.Valid ∧ Reading.Checked v.args (render v.args v.op) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_⟩
  cases v.op with
  | probe | verify => exact ⟨rfl,rfl⟩
  | full =>
    cases tag : v.args.src.isMemory <;> simp only [render,tag,↓reduceIte,Bool.false_eq_true]
    · exact ⟨tag,draw_chain _ _⟩
    · exact ⟨tag,draw_chain _ _⟩

theorem from_inputs {vs : List (Visit J)}
    (binding : ∀ v ∈ vs, s.req v.key = (Statement.digest v.src.seed,v.nonce.toFin) ∧
      (s.test v.key).slot = some v.src.slot)
    (order : Ordered s (vs.map Visit.entry)) :
    Evidence s (history (vs.map Visit.entry)) := by
  refine ⟨vs.map Visit.entry,rfl,?_,order⟩
  intro e mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact ⟨(reconstructed v).1,(reconstructed v).2,(binding v hv).1,(binding v hv).2⟩

#print axioms lookup_seed
#print axioms memory_seed
#print axioms encoding
#print axioms chain_words
#print axioms lookup_lanes
#print axioms lookup_stored
#print axioms memory_lanes
#print axioms verification
#print axioms native
#print axioms same_key
#print axioms occurrences
#print axioms at_read
#print axioms read_at_key
#print axioms repeated
#print axioms authentic_log
#print axioms authentic_of_records
#print axioms complete_log
#print axioms replay
#print axioms reconstructed
#print axioms from_inputs
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.HashRead
end
