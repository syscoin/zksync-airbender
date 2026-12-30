import NativeWorkHashComparison
import NativeWorkQuantum
import NativeWorkConcreteBlocks
import NativeWorkConcreteActions
import NativeWorkCompressionOrder
import NativeWorkCompressionStops
import NativeWorkCompressionCapture
import NativeWorkAppDenseGkr
import NativeWorkAppDenseOrigin
import NativeWorkAppDenseLinks
import NativeWorkAppDenseCascade

/-!
FF09, 7051d5d1567035cbf4e3880b0fe091664a27adcb.
The ordinary expanded CPU verifier, slot 6, through layer 22 round zero.

Source order (original paths at this pin)
* cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs, check,
  tests tops, cap and products before entering verify. The input here is
  the approved owner view, external words, 192-word reference and tape.
* verifier_common/src/gkr/mod.rs, make_initial_transcript, hashes the
  meaningful 178 words in tops, external challenges, cap order.
* verifier/src/generated/inits_and_teardowns/native140/gkr.rs 1243-1336,
  read_and_verify_pow with zero bits, a two-block draw, 192 evaluations,
  a four-block draw and a call of verify_sumcheck_rounds for layer 22.
* verifier/src/generated/common_native140/mod.rs 230-265, request before
  coefficients, endpoint guard before commit, then direct digest view.
  Neither the ordinary iterator nor Reader supplies inferred coefficients.

The input has no transcript, issued keys, later challenges or guessed
coefficient request. Failed entry to this canonical scope is unresolved.
Once inside it, a short first polynomial consumes only its available words.
A noncanonical complete polynomial is outside the proved field model.

Two different deterministic experiments use one control program. The
ordinary digest experiment uses HashComparison.Calls and the existing
fixed seeded operation. The compression experiment takes an arbitrary
WorkQuantum.Primitive, including for all seeded and intermediate blocks.
Only their concrete specializations are identified. No rate, distribution
transfer, independence, or estimate of a comparison loss is supplied.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 240000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionCaller
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open NativeSampler.DrawLayout (Digest)
open NativeSampler.DrawLayout.Paired (Key)
open V33.Pinned (Block chunks forward)
open ConcreteGate (State)
open ConcreteBlocks (seedState asSeed ordinaryLog seededLog)
open ActionReadback (Data)
open CompressionOrder (Move)
open HashComparison (Calls resultOf requests)
attribute [local irreducible] Blake.hashes Statement.hash DenseWhir.replay
  DenseWhir.front DenseGkr.incoming DenseGkr.runLayer DenseGkr.validRound
  CompressionOrder.check CompressionStops.read

/-! The first parameter is a view decoded and checked at the external
registration boundary. No later reply is used to select the source. -/
structure Input where
  msg : Words
  lo : Word
  hi : Word
  frame : Words
  poly : Words
  msgSize : msg.length = 178
  frameSize : frame.length = 192
  polySize : poly.length ≤ 24

def assemble (msg : Words) (l r : Word) (xs tape : Words) : Option Input :=
  if ok : msg.length = 178 ∧ xs.length = 192 then
    some ⟨msg,l,r,xs,(tape.drop 330).take 24,ok.1,ok.2,by
      rw [List.length_take]; exact Nat.min_le_left _ _⟩
  else none

def load (v : View) (ext ref tape : Words) : Option Input := do
  guard (v.tops.length == 8 && ext.length == 42 && v.init.length == 128 &&
    tape.take 136 == v.tops ++ v.init)
  let l ← tape[136]?
  let r ← tape[137]?
  let xs := (tape.drop 138).take 192
  guard (Reduction.frame xs 6 && xs == ref)
  assemble (v.tops ++ ext ++ v.init) l r xs tape

def source (x : Data) (v : View) :=
  load v x.challenges (ActionReadback.reference x) x.proof

/-- Four original word arrays are sufficient. Authentication of these
arrays is external to the caller. No verifier journal is an argument. -/
def readInput (owner ext products tape : Words) : Option Input := do
  let v ← App.decode owner
  load v ext ((products.drop (192*6)).take 192) tape

inductive Status where
  | eof | unsupported | endpoint | committed
  deriving DecidableEq

structure Answer where
  status : Status
  cursor : Nat
  request : Gkr.Request
  seed : Seed

def branch (q : Gkr.Request) (p : Words) : Status :=
  if p.length < 24 then .eof
  else if DenseGkr.fields p 24 then
    if Gkr.roundOK q p then .committed else .endpoint
  else .unsupported

def nextLayer (frame : Words) (a b c d : Seed) : Gkr.Layer :=
  DenseOrigin.first frame
    (List.ofFn a ++ (List.ofFn b ++ (List.ofFn c ++ List.ofFn d)),d)

def advance (h : Hashes) (s : Seed) := h.hash (List.ofFn s)

def incoming (h : Hashes) (x : Input) := h.hash x.msg
def root (h : Hashes) (x : Input) :=
  h.hash (DenseLinks.rootInput (incoming h x) x.lo x.hi)
def lookup (h : Hashes) (x : Input) := advance h (root h x)
def earned (h : Hashes) (x : Input) := h.chain (lookup h x) x.frame

def layer (h : Hashes) (x : Input) :=
  DenseOrigin.first x.frame (Gkr.draw h (earned h x) 4)

theorem draw_four (h : Hashes) (x : Input) :
    let a := earned h x
    let b := advance h a
    let c := advance h b
    layer h x = nextLayer x.frame a b c (advance h c) := by
  dsimp only
  simp only [layer,Gkr.draw,↓reduceIte,List.append_nil,nextLayer,advance]
  all_goals rfl

theorem layer_seed (h : Hashes) (x : Input) :
    (layer h x).seed = advance h (advance h (advance h (earned h x))) := by
  rw [draw_four]
  all_goals rfl

def finish (x : Input) (l : Gkr.Layer) (why : Status) (s : Seed) : Answer :=
  ⟨why,330+x.poly.length,l.request,s⟩

def evaluate (h : Hashes) (x : Input) : Answer :=
  let l := layer h x
  let why := branch l.request x.poly
  finish x l why (if why = .committed then h.chain l.seed x.poly else l.seed)

theorem zero_gate (w : Word) : HashRead.passes w 0 = true := by
  have lt := w.isLt
  change decide (w.toNat ≤ 4294967295) = true
  exact decide_eq_true (by omega)

theorem short (h : Hashes) (x : Input) (lt : x.poly.length < 24) :
    evaluate h x = finish x (layer h x) .eof (layer h x).seed := by
  simp [evaluate,branch,lt]

theorem endpoint (h : Hashes) (x : Input) (full : DenseGkr.fields x.poly 24 = true)
    (bad : Gkr.roundOK (layer h x).request x.poly = false) :
    evaluate h x = finish x (layer h x) .endpoint (layer h x).seed ∧
    (evaluate h x).cursor = 354 := by
  have len : x.poly.length = 24 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp full).1
  simp [evaluate,branch,len,full,bad,finish]

theorem commit_iff (h : Hashes) (x : Input) :
    (evaluate h x).status = .committed ↔
      DenseGkr.fields x.poly 24 = true ∧ Gkr.roundOK (layer h x).request x.poly = true := by
  change branch (layer h x).request x.poly = .committed ↔ _
  by_cases lt : x.poly.length < 24
  · have bad : DenseGkr.fields x.poly 24 = false := by
      cases hp : DenseGkr.fields x.poly 24 with
      | false => rfl
      | true =>
        have len : x.poly.length = 24 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).1
        exact False.elim ((Nat.ne_of_lt lt) len)
    simp [branch,lt,bad]
  · cases a : DenseGkr.fields x.poly 24 with
    | false => simp [branch,lt,a]
    | true =>
      cases b : Gkr.roundOK (layer h x).request x.poly <;> simp [branch,lt,a,b]

/-- A hash site has an ordinary IV or a supplied chaining value.
The direct digest following the cubic uses the returned seed in place. -/
inductive Site where
  | ordinary (ws : Words)
  | seeded (s : Seed) (ws : Words)

def Site.rows : Site → List ConcreteBlocks.Entry
  | .ordinary ws => ordinaryLog ws
  | .seeded s ws => seededLog s ws

def Site.publicWords : Site → List Words
  | .ordinary ws => [ws]
  | .seeded .. => []

def Site.size : Site → Nat
  | .ordinary ws | .seeded _ ws => ConcreteBlocks.count ws

def line (s : Seed) := Site.ordinary (List.ofFn s)

/-- Computed from the original slice and the table, with the exact
oracle-dependent branch. This is the specification for both compilers. -/
def schedule (h : Hashes) (x : Input) : List Site :=
  let a := earned h x
  let b := advance h a
  let c := advance h b
  [.ordinary x.msg,
   .ordinary (DenseLinks.rootInput (incoming h x) x.lo x.hi),
   line (root h x), .seeded (lookup h x) x.frame,
   line a, line b, line c] ++
  (if (evaluate h x).status = .committed then [.seeded (layer h x).seed x.poly] else [])

def plainWords (h : Hashes) (x : Input) : List Words :=
  let a := earned h x
  [x.msg,DenseLinks.rootInput (incoming h x) x.lo x.hi,List.ofFn (root h x),
    List.ofFn a,List.ofFn (advance h a),List.ofFn (advance h (advance h a))]

theorem public_schedule (h : Hashes) (x : Input) :
    (schedule h x).flatMap Site.publicWords = plainWords h x := by
  by_cases ok : (evaluate h x).status = .committed <;>
    simp [schedule,ok,plainWords,line,Site.publicWords]

theorem site_count (h : Hashes) (x : Input) :
    ((schedule h x).map Site.size).sum =
      if (evaluate h x).status = .committed then 31 else 29 := by
  by_cases ok : (evaluate h x).status = .committed
  · have full := ((commit_iff h x).mp ok).1
    have len : x.poly.length = 24 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp full).1
    simp [schedule,ok,line,Site.size,ConcreteBlocks.count,DenseLinks.rootInput,
      x.msgSize,x.frameSize,len]
  · simp [schedule,ok,line,Site.size,ConcreteBlocks.count,DenseLinks.rootInput,
      x.msgSize,x.frameSize]

noncomputable section
variable {e : Nat}

/-! A single control program. Ordinary keys really are members of the
finite word-list domain. The capacity argument applies to the 178-word
message alone. No seeded operation is represented by prefixing its CV. -/

def messageKey (room : 178 ≤ e+10) (x : Input) : Key e :=
  NativeSampler.DrawLayout.Paired.key e (x.msg.map Statement.encode)
    (by rw [List.length_map,x.msgSize]; exact room)

theorem message_capacity (k : Key e) (x : Input)
    (decoded : DenseDomain.address k = x.msg) : 178 ≤ e+10 := by
  have len := congrArg List.length decoded
  rw [DenseDomain.width,x.msgSize] at len
  rw [← len]
  exact Nat.le_of_lt_succ k.1.isLt

def nonceKey (e : Nat) (s : Seed) (l r : Word) : Key e :=
  NativeSampler.DrawLayout.Paired.root e (Statement.digest s) (Statement.nonce l r)

def linkKey (e : Nat) (s : Seed) : Key e :=
  NativeSampler.DrawLayout.Paired.link e (Statement.digest s)

theorem message_words (room : 178 ≤ e+10) (x : Input) :
    DenseDomain.address (messageKey room x) = x.msg := by
  rw [messageKey,DenseDomain.address,NativeSampler.DrawLayout.Paired.recover,List.map_map]
  exact List.map_id _

theorem nonce_words (e : Nat) (s : Seed) (l r : Word) :
    DenseDomain.address (nonceKey e s l r) = DenseLinks.rootInput s l r :=
  DenseLinks.input e s l r

theorem link_words (e : Nat) (s : Seed) :
    DenseDomain.address (linkKey e s) = List.ofFn s := by
  rw [linkKey,DenseLinks.child]
  all_goals rfl

inductive Script (e : Nat) where
  | done (a : Answer)
  | ordinary (k : Key e) (next : Seed → Script e)
  | seeded (s : Seed) (ws : Words) (next : Seed → Script e)

def Script.run (h : Hashes) : Script e → Answer
  | .done a => a
  | .ordinary k next => run h (next (h.hash (DenseDomain.address k)))
  | .seeded s ws next => run h (next (h.chain s ws))

def Script.sites (h : Hashes) : Script e → List Site
  | .done _ => []
  | .ordinary k next =>
    let ws := DenseDomain.address k
    .ordinary ws :: sites h (next (h.hash ws))
  | .seeded s ws next => .seeded s ws :: sites h (next (h.chain s ws))

def cubic (e : Nat) (x : Input) (l : Gkr.Layer) : Script e :=
  let why := branch l.request x.poly
  if why = .committed then
    .seeded l.seed x.poly fun d => .done (finish x l why d)
  else .done (finish x l why l.seed)

def program (room : 178 ≤ e+10) (x : Input) : Script e :=
  .ordinary (messageKey room x) fun s =>
  .ordinary (nonceKey e s x.lo x.hi) fun p =>
  .ordinary (linkKey e p) fun t =>
  .seeded t x.frame fun a =>
  .ordinary (linkKey e a) fun b =>
  .ordinary (linkKey e b) fun c =>
  .ordinary (linkKey e c) fun d =>
  cubic e x (nextLayer x.frame a b c d)

theorem cubic_run (e : Nat) (x : Input) (h : Hashes) (l : Gkr.Layer) :
    Script.run h (cubic e x l) =
      finish x l (branch l.request x.poly)
        (if branch l.request x.poly = .committed then h.chain l.seed x.poly else l.seed) := by
  by_cases pass : branch l.request x.poly = .committed <;>
    simp only [cubic,pass,↓reduceIte,Script.run]

theorem cubic_sites (e : Nat) (x : Input) (h : Hashes) (l : Gkr.Layer) :
    Script.sites h (cubic e x l) =
      if branch l.request x.poly = .committed then [.seeded l.seed x.poly] else [] := by
  by_cases pass : branch l.request x.poly = .committed <;>
    simp only [cubic,pass,↓reduceIte,Script.sites]

theorem program_run (room : 178 ≤ e+10) (x : Input) (h : Hashes) :
    Script.run h (program room x) = evaluate h x := by
  simp only [program,Script.run,message_words,nonce_words,link_words,cubic_run,evaluate,
    draw_four,earned,lookup,advance,root,incoming]

theorem program_sites (room : 178 ≤ e+10) (x : Input) (h : Hashes) :
    Script.sites h (program room x) = schedule h x := by
  simp only [program,Script.sites,message_words,nonce_words,link_words,cubic_sites,schedule,
    evaluate,finish,line,draw_four,earned,lookup,advance,root,incoming,List.cons_append,
    List.nil_append]

/-! Ordinary table with the existing concrete seeded implementation.
The tree exists before a table is chosen. -/

def reply (d : Digest) : Seed := ⟨Array.ofFn fun i => Statement.asWord (d i)⟩

def ordinaryTree : Script e → Calls e Answer
  | .done a => .stop a
  | .ordinary k next => .read k fun d => ordinaryTree (next (reply d))
  | .seeded s ws next => ordinaryTree (next (Blake.hashes.chain s ws))

def ideal (f : Table e) := DenseCascade.hashes (DenseDomain.oracle f)

theorem ideal_reply (f : Table e) (k : Key e) :
    (ideal f).hash (DenseDomain.address k) = reply (f k) := by
  have eq : DenseDomain.oracle f (DenseDomain.address k) =
      fun i => Statement.asWord (f k i) := funext (DenseDomain.read f k)
  change Seed.mk (Array.ofFn (DenseDomain.oracle f (DenseDomain.address k))) = _
  rw [eq]
  all_goals rfl

theorem digest_interpret (f : Table e) (h : Hashes)
    (plain : ∀ k : Key e, h.hash (DenseDomain.address k) = reply (f k))
    (seeded : h.chain = Blake.hashes.chain) (t : Script e) :
    resultOf f (ordinaryTree t) = Script.run h t ∧
    (requests f (ordinaryTree t)).map DenseDomain.address =
      (Script.sites h t).flatMap Site.publicWords := by
  induction t with
  | done => exact ⟨rfl,rfl⟩
  | ordinary k next ih =>
    obtain ⟨a,b⟩ := ih (reply (f k))
    simp only [ordinaryTree,resultOf,requests,Script.run,Script.sites,plain,List.map_cons,
      List.flatMap_cons,Site.publicWords,List.singleton_append,a,b,and_self]
  | seeded s ws next ih =>
    simp only [ordinaryTree,Script.run,Script.sites,seeded,List.flatMap_cons,Site.publicWords,
      List.nil_append]
    exact ih _

def calls (room : 178 ≤ e+10) (x : Input) := ordinaryTree (program room x)

theorem ordinary_exact (room : 178 ≤ e+10) (x : Input) (f : Table e) :
    resultOf f (calls room x) = evaluate (ideal f) x ∧
    (requests f (calls room x)).map DenseDomain.address = plainWords (ideal f) x ∧
    (requests f (calls room x)).length = 6 := by
  obtain ⟨out,trace⟩ := digest_interpret f (ideal f) (ideal_reply f) rfl (program room x)
  rw [program_run] at out
  rw [program_sites,public_schedule] at trace
  refine ⟨out,trace,?_⟩
  have n := congrArg List.length trace
  rw [List.length_map] at n
  exact n

theorem pinned_reply (e : Nat) (k : Key e) :
    Blake.hashes.hash (DenseDomain.address k) = reply (pin e Statement.hash k) := by
  have a := congrArg (fun h : Hashes => h.hash (DenseDomain.address k)) DenseCascade.honest
  change (DenseCascade.hashes DenseDispatch.concrete).hash (DenseDomain.address k) = _ at a
  rw [← a,pin,Statement.hash]
  all_goals rfl

theorem pinned_digest (room : 178 ≤ e+10) (x : Input) :
    resultOf (pin e Statement.hash) (calls room x) = evaluate Blake.hashes x ∧
    (requests (pin e Statement.hash) (calls room x)).map DenseDomain.address =
      plainWords Blake.hashes x := by
  have exactRun := digest_interpret (pin e Statement.hash) Blake.hashes
    (pinned_reply e) rfl (program room x)
  rw [program_run,program_sites,public_schedule] at exactRun
  exact exactRun

/-- For the fifth and sixth ordinary requests, even the *next* address
is forced by the prior replies. This holds at every cut, including EOF. -/
theorem frontier (room : 178 ≤ e+10) (x : Input) (f g : Table e) (i : Nat)
    (agree : ∀ q ∈ (requests f (calls room x)).take i, g q = f q) :
    (plainWords (ideal g) x).take (i+1) = (plainWords (ideal f) x).take (i+1) := by
  rw [← (ordinary_exact room x g).2.1,← (ordinary_exact room x f).2.1,
    ← List.map_take,← List.map_take,(HashComparison.frontier f g (calls room x) i agree).2]

theorem saturated (room : 178 ≤ e+10) (x : Input) (f : Table e) :
    resultOf (HashComparison.switched f (calls room x) 6) (calls room x) =
      evaluate (ideal f) x := by
  obtain ⟨yes,_,n⟩ := ordinary_exact room x f
  exact (HashComparison.saturated f (calls room x) 6 n.le).trans yes

def keys (room : 178 ≤ e+10) (h : Hashes) (x : Input) :=
  let a := earned h x
  [messageKey room x,nonceKey e (incoming h x) x.lo x.hi,
   linkKey e (root h x),linkKey e a,linkKey e (advance h a),
   linkKey e (advance h (advance h a))]

theorem address_injective {u v : List (Key e)}
    (eq : u.map DenseDomain.address = v.map DenseDomain.address) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs => simp at eq
  | cons a as ih =>
    cases v with
    | nil => simp at eq
    | cons b bs =>
      rw [List.map_cons,List.map_cons] at eq
      obtain ⟨head,tail⟩ := List.cons.inj eq
      rw [DenseDomain.unique head,ih tail]

theorem key_order (room : 178 ≤ e+10) (x : Input) (f : Table e) :
    requests f (calls room x) = keys room (ideal f) x := by
  apply address_injective
  rw [(ordinary_exact room x f).2.1]
  simp only [keys,plainWords,List.map_cons,List.map_nil,message_words,nonce_words,link_words]

theorem next_key (room : 178 ≤ e+10) (x : Input) (f g : Table e) (i : Nat)
    (seen : ∀ q ∈ (keys room (ideal f) x).take i, g q = f q) :
    (keys room (ideal g) x).take (i+1) = (keys room (ideal f) x).take (i+1) := by
  rw [← key_order room x f] at seen
  rw [← key_order,← key_order]
  exact (HashComparison.frontier f g (calls room x) i seen).2

/-- A real repeated-input path through this program, with no assumption
on whether the subsequent endpoint passes. The input words are unchanged.
Three visits to the same link still occupy three separate positions. -/
theorem repeat_path (room : 178 ≤ e+10) (x : Input) (d : Digest) :
    let f : Table e := fun _ => d
    let t := calls room x
    let q := linkKey e (reply d)
    (requests f t)[2]? = some q ∧ (requests f t)[4]? = some q ∧
    (requests f t)[5]? = some q ∧
    HashComparison.switched f t 5 = HashComparison.switched f t 4 ∧
    HashComparison.switched f t 6 = HashComparison.switched f t 5 := by
  intro f t q
  have step (s : Seed) : advance (ideal f) s = reply d := by
    unfold advance
    rw [← link_words e s,ideal_reply]
  let a := nonceKey e (incoming (ideal f) x) x.lo x.hi
  let b := linkKey e (earned (ideal f) x)
  have pow : root (ideal f) x = reply d := by
    unfold root
    rw [← nonce_words e,ideal_reply]
  have path : requests f t = [messageKey room x,a,q,b,q,q] := by
    rw [show t = calls room x from rfl,key_order,keys]
    simp only [step,pow]
    all_goals rfl
  have fourth := HashComparison.cache_step f t [messageKey room x,a,q,b] q [q] path
  have fifth := HashComparison.cache_step f t [messageKey room x,a,q,b,q] q [] path
  refine ⟨?_,?_,?_,fourth.2 (by simp),fifth.2 (by simp)⟩ <;> rw [path] <;> rfl

/-! Compression-level tree. No request comes from a previously evaluated
timeline. Each noninitial CV comes from the immediately preceding answer
of this absorb. An ordinary message always restarts at the configured IV. -/

inductive Tree where
  | done (a : Answer)
  | ask (q : Address) (next : Digest → Tree)

def play (F : Primitive) : Tree → Answer
  | .done a => a
  | .ask q next => play F (next (F q))

def trace (F : Primitive) : Tree → List Address
  | .done _ => []
  | .ask q next => q :: trace F (next (F q))

def offer : List Digest → Tree → Option Address
  | _,.done _ => none
  | [],.ask q _ => some q
  | d::ds,.ask _ next => offer ds (next d)

theorem offers (F : Primitive) (t : Tree) (i : Nat) :
    offer (((trace F t).take i).map F) t = (trace F t)[i]? := by
  induction t generalizing i with
  | done => simp [trace,offer]
  | ask q next ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [trace,List.take_succ_cons,List.map_cons,offer,List.getElem?_cons_succ]
      exact ih (F q) i

theorem terminal_reply (F G : Primitive) (t : Tree)
    (same : ∀ q ∈ trace F t, G q = F q) :
    trace G t = trace F t ∧ play G t = play F t := by
  induction t with
  | done => exact ⟨rfl,rfl⟩
  | ask q next ih =>
    rw [trace] at same
    obtain ⟨log,out⟩ := ih (F q) fun a ha => same a (List.mem_cons_of_mem _ ha)
    rw [trace,trace,play,play,same q List.mem_cons_self,log,out]
    exact ⟨rfl,rfl⟩

def transform (F : Primitive) (cv : State) (b : Block) :=
  ConcreteBlocks.restore (F (ConcreteBlocks.key cv b))

def after (F : Primitive) (cv : State) (bs : List Block) :=
  bs.foldl (transform F) cv

def stream (F : Primitive) : State → List Block → List Address
  | _,[] => []
  | cv,b::bs => ConcreteBlocks.key cv b :: stream F (transform F cv b) bs

def absorb : State → List Block → (Seed → Tree) → Tree
  | cv,[],k => k (asSeed cv)
  | cv,b::bs,k => .ask (ConcreteBlocks.key cv b) fun d =>
      absorb (ConcreteBlocks.restore d) bs k

theorem absorb_play (F : Primitive) (cv : State) (bs : List Block) (k : Seed → Tree) :
    play F (absorb cv bs k) = play F (k (asSeed (after F cv bs))) := by
  induction bs generalizing cv with
  | nil => rfl
  | cons b bs ih =>
    rw [absorb,play]
    exact ih (transform F cv b)

theorem absorb_trace (F : Primitive) (cv : State) (bs : List Block) (k : Seed → Tree) :
    trace F (absorb cv bs k) =
      stream F cv bs ++ trace F (k (asSeed (after F cv bs))) := by
  induction bs generalizing cv with
  | nil => rfl
  | cons b bs ih =>
    rw [absorb,trace,stream,List.cons_append]
    exact congrArg (List.cons _) (ih (transform F cv b))

theorem stream_at (F : Primitive) (cv : State) (bs : List Block) (i : Nat) :
    (stream F cv bs)[i]? =
      bs[i]?.map (ConcreteBlocks.key (after F cv (bs.take i))) := by
  induction bs generalizing cv i with
  | nil => simp [stream]
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [stream,List.getElem?_cons_succ,List.getElem?_cons_succ,List.take_succ_cons]
      exact ih (transform F cv b) i

theorem stream_length (F : Primitive) (cv : State) (bs : List Block) :
    (stream F cv bs).length = bs.length := by
  induction bs generalizing cv with
  | nil => rfl
  | cons b bs ih => rw [stream,List.length_cons,ih,List.length_cons]

def engine (F : Primitive) : Hashes :=
  ⟨fun ws => asSeed (after F WorkQuantum.initial (chunks ws)),
   fun s ws => asSeed (after F (seedState s) (chunks ws))⟩

def Site.addresses (F : Primitive) : Site → List Address
  | .ordinary ws => stream F WorkQuantum.initial (chunks ws)
  | .seeded s ws => stream F (seedState s) (chunks ws)

theorem Site.address_size (F : Primitive) (a : Site) : (a.addresses F).length = a.size := by
  cases a <;> simp only [Site.addresses,Site.size,stream_length,ConcreteBlocks.schedule_length]

def compile : Script e → Tree
  | .done a => .done a
  | .ordinary k next =>
    absorb WorkQuantum.initial (chunks (DenseDomain.address k)) (fun s => compile (next s))
  | .seeded s ws next => absorb (seedState s) (chunks ws) (fun d => compile (next d))

theorem compiled_play (F : Primitive) (t : Script e) :
    play F (compile t) = Script.run (engine F) t := by
  induction t with
  | done => rfl
  | ordinary k next ih =>
    rw [compile,absorb_play,Script.run]
    exact ih _
  | seeded s ws next ih =>
    rw [compile,absorb_play,Script.run]
    exact ih _

theorem compiled_trace (F : Primitive) (t : Script e) :
    trace F (compile t) = (Script.sites (engine F) t).flatMap (Site.addresses F) := by
  induction t with
  | done => rfl
  | ordinary k next ih =>
    rw [compile,absorb_trace,Script.sites,List.flatMap_cons,Site.addresses,ih]
    all_goals rfl
  | seeded s ws next ih =>
    rw [compile,absorb_trace,Script.sites,List.flatMap_cons,Site.addresses,ih]
    all_goals rfl

/-- 168 is just 178 - 10 for the internal serialization of a word-list
key. The compression tree operates on full addresses, with no size cut. -/
def caller (x : Input) := compile (program (e := 168) (by decide) x)

theorem computed (F : Primitive) (x : Input) :
    play F (caller x) = evaluate (engine F) x := by
  rw [caller,compiled_play,program_run]

theorem ordered (F : Primitive) (x : Input) :
    trace F (caller x) = (schedule (engine F) x).flatMap (Site.addresses F) := by
  rw [caller,compiled_trace,program_sites]

theorem count_sites (F : Primitive) (sites : List Site) :
    (sites.flatMap (Site.addresses F)).length = (sites.map Site.size).sum := by
  induction sites with
  | nil => rfl
  | cons a sites ih =>
    rw [List.flatMap_cons,List.length_append,Site.address_size,ih,List.map_cons,List.sum_cons]

theorem counted (F : Primitive) (x : Input) :
    (trace F (caller x)).length =
      if (play F (caller x)).status = .committed then 31 else 29 := by
  rw [ordered,count_sites,site_count,computed]

theorem next_address (F : Primitive) (x : Input) (i : Nat) :
    let xs := (schedule (engine F) x).flatMap (Site.addresses F)
    offer ((xs.take i).map F) (caller x) = xs[i]? := by
  dsimp only
  rw [← ordered]
  exact offers F (caller x) i

theorem no_more (F : Primitive) (x : Input) :
    offer ((trace F (caller x)).map F) (caller x) = none := by
  have h := offers F (caller x) (trace F (caller x)).length
  simpa using h

theorem stopped (F : Primitive) (x : Input)
    (no : (play F (caller x)).status ≠ .committed) :
    (trace F (caller x)).length = 29 ∧
    offer (((trace F (caller x)).take 29).map F) (caller x) = none := by
  have n : (trace F (caller x)).length = 29 := by rw [counted,ite_eq_right no]
  exact ⟨n,by rw [← n,List.take_length,no_more]⟩

theorem repeat_at (F : Primitive) (x : Input) (i j : Nat) (q : Address)
    (l : (trace F (caller x))[i]? = some q) (r : (trace F (caller x))[j]? = some q) :
    let ys := (trace F (caller x)).map F
    ys[i]? = some (F q) ∧ ys[j]? = some (F q) := by
  simp only [List.getElem?_map,l,r,Option.map_some,and_self]

theorem world (w : World) (x : Input) :
    play (simulate w) (caller x) = evaluate (engine (simulate w)) x ∧
    trace (simulate w) (caller x) =
      (schedule (engine (simulate w)) x).flatMap (Site.addresses (simulate w)) ∧
    ∀ k : Work, simulate w (addr k) = w.1 k :=
  ⟨computed _ _,ordered _ _,in_range w⟩

/-- Even when all other addresses are arbitrary, the two small shapes
use the very same addresses as the existing work port. -/
theorem work_stream (F : Primitive) (k : Work) :
    stream F WorkQuantum.initial (chunks (DenseDomain.address k)) = [addr k] ∧
    (engine F).hash (DenseDomain.address k) =
      asSeed (ConcreteBlocks.restore (F (addr k))) := by
  change stream F WorkQuantum.initial (chunks (ConcreteBlocks.workWords k)) = _ ∧
    asSeed (after F WorkQuantum.initial (chunks (ConcreteBlocks.workWords k))) = _
  rw [ConcreteBlocks.schedule,ConcreteBlocks.work_count]
  let b := ConcreteBlocks.piece (ConcreteBlocks.workWords k) 0
  change [ConcreteBlocks.key WorkQuantum.initial b] = _ ∧
    asSeed (ConcreteBlocks.restore (F (ConcreteBlocks.key WorkQuantum.initial b))) = _
  rw [show ConcreteBlocks.key WorkQuantum.initial b = addr k from ConcreteBlocks.work_key k]
  exact ⟨rfl,rfl⟩

theorem link_stream (F : Primitive) (s : Seed) :
    (line s).addresses F = [addr (linkKey 0 s)] ∧
    advance (engine F) s = asSeed (ConcreteBlocks.restore (F (addr (linkKey 0 s)))) := by
  have h := work_stream F (linkKey 0 s)
  rw [link_words] at h
  exact h

def leadKeys (F : Primitive) (x : Input) :=
  let h := engine F
  stream F WorkQuantum.initial (chunks x.msg) ++
    [addr (nonceKey 0 (incoming h x) x.lo x.hi),addr (linkKey 0 (root h x))] ++
    stream F (seedState (lookup h x)) (chunks x.frame)

theorem lead_count (F : Primitive) (x : Input) : (leadKeys F x).length = 26 := by
  simp only [leadKeys,List.length_append,stream_length,ConcreteBlocks.schedule_length,
    ConcreteBlocks.count,x.msgSize,x.frameSize]
  all_goals rfl

def finalKeys (F : Primitive) (x : Input) :=
  if (play F (caller x)).status = .committed then
    stream F (seedState (layer (engine F) x).seed) (chunks x.poly)
  else []

theorem order_split (F : Primitive) (x : Input) :
    let h := engine F
    let a := earned h x
    let b := advance h a
    let c := advance h b
    trace F (caller x) = leadKeys F x ++
      addr (linkKey 0 a) :: addr (linkKey 0 b) :: addr (linkKey 0 c) :: finalKeys F x := by
  dsimp only
  have pow := (work_stream F (nonceKey 0 (incoming (engine F) x) x.lo x.hi)).1
  rw [nonce_words] at pow
  have child (s : Seed) : stream F WorkQuantum.initial (chunks (List.ofFn s)) =
      [addr (linkKey 0 s)] := (link_stream F s).1
  rw [ordered]
  dsimp only [schedule]
  rw [List.flatMap_append]
  unfold finalKeys
  rw [computed]
  by_cases yes : (evaluate (engine F) x).status = .committed <;>
    simp only [yes,↓reduceIte,List.flatMap_cons,
      List.flatMap_nil,line,Site.addresses,leadKeys,pow,child,List.append_assoc,
      List.nil_append,List.cons_append,List.append_nil]

theorem repeated_compressions (d : Digest) (x : Input) :
    let F : Primitive := fun _ => d
    let q := addr (linkKey 0 (asSeed (ConcreteBlocks.restore d)))
    (trace F (caller x))[27]? = some q ∧ (trace F (caller x))[28]? = some q := by
  intro F q
  have step (s : Seed) : advance (engine F) s = asSeed (ConcreteBlocks.restore d) :=
    (link_stream F s).2
  have a : (leadKeys F x).length ≤ 27 := (lead_count F x).le.trans (by decide)
  have b : (leadKeys F x).length ≤ 28 := (lead_count F x).le.trans (by decide)
  rw [order_split,List.getElem?_append_right a,List.getElem?_append_right b,lead_count]
  simp only [step]
  all_goals exact ⟨rfl,rfl⟩

theorem first_after_guard (F : Primitive) (x : Input)
    (yes : (play F (caller x)).status = .committed) :
    (trace F (caller x))[29]? = some
      (ConcreteBlocks.key (seedState (layer (engine F) x).seed) (ConcreteBlocks.piece x.poly 0)) := by
  have le : (leadKeys F x).length ≤ 29 := (lead_count F x).le.trans (by decide)
  rw [order_split,List.getElem?_append_right le,lead_count]
  change (finalKeys F x)[0]? = _
  rw [finalKeys,ite_eq_left yes,stream_at,ConcreteBlocks.piece_at _ _ (ConcreteBlocks.count_pos _)]
  all_goals rfl

/-! Concrete interpretation. The proof of the IV and control transition
uses the actual padded piece and the full ten-round evaluator. -/

def fixed : Primitive :=
  fun q => ConcreteBlocks.chaining (ConcreteBlocks.execute q).output

theorem fixed_work (k : Work) : fixed (addr k) = pin 0 Statement.hash k := by
  rw [← ConcreteBlocks.work_response]
  let a := (ConcreteBlocks.execute (addr k)).output
  have sz : a.size = 8 := (ConcreteBlocks.execute_sizes (addr k)).2.2.2
  change ConcreteBlocks.chaining a = ConcreteGate.digestOf a
  funext i
  have h : i.val < a.size := by rw [sz]; exact i.isLt
  have h' : i.val < (a.map UInt32.toBitVec).size := by rw [Array.size_map]; exact h
  simp only [ConcreteBlocks.chaining,ConcreteGate.at32,ConcreteGate.digestOf,Statement.digest,
    Seed.get,Array.getElem?_eq_getElem h',Array.getElem?_eq_getElem h,Array.getElem_map,
    Option.getD_some,ConcreteGate.encode32]

theorem fixed_world : (parts fixed).1 = pin 0 Statement.hash ∧ simulate (parts fixed) = fixed :=
  ⟨funext fixed_work,WorkQuantum.join fixed⟩

theorem concrete_step (cv : State) (b : Block) (sz : cv.size = 8) (fit : b.data.size ≤ 16) :
    transform fixed cv b = forward cv b := by
  rw [transform,fixed,ConcreteBlocks.execute_key cv b sz fit,ConcreteBlocks.compress_output,
    ConcreteBlocks.restore_chaining _ (ConcreteBlocks.forward_size cv b)]

theorem piece_fit (ws : Words) : ∀ b ∈ chunks ws, b.data.size ≤ 16 := by
  intro b member
  rw [ConcreteBlocks.schedule] at member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact (ConcreteBlocks.piece_size ws i).le.trans (ConcreteBlocks.width_le ws i)

theorem concrete_walk (bs : List Block) (cv : State) (n : Nat)
    (sz : cv.size = 8) (fit : ∀ b ∈ bs, b.data.size ≤ 16) :
    after fixed cv bs = bs.foldl forward cv ∧
    stream fixed cv bs = (ConcreteBlocks.walk n cv bs).map ConcreteBlocks.Entry.address := by
  induction bs generalizing cv n with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨out,log⟩ := ih (forward cv b) (n+1) (ConcreteBlocks.forward_size cv b)
      (fun a m => fit a (List.mem_cons_of_mem _ m))
    have step := concrete_step cv b sz (fit b List.mem_cons_self)
    constructor
    · change after fixed (transform fixed cv b) bs = _
      rw [step,out,List.foldl_cons]
    · rw [stream,step,log,ConcreteBlocks.walk_cons,List.map_cons]
      all_goals rfl

theorem concrete_absorb (cv : State) (ws : Words) (sz : cv.size = 8) :
    asSeed (after fixed cv (chunks ws)) = Blake.absorb cv ws := by
  rw [(concrete_walk (chunks ws) cv 0 sz (piece_fit ws)).1,ConcreteBlocks.absorb_fold]

theorem engine_fixed : engine fixed = Blake.hashes := by
  have ordinary (ws : Words) :
      (engine fixed).hash ws = Blake.hashes.hash ws := by
    rw [← ConcreteBlocks.ordinary_eq,ConcreteBlocks.ordinary,ConcreteBlocks.ordinaryLog,
      ConcreteBlocks.evaluated]
    exact concrete_absorb _ _ ConcreteBlocks.initial_size
  have seeded (s : Seed) (ws : Words) :
      (engine fixed).chain s ws = Blake.hashes.chain s ws := by
    rw [← ConcreteBlocks.seeded_eq,ConcreteBlocks.seeded,ConcreteBlocks.seededLog,
      ConcreteBlocks.evaluated]
    exact concrete_absorb _ _ (ConcreteBlocks.seed_size s)
  exact congrArg₂ Hashes.mk (funext ordinary) (funext fun s => funext (seeded s))

theorem Site.fixed_addresses (a : Site) :
    a.addresses fixed = a.rows.map ConcreteBlocks.Entry.address := by
  cases a with
  | ordinary ws =>
    exact (concrete_walk (chunks ws) WorkQuantum.initial 0 ConcreteBlocks.initial_size
      (piece_fit ws)).2
  | seeded s ws =>
    exact (concrete_walk (chunks ws) (seedState s) 0 (ConcreteBlocks.seed_size s)
      (piece_fit ws)).2

def rows (x : Input) := (schedule Blake.hashes x).flatMap Site.rows

theorem concrete (x : Input) :
    play fixed (caller x) = evaluate Blake.hashes x ∧
    trace fixed (caller x) = (rows x).map ConcreteBlocks.Entry.address := by
  rw [computed,ordered,engine_fixed]
  refine ⟨rfl,?_⟩
  unfold rows
  generalize schedule Blake.hashes x = sites
  induction sites with
  | nil => rfl
  | cons a sites ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,a.fixed_addresses,ih]

theorem same_concrete (room : 178 ≤ e+10) (x : Input) :
    resultOf (pin e Statement.hash) (calls room x) = play fixed (caller x) :=
  (pinned_digest room x).1.trans (concrete x).1.symm

/-! Extract the actual registered slice. The input parser does not use
the read evidence below. The evidence is used to prove that this is the
slice the verifier consumed and to identify its first weighted request. -/

variable {data : Data} {v : View} {x : Input} {g : DenseGkr.State}

def Front (data : Data) (v : View) (g : DenseGkr.State) :=
  DenseWhir.front v data.challenges (ActionReadback.reference data)
    data.proof data.requests data.reads data.actions = some g

structure Origin (data : Data) (v : View) (x : Input) : Prop where
  parsed : source data v = some x
  message : x.msg = v.tops ++ data.challenges ++ v.init
  low : data.proof[136]? = some x.lo
  high : data.proof[137]? = some x.hi
  evals : x.frame = (data.proof.drop 138).take 192
  product : x.frame = ActionReadback.reference data
  coeff : x.poly = (data.proof.drop 330).take 24

theorem Origin.firstSeed (o : Origin data v x) :
    incoming Blake.hashes x = DenseGkr.incoming v data.challenges := by
  rw [incoming,o.message,DenseGkr.incoming]

theorem Origin.startSeed (o : Origin data v x) :
    lookup Blake.hashes x = DenseAbsorbs.incoming v data.challenges x.lo x.hi := by
  rw [lookup,root,o.firstSeed]
  all_goals rfl

theorem Origin.firstLayer (o : Origin data v x) :
    layer Blake.hashes x =
      DenseGkr.start v data.challenges x.lo x.hi (ActionReadback.reference data) := by
  rw [layer,earned,o.startSeed,o.product]
  all_goals rfl

def Started (data : Data) (v : View) (a : DenseGkr.State) :=
  DenseGkr.begin? v data.challenges (ActionReadback.reference data)
    ⟨0,data.proof,data.requests,0,data.reads,data.actions⟩ = some a

theorem start_sizes {a : DenseGkr.State} (h : Started data v a) :
    v.tops.length = 8 ∧ data.challenges.length = 42 ∧ v.init.length = 128 := by
  simp only [Started,DenseGkr.begin?,Bind.bind,guard,pure,Option.bind_eq_some_iff] at h
  obtain ⟨_,test,_⟩ := h
  split at test <;> try contradiction
  rename_i sizes
  simp only [Bool.and_eq_true,beq_iff_eq] at sizes
  exact ⟨sizes.1.1.2,sizes.1.1.1,sizes.1.2⟩

theorem from_start {a : DenseGkr.State} (h : Started data v a) :
    ∃ x, Origin data v x := by
  obtain ⟨tops,ext,cap⟩ := start_sizes h
  obtain ⟨l,r,hdr,lo,hi,prod,good,_⟩ := DenseGkr.checked_front h
  have msg : (v.tops ++ data.challenges ++ v.init).length = 178 := by
    rw [List.length_append,List.length_append,tops,ext,cap]
  have len : (ActionReadback.reference data).length = 192 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1
  let x : Input := ⟨v.tops ++ data.challenges ++ v.init,l,r,ActionReadback.reference data,
    (data.proof.drop 330).take 24,msg,len,by rw [List.length_take]; exact Nat.min_le_left _ _⟩
  refine ⟨x,?_,rfl,lo,hi,prod.symm,rfl,rfl⟩
  simp only [source,load,tops,ext,cap,hdr,lo,hi,prod,good,beq_self_eq_true,Bool.and_self,
    guard,↓reduceIte,pure,Bind.bind,Option.bind_some]
  rw [assemble,dite_eq_left (show (v.tops ++ data.challenges ++ v.init).length = 178 ∧
    (ActionReadback.reference data).length = 192 from ⟨msg,len⟩)]

theorem first_checked {a : DenseGkr.State}
    (path : DenseGkr.plan.foldlM (DenseGkr.runLayer Blake.hashes) a = some g)
    (width : a.layer.point.length = 4) :
    DenseGkr.validRound Blake.hashes a.layer.seed a.rest a.layer.request = true := by
  have head : DenseGkr.plan = DenseGkr.Kind.product 4 :: DenseGkr.plan.drop 1 := by rfl
  rw [head] at path
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at path
  obtain ⟨_,step,_⟩ := path
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
  obtain ⟨_,_,_,consumed,_⟩ := step
  cases hp : a.layer.point with
  | nil => simp [hp] at width
  | cons p ps =>
    rw [hp,DenseGkr.consume] at consumed
    split at consumed <;> first | assumption | contradiction

def lookupEvent (x : Input) : ConcreteActions.Event :=
  .work (incoming Blake.hashes x) x.lo x.hi 0 2

def frameEvent (x : Input) : ConcreteActions.Event :=
  .commit (lookup Blake.hashes x) x.frame false 4

def polyEvent (x : Input) : ConcreteActions.Event :=
  .commit (layer Blake.hashes x).seed x.poly true 0

structure Registered (data : Data) (v : View) (x : Input) : Prop extends Origin data v x where
  request : data.requests.take 14 = DenseGkr.record 330 (layer Blake.hashes x).request
  committed : (evaluate Blake.hashes x).status = .committed
  reads : ∃ tail, data.reads = (lookupEvent x).read Blake.hashes ++
    ((frameEvent x).read Blake.hashes ++ tail)

theorem read_head {a : DenseGkr.State} (front : Front data v g) (start : Started data v a)
    (o : Origin data v x) :
    ∃ tail, data.reads = (lookupEvent x).read Blake.hashes ++
      ((frameEvent x).read Blake.hashes ++ tail) := by
  have first := DenseAbsorbs.take_prefix (DenseGates.first front o.low o.high)
  have second := (DenseAbsorbs.start start o.low o.high).reads
  have one : (lookupEvent x).read Blake.hashes =
      DenseGates.lookupRead v data.challenges x.lo x.hi := by
    rw [lookupEvent,o.firstSeed]
    all_goals rfl
  have two : data.reads.drop (DenseGates.lookupRead v data.challenges x.lo x.hi).length =
      (frameEvent x).read Blake.hashes ++ a.rest.reads := by
    rw [frameEvent,o.startSeed,o.evals]
    simp only [DenseAbsorbs.beginAt,DenseAbsorbs.frame,DenseAbsorbs.run,DenseAbsorbs.generate,
      List.append_nil] at second
    exact second
  exact ⟨a.rest.reads,by rw [one,← two]; exact first⟩

theorem registered (front : Front data v g) :
    ∃ x, Registered data v x := by
  have run := DenseWhir.from_prefix front
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at run
  obtain ⟨a,start,path⟩ := run
  obtain ⟨x,o⟩ := from_start (data := data) (v := v) start
  obtain ⟨lo,hi,_,l,r,_,_,init,pos,tail,req,_⟩ := DenseGkr.checked_front start
  have low : lo = x.lo := Option.some.inj (l.symm.trans o.low)
  have high : hi = x.hi := Option.some.inj (r.symm.trans o.high)
  rw [low,high,← o.firstLayer] at init
  have width : a.layer.point.length = 4 := by
    rw [init,o.firstLayer]
    exact (DenseGkr.first ..).1
  obtain ⟨_,record,len,canonical,valid,_⟩ := DenseGkr.checked_round (first_checked path width)
  rw [req,pos,init] at record
  rw [tail,← o.coeff] at len canonical
  rw [tail,← o.coeff,init] at valid
  exact ⟨x,o,record,(commit_iff _ _).mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,canonical⟩,valid⟩,
    read_head front start o⟩

/-! Locate the four ordinary advances in the checked read stream.
Prove offsets with arbitrary seed words and suffix before substitution. -/

def leadMoves (x : Input) : List Move :=
  [.tx (lookupEvent x),.tx (frameEvent x),.tx (polyEvent x)]

def rawHead (s : Seed) (l r : Word) (p t a b c d : Seed) (tail : Words) : Words :=
  ([0] ++ List.ofFn s ++ [l,r,0] ++ List.ofFn p ++
    VerifierReads.raw 2 (List.ofFn p ++ List.ofFn t)) ++
    (VerifierReads.raw 4 (List.ofFn a ++ (List.ofFn b ++ (List.ofFn c ++ List.ofFn d))) ++ tail)

theorem raw_offsets (s : Seed) (l r : Word) (p t a b c d : Seed) (tail : Words) :
    let w := rawHead s l r p t a b c d tail
    (w.drop 23).take 8 = List.ofFn p ∧ (w.drop 45).take 8 = List.ofFn a ∧
    (w.drop 56).take 8 = List.ofFn b ∧ (w.drop 67).take 8 = List.ofFn c :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem links_read (r : Registered data v x) :
    (data.reads.drop 23).take 8 = List.ofFn (root Blake.hashes x) ∧
    (data.reads.drop 45).take 8 = List.ofFn (earned Blake.hashes x) ∧
    (data.reads.drop 56).take 8 = List.ofFn (advance Blake.hashes (earned Blake.hashes x)) ∧
    (data.reads.drop 67).take 8 =
      List.ofFn (advance Blake.hashes (advance Blake.hashes (earned Blake.hashes x))) := by
  obtain ⟨tail,h⟩ := r.reads
  rw [h]
  let a := earned Blake.hashes x
  let b := advance Blake.hashes a
  let c := advance Blake.hashes b
  exact raw_offsets (incoming Blake.hashes x) x.lo x.hi (root Blake.hashes x)
    (lookup Blake.hashes x) a b c (advance Blake.hashes c) tail

theorem three_blocks (x : Input) (rs : Words) :
    CompressionOrder.blocks rs 0 (leadMoves x) =
      ordinaryLog (DenseLinks.rootInput (incoming Blake.hashes x) x.lo x.hi) ++
      ordinaryLog ((rs.drop 23).take 8) ++ seededLog (lookup Blake.hashes x) x.frame ++
      ordinaryLog ((rs.drop 45).take 8) ++ ordinaryLog ((rs.drop 56).take 8) ++
      ordinaryLog ((rs.drop 67).take 8) ++ seededLog (layer Blake.hashes x).seed x.poly := by
  have one : CompressionOrder.moreRows rs 0 (lookupEvent x) =
      ordinaryLog ((rs.drop 23).take 8) ++ [] := rfl
  have two : CompressionOrder.moreRows rs 42 (frameEvent x) =
      ordinaryLog ((rs.drop 45).take 8) ++ (ordinaryLog ((rs.drop 56).take 8) ++
        (ordinaryLog ((rs.drop 67).take 8) ++ [])) := rfl
  have three : CompressionOrder.moreRows rs 86 (polyEvent x) = [] := rfl
  change CompressionOrder.Move.rows rs 0 (.tx (lookupEvent x)) ++
    (CompressionOrder.Move.rows rs 42 (.tx (frameEvent x)) ++
    (CompressionOrder.Move.rows rs 86 (.tx (polyEvent x)) ++ [])) = _
  simp only [CompressionOrder.Move.rows,one,two,three]
  simp only [lookupEvent,frameEvent,polyEvent,ConcreteActions.Event.rows,
    CompressionOrder.workRows,List.nil_append,List.append_nil,List.append_assoc]

theorem physical_rows (r : Registered data v x) :
    rows x = ordinaryLog x.msg ++ CompressionOrder.blocks data.reads 0 (leadMoves x) := by
  obtain ⟨a,b,c,d⟩ := links_read r
  rw [three_blocks,a,b,c,d]
  simp [rows,schedule,r.committed,line,Site.rows,List.append_assoc]

open ConcreteActions (Slot Event)
open MerkleReadback (Visit)
open ActionReadback (Prepared)

theorem take_move {k : Slot} {ops : List (Option Slot)} {s : Seed} {ws : Words}
    {vs : List Visit} {ms : List Move} {a : Event}
    (run : CompressionOrder.rebuild (some k :: ops) s ws vs = some ms)
    (head : CompressionOrder.recoverEvent s ws k = some a) :
    ∃ tail, ms = .tx a :: tail ∧ CompressionOrder.rebuild ops (a.next Blake.hashes)
      (ws.drop (CompressionOrder.body a).length) vs = some tail := by
  rw [CompressionOrder.rebuild] at run
  simp only [Bind.bind,pure,Option.bind_eq_some_iff] at run
  obtain ⟨event,got,tail,rest,eq⟩ := run
  have same : event = a := Option.some.inj (got.symm.trans head)
  subst event
  exact ⟨tail,(Option.some.inj eq).symm,rest⟩

theorem recovered_prefix {p : Prepared} {vs : List Visit} {ms : List Move}
    (o : Origin data p.view x) (run : CompressionOrder.recover data p vs = some ms) :
    ∃ tail, ms = leadMoves x ++ tail := by
  have plan : CompressionOrder.program =
      some (.work 0 2) :: some (.commit 192 false 4) :: some (.commit 24 true 0) ::
        CompressionOrder.program.drop 3 := by rfl
  rw [CompressionOrder.recover,plan,CompressionOrder.nonce o.low o.high,← o.firstSeed] at run
  obtain ⟨_,eq₁,go⟩ := take_move (a := lookupEvent x) run rfl
  change CompressionOrder.rebuild _ (lookup Blake.hashes x) (data.proof.drop 138) vs = _ at go
  have frame : CompressionOrder.recoverEvent (lookup Blake.hashes x) (data.proof.drop 138)
      (.commit 192 false 4) = some (frameEvent x) := by
    rw [frameEvent,o.evals]
    all_goals rfl
  obtain ⟨_,eq₂,rest⟩ := take_move go frame
  change CompressionOrder.rebuild _ (layer Blake.hashes x).seed
    ((data.proof.drop 138).drop x.frame.length) vs = _ at rest
  rw [x.frameSize,List.drop_drop] at rest
  have poly : CompressionOrder.recoverEvent (layer Blake.hashes x).seed
      (data.proof.drop 330) (.commit 24 true 0) = some (polyEvent x) := by
    rw [polyEvent,o.coeff]
    all_goals rfl
  obtain ⟨tail,eq₃,_⟩ := take_move rest poly
  exact ⟨tail,by rw [eq₁,eq₂,eq₃]; all_goals rfl⟩

def initialFrame (data : Data) (x : Input) : DenseAbsorbs.Frame :=
  ⟨lookup Blake.hashes x,data.proof.drop 138,3⟩

private theorem head_plan : DenseAbsorbs.plan =
    ⟨192,4⟩ :: ⟨24,0⟩ :: DenseAbsorbs.plan.drop 2 := by rfl

private theorem head_generate (f next : DenseAbsorbs.Frame) (lookupEv mid last mix : ConcreteActions.Event)
    (first : ConcreteActions.gstep f ⟨192,4⟩ = mid)
    (shift : (DenseAbsorbs.generate Blake.hashes f ⟨192,4⟩).result = next)
    (second : ConcreteActions.gstep next ⟨24,0⟩ = last) :
    ∃ tail, (lookupEv :: (ConcreteActions.generate f DenseAbsorbs.plan ++ [mix])).map Move.tx =
      [.tx lookupEv, .tx mid, .tx last] ++ tail := by
  rw [head_plan,ConcreteActions.generate,first,shift,ConcreteActions.generate,second]
  simp only [List.cons_append,List.map_cons,List.nil_append]
  exact ⟨_,rfl⟩

private theorem first_move (seed : Seed) (tape frame : Words)
    (ev : frame = (tape.drop 138).take 192) :
    ConcreteActions.gstep ⟨seed,tape.drop 138,3⟩ ⟨192,4⟩ =
      .commit seed frame false 4 := by
  subst frame
  rfl

private theorem head_shift (h : Hashes) (seed : Seed) (tape frame : Words)
    (ev : frame = (tape.drop 138).take 192) :
    (DenseAbsorbs.generate h ⟨seed,tape.drop 138,3⟩ ⟨192,4⟩).result =
      ⟨(Gkr.draw h (h.chain seed frame) 4).2,tape.drop 330,7⟩ := by
  subst frame
  change (⟨_,(tape.drop 138).drop 192,7⟩ : DenseAbsorbs.Frame) = _
  rw [List.drop_drop]

private theorem second_move (seed : Seed) (tape poly : Words)
    (ev : poly = (tape.drop 330).take 24) :
    ConcreteActions.gstep ⟨seed,tape.drop 330,7⟩ ⟨24,0⟩ =
      .commit seed poly true 0 := by
  subst poly
  rfl

private theorem drawn_seed (h : Hashes) (x : Input) :
    (layer h x).seed = (Gkr.draw h (h.chain (lookup h x) x.frame) 4).2 := by
  unfold layer earned
  generalize Gkr.draw h (h.chain (lookup h x) x.frame) 4 = w
  rfl

theorem head_prefix (g : DenseGkr.State) (o : Origin data v x) :
    ∃ tail, CompressionStops.headMoves v data.challenges data.proof x.lo x.hi g =
      leadMoves x ++ tail := by
  have first : ConcreteActions.gstep (initialFrame data x) ⟨192,4⟩ = frameEvent x :=
    first_move (lookup Blake.hashes x) _ _ o.evals
  let next : DenseAbsorbs.Frame := ⟨(layer Blake.hashes x).seed,data.proof.drop 330,7⟩
  have shift : (DenseAbsorbs.generate Blake.hashes (initialFrame data x) ⟨192,4⟩).result =
      next := by
    unfold next initialFrame
    rw [drawn_seed]
    exact head_shift Blake.hashes (lookup Blake.hashes x) _ _ o.evals
  have second : ConcreteActions.gstep next ⟨24,0⟩ = polyEvent x :=
    second_move (layer Blake.hashes x).seed _ _ o.coeff
  unfold CompressionStops.headMoves
  simp only [← o.startSeed,← o.firstSeed]
  exact head_generate _ _ (lookupEvent x) _ _ _ first shift second

theorem complete_prefix {p : Prepared} {b : CompressionOrder.Book}
    {es : List Event} (bound : ActionReadback.Bound data p es)
    (ok : CompressionOrder.check data p = some b) :
    ∃ x, Registered data p.view x ∧ ∃ tail, b.rows = rows x ++ tail := by
  obtain ⟨_,_,_,_,_,start,_⟩ := DenseGates.start bound.entry.replay
  obtain ⟨x,r⟩ := registered (data := data) (v := p.view) start.front
  unfold CompressionOrder.check at ok
  simp only [Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ms,recovered,last⟩ := ok
  split at last <;> try contradiction
  cases Option.some.inj last
  obtain ⟨tail,h⟩ := recovered_prefix r.toOrigin recovered
  refine ⟨x,r,CompressionOrder.blocks data.reads
    (0+CompressionOrder.readBase (leadMoves x)) tail,?_⟩
  change ordinaryLog (p.view.tops ++ data.challenges ++ p.view.init) ++
    CompressionOrder.blocks data.reads 0 ms = _
  rw [physical_rows r,r.message,h,CompressionOrder.blocks_append]
  simp only [List.append_assoc]

theorem rejected_prefix {ms : List Move} {d : CompressionStops.Halt}
    (sel : CompressionStops.read data = .rejected v ms d) :
    ∃ x, Registered data v x ∧ ∃ tail,
      CompressionStops.rows data v ms d = (rows x ++ tail) ++ d.rows := by
  have go := (CompressionStops.rejection sel).2.1
  simp only [CompressionStops.execute,Bind.bind,pure,Option.bind_eq_some_iff] at go
  obtain ⟨g,front,l,lo,h,hi,f,_,eq⟩ := go
  obtain ⟨x,r⟩ := registered (data := data) (v := v) front
  have a : l = x.lo := Option.some.inj (lo.symm.trans r.low)
  have b : h = x.hi := Option.some.inj (hi.symm.trans r.high)
  have moves := congrArg (fun u : CompressionStops.Run DenseWhir.Fold => u.moves)
    (Option.some.inj eq)
  obtain ⟨suffix,head⟩ := head_prefix g r.toOrigin
  change CompressionStops.headMoves v data.challenges data.proof l h g ++
    (CompressionStops.series 0 DenseWhir.schedule f).moves = ms at moves
  rw [a,b,head,List.append_assoc] at moves
  refine ⟨x,r,CompressionOrder.blocks data.reads (0+CompressionOrder.readBase (leadMoves x))
    (suffix ++ (CompressionStops.series 0 DenseWhir.schedule f).moves),?_⟩
  rw [CompressionStops.rows,CompressionStops.incoming,physical_rows r,r.message,← moves,
    CompressionOrder.blocks_append]
  simp only [List.append_assoc]

/-! A checked capture answers the very same caller. At position i only
the first i output CVs are made available to the requester. The next
record is then checked at its own physical word offset. -/

open CompressionCapture (Journal Pass ErrorFields)

def response (record : Words) : Digest :=
  ConcreteBlocks.chaining (CompressionCapture.sample record).output

def askRecorded (x : Input) (j : Journal) (p : Pass) (i : Nat) :=
  offer (((CompressionCapture.records j p).take i).map response) (caller x)

structure Captured (x : Input) (j : Journal) (p : Pass) : Prop where
  count : (trace fixed (caller x)).length = 31
  read : ∀ i q, (trace fixed (caller x))[i]? = some q →
    let r := CompressionCapture.slice j.words (CompressionCapture.offset j p + 72*i) 72
    (CompressionCapture.records j p)[i]? = some r ∧
    CompressionCapture.valid r = true ∧ response r = fixed q ∧
    ∃ a, (rows x)[i]? = some a ∧ a.address = q ∧
      CompressionCapture.sample r = ActionReadback.pack i a (ConcreteBlocks.execute q)

variable {bs : CompressionCapture.Bytes} {j : Journal} {p : Pass}

theorem capture_join {msg : Words} {tags : List Nat} {code pos : Nat} {err : ErrorFields}
    {entries : List ConcreteBlocks.Entry} (r : Registered data v x)
    (decoded : CompressionCapture.decode bs = some j)
    (ok : CompressionCapture.Corresponds j p msg tags code pos err entries)
    (starts : ∃ tail, entries = rows x ++ tail) : Captured x j p := by
  obtain ⟨tail,eq⟩ := starts
  constructor
  · rw [counted,(concrete x).1,ite_eq_left r.committed]
  intro i q hit
  rw [(concrete x).2,List.getElem?_map] at hit
  obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have loc : entries[i]? = some a := by
    rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose,found]
  obtain ⟨w,seen,_,_,valid,packed⟩ := ok.row i a loc
  have cut := (CompressionCapture.occurrence decoded p i w seen).2.2
  dsimp only
  rw [cut]
  refine ⟨seen,valid,?_,a,found,rfl,packed⟩
  rw [response,packed]
  all_goals rfl

theorem Captured.answers (h : Captured x j p) (i : Nat) (le : i ≤ 31) :
    ((CompressionCapture.records j p).map response).take i =
      ((trace fixed (caller x)).map fixed).take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i < (trace fixed (caller x)).length := by rw [h.count]; exact le
    let q := (trace fixed (caller x))[i]
    have get : (trace fixed (caller x))[i]? = some q := List.getElem?_eq_getElem lt
    obtain ⟨record,_,same,_⟩ := h.read i q get
    have nth : ((CompressionCapture.records j p).map response)[i]? =
        ((trace fixed (caller x)).map fixed)[i]? := by
      rw [List.getElem?_map,List.getElem?_map,record,get,Option.map_some,
        Option.map_some,same]
    rw [List.take_add_one,List.take_add_one,ih (Nat.le_of_succ_le le),nth]

theorem Captured.causal (h : Captured x j p) (i : Nat) (le : i ≤ 31) :
    askRecorded x j p i = (trace fixed (caller x))[i]? := by
  rw [askRecorded,List.map_take,h.answers i le,← List.map_take,offers]

theorem Captured.end_of_segment (h : Captured x j p) : askRecorded x j p 31 = none := by
  rw [h.causal 31 (by decide),List.getElem?_eq_none (Nat.le_of_eq h.count)]

theorem original (o : Origin data v x) (decoded : App.decode data.owner = some v) :
    readInput data.owner data.challenges data.products data.proof = some x := by
  simp only [readInput,Bind.bind,decoded,Option.bind_some]
  exact o.parsed

theorem both_matched (ok : CompressionCapture.check data bs = .bothMatched) :
    ∃ j v x, CompressionCapture.decode bs = some j ∧ App.decode data.owner = some v ∧
      readInput data.owner data.challenges data.products data.proof = some x ∧
      Registered data v x ∧ ∀ p, Captured x j p := by
  obtain ⟨a,b,dec,_,_,_,⟨prep,es,bound,book⟩,_,_,passes⟩ := CompressionCapture.accepted ok
  obtain ⟨x,r,pre⟩ := complete_prefix bound book
  exact ⟨a,prep.view,x,dec,bound.entry.owner,original r.toOrigin bound.entry.owner,r,
    fun pass => capture_join r dec (passes pass) pre⟩

theorem plain_stopped (ok : CompressionCapture.check data bs = .plainStopped) :
    ∃ j v x ms d, CompressionCapture.decode bs = some j ∧
      CompressionStops.read data = .rejected v ms d ∧ CompressionStops.Cut v data ms d ∧
      readInput data.owner data.challenges data.products data.proof = some x ∧
      Registered data v x ∧ Captured x j .plain ∧
      CompressionCapture.entered j .reader = 0 ∧ j.reader = [] := by
  obtain ⟨a,v,ms,d,dec,_,_,sel,cut,_,_,_,_,zero,empty,plain⟩ := CompressionCapture.rejected ok
  obtain ⟨x,r,tail,pre⟩ := rejected_prefix sel
  have own := (CompressionStops.rejection sel).1
  simp only [CompressionStops.owner,Bind.bind,pure,Option.bind_eq_some_iff] at own
  obtain ⟨_,header,_,_,_,_,eq⟩ := own
  refine ⟨a,v,x,ms,d,dec,sel,cut,original r.toOrigin (header.trans eq),r,
    capture_join r dec plain ?_,zero,empty⟩
  exact ⟨tail ++ d.rows,by rw [pre,List.append_assoc]⟩

/-! Link the control branch directly to the production round checker.
Here a.rest is the cursor returned by begin?, including the actual pending
action suffix. Only the two journal comparisons involve that suffix
or the supplied requests. Both comparisons are downstream of the
caller. The table is arbitrary and need not match either journal. -/

theorem audit_iff {a : DenseGkr.State} (start : Started data v a)
    (o : Origin data v x) (h : Hashes) :
    DenseGkr.validRound h (layer h x).seed a.rest (layer h x).request = true ↔
      (evaluate h x).status = .committed ∧
      data.requests.take 14 = DenseGkr.record 330 (layer h x).request ∧
      a.rest.actions.take 46 = DenseGkr.direct h (layer h x).seed a.rest := by
  obtain ⟨_,_,_,_,_,_,_,_,pos,tape,req,_⟩ := DenseGkr.checked_front start
  have small : a.rest.pos < 2^32 := by
    rw [pos]
    decide
  rw [commit_iff]
  simp only [DenseGkr.validRound,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    req,tape,← o.coeff]
  rw [pos] at small ⊢
  constructor
  · rintro ⟨⟨⟨⟨_,record⟩,fields⟩,check⟩,log⟩
    exact ⟨⟨fields,check⟩,record,log⟩
  · rintro ⟨⟨fields,check⟩,record,log⟩
    exact ⟨⟨⟨⟨small,record⟩,fields⟩,check⟩,log⟩

theorem continuation (h : Hashes) (x : Input)
    (go : (evaluate h x).status = .committed) :
    (evaluate h x).cursor = 354 ∧ ∀ p : Ext.Elem,
      (evaluate h x).seed = (Gkr.step h (layer h x).seed p x.poly).1 := by
  have full := ((commit_iff h x).mp go).1
  have len : x.poly.length = 24 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp full).1
  change branch (layer h x).request x.poly = .committed at go
  constructor
  · change 330 + x.poly.length = 354
    rw [len]
  · intro p
    simp only [evaluate,go,↓reduceIte,finish,Gkr.step]

theorem endpoint_stop (F : Primitive) (x : Input)
    (full : DenseGkr.fields x.poly 24 = true)
    (bad : Gkr.roundOK (layer (engine F) x).request x.poly = false) :
    (play F (caller x)).status = .endpoint ∧ (play F (caller x)).cursor = 354 ∧
    (trace F (caller x)).length = 29 ∧
    offer (((trace F (caller x)).take 29).map F) (caller x) = none := by
  obtain ⟨ret,pos⟩ := endpoint (engine F) x full bad
  have stat : (play F (caller x)).status = .endpoint := by
    rw [computed,ret]
    all_goals rfl
  exact ⟨stat,by rw [computed,pos],stopped F x (by rw [stat]; decide)⟩

/-- An actual stop family made from the input, without modifying the
oracle or selecting particular answers. Cut immediately before the
first coefficient. No suffix of a trace is an input to this cut. -/
def cutInput (x : Input) : Input := {x with poly := [],polySize := by decide}

private theorem emptyPoly (v : Input) (h : v.poly = []) : v = cutInput v := by
  cases v
  simp only at h
  simp [cutInput,h]

theorem cut_load {ext ref tape : Words} (ok : load v ext ref tape = some x) :
    load v ext ref (tape.take 330) = some (cutInput x) := by
  have top : (tape.take 330).take 136 = tape.take 136 := by
    rw [List.take_take]
    all_goals rfl
  have frame : ((tape.take 330).drop 138).take 192 = (tape.drop 138).take 192 := by
    rw [List.drop_take,List.take_take]
    all_goals rfl
  simp only [load,Bind.bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨u,header,l,lo,r,hi,w,good,built⟩ := ok
  rw [top,frame,List.getElem?_take_of_lt (show 136 < 330 by decide),
    List.getElem?_take_of_lt (show 137 < 330 by decide)]
  refine ⟨u,header,l,lo,r,hi,w,good,?_⟩
  unfold assemble at built ⊢
  split at built <;> try contradiction
  rename_i sz
  cases Option.some.inj built
  rw [dite_eq_left sz]
  apply congrArg some
  refine (emptyPoly _ ?_).trans rfl
  change ((tape.take 330).drop 330).take 24 = []
  rw [List.drop_take]
  rfl

theorem cut_words {owner ext products tape : Words}
    (ok : readInput owner ext products tape = some x) :
    readInput owner ext products (tape.take 330) = some (cutInput x) := by
  simp only [readInput,Bind.bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨v,dec,loaded⟩ := ok
  exact ⟨v,dec,cut_load loaded⟩

theorem cut_stop (x : Input) (F : Primitive) :
    let y := cutInput x
    (play F (caller y)).status = .eof ∧ (play F (caller y)).cursor = 330 ∧
    (trace F (caller y)).length = 29 ∧
    offer (((trace F (caller y)).take 29).map F) (caller y) = none := by
  intro y
  have lt : y.poly.length < 24 := by
    change 0 < 24
    decide
  have ret := (computed F y).trans (short (engine F) y lt)
  have status : (play F (caller y)).status = .eof := by
    rw [ret]
    all_goals rfl
  refine ⟨status,?_,stopped F y (by rw [status]; decide)⟩
  rw [ret]
  all_goals rfl

private theorem cut_keys (room : 178 ≤ e+10) (x : Input) (h : Hashes) :
    keys room h (cutInput x) = keys room h x := by
  cases x
  rfl

private theorem eval_request (h : Hashes) (x : Input) :
    (evaluate h x).request = (layer h x).request := by
  unfold evaluate
  generalize layer h x = a
  rfl

private theorem cut_request (x : Input) (h : Hashes) :
    (evaluate h (cutInput x)).request = (evaluate h x).request := by
  have same : layer h (cutInput x) = layer h x := by
    unfold layer
    have draw : earned h (cutInput x) = earned h x := by cases x; rfl
    rw [draw]
    rfl
  rw [eval_request, eval_request, same]

private theorem cut_lead (F : Primitive) (x : Input) :
    leadKeys F (cutInput x) = leadKeys F x := by
  cases x
  rfl

private theorem cut_earned (x : Input) (h : Hashes) :
    earned h (cutInput x) = earned h x := by
  cases x
  rfl

private theorem cut_order (F : Primitive) (x : Input) :
    trace F (caller x) = trace F (caller (cutInput x)) ++ finalKeys F x := by
  have stop := cut_stop x F
  have absent : finalKeys F (cutInput x) = [] := by
    rw [finalKeys,ite_eq_right (by rw [stop.1]; decide)]
  have pre := order_split F (cutInput x)
  dsimp only at pre
  rw [absent,cut_earned,cut_lead] at pre
  rw [pre,order_split]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem cut_correspondence (room : 178 ≤ e+10) (x : Input) (f : Table e) (F : Primitive) :
    requests f (calls room (cutInput x)) = requests f (calls room x) ∧
    (play F (caller (cutInput x))).request = (play F (caller x)).request ∧
    trace F (caller (cutInput x)) = (trace F (caller x)).take 29 := by
  refine ⟨?_,?_,?_⟩
  · rw [key_order,key_order,cut_keys]
  · rw [computed,computed,cut_request]
  · rw [cut_order F x,List.take_left' (cut_stop x F).2.2.1]

/-! Scope. The segment ends at the direct digest of the first cubic,
or earlier on EOF, a failed endpoint, or unsupported encoding. The
latter is a diagnostic boundary. No conclusion about the remaining
host execution follows from it. The capture comparison covers exactly
the verdicts of the imported reader, whose known rejections occur
after this GKR prefix. A truncated-tape execution above is a separate
functional control and makes no assertion about physical samples.

For a decoded standalone component use readInput owner challenges
products proof. On some x, calls room x is the ordinary program and
caller x the address program. askRecorded x j pass i uses i prior
records. Rows 0 through 30 are checked for each matched pass.

This file maps one invocation at a time. It does not filter a population,
merge jobs or passes, or give a comparison cost. Using it in a release
argument still requires authenticated source data and capture, the rest
of the adaptive caller, and any necessary external comparison theorem.
-/

#print axioms draw_four
#print axioms layer_seed
#print axioms zero_gate
#print axioms short
#print axioms endpoint
#print axioms commit_iff
#print axioms public_schedule
#print axioms site_count
#print axioms message_capacity
#print axioms message_words
#print axioms nonce_words
#print axioms link_words
#print axioms cubic_run
#print axioms cubic_sites
#print axioms program_run
#print axioms program_sites
#print axioms ideal_reply
#print axioms digest_interpret
#print axioms ordinary_exact
#print axioms pinned_reply
#print axioms pinned_digest
#print axioms frontier
#print axioms saturated
#print axioms address_injective
#print axioms key_order
#print axioms next_key
#print axioms repeat_path
#print axioms offers
#print axioms terminal_reply
#print axioms absorb_play
#print axioms absorb_trace
#print axioms stream_at
#print axioms stream_length
#print axioms Site.address_size
#print axioms compiled_play
#print axioms compiled_trace
#print axioms computed
#print axioms ordered
#print axioms count_sites
#print axioms counted
#print axioms next_address
#print axioms no_more
#print axioms stopped
#print axioms repeat_at
#print axioms world
#print axioms work_stream
#print axioms link_stream
#print axioms lead_count
#print axioms order_split
#print axioms repeated_compressions
#print axioms first_after_guard
#print axioms fixed_work
#print axioms fixed_world
#print axioms concrete_step
#print axioms piece_fit
#print axioms concrete_walk
#print axioms concrete_absorb
#print axioms engine_fixed
#print axioms Site.fixed_addresses
#print axioms concrete
#print axioms same_concrete
#print axioms Origin.firstSeed
#print axioms Origin.startSeed
#print axioms Origin.firstLayer
#print axioms start_sizes
#print axioms from_start
#print axioms first_checked
#print axioms read_head
#print axioms registered
#print axioms raw_offsets
#print axioms links_read
#print axioms three_blocks
#print axioms physical_rows
#print axioms take_move
#print axioms recovered_prefix
#print axioms head_prefix
#print axioms complete_prefix
#print axioms rejected_prefix
#print axioms capture_join
#print axioms Captured.answers
#print axioms Captured.causal
#print axioms Captured.end_of_segment
#print axioms original
#print axioms both_matched
#print axioms plain_stopped
#print axioms audit_iff
#print axioms continuation
#print axioms endpoint_stop
#print axioms cut_load
#print axioms cut_words
#print axioms cut_stop
#print axioms cut_correspondence

end
end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionCaller
