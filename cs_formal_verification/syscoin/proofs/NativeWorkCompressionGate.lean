import NativeWorkCompressionRounds
import NativeWorkCompressionStops
import NativeWorkAppDenseNextCommit
import NativeWorkCompressionCaller
import NativeWorkHashComparison
import NativeWorkConcreteBlocks
import NativeWorkConcreteActions
import NativeWorkAppDenseGates
import NativeWorkAppDenseFirstRound
import NativeWorkAppDenseWireShift
import NativeWorkAppDenseReceived
import NativeWorkAppDenseFramePath
import NativeWorkAppDenseFrameIndex
import NativeWorkAppDensePrefixQuery
import NativeWorkAppDenseGkr
import NativeWorkAppDenseWhir
import NativeWorkAppDenseAbsorbs
import NativeWorkAppDenseLinks
import NativeWorkAppDenseCascade
import NativeWorkAppDenseBatch
import NativeWorkAppDenseQuadratic
import NativeWorkAppDenseBaseError
import NativeWorkAppDenseShift
import NativeWorkActionReadback
import NativeUnifiedRound

/-!
FF09 0c189d12d43c9d8d3cfb9b9271b44e71c23b0427
Expanded native140, inits_and_teardowns, slot six, one verifier pass.
The input to each experiment is CompressionRounds.Source. No journal,
answer tape, successful parse or successful earlier result is supplied.
The inherited report survives even when there is no WHIR continuation.

Source order at this revision
* verifier/src/generated/inits_and_teardowns/native140/gkr.rs 2802-2836
* verifier/src/generated/inits_and_teardowns/native140/whir.rs 39-67,
  97-108, 126-253 and 828-852
* verifier/src/generated/common_native140/mod.rs 573-618
* verifier_common/src/whir/mod.rs 162-198
* transcript/src/blake2s.rs 267-309, 363-427 and 698-728.

One root per supplied nonce pair, including on work rejection. There is
no worker search in this program. All probes, outstanding tickets, retries,
other passes and discarded work remain in their own original histories.
An encoding exit is a limit of the canonical model. The host can reduce
field words. Missing evidence is distinct from any execution outcome.
The next operation on reaching the boundary is the first authentication.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 2600000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionGate

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open CompressionRounds (Slice Node Source bare)
open CompressionCaller (Site engine nonceKey linkKey)
open HashComparison (Calls resultOf requests)
open NativeSampler.DrawLayout (Digest)
open NativeSampler.DrawLayout.Paired (Key)
open V33.Pinned (Block chunks)
open ActionReadback (Data)
open Ext (Elem)
open DenseReceived (Session Verified)
open DenseBoundary (base)

attribute [local irreducible] Blake.hashes Statement.hash DenseGkr.plan
  DenseWhir.front DenseWhir.replay DenseWhir.ordered DenseWhir.opens
  DenseWhir.commit DenseWhir.gate DenseWhir.fresh DenseWhir.foldOne
  DenseWhir.quadratic DenseWhir.begin? Whir.powers CompressionRounds.build

variable {e : Nat}

inductive Phase where
  | batch | fold | outside | query
  deriving DecidableEq

def Phase.bits : Phase → Nat
  | .batch => 11
  | .fold => 7
  | .outside => 11
  | .query => 21

/-- The paid digest is block zero. Only later blocks issue links. -/
def Phase.extra : Phase → Nat
  | .query => 30
  | _ => 0

inductive Frame where
  | polynomial | cap | value
  deriving DecidableEq

def Frame.size : Frame → Nat
  | .polynomial => 18
  | .cap => 128
  | .value => 6

def Frame.reduced : Frame → Bool
  | .cap => false
  | _ => true

structure Mark where
  seed : Seed
  input : Slice
  prior : Nat

def mark (s : DenseWhir.State) : Mark := ⟨s.seed,bare s.c,s.c.prior⟩

def Mark.skip (m : Mark) (n : Nat) : Mark := {m with input := m.input.skip n}

structure Point where
  m : Mark
  claim : Elem
  z : List Elem
  scale : Elem
  entries : List DenseWhir.Term
  cap : Words
  gamma : List Elem

def point (f : DenseWhir.Fold) : Point :=
  ⟨mark f.s,f.claim,f.z,f.scale,f.entries,f.cap,f.gamma⟩

structure Opening where
  fold : Point
  alpha : Elem
  cap : Words
  outside : Words
  value : Words
  raw : Words
  delta : Elem
  next : Mark

def Opening.order (a : Opening) := DenseWhir.ordered base a.raw

/-- The current tree uses the old cap. The new cap is for the next round. -/
def Opening.context (a : Opening) : DenseWhir.Context :=
  ⟨base,a.fold.cap,a.fold.gamma,[a.alpha],DenseWhir.tensor [a.alpha],
    DenseShift.weights a.delta base.queries,none⟩

def Opening.start (a : Opening) (c : DenseGkr.Cursor) : DenseWhir.Window :=
  ⟨{c := c},Ext.mul (Ext.get a.value 0) a.delta,
    ⟨DenseWhir.field a.outside,a.delta⟩ :: a.fold.entries⟩

inductive Reason where
  | shape | noPoint
  | lowEOF (p : Phase) | highEOF (p : Phase) | rejected (p : Phase)
  | short (f : Frame) | encoding (f : Frame) | endpoint
  deriving DecidableEq

inductive Exit where
  | earlier
  | unavailable
  | stopped (why : Reason) (here : Mark)
  | ready (a : Opening)

inductive Ask where
  | work (p : Phase) (s : Seed) (lo hi : Word)
  | link (s : Seed)
  | fresh (s : Seed)

def Ask.words : Ask → Words
  | .work _ s l r => DenseLinks.rootInput s l r
  | .link s | .fresh s => List.ofFn s

def Ask.key (e : Nat) : Ask → Key e
  | .work _ s l r => nonceKey e s l r
  | .link s | .fresh s => linkKey e s

theorem Ask.address (e : Nat) (q : Ask) : DenseDomain.address (q.key e) = q.words := by
  cases q with
  | work => exact CompressionCaller.nonce_words ..
  | link | fresh => exact CompressionCaller.link_words ..

inductive Event where
  | answered (q : Ask) (d : Seed)
  | absorbed (s : Seed) (xs : Words) (d : Seed)
  | posted (pos : Nat) (claim : Elem)

def Event.keys (e : Nat) : Event → List (Key e)
  | .answered q _ => [q.key e]
  | _ => []

def Event.sites : Event → List Site
  | .answered q _ => [.ordinary q.words]
  | .absorbed s xs _ => [.seeded s xs]
  | .posted .. => []

def Event.packet : Event → Words
  | .posted i q => DenseWhir.record i q
  | _ => []

inductive Task where
  | halt (out : Exit)
  | ask (q : Ask) (go : Seed → Task)
  | absorb (s : Seed) (xs : Words) (go : Seed → Task)
  | post (pos : Nat) (claim : Elem) (next : Task)

def result (h : Hashes) : Task → Exit
  | .halt x => x
  | .ask q go => result h (go (h.hash q.words))
  | .absorb s xs go => result h (go (h.chain s xs))
  | .post _ _ t => result h t

def events (h : Hashes) : Task → List Event
  | .halt _ => []
  | .ask q go => .answered q (h.hash q.words) :: events h (go (h.hash q.words))
  | .absorb s xs go => .absorbed s xs (h.chain s xs) :: events h (go (h.chain s xs))
  | .post i q t => .posted i q :: events h t

def more : Nat → Seed → (Words → Seed → Task) → Task
  | 0,d,k => k (List.ofFn d) d
  | n+1,d,k => .ask (.link d) fun b =>
      more n b (fun xs t => k (List.ofFn d ++ xs) t)

def gate (p : Phase) (m : Mark) (k : Words → Mark → Task) : Task :=
  match m.input.tape with
  | [] => .halt (.stopped (.lowEOF p) m)
  | [_] => .halt (.stopped (.highEOF p) (m.skip 1))
  | l::r::_ =>
    .ask (.work p m.seed l r) fun d =>
      if HashRead.passes (d 0) p.bits then
        more p.extra d (fun xs t => k xs ⟨t,m.input.skip 2,m.prior+1+(p.extra+1)⟩)
      else .halt (.stopped (.rejected p) (m.skip 2))

def valid (f : Frame) (xs : Words) :=
  xs.length == f.size && (!f.reduced || xs.all canonical)

def frame (f : Frame) (m : Mark) (check : Words → Bool) (k : Words → Mark → Task) : Task :=
  let xs := m.input.tape.take f.size
  if valid f xs then
    if check xs then
      .absorb m.seed xs (fun d => k xs ⟨d,m.input.skip f.size,m.prior⟩)
    else .halt (.stopped .endpoint (m.skip f.size))
  else .halt (.stopped (if xs.length < f.size then .short f else .encoding f)
    (m.skip xs.length))

def delta (s : Seed) := Ext.get ((List.ofFn s).map reduceRaw) 0

def correction (f : Point) (a : Elem) (cap outside data raw : Words) (x : Mark) :=
  Task.ask (.fresh x.seed) fun d =>
    .halt (.ready ⟨f,a,cap,outside,data,raw,delta d,⟨d,x.input,x.prior+1⟩⟩)

def update (f : Point) (a : Elem) : Task :=
  frame .cap f.m (fun _ => true) fun cap u =>
  gate .outside u fun out v =>
  frame .value v (fun _ => true) fun data s =>
  gate .query s (correction f a cap out data)

def advance (f : Point) (z : Elem) (zs : List Elem) (xs : Words) (a : Elem) (m : Mark) : Point :=
  { f with
    m := m
    z := zs
    claim := Ext.horner (Ext.group 3 xs) a
    scale := Ext.mul f.scale (Gkr.equalityFactor z a)
    entries := f.entries.map (DenseWhir.advance a) }

def fold (f : Point) : Task :=
  match f.z with
  | [] => .halt (.stopped .noPoint f.m)
  | z::zs =>
    .post f.m.input.pos f.claim (
      frame .polynomial f.m (fun xs => Ext.equal f.claim (DenseWhir.endpoints xs)) fun xs u =>
      gate .fold u fun raw m =>
        let a := DenseWhir.field raw
        update (advance f z zs xs a m) a)

def batch (cap : Words) (l : Gkr.Layer) (raw : Words) (m : Mark) : Point :=
  let p := Whir.powers (DenseWhir.field raw) 32
  ⟨m,Ext.dot (l.claims.take 32) p,l.point,Ext.one,[],cap,p⟩

def start (cap : Words) (n : Nat) (x : Node) : Task :=
  let m : Mark := ⟨x.layer.seed,x.input,n⟩
  if x.input.pos == 9294 && n == 50 && x.layer.claims.length == 34 &&
      x.layer.point.length == 24 then
    gate .batch m (fun raw s => fold (batch cap x.layer raw s))
  else .halt (.stopped .shape m)

/-- Lookup verification and its two blocks contribute three read ticks.
The opening and the terminal frames contribute their own draw widths. -/
def credit : CompressionRounds.Slot → Nat
  | .ordinary 10 => 3
  | .seeded .opening _ => 4
  | .seeded (.terminal k) _ => DenseAbsorbs.width k
  | _ => 0

def ticks (r : CompressionRounds.Report e) :=
  CompressionRounds.cost credit (r.log.map CompressionRounds.slot)

def resume (src : Source) (r : CompressionRounds.Report e) : Task :=
  match r.out with
  | .complete x =>
    match App.decode src.owner with
    | none => .halt .unavailable
    | some v => start v.init (ticks r) x
  | _ => .halt .earlier

def prior (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  CompressionRounds.report h (CompressionRounds.build room src)

def suffix (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  resume src (prior room src h)

theorem read_clock {room : 178 ≤ e+10} {src : Source} {h : Hashes} {x : Node}
    (ok : (prior room src h).out = .complete x) : ticks (prior room src h) = 50 := by
  change CompressionRounds.result h (CompressionRounds.build room src) = .complete x at ok
  change CompressionRounds.cost credit
    (CompressionRounds.paid h (CompressionRounds.build room src)) = 50
  rw [(CompressionRounds.all_paths room h src).full ok,CompressionRounds.cost_schedule]
  decide +kernel

theorem previous_exit {room : 178 ≤ e+10} {src : Source} {h : Hashes}
    (miss : ∀ x, (prior room src h).out ≠ .complete x) :
    result h (suffix room src h) = .earlier ∧ events h (suffix room src h) = [] := by
  unfold suffix resume
  cases eq : (prior room src h).out with
  | complete x => exact False.elim (miss x eq)
  | _ => exact ⟨rfl,rfl⟩

/-! Compilation. The two programs share a source and a control language.
Only the digest program fixes the seeded operation. The primitive program
sequences actual chaining values and serializes each compression address. -/

structure Report (e : Nat) where
  gkr : CompressionRounds.Report e
  out : Exit
  log : List Event

def report (room : 178 ≤ e+10) (src : Source) (h : Hashes) : Report e :=
  ⟨prior room src h,result h (suffix room src h),events h (suffix room src h)⟩

def keys (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  CompressionRounds.keys h (CompressionRounds.build room src) ++
    (events h (suffix room src h)).flatMap (Event.keys e)

def sites (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  CompressionRounds.callsAt h (CompressionRounds.build room src) ++
    (events h (suffix room src h)).flatMap Event.sites

def posts (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  CompressionRounds.posts h (CompressionRounds.build room src) ++
    (events h (suffix room src h)).flatMap Event.packet

def addresses (room : 178 ≤ e+10) (src : Source) (F : Primitive) :=
  (sites room src (engine F)).flatMap (CompressionCaller.Site.addresses F)

def attach {A B : Type} : Calls e A → (A → Calls e B) → Calls e B
  | .stop a,k => k a
  | .read q go,k => .read q fun d => attach (go d) k

theorem attach_run {A B : Type} (f : Table e) (t : Calls e A) (k : A → Calls e B) :
    resultOf f (attach t k) = resultOf f (k (resultOf f t)) ∧
    requests f (attach t k) = requests f t ++ requests f (k (resultOf f t)) := by
  induction t with
  | stop => exact ⟨rfl,rfl⟩
  | read q go ih =>
    obtain ⟨a,b⟩ := ih (f q)
    simp only [attach,resultOf,requests,List.cons_append]
    exact ⟨a,congrArg (List.cons q) b⟩

def plain (r : CompressionRounds.Report e) : Task → List Event → Calls e (Report e)
  | .halt x,pre => .stop ⟨r,x,pre⟩
  | .ask q go,pre => .read (q.key e) fun d =>
      plain r (go (CompressionCaller.reply d)) (pre ++ [.answered q (CompressionCaller.reply d)])
  | .absorb s xs go,pre =>
      let d := Blake.hashes.chain s xs
      plain r (go d) (pre ++ [.absorbed s xs d])
  | .post i q t,pre => plain r t (pre ++ [.posted i q])

theorem plain_run (f : Table e) (h : Hashes)
    (get : ∀ k, h.hash (DenseDomain.address k) = CompressionCaller.reply (f k))
    (chain : h.chain = Blake.hashes.chain)
    (r : CompressionRounds.Report e) (t : Task) (pre : List Event) :
    resultOf f (plain r t pre) = ⟨r,result h t,pre ++ events h t⟩ ∧
    requests f (plain r t pre) = (events h t).flatMap (Event.keys e) := by
  induction t generalizing pre with
  | halt => simp [plain,resultOf,requests,result,events]
  | ask q go ih =>
    have read := get (q.key e)
    rw [q.address] at read
    obtain ⟨a,b⟩ := ih (CompressionCaller.reply (f (q.key e))) (pre ++ [.answered q (CompressionCaller.reply (f (q.key e)))])
    simp only [plain,resultOf,requests,result,events,read,List.flatMap_cons,Event.keys,
      a,b,List.append_assoc,List.singleton_append,and_self]
  | absorb s xs go ih =>
    obtain ⟨a,b⟩ := ih (Blake.hashes.chain s xs) (pre ++ [.absorbed s xs (Blake.hashes.chain s xs)])
    simp only [plain,result,events,chain,List.flatMap_cons,Event.keys,a,b,
      List.append_assoc,List.singleton_append,List.nil_append,and_self]
  | post i q t ih =>
    obtain ⟨a,b⟩ := ih (pre ++ [.posted i q])
    simp only [plain,result,events,List.flatMap_cons,Event.keys,a,b,
      List.append_assoc,List.singleton_append,List.nil_append,and_self]

def ordinary (room : 178 ≤ e+10) (src : Source) :=
  attach (CompressionRounds.ordinary (CompressionRounds.build room src))
    (fun r => plain r (resume src r) [])

theorem digest_run (room : 178 ≤ e+10) (src : Source) (f : Table e) (h : Hashes)
    (get : ∀ k, h.hash (DenseDomain.address k) = CompressionCaller.reply (f k))
    (chain : h.chain = Blake.hashes.chain) :
    resultOf f (ordinary room src) = report room src h ∧
    requests f (ordinary room src) = keys room src h := by
  let t := CompressionRounds.build room src
  have front : resultOf f (CompressionRounds.ordinary t) = prior room src h ∧
      requests f (CompressionRounds.ordinary t) = CompressionRounds.keys h t :=
    CompressionRounds.ordinary_run f h get chain t []
  have tail := plain_run f h get chain (prior room src h) (suffix room src h) []
  have a := attach_run f (CompressionRounds.ordinary t) (fun r => plain r (resume src r) [])
  rw [front.1,front.2] at a
  exact ⟨a.1.trans tail.1,a.2.trans (congrArg (fun l => CompressionRounds.keys h t ++ l) tail.2)⟩

theorem digest_experiment (room : 178 ≤ e+10) (src : Source) (f : Table e) :
    resultOf f (ordinary room src) = report room src (CompressionCaller.ideal f) ∧
    requests f (ordinary room src) = keys room src (CompressionCaller.ideal f) :=
  digest_run room src f _ (CompressionCaller.ideal_reply f) rfl

theorem digest_fixed (room : 178 ≤ e+10) (src : Source) :
    resultOf (pin e Statement.hash) (ordinary room src) = report room src Blake.hashes ∧
    requests (pin e Statement.hash) (ordinary room src) = keys room src Blake.hashes :=
  digest_run room src _ _ (CompressionCaller.pinned_reply e) rfl

open CompressionRounds (pack port tableOf)

def blocks (room : 178 ≤ e+10) : ConcreteGate.State → List Block →
    (Seed → Calls e (Report e)) → Calls e (Report e)
  | cv,[],k => k (ConcreteBlocks.asSeed cv)
  | cv,b::bs,k => .read (pack room (ConcreteBlocks.key cv b)) fun d =>
      blocks room (ConcreteBlocks.restore d) bs k

theorem blocks_run (room : 178 ≤ e+10) (f : Table e) (cv : ConcreteGate.State)
    (bs : List Block) (k : Seed → Calls e (Report e)) :
    let F := port room f
    let u := k (ConcreteBlocks.asSeed (CompressionCaller.after F cv bs))
    resultOf f (blocks room cv bs k) = resultOf f u ∧
    requests f (blocks room cv bs k) =
      (CompressionCaller.stream F cv bs).map (pack room) ++ requests f u := by
  dsimp only
  induction bs generalizing cv with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,z⟩ := ih (CompressionCaller.transform (port room f) cv b)
    rw [blocks,resultOf,requests,CompressionCaller.stream,List.map_cons,List.cons_append]
    exact ⟨a,congrArg (List.cons _) z⟩

def blockTree (room : 178 ≤ e+10) (r : CompressionRounds.Report e) :
    Task → List Event → Calls e (Report e)
  | .halt x,pre => .stop ⟨r,x,pre⟩
  | .ask q go,pre =>
    blocks room WorkQuantum.initial (chunks q.words)
      (fun d => blockTree room r (go d) (pre ++ [.answered q d]))
  | .absorb s xs go,pre =>
    blocks room (ConcreteBlocks.seedState s) (chunks xs)
      (fun d => blockTree room r (go d) (pre ++ [.absorbed s xs d]))
  | .post i q t,pre => blockTree room r t (pre ++ [.posted i q])

theorem block_run (room : 178 ≤ e+10) (f : Table e) (r : CompressionRounds.Report e)
    (t : Task) (pre : List Event) :
    let F := port room f
    let h := engine F
    resultOf f (blockTree room r t pre) = ⟨r,result h t,pre ++ events h t⟩ ∧
    requests f (blockTree room r t pre) =
      (((events h t).flatMap Event.sites).flatMap (CompressionCaller.Site.addresses F)).map (pack room) := by
  dsimp only
  let F := port room f
  induction t generalizing pre with
  | halt => simp [blockTree,resultOf,requests,result,events]
  | ask q go ih =>
    let d := ConcreteBlocks.asSeed (CompressionCaller.after F WorkQuantum.initial (chunks q.words))
    obtain ⟨a,b⟩ := ih d (pre ++ [.answered q d])
    have run := blocks_run room f WorkQuantum.initial (chunks q.words)
      (fun z => blockTree room r (go z) (pre ++ [.answered q z]))
    dsimp only at run
    rw [blockTree,run.1,run.2,a,b]
    simp only [result,events,List.flatMap_cons,Event.sites,List.singleton_append,
      List.append_assoc,CompressionCaller.Site.addresses,List.map_append]
    all_goals constructor <;> rfl
  | absorb s xs go ih =>
    let d := ConcreteBlocks.asSeed
      (CompressionCaller.after F (ConcreteBlocks.seedState s) (chunks xs))
    obtain ⟨a,b⟩ := ih d (pre ++ [.absorbed s xs d])
    have run := blocks_run room f (ConcreteBlocks.seedState s) (chunks xs)
      (fun z => blockTree room r (go z) (pre ++ [.absorbed s xs z]))
    dsimp only at run
    rw [blockTree,run.1,run.2,a,b]
    simp only [result,events,List.flatMap_cons,Event.sites,List.singleton_append,
      List.append_assoc,CompressionCaller.Site.addresses,List.map_append]
    all_goals constructor <;> rfl
  | post i q t ih =>
    obtain ⟨a,b⟩ := ih (pre ++ [.posted i q])
    simp only [blockTree,result,events,List.flatMap_cons,Event.sites,a,b,
      List.append_assoc,List.singleton_append,List.nil_append,and_self]

def compressed (room : 178 ≤ e+10) (src : Source) :=
  attach (CompressionRounds.compressed room (CompressionRounds.build room src))
    (fun r => blockTree room r (resume src r) [])

theorem compression_experiment (room : 178 ≤ e+10) (src : Source) (f : Table e) :
    resultOf f (compressed room src) = report room src (engine (port room f)) ∧
    requests f (compressed room src) = (addresses room src (port room f)).map (pack room) := by
  let t := CompressionRounds.build room src
  let h := engine (port room f)
  have front := CompressionRounds.compression_experiment room f t
  have tail := block_run room f (prior room src h) (suffix room src h) []
  dsimp only at tail
  have a := attach_run f (CompressionRounds.compressed room t)
    (fun r => blockTree room r (resume src r) [])
  rw [front.1,front.2] at a
  refine ⟨a.1.trans tail.1,?_⟩
  rw [addresses,sites,List.flatMap_append,List.map_append]
  exact a.2.trans (congrArg (fun l =>
    (CompressionRounds.addresses (port room f) t).map (pack room) ++ l) tail.2)

theorem primitive_experiment (room : 178 ≤ e+10) (src : Source) (F : Primitive) :
    resultOf (tableOf room F) (compressed room src) = report room src (engine F) ∧
    requests (tableOf room F) (compressed room src) = (addresses room src F).map (pack room) := by
  have eq : port room (tableOf room F) = F := funext (CompressionRounds.lookup_pack room F)
  have run := compression_experiment room src (tableOf room F)
  rw [eq] at run
  exact run

theorem concrete_agreement (room : 178 ≤ e+10) (src : Source) :
    resultOf (tableOf room CompressionCaller.fixed) (compressed room src) =
      resultOf (pin e Statement.hash) (ordinary room src) := by
  rw [(primitive_experiment ..).1,CompressionCaller.engine_fixed,(digest_fixed ..).1]

theorem concrete_rows (room : 178 ≤ e+10) (src : Source) :
    addresses room src CompressionCaller.fixed =
      ((sites room src Blake.hashes).flatMap CompressionCaller.Site.rows).map ConcreteBlocks.Entry.address := by
  rw [addresses,CompressionCaller.engine_fixed]
  generalize sites room src Blake.hashes = ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,s.fixed_addresses,ih]

/-! The unspent suffix is a function of the exit diagnosis alone.
The proof below rules out skipping a middle occurrence or performing any
of the later links after a rejected root. -/

inductive Slot where
  | root (p : Phase) | link | fresh | commit (n : Nat) | post
  deriving DecidableEq

def slot : Event → Slot
  | .answered (.work p _ _ _) _ => .root p
  | .answered (.link _) _ => .link
  | .answered (.fresh _) _ => .fresh
  | .absorbed _ xs _ => .commit xs.length
  | .posted .. => .post

def queryPlan := Slot.root .query :: (List.replicate 30 Slot.link ++ [.fresh])
def valuePlan := Slot.commit 6 :: queryPlan
def outsidePlan := Slot.root .outside :: valuePlan
def capPlan := Slot.commit 128 :: outsidePlan
def foldPlan := Slot.root .fold :: capPlan
def polyPlan := Slot.commit 18 :: foldPlan
def postPlan := Slot.post :: polyPlan
def plan := Slot.root .batch :: postPlan

def atGate : Phase → List Slot
  | .batch => plan
  | .fold => foldPlan
  | .outside => outsidePlan
  | .query => queryPlan

def atFrame : Frame → List Slot
  | .polynomial => polyPlan
  | .cap => capPlan
  | .value => valuePlan

def rest : Reason → List Slot
  | .shape => plan
  | .noPoint => postPlan
  | .lowEOF p | .highEOF p => atGate p
  | .rejected p => (atGate p).tail
  | .short f | .encoding f => atFrame f
  | .endpoint => polyPlan

def unused : Exit → List Slot
  | .earlier | .unavailable => plan
  | .stopped why _ => rest why
  | .ready _ => []

def Fit (h : Hashes) (t : Task) (xs : List Slot) : Prop :=
  (events h t).map slot ++ unused (result h t) = xs

theorem fit_more (h : Hashes) (n : Nat) (d : Seed) (k : Words → Seed → Task)
    (tail : List Slot) (ok : ∀ raw s, Fit h (k raw s) tail) :
    Fit h (more n d k) (List.replicate n Slot.link ++ tail) := by
  induction n generalizing d k with
  | zero => exact ok (List.ofFn d) d
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,more]
    exact congrArg (List.cons Slot.link)
      (ih (h.hash (List.ofFn d)) (fun xs s => k (List.ofFn d ++ xs) s)
        (fun xs s => ok (List.ofFn d ++ xs) s))

theorem fit_gate (h : Hashes) (p : Phase) (m : Mark) (k : Words → Mark → Task)
    (tail : List Slot)
    (layout : atGate p = .root p :: (List.replicate p.extra Slot.link ++ tail))
    (ok : ∀ raw s, Fit h (k raw s) tail) :
    Fit h (gate p m k) (atGate p) := by
  unfold gate
  split
  · rfl
  · rfl
  · simp only [Fit,events,result,List.map_cons,slot,List.cons_append]
    split
    · rw [layout]
      apply congrArg (List.cons (Slot.root p))
      apply fit_more
      intro raw s
      exact ok _ _
    · change Slot.root p :: (atGate p).tail = atGate p
      rw [layout]
      all_goals rfl

theorem fit_frame (h : Hashes) (f : Frame) (m : Mark)
    (check : Words → Bool) (k : Words → Mark → Task) (tail : List Slot)
    (layout : atFrame f = .commit f.size :: tail)
    (ep : ∀ xs, check xs ≠ true → f = .polynomial)
    (ok : ∀ xs s, Fit h (k xs s) tail) :
    Fit h (frame f m check k) (atFrame f) := by
  unfold frame
  dsimp only
  split
  · rename_i good
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at good
    split
    · simp only [Fit,events,result,List.map_cons,slot,List.cons_append,good.1,layout]
      exact congrArg (List.cons (Slot.commit f.size))
        (ok (m.input.tape.take f.size)
          ⟨h.chain m.seed (m.input.tape.take f.size),m.input.skip f.size,m.prior⟩)
    · rename_i bad
      have same := ep _ bad
      subst f
      rfl
  · split <;> rfl

theorem fit_update (h : Hashes) (f : Point) (a : Elem) : Fit h (update f a) capPlan := by
  unfold update
  apply fit_frame _ .cap _ (fun _ => true) _ outsidePlan rfl (by intro xs bad; exact False.elim (bad rfl))
  intro cap u
  apply fit_gate _ .outside _ _ valuePlan rfl
  intro out v
  apply fit_frame _ .value _ (fun _ => true) _ queryPlan rfl (by intro xs bad; exact False.elim (bad rfl))
  intro data s
  apply fit_gate _ .query _ _ [.fresh] rfl
  intro raw x
  rfl

theorem fit_fold (h : Hashes) (f : Point) : Fit h (fold f) postPlan := by
  unfold fold
  cases f.z with
  | nil => rfl
  | cons z zs =>
    have ok : Fit h
        (frame .polynomial f.m (fun xs => Ext.equal f.claim (DenseWhir.endpoints xs)) fun xs u =>
          gate .fold u fun raw m =>
            let a := DenseWhir.field raw
            update (advance f z zs xs a m) a) polyPlan := by
      apply fit_frame _ .polynomial _ _ _ foldPlan rfl (fun _ _ => rfl)
      intro xs u
      apply fit_gate _ .fold _ _ capPlan rfl
      intro raw m
      exact fit_update ..
    exact congrArg (List.cons Slot.post) ok

theorem fit_start (h : Hashes) (cap : Words) (n : Nat) (x : Node) :
    Fit h (start cap n x) plan := by
  unfold start
  split
  · apply fit_gate _ .batch _ _ postPlan rfl
    intro raw m
    exact fit_fold ..
  · rfl

theorem all_paths (room : 178 ≤ e+10) (src : Source) (h : Hashes) :
    Fit h (suffix room src h) plan := by
  unfold suffix resume
  split
  · split
    · rfl
    · exact fit_start ..
  · rfl

def bill (x : Exit) := plan.take (plan.length - (unused x).length)

theorem exact_slots (room : 178 ≤ e+10) (src : Source) (h : Hashes) :
    (events h (suffix room src h)).map slot = bill (result h (suffix room src h)) := by
  have eq := all_paths room src h
  unfold Fit at eq
  unfold bill
  rw [← eq,List.length_append,Nat.add_sub_cancel,List.take_left]

def plainCost : Slot → Nat
  | .root _ | .link | .fresh => 1
  | _ => 0

def rowCost : Slot → Nat
  | .commit n => max 1 ((n+15)/16)
  | .post => 0
  | _ => 1

def packetCost : Slot → Nat
  | .post => 14
  | _ => 0

def cost (price : Slot → Nat) (xs : List Slot) := (xs.map price).sum

theorem event_cost (e : Nat) (xs : List Event) :
    (xs.flatMap (Event.keys e)).length = cost plainCost (xs.map slot) ∧
    ((xs.flatMap Event.sites).map CompressionCaller.Site.size).sum = cost rowCost (xs.map slot) ∧
    (xs.flatMap Event.packet).length = cost packetCost (xs.map slot) := by
  unfold cost
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.flatMap_cons,List.map_append,List.sum_append,
      List.flatMap_cons,List.length_append,ih.1,ih.2.1,ih.2.2]
    cases a with
    | answered q d =>
      cases q <;> simp [Event.keys,Event.sites,Event.packet,Ask.words,DenseLinks.rootInput,
        slot,CompressionCaller.Site.size,ConcreteBlocks.count,plainCost,rowCost,packetCost]
    | absorbed | posted =>
      simp [Event.keys,Event.sites,Event.packet,slot,CompressionCaller.Site.size,ConcreteBlocks.count,
        plainCost,rowCost,packetCost,DenseWhir.record,Ext.toList]

theorem totals : cost plainCost plan = 35 ∧ cost rowCost plan = 46 ∧
    cost packetCost plan = 14 := by decide +kernel

/-- Gate rejections, including the rejecting invocation itself. -/
theorem rejection_bills (m : Mark) :
    let summary := fun p =>
      let xs := bill (.stopped (.rejected p) m)
      (cost plainCost xs,cost rowCost xs,cost packetCost xs)
    summary .batch = (1,1,0) ∧ summary .fold = (2,4,14) ∧
    summary .outside = (3,13,14) ∧ summary .query = (4,15,14) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def ordinaryBill (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  CompressionRounds.cost CompressionRounds.ordinaryCost
    (CompressionRounds.paid h (CompressionRounds.build room src)) +
  cost plainCost (bill (result h (suffix room src h)))

def compressionBill (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  CompressionRounds.cost CompressionRounds.compressionCost
    (CompressionRounds.paid h (CompressionRounds.build room src)) +
  cost rowCost (bill (result h (suffix room src h)))

theorem measured (room : 178 ≤ e+10) (src : Source) (h : Hashes) :
    (keys room src h).length = ordinaryBill room src h ∧
    ((sites room src h).map CompressionCaller.Site.size).sum = compressionBill room src h ∧
    (posts room src h).length =
      14 * CompressionRounds.cost CompressionRounds.postCost
        (CompressionRounds.paid h (CompressionRounds.build room src)) +
        cost packetCost (bill (result h (suffix room src h))) := by
  obtain ⟨a,b,c⟩ := event_cost e (events h (suffix room src h))
  rw [keys,List.length_append,CompressionRounds.paid_keys,a,sites,List.map_append,List.sum_append,
    CompressionRounds.paid_rows,b,posts,List.length_append,CompressionRounds.paid_posts,c,
    exact_slots]
  exact ⟨rfl,rfl,rfl⟩

theorem charged (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    (requests f (ordinary room src)).length =
      ordinaryBill room src (CompressionCaller.ideal f) ∧
    (requests g (compressed room src)).length =
      compressionBill room src (engine (port room g)) := by
  rw [(digest_experiment room src f).2,(compression_experiment room src g).2,
    List.length_map,addresses,CompressionCaller.count_sites]
  exact ⟨(measured ..).1,(measured ..).2.1⟩

theorem limit (price : Slot → Nat) (x : Exit) : cost price (bill x) ≤ cost price plan := by
  unfold bill cost
  generalize plan.length - (unused x).length = n
  have eq : ((plan.take n).map price).sum + ((plan.drop n).map price).sum =
      (plan.map price).sum := by
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  exact le_trans (Nat.le_add_right _ _) eq.le

theorem bounds (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    (requests f (ordinary room src)).length ≤ 61 ∧
    (requests g (compressed room src)).length ≤ 837 ∧
    ∀ h, (posts room src h).length ≤ 4802 := by
  rw [(charged room src f g).1,(charged room src f g).2]
  have front (h : Hashes) := CompressionRounds.all_paths room h src
  let a := CompressionCaller.ideal f
  let b := engine (port room g)
  unfold ordinaryBill compressionBill
  refine ⟨Nat.add_le_add
    ((CompressionRounds.cost_le (front a) _).trans CompressionRounds.totals.1.le)
    ((limit plainCost (result a (suffix room src a))).trans totals.1.le),Nat.add_le_add
    ((CompressionRounds.cost_le (front b) _).trans CompressionRounds.totals.2.1.le)
    ((limit rowCost (result b (suffix room src b))).trans totals.2.1.le),?_⟩
  intro h
  rw [(measured room src h).2.2]
  exact Nat.add_le_add (Nat.mul_le_mul_left 14
    ((CompressionRounds.cost_le (front h) _).trans CompressionRounds.totals.2.2.le))
    ((limit packetCost (result h (suffix room src h))).trans totals.2.2.le)

theorem completed {room : 178 ≤ e+10} {src : Source} {h : Hashes} {a : Opening}
    (ok : result h (suffix room src h) = .ready a) :
    (keys room src h).length = 61 ∧
    ((sites room src h).map CompressionCaller.Site.size).sum = 837 ∧
    (posts room src h).length = 4802 := by
  have hit : ∃ x, (prior room src h).out = .complete x := by
    by_contra miss
    have no := (previous_exit (room := room) (src := src) (h := h)
      (fun x eq => miss ⟨x,eq⟩)).1
    rw [ok] at no
    contradiction
  obtain ⟨x,done⟩ := hit
  change CompressionRounds.result h (CompressionRounds.build room src) = .complete x at done
  obtain ⟨l,r,p⟩ := measured room src h
  have full := (CompressionRounds.all_paths room h src).full done
  have whole : bill (.ready a) = plan := by simp [bill,unused]
  rw [l,r,p,ordinaryBill,compressionBill,full,ok,whole,CompressionRounds.totals.1,
    CompressionRounds.totals.2.1,CompressionRounds.totals.2.2,totals.1,totals.2.1,totals.2.2]
  exact ⟨rfl,rfl,rfl⟩

/-! Local step semantics. Trace relates the actual continuation and the
ordered observations. The caller receives no reference log. -/

def Trace (h : Hashes) (t : Task) (xs : List Event) (u : Task) : Prop :=
  result h t = result h u ∧ events h t = xs ++ events h u

theorem Trace.trans {h : Hashes} {t u v : Task} {xs ys : List Event}
    (a : Trace h t xs u) (b : Trace h u ys v) : Trace h t (xs ++ ys) v := by
  exact ⟨a.1.trans b.1,by rw [a.2,b.2,List.append_assoc]⟩

def links (h : Hashes) : Nat → Seed → List Event
  | 0,_ => []
  | n+1,d =>
    let b := h.hash (List.ofFn d)
    .answered (.link d) b :: links h n b

theorem more_run (h : Hashes) (n : Nat) (d : Seed) (k : Words → Seed → Task) :
    let z := Gkr.draw h d (n+1)
    Trace h (more n d k) (links h n d) (k z.1 z.2) := by
  dsimp only
  induction n generalizing d k with
  | zero =>
    simp only [Gkr.draw,↓reduceIte,List.append_nil]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have t := ih (h.hash (List.ofFn d)) (fun xs s => k (List.ofFn d ++ xs) s)
    rw [Gkr.draw]
    simp only [Nat.succ_ne_zero,↓reduceIte]
    exact ⟨t.1,congrArg (List.cons (Event.answered (.link d) (h.hash (List.ofFn d)))) t.2⟩

def root (h : Hashes) (s : Seed) (l r : Word) := h.hash (DenseLinks.rootInput s l r)

def paidDraw (h : Hashes) (p : Phase) (s : Seed) (l r : Word) :=
  Gkr.draw h (root h s l r) (p.extra+1)

def gateLog (h : Hashes) (p : Phase) (s : Seed) (l r : Word) :=
  let d := root h s l r
  Event.answered (.work p s l r) d :: links h p.extra d

theorem gate_pass (h : Hashes) (p : Phase) (m : Mark) (k : Words → Mark → Task)
    {l r : Word} {tail : Words} (tape : m.input.tape = l :: r :: tail)
    (pass : HashRead.passes (root h m.seed l r 0) p.bits = true) :
    let z := paidDraw h p m.seed l r
    Trace h (gate p m k) (gateLog h p m.seed l r)
      (k z.1 ⟨z.2,m.input.skip 2,m.prior+1+(p.extra+1)⟩) := by
  have t := more_run h p.extra (root h m.seed l r)
    (fun xs d => k xs ⟨d,m.input.skip 2,m.prior+1+(p.extra+1)⟩)
  dsimp only at t ⊢
  have yes : HashRead.passes (h.hash (Ask.words (.work p m.seed l r)) 0) p.bits = true := pass
  simp only [gate,tape,Trace,result,events,yes,↓reduceIte]
  exact ⟨t.1,congrArg (List.cons (Event.answered (.work p m.seed l r) (root h m.seed l r))) t.2⟩

theorem gate_reject (h : Hashes) (p : Phase) (m : Mark) (k : Words → Mark → Task)
    {l r : Word} {tail : Words} (tape : m.input.tape = l :: r :: tail)
    (miss : HashRead.passes (root h m.seed l r 0) p.bits = false) :
    result h (gate p m k) = .stopped (.rejected p) (m.skip 2) ∧
    events h (gate p m k) = [.answered (.work p m.seed l r) (root h m.seed l r)] := by
  have no : HashRead.passes (h.hash (Ask.words (.work p m.seed l r)) 0) p.bits = false := miss
  simp only [gate,tape,result,events,no,Bool.false_eq_true,↓reduceIte]
  exact ⟨trivial,rfl⟩

theorem nonce_eof (h : Hashes) (p : Phase) (m : Mark) (k : Words → Mark → Task) :
    (m.input.tape = [] →
      result h (gate p m k) = .stopped (.lowEOF p) m ∧ events h (gate p m k) = []) ∧
    ∀ l, m.input.tape = [l] →
      result h (gate p m k) = .stopped (.highEOF p) (m.skip 1) ∧ events h (gate p m k) = [] := by
  constructor
  · intro eq
    rw [gate,eq]
    exact ⟨rfl,rfl⟩
  · intro l eq
    rw [gate,eq]
    exact ⟨rfl,rfl⟩

theorem frame_bad (h : Hashes) (f : Frame) (m : Mark) (check : Words → Bool)
    (k : Words → Mark → Task) (bad : valid f (m.input.tape.take f.size) = false) :
    let xs := m.input.tape.take f.size
    result h (frame f m check k) =
      .stopped (if xs.length < f.size then .short f else .encoding f) (m.skip xs.length) ∧
    events h (frame f m check k) = [] := by
  simp only [frame,bad,Bool.false_eq_true,↓reduceIte,result,events,and_self]

theorem endpoint_stop (h : Hashes) (f : Point) {z : Elem} {zs : List Elem}
    (shape : f.z = z :: zs)
    (good : valid .polynomial (f.m.input.tape.take 18) = true)
    (bad : Ext.equal f.claim (DenseWhir.endpoints (f.m.input.tape.take 18)) = false) :
    result h (fold f) = .stopped .endpoint (f.m.skip 18) ∧
    events h (fold f) = [.posted f.m.input.pos f.claim] := by
  simp only [fold,shape,frame,Frame.size,good,bad,Bool.false_eq_true,↓reduceIte,result,events,and_self]

/-! Sampler semantics for arbitrary answers. The six-limb points at paid
gates omit word zero. The correction instead uses the first six words of
a separate hash of the last query block. -/

open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact
open NativeSampler.DrawLayout.Paired (tableHash)

theorem samples (d : Seed) :
    Host.Tower.decode (DenseWhir.field (List.ofFn d)) =
      Native.point (NativeSampler.words (DenseBatch.rawLane d)) ∧
    Host.Tower.decode (delta d) =
      Native.point (NativeSampler.words (Gkr.Local.firstSix d)) :=
  ⟨DenseBatch.projected d,Gkr.Local.decode_draw d⟩

theorem single (h : Hashes) (s : Seed) (l r : Word) (p : Phase) (one : p.extra = 0) :
    paidDraw h p s l r = (List.ofFn (root h s l r),root h s l r) := by
  simp only [paidDraw,one,Gkr.draw,↓reduceIte,List.append_nil]

/-- Each primitive work or link request uses the existing short-message
address, independently of how much room the long initial message needed. -/
theorem short_address (F : Primitive) (q : Ask) :
    (CompressionCaller.Site.ordinary q.words).addresses F = [addr (q.key 0)] ∧
    (engine F).hash q.words = ConcreteBlocks.asSeed (ConcreteBlocks.restore (F (addr (q.key 0)))) := by
  have run := CompressionCaller.work_stream F (q.key 0)
  rw [q.address] at run
  exact run

def stepSeed (h : Hashes) (s : Seed) : Nat → Seed
  | 0 => s
  | i+1 => stepSeed h (h.hash (List.ofFn s)) i

theorem step_succ (h : Hashes) (s : Seed) (i : Nat) :
    stepSeed h s (i+1) = h.hash (List.ofFn (stepSeed h s i)) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [stepSeed]
    exact ih _

theorem last_block (h : Hashes) (d : Seed) (n : Nat) :
    (Gkr.draw h d (n+1)).2 = stepSeed h d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [Gkr.draw]
    simp only [Nat.succ_ne_zero,↓reduceIte]
    exact ih _

theorem draw_at (h : Hashes) (s : Seed) (n i : Nat) (j : Fin 8) (lt : i < n) :
    (Gkr.draw h s n).1[8*i+j.val]? = some (stepSeed h s i j) := by
  induction i generalizing s n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Gkr.draw]
      dsimp only
      rw [List.getElem?_append_left (by rw [List.length_ofFn]; omega)]
      simp only [Nat.mul_zero,Nat.zero_add,List.getElem?_ofFn,j.isLt,dite_eq_left,stepSeed]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : n ≠ 0 := by omega
      rw [Gkr.draw]
      simp only [hn,↓reduceIte]
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
        show 8*(i+1)+j.val-8 = 8*i+j.val by omega,stepSeed]
      exact ih _ n (by omega)

theorem table_path (f : Table e) (s : Seed) (l r : Word) (i : Nat) :
    let h := CompressionCaller.ideal f
    (stepSeed h (root h s l r) i).get =
      DenseLinks.block (DenseDomain.oracle f) (DenseLinks.rootInput s l r) i := by
  dsimp only
  induction i with
  | zero => exact DenseCascade.lanes _ _
  | succ i ih =>
    rw [step_succ]
    exact (DenseCascade.lanes (DenseDomain.oracle f)
      (List.ofFn (stepSeed (CompressionCaller.ideal f)
        (root (CompressionCaller.ideal f) s l r) i))).trans
      (congrArg (fun b : Fin 8 → Word => DenseDomain.oracle f (List.ofFn b)) ih)

theorem sampler_word (f : Table e) (p : Phase) (s : Seed) (l r : Word)
    (i : Nat) (j : Fin 8) (lt : i < p.extra+1) :
    (paidDraw (CompressionCaller.ideal f) p s l r).1[8*i+j.val]? =
      some (Statement.asWord (NativeSampler.DrawLayout.stream (tableHash f)
        (Statement.digest s) (Statement.nonce l r) i j)) := by
  rw [paidDraw,draw_at _ _ _ _ _ lt]
  have same := (table_path f s l r i).trans (DenseLinks.on_table f s l r i)
  exact congrArg some (congrFun same j)

theorem query_correction (f : Table e) (s : Seed) (l r : Word) :
    let h := CompressionCaller.ideal f
    let x := paidDraw h .query s l r
    (Ask.fresh x.2).words =
      DenseLinks.path (DenseDomain.oracle f) (DenseLinks.rootInput s l r) 31 ∧
    (h.hash (Ask.fresh x.2).words).get =
      DenseLinks.block (DenseDomain.oracle f) (DenseLinks.rootInput s l r) 31 := by
  dsimp only
  have key := congrArg List.ofFn (table_path f s l r 30)
  unfold paidDraw
  rw [last_block]
  refine ⟨key,?_⟩
  exact (DenseCascade.lanes (DenseDomain.oracle f) _).trans
    (congrArg (DenseDomain.oracle f) key)

theorem link_occurrence (h : Hashes) (s : Seed) (n i : Nat) (lt : i < n) :
    (links h n s)[i]? = some (.answered (.link (stepSeed h s i)) (stepSeed h s (i+1))) := by
  induction i generalizing s n with
  | zero =>
    cases n with
    | zero => omega
    | succ => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [links,List.getElem?_cons_succ]
      exact ih _ _ (by omega)

theorem occurrences (a : Opening) :
    (a.order.map DenseWhir.Query.input).Perm (List.range 328) ∧ a.order.length = 328 := by
  have perm : (a.order.map DenseWhir.Query.input).Perm (List.range 328) :=
    DenseWhir.order_preserved base a.raw
  have len := perm.length_eq
  rw [List.length_map,List.length_range] at len
  exact ⟨perm,len⟩

/-! Refinement of the actual received reader. It is useful to prove
the correspondence one operation at a time. In particular the journal
checks in the reader never become inputs to the program. -/

def observed (p : Phase) (s : DenseWhir.State) : List Event :=
  match s.c.tape with
  | l::r::_ => gateLog Blake.hashes p s.seed l r
  | _ => []

theorem gate_seen (p : Phase) {s t : DenseWhir.State} {raw : Words}
    (ok : DenseWhir.gate s p.bits (p.extra+1) = some (raw,t)) (k : Words → Mark → Task) :
    Trace Blake.hashes (gate p (mark s) k) (observed p s) (k raw (mark t)) := by
  simp only [DenseWhir.gate] at ok
  split at ok
  · rename_i l r tail tape
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,work,_,_,last⟩ := ok
    split at work
    · rename_i pass
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
      rw [observed,tape]
      exact gate_pass Blake.hashes p (mark s) k (l := l) (r := r) (tail := tail) tape pass
    · contradiction
  · contradiction

theorem frame_seen (f : Frame) {s t : DenseWhir.State} {xs : Words}
    (ok : DenseWhir.commit s f.size f.reduced = some (xs,t))
    (check : Words → Bool) (yes : check xs = true) (k : Words → Mark → Task) :
    Trace Blake.hashes (frame f (mark s) check k) [.absorbed s.seed xs t.seed] (k xs (mark t)) := by
  obtain ⟨slice,len,canon,seed,tape,pos,clock,_⟩ := DenseWhir.commit_words ok
  have good : valid f xs = true := by
    unfold valid
    cases eq : f.reduced with
    | false => simp [len]
    | true => simp [len,canon eq]
  have same : mark t = ⟨Blake.hashes.chain s.seed xs,(bare s.c).skip f.size,s.c.prior⟩ := by
    simp only [mark,bare,CompressionRounds.Slice.skip,seed,tape,pos,clock]
  have data : (mark s).input.tape.take f.size = xs := slice.symm
  simp only [frame,data,good,yes,↓reduceIte,same,seed]
  exact ⟨rfl,rfl⟩

def opening (g : DenseWhir.Fold) (a : Elem) (p : DenseBaseError.Receipt) : Opening :=
  ⟨point g,a,p.cap,p.outside,p.data,p.raw,p.d,mark p.y⟩

theorem correction_seen (f : Point) (a : Elem) (cap out data raw : Words)
    {x y : DenseWhir.State} {d : Elem} (ok : DenseWhir.fresh x = some (d,y)) :
    Trace Blake.hashes (correction f a cap out data raw (mark x))
      [.answered (.fresh x.seed) y.seed]
      (.halt (.ready ⟨f,a,cap,out,data,raw,d,mark y⟩)) := by
  simp only [DenseWhir.fresh,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,last⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  exact ⟨rfl,rfl⟩

def updateLog (g : DenseWhir.Fold) (p : DenseBaseError.Receipt) :=
  [Event.absorbed g.s.seed p.cap p.u.seed] ++
    (observed .outside p.u ++ ([Event.absorbed p.v.seed p.data p.s.seed] ++
      (observed .query p.s ++ [.answered (.fresh p.x.seed) p.y.seed])))

theorem update_seen {g z : DenseWhir.Fold} {a : Elem} {p : DenseBaseError.Receipt}
    (ok : DenseBaseError.Recorded g z a p) :
    Trace Blake.hashes (update (point g) a) (updateLog g p) (.halt (.ready (opening g a p))) := by
  have one := frame_seen .cap ok.header (fun _ => true) rfl (fun cap u =>
    gate .outside u fun out v =>
    frame .value v (fun _ => true) fun data t =>
    gate .query t (correction (point g) a cap out data))
  have two := gate_seen .outside ok.outside (fun out v =>
    frame .value v (fun _ => true) fun data t =>
    gate .query t (correction (point g) a p.cap out data))
  have three := frame_seen .value ok.value (fun _ => true) rfl (fun data t =>
    gate .query t (correction (point g) a p.cap p.outside data))
  have four := gate_seen .query ok.query (correction (point g) a p.cap p.outside p.data)
  have five := correction_seen (point g) a p.cap p.outside p.data p.raw ok.fresh
  exact one.trans (two.trans (three.trans (four.trans five)))

/-- A successful reader check supplies the pre-commit endpoint guard.
On failure the caller uses the earlier host guard (endpoint_stop). -/
theorem fold_seen {f g : DenseWhir.Fold} {a : Elem}
    (step : DenseWhir.foldOne 7 (f,[]) = some (g,[a])) :
    ∃ xs mid,
      DenseWhir.commit f.s 18 true = some (xs,mid) ∧
      f.s.c.calls.take 14 = DenseWhir.record f.s.c.pos f.claim ∧
      g.s.c.calls = f.s.c.calls.drop 14 ∧
      Trace Blake.hashes (fold (point f))
        (.posted f.s.c.pos f.claim :: .absorbed f.s.seed xs mid.seed :: observed .fold mid)
        (update (point g) a) := by
  unfold DenseWhir.foldOne at step
  cases shape : f.z with
  | nil => simp only [shape] at step; contradiction
  | cons z zs =>
    simp only [shape,DenseWhir.quadratic,guard,Bind.bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨⟨t,q,b⟩,⟨_,head,⟨xs,mid⟩,com,_,ep,⟨raw,dest⟩,read,rfl,rfl,rfl⟩,
      rfl,alphas⟩ := step
    split at head <;> try contradiction
    rename_i req
    split at ep <;> try contradiction
    rename_i good
    simp only [Bool.and_eq_true,beq_iff_eq] at req
    have same : DenseWhir.field raw = a := (List.cons.inj alphas).1
    subst a
    refine ⟨xs,mid,com,req.2,rfl,?_⟩
    have one := frame_seen .polynomial com
      (fun ws => Ext.equal f.claim (DenseWhir.endpoints ws)) good
      (fun ws u => gate .fold u fun ys m =>
        update (advance (point f) z zs ws (DenseWhir.field ys) m) (DenseWhir.field ys))
    have two := gate_seen .fold read (fun ys m =>
      update (advance (point f) z zs xs (DenseWhir.field ys) m) (DenseWhir.field ys))
    have both := one.trans two
    have pos : (point f).z = z::zs := shape
    rw [fold,pos]
    exact ⟨both.1,congrArg (List.cons (Event.posted f.s.c.pos f.claim)) both.2⟩

theorem batch_seen {v : View} {ext : Words} {l r : Word} {g : DenseGkr.State}
    {f : DenseWhir.Fold} {d : Seed} (ok : DenseBatch.Batch v ext l r g f d) :
    Trace Blake.hashes (start v.init 50 (CompressionRounds.erase g))
      (observed .batch (DenseBatch.before v ext l r g)) (fold (point f)) := by
  have shape : (CompressionRounds.erase g).input.pos = 9294 := ok.pos
  have len : (CompressionRounds.erase g).layer.claims.length = 34 := ok.length
  have dim : (CompressionRounds.erase g).layer.point.length = 24 := ok.dimension
  have same : batch v.init g.layer (List.ofFn d) (mark f.s) = point f := by
    obtain ⟨scale,entries,cap⟩ := ok.init
    simp only [batch,point,ok.claim,ok.point,scale,entries,cap,ok.weights,DenseBatch.gamma]
  have first : Trace Blake.hashes
      (gate .batch (mark (DenseBatch.before v ext l r g))
        (fun raw m => fold (batch v.init g.layer raw m)))
      (observed .batch (DenseBatch.before v ext l r g))
      (fold (batch v.init g.layer (List.ofFn d) (mark f.s))) :=
    gate_seen .batch ok.read (fun raw m => fold (batch v.init g.layer raw m))
  rw [same] at first
  have clock : mark (DenseBatch.before v ext l r g) = ⟨g.layer.seed,bare g.rest,50⟩ := by
    simp only [mark,DenseBatch.before,ok.prior]
  rw [clock] at first
  simp only [start,shape,len,dim,beq_self_eq_true,Bool.and_self,↓reduceIte]
  exact first

def received (s : Session) := opening s.next (DenseBatch.gamma s.foldSeed) s.opening

def journal (v : View) (ext : Words) (s : Session) (xs : Words) (mid : DenseWhir.State) :=
  observed .batch (DenseBatch.before v ext s.lo s.hi s.gkr) ++
    ((Event.posted s.f.s.c.pos s.f.claim :: .absorbed s.f.s.seed xs mid.seed :: observed .fold mid)
      ++ updateLog s.next s.opening)

variable {d : Data} {v : View} {u : DenseWhir.Fold} {s : Session}

abbrev SessionOK (d : Data) (v : View) (u : DenseWhir.Fold) (s : Session) :=
  Verified v d.challenges (ActionReadback.reference d) d.proof d.requests d.reads d.actions u s

theorem front_seen (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    (prior room (CompressionRounds.source d) Blake.hashes).out =
      .complete (CompressionRounds.erase s.gkr) ∧
    suffix room (CompressionRounds.source d) Blake.hashes =
      start v.init 50 (CompressionRounds.erase s.gkr) := by
  have ref : CompressionRounds.reference d = some s.gkr := by
    simp only [CompressionRounds.reference,owner,Bind.bind,Option.bind_some]
    exact ok.front
  have done : (prior room (CompressionRounds.source d) Blake.hashes).out =
      .complete (CompressionRounds.erase s.gkr) := (CompressionRounds.registered room ref).1
  have dec : App.decode (CompressionRounds.source d).owner = some v := owner
  refine ⟨done,?_⟩
  rw [suffix,resume,done]
  simp only [dec,read_clock done]

theorem registered (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    let t := suffix room (CompressionRounds.source d) Blake.hashes
    result Blake.hashes t = .ready (received s) ∧
    ∃ xs mid, DenseWhir.commit s.f.s 18 true = some (xs,mid) ∧
      events Blake.hashes t = journal v d.challenges s xs mid := by
  dsimp only
  obtain ⟨xs,mid,com,_,_,one⟩ := fold_seen ok.fold
  have full := (batch_seen ok.batch).trans (one.trans (update_seen ok.receipt))
  rw [(front_seen room owner ok).2]
  refine ⟨full.1,xs,mid,com,?_⟩
  rw [full.2,events,List.append_nil]
  all_goals rfl

/-- A rejected polynomial needs only the verified front and batch.
It need not belong to any successful session. -/
theorem rejected_first (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    {g : DenseGkr.State} {l r : Word} {f : DenseWhir.Fold}
    (go : DenseWhir.front v d.challenges (ActionReadback.reference d)
      d.proof d.requests d.reads d.actions = some g)
    (low : d.proof[136]? = some l) (high : d.proof[137]? = some r)
    (entry : DenseWhir.begin? v d.challenges l r g = some f)
    (req : CompressionStops.request f.s f.claim = true)
    (full : DenseGkr.fields (f.s.c.tape.take 18) 18 = true)
    (bad : Ext.equal f.claim (DenseWhir.endpoints (f.s.c.tape.take 18)) = false) :
    let t := suffix room (CompressionRounds.source d) Blake.hashes
    let stop := CompressionStops.endpointHalt 0 0 f.s
    result Blake.hashes t = .stopped .endpoint ((mark f.s).skip 18) ∧
    events Blake.hashes t = observed .batch (DenseBatch.before v d.challenges l r g) ++
      [.posted f.s.c.pos f.claim] ∧
    CompressionStops.execute d v = some
      ⟨CompressionStops.headMoves v d.challenges d.proof l r g,.error stop⟩ ∧
    stop.state.c.pos = 9314 ∧ stop.state.c.calls = d.requests.drop 4802 ∧ stop.rows = [] := by
  dsimp only
  have ref : CompressionRounds.reference d = some g := by
    simp only [CompressionRounds.reference,owner,Bind.bind,Option.bind_some]
    exact go
  have done : (prior room (CompressionRounds.source d) Blake.hashes).out =
      .complete (CompressionRounds.erase g) := (CompressionRounds.registered room ref).1
  have dec : App.decode (CompressionRounds.source d).owner = some v := owner
  obtain ⟨_,init⟩ := DenseBatch.actual entry
  have len : f.z.length = 24 := by rw [init.point,init.dimension]
  obtain ⟨z,zs,shape⟩ : ∃ z zs, f.z = z::zs := by
    cases eq : f.z with
    | nil => rw [eq] at len; contradiction
    | cons => exact ⟨_,_,rfl⟩
  have head := batch_seen init
  have stop := endpoint_stop Blake.hashes (point f) (z := z) (zs := zs) shape full bad
  obtain ⟨read,pos,_,_,calls,_,_,rows⟩ :=
    CompressionStops.first_rejection go low high entry req full bad
  rw [suffix,resume,done]
  simp only [dec,read_clock done]
  exact ⟨head.1.trans stop.1,head.2.trans (congrArg
    (fun es => observed .batch (DenseBatch.before v d.challenges l r g) ++ es) stop.2),
    read,pos,calls,rows⟩

/-! The actual journal offsets are obtained by joining reader steps up
to the fresh draw. The post-opening state is not used to infer them. -/

def layout : List ConcreteActions.Slot :=
  ConcreteActions.headPlan ++ ([.work 11 1] ++ (ConcreteActions.quad 7 ++
    ConcreteActions.more base))

theorem through_fresh (ok : SessionOK d v u s) :
    ConcreteActions.Track (ConcreteActions.entry v d.challenges d.proof d.requests d.reads d.actions)
      layout s.opening.y := by
  obtain ⟨_,_,_,_,_,init,_⟩ := DenseGates.start (DenseReceived.replay ok)
  have head := ConcreteActions.front init
  rw [Option.some.inj (init.lo.symm.trans ok.low),Option.some.inj (init.hi.symm.trans ok.high),
    Option.some.inj (init.front.symm.trans ok.front)] at head
  have step : ([0] : List Nat).foldlM (fun t _ => DenseWhir.foldOne 7 t) (s.f,[]) =
      some (s.next,[DenseBatch.gamma s.foldSeed]) := by
    rw [List.foldlM_cons]
    exact congrArg (fun z : Option (DenseWhir.Fold × List Elem) =>
      z.bind (fun w => some w)) ok.fold
  have q : ConcreteActions.Track s.f.s (ConcreteActions.quad 7) s.next.s :=
    ConcreteActions.folds (steps := [0]) (bits := 7) step
  have last : ConcreteActions.Track s.next.s (ConcreteActions.more base) s.opening.y :=
    ConcreteActions.join (ConcreteActions.commitment ok.receipt.header)
      (ConcreteActions.join (ConcreteActions.work ok.receipt.outside)
        (ConcreteActions.join (ConcreteActions.commitment ok.receipt.value)
          (ConcreteActions.join (ConcreteActions.work ok.receipt.query)
            (ConcreteActions.fresh ok.receipt.fresh))))
  exact ConcreteActions.join head (ConcreteActions.join (ConcreteActions.work ok.batch.read)
    (ConcreteActions.join q last))

theorem layout_size :
    (layout.map ConcreteActions.Slot.readSize).sum = 1024 ∧
    ((layout.flatMap ConcreteActions.Slot.marks).map (fun m => 11+m.2)).sum = 17148 ∧
    (layout.flatMap ConcreteActions.Slot.marks).length = 712 ∧
    (layout.flatMap ConcreteActions.Slot.jobs) = [0,11,7,11,21] := by
  decide +kernel

theorem transcript_cursor (ok : SessionOK d v u s) :
    s.opening.y.c.actions = d.actions.drop 17148 ∧
    s.opening.y.c.reads = d.reads.drop 1024 ∧
    s.opening.y.history.reverse.map DenseWhir.Work.bits = [0,11,7,11,21] := by
  obtain ⟨es,shape,path⟩ := through_fresh ok
  have a : (ConcreteActions.wire (ConcreteActions.stamp Blake.hashes 0 es)).length = 17148 := by
    rw [(ConcreteActions.lengths _).1,ConcreteActions.stamp_marks,shape,layout_size.2.1]
  have b : (es.flatMap (ConcreteActions.Event.read Blake.hashes)).length = 1024 := by
    rw [ConcreteActions.read_size,shape,layout_size.1]
  have ha : d.actions = ConcreteActions.wire (ConcreteActions.stamp Blake.hashes 0 es) ++
      s.opening.y.c.actions := path.actions
  have hb : d.reads = es.flatMap (ConcreteActions.Event.read Blake.hashes) ++
      s.opening.y.c.reads := path.reads
  have hc : s.opening.y.history.reverse = es.flatMap ConcreteActions.Event.jobs := path.history
  exact ⟨by rw [ha,List.drop_left' a],by rw [hb,List.drop_left' b],
    by rw [hc,ConcreteActions.job_bits,shape,layout_size.2.2.2]⟩

theorem commit_calls {a b : DenseWhir.State} {n : Nat} {red : Bool} {xs : Words}
    (ok : DenseWhir.commit a n red = some (xs,b)) : b.c.calls = a.c.calls := by
  simp only [DenseWhir.commit,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,mid,read,last⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  exact (DenseGkr.absorb_width read).2.2.1

theorem fresh_calls {a b : DenseWhir.State} {x : Elem}
    (ok : DenseWhir.fresh a = some (x,b)) : b.c.calls = a.c.calls := by
  simp only [DenseWhir.fresh,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,last⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  rfl

theorem link_packets (h : Hashes) (n : Nat) (x : Seed) :
    (links h n x).flatMap Event.packet = [] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [links,List.flatMap_cons,Event.packet,List.nil_append,ih]

theorem observed_packets (p : Phase) (a : DenseWhir.State) :
    (observed p a).flatMap Event.packet = [] := by
  unfold observed
  split
  · simp only [gateLog,List.flatMap_cons,Event.packet,List.nil_append,link_packets]
  · rfl

theorem request_cursor (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    d.requests = posts room (CompressionRounds.source d) Blake.hashes ++ s.opening.y.c.calls ∧
    s.opening.y.c.calls = d.requests.drop 4802 := by
  have ref : CompressionRounds.reference d = some s.gkr := by
    simp only [CompressionRounds.reference,owner,Bind.bind,Option.bind_some]
    exact ok.front
  obtain ⟨_,posted,_,_,cut⟩ := CompressionRounds.registered room ref
  obtain ⟨_,xs,mid,_,log⟩ := registered room owner ok
  obtain ⟨_,_,_,req,moved,_⟩ := fold_seen ok.fold
  have enter : s.f.s.c.calls = s.gkr.rest.calls := CompressionStops.gate_calls ok.batch.read
  have last : s.opening.y.c.calls = s.f.s.c.calls.drop 14 := by
    rw [fresh_calls ok.receipt.fresh,CompressionStops.gate_calls ok.receipt.query,
      commit_calls ok.receipt.value,CompressionStops.gate_calls ok.receipt.outside,
      commit_calls ok.receipt.header,moved]
  constructor
  · unfold posts
    rw [log]
    simp only [journal,updateLog,List.flatMap_append,observed_packets,List.flatMap_cons,
      List.flatMap_nil,Event.packet,List.nil_append,List.append_nil]
    rw [last,← req,List.append_assoc,List.take_append_drop,enter]
    exact posted
  · rw [last,enter,cut,List.drop_drop]

theorem next_cursor (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    9454 ≤ d.proof.length ∧
    s.opening.y.c = ⟨9454,d.proof.drop 9454,d.requests.drop 4802,89,
      d.reads.drop 1024,d.actions.drop 17148⟩ ∧
    s.opening.y.history.length = 5 ∧
    (received s).next = ⟨s.opening.y.seed,⟨9454,d.proof.drop 9454⟩,89⟩ := by
  obtain ⟨len,tape,_⟩ := DensePrefixQuery.checked ok
  obtain ⟨hist,pos,clock⟩ := DenseFrameIndex.after ok
  obtain ⟨tail,cursor⟩ := DenseWireShift.cursor ok.receipt.fresh
  obtain ⟨act,rd,_⟩ := transcript_cursor ok
  have calls := (request_cursor room owner ok).2
  have pr := ok.receipt.draw.next.2.2.1
  have jobs := ok.receipt.draw.next.2.2.2
  have split : s.opening.y.c = DenseGkr.Cursor.mk s.opening.y.c.pos s.opening.y.c.tape
      s.opening.y.c.calls s.opening.y.c.prior s.opening.y.c.reads s.opening.y.c.actions := rfl
  rw [cursor,pos,tail,tape,pr,clock,act,rd,calls] at split
  refine ⟨len,split,by rw [jobs,hist],?_⟩
  change mark s.opening.y = _
  rw [mark,split]
  all_goals rfl

theorem handoff (ok : SessionOK d v u s) :
    let a := received s
    DenseWhir.opens a.context a.order (a.start s.opening.y.c) = some s.opening.last ∧
    (s.opening.hits.map fun x => x.q.input).Perm (List.range 328) ∧
    s.opening.hits.length = 328 ∧
    s.post.s.c.pos = 9454 + (DenseWireShift.cut base s.opening).length ∧
    s.post.s.c.prior = 89 ∧
    DenseWhir.schedule.tail.foldlM DenseWhir.round s.post = some u ∧
    ∀ jobs, DenseFirstRound.compared s v jobs := by
  obtain ⟨order,count,_⟩ := DenseBaseError.order ok.receipt
  have post := (DenseNextCommit.clock ok).1
  exact ⟨ok.receipt.read,order,count,post.2.1,post.2.2,ok.tail,DenseFirstRound.compare ok⟩

/-- The same observed replay identifies the outputs of BOTH concrete
specializations. The opening history is obtained from the same session. -/
theorem from_replay (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (replay : DenseWhir.replay v d.challenges (ActionReadback.reference d)
      d.proof d.requests d.reads d.actions = some u) :
    let src := CompressionRounds.source d
    let f := pin e Statement.hash
    let g := tableOf room CompressionCaller.fixed
    ∃ w, SessionOK d v u w ∧
      (resultOf f (ordinary room src)).out = .ready (received w) ∧
      (resultOf g (compressed room src)).out = .ready (received w) ∧
      (requests f (ordinary room src)).length = 61 ∧
      (requests g (compressed room src)).length = 837 ∧
      d.requests.take 4802 = posts room src Blake.hashes ∧
      (received w).next.input = ⟨9454,d.proof.drop 9454⟩ ∧
      DenseWhir.opens (received w).context (received w).order
        ((received w).start w.opening.y.c) = some w.opening.last := by
  dsimp only
  obtain ⟨w,hw⟩ := DenseReceived.extract replay
  have ok : SessionOK d v u w := hw
  have done : result Blake.hashes (suffix room (CompressionRounds.source d) Blake.hashes) =
      .ready (received w) := (registered room owner ok).1
  obtain ⟨a,b,c⟩ := completed done
  have next := (next_cursor room owner ok).2.2.2
  rw [concrete_agreement,(digest_fixed ..).1,(digest_fixed ..).2,
    (primitive_experiment room _ CompressionCaller.fixed).2,List.length_map,
    addresses,CompressionCaller.count_sites,CompressionCaller.engine_fixed]
  exact ⟨w,ok,done,done,a,b,by rw [(request_cursor room owner ok).1,List.take_left' c],
    by rw [next],(handoff ok).1⟩

/-! Causality, exact exhaustion and repeats on the entire experiment.
A prefix can cross the GKR/WHIR boundary. Neither table is reset there. -/

open CompressionRounds (inspect inspect_next inspect_final cut cut_full cut_zero cut_repeat)

theorem ordinary_next (room : 178 ≤ e+10) (src : Source) (f : Table e) (i : Nat) :
    let h := CompressionCaller.ideal f
    inspect (ordinary room src) (((keys room src h).take i).map f) =
      match (keys room src h)[i]? with
      | none => .stopped (report room src h)
      | some k => .ask k := by
  have a := inspect_next f (ordinary room src) i
  rw [(digest_experiment room src f).1,(digest_experiment room src f).2] at a
  exact a

theorem block_next (room : 178 ≤ e+10) (src : Source) (F : Primitive) (i : Nat) :
    inspect (compressed room src) (((addresses room src F).take i).map F) =
      match (addresses room src F)[i]? with
      | none => .stopped (report room src (engine F))
      | some a => .ask (pack room a) := by
  have a := inspect_next (tableOf room F) (compressed room src) i
  have read : tableOf room F ∘ pack room = F := funext (CompressionRounds.lookup_pack room F)
  rw [(primitive_experiment room src F).1,(primitive_experiment room src F).2,
    ← List.map_take,List.map_map,read,List.getElem?_map] at a
  cases hit : (addresses room src F)[i]? <;> rw [hit] at a <;> exact a

theorem exhausted (room : 178 ≤ e+10) (src : Source) (f : Table e) (F : Primitive) :
    let h := CompressionCaller.ideal f
    let ds := (keys room src h).map f
    let bs := (addresses room src F).map F
    (inspect (ordinary room src) ds = .stopped (report room src h) ∧
      ∀ x xs, inspect (ordinary room src) (ds ++ x::xs) = .extra) ∧
    (inspect (compressed room src) bs = .stopped (report room src (engine F)) ∧
      ∀ x xs, inspect (compressed room src) (bs ++ x::xs) = .extra) := by
  have a := inspect_final f (ordinary room src)
  have b := inspect_final (tableOf room F) (compressed room src)
  rw [(digest_experiment room src f).1,(digest_experiment room src f).2] at a
  have read : tableOf room F ∘ pack room = F := funext (CompressionRounds.lookup_pack room F)
  rw [(primitive_experiment room src F).1,(primitive_experiment room src F).2,
    List.map_map,read] at b
  exact ⟨a,b⟩

theorem repeated (baseline f : Table e) (t : Calls e (Report e))
    (pre : List (Key e)) (q : Key e) (tail : List (Key e))
    (atCut : requests f t = pre ++ q :: tail) (old : q ∈ pre) :
    inspect t (pre.map f) = .ask q ∧
    cut baseline f t (pre.length+1) = cut baseline f t pre.length :=
  ⟨(CompressionRounds.repeat_visit f t pre q tail atCut old).1,
    cut_repeat baseline f t pre q tail atCut old⟩

/-- A local repeat witness on the actual positive-length query command.
The entry is arbitrary. No claim that a particular GKR instance reaches
this command on the constant table is needed. -/
def zeroDigest : Digest := fun _ => Statement.encode 0

theorem constant_links (e n : Nat) (x : Digest) :
    let h := CompressionCaller.ideal (e := e) (fun _ => x)
    links h n (CompressionCaller.reply x) = List.replicate n (.answered (.link (CompressionCaller.reply x)) (CompressionCaller.reply x)) ∧
    stepSeed h (CompressionCaller.reply x) n = CompressionCaller.reply x := by
  intro h
  have same : h.hash (List.ofFn (CompressionCaller.reply x)) = CompressionCaller.reply x := by
    rw [← CompressionCaller.link_words e]
    exact CompressionCaller.ideal_reply (fun _ => x) _
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [links,stepSeed,same,List.replicate_succ]
    exact ⟨congrArg (List.cons _) ih.1,ih.2⟩

theorem query_repeats (e : Nat) (m : Mark) (f : Point) (a : Elem) (cap out data : Words)
    {l r : Word} {tail : Words} (tape : m.input.tape = l::r::tail) :
    let h := CompressionCaller.ideal (e := e) (fun _ => zeroDigest)
    let z := CompressionCaller.reply zeroDigest
    let t := gate .query m (correction f a cap out data)
    events h t = .answered (.work .query m.seed l r) z ::
      (List.replicate 30 (.answered (.link z) z) ++ [.answered (.fresh z) z]) := by
  intro h z t
  have rootEq : root h m.seed l r = z := by
    rw [root,← CompressionCaller.nonce_words e]
    exact CompressionCaller.ideal_reply (fun _ => zeroDigest) _
  have same : h.hash (List.ofFn z) = z := by
    rw [← CompressionCaller.link_words e]
    exact CompressionCaller.ideal_reply (fun _ => zeroDigest) _
  have pass : HashRead.passes (root h m.seed l r 0) Phase.query.bits = true := by
    rw [rootEq]
    change HashRead.passes (CompressionCaller.reply zeroDigest 0) 21 = true
    decide +kernel
  have trace := gate_pass h .query m (correction f a cap out data) tape pass
  have rep : links h 30 z = List.replicate 30 (.answered (.link z) z) ∧
      stepSeed h z 30 = z := constant_links e 30 zeroDigest
  have last : (paidDraw h .query m.seed l r).2 = z := by
    rw [paidDraw,rootEq,last_block]
    exact rep.2
  have log : gateLog h .query m.seed l r =
      .answered (.work .query m.seed l r) z :: List.replicate 30 (.answered (.link z) z) := by
    rw [gateLog,rootEq]
    exact congrArg (List.cons _) rep.1
  unfold t
  rw [trace.2,log,last,correction,events]
  simp only [Ask.words,same,events,List.cons_append]

/-- These are deterministic endpoints on the same submitted source.
The primitive endpoint uses the serialization of the compression
function even when the two finite domains have the same size. -/
theorem endpoints (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    let t := ordinary room src
    let b := compressed room src
    let fixed := tableOf room CompressionCaller.fixed
    resultOf (cut (pin e Statement.hash) f t 0) t = report room src Blake.hashes ∧
    resultOf (cut fixed g b 0) b = report room src Blake.hashes ∧
    resultOf (cut (pin e Statement.hash) f t 61) t = report room src (CompressionCaller.ideal f) ∧
    resultOf (cut fixed g b 837) b = report room src (engine (port room g)) := by
  dsimp only
  obtain ⟨a,b,_⟩ := bounds room src f g
  rw [cut_zero,cut_zero,cut_full _ _ _ _ a,cut_full _ _ _ _ b,
    concrete_agreement,(digest_fixed room src).1,(digest_experiment room src f).1,
    (compression_experiment room src g).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A caller can be selected by any original index, including one that
fails before parsing the owner. No mass or event is restricted to hits. -/
theorem population {Ω : Type} (room : 178 ≤ e+10) (src : Ω → Source)
    (f g : Ω → Table e) (w : Ω) :
    (requests (f w) (ordinary room (src w))).length =
      ordinaryBill room (src w) (CompressionCaller.ideal (f w)) ∧
    (requests (g w) (compressed room (src w))).length =
      compressionBill room (src w) (engine (port room (g w))) ∧
    (resultOf (f w) (ordinary room (src w))).gkr =
      resultOf (f w) (CompressionRounds.ordinary (CompressionRounds.build room (src w))) ∧
    (resultOf (g w) (compressed room (src w))).gkr =
      resultOf (g w) (CompressionRounds.compressed room (CompressionRounds.build room (src w))) := by
  obtain ⟨a,b⟩ := charged room (src w) (f w) (g w)
  rw [(digest_experiment room (src w) (f w)).1,(compression_experiment room (src w) (g w)).1,
    (CompressionRounds.digest_experiment ..).1,(CompressionRounds.compression_experiment ..).1]
  exact ⟨a,b,rfl,rfl⟩

/-! In particular, offering only the earlier answers suffices to obtain
the batch request or a terminal diagnosis. No assumption that even one
WHIR word is present occurs in either inspection theorem. -/

def offer : Task → Option Ask
  | .ask q _ => some q
  | _ => none

theorem entry_cases (src : Source) (r : CompressionRounds.Report e) :
    (∃ x, resume src r = .halt x) ∨
    ∃ s l b k, resume src r = .ask (.work .batch s l b) k := by
  unfold resume
  split
  · split
    · exact .inl ⟨_,rfl⟩
    · unfold start
      split
      · unfold gate
        dsimp only
        split
        · exact .inl ⟨_,rfl⟩
        · exact .inl ⟨_,rfl⟩
        · exact .inr ⟨_,_,_,_,rfl⟩
      · exact .inl ⟨_,rfl⟩
  · exact .inl ⟨_,rfl⟩

theorem batch_ordinary (room : 178 ≤ e+10) (src : Source) (f : Table e) :
    let h := CompressionCaller.ideal f
    let ks := CompressionRounds.keys h (CompressionRounds.build room src)
    inspect (ordinary room src) (ks.map f) =
      match offer (suffix room src h) with
      | none => .stopped (report room src h)
      | some q => .ask (q.key e) := by
  intro h ks
  have next := ordinary_next room src f ks.length
  have splitKeys : keys room src h = ks ++
      (events h (suffix room src h)).flatMap (Event.keys e) := rfl
  change inspect (ordinary room src) (((keys room src h).take ks.length).map f) =
      (match (keys room src h)[ks.length]? with
      | none => .stopped (report room src h)
      | some q => .ask q) at next
  rw [splitKeys,List.take_left,List.getElem?_append_right (Nat.le_refl ks.length),
    Nat.sub_self] at next
  rcases entry_cases src (prior room src h) with ⟨x,eq⟩ | ⟨s,l,b,k,eq⟩
  · change suffix room src h = .halt x at eq
    rw [eq] at next ⊢
    exact next
  · change suffix room src h = .ask (.work .batch s l b) k at eq
    rw [eq] at next ⊢
    exact next

theorem batch_primitive (room : 178 ≤ e+10) (src : Source) (F : Primitive) :
    let h := engine F
    let bs := CompressionRounds.addresses F (CompressionRounds.build room src)
    inspect (compressed room src) (bs.map F) =
      match offer (suffix room src h) with
      | none => .stopped (report room src h)
      | some q => .ask (pack room (addr (q.key 0))) := by
  intro h bs
  have next := block_next room src F bs.length
  have splitKeys : addresses room src F = bs ++
      ((events h (suffix room src h)).flatMap Event.sites).flatMap (CompressionCaller.Site.addresses F) := by
    rw [addresses,sites,List.flatMap_append]
    all_goals rfl
  rw [splitKeys,List.take_left,List.getElem?_append_right (Nat.le_refl bs.length),
    Nat.sub_self] at next
  rcases entry_cases src (prior room src h) with ⟨x,eq⟩ | ⟨s,l,b,k,eq⟩
  · change suffix room src h = .halt x at eq
    rw [eq] at next ⊢
    exact next
  · change suffix room src h = .ask (.work .batch s l b) k at eq
    rw [eq] at next ⊢
    rw [events,List.flatMap_cons,Event.sites,List.singleton_append,
      List.flatMap_cons,(short_address F (.work .batch s l b)).1] at next
    exact next

/-- Pointwise cut witness for a test of the returned report. A different
result requires a first visit even for a stop or a missing entry. -/
def Changed (test : Report e → Prop) (baseline f : Table e)
    (t : Calls e (Report e)) (i : Nat) :=
  ¬ (test (resultOf (cut baseline f t i) t) ↔ test (resultOf (cut baseline f t (i+1)) t))

theorem crossing (test : Report e → Prop) (baseline f : Table e) (t : Calls e (Report e))
    (different : ¬ (test (resultOf baseline t) ↔ test (resultOf f t))) :
    ∃ pre q tail, requests f t = pre ++ q :: tail ∧
      inspect t (pre.map f) = .ask q ∧ q ∉ pre ∧ f q ≠ baseline q ∧
      Changed test baseline f t pre.length := by
  have hit : ∃ i, i < (requests f t).length ∧ Changed test baseline f t i := by
    by_contra no
    have same (n : Nat) (le : n ≤ (requests f t).length) :
        test (resultOf baseline t) ↔ test (resultOf (cut baseline f t n) t) := by
      induction n with
      | zero => rw [cut_zero]
      | succ n ih =>
        apply (ih (Nat.le_of_succ_le le)).trans
        by_contra changeHere
        exact no ⟨n,le,changeHere⟩
    have endEq := same _ (Nat.le_refl _)
    rw [cut_full _ _ _ _ (Nat.le_refl _)] at endEq
    exact different endEq
  obtain ⟨i,lt,diff⟩ := hit
  let pre := (requests f t).take i
  let q := (requests f t)[i]
  let tail := (requests f t).drop (i+1)
  have splitAtI : requests f t = pre ++ q :: tail := by
    unfold pre q tail
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have len : pre.length = i := by
    unfold pre
    rw [List.length_take,Nat.min_eq_left lt.le]
  have unequal : cut baseline f t (pre.length+1) ≠ cut baseline f t pre.length := by
    rw [len]
    intro eq
    apply diff
    rw [eq]
  refine ⟨pre,q,tail,splitAtI,?_,?_,?_,by rw [len]; exact diff⟩
  · have next := inspect_next f t i
    rw [List.getElem?_eq_getElem lt] at next
    exact next
  · exact fun old => unequal (cut_repeat baseline f t pre q tail splitAtI old)
  · exact fun eq => unequal (CompressionRounds.equal_step baseline f t pre q tail splitAtI eq)

open scoped Classical

/-- Project the same fixed coin at every cut. The primitive baseline
uses tableOf fixed. The row's table is arbitrary, including values at
addresses that are never used. -/
theorem row_crossings {C : Type} (coins : Finset C) (src : C → Source)
    (room : 178 ≤ e+10) (test : C → Report e → Prop) (w : HashComparison.Row coins e) :
    let x := src w.1.val
    let P := test w.1.val
    let check := fun (baseline : Table e) (t : Calls e (Report e)) =>
      (¬ (P (report room x Blake.hashes) ↔ P (resultOf w.2 t))) →
      ∃ pre q tail, requests w.2 t = pre ++ q :: tail ∧
        inspect t (pre.map w.2) = .ask q ∧ q ∉ pre ∧ w.2 q ≠ baseline q ∧
        Changed P baseline w.2 t pre.length
    check (pin e Statement.hash) (ordinary room x) ∧
    check (tableOf room CompressionCaller.fixed) (compressed room x) := by
  intro x P check
  constructor
  · intro different
    apply crossing P (pin e Statement.hash) w.2 (ordinary room x)
    rw [(digest_fixed room x).1]
    exact different
  · intro different
    apply crossing P (tableOf room CompressionCaller.fixed) w.2 (compressed room x)
    rw [concrete_agreement,(digest_fixed room x).1]
    exact different

/-! The checked schedule and the exact received samples. -/

theorem schedule :
    DenseGates.schedule.take 4 =
      [⟨.batch,Phase.batch.bits,Phase.batch.extra+1⟩,
       ⟨.fold,Phase.fold.bits,Phase.fold.extra+1⟩,
       ⟨.outside,Phase.outside.bits,Phase.outside.extra+1⟩,
       ⟨.queries,Phase.query.bits,Phase.query.extra+1⟩] ∧
    DenseWhir.schedule.head? = some base ∧
    base.queries = 328 ∧ base.width = 24 ∧ base.blocks = 31 := by
  exact ⟨by decide +kernel,DenseBoundary.head,rfl,rfl,rfl⟩

theorem received_samples (ok : SessionOK d v u s) :
    let a := received s
    let k := DenseFramePath.request v d.challenges d.proof
    a.fold.gamma = Whir.powers (DenseBatch.gamma s.batchSeed) 32 ∧
    Host.Tower.decode a.alpha = Native.point (NativeSampler.words (DenseBatch.rawLane s.foldSeed)) ∧
    a.cap = (d.proof.drop 9316).take 128 ∧
    a.value = (d.proof.drop 9446).take 6 ∧
    (∀ i, i < 31 → ∀ j : Fin 8, a.raw[8*i+j.val]? =
      some (DenseLinks.block DenseDispatch.concrete k i j)) ∧
    (Ask.fresh s.opening.x.seed).words = DenseLinks.path DenseDispatch.concrete k 31 ∧
    Host.Tower.decode a.delta = Native.point (DenseShift.sample s.opening.x) := by
  obtain ⟨cap,_,data,_⟩ := DensePrefixQuery.before ok
  exact ⟨(DenseReceived.fields ok).2.1,DenseBatch.projected s.foldSeed,cap,data,
    DenseFramePath.words ok,DenseFramePath.key ok,ok.receipt.draw.lane⟩

#print axioms Ask.address
#print axioms read_clock
#print axioms previous_exit
#print axioms attach_run
#print axioms plain_run
#print axioms digest_run
#print axioms digest_experiment
#print axioms digest_fixed
#print axioms blocks_run
#print axioms block_run
#print axioms compression_experiment
#print axioms primitive_experiment
#print axioms concrete_agreement
#print axioms concrete_rows
#print axioms fit_more
#print axioms fit_gate
#print axioms fit_frame
#print axioms fit_update
#print axioms fit_fold
#print axioms fit_start
#print axioms all_paths
#print axioms exact_slots
#print axioms event_cost
#print axioms totals
#print axioms rejection_bills
#print axioms measured
#print axioms charged
#print axioms limit
#print axioms bounds
#print axioms completed
#print axioms Trace.trans
#print axioms more_run
#print axioms gate_pass
#print axioms gate_reject
#print axioms nonce_eof
#print axioms frame_bad
#print axioms endpoint_stop
#print axioms samples
#print axioms single
#print axioms short_address
#print axioms step_succ
#print axioms last_block
#print axioms draw_at
#print axioms table_path
#print axioms sampler_word
#print axioms query_correction
#print axioms link_occurrence
#print axioms occurrences
#print axioms gate_seen
#print axioms frame_seen
#print axioms correction_seen
#print axioms update_seen
#print axioms fold_seen
#print axioms batch_seen
#print axioms front_seen
#print axioms registered
#print axioms rejected_first
#print axioms through_fresh
#print axioms layout_size
#print axioms transcript_cursor
#print axioms commit_calls
#print axioms fresh_calls
#print axioms link_packets
#print axioms observed_packets
#print axioms request_cursor
#print axioms next_cursor
#print axioms handoff
#print axioms from_replay
#print axioms ordinary_next
#print axioms block_next
#print axioms exhausted
#print axioms repeated
#print axioms constant_links
#print axioms query_repeats
#print axioms endpoints
#print axioms population
#print axioms entry_cases
#print axioms batch_ordinary
#print axioms batch_primitive
#print axioms crossing
#print axioms row_crossings
#print axioms schedule
#print axioms received_samples

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionGate
end
