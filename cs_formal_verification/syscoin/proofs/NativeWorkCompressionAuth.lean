import NativeWorkCompressionGate
import NativeWorkCompressionRounds
import NativeWorkCompressionCaller
import NativeWorkCompressionCapture
import NativeWorkCompressionStops
import NativeWorkHashComparison
import NativeWorkMerkleReadback
import NativeWorkConcreteBlocks
import NativeWorkActionReadback
import NativeWorkAppDenseWhir
import NativeWorkAppDensePaths
import NativeWorkAppDenseSavedWidth
import NativeWorkAppDenseGkr
import NativeWorkAppDenseShuffle
import NativeWorkAppDensePacking
import NativeWorkAppDenseReceived
import NativeWorkAppDenseWireBase
import NativeWorkAppDenseHeightPlan
import NativeWorkAppDensePathWidth
import NC4Sparse
import NativeWorkAppDenseSixCells
import NativeWorkAppDenseLinks
import NativeWorkAppDenseBaseError
import NativeWorkAppDenseFrameIndex
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseFramePath
import NativeWorkAppDenseShift
import NativeWorkAppDenseDomain
import NativeWorkAppDenseSqueeze

/-!
12e8f88f387da63db797f27385ed2bfe0e4e361a. One expanded native140
inits_and_teardowns verifier pass at slot six. Zero-based word cursors.
See verifier/src/generated/inits_and_teardowns/native140/whir.rs
97-109, 159-253, 355-375 and verifier_common/src/whir/multiproof.rs
241-323. The direct input is CompressionRounds.Source. Only the return
from the previous caller chooses whether to enter the base multiproof.

The ordinary and compression interpretations use the same control tree.
A leaf is read again even for an equal tree index. A deferred child
contributes no parent at that level. Popping a saved digest saves a
sibling read and still requires the parent. The chronological record
includes a possible incomplete or failed last occurrence.

Only expanded, canonical field input is modeled. Proof bytes below are
LE32 bytes of the expanded words. A complete noncanonical field group
is unresolved for a reducing host reader. No producer searches, repeated
passes, prior visits or discarded probes are subtracted from their own
histories. The table comparisons are deterministic.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionAuth

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf words_bytes)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open DenseWhir (Stack Window Query Context)
open DenseGkr (Cursor)
open DenseSavedWidth (Well)
open DenseBoundary (base)
open DenseReceived (Session)
open DensePaths (Hit)
open MerkleReadback (Edge Walk Attempt Visit)
open CompressionGate (Opening Point SessionOK received attach attach_run)
open CompressionRounds (Source pack port tableOf)
open CompressionCaller (engine)
open NativeSampler.DrawLayout.Paired (Key tableHash)
open HashComparison (Calls resultOf requests)
open V33.Pinned (Block chunks)
open ActionReadback (Data)

attribute [local irreducible] Blake.hashes Statement.hash DenseWhir.ordered
  DenseWhir.opens DenseWhir.digest DenseWhir.authenticate DenseWhir.path
  DenseWhir.front DenseWhir.replay DenseGkr.plan CompressionRounds.build
  CompressionGate.ordinary CompressionGate.compressed

variable {e : Nat} {A B : Type}

/-! Raw, finite, causal hash calls. A length witness is carried by the
node. In particular no long message is truncated to fit a key. -/

inductive Task (A : Type) where
  | done (a : A)
  | ask (xs : Words) (size : xs.length = 64 ∨ xs.length = 16) (next : Seed → Task A)

def Task.next : Task A → (A → Task B) → Task B
  | .done a,k => k a
  | .ask xs len go,k => .ask xs len fun d => (go d).next k

def value (h : Hashes) : Task A → A
  | .done x => x
  | .ask xs _ go => value h (go (h.hash xs))

def inputs (h : Hashes) : Task A → List Words
  | .done _ => []
  | .ask xs _ go => xs :: inputs h (go (h.hash xs))

theorem value_next (h : Hashes) (t : Task A) (k : A → Task B) :
    value h (t.next k) = value h (k (value h t)) := by
  induction t with
  | done => rfl
  | ask xs len go ih => exact ih (h.hash xs)

theorem inputs_next (h : Hashes) (t : Task A) (k : A → Task B) :
    inputs h (t.next k) = inputs h t ++ inputs h (k (value h t)) := by
  induction t with
  | done => rfl
  | ask xs len go ih => exact congrArg (List.cons xs) (ih (h.hash xs))

theorem input_width (h : Hashes) (t : Task A) {xs : Words} (mem : xs ∈ inputs h t) :
    xs.length = 64 ∨ xs.length = 16 := by
  induction t with
  | done => simp [inputs] at mem
  | ask w len go ih =>
    rw [inputs,List.mem_cons] at mem
    rcases mem with rfl | later
    · exact len
    · exact ih (h.hash w) later

def key (room : 178 ≤ e+10) (xs : Words) (len : xs.length = 64 ∨ xs.length = 16) : Key e :=
  NativeSampler.DrawLayout.Paired.key e (xs.map Statement.encode)
    (by rw [List.length_map]; omega)

theorem key_words (room : 178 ≤ e+10) (xs : Words) (len : xs.length = 64 ∨ xs.length = 16) :
    DenseDomain.address (key room xs len) = xs := by
  rw [key,DenseDomain.address,NativeSampler.DrawLayout.Paired.recover,List.map_map]
  exact List.map_id _

def plain (room : 178 ≤ e+10) : Task A → Calls e A
  | .done a => .stop a
  | .ask xs len go =>
    .read (key room xs len) fun d => plain room (go (CompressionCaller.reply d))

theorem plain_run (room : 178 ≤ e+10) (f : Table e) (h : Hashes)
    (get : ∀ k : Key e, h.hash (DenseDomain.address k) = CompressionCaller.reply (f k))
    (t : Task A) :
    resultOf f (plain room t) = value h t ∧
    (requests f (plain room t)).map DenseDomain.address = inputs h t := by
  induction t with
  | done => exact ⟨rfl,rfl⟩
  | ask xs len go ih =>
    have eq := get (key room xs len)
    rw [key_words] at eq
    obtain ⟨a,b⟩ := ih (CompressionCaller.reply (f (key room xs len)))
    rw [plain,resultOf,requests,List.map_cons,key_words,value,inputs,eq,a,b]
    exact ⟨rfl,rfl⟩

def blocks (room : 178 ≤ e+10) : ConcreteGate.State → List Block →
    (Seed → Calls e A) → Calls e A
  | cv,[],k => k (ConcreteBlocks.asSeed cv)
  | cv,b::bs,k => .read (pack room (ConcreteBlocks.key cv b)) fun d =>
      blocks room (ConcreteBlocks.restore d) bs k

theorem blocks_run (room : 178 ≤ e+10) (f : Table e) (cv : ConcreteGate.State)
    (bs : List Block) (k : Seed → Calls e A) :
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

def blockTree (room : 178 ≤ e+10) : Task A → Calls e A
  | .done a => .stop a
  | .ask xs _ go => blocks room WorkQuantum.initial (chunks xs)
      (fun d => blockTree room (go d))

def stream (F : Primitive) (xs : Words) :=
  CompressionCaller.stream F WorkQuantum.initial (chunks xs)

theorem block_run (room : 178 ≤ e+10) (f : Table e) (t : Task A) :
    let F := port room f
    resultOf f (blockTree room t) = value (engine F) t ∧
    requests f (blockTree room t) =
      ((inputs (engine F) t).flatMap (stream F)).map (pack room) := by
  dsimp only
  induction t with
  | done => exact ⟨rfl,rfl⟩
  | ask xs len go ih =>
    let d := ConcreteBlocks.asSeed
      (CompressionCaller.after (port room f) WorkQuantum.initial (chunks xs))
    obtain ⟨a,b⟩ := ih d
    have run := blocks_run room f WorkQuantum.initial (chunks xs)
      (fun z => blockTree room (go z))
    dsimp only at run
    rw [blockTree,run.1,run.2,a,b,value,inputs,List.flatMap_cons,List.map_append]
    exact ⟨rfl,rfl⟩

/-! Source operations. The width guard for the sibling is redundant on
a stack of eight-word digests, proved below. No query is selected using
a path from another experiment. -/

def walk (cap : Words) (near : Option Nat) :
    Nat → Nat → Nat → Words → Stack → Task Walk
  | 0,l,i,d,s => .done ⟨[],.cap,DenseWhir.path cap true near 0 l i d s⟩
  | n+1,l,i,d,s =>
    if DensePaths.defer true near l i then
      .done ⟨[],.deferred,some {s with saved := (l,d)::s.saved}⟩
    else
      match DensePaths.read true l i s with
      | none => .done ⟨[],.missing,none⟩
      | some (v,t) =>
        let edge := MerkleReadback.edge true l i d v s
        if len : edge.input.length = 16 then
          .ask edge.input (.inr len) fun b =>
            (walk cap near n (l+1) (i/2) (List.ofFn b) t).next fun u =>
              .done (u.push edge)
        else .done ⟨[],.missing,none⟩

def ascent (cap : Words) (i : Nat) (near : Option Nat) (s : Stack) (d : Words) : Task Walk :=
  let a := MerkleReadback.entry base s
  if true && near == some i then
    .done ⟨[],.duplicate,some {a with duplicate := some (i,d)}⟩
  else walk cap near 20 0 i d a

def follow (cap : Words) (i : Nat) (near : Option Nat) (s : Stack)
    (xs d : Words) : Task Attempt :=
  (ascent cap i near s d).next fun w => .done (.followed xs w)

def leafReply (cap : Words) (i : Nat) (near : Option Nat) (s : Stack)
    (xs : Words) (d : Words) : Task Attempt :=
  match s.duplicate with
  | none => follow cap i near s xs d
  | some old =>
    if old == (i,d) then follow cap i near s xs d else .done (.cacheFailed xs)

def attempt (cap : Words) (i : Nat) (near : Option Nat) (s : Stack) : Task Attempt :=
  let xs := s.c.tape.take 64
  if good : (DenseGkr.fields xs 64 && i < 2^24) = true then
    .ask xs (.inl (by
      simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at good
      exact good.1.1)) fun d => leafReply cap i near s xs (List.ofFn d)
  else .done .guardFailed

abbrev Audit := MerkleReadback.Report

def finalWindow (ctx : Context) (w : Window) : Audit :=
  let out := DenseWhir.opens ctx [] w
  ⟨[],if out.isSome then .complete else .uncleared,out⟩

def scan (ctx : Context) : List Query → Window → Task Audit
  | [],w => .done (finalWindow ctx w)
  | q::qs,w =>
    (attempt ctx.cap q.tree (qs.head?.map Query.tree) w.stack).next fun a =>
      match a.result with
      | none => .done ⟨[(q,a)],.authentication,none⟩
      | some (data,st) =>
        match MerkleReadback.advanceWindow ctx q w data st with
        | none => .done ⟨[(q,a)],.correction,none⟩
        | some u => (scan ctx qs u).next fun tail => .done (tail.prepend q a)

/-- Only the proof words, position and tick are imported. There is no
request, read or action journal available to this caller. -/
def cursor (a : Opening) : Cursor :=
  ⟨a.next.input.pos,a.next.input.tape,[],a.next.prior,[],[]⟩

def start (a : Opening) := scan a.context a.order (a.start (cursor a))

structure Report (e : Nat) where
  previous : CompressionGate.Report e
  auth : Option Audit

def resume (r : CompressionGate.Report e) : Task (Report e) :=
  match r.out with
  | .ready a => (start a).next fun u => .done ⟨r,some u⟩
  | _ => .done ⟨r,none⟩

def after (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  resume (CompressionGate.report room src h)

def report (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  value h (after room src h)

def ordinary (room : 178 ≤ e+10) (src : Source) :=
  attach (CompressionGate.ordinary room src) (fun r => plain room (resume r))

def compressed (room : 178 ≤ e+10) (src : Source) :=
  attach (CompressionGate.compressed room src) (fun r => blockTree room (resume r))

def words (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  (CompressionGate.keys room src h).map DenseDomain.address ++ inputs h (after room src h)

def addresses (room : 178 ≤ e+10) (src : Source) (F : Primitive) :=
  CompressionGate.addresses room src F ++
    (inputs (engine F) (after room src (engine F))).flatMap (stream F)

theorem retains (h : Hashes) (r : CompressionGate.Report e) :
    (value h (resume r)).previous = r ∧
    (r.out ≠ .earlier ∨ (value h (resume r)).auth = none) := by
  unfold resume
  cases r.out with
  | ready a =>
    rw [value_next,value]
    exact ⟨rfl,.inl (by intro eq; cases eq)⟩
  | _ => exact ⟨rfl,.inr rfl⟩

theorem earlier (h : Hashes) (r : CompressionGate.Report e)
    (no : ∀ a, r.out ≠ .ready a) :
    value h (resume r) = ⟨r,none⟩ ∧ inputs h (resume r) = [] := by
  unfold resume
  cases eq : r.out with
  | ready a => exact False.elim (no a eq)
  | _ => exact ⟨rfl,rfl⟩

theorem digest_run (room : 178 ≤ e+10) (src : Source) (h : Hashes) (f : Table e)
    (get : ∀ k : Key e, h.hash (DenseDomain.address k) = CompressionCaller.reply (f k))
    (front : resultOf f (CompressionGate.ordinary room src) = CompressionGate.report room src h ∧
      requests f (CompressionGate.ordinary room src) = CompressionGate.keys room src h) :
    resultOf f (ordinary room src) = report room src h ∧
    (requests f (ordinary room src)).map DenseDomain.address = words room src h := by
  have a := attach_run f (CompressionGate.ordinary room src) (fun r => plain room (resume r))
  rw [front.1,front.2] at a
  have tail := plain_run room f h get (after room src h)
  refine ⟨a.1.trans tail.1,?_⟩
  rw [ordinary,a.2,List.map_append,words]
  exact congrArg (fun xs => (CompressionGate.keys room src h).map DenseDomain.address ++ xs) tail.2

theorem digest_experiment (room : 178 ≤ e+10) (src : Source) (f : Table e) :
    resultOf f (ordinary room src) = report room src (CompressionCaller.ideal f) ∧
    (requests f (ordinary room src)).map DenseDomain.address =
      words room src (CompressionCaller.ideal f) :=
  digest_run room src _ f (CompressionCaller.ideal_reply f)
    (CompressionGate.digest_experiment room src f)

theorem digest_fixed (room : 178 ≤ e+10) (src : Source) :
    resultOf (pin e Statement.hash) (ordinary room src) = report room src Blake.hashes ∧
    (requests (pin e Statement.hash) (ordinary room src)).map DenseDomain.address =
      words room src Blake.hashes :=
  digest_run room src _ _ (CompressionCaller.pinned_reply e) (CompressionGate.digest_fixed room src)

theorem compression_experiment (room : 178 ≤ e+10) (src : Source) (f : Table e) :
    resultOf f (compressed room src) = report room src (engine (port room f)) ∧
    requests f (compressed room src) =
      (addresses room src (port room f)).map (pack room) := by
  have a := attach_run f (CompressionGate.compressed room src) (fun r => blockTree room (resume r))
  have front := CompressionGate.compression_experiment room src f
  rw [front.1,front.2] at a
  have tail := block_run room f (after room src (engine (port room f)))
  dsimp only at tail
  refine ⟨a.1.trans tail.1,?_⟩
  rw [compressed,a.2,addresses,List.map_append]
  exact congrArg (fun xs =>
    (CompressionGate.addresses room src (port room f)).map (pack room) ++ xs) tail.2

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

/-! The log prices even an incomplete final occurrence. These fields
depend only on the diagnostic, including its interrupted path. -/

def msgs : Attempt → List Words
  | .guardFailed => []
  | .cacheFailed xs => [xs]
  | .followed xs w => xs :: w.nodes.map Edge.input

def leaf : Attempt → Nat
  | .guardFailed => 0
  | _ => 1

def parents : Attempt → Nat
  | .followed _ w => w.nodes.length
  | _ => 0

def messages (u : Audit) := u.log.flatMap (fun a => msgs a.2)
def leaves (u : Audit) := (u.log.map (fun a => leaf a.2)).sum
def joins (u : Audit) := (u.log.map (fun a => parents a.2)).sum

def price (xs : List Words) := (xs.map ConcreteBlocks.count).sum

theorem price_append (xs ys : List Words) : price (xs ++ ys) = price xs + price ys := by
  simp only [price,List.map_append,List.sum_append]

theorem stream_size (F : Primitive) (xs : List Words) :
    (xs.flatMap (stream F)).length = price xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,stream,CompressionCaller.stream_length,
      ConcreteBlocks.schedule_length]
    simp only [price,List.map_cons,List.sum_cons]

structure Charge (xs ys : List Words) (n m bound : Nat) : Prop where
  order : xs = ys
  raw : xs.length = n + m
  blocks : price xs = 4*n + m
  valid : m ≤ 20*n
  capacity : n ≤ bound

theorem Charge.append {xs ys zs ws : List Words} {n m b i j c : Nat}
    (a : Charge xs ys n m b) (z : Charge zs ws i j c) :
    Charge (xs ++ zs) (ys ++ ws) (n+i) (m+j) (b+c) := by
  constructor
  · rw [a.order,z.order]
  · rw [List.length_append,a.raw,z.raw]; omega
  · rw [price_append,a.blocks,z.blocks]; omega
  · have va := a.valid
    have vb := z.valid
    omega
  · exact Nat.add_le_add a.capacity z.capacity

def Climbed (h : Hashes) (t : Task Walk) (n : Nat) : Prop :=
  let ps := (value h t).nodes
  inputs h t = ps.map Edge.input ∧ price (inputs h t) = ps.length ∧ ps.length ≤ n

theorem walk_cost (h : Hashes) (cap : Words) (near : Option Nat)
    (n l i : Nat) (d : Words) (s : Stack) :
    Climbed h (walk cap near n l i d s) n := by
  induction n generalizing l i d s with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [walk]
    split
    · exact ⟨rfl,rfl,Nat.zero_le _⟩
    · cases DensePaths.read true l i s with
      | none => exact ⟨rfl,rfl,Nat.zero_le _⟩
      | some p =>
        obtain ⟨v,t⟩ := p
        dsimp only
        split
        · rename_i len
          let edge := MerkleReadback.edge true l i d v s
          have cost : ConcreteBlocks.count edge.input = 1 := by
            change edge.input.length = 16 at len
            rw [ConcreteBlocks.count,len]; decide
          obtain ⟨order,size,lim⟩ := ih (l+1) (i/2) (List.ofFn (h.hash edge.input)) t
          simp only [Climbed,inputs,value,inputs_next,value_next,List.append_nil,
            MerkleReadback.Walk.push,List.map_cons,List.length_cons]
          refine ⟨congrArg (List.cons edge.input) order,?_,Nat.succ_le_succ lim⟩
          simp only [price,List.map_cons,List.sum_cons] at size ⊢
          rw [cost,size,Nat.add_comm]
        · exact ⟨rfl,rfl,Nat.zero_le _⟩

theorem ascent_cost (h : Hashes) (cap : Words) (i : Nat) (near : Option Nat)
    (s : Stack) (d : Words) : Climbed h (ascent cap i near s d) 20 := by
  simp only [ascent]
  split
  · exact ⟨rfl,rfl,Nat.zero_le _⟩
  · exact walk_cost ..

abbrev Paid (xs : List Words) (a : Attempt) := Charge xs (msgs a) (leaf a) (parents a) 1

theorem follow_cost (h : Hashes) (cap : Words) (i : Nat) (near : Option Nat)
    (s : Stack) (xs d : Words) (sz : xs.length = 64) :
    Paid (xs :: inputs h (follow cap i near s xs d)) (value h (follow cap i near s xs d)) := by
  obtain ⟨order,size,lim⟩ := ascent_cost h cap i near s d
  have cost : ConcreteBlocks.count xs = 4 := by rw [ConcreteBlocks.count,sz]; decide
  simp only [follow,inputs_next,value_next,inputs,value,List.append_nil,Paid,msgs,leaf,parents]
  refine ⟨congrArg (List.cons xs) order,?_,?_,?_,Nat.le_refl _⟩
  · rw [List.length_cons,order,List.length_map,Nat.add_comm]
  · simp only [price,List.map_cons,List.sum_cons] at size ⊢
    rw [cost,size]

  · exact lim

theorem attempt_cost (h : Hashes) (cap : Words) (i : Nat) (near : Option Nat) (s : Stack) :
    Paid (inputs h (attempt cap i near s)) (value h (attempt cap i near s)) := by
  simp only [attempt]
  split
  · rename_i good
    simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at good
    have sz := good.1.1
    simp only [inputs,value,leafReply]
    cases s.duplicate with
    | none => exact follow_cost _ _ _ _ _ _ _ sz
    | some old =>
      dsimp only
      split
      · exact follow_cost _ _ _ _ _ _ _ sz
      · refine ⟨rfl,rfl,?_,Nat.zero_le _,Nat.le_refl _⟩
        simp only [inputs,value,leaf,parents,price,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,ConcreteBlocks.count,sz]
        all_goals decide
  · exact ⟨rfl,rfl,rfl,Nat.zero_le _,Nat.zero_le _⟩

def Scanned (xs : List Words) (u : Audit) (qs : List Query) :=
  Charge xs (messages u) (leaves u) (joins u) qs.length ∧
    ∃ tail, qs = u.log.map Prod.fst ++ tail ∧ (u.result ≠ none → tail = [])

theorem single_stop {xs : List Words} {a : Attempt} (paid : Paid xs a)
    (q : Query) (qs : List Query) (reason : MerkleReadback.EndReason) :
    Scanned xs ⟨[(q,a)],reason,none⟩ (q::qs) := by
  refine ⟨?_,qs,rfl,fun ne => False.elim (ne rfl)⟩
  simp only [messages,leaves,joins,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons]
  exact ⟨paid.order,paid.raw,paid.blocks,paid.valid,paid.capacity.trans (by omega)⟩

theorem scan_cost (h : Hashes) (ctx : Context) (qs : List Query) (w : Window) :
    Scanned (inputs h (scan ctx qs w)) (value h (scan ctx qs w)) qs := by
  induction qs generalizing w with
  | nil => exact ⟨⟨rfl,rfl,rfl,Nat.zero_le _,Nat.zero_le _⟩,[],rfl,fun _ => rfl⟩
  | cons q qs ih =>
    have paid := attempt_cost h ctx.cap q.tree (qs.head?.map Query.tree) w.stack
    rw [scan,inputs_next,value_next]
    generalize value h (attempt ctx.cap q.tree (qs.head?.map Query.tree) w.stack) = a at paid ⊢
    cases a.result with
    | none =>
      simp only [inputs,value,List.append_nil]
      exact single_stop paid q qs _
    | some p =>
      obtain ⟨data,st⟩ := p
      dsimp only
      cases MerkleReadback.advanceWindow ctx q w data st with
      | none =>
        simp only [inputs,value,List.append_nil]
        exact single_stop paid q qs _
      | some u =>
        simp only [inputs_next,value_next,inputs,value,List.append_nil]
        obtain ⟨cost,tail,order,last⟩ := ih u
        refine ⟨?_,tail,?_,last⟩
        · rw [List.length_cons,Nat.add_comm qs.length]
          have combined := Charge.append paid cost
          simpa only [messages,leaves,joins,MerkleReadback.Report.prepend,List.flatMap_cons,
            List.map_cons,List.sum_cons] using combined
        · exact congrArg (List.cons q) order

/-- Used only for pricing. An absent window has the empty bill, and the
public result retains none instead of assigning the dummy reason. -/
def logOf (r : Report e) : Audit := r.auth.getD ⟨[],.uncleared,none⟩

theorem resume_cost (h : Hashes) (r : CompressionGate.Report e) :
    let u := logOf (value h (resume r))
    Charge (inputs h (resume r)) (messages u) (leaves u) (joins u) 328 := by
  unfold resume
  cases r.out with
  | ready a =>
    simp only [inputs_next,value_next,inputs,value,List.append_nil]
    have z := (scan_cost h a.context a.order (a.start (cursor a))).1
    rw [(CompressionGate.occurrences a).2] at z
    exact z
  | _ => exact ⟨rfl,rfl,rfl,Nat.zero_le _,Nat.zero_le _⟩

def ordinaryBill (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  let u := logOf (report room src h)
  CompressionGate.ordinaryBill room src h + (leaves u + joins u)

def compressionBill (room : 178 ≤ e+10) (src : Source) (h : Hashes) :=
  let u := logOf (report room src h)
  CompressionGate.compressionBill room src h + (4*leaves u + joins u)

theorem measured (room : 178 ≤ e+10) (src : Source) (h : Hashes) :
    (words room src h).length = ordinaryBill room src h := by
  rw [words,List.length_append,List.length_map,(CompressionGate.measured ..).1]
  exact congrArg (Nat.add _) (resume_cost h (CompressionGate.report room src h)).raw

theorem measured_blocks (room : 178 ≤ e+10) (src : Source) (F : Primitive) :
    (addresses room src F).length = compressionBill room src (engine F) := by
  rw [addresses,List.length_append,CompressionGate.addresses,CompressionCaller.count_sites,
    (CompressionGate.measured ..).2.1,stream_size]
  exact congrArg (Nat.add _) (resume_cost (engine F) (CompressionGate.report room src (engine F))).blocks

theorem charged (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    (requests f (ordinary room src)).length = ordinaryBill room src (CompressionCaller.ideal f) ∧
    (requests g (compressed room src)).length = compressionBill room src (engine (port room g)) := by
  constructor
  · have h := congrArg List.length (digest_experiment room src f).2
    rw [List.length_map] at h
    exact h.trans (measured ..)
  · rw [(compression_experiment room src g).2,List.length_map,measured_blocks]

theorem bounds (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    (requests f (ordinary room src)).length ≤ 6949 ∧
    (requests g (compressed room src)).length ≤ 8709 := by
  obtain ⟨a,b,_⟩ := CompressionGate.bounds room src f g
  obtain ⟨p,q⟩ := CompressionGate.charged room src f g
  rw [p] at a
  rw [q] at b
  rw [(charged room src f g).1,(charged room src f g).2]
  have limits (h : Hashes) :
      joins (logOf (report room src h)) ≤ 20 * leaves (logOf (report room src h)) ∧
      leaves (logOf (report room src h)) ≤ 328 :=
    let z := resume_cost h (CompressionGate.report room src h)
    ⟨z.valid,z.capacity⟩
  obtain ⟨v,w⟩ := limits (CompressionCaller.ideal f)
  obtain ⟨x,y⟩ := limits (engine (port room g))
  simp only [ordinaryBill,compressionBill,← p,← q]
  have a0 := (CompressionGate.bounds room src f g).1
  have b0 := (CompressionGate.bounds room src f g).2.1
  omega

/-! Journal erasure is a refinement on the concrete interpreter. The
old cap, next index, duplicate and deferred child stack are retained. -/

def hide (s : Stack) : Stack :=
  {s with c := {s.c with calls := [],reads := [],actions := []}}

def hideW (w : Window) : Window := {w with stack := hide w.stack}
def hideWalk (w : Walk) : Walk := {w with result := w.result.map hide}

def hideA : Attempt → Attempt
  | .followed data p => .followed data (hideWalk p)
  | a => a

def hideAudit (r : Audit) : Audit :=
  ⟨r.log.map (fun a => (a.1,hideA a.2)),r.reason,r.result.map hideW⟩

theorem read_hide (l i : Nat) (s : Stack) :
    DensePaths.read true l i (hide s) =
      (DensePaths.read true l i s).map (fun p => (p.1,hide p.2)) := by
  have reuse : DensePaths.reuse true l i (hide s) = DensePaths.reuse true l i s := rfl
  have saved : (hide s).saved = s.saved := rfl
  have tape : (hide s).c.tape = s.c.tape := rfl
  simp only [DensePaths.read,reuse,saved,tape]
  split
  · cases s.saved with
    | nil => rfl
    | cons p ps => cases p; rfl
  · simp only [guard,Bind.bind,pure]
    split <;> rfl

theorem walk_seen (cap : Words) (near : Option Nat) (n l i : Nat)
    (d : Words) (s : Stack) (well : Well s) (sz : d.length = 8) :
    value Blake.hashes (walk cap near n l i d (hide s)) =
      hideWalk (MerkleReadback.walk cap true near n l i d s) := by
  induction n generalizing l i d s with
  | zero =>
    simp only [walk,value,MerkleReadback.walk,hideWalk,DenseWhir.path]
    split <;> rfl
  | succ n ih =>
    simp only [walk,MerkleReadback.walk,read_hide]
    split
    · rfl
    · cases hr : DensePaths.read true l i s with
      | none => rfl
      | some p =>
        obtain ⟨v,t⟩ := p
        let x := MerkleReadback.edge true l i d v s
        have len : x.input.length = 16 := (MerkleReadback.edge_sizes hr well sz).1
        have edge : MerkleReadback.edge true l i d v (hide s) = x := rfl
        simp only [Option.map_some,edge,dite_eq_left len,value,value_next]
        have step := ih (l+1) (i/2) (DenseWhir.digest x.input) t
          (DenseSavedWidth.word hr well).2 DenseSavedWidth.good
        rw [DenseWhir.digest] at step
        rw [step]
        simp only [hideWalk,MerkleReadback.Walk.push,DenseWhir.digest]
        all_goals rfl

theorem ascent_seen (cap : Words) (i : Nat) (near : Option Nat) (s : Stack)
    (xs : Words) (well : Well s) :
    value Blake.hashes (ascent cap i near (hide s) (DenseWhir.digest xs)) =
      hideWalk (MerkleReadback.ascent base cap i near s xs) := by
  simp only [ascent,MerkleReadback.ascent,show MerkleReadback.multi base = true from rfl,
    show base.width - 4 = 20 from rfl]
  split
  · rfl
  · exact walk_seen cap near 20 0 i (DenseWhir.digest xs) (MerkleReadback.entry base s)
      well DenseSavedWidth.good

theorem follow_seen (cap : Words) (i : Nat) (near : Option Nat) (s : Stack)
    (xs : Words) (well : Well s) :
    value Blake.hashes (follow cap i near (hide s) xs (DenseWhir.digest xs)) =
      hideA (.followed xs (MerkleReadback.ascent base cap i near s xs)) := by
  rw [follow,value_next,value,ascent_seen cap i near s xs well]
  all_goals rfl

theorem attempt_seen (cap : Words) (i : Nat) (near : Option Nat) (s : Stack)
    (well : Well s) :
    value Blake.hashes (attempt cap i near (hide s)) =
      hideA (MerkleReadback.attempt base cap i near s) := by
  have tape : (hide s).c.tape = s.c.tape := rfl
  have cache : (hide s).duplicate = s.duplicate := rfl
  simp only [attempt,MerkleReadback.attempt,tape,show DensePaths.length base = 64 from rfl,
    show base.width = 24 from rfl]
  by_cases test : (DenseGkr.fields (s.c.tape.take 64) 64 && i < 2^24) = true
  · have hash (xs : Words) : List.ofFn (Blake.hashes.hash xs) = DenseWhir.digest xs := by
      rw [DenseWhir.digest]
    simp only [dite_eq_left test,ite_eq_left test,value,leafReply,cache,hash]
    cases s.duplicate with
    | none => exact follow_seen _ _ _ _ _ well
    | some old =>
      dsimp only
      split
      · exact follow_seen _ _ _ _ _ well
      · rfl
  · simp only [dite_eq_right test,ite_eq_right test,value,hideA]

theorem hidden_result (a : Attempt) :
    (hideA a).result = a.result.map (fun p => (p.1,hide p.2)) := by
  cases a with
  | followed xs w =>
    simp only [hideA,Attempt.result,hideWalk]
    cases w.result <;> rfl
  | _ => rfl

theorem advance_hide (ctx : Context) (q : Query) (w : Window) (data : Words) (t : Stack) :
    MerkleReadback.advanceWindow ctx q (hideW w) data (hide t) =
      (MerkleReadback.advanceWindow ctx q w data t).map hideW := by
  cases h : ctx.finalCoeffs with
  | some cs =>
    simp only [MerkleReadback.advanceWindow,h,guard,Bind.bind,pure]
    by_cases one : ctx.r.folds = 1 <;> simp only [one,↓reduceIte] <;> split <;> rfl
  | none =>
    simp only [MerkleReadback.advanceWindow,h,Bind.bind,pure]
    cases ctx.weights[q.input]? <;> rfl

theorem empty_hide (ctx : Context) (w : Window) :
    finalWindow ctx (hideW w) = hideAudit (MerkleReadback.inspect ctx [] w) := by
  by_cases test : (w.stack.saved.isEmpty && w.stack.duplicate.isNone) = true <;>
    simp only [finalWindow,MerkleReadback.inspect,hideAudit,DenseWhir.opens,
      guard,Bind.bind,pure,hideW,hide,test,↓reduceIte] <;> rfl

theorem scan_seen (ctx : Context) (hr : ctx.r = base) (qs : List Query)
    (w : Window) (well : Well w.stack) :
    value Blake.hashes (scan ctx qs (hideW w)) =
      hideAudit (MerkleReadback.inspect ctx qs w) := by
  induction qs generalizing w with
  | nil => exact empty_hide ctx w
  | cons q qs ih =>
    have hw : (hideW w).stack = hide w.stack := rfl
    simp only [scan,hw,value_next,attempt_seen ctx.cap q.tree (qs.head?.map Query.tree)
      w.stack well,hidden_result,
      MerkleReadback.inspect,hr]
    cases ha : (MerkleReadback.attempt base ctx.cap q.tree
        (qs.head?.map Query.tree) w.stack).result with
    | none => rfl
    | some p =>
      obtain ⟨data,st⟩ := p
      simp only [Option.map_some,advance_hide]
      cases next : MerkleReadback.advanceWindow ctx q w data st with
      | none => rfl
      | some u =>
        rw [MerkleReadback.attempt_result] at ha
        have wu : Well u.stack := by
          rw [CompressionStops.advanced next]
          exact DenseSavedWidth.authenticated ha well
        simp only [Option.map_some,value_next,value,ih u wu]
        all_goals rfl

theorem messages_hide (r : Audit) : messages (hideAudit r) = messages r := by
  simp only [messages,hideAudit]
  induction r.log with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.flatMap_cons,ih]
    cases p.2 <;> rfl

theorem rows_order (r : Audit) :
    r.rows = (messages r).flatMap ConcreteBlocks.ordinaryLog := by
  unfold MerkleReadback.Report.rows messages
  induction r.log with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.flatMap_append,ih]
    cases p.2 <;>
      simp only [msgs,Attempt.rows,List.flatMap_nil,List.flatMap_cons,List.append_nil,
        List.flatMap_map,MerkleReadback.internal]
    all_goals rfl

theorem fixed_stream (xs : List Words) :
    xs.flatMap (stream CompressionCaller.fixed) =
      (xs.flatMap ConcreteBlocks.ordinaryLog).map ConcreteBlocks.Entry.address := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    exact congrArg (fun ys => ys ++ (xs.flatMap ConcreteBlocks.ordinaryLog).map
      ConcreteBlocks.Entry.address)
      (CompressionCaller.Site.fixed_addresses (.ordinary x))

/-- Independent of any successful receipt. In particular the right side
can end in the rejected occurrence. -/
theorem reader (ctx : Context) (hr : ctx.r = base) (qs : List Query) (w : Window)
    (well : Well w.stack) :
    let t := scan ctx qs (hideW w)
    let r := MerkleReadback.inspect ctx qs w
    value Blake.hashes t = hideAudit r ∧
    (value Blake.hashes t).result = (DenseWhir.opens ctx qs w).map hideW ∧
    inputs Blake.hashes t = messages r ∧
    (inputs Blake.hashes t).flatMap (stream CompressionCaller.fixed) =
      r.rows.map ConcreteBlocks.Entry.address := by
  dsimp only
  have same := scan_seen ctx hr qs w well
  have seq := (scan_cost Blake.hashes ctx qs (hideW w)).1.order
  rw [same,messages_hide] at seq
  refine ⟨same,?_,seq,?_⟩
  · rw [same,hideAudit,MerkleReadback.inspect_result]
  · rw [seq,fixed_stream,rows_order]

theorem stop (ctx : Context) (hr : ctx.r = base) (q : Query) (qs : List Query) (w : Window)
    (well : Well w.stack)
    (bad : DenseWhir.authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack =
      none) :
    let t := scan ctx (q::qs) (hideW w)
    let a := MerkleReadback.attempt ctx.r ctx.cap q.tree (qs.head?.map Query.tree) w.stack
    value Blake.hashes t = ⟨[(q,hideA a)],.authentication,none⟩ ∧
    inputs Blake.hashes t = msgs a := by
  obtain ⟨same,_,seq,_⟩ := reader ctx hr (q::qs) w well
  rw [MerkleReadback.inspect_stop bad] at same seq
  refine ⟨same,?_⟩
  simpa only [messages,List.flatMap_cons,List.flatMap_nil,List.append_nil] using seq

/-- Build the successful history from the actual branches of opens.
No hit list is passed to either executable interpreter. -/
theorem read_history {ctx : Context} {qs : List Query} {w b : Window}
    (run : DenseWhir.opens ctx qs w = some b) :
    ∃ hs, DensePaths.History ctx qs w.stack b.stack hs ∧
      messages (MerkleReadback.inspect ctx qs w) =
        MerkleReadback.inputs (hs.map (MerkleReadback.visit ctx.r ctx.cap)) := by
  induction qs generalizing w with
  | nil =>
    obtain ⟨hs,steps⟩ := DensePaths.project run
    refine ⟨hs,steps,?_⟩
    have eq := (DensePaths.queries steps).1
    have empty : hs = [] := List.map_eq_nil_iff.mp eq
    rw [empty]
    all_goals rfl
  | cons q qs ih =>
    rw [MerkleReadback.opens_cons] at run
    obtain ⟨⟨data,t⟩,auth,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨z,next,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨hs,steps,seq⟩ := ih tail
    rw [CompressionStops.advanced next] at steps
    refine ⟨_,.cons auth steps,?_⟩
    simp only [MerkleReadback.inspect,MerkleReadback.attempt_result,auth,next,
      messages,MerkleReadback.Report.prepend,List.flatMap_cons,List.map_cons,
      MerkleReadback.inputs] at seq ⊢
    rw [seq,(MerkleReadback.success auth).1]
    all_goals rfl

theorem history_messages {ctx : Context} {qs : List Query} {w b : Window}
    {hs : List Hit} (run : DenseWhir.opens ctx qs w = some b)
    (hist : DensePaths.History ctx qs w.stack b.stack hs) :
    messages (MerkleReadback.inspect ctx qs w) =
      MerkleReadback.inputs (hs.map (MerkleReadback.visit ctx.r ctx.cap)) := by
  obtain ⟨ks,path,eq⟩ := read_history run
  rw [(DensePaths.unique path hist).2] at eq
  exact eq

def finish (a : Opening) (w : Window) : Point :=
  {a.fold with
    m := ⟨a.next.seed,CompressionRounds.bare w.stack.c,w.stack.c.prior⟩
    claim := Ext.add a.fold.claim w.correction
    cap := a.cap
    entries := w.entries}

def nextPoint (r : Report e) : Option Point := do
  let .ready a := r.previous.out | none
  let u ← r.auth
  let w ← u.result
  return finish a w

theorem reached {r : CompressionGate.Report e} {a : Opening}
    (go : r.out = .ready a) (h : Hashes) :
    value h (resume r) = ⟨r,some (value h (start a))⟩ ∧
    inputs h (resume r) = inputs h (start a) ∧
    nextPoint (value h (resume r)) = (value h (start a)).result.map (finish a) := by
  simp only [resume,go,value_next,value,inputs_next,inputs,List.append_nil]
  simp only [nextPoint,go,Bind.bind,pure,Option.bind_some]
  cases (value h (start a)).result <;> simp

variable {d : Data} {v : View} {u : DenseWhir.Fold} {s : Session}

def visits (s : Session) :=
  s.opening.hits.map (MerkleReadback.visit base (received s).fold.cap)

def observed (s : Session) :=
  MerkleReadback.inspect (received s).context (received s).order
    ((received s).start s.opening.y.c)

def rawSource (d : Data) := CompressionRounds.source d

theorem entry (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    (CompressionGate.report room (rawSource d) Blake.hashes).out = .ready (received s) :=
  (CompressionGate.registered room owner ok).1

theorem local_replay (ok : SessionOK d v u s) :
    value Blake.hashes (start (received s)) = hideAudit (observed s) ∧
    (value Blake.hashes (start (received s))).result = some (hideW s.opening.last) ∧
    inputs Blake.hashes (start (received s)) = MerkleReadback.inputs (visits s) := by
  let a := received s
  let w := a.start s.opening.y.c
  have good : Well w.stack := by
    intro z mem
    change z ∈ ([] : List (Nat × Words)) at mem
    simp at mem
  obtain ⟨same,result,seq,_⟩ := reader a.context rfl a.order w good
  have read : DenseWhir.opens a.context a.order w = some s.opening.last := ok.receipt.read
  rw [read] at result
  rw [history_messages read ok.receipt.history] at seq
  exact ⟨same,result,seq⟩

/-- Same caller, same original source, two distinct concrete table
baselines. Only the first one leaves seeded commitments deterministic
outside the sequence of ordinary hash requests. -/
theorem registered (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    let src := rawSource d
    let r := report room src Blake.hashes
    let vs := visits s
    r.previous = CompressionGate.report room src Blake.hashes ∧
    r.auth = some (hideAudit (observed s)) ∧
    nextPoint r = some (CompressionGate.point s.post) ∧
    words room src Blake.hashes =
      (CompressionGate.keys room src Blake.hashes).map DenseDomain.address ++
        MerkleReadback.inputs vs ∧
    addresses room src CompressionCaller.fixed =
      CompressionGate.addresses room src CompressionCaller.fixed ++
        (MerkleReadback.rows vs).map ConcreteBlocks.Entry.address := by
  dsimp only
  obtain ⟨out,order,next⟩ := reached (entry room owner ok) Blake.hashes
  obtain ⟨same,result,seq⟩ := local_replay ok
  rw [result,Option.map_some] at next
  rw [same] at out
  rw [seq] at order
  unfold report words addresses after
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [out]
  · rw [out]
  · rw [next,ok.receipt.result]
    all_goals rfl
  · rw [order]
  · rw [CompressionCaller.engine_fixed,order,fixed_stream,MerkleReadback.ordered]

theorem input_count (vs : List Visit) :
    (MerkleReadback.inputs vs).length = vs.length + MerkleReadback.parents vs := by
  induction vs with
  | nil => rfl
  | cons b bs ih =>
    simp only [MerkleReadback.inputs,MerkleReadback.Visit.inputs,List.flatMap_cons,
      List.length_append,List.length_cons,List.length_map,MerkleReadback.parents,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem cut (ok : SessionOK d v u s) :
    let vs := visits s
    MerkleReadback.Slice s.opening.y.c s.post.s.c (MerkleReadback.wire vs) ∧
    MerkleReadback.Totals vs 0 0 20992 1312 328 ∧
    vs.length = 328 ∧ MerkleReadback.reused vs = MerkleReadback.deferred vs := by
  dsimp only
  have good : Well ((received s).start s.opening.y.c).stack := by
    intro z mem
    change z ∈ ([] : List (Nat × Words)) at mem
    simp at mem
  obtain ⟨slice,tot⟩ := MerkleReadback.history ok.receipt.history good
  have clear := (MerkleReadback.clean ok.receipt.read).1
  have count := (DenseBaseError.order ok.receipt).2.1
  rw [clear,count] at tot
  have full : MerkleReadback.Totals (visits s) 0 0 20992 1312 328 := by
    change MerkleReadback.Totals (visits s) 0 0 (328 * DensePaths.length base)
      (328 * ActionReadback.leafWidth base) (328 * (MerkleReadback.multi base).toNat) at tot
    rw [show ActionReadback.leafWidth base = 4 from rfl,
      show DensePaths.length base = 64 from rfl,
      show MerkleReadback.multi base = true from rfl] at tot
    exact tot
  refine ⟨?_,full,?_,?_⟩
  · rw [ok.receipt.result]
    exact slice
  · rw [visits,List.length_map,count]
  · simpa only [Nat.zero_add] using full.stack

theorem from_replay (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (replay : DenseWhir.replay v d.challenges (ActionReadback.reference d)
      d.proof d.requests d.reads d.actions = some u) :
    let src := rawSource d
    let f := pin e Statement.hash
    let g := tableOf room CompressionCaller.fixed
    ∃ w, SessionOK d v u w ∧
      nextPoint (resultOf f (ordinary room src)) = some (CompressionGate.point w.post) ∧
      resultOf g (compressed room src) = resultOf f (ordinary room src) ∧
      (requests f (ordinary room src)).length = 389 + MerkleReadback.parents (visits w) ∧
      (requests g (compressed room src)).length = 2149 + MerkleReadback.parents (visits w) ∧
      (requests g (compressed room src)).drop 837 =
        ((MerkleReadback.rows (visits w)).map ConcreteBlocks.Entry.address).map (pack room) := by
  dsimp only
  obtain ⟨w,ok⟩ := DenseReceived.extract replay
  obtain ⟨_,_,nxt,ord,addr⟩ := registered room owner ok
  obtain ⟨_,total,count,_⟩ := cut ok
  have ready : CompressionGate.result Blake.hashes
      (CompressionGate.suffix room (rawSource d) Blake.hashes) = .ready (received w) :=
    entry room owner ok
  obtain ⟨plainN,blockN,_⟩ := CompressionGate.completed ready
  have len : (CompressionGate.addresses room (rawSource d) CompressionCaller.fixed).length =
      837 := by
    rw [CompressionGate.addresses,CompressionCaller.count_sites,
      CompressionCaller.engine_fixed,blockN]
  have plainSeq := congrArg List.length (digest_fixed room (rawSource d)).2
  rw [List.length_map,ord,List.length_append,List.length_map,plainN,input_count,count] at plainSeq
  have rows := (primitive_experiment room (rawSource d) CompressionCaller.fixed).2
  rw [addr,List.map_append] at rows
  refine ⟨w,ok,?_,concrete_agreement ..,?_,?_,?_⟩
  · rw [(digest_fixed ..).1,nxt]
  · rw [plainSeq]; omega
  · rw [rows,List.length_append,List.length_map,List.length_map,List.length_map,len,total.size]
    omega
  · have l : ((CompressionGate.addresses room (rawSource d) CompressionCaller.fixed).map
        (pack room)).length = 837 := by rw [List.length_map,len]
    rw [rows,← l,List.drop_left]

/-! Origin of a successful query frame. This proof runs on the chosen
table, without requiring that any other table gets to this point. -/

open CompressionGate (Phase Mark Ask paidDraw root delta)
open Ext (Elem)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

theorem gate_ready {h : Hashes} {p : Phase} {m : Mark}
    {k : Words → Mark → CompressionGate.Task} {a : Opening}
    (ok : CompressionGate.result h (CompressionGate.gate p m k) = .ready a) :
    ∃ l r tail, m.input.tape = l::r::tail ∧
      HashRead.passes (root h m.seed l r 0) p.bits = true ∧
      CompressionGate.result h
        (k (paidDraw h p m.seed l r).1
          ⟨(paidDraw h p m.seed l r).2,m.input.skip 2,m.prior+1+(p.extra+1)⟩) = .ready a := by
  cases t : m.input.tape with
  | nil => simp [CompressionGate.gate,t,CompressionGate.result] at ok
  | cons l rest =>
    cases rest with
    | nil => simp [CompressionGate.gate,t,CompressionGate.result] at ok
    | cons r tail =>
      cases test : HashRead.passes (root h m.seed l r 0) p.bits with
      | false =>
        rw [(CompressionGate.gate_reject h p m k t test).1] at ok
        contradiction
      | true =>
        rw [(CompressionGate.gate_pass h p m k t test).1] at ok
        exact ⟨l,r,tail,rfl,test,ok⟩

theorem frame_ready {h : Hashes} {f : CompressionGate.Frame} {m : Mark}
    {check : Words → Bool} {k : Words → Mark → CompressionGate.Task} {a : Opening}
    (ok : CompressionGate.result h (CompressionGate.frame f m check k) = .ready a) :
    ∃ xs u, CompressionGate.result h (k xs u) = .ready a := by
  simp only [CompressionGate.frame] at ok
  split at ok
  · split at ok
    · rw [CompressionGate.result] at ok
      exact ⟨_,_,ok⟩
    · simp [CompressionGate.result] at ok
  · simp [CompressionGate.result] at ok

def Origin (h : Hashes) (a : Opening) : Prop :=
  ∃ (m : Mark) (l r : Word) (tail : Words),
    m.input.tape = l::r::tail ∧
    HashRead.passes (root h m.seed l r 0) Phase.query.bits = true ∧
    a.raw = (paidDraw h .query m.seed l r).1 ∧
    a.next.seed = h.hash (Ask.fresh (paidDraw h .query m.seed l r).2).words ∧
    a.delta = delta a.next.seed ∧ a.next.input = m.input.skip 2 ∧
    a.next.prior = m.prior + 33

theorem origin_update {h : Hashes} {a : Opening} {f : Point} {b : Elem}
    (ok : CompressionGate.result h (CompressionGate.update f b) = .ready a) :
    Origin h a := by
  unfold CompressionGate.update at ok
  obtain ⟨cap,u,h₁⟩ := frame_ready ok
  obtain ⟨lo,hi,_,_,_,h₂⟩ := gate_ready h₁
  obtain ⟨xs,m,h₃⟩ := frame_ready h₂
  obtain ⟨l,r,tail,tape,pass,h₄⟩ := gate_ready h₃
  simp only [CompressionGate.correction,CompressionGate.result] at h₄
  cases h₄
  exact ⟨m,l,r,tail,tape,pass,rfl,rfl,rfl,rfl,rfl⟩

theorem origin_fold {h : Hashes} {a : Opening} {f : Point}
    (ok : CompressionGate.result h (CompressionGate.fold f) = .ready a) : Origin h a := by
  unfold CompressionGate.fold at ok
  split at ok
  · simp [CompressionGate.result] at ok
  · rw [CompressionGate.result] at ok
    obtain ⟨_,_,frame⟩ := frame_ready ok
    obtain ⟨_,_,_,_,_,gate⟩ := gate_ready frame
    exact origin_update gate

theorem origin {room : 178 ≤ e+10} {src : Source} {h : Hashes} {a : Opening}
    (go : (CompressionGate.report room src h).out = .ready a) : Origin h a := by
  change CompressionGate.result h (CompressionGate.suffix room src h) = .ready a at go
  unfold CompressionGate.suffix CompressionGate.resume at go
  cases eq : (CompressionGate.prior room src h).out with
  | complete x =>
    rw [eq] at go
    cases dec : App.decode src.owner with
    | none => simp [dec,CompressionGate.result] at go
    | some v =>
      simp only [dec,CompressionGate.start] at go
      split at go
      · obtain ⟨_,_,_,_,_,batch⟩ := gate_ready go
        exact origin_fold batch
      · simp [CompressionGate.result] at go
  | _ => simp [eq,CompressionGate.result] at go

theorem raw_length {h : Hashes} {a : Opening} (fromGate : Origin h a) :
    a.raw.length = 248 := by
  obtain ⟨m,l,r,_,_,_,raw,_⟩ := fromGate
  rw [raw,paidDraw,DenseSqueeze.sequence_length]
  all_goals rfl

theorem sampler {room : 178 ≤ e+10} {src : Source} {f : Table e} {a : Opening}
    (go : (resultOf f (ordinary room src)).previous.out = .ready a) :
    ∃ (seed : Seed) (l r : Word),
      (∀ i, i < 31 → ∀ j : Fin 8, a.raw[8*i+j.val]? =
        some (Statement.asWord (NativeSampler.DrawLayout.stream (tableHash f)
          (Statement.digest seed) (Statement.nonce l r) i j))) ∧
      a.next.seed.get = DenseLinks.block (DenseDomain.oracle f)
        (DenseLinks.rootInput seed l r) 31 ∧ a.delta = delta a.next.seed := by
  rw [(digest_experiment room src f).1,report,after,(retains ..).1] at go
  obtain ⟨m,l,r,_,_,_,raw,last,shift,_⟩ := origin go
  refine ⟨m.seed,l,r,?_,?_,shift⟩
  · intro i lt j
    rw [raw]
    exact CompressionGate.sampler_word f .query m.seed l r i j lt
  · rw [last]
    exact (CompressionGate.query_correction f m.seed l r).2

theorem ordinal (a : Opening) {q : Query} (mem : q ∈ a.order) :
    q.input < 328 ∧ q.index = DensePacking.collect (DensePacking.source a.raw) (q.input*24) 24 ∧
    q.tree = (q.index%2)*2^23 + q.index/2 ∧ q.tree < 2^24 ∧
    q.tree%2^23*2+q.tree/2^23 = q.index := by
  obtain ⟨hi,index,tree,lt,inv⟩ := DenseShuffle.indexed (xs := a.raw) mem
  exact ⟨hi,index.trans (DensePacking.agreement ..),tree,lt,inv⟩

theorem source_bit (a : Opening) {q : Query} (mem : q ∈ a.order)
    {k : Nat} (inside : k < 24) :
    let b := q.input*24+k
    1 ≤ 1+b/32 ∧ 1+b/32 ≤ 246 ∧
      q.index.testBit k = (atWord a.raw (1+b/32)).toNat.testBit (b%32) := by
  dsimp only
  obtain ⟨hi,eq,_⟩ := ordinal a mem
  refine ⟨by omega,by omega,?_⟩
  rw [eq,DensePacking.bit_at,decide_eq_true inside,Bool.true_and]
  all_goals rfl

theorem query_order (ok : SessionOK d v u s) :
    let qs := s.opening.hits.map Hit.q
    qs = (received s).order ∧ qs.length = 328 ∧
    (qs.map Query.input).Perm (List.range 328) ∧
    qs.Pairwise (fun a b => a.tree = b.tree → a.input < b.input) ∧
    Host.Tower.decode (received s).delta =
      Native.point (DenseSixCells.value DenseDispatch.concrete
        (DenseLinks.path DenseDispatch.concrete
          (DenseFramePath.request v d.challenges d.proof) 31)) := by
  have ord : s.opening.hits.map Hit.q = (received s).order :=
    (DensePaths.queries ok.receipt.history).1
  dsimp only
  rw [ord]
  obtain ⟨perm,len⟩ := CompressionGate.occurrences (received s)
  refine ⟨rfl,len,perm,DenseShuffle.stable _,?_⟩
  rw [← DenseFramePath.sample ok]
  exact ok.receipt.draw.lane

theorem challenge_bit (ok : SessionOK d v u s) {x : Hit} (mem : x ∈ s.opening.hits)
    {k : Nat} (inside : k < 24) :
    let b := x.q.input*24+k
    let i := 1+b/32
    ∃ j : Fin 8, i/8 < 31 ∧ 8*(i/8) + j.val = i ∧ i ≤ 246 ∧
      x.q.index.testBit k =
        (DenseLinks.block DenseDispatch.concrete (DenseFramePath.request v d.challenges d.proof)
          (i/8) j).toNat.testBit (b%32) := by
  have member : x.q ∈ (received s).order := by
    rw [← (query_order ok).1]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  obtain ⟨_,hi,eq⟩ := source_bit (received s) member inside
  let i := 1+(x.q.input*24+k)/32
  let j : Fin 8 := ⟨i%8,by omega⟩
  have lt : i/8 < 31 := by unfold i; omega
  have pos : 8*(i/8)+j.val = i := by change 8*(i/8)+i%8 = i; omega
  have read := DenseFramePath.words ok (i/8) lt j
  rw [pos] at read
  refine ⟨j,lt,pos,hi,?_⟩
  change x.q.index.testBit k =
    (atWord s.opening.raw i).toNat.testBit ((x.q.input*24+k)%32) at eq
  rw [eq,atWord,read]
  all_goals rfl

/-! The quantity shipped is planned from the sampled addresses alone.
The parent count includes every pop. The wire contains no bytes for
those siblings. A repeated leaf still contributes 256 bytes. -/

def shipped (a : Opening) := (DenseHeightPlan.plan a.order []).1
def position (a : Opening) := 30446 + 8 * shipped a

theorem cursor_count (ok : SessionOK d v u s) :
    s.post.s.c.pos = position (received s) ∧ shipped (received s) ≤ 6560 ∧
    s.post.s.c.prior = 89 ∧ s.post.s.history.length = 5 := by
  obtain ⟨eq,limit,_⟩ := DenseWireBase.size ok
  rw [(DenseFrameIndex.after ok).2.1] at eq
  have idx := (DenseNextCommit.clock ok).1
  refine ⟨?_,limit,idx.2.2,idx.1⟩
  change s.post.s.c.pos = 9454 + (64*328+8*shipped (received s)) at eq
  unfold position
  omega

theorem geometry (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    let a := received s
    let vs := visits s
    let ws := MerkleReadback.wire vs
    ws.length = 20992 + 8 * shipped a ∧
    MerkleReadback.parents vs = shipped a + MerkleReadback.reused vs ∧
    (d.proof.drop 9454).take ws.length = ws ∧
    s.post.s.c = ⟨position a,d.proof.drop (position a),d.requests.drop 4802,89,
      d.reads.drop 1024,d.actions.drop 17148⟩ ∧
    ∀ b ∈ vs, (d.proof.drop b.pos).take b.payload.length = b.payload := by
  dsimp only
  obtain ⟨slice,tot,_⟩ := cut ok
  have entryEq := (CompressionGate.next_cursor room owner ok).2.1
  have pos := (cursor_count ok).1
  have loc : MerkleReadback.Located d.proof s.opening.y.c := by
    rw [MerkleReadback.Located,entryEq]
  obtain ⟨data,_⟩ := MerkleReadback.Slice.absolute slice loc
  rw [entryEq] at data
  have sz : 9454 + (MerkleReadback.wire (visits s)).length = position (received s) := by
    rw [← pos,slice.2,entryEq]
    all_goals rfl
  have width : (MerkleReadback.wire (visits s)).length = 20992 + 8 * shipped (received s) := by
    unfold position at sz
    omega
  refine ⟨width,?_,data,?_,?_⟩
  · have balance := tot.consumption
    omega
  · rw [slice.2,entryEq]
    simp only [DenseGkr.Cursor.skip,List.drop_drop,sz]
  · have well : Well ((received s).start s.opening.y.c).stack := by
      intro z mem
      change z ∈ ([] : List (Nat × Words)) at mem
      simp at mem
    exact MerkleReadback.located_hits ok.receipt.history well loc

theorem byte_cut (xs : Words) (n : Nat) (hn : n ≤ xs.length) :
    (bytesOf xs).drop (n*4) = bytesOf (xs.drop n) ∧
    (bytesOf xs).take (n*4) = bytesOf (xs.take n) := by
  have split : bytesOf xs = bytesOf (xs.take n) ++ bytesOf (xs.drop n) := by
    simp only [bytesOf,← List.flatMap_append,List.take_append_drop]
  have sz : (bytesOf (xs.take n)).length = n*4 := by
    rw [CompressionCapture.byte_width,List.length_take,Nat.min_eq_left hn]
  rw [split,← sz,List.drop_left,List.take_left]
  exact ⟨rfl,rfl⟩

theorem bytes (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    let n := shipped (received s)
    let tape := MerkleReadback.wire (visits s)
    let bs := ((bytesOf d.proof).drop 37816).take (83968 + 32*n)
    bs = bytesOf tape ∧ wordsOf bs = some tape ∧
    (bytesOf tape).length = 83968 + 32*n ∧
    4*s.post.s.c.pos = 121784 + 32*n := by
  dsimp only
  obtain ⟨width,_,data,_,_⟩ := geometry room owner ok
  have len := congrArg List.length data
  rw [List.length_take] at len
  have enough : (MerkleReadback.wire (visits s)).length ≤ (d.proof.drop 9454).length :=
    by omega
  have skip : (bytesOf d.proof).drop 37816 = bytesOf (d.proof.drop 9454) :=
    (byte_cut d.proof 9454 (CompressionGate.next_cursor room owner ok).1).1
  have read := (byte_cut _ _ enough).2
  rw [data,width,show (20992 + 8 * shipped (received s))*4 =
    83968 + 32 * shipped (received s) by omega] at read
  rw [skip,read]
  refine ⟨rfl,words_bytes _,?_,?_⟩
  · rw [CompressionCapture.byte_width,width]; omega
  · rw [(cursor_count ok).1,position]; omega

theorem leaf_rows {xs : Words} (sz : xs.length = 64) (j : Nat) (lt : j < 4) :
    let r := ConcreteBlocks.row WorkQuantum.initial xs j
    (bytesOf xs).length = 256 ∧ (ConcreteBlocks.ordinaryLog xs).length = 4 ∧
    (ConcreteBlocks.ordinaryLog xs)[j]? = some r ∧
    r.ordinal = j ∧ r.used = 16 ∧ r.bytes = 64*(j+1) ∧
    r.address.2.2.1.val = 64*(j+1) ∧ (r.isLast = true ↔ j = 3) ∧
    ∀ k : Fin 16, r.address.2.1 k = Statement.encode (xs[16*j+k.val]?.getD 0) := by
  have size : ConcreteBlocks.count xs = 4 := by rw [ConcreteBlocks.count,sz]; decide
  have hj : j < ConcreteBlocks.count xs := by rw [size]; exact lt
  obtain ⟨ord,_,last,used,bs,ctr,_⟩ := ConcreteBlocks.row_control WorkQuantum.initial xs j hj
  have ending : ConcreteBlocks.stop xs j = 16*(j+1) := by
    rw [ConcreteBlocks.stop,sz,Nat.min_eq_left (by omega)]
  dsimp only
  refine ⟨?_,?_,ConcreteBlocks.timeline_at _ _ _ hj,ord,?_,?_,?_,?_,
    ConcreteBlocks.row_lane _ _ _⟩
  · rw [CompressionCapture.byte_width,sz]
  · rw [ConcreteBlocks.ordinaryLog,ConcreteBlocks.timeline_length,size]
  · rw [used,ConcreteBlocks.width,ending]; omega
  · rw [bs,ending]; omega
  · rw [ctr,ending]; omega
  · rw [last,size]; omega

theorem hit_bytes (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) (x : Hit) (mem : x ∈ s.opening.hits) :
    let b := MerkleReadback.visit base (received s).fold.cap x
    (d.proof.drop b.pos).take 64 = b.data ∧ b.data.length = 64 ∧
    (bytesOf b.data).length = 256 ∧
    (x.next = some x.q.tree → b.stop = .duplicate ∧ b.nodes = [] ∧
      b.rows = ConcreteBlocks.ordinaryLog b.data ∧
      x.after.duplicate = some (x.q.tree,DenseWhir.digest b.data)) := by
  have valid := (DensePaths.queries ok.receipt.history).2 x mem
  let b := MerkleReadback.visit base (received s).fold.cap x
  have read := (geometry room owner ok).2.2.2.2 b (List.mem_map.mpr ⟨x,mem,rfl⟩)
  have rep := MerkleReadback.no_ascent valid (by change 32 ≤ 328; decide)
  unfold DensePaths.Hit.checked at valid
  obtain ⟨eq,_,_,enough⟩ := DensePathWidth.authenticated valid
  have len : b.data.length = 64 := by
    change x.data.length = 64
    rw [eq,List.length_take,Nat.min_eq_left (by omega)]
    all_goals rfl
  refine ⟨?_,len,(leaf_rows len 0 (by decide)).1,rep⟩
  change (d.proof.drop b.pos).take 64 = b.data
  have z := congrArg (List.take 64) read
  rw [List.take_take,Nat.min_eq_left (by
    rw [MerkleReadback.Visit.payload,List.length_append,len]; omega)] at z
  rw [z,MerkleReadback.Visit.payload,← len,List.take_left]

/-! Allow any original history to precede the verifier. Its return is
kept even on a missing submission. Only the keys the history actually
asked are old. Each new verifier request still occurs in the raw bill. -/

open CompressionRounds (inspect inspect_next inspect_final cut_full cut_zero cut_repeat)

theorem ordinary_next (room : 178 ≤ e+10) (src : Source) (f : Table e) (i : Nat) :
    let t := ordinary room src
    let past := ((requests f t).take i).map f
    match (words room src (CompressionCaller.ideal f))[i]? with
    | none => inspect t past = .stopped (report room src (CompressionCaller.ideal f))
    | some xs => ∃ q, inspect t past = .ask q ∧ DenseDomain.address q = xs := by
  dsimp only
  have step := inspect_next f (ordinary room src) i
  rw [(digest_experiment room src f).1] at step
  rw [← (digest_experiment room src f).2,List.getElem?_map]
  cases hit : (requests f (ordinary room src))[i]? with
  | none => rw [hit] at step; exact step
  | some q => rw [hit] at step; exact ⟨q,step,rfl⟩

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
    let t := ordinary room src
    let ds := (requests f t).map f
    let bs := (addresses room src F).map F
    (inspect t ds = .stopped (report room src (CompressionCaller.ideal f)) ∧
      ∀ x xs, inspect t (ds ++ x::xs) = .extra) ∧
    (inspect (compressed room src) bs = .stopped (report room src (engine F)) ∧
      ∀ x xs, inspect (compressed room src) (bs ++ x::xs) = .extra) := by
  have a := inspect_final f (ordinary room src)
  have b := inspect_final (tableOf room F) (compressed room src)
  rw [(digest_experiment room src f).1] at a
  have read : tableOf room F ∘ pack room = F := funext (CompressionRounds.lookup_pack room F)
  rw [(primitive_experiment room src F).1,(primitive_experiment room src F).2,
    List.map_map,read] at b
  exact ⟨a,b⟩

theorem repeated (baseline f : Table e) (t : Calls e A)
    (pre : List (Key e)) (q : Key e) (tail : List (Key e))
    (atCut : requests f t = pre ++ q :: tail) (old : q ∈ pre) :
    inspect t (pre.map f) = .ask q ∧
    CompressionRounds.cut baseline f t (pre.length+1) =
      CompressionRounds.cut baseline f t pre.length :=
  ⟨(CompressionRounds.repeat_visit f t pre q tail atCut old).1,
    cut_repeat baseline f t pre q tail atCut old⟩

def joint (pre : Calls e A) (submit : A → Option Source)
    (run : Source → Calls e (Report e)) : Calls e (A × Option (Report e)) :=
  attach pre fun z =>
    match submit z with
    | none => Calls.stop (z,none)
    | some src => attach (run src) fun out => Calls.stop (z,some out)

theorem absent (pre : Calls e A) (submit : A → Option Source)
    (run : Source → Calls e (Report e)) (f : Table e)
    (miss : submit (resultOf f pre) = none) :
    resultOf f (joint pre submit run) = (resultOf f pre,none) ∧
    requests f (joint pre submit run) = requests f pre := by
  unfold joint
  rw [(attach_run ..).1,(attach_run ..).2,miss]
  simp [requests,resultOf]

theorem submitted (pre : Calls e A) (submit : A → Option Source)
    (run : Source → Calls e (Report e)) (f : Table e) {src : Source}
    (go : submit (resultOf f pre) = some src) :
    resultOf f (joint pre submit run) = (resultOf f pre,some (resultOf f (run src))) ∧
    requests f (joint pre submit run) = requests f pre ++ requests f (run src) := by
  unfold joint
  rw [(attach_run ..).1,(attach_run ..).2,go]
  have z := attach_run f (run src) (fun out =>
    Calls.stop (resultOf f pre,some out))
  simp only [z.1,z.2,requests,resultOf,List.append_nil,and_self]


theorem earlier_visit (pre : Calls e A) (submit : A → Option Source)
    (run : Source → Calls e (Report e)) (f baseline : Table e) {src : Source}
    (go : submit (resultOf f pre) = some src) {ks rest : List (Key e)} {k : Key e}
    (atKey : requests f (run src) = ks ++ k::rest)
    (old : k ∈ requests f pre ∨ k ∈ ks) :
    let t := joint pre submit run
    let past := requests f pre ++ ks
    inspect t (past.map f) = .ask k ∧
    CompressionRounds.cut baseline f t (past.length+1) =
      CompressionRounds.cut baseline f t past.length := by
  have seq := (submitted pre submit run f go).2
  rw [atKey,← List.append_assoc] at seq
  exact repeated baseline f _ _ _ _ seq (List.mem_append.mpr old)

theorem endpoints (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    let t := ordinary room src
    let b := compressed room src
    let fixed := tableOf room CompressionCaller.fixed
    resultOf (CompressionRounds.cut (pin e Statement.hash) f t 0) t =
      report room src Blake.hashes ∧
    resultOf (CompressionRounds.cut fixed g b 0) b = report room src Blake.hashes ∧
    resultOf (CompressionRounds.cut (pin e Statement.hash) f t 6949) t =
      report room src (CompressionCaller.ideal f) ∧
    resultOf (CompressionRounds.cut fixed g b 8709) b =
      report room src (engine (port room g)) := by
  dsimp only
  obtain ⟨a,b⟩ := bounds room src f g
  rw [cut_zero,cut_zero,cut_full _ _ _ _ a,cut_full _ _ _ _ b,
    concrete_agreement,(digest_fixed room src).1,(digest_experiment room src f).1,
    (compression_experiment room src g).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The pointwise first-change argument of CompressionGate, here for the extended report. -/
def Changed (test : Report e → Prop) (baseline f : Table e)
    (t : Calls e (Report e)) (i : Nat) :=
  ¬ (test (resultOf (CompressionRounds.cut baseline f t i) t) ↔ test (resultOf (CompressionRounds.cut baseline f t (i+1)) t))

theorem crossing (test : Report e → Prop) (baseline f : Table e) (t : Calls e (Report e))
    (different : ¬ (test (resultOf baseline t) ↔ test (resultOf f t))) :
    ∃ pre q tail, requests f t = pre ++ q :: tail ∧
      inspect t (pre.map f) = .ask q ∧ q ∉ pre ∧ f q ≠ baseline q ∧
      Changed test baseline f t pre.length := by
  have hit : ∃ i, i < (requests f t).length ∧ Changed test baseline f t i := by
    by_contra no
    have same (n : Nat) (le : n ≤ (requests f t).length) :
        test (resultOf baseline t) ↔ test (resultOf (CompressionRounds.cut baseline f t n) t) := by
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
  have unequal : CompressionRounds.cut baseline f t (pre.length+1) ≠ CompressionRounds.cut baseline f t pre.length := by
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

/-! Rust's finite stack. At each still reachable height the pending
child, if any, is a left sibling of this index. The invariant covers
short and rejected paths, since the capacity argument is made before
the sibling or cap is inspected. -/

inductive Fits : Nat → Nat → Nat → List Nat → Prop where
  | top (l i : Nat) : Fits 0 l i []
  | free {n l i : Nat} {st : List Nat} :
      Fits n (l+1) (i/2) st → Fits (n+1) l i st
  | held {n l i : Nat} {st : List Nat} :
      i%2 = 1 → Fits n (l+1) (i/2) st → Fits (n+1) l i (l::st)

theorem Fits.empty (n l i : Nat) : Fits n l i [] := by
  induction n generalizing l i with
  | zero => exact .top l i
  | succ n ih => exact .free (ih _ _)

theorem Fits.size {n l i : Nat} {st : List Nat} (fit : Fits n l i st) :
    st.length ≤ n ∧ ∀ j ∈ st, l ≤ j := by
  induction fit with
  | top => simp
  | free _ ih =>
    refine ⟨Nat.le_succ_of_le ih.1,fun j hj => ?_⟩
    exact Nat.le_of_succ_le (ih.2 j hj)
  | held _ _ ih =>
    refine ⟨Nat.succ_le_succ ih.1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih.2 j mem)

def pop (l i : Nat) (st : List Nat) := i%2 == 1 && st.head? == some l

theorem Fits.up {n l i : Nat} {st : List Nat} (fit : Fits (n+1) l i st) :
    Fits n (l+1) (i/2) (if pop l i st then st.tail else st) := by
  cases fit with
  | free h =>
    have no : st.head? ≠ some l := by
      intro eq
      cases st with
      | nil => contradiction
      | cons j js =>
        have same : j = l := Option.some.inj eq
        have bound := h.size.2 j List.mem_cons_self
        omega
    simpa [pop,no] using h
  | held odd h => simpa [pop,odd] using h

theorem Fits.lift {n l i : Nat} {st : List Nat} (fit : Fits n l (i/2^l) st) :
    Fits (n+l) 0 i st := by
  induction l generalizing n with
  | zero => simpa using fit
  | succ l ih =>
    have half : i/2^(l+1) = i/2^l/2 := by rw [Nat.div_div_eq_div_mul,pow_succ]
    rw [half] at fit
    rw [show n+(l+1) = n+1+l by omega]
    exact ih (n := n+1) (.free fit)

def Aligned : Option Nat → List Nat → Prop
  | none,st => st = []
  | some i,st => Fits 20 0 i st

def Safe (near : Option Nat) : Nat → Nat → Nat → List Nat → Prop
  | 0,_,_,st => st = []
  | n+1,l,i,st =>
    if DensePaths.defer true near l i then st.length < 20
    else Safe near n (l+1) (i/2) (if pop l i st then st.tail else st)

theorem height_path (near : Option Nat) {n l i : Nat} {st : List Nat}
    (depth : n+l = 20) (fit : Fits n l i st) :
    Safe near n l i st ∧
    Aligned near (DenseHeightPlan.path near n l i st).2 := by
  induction n generalizing l i st with
  | zero =>
    cases fit
    cases near with
    | none => exact ⟨rfl,rfl⟩
    | some j => exact ⟨rfl,Fits.empty 20 0 j⟩
  | succ n ih =>
    rw [Safe,DenseHeightPlan.path]
    split
    · rename_i yes
      cases near with
      | none => simp [DensePaths.defer] at yes
      | some j =>
        simp only [DensePaths.defer,Option.map_some,Bool.and_true,Bool.and_eq_true,
          decide_eq_true_eq,beq_iff_eq,Option.some.injEq] at yes
        have even : i%2 = 0 := yes.1
        have step : j/2^l = i+1 := yes.2
        cases fit with
        | held odd _ => omega
        | free h =>
          have lower := h.size.1
          refine ⟨by omega,?_⟩
          have right : Fits (n+1) l (j/2^l) (l::st) := by
            rw [step]
            apply Fits.held (by omega)
            rw [show (i+1)/2 = i/2 by omega]
            exact h
          have next := right.lift
          rw [depth] at next
          exact next
    · have rest := ih (l := l+1) (i := i/2) (by omega) fit.up
      unfold pop at rest ⊢
      split <;> rename_i cond
      · rw [ite_eq_left cond] at rest
        exact rest
      · rw [ite_eq_right cond] at rest
        exact rest

def SafeOne (i : Nat) (near : Option Nat) (st : List Nat) :=
  if near == some i then True else Safe near 20 0 i st

theorem one_safe {i : Nat} {st : List Nat} (near : Option Nat) (fit : Fits 20 0 i st) :
    SafeOne i near st ∧ Aligned near (DenseHeightPlan.one i near st).2 := by
  unfold SafeOne DenseHeightPlan.one
  split
  · rename_i yes
    rw [beq_iff_eq] at yes
    subst near
    exact ⟨trivial,fit⟩
  · exact height_path near rfl fit

open DensePathWidth (heights)

theorem read_cache {st t : Stack} {l i : Nat} {v : Words}
    (read : DensePaths.read true l i st = some (v,t)) : t.duplicate = st.duplicate := by
  unfold DensePaths.read at read
  split at read
  · cases eq : st.saved with
    | nil => simp [eq] at read
    | cons x xs =>
      simp only [eq,pure] at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      rfl
  · simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,out⟩ := read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj out)
    rfl

theorem path_cache {cap d : Words} {near : Option Nat} {n l i : Nat} {st t : Stack}
    (path : DenseWhir.path cap true near n l i d st = some t) :
    t.duplicate = st.duplicate := by
  induction n generalizing l i d st with
  | zero =>
    rw [DenseWhir.path] at path
    split at path <;> cases path
    rfl
  | succ n ih =>
    rw [DensePaths.recurse] at path
    split at path
    · cases path
      rfl
    · obtain ⟨⟨v,z⟩,read,tail⟩ := Option.bind_eq_some_iff.mp path
      exact (ih tail).trans (read_cache read)

theorem pending {cap data : Words} {near : Option Nat} {i : Nat} {st t : Stack}
    (hit : DenseWhir.authenticate base cap i near st = some (data,t)) :
    t.duplicate = if near == some i then some (i,DenseWhir.digest data) else none := by
  have done := (MerkleReadback.success hit).2
  simp only [MerkleReadback.ascent,show MerkleReadback.multi base = true from rfl,
    Bool.true_and] at done
  split at done
  · rename_i same
    rw [ite_eq_left same]
    cases done
    rfl
  · rename_i diff
    rw [ite_eq_right diff]
    rw [MerkleReadback.walk_result] at done
    exact path_cache done

/-- A reached occurrence, with the original lookahead. The last step
makes no assumption on the current leaf, even that it is present. -/
inductive Reached (a : Opening) : List Query → Stack → Option Nat → Prop where
  | initial : Reached a a.order (a.start (cursor a)).stack none
  | move {q : Query} {qs : List Query} {st t : Stack} {prev : Option Nat} {xs : Words} :
      Reached a (q::qs) st prev →
      DenseWhir.authenticate base a.fold.cap q.tree (qs.head?.map Query.tree) st =
        some (xs,t) →
      Reached a qs t (some q.tree)

def Expected (prev near : Option Nat) :=
  if near == prev then prev else none

theorem reachable {a : Opening} {qs : List Query} {st : Stack} {prev : Option Nat}
    (seen : Reached a qs st prev) :
    Aligned (qs.head?.map Query.tree) (heights st) ∧
    st.duplicate.map Prod.fst = Expected prev (qs.head?.map Query.tree) ∧ Well st := by
  induction seen with
  | initial =>
    refine ⟨?_,?_,?_⟩
    · cases a.order.head?.map Query.tree with
      | none => rfl
      | some i => exact Fits.empty 20 0 i
    · simp [Expected,CompressionGate.Opening.start]
    · intro z mem
      change z ∈ ([] : List (Nat × Words)) at mem
      simp at mem
  | @move q qs st t prev xs _ hit ih =>
    have f : Fits 20 0 q.tree (heights st) := ih.1
    have safe := (one_safe (qs.head?.map Query.tree) f).2
    have eq : heights t =
        (DenseHeightPlan.one q.tree (qs.head?.map Query.tree) (heights st)).2 :=
      (DensePathWidth.authenticated hit).2.2.1
    refine ⟨by rw [eq]; exact safe,?_,DenseSavedWidth.authenticated hit ih.2.2⟩
    rw [pending hit,Expected]
    split <;> rfl

theorem before_leaf {a : Opening} {q : Query} {qs : List Query} {st : Stack} {prev : Option Nat}
    (seen : Reached a (q::qs) st prev) :
    SafeOne q.tree (qs.head?.map Query.tree) (heights st) ∧
    st.duplicate.map Prod.fst = (if prev == some q.tree then some q.tree else none) ∧
    Well st := by
  obtain ⟨fit,old,well⟩ := reachable seen
  refine ⟨(one_safe _ fit).1,?_,well⟩
  rw [old]
  change Expected prev (some q.tree) = _
  by_cases eq : prev = some q.tree
  · subst prev
    simp [Expected]
  · simp [Expected,eq,Ne.symm eq]

theorem end_stack {a : Opening} {st : Stack} {prev : Option Nat}
    (seen : Reached a [] st prev) : st.saved = [] ∧ st.duplicate = none := by
  obtain ⟨empty,old,_⟩ := reachable seen
  change st.saved.map Prod.fst = [] at empty
  refine ⟨List.map_eq_nil_iff.mp empty,?_⟩
  change st.duplicate.map Prod.fst = Expected prev none at old
  cases prev <;> simp [Expected] at old <;> exact old

theorem coefficient (a : Opening) {q : Query} (mem : q ∈ a.order) :
    ∃ w, a.context.weights[q.input]? = some w ∧
      Host.Tower.decode w = Host.Tower.decode a.delta ^ (q.input+2) := by
  have hi : q.input < base.queries := (ordinal a mem).1
  have h : q.input < (DenseShift.weights a.delta base.queries).size := by
    simp only [DenseShift.weights,List.size_toArray,List.length_drop,Whir.power_count,
      Nat.add_sub_cancel_right]
    exact hi
  exact ⟨_,Array.getElem?_eq_getElem h,DenseShift.weight hi (Array.getElem?_eq_getElem h)⟩

theorem correction (a : Opening) {q : Query} (mem : q ∈ a.order)
    (w : Window) (data : Words) (st : Stack) :
    ∃ z, MerkleReadback.advanceWindow a.context q w data st = some z ∧ z.stack = st := by
  obtain ⟨coeff,h,_⟩ := coefficient a mem
  simp only [MerkleReadback.advanceWindow,show a.context.finalCoeffs = none from rfl,
    Bind.bind,pure,h,Option.bind_some]
  exact ⟨_,rfl,rfl⟩

/-- This prefix is determined by the *actual* successful authentications
and corrections. It includes the suffix in the index to avoid replacing
the last successful occurrence's lookahead with none. -/
inductive Prefix (a : Opening) :
    List Query → Window → Option Nat → List (Query × Attempt) → Prop where
  | initial : Prefix a a.order (a.start (cursor a)) none []
  | advance {q : Query} {qs : List Query} {w z : Window} {prev : Option Nat}
      {pre : List (Query × Attempt)} {xs : Words} {st : Stack} :
      Prefix a (q::qs) w prev pre →
      DenseWhir.authenticate base a.fold.cap q.tree (qs.head?.map Query.tree) w.stack =
        some (xs,st) →
      MerkleReadback.advanceWindow a.context q w xs st = some z →
      Prefix a qs z (some q.tree) (pre ++ [(q,MerkleReadback.attempt base a.fold.cap
        q.tree (qs.head?.map Query.tree) w.stack)])

def observedWindow (a : Opening) :=
  MerkleReadback.inspect a.context a.order (a.start (cursor a))

theorem prefix_invariant {a : Opening} {qs : List Query} {w : Window} {prev : Option Nat}
    {pre : List (Query × Attempt)} (p : Prefix a qs w prev pre) :
    a.order = pre.map Prod.fst ++ qs ∧ Reached a qs w.stack prev ∧
    (observedWindow a).log = pre ++ (MerkleReadback.inspect a.context qs w).log ∧
    (observedWindow a).reason = (MerkleReadback.inspect a.context qs w).reason ∧
    (observedWindow a).result = (MerkleReadback.inspect a.context qs w).result := by
  induction p with
  | initial => exact ⟨rfl,.initial,rfl,rfl,rfl⟩
  | @advance q qs w z prev pre xs st _ auth step ih =>
    obtain ⟨order,arrived,log,reason,result⟩ := ih
    have ready : DenseWhir.authenticate a.context.r a.context.cap q.tree
        (qs.head?.map Query.tree) w.stack = some (xs,st) := auth
    simp only [MerkleReadback.inspect,MerkleReadback.attempt_result,ready,step,
      MerkleReadback.Report.prepend] at log reason result
    refine ⟨?_,?_,?_,reason,result⟩
    · rw [order,List.map_append,List.append_assoc]
      all_goals rfl
    · rw [CompressionStops.advanced step]
      exact .move arrived auth
    · rw [log,List.append_assoc]
      all_goals rfl

/-- In the base window the only possible modeled failure is an attempted
authentication. Both the original query ordinal and the attempted log
are retained. The verifier's model may encounter an encoding boundary. -/
theorem failure_at {a : Opening} (failed : (observedWindow a).result = none)
    {qs : List Query} {w : Window} {prev : Option Nat} {pre : List (Query × Attempt)}
    (p : Prefix a qs w prev pre) :
    ∃ (q : Query) (rest : List Query) (z : Window) (last : Option Nat)
        (done : List (Query × Attempt)),
      Prefix a (q::rest) z last done ∧ q.input < 328 ∧
      DenseWhir.authenticate base a.fold.cap q.tree (rest.head?.map Query.tree)
        z.stack = none ∧
      observedWindow a = ⟨done ++ [(q,MerkleReadback.attempt base a.fold.cap
        q.tree (rest.head?.map Query.tree) z.stack)],.authentication,none⟩ := by
  induction qs generalizing w prev pre with
  | nil =>
    obtain ⟨_,reachedEnd,_,_,eq⟩ := prefix_invariant p
    obtain ⟨empty,clear⟩ := end_stack reachedEnd
    rw [eq,MerkleReadback.inspect_result] at failed
    simp [DenseWhir.opens,empty,clear] at failed
  | cons q qs ih =>
    obtain ⟨order,_,log,reason,_⟩ := prefix_invariant p
    have mem : q ∈ a.order := by rw [order]; exact List.mem_append.mpr (.inr List.mem_cons_self)
    cases hit : DenseWhir.authenticate a.context.r a.context.cap q.tree
        (qs.head?.map Query.tree) w.stack with
    | none =>
      rw [MerkleReadback.inspect_stop hit] at log reason
      refine ⟨q,qs,w,prev,pre,p,(ordinal a mem).1,hit,?_⟩
      exact (show observedWindow a =
        ⟨(observedWindow a).log,(observedWindow a).reason,(observedWindow a).result⟩
        from rfl).trans (by rw [log,reason,failed]; all_goals rfl)
    | some pair =>
      obtain ⟨data,st⟩ := pair
      obtain ⟨z,step,_⟩ := correction a mem w data st
      exact ih (.advance p hit step)

theorem rejected {a : Opening} (failed : (value Blake.hashes (start a)).result = none) :
    ∃ (q : Query) (rest : List Query) (w : Window) (prev : Option Nat)
        (done : List (Query × Attempt)),
      Prefix a (q::rest) w prev done ∧ q.input < 328 ∧
      DenseWhir.authenticate base a.fold.cap q.tree (rest.head?.map Query.tree) w.stack =
        none ∧
      let last := MerkleReadback.attempt base a.fold.cap q.tree
        (rest.head?.map Query.tree) w.stack
      (value Blake.hashes (start a)).reason = .authentication ∧
      inputs Blake.hashes (start a) =
        done.flatMap (fun p => msgs p.2) ++ msgs last := by
  have well := (reachable (Reached.initial (a := a))).2.2
  have eq : value Blake.hashes (start a) = hideAudit (observedWindow a) :=
    scan_seen a.context rfl a.order (a.start (cursor a)) well
  have no : (observedWindow a).result = none := by
    rw [eq,hideAudit] at failed
    exact Option.map_eq_none_iff.mp failed
  obtain ⟨q,rest,w,prev,done,p,hi,bad,log⟩ := failure_at no (Prefix.initial (a := a))
  have seq : inputs Blake.hashes (start a) = messages (value Blake.hashes (start a)) :=
    (scan_cost Blake.hashes a.context a.order (a.start (cursor a))).1.order
  rw [eq,messages_hide,log] at seq
  refine ⟨q,rest,w,prev,done,p,hi,bad,?_,?_⟩
  · rw [eq,log]; all_goals rfl
  · simpa only [messages,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using seq

/-! The first request outside the two programs. This is a boundary
statement only. No later hash has been charged in this segment. -/

theorem next_request (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) :
    let n := position (received s)
    let xs := (d.proof.drop n).take 18
    let seed := Blake.hashes.chain s.post.s.seed xs
    (d.requests.drop 4802).take 14 = DenseWhir.record n s.post.claim ∧
    (d.actions.drop 17148).take 29 =
      DenseQuerySender.earlierFrame 89 18 (List.ofFn s.post.s.seed) xs ∧
    xs.length = 18 ∧ xs.all canonical = true ∧
    ∃ lo hi tail, d.proof.drop (n+18) = lo :: hi :: tail ∧
      HashRead.passes (Statement.workSeed seed lo hi 0) 19 = true ∧
      u.s.history.reverse[5]? = some ⟨List.ofFn seed,lo,hi,19⟩ := by
  obtain ⟨g,b,bs,xs,seed,obs⟩ := DenseNextCommit.scheduled ok
  obtain ⟨lo,hi,tail,tape,answer,job⟩ := obs.slot
  obtain ⟨body,len,canon⟩ := obs.draw.words
  have call := obs.call
  have action := obs.action
  have pass := obs.draw.work
  rw [answer] at pass
  have clock := (geometry room owner ok).2.2.2.1
  rw [clock] at call body action tape
  rw [body] at len canon action pass job
  simp only [List.drop_drop] at tape
  exact ⟨call,action,len,canon,lo,hi,tail,tape,pass,job⟩

/-! Raw request accounting for concrete runs too, including pre-reader
failures. The address stream retains every occurrence. -/

theorem fixed_bill (room : 178 ≤ e+10) (src : Source) :
    (requests (pin e Statement.hash) (ordinary room src)).length =
      ordinaryBill room src Blake.hashes ∧
    (requests (tableOf room CompressionCaller.fixed) (compressed room src)).length =
      compressionBill room src Blake.hashes := by
  have len := congrArg List.length (digest_fixed room src).2
  rw [List.length_map,measured] at len
  refine ⟨len,?_⟩
  rw [(primitive_experiment ..).2,List.length_map,measured_blocks,
    CompressionCaller.engine_fixed]

theorem visit_position (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (ok : SessionOK d v u s) {pre post : List Visit} {b : Visit}
    (here : visits s = pre ++ b::post) :
    let allRows := addresses room (rawSource d) CompressionCaller.fixed
    let offset := 837 + (MerkleReadback.rows pre).length
    (allRows.drop offset).take b.rows.length = b.rows.map ConcreteBlocks.Entry.address := by
  have eq := (registered room owner ok).2.2.2.2
  have ready : CompressionGate.result Blake.hashes
      (CompressionGate.suffix room (rawSource d) Blake.hashes) = .ready (received s) :=
    entry room owner ok
  have len : (CompressionGate.addresses room (rawSource d) CompressionCaller.fixed).length =
      837 := by
    rw [CompressionGate.addresses,CompressionCaller.count_sites,
      CompressionCaller.engine_fixed,(CompressionGate.completed ready).2.1]
  dsimp only
  rw [eq,here,← List.drop_drop,← len,List.drop_left,← List.map_drop,← List.map_take,
    MerkleReadback.chronological]

theorem same_leaf (F : Primitive) (b c : Visit) (eq : b.data = c.data) :
    stream F b.data = stream F c.data ∧
    (stream F b.data ++ stream F c.data).length = 2 * ConcreteBlocks.count b.data := by
  rw [eq,List.length_append,stream,CompressionCaller.stream_length,ConcreteBlocks.schedule_length]
  exact ⟨rfl,by omega⟩

theorem repeated_block (room : 178 ≤ e+10) (src : Source) (F : Primitive)
    {pre tail : List Address} {q : Address}
    (splitAt : addresses room src F = pre ++ q::tail) (old : q ∈ pre) :
    let t := compressed room src
    let f := tableOf room F
    let fixed := tableOf room CompressionCaller.fixed
    inspect t (pre.map F) = .ask (pack room q) ∧
    CompressionRounds.cut fixed f t (pre.length+1) =
      CompressionRounds.cut fixed f t pre.length := by
  have seq := (primitive_experiment room src F).2
  rw [splitAt,List.map_append,List.map_cons] at seq
  have step := repeated (tableOf room CompressionCaller.fixed) (tableOf room F)
    (compressed room src) (pre.map (pack room)) (pack room q) (tail.map (pack room))
    seq (List.mem_map.mpr ⟨q,old,rfl⟩)
  have read : tableOf room F ∘ pack room = F := funext (CompressionRounds.lookup_pack room F)
  rw [List.map_map,read,List.length_map] at step
  exact step

/-- Successful and failed continuations are selected independently on
the original row. The old log survives even when no opening is started. -/
theorem population {Ω : Type} (room : 178 ≤ e+10) (src : Ω → Source)
    (f g : Ω → Table e) (w : Ω) :
    (requests (f w) (ordinary room (src w))).length =
      ordinaryBill room (src w) (CompressionCaller.ideal (f w)) ∧
    (requests (g w) (compressed room (src w))).length =
      compressionBill room (src w) (engine (port room (g w))) ∧
    (resultOf (f w) (ordinary room (src w))).previous =
      resultOf (f w) (CompressionGate.ordinary room (src w)) ∧
    (resultOf (g w) (compressed room (src w))).previous =
      resultOf (g w) (CompressionGate.compressed room (src w)) := by
  obtain ⟨a,b⟩ := charged room (src w) (f w) (g w)
  rw [(digest_experiment room (src w) (f w)).1,(compression_experiment room (src w) (g w)).1,
    (CompressionGate.digest_experiment ..).1,(CompressionGate.compression_experiment ..).1]
  exact ⟨a,b,(retains ..).1,(retains ..).1⟩

/-! Successful cursors in both table experiments. These lemmas require
no agreement with a concrete pass. Even an adversarial answering table
cannot move a completed cursor to a different width for that order. -/

theorem climb_width (h : Hashes) {cap d : Words} {near : Option Nat}
    {n l i : Nat} {s t : Stack}
    (ok : (value h (walk cap near n l i d s)).result = some t) :
    let a := DensePathWidth.path true near n l i (heights s)
    t.c = s.c.skip (8*a.1) ∧ heights t = a.2 ∧ 8*a.1 ≤ s.c.tape.length := by
  induction n generalizing l i d s with
  | zero =>
    have done : DenseWhir.path cap true near 0 l i d s = some t := ok
    exact DensePathWidth.path_width done
  | succ n ih =>
    rw [walk] at ok
    rw [DensePathWidth.unfoldPath]
    split at ok
    · rename_i save
      rw [ite_eq_left save]
      simp only [value,Option.some.injEq] at ok
      subst t
      simp [heights,DenseGkr.Cursor.skip]
    · rename_i no
      rw [ite_eq_right no]
      cases read : DensePaths.read true l i s with
      | none => simp [read,value] at ok
      | some pair =>
        obtain ⟨v,z⟩ := pair
        simp only [read] at ok
        split at ok
        · simp only [value,value_next,MerkleReadback.Walk.push] at ok
          obtain ⟨pos,rem,len⟩ := ih ok
          have step := DensePathWidth.read_width read
          split at step
          · rename_i yes
            rw [ite_eq_left yes]
            rw [step.1,step.2] at pos len
            rw [step.2] at rem
            exact ⟨pos,rem,len⟩
          · rename_i miss
            rw [ite_eq_right miss]
            rw [step.1,step.2.1] at pos len
            rw [step.2.1] at rem
            rw [DensePathWidth.skip] at pos
            simp only [DenseGkr.Cursor.skip,List.length_drop] at len
            simp only [Nat.mul_add,Nat.mul_one]
            have size := step.2.2
            exact ⟨pos,rem,by omega⟩
        · simp [value] at ok

theorem follow_width (h : Hashes) {cap xs d data : Words} {near : Option Nat}
    {i : Nat} {s t : Stack} (enough : 64 ≤ s.c.tape.length)
    (ok : (value h (follow cap i near s xs d)).result = some (data,t)) :
    let a := DenseHeightPlan.one i near (heights s)
    t.c = s.c.skip (64 + 8*a.1) ∧ heights t = a.2 ∧ 64 + 8*a.1 ≤ s.c.tape.length := by
  simp only [follow,value_next,value,Attempt.result,Option.bind_eq_some_iff] at ok
  obtain ⟨z,path,out⟩ := ok
  have ends : z = t := (Prod.mk.inj (Option.some.inj out)).2
  subst t
  simp only [ascent,Bool.true_and] at path
  simp only [DenseHeightPlan.one]
  split at path
  · rename_i same
    rw [ite_eq_left same]
    simp only [value,Option.some.injEq] at path
    subst z
    exact ⟨rfl,rfl,enough⟩
  · rename_i diff
    rw [ite_eq_right diff]
    obtain ⟨pos,rem,len⟩ := climb_width h path
    have heightsEq : heights (MerkleReadback.entry base s) = heights s := rfl
    have plan : DensePathWidth.path true near 20 0 i (heights s) =
        DenseHeightPlan.path near 20 0 i (heights s) := rfl
    rw [heightsEq,plan] at pos rem len
    have cursorEq : (MerkleReadback.entry base s).c = s.c.skip 64 := rfl
    rw [cursorEq,DensePathWidth.skip] at pos
    rw [cursorEq,DenseGkr.Cursor.skip,List.length_drop] at len
    exact ⟨pos,rem,by omega⟩

theorem attempt_width (h : Hashes) {cap data : Words} {near : Option Nat}
    {i : Nat} {s t : Stack}
    (ok : (value h (attempt cap i near s)).result = some (data,t)) :
    let a := DenseHeightPlan.one i near (heights s)
    t.c = s.c.skip (64 + 8*a.1) ∧ heights t = a.2 ∧ 64 + 8*a.1 ≤ s.c.tape.length := by
  simp only [attempt] at ok
  split at ok
  · rename_i good
    simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq,List.length_take] at good
    have enough : 64 ≤ s.c.tape.length := by omega
    simp only [value,leafReply] at ok
    cases cache : s.duplicate with
    | none =>
      simp only [cache] at ok
      exact follow_width h enough ok
    | some old =>
      simp only [cache] at ok
      split at ok
      · exact follow_width h enough ok
      · simp [value,Attempt.result] at ok
  · simp [value,Attempt.result] at ok

def width (qs : List Query) (s : Stack) :=
  64 * qs.length + 8 * (DenseHeightPlan.plan qs (heights s)).1

theorem scan_width (h : Hashes) {ctx : Context} {qs : List Query} {w b : Window}
    (ok : (value h (scan ctx qs w)).result = some b) :
    b.stack.c = w.stack.c.skip (width qs w.stack) ∧
    width qs w.stack ≤ w.stack.c.tape.length := by
  induction qs generalizing w with
  | nil =>
    change DenseWhir.opens ctx [] w = some b at ok
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    simp [width,DenseHeightPlan.plan,DenseGkr.Cursor.skip]
  | cons q qs ih =>
    rw [scan,value_next] at ok
    cases hit : (value h (attempt ctx.cap q.tree (qs.head?.map Query.tree) w.stack)).result with
    | none => simp [hit,value] at ok
    | some pair =>
      obtain ⟨data,st⟩ := pair
      simp only [hit] at ok
      cases step : MerkleReadback.advanceWindow ctx q w data st with
      | none => simp [step,value] at ok
      | some z =>
        simp only [step,value_next,value,MerkleReadback.Report.prepend] at ok
        obtain ⟨later,tail⟩ := ih ok
        obtain ⟨pos,levels,len⟩ := attempt_width h hit
        let one := DenseHeightPlan.one q.tree (qs.head?.map Query.tree) (heights w.stack)
        have size : width (q::qs) w.stack = 64 + 8*one.1 + width qs st := by
          simp only [width,DenseHeightPlan.plan,List.length_cons,levels,one]
          omega
        rw [CompressionStops.advanced step] at later tail
        rw [pos,DensePathWidth.skip] at later
        rw [pos,DenseGkr.Cursor.skip,List.length_drop] at tail
        rw [size]
        exact ⟨later,by unfold one; omega⟩

theorem next_slice (h : Hashes) {a : Opening} {b : Window}
    (ok : (value h (start a)).result = some b) :
    let n := 20992 + 8 * shipped a
    n ≤ a.next.input.tape.length ∧
    (finish a b).m = ⟨a.next.seed,a.next.input.skip n,a.next.prior⟩ := by
  have done : (value h (scan a.context a.order (a.start (cursor a)))).result = some b := ok
  obtain ⟨pos,bound⟩ := scan_width h done
  have size : width a.order (a.start (cursor a)).stack = 20992 + 8*shipped a := by
    rw [width,(CompressionGate.occurrences a).2]
    all_goals rfl
  rw [size] at pos bound
  refine ⟨bound,?_⟩
  simp only [finish,pos]
  all_goals rfl

#print axioms value_next
#print axioms inputs_next
#print axioms input_width
#print axioms key_words
#print axioms plain_run
#print axioms blocks_run
#print axioms block_run
#print axioms retains
#print axioms earlier
#print axioms digest_run
#print axioms digest_experiment
#print axioms digest_fixed
#print axioms compression_experiment
#print axioms primitive_experiment
#print axioms concrete_agreement
#print axioms price_append
#print axioms stream_size
#print axioms Charge.append
#print axioms walk_cost
#print axioms ascent_cost
#print axioms follow_cost
#print axioms attempt_cost
#print axioms single_stop
#print axioms scan_cost
#print axioms resume_cost
#print axioms measured
#print axioms measured_blocks
#print axioms charged
#print axioms bounds
#print axioms read_hide
#print axioms walk_seen
#print axioms ascent_seen
#print axioms follow_seen
#print axioms attempt_seen
#print axioms hidden_result
#print axioms advance_hide
#print axioms empty_hide
#print axioms scan_seen
#print axioms messages_hide
#print axioms rows_order
#print axioms fixed_stream
#print axioms reader
#print axioms stop
#print axioms read_history
#print axioms history_messages
#print axioms reached
#print axioms entry
#print axioms local_replay
#print axioms registered
#print axioms input_count
#print axioms cut
#print axioms from_replay
#print axioms gate_ready
#print axioms frame_ready
#print axioms origin_update
#print axioms origin_fold
#print axioms origin
#print axioms raw_length
#print axioms sampler
#print axioms ordinal
#print axioms source_bit
#print axioms query_order
#print axioms challenge_bit
#print axioms cursor_count
#print axioms geometry
#print axioms byte_cut
#print axioms bytes
#print axioms leaf_rows
#print axioms hit_bytes
#print axioms ordinary_next
#print axioms block_next
#print axioms exhausted
#print axioms repeated
#print axioms absent
#print axioms submitted
#print axioms earlier_visit
#print axioms endpoints
#print axioms crossing
#print axioms row_crossings
#print axioms Fits.empty
#print axioms Fits.size
#print axioms Fits.up
#print axioms Fits.lift
#print axioms height_path
#print axioms one_safe
#print axioms read_cache
#print axioms path_cache
#print axioms pending
#print axioms reachable
#print axioms before_leaf
#print axioms end_stack
#print axioms coefficient
#print axioms correction
#print axioms prefix_invariant
#print axioms failure_at
#print axioms rejected
#print axioms next_request
#print axioms fixed_bill
#print axioms visit_position
#print axioms same_leaf
#print axioms repeated_block
#print axioms population
#print axioms climb_width
#print axioms follow_width
#print axioms attempt_width
#print axioms scan_width
#print axioms next_slice

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionAuth
end
