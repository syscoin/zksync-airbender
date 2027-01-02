import NativeWorkCompressionCaller
import NativeWorkCompressionOrder
import NativeWorkCompressionCapture
import NativeWorkCompressionStops
import NativeWorkAppDenseGates
import NativeWorkHashComparison
import NativeWorkConcreteBlocks
import NativeWorkAppDenseGkr
import NativeWorkAppDenseWhir
import NativeWorkAppDenseAbsorbs
import NativeWorkActionReadback
import NativeUnifiedRound

/-!
FF09 849000e6aa2cfeea783efa1341db2192197ca420. Standalone native140, slot 6.
The segment starts before the initial 178-word hash and ends before the
11-bit batched proximity work check. No worker, parent, or WHIR cost is
included. Calls count occurrences, even when a table entry is old.

Rust source order at this revision
* cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs 155-211
* verifier/src/generated/common_native140/mod.rs 225-284
* verifier/src/generated/inits_and_teardowns/native140/gkr.rs 1243-2808
* transcript/src/blake2s.rs 267-312, 603-606, 698-728.

The expanded source reports the weighted request and supplies no inferred
coefficients. The endpoint and terminal equality tests precede their
commits. Layer zero checks the virtual columns AFTER the terminal commit.
The journal checker can reject an unobserved or damaged log. Such rejection
cannot change a key in the caller. Noncanonical words leave the modeled
scope, since the host field reader can reduce them.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 1600000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionRounds

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open NativeSampler.DrawLayout (Digest)
open NativeSampler.DrawLayout.Paired (Key)
open DenseGkr (Cursor)
open ActionReadback (Data)
open HashComparison (Calls requests resultOf)
open V33.Pinned (Block chunks)

attribute [local irreducible] Blake.hashes Statement.hash DenseGkr.runLayer
  DenseGkr.validRound DenseGkr.begin? DenseWhir.front DenseWhir.replay
  DenseGkr.plan

variable {e : Nat}

/-! Only the submitted word arrays are supplied to build. In particular
Slice has no observations and no challenge tape. -/

structure Source where
  owner : Words
  external : Words
  products : Words
  proof : Words

def source (d : Data) : Source := ⟨d.owner,d.challenges,d.products,d.proof⟩

structure Slice where
  pos : Nat
  tape : Words
  deriving DecidableEq

def Slice.skip (c : Slice) (n : Nat) : Slice := ⟨c.pos+n,c.tape.drop n⟩
def bare (c : Cursor) : Slice := ⟨c.pos,c.tape⟩

structure Node where
  layer : Gkr.Layer
  input : Slice

def erase (a : DenseGkr.State) : Node := ⟨a.layer,bare a.rest⟩

structure Last where
  seed : Seed
  req : Gkr.Request
  point : List Ext.Elem
  input : Slice

def strip (m : DenseGkr.End) : Last := ⟨m.seed,m.req,m.point,bare m.rest⟩

inductive Reason where
  | shape | coefficientsEOF | coefficientsEncoding | endpoint
  | evaluationsEOF | evaluationsEncoding | terminal | virtualColumns
  deriving DecidableEq

inductive Exit where
  | unresolvedOwner
  | unresolvedEntry
  | stopped (why : Reason) (layer round : Nat) (consumed : Slice) (seed : Seed)
  | complete (state : Node)

/-- A direct digest is a view of the most recent seeded result. -/
inductive Role where
  | opening
  | cubic
  | terminal (k : DenseGkr.Kind)

inductive Event (e : Nat) where
  | ordinary (key : Key e)
  | seeded (role : Role) (s : Seed) (xs : Words)
  | request (pos : Nat) (s : Seed) (q : Gkr.Request)

inductive Task (e : Nat) where
  | halt (out : Exit)
  | ordinary (key : Key e) (next : Seed → Task e)
  | seeded (role : Role) (s : Seed) (xs : Words) (next : Seed → Task e)
  | request (pos : Nat) (s : Seed) (q : Gkr.Request) (next : Task e)

def result (h : Hashes) : Task e → Exit
  | .halt x => x
  | .ordinary k go => result h (go (h.hash (DenseDomain.address k)))
  | .seeded _ s xs go => result h (go (h.chain s xs))
  | .request _ _ _ go => result h go

def events (h : Hashes) : Task e → List (Event e)
  | .halt _ => []
  | .ordinary k go => .ordinary k :: events h (go (h.hash (DenseDomain.address k)))
  | .seeded r s xs go => .seeded r s xs :: events h (go (h.chain s xs))
  | .request i s q go => .request i s q :: events h go

def keyList : Event e → List (Key e)
  | .ordinary k => [k]
  | _ => []

def sites : Event e → List CompressionCaller.Site
  | .ordinary k => [.ordinary (DenseDomain.address k)]
  | .seeded _ s xs => [.seeded s xs]
  | .request .. => []

def packet : Event e → Words
  | .request i _ q => DenseGkr.record i q
  | _ => []

def keys (h : Hashes) (t : Task e) := (events h t).flatMap keyList
def posts (h : Hashes) (t : Task e) := (events h t).flatMap packet
def callsAt (h : Hashes) (t : Task e) := (events h t).flatMap sites

/-! The continuation receives only the chaining result. These two
functions factor Gkr.step and DenseGkr.splitPair at that boundary. -/

def update (d : Seed) (p : Ext.Elem) (xs : Words) : Ext.Elem × Gkr.Request :=
  let r := Ext.get ((List.ofFn d).map reduceRaw) 0
  (r,⟨Ext.horner (Ext.group 4 xs) r,Gkr.equalityFactor p r⟩)

theorem step (h : Hashes) (s : Seed) (p : Ext.Elem) (xs : Words) :
    Gkr.step h s p xs = (h.chain s xs,update (h.chain s xs) p xs) := rfl

def pairLayer (d t : Seed) (pt : List Ext.Elem) (xs : Words) : Gkr.Layer :=
  let raw := ((List.ofFn d ++ List.ofFn t).take 12).map reduceRaw
  let last := Ext.get raw 0
  let claims := [0,1].map fun j =>
    Ext.dot (Ext.group 2 (xs.drop (12*j))) (Ext.eqs [last])
  ⟨t,last :: pt,claims,Ext.get raw 1⟩

theorem split_pair (h : Hashes) (m : DenseGkr.End) (xs : Words) :
    let d := h.chain m.seed xs
    DenseGkr.splitPair h m xs = pairLayer d (h.hash (List.ofFn d)) m.point xs := by
  dsimp only
  simp only [DenseGkr.splitPair,Gkr.draw,↓reduceIte,List.append_nil,pairLayer]
  all_goals rfl

def stdLayer (n : Nat) (d : Seed) (pt : List Ext.Elem) (xs : Words) : Gkr.Layer :=
  ⟨d,pt,Ext.group n xs,Ext.get ((List.ofFn d).map reduceRaw) 0⟩

def consPoint (p : Ext.Elem) (m : Last) : Last := {m with point := p :: m.point}

/-- The request exists even if the first attempted coefficient is missing. -/
def cubics (idx : Nat) : List Ext.Elem → Nat → Seed → Gkr.Request → Slice →
    (Last → Task e) → Task e
  | [],_,s,q,c,k => k ⟨s,q,[],c⟩
  | p::ps,i,s,q,c,k =>
    let xs := c.tape.take 24
    .request c.pos s q (
      if DenseGkr.fields xs 24 then
        if Gkr.roundOK q xs then
          .seeded .cubic s xs fun d =>
            let z := update d p xs
            cubics idx ps (i+1) d z.2 (c.skip 24) (fun m => k (consPoint z.1 m))
        else .halt (.stopped .endpoint idx i (c.skip 24) s)
      else .halt (.stopped
        (if xs.length < 24 then .coefficientsEOF else .coefficientsEncoding)
        idx i (c.skip xs.length) s))

def weighted (tops ext : Words) (n : Nat) (base : Ext.Elem) (q : Gkr.Request)
    (xs : Words) : Bool :=
  Ext.equal (Ext.mul (Ext.horner (DenseWhir.gates n tops ext xs) base) q.weight) q.claim

def virtualOK (n : Nat) (pt : List Ext.Elem) (xs : Words) :=
  n != 8 || DenseWhir.virtual pt xs

def before (tops ext : Words) (base : Ext.Elem) (q : Gkr.Request) (xs : Words) :
    DenseGkr.Kind → Bool
  | .product _ => DenseGkr.pairEnd base q xs
  | .standard n _ => weighted tops ext n base q xs

def committed (idx : Nat) (m : Last) (xs : Words) (go : Node → Task e) :
    DenseGkr.Kind → Task e
  | .product n =>
    .seeded (.terminal (.product n)) m.seed xs fun d =>
      .ordinary (CompressionCaller.linkKey e d) fun t =>
        go ⟨pairLayer d t m.point xs,m.input.skip 24⟩
  | .standard n out =>
    .seeded (.terminal (.standard n out)) m.seed xs fun d =>
      let c := m.input.skip (6*out)
      if virtualOK n m.point xs then go ⟨stdLayer out d m.point xs,c⟩
      else .halt (.stopped .virtualColumns idx 24 c d)

def terminal (tops ext : Words) (idx : Nat) (kind : DenseGkr.Kind) (base : Ext.Elem)
    (go : Node → Task e) (m : Last) : Task e :=
  let xs := m.input.tape.take kind.count
  if DenseGkr.fields xs kind.count then
    if before tops ext base m.req xs kind then committed idx m xs go kind
    else .halt (.stopped .terminal idx kind.size (m.input.skip kind.count) m.seed)
  else .halt (.stopped
    (if xs.length < kind.count then .evaluationsEOF else .evaluationsEncoding)
    idx kind.size (m.input.skip xs.length) m.seed)

def shape (l : Gkr.Layer) (k : DenseGkr.Kind) :=
  l.point.length == k.size && l.claims.length == k.inputs

def one (tops ext : Words) (idx : Nat) (k : DenseGkr.Kind) (a : Node) (go : Node → Task e) : Task e :=
  if shape a.layer k then
    cubics idx a.layer.point 0 a.layer.seed a.layer.request a.input
      (terminal tops ext idx k a.layer.base go)
  else .halt (.stopped .shape idx 0 a.input a.layer.seed)

def layers (tops ext : Words) : List DenseGkr.Kind → Node → Task e
  | [],a => .halt (.complete a)
  | k::ks,a => one tops ext ks.length k a (layers tops ext ks)

def enter (room : 178 ≤ e+10) (x : CompressionCaller.Input) (go : Gkr.Layer → Task e) :
    Task e :=
  .ordinary (CompressionCaller.messageKey room x) fun s =>
  .ordinary (CompressionCaller.nonceKey e s x.lo x.hi) fun p =>
  .ordinary (CompressionCaller.linkKey e p) fun t =>
  .seeded .opening t x.frame fun a =>
  .ordinary (CompressionCaller.linkKey e a) fun b =>
  .ordinary (CompressionCaller.linkKey e b) fun c =>
  .ordinary (CompressionCaller.linkKey e c) fun d =>
  go (CompressionCaller.nextLayer x.frame a b c d)

def program (room : 178 ≤ e+10) (v : View) (src : Source) (x : CompressionCaller.Input) :=
  enter room x fun l => layers v.tops src.external DenseGkr.plan
    ⟨l,330,src.proof.drop 330⟩

def build (room : 178 ≤ e+10) (src : Source) : Task e :=
  match App.decode src.owner with
  | none => .halt .unresolvedOwner
  | some v =>
    match CompressionCaller.load v src.external ((src.products.drop (192*6)).take 192) src.proof with
    | none => .halt .unresolvedEntry
    | some x => program room v src x

/-! The two interpretations use different key spaces. Both return the
entire chronological journal in addition to the exit. -/

structure Report (e : Nat) where
  out : Exit
  log : List (Event e)

def report (h : Hashes) (t : Task e) : Report e := ⟨result h t,events h t⟩

def ordinaryTree : Task e → List (Event e) → Calls e (Report e)
  | .halt x,pre => .stop ⟨x,pre⟩
  | .ordinary k go,pre =>
    .read k fun d => ordinaryTree (go (CompressionCaller.reply d)) (pre ++ [.ordinary k])
  | .seeded r s xs go,pre =>
    ordinaryTree (go (Blake.hashes.chain s xs)) (pre ++ [.seeded r s xs])
  | .request i s q go,pre => ordinaryTree go (pre ++ [.request i s q])

def ordinary (t : Task e) := ordinaryTree t []

theorem ordinary_run (f : Table e) (h : Hashes)
    (get : ∀ k, h.hash (DenseDomain.address k) = CompressionCaller.reply (f k))
    (chain : h.chain = Blake.hashes.chain) (t : Task e) (pre : List (Event e)) :
    resultOf f (ordinaryTree t pre) = ⟨result h t,pre ++ events h t⟩ ∧
    requests f (ordinaryTree t pre) = keys h t := by
  unfold keys
  induction t generalizing pre with
  | halt => simp [ordinaryTree,resultOf,requests,result,events]
  | ordinary k go ih =>
    obtain ⟨a,b⟩ := ih (CompressionCaller.reply (f k)) (pre ++ [.ordinary k])
    simp only [ordinaryTree,resultOf,requests,result,events,get,List.flatMap_cons,keyList,
      a,b,List.append_assoc,List.singleton_append,and_self]
  | seeded r s xs go ih =>
    obtain ⟨a,b⟩ := ih (Blake.hashes.chain s xs) (pre ++ [.seeded r s xs])
    simp only [ordinaryTree,result,events,chain,List.flatMap_cons,keyList,a,b,
      List.append_assoc,List.singleton_append,List.nil_append,and_self]
  | request i s q go ih =>
    obtain ⟨a,b⟩ := ih (pre ++ [.request i s q])
    simp only [ordinaryTree,result,events,List.flatMap_cons,keyList,a,b,
      List.append_assoc,List.singleton_append,List.nil_append,and_self]

theorem digest_experiment (f : Table e) (t : Task e) :
    resultOf f (ordinary t) = report (CompressionCaller.ideal f) t ∧
    requests f (ordinary t) = keys (CompressionCaller.ideal f) t :=
  ordinary_run f _ (CompressionCaller.ideal_reply f) rfl t []

theorem digest_fixed (t : Task e) :
    resultOf (pin e Statement.hash) (ordinary t) = report Blake.hashes t ∧
    requests (pin e Statement.hash) (ordinary t) = keys Blake.hashes t :=
  ordinary_run _ _ (CompressionCaller.pinned_reply e) rfl t []

/-! Serialize a compression address for a separate Calls interpretation.
The serialization is injective, even when data padding is all zero.
There is no assertion about Statement.hash of this serialization. -/

def flag (b : Bool) : NativeSampler.DrawLayout.Word :=
  if b then Statement.encode 1 else Statement.encode 0

def code (a : Address) :=
  List.ofFn a.1 ++ (List.ofFn a.2.1 ++ [a.2.2.1,flag a.2.2.2])

def pack (room : 178 ≤ e+10) (a : Address) : Key e :=
  NativeSampler.DrawLayout.Paired.key e (code a) (by
    have len : (code a).length = 26 := by simp [code]
    rw [len]
    exact Nat.le_trans (by decide) room)

theorem pack_injective (room : 178 ≤ e+10) : Function.Injective (pack room) := by
  rintro ⟨s,m,n,b⟩ ⟨u,p,l,c⟩ eq
  have h := congrArg NativeSampler.DrawLayout.Paired.unpack eq
  simp only [pack,NativeSampler.DrawLayout.Paired.recover,code] at h
  have cv : s = u := List.ofFn_injective (List.append_inj_left h (by simp))
  subst u
  have rest := List.append_cancel_left h
  have block : m = p := List.ofFn_injective (List.append_inj_left rest (by simp))
  subst p
  have last := List.append_cancel_left rest
  obtain ⟨rfl,tail⟩ := List.cons.inj last
  have inj : Function.Injective flag := by
    intro x y
    cases x <;> cases y <;> decide
  have same : b = c := inj (List.cons.inj tail).1
  subst c
  rfl

def tableOf (room : 178 ≤ e+10) (F : Primitive) : Table e :=
  Function.extend (pack room) F (fun _ => WorkQuantum.seed)

theorem lookup_pack (room : 178 ≤ e+10) (F : Primitive) (a : Address) :
    tableOf room F (pack room a) = F a :=
  (pack_injective room).extend_apply F (fun _ => WorkQuantum.seed) a

def blocks (room : 178 ≤ e+10) : ConcreteGate.State → List Block →
    (Seed → Calls e (Report e)) → Calls e (Report e)
  | cv,[],k => k (ConcreteBlocks.asSeed cv)
  | cv,b::bs,k => .read (pack room (ConcreteBlocks.key cv b)) fun d =>
      blocks room (ConcreteBlocks.restore d) bs k

def port (room : 178 ≤ e+10) (f : Table e) : Primitive := fun a => f (pack room a)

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

def blockTree (room : 178 ≤ e+10) : Task e → List (Event e) → Calls e (Report e)
  | .halt x,pre => .stop ⟨x,pre⟩
  | .ordinary k go,pre =>
    blocks room WorkQuantum.initial (chunks (DenseDomain.address k))
      (fun d => blockTree room (go d) (pre ++ [.ordinary k]))
  | .seeded r s xs go,pre =>
    blocks room (ConcreteBlocks.seedState s) (chunks xs)
      (fun d => blockTree room (go d) (pre ++ [.seeded r s xs]))
  | .request i s q go,pre => blockTree room go (pre ++ [.request i s q])

def addresses (F : Primitive) (t : Task e) :=
  (callsAt (CompressionCaller.engine F) t).flatMap (CompressionCaller.Site.addresses F)

theorem block_run (room : 178 ≤ e+10) (f : Table e) (t : Task e) (pre : List (Event e)) :
    let F := port room f
    let h := CompressionCaller.engine F
    resultOf f (blockTree room t pre) = ⟨result h t,pre ++ events h t⟩ ∧
    requests f (blockTree room t pre) = (addresses F t).map (pack room) := by
  dsimp only
  let F := port room f
  unfold addresses callsAt
  induction t generalizing pre with
  | halt => simp [blockTree,resultOf,requests,result,events]
  | ordinary k go ih =>
    let d := ConcreteBlocks.asSeed
      (CompressionCaller.after F WorkQuantum.initial (chunks (DenseDomain.address k)))
    obtain ⟨a,b⟩ := ih d (pre ++ [.ordinary k])
    have eval := blocks_run room f WorkQuantum.initial (chunks (DenseDomain.address k))
      (fun z => blockTree room (go z) (pre ++ [.ordinary k]))
    dsimp only at eval
    rw [blockTree,eval.1,eval.2]
    rw [a,b]
    simp only [result,events,List.flatMap_cons,sites,List.singleton_append,
      List.append_assoc,CompressionCaller.Site.addresses,List.map_append]
    all_goals constructor <;> rfl
  | seeded r s xs go ih =>
    let d := ConcreteBlocks.asSeed
      (CompressionCaller.after F (ConcreteBlocks.seedState s) (chunks xs))
    obtain ⟨a,b⟩ := ih d (pre ++ [.seeded r s xs])
    have eval := blocks_run room f (ConcreteBlocks.seedState s) (chunks xs)
      (fun z => blockTree room (go z) (pre ++ [.seeded r s xs]))
    dsimp only at eval
    rw [blockTree,eval.1,eval.2]
    rw [a,b]
    simp only [result,events,List.flatMap_cons,sites,List.singleton_append,
      List.append_assoc,CompressionCaller.Site.addresses,List.map_append]
    all_goals constructor <;> rfl
  | request i s q go ih =>
    obtain ⟨a,b⟩ := ih (pre ++ [.request i s q])
    simp only [blockTree,result,events,List.flatMap_cons,sites,a,b,
      List.append_assoc,List.singleton_append,List.nil_append,and_self]

def compressed (room : 178 ≤ e+10) (t : Task e) := blockTree room t []

theorem compression_experiment (room : 178 ≤ e+10) (f : Table e) (t : Task e) :
    resultOf f (compressed room t) = report (CompressionCaller.engine (port room f)) t ∧
    requests f (compressed room t) = (addresses (port room f) t).map (pack room) :=
  block_run room f t []

theorem primitive_experiment (room : 178 ≤ e+10) (F : Primitive) (t : Task e) :
    resultOf (tableOf room F) (compressed room t) = report (CompressionCaller.engine F) t ∧
    requests (tableOf room F) (compressed room t) = (addresses F t).map (pack room) := by
  have eq : port room (tableOf room F) = F := funext (lookup_pack room F)
  have run := compression_experiment room (tableOf room F) t
  rw [eq] at run
  exact run

theorem concrete_agreement (room : 178 ≤ e+10) (t : Task e) :
    resultOf (tableOf room CompressionCaller.fixed) (compressed room t) =
      resultOf (pin e Statement.hash) (ordinary t) := by
  rw [(primitive_experiment ..).1,CompressionCaller.engine_fixed,(digest_fixed t).1]

theorem concrete_rows (t : Task e) :
    addresses CompressionCaller.fixed t =
      ((callsAt Blake.hashes t).flatMap CompressionCaller.Site.rows).map
        ConcreteBlocks.Entry.address := by
  rw [addresses,CompressionCaller.engine_fixed]
  generalize callsAt Blake.hashes t = ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,s.fixed_addresses,ih]

/-! Audit consumes an independent journal. A successful cubic consumes
the direct record exactly once at the request. A terminal consumes its
own raw draw, including the copy of block zero. This audit starts at
the cursor returned by begin?. -/

def advance (h : Hashes) (c : Cursor) (s : Seed) (xs : Words) (k : DenseGkr.Kind) :=
  let n := DenseAbsorbs.width k
  let raw := VerifierReads.raw n (Gkr.draw h (h.chain s xs) n).1
  (c.absorb s xs raw n).map fun r => r.skip k.count

def move (h : Hashes) (c : Cursor) (s : Seed) (xs : Words) : Role → Option Cursor
  | .terminal k => advance h c s xs k
  | _ => some c

def audit (h : Hashes) : Cursor → Task e → Option DenseGkr.State
  | c,.halt (.complete a) =>
    if a.input = bare c then some ⟨a.layer,c⟩ else none
  | _,.halt _ => none
  | c,.ordinary k go => audit h c (go (h.hash (DenseDomain.address k)))
  | c,.seeded r s xs go =>
    (move h c s xs r).bind fun u => audit h u (go (h.chain s xs))
  | c,.request i s q go =>
    if i = c.pos then
      if DenseGkr.validRound h s c q then audit h c.next go else none
    else none

theorem move_calls {h : Hashes} {s : Seed} {xs : Words} {r : Role} {c u : Cursor}
    (ok : move h c s xs r = some u) : u.calls = c.calls := by
  cases r with
  | opening | cubic =>
    have same : c = u := Option.some.inj ok
    rw [same]
  | terminal k =>
    rw [move,advance] at ok
    obtain ⟨a,absorbed,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (DenseGkr.absorb_width absorbed).2.2.1

theorem audit_result (h : Hashes) (t : Task e) (c : Cursor) {b : DenseGkr.State}
    (ok : audit h c t = some b) :
    result h t = .complete (erase b) ∧ c.calls = posts h t ++ b.rest.calls := by
  unfold posts
  induction t generalizing c with
  | halt x =>
    cases x with
    | complete a =>
      rw [audit] at ok
      split at ok <;> try contradiction
      rename_i same
      cases Option.some.inj ok
      exact ⟨congrArg Exit.complete (show a = ⟨a.layer,bare c⟩ by rw [← same]),rfl⟩
    | _ => cases ok
  | ordinary k go ih =>
    rw [audit] at ok
    exact ih _ c ok
  | seeded r s xs go ih =>
    rw [audit] at ok
    obtain ⟨u,shift,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out,rest⟩ := ih _ u more
    exact ⟨out,(move_calls shift).symm.trans rest⟩
  | request i s q go ih =>
    rw [audit] at ok
    split at ok <;> try contradiction
    rename_i same
    subst i
    split at ok <;> try contradiction
    rename_i check
    obtain ⟨out,rest⟩ := ih c.next ok
    have record := (DenseGkr.checked_round check).2.1
    refine ⟨out,?_⟩
    rw [events,List.flatMap_cons,packet,List.append_assoc,← rest]
    change c.calls = DenseGkr.record c.pos q ++ c.calls.drop 14
    rw [← record,List.take_append_drop]

theorem audit_cubics (h : Hashes) (idx : Nat) (ps : List Ext.Elem) (i : Nat)
    (s : Seed) (q : Gkr.Request) (c : Cursor) (go : Last → Task e) :
    audit h c (cubics idx ps i s q (bare c) go) =
      (DenseGkr.consume h ps s q c).bind fun m => audit h m.rest (go (strip m)) := by
  induction ps generalizing i s q c go with
  | nil => rfl
  | cons p ps ih =>
    rw [cubics,audit,DenseGkr.consume]
    rw [ite_eq_left (show (bare c).pos = c.pos from rfl)]
    by_cases ok : DenseGkr.validRound h s c q = true
    · obtain ⟨_,_,len,canon,ends,_⟩ := DenseGkr.checked_round ok
      have fields : DenseGkr.fields (c.tape.take 24) 24 = true :=
        Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,canon⟩
      have same : (bare c).tape = c.tape := rfl
      have shift : (bare c).skip 24 = bare c.next := rfl
      simp only [same,fields,ends,ok,↓reduceIte,audit,move,Option.bind_some,shift,step]
      rw [ih]
      cases DenseGkr.consume h ps (h.chain s (c.tape.take 24))
        (update (h.chain s (c.tape.take 24)) p (c.tape.take 24)).2 c.next <;> rfl
    · rw [ite_eq_right ok,ite_eq_right ok]
      all_goals rfl

/-! A table-parametric copy of the pinned standard-layer check. It is
used solely to compare the journal after constructing the caller. -/

def standardTest (tops ext : Words) (l : Gkr.Layer) (k : DenseGkr.Kind) (m : DenseGkr.End) : Bool :=
  match k with
  | .product _ => true
  | .standard n out =>
    let xs := m.rest.tape.take (6*out)
    weighted tops ext n l.base m.req xs && virtualOK n m.point xs

def finishModel (h : Hashes) (tops ext : Words) (l : Gkr.Layer) (k : DenseGkr.Kind)
    (m : DenseGkr.End) : Option DenseGkr.State := do
  let xs := m.rest.tape.take k.count
  guard (DenseGkr.fields xs k.count)
  guard (standardTest tops ext l k m)
  let b ← DenseGkr.transition h k l m xs
  let r ← advance h m.rest m.seed xs k
  return ⟨b,r⟩

def model (h : Hashes) (tops ext : Words) (a : DenseGkr.State) (k : DenseGkr.Kind) :
    Option DenseGkr.State := do
  guard (shape a.layer k)
  let m ← DenseGkr.consume h a.layer.point a.layer.seed a.layer.request a.rest
  finishModel h tops ext a.layer k m

def standardAt (h : Hashes) (tops ext : Words) (a : DenseGkr.State) (k : DenseGkr.Kind) : Bool :=
  match k with
  | .product _ => true
  | .standard .. =>
    match DenseGkr.consume h a.layer.point a.layer.seed a.layer.request a.rest with
    | none => false
    | some m => standardTest tops ext a.layer k m

theorem standard_fixed (tops ext : Words) (a : DenseGkr.State) (k : DenseGkr.Kind) :
    standardAt Blake.hashes tops ext a k = DenseWhir.standard tops ext a k := by
  cases k with
  | product => rfl
  | standard n out =>
    cases walk : DenseGkr.consume Blake.hashes a.layer.point a.layer.seed a.layer.request a.rest <;>
      simp only [standardAt,DenseWhir.standard,walk,Id.run,pure]
    all_goals rfl

theorem test_at (h : Hashes) (tops ext : Words) (a : DenseGkr.State) (k : DenseGkr.Kind)
    {m : DenseGkr.End}
    (walk : DenseGkr.consume h a.layer.point a.layer.seed a.layer.request a.rest = some m) :
    standardAt h tops ext a k = standardTest tops ext a.layer k m := by
  cases k with
  | product => rfl
  | standard => rw [standardAt,walk]

theorem advance_iff {h : Hashes} {m : DenseGkr.End} {xs : Words} {k : DenseGkr.Kind} {r : Cursor} :
    advance h m.rest m.seed xs k = some r ↔
      ∃ u, m.rest.absorb m.seed xs (VerifierReads.raw (DenseAbsorbs.width k)
        (Gkr.draw h (h.chain m.seed xs) (DenseAbsorbs.width k)).1) (DenseAbsorbs.width k) =
          some u ∧ u.skip k.count = r :=
  Option.map_eq_some_iff

theorem model_iff {h : Hashes} {tops ext : Words} {a b : DenseGkr.State} {k : DenseGkr.Kind} :
    model h tops ext a k = some b ↔
      standardAt h tops ext a k = true ∧ DenseGkr.runLayer h a k = some b := by
  rw [DenseGkr.runLayer.eq_def]
  simp only [model,finishModel,shape,Bind.bind,pure,
    Option.bind_eq_some_iff,advance_iff]
  constructor
  · rintro ⟨u,form,m,walk,v,fields,w,test,l,changeLayer,r,⟨c,absorb,rfl⟩,eq⟩
    refine ⟨?_,u,form,m,walk,v,fields,l,changeLayer,c,?_,eq⟩
    · rw [test_at h tops ext a k walk]
      unfold guard at test
      split at test <;> first | assumption | contradiction
    · cases k <;> exact absorb
  · rintro ⟨test,u,form,m,walk,v,fields,l,changeLayer,c,absorb,eq⟩
    rw [test_at h tops ext a k walk] at test
    refine ⟨u,form,m,walk,v,fields,⟨⟩,?_,l,changeLayer,c.skip k.count,
      ⟨c,by cases k <;> exact absorb,rfl⟩,eq⟩
    simp only [guard,test,↓reduceIte,pure]

theorem model_fixed (tops ext : Words) :
    model Blake.hashes tops ext = DenseWhir.checkedLayer tops ext := by
  funext a k
  apply Option.ext
  intro b
  rw [model_iff,standard_fixed]
  constructor
  · rintro ⟨test,run⟩
    rw [DenseWhir.checkedLayer,ite_eq_left test,run]
  · exact DenseWhir.layer_checked

theorem audit_terminal (h : Hashes) (tops ext : Words) (idx : Nat) (k : DenseGkr.Kind)
    (l : Gkr.Layer) (go : Node → Task e) (m : DenseGkr.End) :
    audit h m.rest (terminal tops ext idx k l.base go (strip m)) =
      (finishModel h tops ext l k m).bind fun b => audit h b.rest (go (erase b)) := by
  have tape : (strip m).input.tape = m.rest.tape := rfl
  have req : (strip m).req = m.req := rfl
  have seed : (strip m).seed = m.seed := rfl
  have point : (strip m).point = m.point := rfl
  rw [terminal,finishModel]
  by_cases full : DenseGkr.fields (m.rest.tape.take k.count) k.count = true
  · simp only [tape,req,full,guard,↓reduceIte,pure,Bind.bind,Option.bind_some]
    cases k with
    | product n =>
      cases test : DenseGkr.pairEnd l.base m.req (m.rest.tape.take 24) <;>
        simp only [DenseGkr.Kind.count,before,standardTest,DenseGkr.transition,
          test,guard,Bool.false_eq_true,↓reduceIte,pure,Bind.bind,Option.bind_some,
          committed,audit,move,seed,point,CompressionCaller.link_words,split_pair]
      all_goals
        first
        | rfl
        | simp only [advance, DenseGkr.Cursor.absorb]
          split <;> rfl
    | standard n out =>
      cases test : weighted tops ext n l.base m.req (m.rest.tape.take (6*out)) <;>
        cases virt : virtualOK n m.point (m.rest.tape.take (6*out)) <;>
        simp only [DenseGkr.Kind.count,before,standardTest,DenseGkr.transition,
          test,virt,Bool.false_eq_true,Bool.true_and,Bool.false_and,↓reduceIte,
          pure,Option.bind_some,committed,audit,move,seed,point]
      all_goals
        first
        | rfl
        | simp only [advance, DenseGkr.Cursor.absorb]
          split <;> rfl
  · simp only [tape,full,guard,Bind.bind]
    all_goals rfl

theorem audit_one (h : Hashes) (tops ext : Words) (idx : Nat) (k : DenseGkr.Kind)
    (a : DenseGkr.State) (go : Node → Task e) :
    audit h a.rest (one tops ext idx k (erase a) go) =
      (model h tops ext a k).bind fun b => audit h b.rest (go (erase b)) := by
  by_cases valid : shape a.layer k = true
  · simp only [one,erase,valid,↓reduceIte,model,guard,pure,Bind.bind,Option.bind_some]
    rw [audit_cubics]
    cases walk : DenseGkr.consume h a.layer.point a.layer.seed a.layer.request a.rest with
    | none => rfl
    | some m => exact audit_terminal h tops ext idx k a.layer go m
  · simp only [one,erase,valid,model,guard,Bind.bind]
    all_goals rfl

theorem audit_layers (h : Hashes) (tops ext : Words) (ks : List DenseGkr.Kind) (a : DenseGkr.State) :
    audit h a.rest (layers (e := e) tops ext ks (erase a)) =
      ks.foldlM (model h tops ext) a := by
  induction ks generalizing a with
  | nil =>
    rw [layers,audit,ite_eq_left (show (erase a).input = bare a.rest from rfl)]
    all_goals rfl
  | cons k ks ih =>
    rw [layers,audit_one,List.foldlM_cons]
    cases run : model h tops ext a k with
    | none => rfl
    | some b => exact ih b

/-! Uniform prefix shape. Requests and conditional commits have different
slots. All charged widths below are read off the actual events. -/

inductive Slot where
  | ordinary (words : Nat)
  | seeded (role : Role) (words : Nat)
  | request

def slot : Event e → Slot
  | .ordinary k => .ordinary (DenseDomain.address k).length
  | .seeded r _ xs => .seeded r xs.length
  | .request .. => .request

def paid (h : Hashes) (t : Task e) := (events h t).map slot

def Within (h : Hashes) (t : Task e) (plan : List Slot) : Prop :=
  ∃ tail, plan = paid h t ++ tail ∧ ∀ a, result h t = .complete a → tail = []

theorem Within.halt (h : Hashes) (x : Exit) (plan : List Slot)
    (bad : ∀ a, x ≠ .complete a) : Within h (Task.halt (e := e) x) plan :=
  ⟨plan,rfl,fun a eq => False.elim (bad a eq)⟩

theorem Within.stop (h : Hashes) (why : Reason) (l i : Nat) (c : Slice) (s : Seed)
    (plan : List Slot) :
    Within h (Task.halt (e := e) (.stopped why l i c s)) plan :=
  Within.halt _ _ _ (by intro a eq; cases eq)

theorem Within.ordinary (h : Hashes) (k : Key e) (go : Seed → Task e) (n : Nat)
    (plan : List Slot) (len : (DenseDomain.address k).length = n)
    (tail : ∀ d, Within h (go d) plan) :
    Within h (.ordinary k go) (.ordinary n :: plan) := by
  obtain ⟨rest,eq,last⟩ := tail (h.hash (DenseDomain.address k))
  subst n
  exact ⟨rest,congrArg (List.cons _) eq,last⟩

theorem Within.seeded (h : Hashes) (r : Role) (s : Seed) (xs : Words) (go : Seed → Task e)
    (n : Nat) (plan : List Slot) (len : xs.length = n) (tail : ∀ d, Within h (go d) plan) :
    Within h (.seeded r s xs go) (.seeded r n :: plan) := by
  obtain ⟨rest,eq,last⟩ := tail (h.chain s xs)
  subst n
  exact ⟨rest,congrArg (List.cons _) eq,last⟩

theorem Within.request (h : Hashes) (i : Nat) (s : Seed) (q : Gkr.Request) (t : Task e)
    (plan : List Slot) (tail : Within h t plan) :
    Within h (.request i s q t) (.request :: plan) := by
  obtain ⟨rest,eq,last⟩ := tail
  exact ⟨rest,congrArg (List.cons _) eq,last⟩

def rounds : Nat → List Slot → List Slot
  | 0,xs => xs
  | n+1,xs => .request :: .seeded .cubic 24 :: rounds n xs

def ending (k : DenseGkr.Kind) (xs : List Slot) :=
  Slot.seeded (.terminal k) k.count ::
    (match k with | .product _ => Slot.ordinary 8 :: xs | .standard .. => xs)

def layout : List DenseGkr.Kind → List Slot
  | [] => []
  | k::ks => rounds k.size (ending k (layout ks))

def opening (xs : List Slot) :=
  Slot.ordinary 178 :: .ordinary 10 :: .ordinary 8 :: .seeded .opening 192 ::
    .ordinary 8 :: .ordinary 8 :: .ordinary 8 :: xs

def schedule := opening (layout DenseGkr.plan)

theorem link_width (e : Nat) (d : Seed) :
    (DenseDomain.address (CompressionCaller.linkKey e d)).length = 8 := by
  rw [CompressionCaller.link_words,List.length_ofFn]

theorem within_cubics (h : Hashes) (idx : Nat) (ps : List Ext.Elem) (i : Nat)
    (s : Seed) (q : Gkr.Request) (c : Slice) (go : Last → Task e) (plan : List Slot)
    (tail : ∀ m, Within h (go m) plan) :
    Within h (cubics idx ps i s q c go) (rounds ps.length plan) := by
  induction ps generalizing i s q c go with
  | nil => exact tail _
  | cons p ps ih =>
    rw [cubics,List.length_cons,rounds]
    apply Within.request
    split
    · rename_i full
      split
      · apply Within.seeded
        · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp full).1
        intro d
        apply ih
        intro m
        exact tail _
      · exact Within.stop ..
    · exact Within.stop ..

theorem within_terminal (h : Hashes) (tops ext : Words) (idx : Nat) (k : DenseGkr.Kind)
    (base : Ext.Elem) (go : Node → Task e) (m : Last) (plan : List Slot)
    (tail : ∀ b, Within h (go b) plan) :
    Within h (terminal tops ext idx k base go m) (ending k plan) := by
  rw [terminal]
  split
  · rename_i full
    have len : (m.input.tape.take k.count).length = k.count :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp full).1
    split
    · cases k with
      | product n =>
        rw [committed,ending]
        apply Within.seeded _ _ _ _ _ _ _ len
        intro d
        apply Within.ordinary _ _ _ _ _ (link_width e d)
        intro t
        exact tail _
      | standard n out =>
        rw [committed,ending]
        apply Within.seeded _ _ _ _ _ _ _ len
        intro d
        split
        · exact tail _
        · exact Within.stop ..
    · exact Within.stop ..
  · exact Within.stop ..

theorem within_layers (h : Hashes) (tops ext : Words) (ks : List DenseGkr.Kind) (a : Node) :
    Within h (layers (e := e) tops ext ks a) (layout ks) := by
  induction ks generalizing a with
  | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
  | cons k ks ih =>
    rw [layers,layout,one]
    split
    · rename_i form
      have len : a.layer.point.length = k.size :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp form).1
      rw [← len]
      apply within_cubics
      intro m
      exact within_terminal _ _ _ _ _ _ _ _ _ ih
    · exact Within.stop ..

theorem within_program (room : 178 ≤ e+10) (h : Hashes) (v : View)
    (src : Source) (x : CompressionCaller.Input) :
    Within h (program room v src x) schedule := by
  rw [program,enter,schedule,opening]
  apply Within.ordinary
  · rw [CompressionCaller.message_words,x.msgSize]
  intro s
  apply Within.ordinary
  · simp [CompressionCaller.nonce_words,DenseLinks.rootInput]
  intro p
  apply Within.ordinary _ _ _ _ _ (link_width e p)
  intro t
  apply Within.seeded _ _ _ _ _ _ _ x.frameSize
  intro a
  apply Within.ordinary _ _ _ _ _ (link_width e a)
  intro b
  apply Within.ordinary _ _ _ _ _ (link_width e b)
  intro c
  apply Within.ordinary _ _ _ _ _ (link_width e c)
  intro d
  exact within_layers ..

theorem all_paths (room : 178 ≤ e+10) (h : Hashes) (src : Source) :
    Within h (build room src) schedule := by
  unfold build
  split
  · exact Within.halt _ _ _ (by intro a eq; cases eq)
  · split
    · exact Within.halt _ _ _ (by intro a eq; cases eq)
    · exact within_program ..

theorem Within.full {h : Hashes} {t : Task e} {plan : List Slot} (ok : Within h t plan)
    {a : Node} (done : result h t = .complete a) : paid h t = plan := by
  obtain ⟨rest,eq,full⟩ := ok
  rw [eq,full a done,List.append_nil]

theorem Within.cut {h : Hashes} {t : Task e} {plan : List Slot} (ok : Within h t plan) :
    paid h t = plan.take (events h t).length := by
  obtain ⟨rest,eq,_⟩ := ok
  rw [eq,List.take_left' (show (paid h t).length = (events h t).length from List.length_map slot)]

def ordinaryCost : Slot → Nat
  | .ordinary _ => 1
  | _ => 0

def postCost : Slot → Nat
  | .request => 1
  | _ => 0

def compressionCost : Slot → Nat
  | .ordinary n | .seeded _ n => max 1 ((n+15)/16)
  | .request => 0

def cost (price : Slot → Nat) (xs : List Slot) := (xs.map price).sum

theorem paid_keys (h : Hashes) (t : Task e) :
    (keys h t).length = cost ordinaryCost (paid h t) := by
  unfold keys paid cost
  generalize events h t = es
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.map_cons,List.sum_cons]
    cases a <;> rfl

theorem paid_posts (h : Hashes) (t : Task e) :
    (posts h t).length = 14 * cost postCost (paid h t) := by
  unfold posts paid cost
  generalize events h t = es
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.map_cons,List.sum_cons,
      Nat.mul_add]
    cases a <;> rfl

theorem paid_rows (h : Hashes) (t : Task e) :
    ((callsAt h t).map CompressionCaller.Site.size).sum =
      cost compressionCost (paid h t) := by
  unfold callsAt paid cost
  generalize events h t = es
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.map_cons,
      List.sum_cons]
    cases a <;> simp [sites,slot,CompressionCaller.Site.size,compressionCost,ConcreteBlocks.count]

theorem charged (room : 178 ≤ e+10) (f : Table e) (t : Task e) :
    (requests f (ordinary t)).length = cost ordinaryCost (paid (CompressionCaller.ideal f) t) ∧
    (requests f (compressed room t)).length =
      cost compressionCost (paid (CompressionCaller.engine (port room f)) t) := by
  constructor
  · rw [(digest_experiment f t).2,paid_keys]
  · rw [(compression_experiment room f t).2,List.length_map,addresses,
      CompressionCaller.count_sites,paid_rows]

theorem cost_le {h : Hashes} {t : Task e} {plan : List Slot} (ok : Within h t plan)
    (price : Slot → Nat) : cost price (paid h t) ≤ cost price plan := by
  obtain ⟨rest,eq,_⟩ := ok
  rw [eq,cost,cost,List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

/-- The arithmetic certificate evaluates the 23 public layer descriptors,
without reducing a verifier, table, or long chain of continuations. -/
def subtotal (price : Slot → Nat) (k : DenseGkr.Kind) :=
  k.size * (price .request + price (.seeded .cubic 24)) + cost price (ending k [])

theorem cost_rounds (price : Slot → Nat) (n : Nat) (tail : List Slot) :
    cost price (rounds n tail) =
      n * (price .request + price (.seeded .cubic 24)) + cost price tail := by
  unfold cost
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.succ_mul]
    omega

theorem cost_ending (price : Slot → Nat) (k : DenseGkr.Kind) (tail : List Slot) :
    cost price (ending k tail) = cost price (ending k []) + cost price tail := by
  cases k <;> simp [ending,cost,Nat.add_assoc]

theorem cost_layout (price : Slot → Nat) (ks : List DenseGkr.Kind) :
    cost price (layout ks) = (ks.map (subtotal price)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [layout,cost_rounds,cost_ending,ih,List.map_cons,List.sum_cons,subtotal,Nat.add_assoc]

theorem cost_schedule (price : Slot → Nat) :
    cost price schedule =
      cost price (opening []) + (DenseGkr.plan.map (subtotal price)).sum := by
  have eq : schedule = opening [] ++ layout DenseGkr.plan := rfl
  rw [eq,← cost_layout,cost,List.map_append,List.sum_append]
  all_goals rfl

theorem totals : cost ordinaryCost schedule = 26 ∧ cost compressionCost schedule = 791 ∧
    cost postCost schedule = 342 := by
  rw [cost_schedule,cost_schedule,cost_schedule]
  decide +kernel

theorem bounds (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    (requests f (ordinary (build room src))).length ≤ 26 ∧
    (requests g (compressed room (build room src))).length ≤ 791 ∧
    ∀ h, (posts h (build room src)).length ≤ 4788 := by
  rw [(charged room f _).1,(charged room g _).2]
  refine ⟨(cost_le (all_paths room _ src) _).trans totals.1.le,
    (cost_le (all_paths room _ src) _).trans totals.2.1.le,?_⟩
  intro h
  rw [paid_posts]
  exact Nat.mul_le_mul_left 14 ((cost_le (all_paths room h src) _).trans totals.2.2.le)

theorem completed {h : Hashes} {room : 178 ≤ e+10} {src : Source} {a : Node}
    (ok : result h (build room src) = .complete a) :
    (keys h (build room src)).length = 26 ∧
    ((callsAt h (build room src)).map CompressionCaller.Site.size).sum = 791 ∧
    (posts h (build room src)).length = 4788 := by
  rw [paid_keys,paid_rows,paid_posts,(all_paths room h src).full ok]
  exact ⟨totals.1,totals.2.1,congrArg (14 * ·) totals.2.2⟩

/-! The first six ordinary keys are the checked CompressionCaller
program, followed by the continuation selected by those very replies. -/

theorem enter_keys (room : 178 ≤ e+10) (h : Hashes) (x : CompressionCaller.Input)
    (go : Gkr.Layer → Task e) :
    keys h (enter room x go) = CompressionCaller.keys room h x ++
      keys h (go (CompressionCaller.layer h x)) := by
  simp only [keys,enter,events,keyList,List.flatMap_cons,List.nil_append,
    CompressionCaller.keys,CompressionCaller.message_words,
    CompressionCaller.nonce_words,CompressionCaller.link_words,CompressionCaller.draw_four,
    CompressionCaller.earned,CompressionCaller.lookup,CompressionCaller.advance,
    CompressionCaller.root,CompressionCaller.incoming,List.cons_append]

theorem first_six (room : 178 ≤ e+10) (f : Table e) (x : CompressionCaller.Input)
    (go : Gkr.Layer → Task e) :
    requests f (ordinary (enter room x go)) =
      requests f (CompressionCaller.calls room x) ++
        requests f (ordinary (go (CompressionCaller.layer (CompressionCaller.ideal f) x))) := by
  rw [(digest_experiment f _).2,enter_keys,CompressionCaller.key_order,
    (digest_experiment f _).2]

theorem enter_audit (room : 178 ≤ e+10) (h : Hashes) (c : Cursor)
    (x : CompressionCaller.Input) (go : Gkr.Layer → Task e) :
    audit h c (enter room x go) = audit h c (go (CompressionCaller.layer h x)) := by
  simp only [enter,audit,move,Option.bind_some,CompressionCaller.message_words,
    CompressionCaller.nonce_words,CompressionCaller.link_words,CompressionCaller.draw_four,
    CompressionCaller.earned,CompressionCaller.lookup,CompressionCaller.advance,
    CompressionCaller.root,CompressionCaller.incoming]

/-- All tables. The incoming words and tape are fixed before the
experiment. The journals are separate comparison arguments. -/
def entryCursor (src : Source) (calls reads actions : Words) : Cursor :=
  ⟨330,src.proof.drop 330,calls,7,reads,actions⟩

theorem arbitrary_model (room : 178 ≤ e+10) (h : Hashes) (v : View) (src : Source)
    (x : CompressionCaller.Input) (calls reads actions : Words) :
    let c := entryCursor src calls reads actions
    audit h c (program room v src x) =
      DenseGkr.plan.foldlM (model h v.tops src.external) ⟨CompressionCaller.layer h x,c⟩ := by
  dsimp only
  rw [program,enter_audit]
  exact audit_layers h v.tops src.external DenseGkr.plan
    ⟨CompressionCaller.layer h x,entryCursor src calls reads actions⟩

theorem parsed {d : Data} {v : View} {x : CompressionCaller.Input}
    (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (loaded : CompressionCaller.source d v = some x) :
    build room (source d) = program room v (source d) x := by
  change CompressionCaller.load v d.challenges ((d.products.drop (192*6)).take 192)
    d.proof = some x at loaded
  simp only [build,source,owner,loaded]

theorem from_begin {d : Data} {v : View} {a : DenseGkr.State}
    (room : 178 ≤ e+10) (owner : App.decode d.owner = some v)
    (start : CompressionCaller.Started d v a) :
    audit Blake.hashes a.rest (build room (source d)) =
      DenseGkr.plan.foldlM (DenseWhir.checkedLayer v.tops d.challenges) a := by
  obtain ⟨x,o⟩ := CompressionCaller.from_start start
  obtain ⟨l,r,_,lo,hi,_,_,init,pos,tape,_⟩ := DenseGkr.checked_front start
  have left : l = x.lo := Option.some.inj (lo.symm.trans o.low)
  have right : r = x.hi := Option.some.inj (hi.symm.trans o.high)
  rw [left,right,← o.firstLayer] at init
  have same : (⟨CompressionCaller.layer Blake.hashes x,330,d.proof.drop 330⟩ : Node) =
      erase a := by
    rw [erase,bare,init,pos,tape]
  rw [parsed room owner o.parsed,program,enter_audit]
  change audit Blake.hashes a.rest
    (layers (e := e) v.tops d.challenges DenseGkr.plan
      ⟨CompressionCaller.layer Blake.hashes x,330,d.proof.drop 330⟩) = _
  rw [same,audit_layers,model_fixed]

/-- Start the audit on exactly the first cursor returned by the
independent pinned reader. No success or submitted-order hypothesis. -/
def checked (room : 178 ≤ e+10) (d : Data) : Option DenseGkr.State := do
  let v ← App.decode d.owner
  let a ← DenseGkr.begin? v d.challenges (ActionReadback.reference d)
    ⟨0,d.proof,d.requests,0,d.reads,d.actions⟩
  audit Blake.hashes a.rest (build room (source d))

def reference (d : Data) : Option DenseGkr.State := do
  let v ← App.decode d.owner
  DenseWhir.front v d.challenges (ActionReadback.reference d)
    d.proof d.requests d.reads d.actions

theorem checked_exact (room : 178 ≤ e+10) (d : Data) : checked room d = reference d := by
  unfold checked reference
  cases owner : App.decode d.owner with
  | none => rfl
  | some v =>
    simp only [Bind.bind,Option.bind_some,DenseWhir.front]
    cases first : DenseGkr.begin? v d.challenges (ActionReadback.reference d)
        ⟨0,d.proof,d.requests,0,d.reads,d.actions⟩ with
    | none => rfl
    | some a => exact from_begin room owner first

theorem registered (room : 178 ≤ e+10) {d : Data} {b : DenseGkr.State}
    (ok : reference d = some b) :
    result Blake.hashes (build room (source d)) = .complete (erase b) ∧
    d.requests = posts Blake.hashes (build room (source d)) ++ b.rest.calls ∧
    b.rest.pos = 9294 ∧ b.rest.tape = d.proof.drop 9294 ∧
    b.rest.calls = d.requests.drop 4788 := by
  have good := ok
  rw [← checked_exact room] at good
  simp only [checked,Bind.bind,Option.bind_eq_some_iff] at good
  obtain ⟨v,dec,a,start,audited⟩ := good
  obtain ⟨out,posted⟩ := audit_result _ _ _ audited
  obtain ⟨_,_,_,_,_,_,_,_,_,_,calls,_⟩ := DenseGkr.checked_front start
  rw [calls] at posted
  simp only [reference,Bind.bind,dec,Option.bind_some] at ok
  obtain ⟨_,pos,tape,rest⟩ := DenseGkr.checked_prefix (DenseWhir.from_prefix ok)
  exact ⟨out,posted,pos,tape,rest⟩

theorem registered_counts (room : 178 ≤ e+10) {d : Data} {b : DenseGkr.State}
    (ok : reference d = some b) :
    let t := build room (source d)
    (requests (pin e Statement.hash) (ordinary t)).length = 26 ∧
    (requests (tableOf room CompressionCaller.fixed) (compressed room t)).length = 791 ∧
    d.requests.take 4788 = posts Blake.hashes t := by
  dsimp only
  obtain ⟨done,split,_⟩ := registered room ok
  obtain ⟨ordinaryLen,compressionLen,posted⟩ := completed done
  rw [(digest_fixed _).2,(primitive_experiment room CompressionCaller.fixed _).2,
    List.length_map,addresses,CompressionCaller.count_sites,CompressionCaller.engine_fixed]
  exact ⟨ordinaryLen,compressionLen,by rw [split,List.take_left' posted]⟩

/-! Request-by-request semantics. The only input to inspect is an ordered
answer prefix. Replaying the same key advances the position. The table is
never resampled. Extra supplied answers have their own diagnostic. -/

inductive Pending (e : Nat) (A : Type) where
  | ask (k : Key e)
  | stopped (a : A)
  | extra

variable {A : Type}

def inspect : Calls e A → List Digest → Pending e A
  | .stop a,[] => .stopped a
  | .stop _,_::_ => .extra
  | .read k _,[] => .ask k
  | .read _ go,d::ds => inspect (go d) ds

theorem inspect_next (f : Table e) (t : Calls e A) (i : Nat) :
    inspect t (((requests f t).take i).map f) =
      match (requests f t)[i]? with
      | none => .stopped (resultOf f t)
      | some k => .ask k := by
  induction t generalizing i with
  | stop a => simp [requests,resultOf,inspect]
  | read k go ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [requests,List.take_succ_cons,List.map_cons,inspect,List.getElem?_cons_succ,resultOf]
      exact ih (f k) i

theorem inspect_final (f : Table e) (t : Calls e A) :
    inspect t ((requests f t).map f) = .stopped (resultOf f t) ∧
    ∀ d ds, inspect t (((requests f t).map f) ++ d::ds) = .extra := by
  induction t with
  | stop => exact ⟨rfl,fun _ _ => rfl⟩
  | read k go ih => exact ih (f k)

theorem ordinary_next (f : Table e) (t : Task e) (i : Nat) :
    let h := CompressionCaller.ideal f
    inspect (ordinary t) (((keys h t).take i).map f) =
      match (keys h t)[i]? with
      | none => .stopped (report h t)
      | some k => .ask k := by
  have a := inspect_next f (ordinary t) i
  rw [(digest_experiment f t).1,(digest_experiment f t).2] at a
  exact a

theorem block_next (room : 178 ≤ e+10) (F : Primitive) (t : Task e) (i : Nat) :
    inspect (compressed room t) (((addresses F t).take i).map F) =
      match (addresses F t)[i]? with
      | none => .stopped (report (CompressionCaller.engine F) t)
      | some a => .ask (pack room a) := by
  have a := inspect_next (tableOf room F) (compressed room t) i
  have read : tableOf room F ∘ pack room = F := funext (lookup_pack room F)
  rw [(primitive_experiment room F t).1,(primitive_experiment room F t).2,
    ← List.map_take,List.map_map,read,List.getElem?_map] at a
  cases hit : (addresses F t)[i]? <;> rw [hit] at a <;> exact a

theorem repeat_visit (f : Table e) (t : Calls e A) (pre : List (Key e)) (q : Key e)
    (tail : List (Key e)) (atCut : requests f t = pre ++ q :: tail) (old : q ∈ pre) :
    inspect t (pre.map f) = .ask q ∧
    HashComparison.switched f t (pre.length+1) = HashComparison.switched f t pre.length := by
  have next := inspect_next f t pre.length
  rw [atCut,List.take_left,List.getElem?_append_right (Nat.le_refl pre.length),
    Nat.sub_self] at next
  exact ⟨next,(HashComparison.cache_step f t pre q tail atCut).2 old⟩

theorem first_visit (f : Table e) (t : Calls e A) (i : Nat)
    (changed : resultOf (HashComparison.switched f t i) t ≠
      resultOf (HashComparison.switched f t (i+1)) t) :
    ∃ pre q tail, requests f t = pre ++ q :: tail ∧ pre.length = i ∧
      inspect t (pre.map f) = .ask q ∧ q ∉ pre ∧ f q ≠ pin e Statement.hash q := by
  obtain ⟨pre,q,tail,eq,n,fresh,diff⟩ := HashComparison.fresh_change f t i changed
  have next := inspect_next f t pre.length
  rw [eq,List.take_left,List.getElem?_append_right (Nat.le_refl pre.length),
    Nat.sub_self] at next
  exact ⟨pre,q,tail,eq,n,next,fresh,diff⟩

open scoped Classical

/-- For the address experiment the comparison endpoint must be the
encoded compression function. HashComparison.switched uses the ordinary
pinned hash, so use a separate cut with explicit baseline here. -/
def cut (baseline f : Table e) (t : Calls e A) (i : Nat) : Table e :=
  fun q => if q ∈ (requests f t).take i then f q else baseline q

theorem cut_local (baseline f g : Table e) (t : Calls e A) (i : Nat)
    (past : ∀ k ∈ (requests f t).take i, g k = f k) :
    cut baseline g t i = cut baseline f t i ∧
    (requests (cut baseline f t i) t).take (i+1) = (requests f t).take (i+1) := by
  constructor
  · funext k
    unfold cut
    rw [(HashComparison.frontier f g t i past).1]
    by_cases mem : k ∈ (requests f t).take i
    · rw [ite_eq_left mem,ite_eq_left mem,past k mem]
    · rw [ite_eq_right mem,ite_eq_right mem]
  · exact (HashComparison.frontier f (cut baseline f t i) t i
      (fun k mem => by rw [cut,ite_eq_left mem])).2

theorem cut_repeat (baseline f : Table e) (t : Calls e A)
    (pre : List (Key e)) (q : Key e) (tail : List (Key e))
    (atCut : requests f t = pre ++ q :: tail) (old : q ∈ pre) :
    cut baseline f t (pre.length+1) = cut baseline f t pre.length := by
  funext k
  unfold cut
  rw [atCut,(HashComparison.split_take pre q tail).1,(HashComparison.split_take pre q tail).2]
  by_cases hit : k = q
  · subst k
    simp [old]
  · simp [hit]

theorem cut_full (baseline f : Table e) (t : Calls e A) (n : Nat)
    (enough : (requests f t).length ≤ n) :
    resultOf (cut baseline f t n) t = resultOf f t := by
  apply HashComparison.tree_replay
  intro k mem
  rw [cut,List.take_of_length_le enough,ite_eq_left mem]

theorem cut_zero (baseline f : Table e) (t : Calls e A) : cut baseline f t 0 = baseline := by
  funext k
  simp [cut]

theorem endpoints (room : 178 ≤ e+10) (src : Source) (f g : Table e) :
    let t := build room src
    let d := ordinary t
    let b := compressed room t
    let base := tableOf room CompressionCaller.fixed
    resultOf (cut (pin e Statement.hash) f d 0) d = report Blake.hashes t ∧
    resultOf (cut base g b 0) b = report Blake.hashes t ∧
    resultOf (cut (pin e Statement.hash) f d 26) d = report (CompressionCaller.ideal f) t ∧
    resultOf (cut base g b 791) b = report (CompressionCaller.engine (port room g)) t := by
  dsimp only
  obtain ⟨left,right,_⟩ := bounds room src f g
  rw [cut_zero,cut_zero,cut_full _ _ _ _ left,cut_full _ _ _ _ right,
    concrete_agreement,(digest_fixed _).1,(digest_experiment f _).1,(compression_experiment room g _).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! Local stop laws. In the full recursion the caller passes through
all earlier events before reaching one of these commands. -/

theorem posted_first (h : Hashes) (idx i : Nat) (p : Ext.Elem) (ps : List Ext.Elem)
    (s : Seed) (q : Gkr.Request) (c : Slice) (go : Last → Task e) :
    (events h (cubics idx (p::ps) i s q c go)).head? = some (.request c.pos s q) := rfl

theorem stopped_read (h : Hashes) (idx i : Nat) (p : Ext.Elem) (ps : List Ext.Elem)
    (s : Seed) (q : Gkr.Request) (c : Slice) (go : Last → Task e)
    (bad : DenseGkr.fields (c.tape.take 24) 24 = false) :
    let xs := c.tape.take 24
    report h (cubics idx (p::ps) i s q c go) =
      ⟨.stopped (if xs.length < 24 then .coefficientsEOF else .coefficientsEncoding)
          idx i (c.skip xs.length) s,[.request c.pos s q]⟩ := by
  simp only [report,cubics,bad,Bool.false_eq_true,↓reduceIte,result,events]

theorem endpoint_stop (h : Hashes) (idx i : Nat) (p : Ext.Elem) (ps : List Ext.Elem)
    (s : Seed) (q : Gkr.Request) (c : Slice) (go : Last → Task e)
    (full : DenseGkr.fields (c.tape.take 24) 24 = true)
    (bad : Gkr.roundOK q (c.tape.take 24) = false) :
    report h (cubics idx (p::ps) i s q c go) =
      ⟨.stopped .endpoint idx i (c.skip 24) s,[.request c.pos s q]⟩ := by
  simp only [report,cubics,full,bad,Bool.false_eq_true,↓reduceIte,result,events]

theorem terminal_stop (h : Hashes) (tops ext : Words) (idx : Nat) (k : DenseGkr.Kind)
    (base : Ext.Elem) (go : Node → Task e) (m : Last)
    (full : DenseGkr.fields (m.input.tape.take k.count) k.count = true)
    (bad : before tops ext base m.req (m.input.tape.take k.count) k = false) :
    report h (terminal tops ext idx k base go m) =
      ⟨.stopped .terminal idx k.size (m.input.skip k.count) m.seed,[]⟩ := by
  simp only [report,terminal,full,bad,Bool.false_eq_true,↓reduceIte,result,events]

theorem virtual_stop (h : Hashes) (tops ext : Words) (base : Ext.Elem)
    (go : Node → Task e) (m : Last)
    (full : DenseGkr.fields (m.input.tape.take 204) 204 = true)
    (good : weighted tops ext 8 base m.req (m.input.tape.take 204) = true)
    (bad : virtualOK 8 m.point (m.input.tape.take 204) = false) :
    let xs := m.input.tape.take 204
    let task := terminal tops ext 0 (.standard 8 34) base go m
    report h task =
      ⟨.stopped .virtualColumns 0 24 (m.input.skip 204) (h.chain m.seed xs),
        [.seeded (.terminal (.standard 8 34)) m.seed xs]⟩ ∧
    cost compressionCost (paid h task) = 13 := by
  have len : (m.input.tape.take 204).length = 204 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp full).1
  dsimp only
  constructor
  · simp only [report,terminal,DenseGkr.Kind.count,show 6 * 34 = 204 from rfl,
      full,before,good,committed,bad,Bool.false_eq_true,↓reduceIte,result,events]
  · simp only [paid,terminal,DenseGkr.Kind.count,show 6 * 34 = 204 from rfl,
      full,before,good,committed,bad,Bool.false_eq_true,↓reduceIte,events,
      cost,List.map_cons,List.map_nil,slot,len]
    all_goals rfl

/-! First changes on the compression port use its own baseline. The
whole report is compared, including the stopping outcome and events.
The witness below is a genuine address in the original F-run. -/
theorem equal_step (baseline f : Table e) (t : Calls e A) (pre : List (Key e))
    (q : Key e) (tail : List (Key e)) (atCut : requests f t = pre ++ q :: tail)
    (same : f q = baseline q) :
    cut baseline f t (pre.length+1) = cut baseline f t pre.length := by
  funext k
  unfold cut
  rw [atCut,(HashComparison.split_take pre q tail).1,(HashComparison.split_take pre q tail).2]
  by_cases hit : k = q
  · subst k
    simp [same]
  · simp [hit]

theorem primitive_change (room : 178 ≤ e+10) (F : Primitive) (t : Task e) (i : Nat)
    (changed :
      resultOf (cut (tableOf room CompressionCaller.fixed) (tableOf room F)
        (compressed room t) i) (compressed room t) ≠
      resultOf (cut (tableOf room CompressionCaller.fixed) (tableOf room F)
        (compressed room t) (i+1)) (compressed room t)) :
    ∃ pre a tail, addresses F t = pre ++ a :: tail ∧ pre.length = i ∧
      inspect (compressed room t) (pre.map F) = .ask (pack room a) ∧
      a ∉ pre ∧ F a ≠ CompressionCaller.fixed a := by
  let base := tableOf room CompressionCaller.fixed
  let f := tableOf room F
  let tree := compressed room t
  have log : requests f tree = (addresses F t).map (pack room) :=
    (primitive_experiment room F t).2
  have lt : i < (addresses F t).length := by
    by_contra notLt
    have le : (requests f tree).length ≤ i := by
      rw [log,List.length_map]
      exact Nat.le_of_not_gt notLt
    exact changed ((cut_full base f tree i le).trans
      (cut_full base f tree (i+1) (Nat.le_succ_of_le le)).symm)
  let pre := (addresses F t).take i
  let a := (addresses F t)[i]
  let tail := (addresses F t).drop (i+1)
  have splitAtI : addresses F t = pre ++ a :: tail := by
    unfold pre a tail
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have len : pre.length = i := by
    unfold pre
    rw [List.length_take,Nat.min_eq_left lt.le]
  have packed : requests f tree =
      pre.map (pack room) ++ pack room a :: tail.map (pack room) := by
    rw [log,splitAtI,List.map_append,List.map_cons]
  have diff : cut base f tree ((pre.map (pack room)).length+1) ≠
      cut base f tree (pre.map (pack room)).length := by
    rw [List.length_map,len]
    exact fun he => changed (congrArg (fun g => resultOf g tree) he.symm)
  refine ⟨pre,a,tail,splitAtI,len,?_,?_,?_⟩
  · have next := block_next room F t i
    rw [List.getElem?_eq_getElem lt] at next
    exact next
  · intro old
    exact diff (cut_repeat base f tree _ _ _ packed (List.mem_map_of_mem old))
  · intro same
    apply diff
    apply equal_step base f tree _ _ _ packed
    unfold f base
    rw [lookup_pack,lookup_pack,same]

/-- A repeat witness persists even if any later layer stops. -/
theorem repeat_in_program (room : 178 ≤ e+10) (d : Digest)
    (v : View) (src : Source) (x : CompressionCaller.Input) :
    let f : Table e := fun _ => d
    let ks := requests f (ordinary (program room v src x))
    let q := CompressionCaller.linkKey e (CompressionCaller.reply d)
    ks[2]? = some q ∧ ks[4]? = some q ∧ ks[5]? = some q := by
  intro f ks q
  obtain ⟨a,b,c,_⟩ := CompressionCaller.repeat_path room x d
  have n := (CompressionCaller.ordinary_exact room x f).2.2
  have h2 : 2 < (requests f (CompressionCaller.calls room x)).length := by rw [n]; decide
  have h4 : 4 < (requests f (CompressionCaller.calls room x)).length := by rw [n]; decide
  have h5 : 5 < (requests f (CompressionCaller.calls room x)).length := by rw [n]; decide
  unfold ks
  rw [program,first_six,List.getElem?_append_left h2,List.getElem?_append_left h4,
    List.getElem?_append_left h5]
  exact ⟨a,b,c⟩

/-! Integrate with the existing observed reader. These statements import
the recorded verifier verdict, never a successful caller, a request
list equality, a chosen table, or a matched history as a premise. -/

theorem from_replay {d : Data} {v : View} {u : DenseWhir.Fold}
    (owner : App.decode d.owner = some v)
    (replay : DenseWhir.replay v d.challenges (ActionReadback.reference d)
      d.proof d.requests d.reads d.actions = some u) :
    ∃ b, reference d = some b := by
  obtain ⟨_,_,b,_,_,start,_⟩ := DenseGates.start replay
  refine ⟨b,?_⟩
  simp only [reference,owner,Bind.bind,Option.bind_some]
  exact start.front

theorem from_rejection {d : Data} {v : View} {ms : List CompressionOrder.Move}
    {why : CompressionStops.Halt}
    (read : CompressionStops.read d = .rejected v ms why) :
    ∃ b, reference d = some b := by
  obtain ⟨own,go,_⟩ := CompressionStops.rejection read
  simp only [CompressionStops.owner,Bind.bind,pure,Option.bind_eq_some_iff] at own
  obtain ⟨_,header,_,_,_,_,eq⟩ := own
  have dec : App.decode d.owner = some v := header.trans eq
  simp only [CompressionStops.execute,Bind.bind,Option.bind_eq_some_iff] at go
  obtain ⟨b,front,_⟩ := go
  refine ⟨b,?_⟩
  simp only [reference,dec,Bind.bind,Option.bind_some]
  exact front

attribute [local irreducible] CompressionCapture.check CompressionStops.read

theorem capture_prefix {d : Data} {bs : CompressionCapture.Bytes}
    (sel : CompressionCapture.check d bs = .bothMatched ∨
      CompressionCapture.check d bs = .plainStopped) :
    ∃ b, reference d = some b := by
  rcases sel with ok | stopped
  · obtain ⟨_,_,_,_,_,_,⟨_,_,bound,_⟩,_⟩ := CompressionCapture.accepted ok
    exact from_replay bound.entry.owner bound.entry.replay
  · obtain ⟨_,_,_,_,_,_,_,read,_⟩ := CompressionCapture.rejected stopped
    exact from_rejection read

theorem transcript_prefix {d : Data} {b : DenseGkr.State}
    (ok : reference d = some b) :
    ∃ v l r, App.decode d.owner = some v ∧ d.proof[136]? = some l ∧
      d.proof[137]? = some r ∧
      let x := DenseAbsorbs.prefixRun v d.challenges d.proof l r
      x.result = ⟨b.layer.seed,d.proof.drop 9294,50⟩ ∧
      d.reads = DenseGates.lookupRead v d.challenges l r ++ x.reads ++ b.rest.reads ∧
      d.actions = x.actions ++ b.rest.actions := by
  simp only [reference,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨v,dec,front⟩ := ok
  have run := DenseWhir.from_prefix front
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,start,_⟩ := run
  obtain ⟨l,r,_,lo,hi,_⟩ := DenseGkr.checked_front start
  exact ⟨v,l,r,dec,lo,hi,DenseAbsorbs.prefix_match front lo hi⟩

/-- Bad evidence and an actual modeled halt can coexist. The independent
comparison never turns an unresolved or stopped caller into success. -/
theorem not_complete (room : 178 ≤ e+10) (d : Data)
    (halted : ∀ a, result Blake.hashes (build room (source d)) ≠ .complete a) :
    reference d = none := by
  cases h : reference d with
  | none => rfl
  | some b => exact False.elim (halted (erase b) (registered room h).1)

/-! Scope and use

Build a task with build room (source d) or with the four Source arrays
directly. The room parameter is the existing 178-word capacity condition.
Use ordinary t on a digest table or compressed room t on a separate table
of serialized addresses. tableOf room F supplies any desired primitive.
inspect takes exactly the replies already obtained. resultOf returns all
events and the exit. The arbitrary_model and checked_exact comparisons
are separate from request construction.

Neither input authentication nor a comparison price follows from this
code. An unresolved entry records no calls inside this model and provides
no upper bound on unobserved physical execution. The final column check
uses the pinned virtual predicate. Its failure retains the final commit.
The next 11-bit gate, all later draws, WHIR, worker histories, other
components and parent invocations remain outside the segment. No change
to selection, budgets or probabilities is made.
-/

#print axioms step
#print axioms split_pair
#print axioms ordinary_run
#print axioms digest_experiment
#print axioms digest_fixed
#print axioms pack_injective
#print axioms lookup_pack
#print axioms blocks_run
#print axioms block_run
#print axioms compression_experiment
#print axioms primitive_experiment
#print axioms concrete_agreement
#print axioms concrete_rows
#print axioms move_calls
#print axioms audit_result
#print axioms audit_cubics
#print axioms standard_fixed
#print axioms test_at
#print axioms advance_iff
#print axioms model_iff
#print axioms model_fixed
#print axioms audit_terminal
#print axioms audit_one
#print axioms audit_layers
#print axioms Within.halt
#print axioms Within.stop
#print axioms Within.ordinary
#print axioms Within.seeded
#print axioms Within.request
#print axioms link_width
#print axioms within_cubics
#print axioms within_terminal
#print axioms within_layers
#print axioms within_program
#print axioms all_paths
#print axioms Within.full
#print axioms Within.cut
#print axioms paid_keys
#print axioms paid_posts
#print axioms paid_rows
#print axioms charged
#print axioms cost_le
#print axioms cost_rounds
#print axioms cost_ending
#print axioms cost_layout
#print axioms cost_schedule
#print axioms totals
#print axioms bounds
#print axioms completed
#print axioms enter_keys
#print axioms first_six
#print axioms enter_audit
#print axioms arbitrary_model
#print axioms parsed
#print axioms from_begin
#print axioms checked_exact
#print axioms registered
#print axioms registered_counts
#print axioms inspect_next
#print axioms inspect_final
#print axioms ordinary_next
#print axioms block_next
#print axioms repeat_visit
#print axioms first_visit
#print axioms cut_local
#print axioms cut_repeat
#print axioms cut_full
#print axioms cut_zero
#print axioms endpoints
#print axioms posted_first
#print axioms stopped_read
#print axioms endpoint_stop
#print axioms terminal_stop
#print axioms virtual_stop
#print axioms equal_step
#print axioms primitive_change
#print axioms repeat_in_program
#print axioms from_replay
#print axioms from_rejection
#print axioms capture_prefix
#print axioms transcript_prefix
#print axioms not_complete

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionRounds
end
