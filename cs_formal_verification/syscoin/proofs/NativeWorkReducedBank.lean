import NativeWorkReducedRecorded
import NativeWorkReducedLog
import NativeWorkProducer
import NativeWorkAppCommitment
import NativeWorkEventWire
import NativeWorkDispatchRecord
import NativeWorkDispatchExit
import NativeWorkFixedExecution
import GuestKeccak

/-!
FF09 v33. Fresh combined CPU capture through the first bridge.
Lean snapshot dd258feeff2c22b6568e49af75efe6e424856f1c.
Rust reviewed at 41ea51f40e3505fc4486d860fb40a7aec4a5c8bc.

* prover_pipeline/src/{lib,guests,work_dispatch}.rs. Calls 1 and 2
  follow the application in a fresh native Standard run. No resume.
* program_prover/src/proof_assembly.rs, full_statement_verifier/src/
  host_utils/{mod,fsv}.rs, program_proof.rs and recursion_chain.rs.
  The bridge receives the reduced Unrolled proof after set_recursion_chain
  and before appending this program's own endpoint to that preimage.
* execution_prover/src/prover/baby_bear/{ownership,pipeline,proof_artifacts}.rs,
  execution_prover/src/caps.rs and circuit_defs/trace_and_split/src/lib.rs.
  Private F09C is in natural coset order. Absorption uses tree order.
* v33-programs.json and trusted_programs.py pin the program identities
  and generated endpoint words. The FSV digest uses BOTH word counts.

The producer-side computation takes no child proof or verifier return.
The bridge input is read separately from the call record. No synthetic
Frame, Mark, Host, status or dispatch is constructed. Equality to a model
does not attest capture provenance, complete execution or deployment.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback

open NativeChain
open NC4.Sidecar (Word Words)
open NC4.Sparse (wordsOf bytesOf)
open V33.Guest (Buf)
open RetainedEpilogue (atWord)
open RetainedEpilogue.Unified
open RetainedEpilogue.Counted (Call)
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open CommitmentBook (EndPoint joinCap splitCap)
open CPU.Bridge.Sequence
open OpeningTrace (Frame)
open Recorded (Bank Item Portion Checked)
open DispatchExit (Entry)

abbrev Components := List Words

/-- The first block in the generated end-parameter trace is the padded PC.
The pin has four setup caps even if a machine has zero proof instances. -/
def setup : Words := (OpeningTrace.target 0).drop 16
def pc : Word := 3858172

theorem pinned_pc :
    (OpeningTrace.target 0).take 16 = pc :: List.replicate 15 0 := by
  decide +kernel

theorem first_cap : setup[0]? = some 2446911309 := by
  decide +kernel

attribute [local irreducible] Blake.hashes Statement.hash V33.Guest.keccak
  V33.Pinned.digest V33.Pinned.imageHash V33.Pinned.Unrolled.words
  V33.Pinned.Bridge.words V33.Pinned.Unified.words

theorem setup_size : setup.length = 512 := by
  have len : (OpeningTrace.target 0).length = 16 + 512 := OpeningTrace.target_width 0
  rw [setup,List.length_drop,len]

theorem setup_slot (i : Fin 4) :
    (setup.drop (128*i.val)).take 128 = registered i.val ∧
    ((setup.drop (128*i.val)).take 128).length = 128 := by
  constructor
  · change ((V33.Pinned.Unrolled.words.drop 16).drop (128*i.val)).take 128 = registered i.val
    rw [List.drop_drop,registered]
  · rw [List.length_take,List.length_drop,setup_size]
    omega

theorem setup_id :
    V33.Pinned.Anchors.endWords pc setup = OpeningTrace.target 0 ∧
    V33.Pinned.digest (V33.Pinned.Anchors.endWords pc setup) = V33.Pinned.unrolled := by
  have eq : V33.Pinned.Anchors.endWords pc setup = OpeningTrace.target 0 := by
    rw [V33.Pinned.Anchors.endWords,← pinned_pc,setup,List.take_append_drop]
  exact ⟨eq,by rw [eq]; exact OpeningTrace.target_id 0⟩

theorem unique_bank {k : Bank} (ok : k.valid) :
    k.caps = setup ∧ atWord k.registers 96 = pc := by
  have a := ok.2.2.1
  have len : (atWord k.registers 96 :: List.replicate 15 0).length = 16 := by
    rw [List.length_cons,List.length_replicate]
  have b := congrArg (List.take 16) a
  rw [V33.Pinned.Anchors.endWords,List.take_left' len,pinned_pc] at b
  exact ⟨by rw [setup,← a,V33.Pinned.Anchors.endWords,List.drop_left' len],
    (List.cons.inj b).1⟩

/-! ### Host identity and chronological owner association

The input type is a projection of private records, not a new file format.
Entries contain the original header words, image arrays and ND bytes,
and the measured setup and exit words. Binary handles are collected
separately in call order. A handle is not a program ordinal.
-/

def w32 (n : Nat) := BitVec.ofNat 32 n
def wide (x : Nat) : Words := [w32 x,w32 (x / 2^32)]

def fsvDigest (e : Entry) : Buf :=
  let b := e.input.bin
  let t := e.input.text
  List.ofFn (V33.Guest.keccak (bytesOf (wide (b.size / 4) ++ wide (t.size / 4)) ++
    ArchiveReader.bytes b ++ ArchiveReader.bytes t))

def unrolledID := V33.Guest.be 32
  0x5a10a331f452b7d0cf07ebd4a40a5fb3054c8c976e1ed74841abdf51013fdf1b
def bridgeID := V33.Guest.be 32
  0xc4364c4d53a176d1ce7cc86fe6ac8ec7566d501595a98dcf6cc80c058b0b6355

def sized (n : Nat) : Prop := n % 4 = 0 ∧ n / 4 < 2^32
instance sizedDecidable (n : Nat) : Decidable (sized n) := by unfold sized; infer_instance

def headerOK (batch : BitVec 64) (tag : Word) (e : Entry) : Prop :=
  let h := e.input.header
  sized e.input.bin.size ∧ sized e.input.text.size ∧ sized e.input.tape.length ∧
    h = wide batch.toNat ++ [tag,atWord h 3,atWord h 4,w32 (e.input.bin.size / 4),
      w32 (e.input.text.size / 4),w32 (e.input.tape.length / 4)]

instance headerDecidable (batch : BitVec 64) (tag : Word) (e : Entry) :
    Decidable (headerOK batch tag e) := by unfold headerOK; infer_instance

/-- memoryPrograms is the independent projection of inventory.searches:
some launch.program for role memory and none for every other role.
References, upper and snapshots are from registrations() on the probe log.
Keep missing observations outside the completed-record checker below. -/
structure Archive where
  batch : BitVec 64
  calls : List Entry
  handles : List (BitVec 64)
  upper : Nat
  snapshots : List (Nat × Buf)
  references : List (Option Nat)
  memoryPrograms : List (Option Nat)
  starts : Buf
  events : Buf

def Archive.launch (a : Archive) := a.references.idxOf (some 1)

def routing (a : Archive) : Prop :=
  4 ≤ a.calls.length ∧ a.handles.length = a.calls.length ∧ a.upper = a.calls.length ∧
  a.snapshots.map Prod.fst = List.range a.calls.length ∧
  a.references = a.memoryPrograms ∧ a.references.filterMap id = List.range a.calls.length ∧
  a.references[a.launch]? = some (some 1)

instance routeDecidable (a : Archive) : Decidable (routing a) := by
  unfold routing
  infer_instance

theorem owner_order {a : Archive} (ok : routing a) :
    a.memoryPrograms[a.launch]? = some (some 1) ∧
    (a.references.filterMap id).Nodup ∧
    ∀ (i : Nat) (b : Nat × Buf), a.snapshots[i]? = some b → b.1 = i := by
  obtain ⟨_,_,_,ids,same,order,atOne⟩ := ok
  refine ⟨by rw [← same]; exact atOne,by rw [order]; exact List.nodup_range,?_⟩
  intro i b loc
  have pos : (List.range a.calls.length)[i]? = some b.1 := by
    rw [← ids,List.getElem?_map,loc,Option.map_some]
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp pos
  rw [List.length_range] at lt
  rw [List.getElem?_range lt,Option.some.injEq] at pos
  exact pos.symm

/-! ### Decode the reduced producer's F09C payload

The standalone vectors precede the four BTreeMap entries in this wire.
Each small cap has two cosets of eight digests. Extended-control BLAKE
uses eight cosets of two digests. A full re-encoding comparison checks
each count, boundary, sequence number, family key and the end of input.
Bounds before allocation are the existing native count and I/T bounds.
-/

structure Owner where
  regs : List EndPoint
  last : EndPoint
  tops : Components
  «standalone» : Components
  add : Components
  jump : Components
  shift : Components
  mem : Components
  blake : Components

def Owner.registers (o : Owner) := (o.regs ++ [o.last]).flatMap EndPoint.emit
def Owner.machines (o : Owner) := o.add.length + o.jump.length + o.shift.length + o.mem.length
def Owner.total (o : Owner) := o.machines + o.standalone.length + o.blake.length

def smallCaps (xs : Components) : Words :=
  w32 xs.length :: xs.flatMap CommitmentBook.App.pair

def blakeCaps (xs : Components) : Words :=
  if xs.isEmpty then [0] else
    [1,1991,w32 xs.length] ++ xs.flatMap fun cap =>
      8 :: CommitmentBook.Producer.records 2 (splitCap false cap)

def encode (batch handle : BitVec 64) (o : Owner) : Words :=
  [0x43393046] ++ wide batch.toNat ++ wide handle.toNat ++ [0,1,0,0] ++
  (o.regs ++ [o.last]).flatMap CommitmentBook.Producer.raw ++
  [w32 o.tops.length] ++ o.tops.zipIdx.flatMap (fun t => [w32 t.2,8] ++ t.1) ++
  smallCaps o.standalone ++ [4,1] ++ smallCaps o.add ++ [2] ++ smallCaps o.jump ++
  [3] ++ smallCaps o.shift ++ [16] ++ smallCaps o.mem ++ blakeCaps o.blake

def geometry (o : Owner) : Prop :=
  o.regs.length = 32 ∧ o.registers.length = 99 ∧
  o.last.value = pc ∧ atWord o.registers 96 = pc ∧ atWord o.registers 0 = 0 ∧
  4 ≤ o.last.time ∧ o.last.time < 2^38 ∧ (o.last.time - 4) % 4 = 0 ∧
  o.regs.all (fun r => decide (r.time < o.last.time)) = true ∧
  0 < o.machines ∧ o.total ≤ 4095 ∧ 0 < o.tops.length ∧ o.tops.length ≤ 8 ∧
  o.tops.length = o.standalone.length ∧ o.tops.all (fun t => decide (t.length = 8)) = true ∧
  (o.standalone ++ o.add ++ o.jump ++ o.shift ++ o.mem ++ o.blake).all
    (fun c => decide (c.length = 128)) = true

instance geometryDecidable (o : Owner) : Decidable (geometry o) := by
  unfold geometry
  infer_instance

/-- At the sequence count. The stride is 1 + 2 * (1 + 8 * 8). -/
def pairs : Words → Option (Components × Words)
  | [] => none
  | n :: rest =>
    if n.toNat ≤ 4095 then
      some ((List.range n.toNat).map (fun j => CommitmentBook.App.pick rest (131*j)),
        rest.drop (131*n.toNat))
    else none

def large : Words → Option Components
  | [_] => some []
  | _ :: _ :: n :: rest =>
    if n.toNat ≤ 4095 then
      some ((List.range n.toNat).map fun j =>
        joinCap false ((List.range 8).map fun t =>
          (rest.drop (137*j+2+17*t)).take 16))
    else none
  | _ => none

def decodeBody (ws : Words) : Option Owner := do
  let regs ← (List.range 32).mapM (CommitmentBook.Producer.endpoint ws)
  let last ← CommitmentBook.Producer.endpoint ws 32
  let n ← ws[108]?
  if n.toNat ≤ 8 then
    let tops := (List.range n.toNat).map fun j => (ws.drop (111+10*j)).take 8
    let (it,r) ← pairs (ws.drop (109+10*n.toNat))
    let (a,r) ← pairs (r.drop 2)
    let (b,r) ← pairs (r.drop 1)
    let (c,r) ← pairs (r.drop 1)
    let (d,r) ← pairs (r.drop 1)
    let bl ← large r
    some ⟨regs,last,tops,it,a,b,c,d,bl⟩
  else none

def decodeOwner (batch handle : BitVec 64) (raw : Buf) : Option Owner := do
  let ws ← ReleaseStream.le32 raw
  let o ← decodeBody ws
  if geometry o ∧ ws = encode batch handle o then some o else none

variable {a : Archive} {h : BitVec 64} {raw : Buf} {o : Owner}

theorem owner_source (ok : decodeOwner a.batch h raw = some o) :
    geometry o ∧ raw = bytesOf (encode a.batch h o) ∧
    ∃ ws, wordsOf raw = some ws ∧ decodeBody ws = some o ∧
      (List.range 32).mapM (CommitmentBook.Producer.endpoint ws) = some o.regs ∧
      CommitmentBook.Producer.endpoint ws 32 = some o.last := by
  unfold decodeOwner at ok
  obtain ⟨ws,src,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,body,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i guardOK
    cases Option.some.inj test
    rw [ReleaseStream.le32_eq] at src
    have data := (NC4.Sparse.bytes_words src).symm.trans (congrArg bytesOf guardOK.2)
    refine ⟨guardOK.1,data,ws,src,body,?_⟩
    unfold decodeBody at body
    obtain ⟨regs,rs,more⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨last,pcRow,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨n,_,more⟩ := Option.bind_eq_some_iff.mp more
    split at more
    · obtain ⟨⟨it,r⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨m,r1⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨j,r2⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨s,r3⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨d,r4⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨bl,_,eq⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj eq
      exact ⟨rs,pcRow⟩
    · contradiction
  · contradiction


/-! ### Recover the 42 words from the actual memory launch

The application diagnostic uses a local one-start file. Here the references,
positions and verification and report indices are those of the whole log.
All other starts remain in the inventory. Neither the ND challenge nor a
component's proposed challenge is an input to the seed computation. -/

def taggedCaps (tag : Word) (cs : Components) : Words :=
  (if cs.isEmpty then [] else tag :: List.replicate 15 0) ++ cs.flatten

def Owner.message (o : Owner) : Words :=
  o.registers ++ List.replicate 13 0 ++
    taggedCaps 1 o.add ++ taggedCaps 2 o.jump ++ taggedCaps 3 o.shift ++ taggedCaps 16 o.mem ++
    ((if o.standalone.isEmpty then [] else 255 :: List.replicate 15 0) ++
      (o.standalone.zip o.tops).flatMap (fun t => t.1 ++ t.2 ++ List.replicate 8 0)) ++
    taggedCaps 1991 o.blake

def Owner.seed (o : Owner) := Blake.hashes.hash o.message
def lo (n : UInt64) := w32 n.toNat
def hi (n : UInt64) := w32 (n.toNat / 2^32)
def draw (o : Owner) (n : UInt64) := Statement.workSeed o.seed (lo n) (hi n)
def bank (o : Owner) (n : UInt64) : Bank :=
  ⟨setup,o.registers,Statement.challenges (draw o n)⟩

theorem valid {n : UInt64} (shape : geometry o) : (bank o n).valid := by
  obtain ⟨_,size,_,pos,zero,_⟩ := shape
  have ch := Statement.canonical_draw (draw o n)
  refine ⟨setup_size,size,?_,zero,ch.1,ch.2⟩
  change V33.Pinned.Anchors.endWords (atWord o.registers 96) setup = _
  rw [pos]
  exact setup_id.1

def searchNonce (e : Observed.Event) : Option UInt64 :=
  match e with
  | .verification .. => none
  | .search _ _ _ _ n => some n

def isWinner (e : Observed.Event) (seed : Words) (n : UInt64) : Bool :=
  match e with
  | .verification .. => false
  | .search s bits ns ps u =>
    decide (s = seed ∧ bits = 19 ∧ u = n ∧ ns.length = 2 ∧ ps.length = 2 ∧
      some n.toNat ∈ ps)

def search (a : Archive) (o : Owner) : Option UInt64 := do
  let (rs,es) ← EventWire.checkPair a.starts a.events
  let r ← rs[a.launch]?
  let v ← r.verification
  let j ← r.report
  let e ← es[j]?
  let n ← searchNonce e
  if rs.length = a.references.length ∧ r.seed = List.ofFn o.seed ∧ r.bits = 19 ∧
     r.cores = 2 ∧ es[v]? = some (.verification r.seed n 19) ∧
     isWinner e r.seed n = true ∧ (draw o n 0).toNat ≤ Statement.threshold
    then some n else none

variable {n : UInt64}

structure SearchAt (a : Archive) (o : Owner) (n : UInt64) : Prop where
  found : ∃ rs es v j ns ps,
    EventWire.checkPair a.starts a.events = some (rs,es) ∧
    rs.length = a.references.length ∧
    rs[a.launch]? = some ⟨List.ofFn o.seed,19,2,some v,some j⟩ ∧
    es[v]? = some (.verification (List.ofFn o.seed) n 19) ∧
    es[j]? = some (.search (List.ofFn o.seed) 19 ns ps n) ∧
    ns.length = 2 ∧ ps.length = 2 ∧ some n.toNat ∈ ps
  nonce : SuffixWire.nonce (lo n) (hi n) = n
  work : (draw o n 0).toNat ≤ 8191

theorem searched (ok : search a o = some n) : SearchAt a o n := by
  unfold search at ok
  obtain ⟨⟨rs,es⟩,pair,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,atR,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨v,atV,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨j,atJ,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨e,atE,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨u,_,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i yes
    cases Option.some.inj test
    obtain ⟨len,seed,bits,cores,ver,hit,pow⟩ := yes
    rw [Statement.work_bits.1] at pow
    refine ⟨?_,(SuffixWire.nonce_iff ..).mpr ⟨rfl,rfl⟩,pow⟩
    cases e with
    | verification => simp [isWinner] at hit
    | search s w ns ps z =>
      simp only [isWinner,decide_eq_true_eq] at hit
      obtain ⟨hs,hw,hz,ln,lp,win⟩ := hit
      refine ⟨rs,es,v,j,ns,ps,pair,len,?_,?_,?_,ln,lp,win⟩
      · rw [atR,← seed,← bits,← cores,← atV,← atJ]
      · rw [← seed]
        exact ver
      · rw [atE,hs,seed,hw,hz]
  · contradiction

theorem challenge (shape : geometry o) (ok : SearchAt a o n) :
    Statement.challengeOK (bank o n).bankHeader o.seed (lo n) (hi n) = true :=
  Statement.challengeOK_iff.mpr ⟨ok.work,Bank.external (valid shape)⟩

/-! ### Independent setup, measured exit and registration

prepare uses the length of the bridge ND buffer, never its words. The primary route uses both
host-loaded images. For diagnostics, decodeOwner and search can run
before the two images or the bridge input become available. -/

structure Source where
  fromCall : Entry
  bridge : Entry
  handle : BitVec 64
  snapshot : Buf
  owner : Owner
  winner : UInt64

def Source.key (s : Source) : Bank := bank s.owner s.winner

def linked (a : Archive) (s : Source) : Prop :=
  headerOK a.batch 1 s.fromCall ∧ headerOK a.batch 2 s.bridge ∧
  s.fromCall.result.caps = setup ∧ s.fromCall.result.registers = s.owner.registers ∧
  atWord s.fromCall.input.header 3 = w32 s.owner.machines ∧
  atWord s.fromCall.input.header 4 = w32 s.owner.blake.length ∧
  fsvDigest s.fromCall = unrolledID ∧ fsvDigest s.bridge = bridgeID

instance linkedDecidable (a : Archive) (s : Source) : Decidable (linked a s) := by
  unfold linked
  infer_instance

def prepare (a : Archive) : Option Source := do
  if routing a then
    let producer ← a.calls[1]?
    let bridge ← a.calls[2]?
    let handle ← a.handles[1]?
    let (id,wire) ← a.snapshots[1]?
    let o ← decodeOwner a.batch handle wire
    let n ← search a o
    let s : Source := ⟨producer,bridge,handle,wire,o,n⟩
    if id = 1 ∧ linked a s then some s else none
  else none

structure Prepared (a : Archive) (s : Source) : Prop where
  routes : routing a
  fromHost : a.calls[1]? = some s.fromCall
  toHost : a.calls[2]? = some s.bridge
  binary : a.handles[1]? = some s.handle
  ownerAt : a.snapshots[1]? = some (1,s.snapshot)
  role : a.memoryPrograms[a.launch]? = some (some 1)
  ownerWire : decodeOwner a.batch s.handle s.snapshot = some s.owner
  encoded : s.snapshot = bytesOf (encode a.batch s.handle s.owner)
  shape : geometry s.owner
  report : SearchAt a s.owner s.winner
  binds : linked a s
  usable : s.key.valid
  recomputed : Statement.challengeOK s.key.bankHeader s.owner.seed
    (lo s.winner) (hi s.winner) = true

variable {s : Source}

theorem prepared (ok : prepare a = some s) : Prepared a s := by
  unfold prepare at ok
  split at ok
  · rename_i route
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,two,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b,binary,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨i,wire⟩,atOwner,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨x,read,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨w,work,test⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at test
    split at test
    · rename_i yes
      obtain ⟨eq,bound⟩ := yes
      subst i
      cases Option.some.inj test
      obtain ⟨shape,enc,_⟩ := owner_source (a := a) read
      have report := searched work
      exact ⟨route,one,two,binary,atOwner,(owner_order route).1,read,enc,shape,report,
        bound,valid shape,challenge shape report⟩
    · contradiction
  · contradiction

/-- Any original frame for that measured exit has precisely this bank.
The setup and PC identity do not depend on its RV state or cuts. -/
theorem prepared_frame {g : Frame} (p : Prepared a s) (host : g.call = s.fromCall) :
    Recorded.bankOf g s.key.challenges = s.key ∧
    g.params = OpeningTrace.target 0 ∧ V33.Pinned.digest g.params = V33.Pinned.unrolled := by
  obtain ⟨_,_,caps,regs,_⟩ := p.binds
  have key : Recorded.bankOf g s.key.challenges = s.key := by
    simp only [Recorded.bankOf,host,caps,regs,Source.key,bank]
  have params : g.params = OpeningTrace.target 0 := by
    rw [OpeningTrace.Frame.params,host,caps,regs]
    exact p.usable.2.2.1
  exact ⟨key,params,by rw [params]; exact OpeningTrace.target_id 0⟩


/-! ### Parent input, with no trusted bank parameter

The first test runs independently of all standalone files. On the fresh
route the chain was initialized with the application endpoint. Its eight
slots still have only the first entry populated when the producer attaches
the preimage. The five inactive delegation counts precede the memory nonce.
This test alone says nothing about parsing the intervening components.
-/

def appChain : Words := List.ofFn V33.Pinned.app ++ List.replicate 56 0

def trailer (s : Source) : Last := ⟨lo s.winner,hi s.winner,appChain⟩

theorem trailer_length (s : Source) : (trailer s).source.length = 71 := by
  simp [trailer,Last.source,appChain]

theorem header_length (p : Prepared a s) : s.key.words.length = 653 := by
  obtain ⟨caps,regs,_,_,ch,_⟩ := p.usable
  rw [Bank.words,List.length_append,List.length_append,caps,regs,ch]

def boundary (s : Source) : Option Words := do
  let ws ← ReleaseStream.le32 s.bridge.input.tape
  if 653+6+71 ≤ ws.length ∧ ws.take 653 = s.key.words ∧
      ws.drop (ws.length-71) = (trailer s).source then some ws else none

variable {ws : Words}

theorem bounded (p : Prepared a s) (ok : boundary s = some ws) :
    wordsOf s.bridge.input.tape = some ws ∧
    DispatchExit.joined s.fromCall s.bridge = true ∧
    ws.take 512 = setup ∧ (ws.drop 512).take 99 = s.owner.registers ∧
    (ws.drop 611).take 42 = Statement.challenges (draw s.owner s.winner) ∧
    ∃ middle : Words, 6 ≤ middle.length ∧
      ws = s.key.words ++ (middle ++ (trailer s).source) := by
  unfold boundary at ok
  obtain ⟨w,read,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · rename_i yes
    have eq := Option.some.inj test
    subst ws
    obtain ⟨minSize,head,tail⟩ := yes
    rw [ReleaseStream.le32_eq] at read
    have rest : w = s.key.words ++ w.drop 653 := by
      rw [← head,List.take_append_drop]
    have parts : w = s.fromCall.result.caps ++
        (s.fromCall.result.registers ++ (s.key.challenges ++ w.drop 653)) := by
      obtain ⟨_,_,caps,regs,_⟩ := p.binds
      rw [caps,regs]
      exact rest.trans (by simp only [Bank.words,Source.key,bank,List.append_assoc])
    obtain ⟨_,_,caps,regs,_⟩ := p.binds
    have capLen : s.fromCall.result.caps.length = 512 := by rw [caps,setup_size]
    have regLen : s.fromCall.result.registers.length = 99 := by
      rw [regs]
      exact p.usable.2.1
    have joined := (DispatchExit.joined_iff s.fromCall s.bridge).mpr
      ⟨w,read,by intro emp; simp [emp] at capLen,regLen,_,parts⟩
    obtain ⟨_,setupWords,exitWords⟩ := OpeningTrace.joined_bank joined capLen read
    refine ⟨read,joined,setupWords.trans caps,exitWords.trans regs,?_,?_⟩
    · have len : (s.fromCall.result.caps ++ s.fromCall.result.registers).length = 611 := by
        rw [List.length_append,capLen,regLen]
      have part := parts
      rw [← List.append_assoc] at part
      change (w.drop 611).take 42 = s.key.challenges
      rw [part,List.drop_left' len,List.take_left' p.usable.2.2.2.2.1]
    · let m := w.length - 71 - 653
      have sep : (w.drop 653).drop m = (trailer s).source := by
        rw [List.drop_drop,show 653+m = w.length-71 by unfold m; omega,tail]
      refine ⟨(w.drop 653).take m,?_,?_⟩
      · rw [List.length_take,List.length_drop]
        unfold m
        omega
      · rw [← sep,List.take_append_drop]
        exact rest
  · contradiction

/-- A producer export per I/T sequence. evaluations is an independent
192-word LE32 table for this sequence, not an offset into proof.le32.
The sequence is local to dispatch 1, never the application table index. -/
structure Part where
  seq : Nat
  evaluations : Buf
  files : LogReadback.Files

def part (s : Source) (b : Part) : Option Item := do
  let ts ← s.owner.tops[b.seq]?
  let mem ← s.owner.standalone[b.seq]?
  let vals ← ReleaseStream.le32 b.evaluations
  if vals.length = 192 then some ⟨⟨b.seq,s.key.challenges,ts,mem,vals⟩,b.files⟩ else none

def assemble (s : Source) : List Part → Option (List Item)
  | [] => some []
  | b :: bs => do
    let x ← part s b
    let xs ← assemble s bs
    return (x :: xs)

variable {bs : List Part} {xs : List Item} {i : Nat} {u : Item} {x : Call Piece}

theorem assembled (ok : assemble s bs = some xs) :
    bs.length = xs.length ∧
    ∀ (i : Nat) u, xs[i]? = some u → ∃ b, bs[i]? = some b ∧ part s b = some u := by
  induction bs generalizing xs with
  | nil =>
    rw [assemble,Option.some.injEq] at ok
    subst xs
    exact ⟨rfl,by simp⟩
  | cons b bs ih =>
    rw [assemble] at ok
    obtain ⟨a,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,tail,ret⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj ret
    obtain ⟨len,each⟩ := ih tail
    refine ⟨by rw [List.length_cons,List.length_cons,len],?_⟩
    intro j z atZ
    cases j with
    | zero =>
      have eq : a = z := Option.some.inj atZ
      exact ⟨b,rfl,eq ▸ one⟩
    | succ j => exact each j z atZ

theorem part_source {b : Part} (ok : part s b = some u) :
    b.seq = u.slot.seq ∧ b.files = u.files ∧
    s.owner.tops[b.seq]? = some u.slot.tops ∧
    s.owner.standalone[b.seq]? = some u.slot.memory ∧
    b.evaluations = bytesOf u.slot.products ∧ u.slot.products.length = 192 := by
  unfold part at ok
  obtain ⟨ts,tops,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨mem,cap,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨vals,read,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i size
    cases Option.some.inj test
    rw [ReleaseStream.le32_eq] at read
    exact ⟨rfl,rfl,tops,cap,(NC4.Sparse.bytes_words read).symm,size⟩
  · contradiction

/-! ### Close the remaining delegation and recursion suffix

Cross-check every family and occurrence in its native order, including
empty lists. The verifier product is checked on the actual returned
factors. Neither input to the equality is a successful host verdict.
-/

def memories (xs : Calls) : Components := xs.map fun c => c.after.memory
def windows (xs : Calls) : Components := xs.map fun c => c.after.tops

def sameCaps (o : Owner) (b : Body) : Prop :=
  o.add = memories b.add ∧ o.jump = memories b.jump ∧ o.shift = memories b.shift ∧
  o.mem = memories b.mem ∧ o.standalone = memories b.it ∧ o.tops = windows b.it ∧
  o.blake = memories b.blake

instance compareCaps (o : Owner) (b : Body) : Decidable (sameCaps o b) := by
  unfold sameCaps
  infer_instance

private theorem main_msg (t : Word) (cs : Calls) :
    taggedCaps t (memories cs) = mainWords t cs := by
  have cap : (memories cs).flatten = cs.flatMap (fun x => x.after.memory) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (x.after.memory :: memories xs).flatten = _
      rw [List.flatten_cons,List.flatMap_cons,ih]
  rw [taggedCaps,cap,mainWords,tag]
  cases cs <;> rfl

private theorem standalone_msg (cs : Calls) :
    ((if (memories cs).isEmpty then [] else (255 : Word) :: List.replicate 15 0) ++
      ((memories cs).zip (windows cs)).flatMap
        (fun t => t.1 ++ t.2 ++ List.replicate 8 0)) = itWords cs := by
  have eq : ((memories cs).zip (windows cs)).flatMap
        (fun t => t.1 ++ t.2 ++ List.replicate 8 (0 : Word)) =
      cs.flatMap (fun c => c.after.memory ++ c.after.tops ++ List.replicate 8 0) := by
    induction cs with
    | nil => rfl
    | cons c xs ih =>
      change ((c.after.memory,c.after.tops) :: (memories xs).zip (windows xs)).flatMap
        (fun t => t.1 ++ t.2 ++ List.replicate 8 (0 : Word)) = _
      rw [List.flatMap_cons,List.flatMap_cons,ih]
  rw [eq,itWords,tag]
  cases cs <;> rfl

variable {g : Frame} {b : Body} {p : Portion} {q : Readout}

theorem message_eq (equal : sameCaps o b) (regs : g.call.result.registers = o.registers) :
    message g b = o.message := by
  obtain ⟨a,j,t,m,c,w,d⟩ := equal
  rw [message,regs,Owner.message,a,j,t,m,c,w,d,main_msg,main_msg,main_msg,
    main_msg,standalone_msg,main_msg]

theorem machines_eq (equal : sameCaps o b) : b.machines = o.machines := by
  obtain ⟨a,j,t,m,_⟩ := equal
  simp only [Body.machines,Owner.machines,a,j,t,m,memories,List.length_map]

def sums (s : Source) (b : Body) : Statement.Totals :=
  ⟨s.owner.message,b.order.foldl (fun z y => Ext.mul z y.after.rd) Ext.one,
    b.order.foldl (fun z y => Ext.mul z y.after.wr) Ext.one⟩

def blakeStep (s : Source) := Delegation.callback blakeCallback s.key.bankHeader

def withBlake (p : Portion) (ds : Calls) : Body :=
  ⟨p.add,p.jump,p.shift,p.mem,p.it,ds⟩

def finish (s : Source) (p : Portion) : Option Readout := do
  let d ← region (blakeStep s) false (p.machines + p.it.length) p.rest
  let z ← ending d.rest
  let b := withBlake p d.calls
  if z.lo = lo s.winner ∧ z.hi = hi s.winner ∧ z.preimage = appChain ∧
     sameCaps s.owner b ∧
     Statement.sameProduct (sums s b) (Statement.initialProducts s.key.bankHeader) = true
    then some ⟨s.key.challenges,b,z⟩ else none

structure Closed (s : Source) (p : Portion) (q : Readout) : Prop where
  ext : q.ext = s.key.challenges
  prefixEq : p = Recorded.portionOf q (LogReadback.following q)
  tailEq : p.rest = OpeningTrace.block (blocks q.body.blake) ++ (trailer s).source
  last : q.last = trailer s
  width : q.last.preimage.length = 64
  exactCaps : sameCaps s.owner q.body
  blake : Walks (blakeStep s) q.body.blake
  budget : q.body.size ≤ 4095
  products : Statement.sameProduct (sums s q.body)
    (Statement.initialProducts s.key.bankHeader) = true

theorem closed (ok : finish s p = some q) : Closed s p q := by
  unfold finish at ok
  obtain ⟨d,step,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,last,test⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at test
  split at test
  · rename_i yes
    obtain ⟨l,h,pre,eq,prod⟩ := yes
    cases Option.some.inj test
    have read := region_sound step
    obtain ⟨tail,len⟩ := ending_sound last
    have zEq : z = trailer s := by
      change Last.mk z.lo z.hi z.preimage = Last.mk (lo s.winner) (hi s.winner) appChain
      rw [l,h,pre]
    have suffix := read.source
    rw [tail] at suffix
    have bound := read.bound
    rw [read.count] at bound
    refine ⟨rfl,?_,?_,zEq,len,eq,read.series,bound,prod⟩
    · exact congrArg (fun t : Words => Recorded.Portion.mk p.add p.jump p.shift p.mem p.it t) suffix
    · rw [zEq] at suffix
      exact suffix
  · contradiction


/-- No caller-selected bank, setup, offset, cut, preimage, proof length,
component ordinal, nonce, or accepted verdict enters this function. -/
def inspect (a : Archive) (bs : List Part) : Option (Source × List Item × Readout) := do
  let s ← prepare a
  let _ws ← boundary s
  let xs ← assemble s bs
  let p ← Recorded.parent s.key xs s.bridge.input.tape
  let q ← finish s p
  return (s,xs,q)

def portion (q : Readout) := Recorded.portionOf q (LogReadback.following q)

structure Report (a : Archive) (bs : List Part) (s : Source) (xs : List Item)
    (q : Readout) : Prop where
  source : Prepared a s
  input : ∃ ws, boundary s = some ws
  join : DispatchExit.joined s.fromCall s.bridge = true
  records : assemble s bs = some xs
  read : Recorded.parent s.key xs s.bridge.input.tape = some (portion q)
  prior : Recorded.ParsedPrefix s.key xs s.bridge.input.tape (portion q)
  endRead : Closed s (portion q) q

theorem inspected (ok : inspect a bs = some (s,xs,q)) : Report a bs s xs q := by
  unfold inspect at ok
  obtain ⟨u,source,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,input,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ys,items,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨y,first,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨z,rest,ret⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨es,ep⟩ := Prod.mk.inj (Option.some.inj ret)
  obtain ⟨ex,eq⟩ := Prod.mk.inj ep
  subst u ys z
  have complete := closed rest
  have e : y = portion q := complete.prefixEq
  subst y
  have prev := prepared source
  exact ⟨prev,⟨w,input⟩,(bounded prev input).2.1,items,first,Recorded.parsed first,complete⟩

theorem whole (r : Report a bs s xs q) :
    s.bridge.input.tape = bytesOf (Recorded.lead s.key (portion q) ++
      ((blocks q.body.it).flatten ++ (OpeningTrace.block (blocks q.body.blake) ++
        (trailer s).source))) ∧
    q.body.machines = s.owner.machines ∧
    bs.length = q.body.it.length ∧
    q.body.size ≤ 4095 ∧
    q.last.preimage = appChain ∧ SuffixWire.nonce q.last.lo q.last.hi = s.winner := by
  have tape := r.prior.bytes
  rw [r.endRead.tailEq] at tape
  refine ⟨tape,machines_eq r.endRead.exactCaps,(assembled r.records).1.trans
    r.prior.batch.count,r.endRead.budget,?_,?_⟩
  · exact congrArg Last.preimage r.endRead.last
  · rw [r.endRead.last]
    exact r.source.report.nonce

theorem occurrence (r : Report a bs s xs q) (hit : q.body.it[i]? = some x) :
    ∃ (b : Part) (u : Item) (v : Checked), bs[i]? = some b ∧ b.seq = i ∧ b.files = u.files ∧
      b.evaluations = bytesOf u.slot.products ∧
      s.owner.tops[i]? = some u.slot.tops ∧ s.owner.standalone[i]? = some u.slot.memory ∧
      Recorded.ReadAt s.key xs s.bridge.input.tape (portion q) i u x v ∧
      q.body.order[s.owner.machines+i]? = some x ∧
      (CPU.indices q.cuts.bins)[s.owner.machines+i]? = some (.inits_and_teardowns,i) ∧
      atWord s.fromCall.input.header 3 = w32 q.body.machines ∧
      x.after = u.slot.answer := by
  obtain ⟨u,v,read⟩ := Recorded.read_at r.prior (i := i) (x := x) hit
  obtain ⟨b,atB,file⟩ := (assembled r.records).2 i u read.item
  obtain ⟨seq,assoc,tops,mem,src,_⟩ := part_source file
  have pos := seq.trans read.checked.seq
  rw [pos] at tops mem
  have ordinal := machines_eq r.endRead.exactCaps
  obtain ⟨_,_,one,two⟩ := LogReadback.table_at hit
  rw [ordinal] at one two
  obtain ⟨_,_,_,_,count,_⟩ := r.source.binds
  exact ⟨b,u,v,atB,pos,assoc,src,tops,mem,read,one,two,by rw [count,ordinal],read.result⟩

/-! ### Equivalence to the original reader at the measured child

A frame is quantified only in the transfer lemmas. Its call must be the
measured record. No value of Frame.entry or Frame.cuts was used above.
-/

theorem bank_eq (r : Report a bs s xs q) (host : g.call = s.fromCall) :
    Recorded.bankOf g q.ext = s.key := by
  rw [r.endRead.ext]
  exact (prepared_frame r.source host).1

theorem at_frame (r : Report a bs s xs q) (host : g.call = s.fromCall) :
    s.bridge.input.tape = bytesOf (framed g q) ∧
    Parsed (Recorded.reader xs) g (framed g q) q := by
  have key := bank_eq r host
  have prior := r.prior
  rw [← key] at prior
  have good := prior.bank
  have bl := r.endRead.blake
  rw [blakeStep,← key] at bl
  constructor
  · rw [LogReadback.source_partition]
    have leadEq : Recorded.lead (Recorded.bankOf g q.ext) (portion q) =
        LogReadback.preceding g q := by
      simp only [Recorded.lead,Recorded.bankOf,Bank.words,portion,Recorded.portionOf,
        LogReadback.preceding,Readout.cuts,blocks,List.length_map]
    have src := prior.bytes
    rw [leadEq] at src
    exact src
  · obtain ⟨caps,regs,prog,zero,width,fields⟩ := good
    have paths := prior.regions
    exact ⟨rfl,prog,caps,regs,zero,width,fields,
      ⟨paths.add,paths.jump,paths.shift,paths.mem,paths.it,bl,
        paths.count.1,paths.count.2,r.endRead.budget⟩,r.endRead.width⟩

theorem reader_guard (r : Report a bs s xs q) (host : g.call = s.fromCall) :
    message g q.body = s.owner.message ∧ guardMemory g q = true := by
  have regs : g.call.result.registers = s.owner.registers := by
    rw [host]
    exact r.source.binds.2.2.2.1
  have msg := message_eq r.endRead.exactCaps regs
  have h : header g q.ext = s.key.bankHeader :=
    congrArg Bank.bankHeader (bank_eq r host)
  have z : totals g q.body = sums s q.body := by rw [totals,sums,msg]
  have sorted : q.body.tops.Pairwise (fun x y => x.toNat < y.toNat) := r.prior.batch.sorted
  have bounds : ∀ t ∈ q.body.tops, t.toNat < 64 := r.prior.batch.bounds
  refine ⟨msg,?_⟩
  simp only [guardMemory,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨sorted,bounds⟩,?_⟩,?_⟩
  · rw [h,z,r.endRead.last]
    exact r.source.recomputed
  · rw [h,z]
    exact r.endRead.products

/-- Parsing, exact stream and all generated machine walks together.
The product, work and challenge comparisons use the same child. -/
theorem production_reader (ok : inspect a bs = some (s,xs,q))
    (host : g.call = s.fromCall) :
    ∃ tape, wordsOf s.bridge.input.tape = some tape ∧ tape = framed g q ∧
      parse (Recorded.reader xs) g tape = some q ∧
      Memory g q ∧ Continuation.AllMachines (Recorded.table xs) g q ∧
      NC1.scan 4095 0 (q.cuts.bins.map Prod.snd) = some q.body.size ∧
      (∀ i, Recorded.cursor s.key (portion q) i = LogReadback.offset g q i) ∧
      (∀ (i : Nat) x, q.body.it[i]? = some x →
        ∃ u v, Recorded.ReadAt s.key xs s.bridge.input.tape (portion q) i u x v) := by
  have r := inspected ok
  obtain ⟨raw,parts⟩ := at_frame r host
  refine ⟨framed g q,by rw [raw,NC4.Sparse.words_bytes],rfl,parse_iff.mpr parts,
    memory_sound parts (reader_guard r host).2,Continuation.all_machines parts,
    exact_scan parts,?_,?_⟩
  · intro i
    rw [← bank_eq r host]
    exact Recorded.aligned_cursor g q (LogReadback.following q) i
  · intro i x hit
    exact Recorded.read_at r.prior hit


/-- The residual computation is precisely the original epilogue and
counter delivery. This identity also applies on failed delivery. -/
def residual (f g : Frame) (q : Readout) : Option Readout := do
  let r ← OpeningTrace.reducedEnd (replaceCuts f q) g
  if bankOK .bridge f r then some q else none

variable {f : Frame}

theorem remaining (r : Report a bs s xs q)
    (fromHost : g.call = s.fromCall) (toHost : f.call = s.bridge) :
    ReducedReader.check (Recorded.reader xs) f g = residual f g q := by
  obtain ⟨bytes,cert⟩ := at_frame r fromHost
  have raw : f.call.input.tape = bytesOf (framed g q) := by rw [toHost,bytes]
  have rd := parse_iff.mpr cert
  have guardOK := (reader_guard r fromHost).2
  simp only [ReducedReader.check,raw,NC4.Sparse.words_bytes,Bind.bind,Option.bind_some,
    rd,guardOK,ite_true,residual]

theorem delivered (r : Report a bs s xs q)
    (fromHost : g.call = s.fromCall) (toHost : f.call = s.bridge)
    (rom : Loaded f) (exitOK : residual f g q = some q) :
    Evidence (Recorded.reader xs) f g q ∧
    ∃ st k, NC1.decode g.out.wire = some (st,k) ∧ 0 < k ∧
      NC1.decode f.out.wire = some (OpeningTrace.advanceU st,k + q.body.order.length) ∧
      k + q.body.order.length ≤ 4095 ∧ q.body.size < 4095 := by
  have ev := ReducedReader.sound rom ((remaining r fromHost toHost).trans exitOK)
  exact ⟨ev,inherited_count ev⟩

/-! ### Dispatcher and launch ordinals

Derive the two actual task arguments from the unfiltered chronological
driver prefix. No successful settlement, command acceptance, scheduler
selection or host-marker match is required for this association.
-/

open FixedExecution (Chain Phase frontier after)

variable {B C K A : Type}

private theorem drop_old {tail : List (FixedExecution.Row B)} (front : List (FixedExecution.Row B))
    (c : Chain (front ++ tail)) : Chain tail := by
  induction front with
  | nil => exact c
  | cons x xs ih =>
    cases c with
    | cons old _ => exact ih old

theorem first_three {d u v : FixedExecution.Row B} {rest : List (FixedExecution.Row B)}
    (c : Chain (v :: u :: d :: rest).reverse) :
    v.task = .app ∧ u.task = .unrolled v.product.body ∧ d.task = .bridge u.product.body := by
  have three : Chain (rest.reverse ++ [d,u,v]) := by
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using c
  have short := drop_old rest.reverse three
  cases short with
  | cons two edge =>
    cases two with
    | cons one next =>
      cases one with
      | cons _ first =>
        have app : v.task = .app := (Phase.proving.inj first).symm
        change after v = _ at next
        rw [after,app] at next
        have unrolled : u.task = .unrolled v.product.body := (Phase.proving.inj next).symm
        change after u = _ at edge
        rw [after,unrolled] at edge
        exact ⟨app,unrolled,(Phase.proving.inj edge).symm⟩

def rowsOf (w : LogReadback.Context C B K A) :=
  (FixedExecution.atView (FixedExecution.driver w.bound.app w.engine)
    (Chronology.seen w.evidence.journal)).state.frames.reverse

def associated (w : LogReadback.Context C B K A) (a : Archive) (launches : List Buf) :=
  DispatchRecord.checkRows w.bound.app w.engine.fsv (rowsOf w) launches
    (a.calls.map Entry.input) && decide (a.batch = w.bound.app.id)

variable {w : LogReadback.Context C B K A} {launches : List Buf}

theorem caller (p : Prepared a s) (check : associated w a launches = true) :
    a.batch = w.bound.app.id ∧
    ∃ v u d rest, rowsOf w = v :: u :: d :: rest ∧
      v.task = .app ∧ u.task = .unrolled v.product.body ∧ d.task = .bridge u.product.body ∧
      launches[1]? = some (u.frame w.bound.app.id) ∧
      launches[2]? = some (d.frame w.bound.app.id) ∧
      s.fromCall.input = DispatchRecord.row w.bound.app w.engine.fsv u ∧
      s.bridge.input = DispatchRecord.row w.bound.app w.engine.fsv d ∧
      wordsOf s.fromCall.input.tape = some (w.engine.fsv.input .unrolled v.product.body) ∧
      wordsOf s.bridge.input.tape = some (w.engine.fsv.input .bridge u.product.body) := by
  unfold associated at check
  obtain ⟨snap,id⟩ := Bool.and_eq_true_iff.mp check
  have chain : Chain (rowsOf w).reverse := by
    rw [rowsOf,List.reverse_reverse]
    exact (FixedExecution.handoff w.bound (FixedExecution.driver w.bound.app w.engine)
      (Chronology.seen w.evidence.journal)).1.1
  have many : 4 ≤ (rowsOf w).length := by
    rw [← (DispatchRecord.lengths snap).2,List.length_map]
    exact p.routes.1
  obtain ⟨v,u,d,rest,shape⟩ : ∃ v u d rest, rowsOf w = v :: u :: d :: rest := by
    cases eq : rowsOf w with
    | nil => simp [eq] at many
    | cons v vs =>
      cases vs with
      | nil => simp [eq] at many
      | cons u us =>
        cases us with
        | nil => simp [eq] at many
        | cons d rest => exact ⟨v,u,d,rest,rfl⟩
  rw [shape] at chain
  obtain ⟨app,prod,bridge⟩ := first_three chain
  have one : (rowsOf w)[1]? = some u := by simp [shape]
  have two : (rowsOf w)[2]? = some d := by simp [shape]
  obtain ⟨hu,xu,tu,_⟩ := DispatchRecord.occurrence snap one
  obtain ⟨hd,xd,td,_⟩ := DispatchRecord.occurrence snap two
  rw [List.getElem?_map,p.fromHost,Option.map_some,Option.some.injEq] at xu
  rw [List.getElem?_map,p.toHost,Option.map_some,Option.some.injEq] at xd
  rw [List.getElem?_map,p.fromHost,Option.map_some,Option.bind_some,prod] at tu
  rw [List.getElem?_map,p.toHost,Option.map_some,Option.bind_some,bridge] at td
  exact ⟨of_decide_eq_true id,v,u,d,rest,shape,app,prod,bridge,hu,hd,xu,xd,tu,td⟩

theorem launch_position (p : Prepared a s) :
    ∃ rs es v j, EventWire.checkPair a.starts a.events = some (rs,es) ∧
      rs[a.launch]? = some ⟨List.ofFn s.owner.seed,19,2,some v,some j⟩ ∧
      (StartWire.refs rs)[2*a.launch]? = some v ∧
      (StartWire.refs rs)[2*a.launch+1]? = some j ∧
      v < j ∧ j < es.length ∧ (StartWire.refs rs).Nodup := by
  obtain ⟨rs,es,v,j,_,_,pair,_,row,_⟩ := p.report.found
  have inv := (EventWire.paired pair).1
  obtain ⟨_,each,nd⟩ := StartWire.inventory_iff.mp inv
  obtain ⟨v',j',left,right,_,_,_,lt,bound⟩ := each _ (List.mem_of_getElem? row)
  have veq : v = v' := Option.some.inj left
  have jeq : j = j' := Option.some.inj right
  subst v' j'
  obtain ⟨a1,a2⟩ := StartWire.references inv row
  exact ⟨rs,es,v,j,pair,row,a1,a2,lt,bound,nd⟩


/-! ### Decisive tests on the saved isolated fixture

The first two disjointness results compare literal words. No estimate of
a collision probability or of the size of a proof is involved. They rule
out using an application owner as the reduced registration and using a
component as the whole parent. They do not rule out an occurrence inside
some independently supplied parent.
-/

variable {app : Recorded.Producer} {files : LogReadback.Files} {v : Checked}

theorem app_pc :
    (CommitmentBook.App.cell 32).word = 1165380 ∧
    atWord RegisterTrace.observed 96 = 1165380 ∧
    (1165380 : Word) ≠ pc := by decide +kernel

theorem app_owner_rejected (origin : Recorded.Origin app files u)
    (archive : Archive) (binary : BitVec 64) :
    decodeOwner archive.batch binary app.owner = none := by
  cases ok : decodeOwner archive.batch binary app.owner with
  | none => rfl
  | some z =>
    obtain ⟨shape,_,data,src,_,_,last⟩ := owner_source (a := archive) ok
    obtain ⟨ow,_,view,_,wire,_,dec,_⟩ := origin.memory
    rw [wire,NC4.Sparse.words_bytes,Option.some.injEq] at src
    subst data
    have reg := (CommitmentBook.App.canonical_owner dec).2.1
    have fromApp := ((CommitmentBook.App.register_join_iff ow).mp reg ⟨32,by decide⟩).1
    have fromProducer := ((CommitmentBook.Producer.endpoint_iff ow 32 z.last).mp last).2.1
    have different : (CommitmentBook.App.cell 32).word = z.last.value :=
      Option.some.inj (fromApp.symm.trans fromProducer)
    exact (app_pc.2.2 (app_pc.1.symm.trans (different.trans shape.2.2.1))).elim

theorem parent_head {k : Bank} (ok : Recorded.parent k xs raw = some p)
    (wire : raw = bytesOf ws) : ws[0]? = some 2446911309 := by
  have read := Recorded.parsed ok
  have eq := congrArg wordsOf (wire.symm.trans read.bytes)
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at eq
  have len : 0 < k.caps.length := by rw [read.bank.1]; decide
  rw [eq]
  simp only [Recorded.lead,Bank.words,List.append_assoc]
  rw [List.getElem?_append_left len,(unique_bank read.bank).1,first_cap]

theorem fixture_rejected (ok : Recorded.fixture app files = some (u,ws,v))
    (k : Bank) (items : List Item) :
    Recorded.parent k items files.proof = none ∧
    (∀ (a : Archive) (h : BitVec 64), decodeOwner a.batch h app.owner = none) ∧
    (k.registers = RegisterTrace.observed → ¬ k.valid) := by
  obtain ⟨origin,validFile,_⟩ := Recorded.recorded ok
  refine ⟨?_,app_owner_rejected origin,?_⟩
  · cases pass : Recorded.parent k items files.proof with
    | none => rfl
    | some y =>
      have proof : files.proof = bytesOf ws := by
        rw [← origin.files]
        exact validFile.agreement.1
      have first := parent_head pass proof
      have got : u.slot.tops[0]? = some 2446911309 := by
        rw [validFile.agreement.2.2.2.2.1,List.getElem?_take_of_lt (by decide : 0 < 8),first]
      have upper := origin.top
      simp only [CommitmentBook.App.Masks.TopOK,Bool.and_eq_true,List.all_eq_true,
        decide_eq_true_eq] at upper
      have small := upper.2 _ (List.mem_of_getElem? got)
      have impossible : ¬ (2446911309 : Word).toNat < 32 := by decide +kernel
      exact (impossible small).elim
  · intro regs good
    have pos := (unique_bank good).2
    rw [regs,app_pc.2.1] at pos
    exact app_pc.2.2 pos

theorem fixture_input_rejected (ok : Recorded.fixture app files = some (u,ws,v))
    (used : s.bridge.input.tape = files.proof) (r : Report a bs s xs q) : False := by
  have read := r.read
  rw [used,(fixture_rejected ok s.key xs).1] at read
  contradiction

theorem wrong_owner (ok : Recorded.fixture app files = some (u,ws,v))
    (used : a.snapshots[1]? = some (1,app.owner)) : prepare a = none := by
  cases found : prepare a with
  | none => rfl
  | some t =>
    have pass := prepared found
    have same := (Prod.mk.inj (Option.some.inj (pass.ownerAt.symm.trans used))).2
    have read := pass.ownerWire
    rw [same,app_owner_rejected (Recorded.recorded ok).1 a t.handle] at read
    contradiction

theorem missing_call (absent : a.calls[1]? = none ∨ a.calls[2]? = none ∨
    a.handles[1]? = none ∨ a.snapshots[1]? = none ∨
    a.references[a.launch]? ≠ some (some 1)) :
    prepare a = none := by
  cases found : prepare a with
  | none => rfl
  | some t =>
    have pass := prepared found
    rcases absent with no | no | no | no | no
    · rw [pass.fromHost] at no
      contradiction
    · rw [pass.toHost] at no
      contradiction
    · rw [pass.binary] at no
      contradiction
    · rw [pass.ownerAt] at no
      contradiction
    · exact (no pass.routes.2.2.2.2.2.2).elim

theorem empty_parts (a : Archive) : inspect a [] = none := by
  cases h : inspect a [] with
  | none => rfl
  | some result =>
    obtain ⟨s,xs,q⟩ := result
    have r := inspected h
    have pos : 0 < q.body.it.length := r.prior.regions.count.1
    rw [← (whole r).2.2.1] at pos
    exact (Nat.lt_irrefl 0 pos).elim

/-- A missing input and a rejected comparison are different outcomes.
This projection has no success case for a standalone-only record. The
original row, including any failure history of type T, survives unchanged.
The caller supplies the complete attempt list without filtering. -/
inductive Verdict where
  | incomplete
  | mismatch
  | covered
  deriving DecidableEq

structure Attempt (T : Type) where
  original : T
  archive : Option Archive
  components : Option (List Part)

variable {T : Type}

def verdict (t : Attempt T) : Verdict :=
  match t.archive, t.components with
  | some ar, some ps => if (inspect ar ps).isSome then .covered else .mismatch
  | _,_ => .incomplete

theorem covered_iff (t : Attempt T) :
    verdict t = .covered ↔ ∃ a bs s xs q, t.archive = some a ∧ t.components = some bs ∧
      inspect a bs = some (s,xs,q) := by
  cases ha : t.archive with
  | none => simp [verdict,ha]
  | some ar =>
    cases hb : t.components with
    | none => simp [verdict,ha,hb]
    | some ps =>
      rw [verdict,ha,hb]
      change (if (inspect ar ps).isSome then Verdict.covered else Verdict.mismatch) =
        Verdict.covered ↔ _
      constructor
      · intro pass
        split at pass
        · rename_i found
          obtain ⟨⟨s,xs,q⟩,ok⟩ := Option.isSome_iff_exists.mp found
          exact ⟨ar,ps,s,xs,q,rfl,rfl,ok⟩
        · contradiction
      · rintro ⟨a,bs,s,xs,q,eq,hs,ok⟩
        cases Option.some.inj eq
        cases Option.some.inj hs
        exact ite_eq_left (Option.isSome_iff_exists.mpr ⟨_,ok⟩)

theorem standalone_only (t : T) (parts : Option (List Part)) :
    verdict (⟨t,none,parts⟩ : Attempt T) = .incomplete := by
  cases parts <;> rfl

def keep (t : Attempt T) := (t,verdict t)

theorem retained (rows : List (Attempt T)) (j : Nat) :
    (rows.map keep).map Prod.fst = rows ∧
    (rows.map keep)[j]? = (rows[j]?).map keep ∧ (rows.map keep).length = rows.length := by
  refine ⟨?_,by rw [List.getElem?_map],by rw [List.length_map]⟩
  rw [List.map_map]
  change rows.map id = rows
  exact List.map_id rows


/-! ### Small diagnostic for an ND-only archive

It is possible to *eliminate* the bank argument even when the producer
registration log is unavailable. The resulting words are wire values
only. In particular this test cannot establish how the challenge arose.
'autoParent' accepts exactly the old prefix relation for its unique bank.
The stronger inspect route above independently recomputes that bank.
-/

def candidate (ws : Words) : Bank :=
  ⟨setup,(ws.drop 512).take 99,(ws.drop 611).take 42⟩

theorem forced {k : Bank} (pass : k.valid) (head : ws.take k.words.length = k.words) :
    candidate ws = k := by
  have same := (unique_bank pass).1
  obtain ⟨caps,regs,_,_,ch,_⟩ := pass
  have bankLen : (k.caps ++ k.registers).length = 611 := by
    rw [List.length_append,caps,regs]
  have parts : ws = k.words ++ ws.drop k.words.length :=
    (List.take_append_drop k.words.length ws).symm.trans
      (congrArg (fun t : Words => t ++ ws.drop k.words.length) head)
  have reg : (ws.drop 512).take 99 = k.registers := by
    rw [parts,Bank.words,List.append_assoc,List.append_assoc,
      List.drop_left' caps,List.take_left' regs]
  have ext : (ws.drop 611).take 42 = k.challenges := by
    rw [parts,Bank.words,List.append_assoc,List.drop_left' bankLen,List.take_left' ch]
  change Bank.mk setup ((ws.drop 512).take 99) ((ws.drop 611).take 42) = k
  rw [reg,ext,← same]

def extractBank (raw : Buf) : Option Bank := do
  let w ← ReleaseStream.le32 raw
  let k := candidate w
  if k.valid ∧ w.take k.words.length = k.words then some k else none

theorem extract_iff {k : Bank} :
    extractBank raw = some k ↔
      ∃ w, wordsOf raw = some w ∧ k.valid ∧ w.take k.words.length = k.words := by
  unfold extractBank
  rw [ReleaseStream.le32_eq]
  constructor
  · intro ok
    obtain ⟨w,dec,rest⟩ := Option.bind_eq_some_iff.mp ok
    change (if (candidate w).valid ∧ w.take (candidate w).words.length = (candidate w).words
      then some (candidate w) else none) = some k at rest
    split at rest
    · rename_i passed
      cases Option.some.inj rest
      exact ⟨w,dec,passed⟩
    · contradiction
  · rintro ⟨w,read,validBank,head⟩
    refine Option.bind_eq_some_iff.mpr ⟨w,read,?_⟩
    change (if (candidate w).valid ∧ w.take (candidate w).words.length = (candidate w).words
      then some (candidate w) else none) = some k
    rw [forced validBank head]
    exact ite_eq_left ⟨validBank,head⟩

theorem forced_input {k : Bank} (ok : Recorded.parent k xs raw = some p) :
    extractBank raw = some k := by
  unfold Recorded.parent at ok
  obtain ⟨w,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  rw [ReleaseStream.le32_eq] at read
  split at rest
  · rename_i passed
    exact extract_iff.mpr ⟨w,read,passed⟩
  · contradiction

def autoParent (xs : List Item) (raw : Buf) : Option (Bank × Portion) := do
  let k ← extractBank raw
  let p ← Recorded.parent k xs raw
  return (k,p)

theorem auto_iff {k : Bank} :
    autoParent xs raw = some (k,p) ↔ Recorded.parent k xs raw = some p := by
  unfold autoParent
  constructor
  · intro ok
    obtain ⟨k',_,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨p',read,ret⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ret)
    exact read
  · intro ok
    refine Option.bind_eq_some_iff.mpr ⟨k,forced_input ok,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨p,ok,rfl⟩

theorem unique_input {k k' : Bank} {ys : List Item} {p' : Portion}
    (one : Recorded.parent k xs raw = some p)
    (two : Recorded.parent k' ys raw = some p') : k = k' :=
  Option.some.inj ((forced_input one).symm.trans (forced_input two))

theorem independently_bound (r : Report a bs s xs q) :
    extractBank s.bridge.input.tape = some (bank s.owner s.winner) ∧
    autoParent xs s.bridge.input.tape = some (s.key,portion q) ∧
    ∀ (k : Bank) (ys : List Item) (y : Portion),
      Recorded.parent k ys s.bridge.input.tape = some y → k = s.key :=
  ⟨forced_input r.read,auto_iff.mpr r.read,fun _ _ _ ok => unique_input ok r.read⟩


/-! ### Raw boundaries for a private export

Use the measured host buffers in chronological order. The header, caps and
split exit triples are independent little-endian u32 arrays. Preserve the
two images and the ND bytes verbatim. A missing exit is an incomplete
capture. Do not fill an exit from the next call's ND prefix.
-/

structure Buffers where
  header : Buf
  bin : ByteArray
  text : ByteArray
  tape : Buf
  caps : Buf
  registers : Buf

def decodeCall (b : Buffers) : Option Entry := do
  let h ← ReleaseStream.le32 b.header
  let caps ← ReleaseStream.le32 b.caps
  let regs ← ReleaseStream.le32 b.registers
  return ⟨⟨h,b.bin,b.text,b.tape⟩,⟨caps,regs⟩⟩

theorem call_source {b : Buffers} {e : Entry} (ok : decodeCall b = some e) :
    b.header = bytesOf e.input.header ∧ b.caps = bytesOf e.result.caps ∧
    b.registers = bytesOf e.result.registers ∧ b.tape = e.input.tape ∧
    b.bin = e.input.bin ∧ b.text = e.input.text := by
  unfold decodeCall at ok
  obtain ⟨h,left,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨caps,mid,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨regs,right,ret⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj ret
  rw [ReleaseStream.le32_eq] at left mid right
  exact ⟨(NC4.Sparse.bytes_words left).symm,(NC4.Sparse.bytes_words mid).symm,
    (NC4.Sparse.bytes_words right).symm,rfl,rfl,rfl⟩

def decodeCalls : List Buffers → Option (List Entry)
  | [] => some []
  | b :: bs => do
    let e ← decodeCall b
    let es ← decodeCalls bs
    return (e :: es)

theorem calls_source {rawCalls : List Buffers} {es : List Entry}
    (ok : decodeCalls rawCalls = some es) :
    rawCalls.length = es.length ∧ ∀ (j : Nat) (e : Entry), es[j]? = some e →
      ∃ b, rawCalls[j]? = some b ∧ decodeCall b = some e := by
  induction rawCalls generalizing es with
  | nil =>
    rw [decodeCalls,Option.some.injEq] at ok
    subst es
    exact ⟨rfl,by simp⟩
  | cons b bs ih =>
    rw [decodeCalls] at ok
    obtain ⟨e,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,ret⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj ret
    obtain ⟨len,each⟩ := ih rest
    refine ⟨by rw [List.length_cons,List.length_cons,len],?_⟩
    intro j x atX
    cases j with
    | zero =>
      have eq : e = x := Option.some.inj atX
      exact ⟨b,rfl,eq ▸ one⟩
    | succ j => exact each j x atX

theorem raw_join {rawCalls : List Buffers} (src : decodeCalls rawCalls = some a.calls)
    (ok : inspect a bs = some (s,xs,q)) :
    ∃ child parent, rawCalls[1]? = some child ∧ rawCalls[2]? = some parent ∧
      child.caps = bytesOf setup ∧ child.registers = bytesOf s.owner.registers ∧
      parent.tape = bytesOf (Recorded.lead s.key (portion q) ++
        ((blocks q.body.it).flatten ++ (OpeningTrace.block (blocks q.body.blake) ++
          (trailer s).source))) := by
  have r := inspected ok
  have each := (calls_source src).2
  obtain ⟨child,atC,readC⟩ := each 1 _ r.source.fromHost
  obtain ⟨parent,atP,readP⟩ := each 2 _ r.source.toHost
  obtain ⟨_,c,regs,_⟩ := call_source readC
  obtain ⟨_,_,_,tape,_⟩ := call_source readP
  obtain ⟨_,_,caps,exitReg,_⟩ := r.source.binds
  rw [caps] at c
  rw [exitReg] at regs
  exact ⟨child,parent,atC,atP,c,regs,tape.trans (whole r).1⟩

/-- Diagnostic for a file containing just the bridge ND array. A positive
result only identifies the bank words for further comparison. -/
def bankFile (path : System.FilePath) : IO (Option Bank) := do
  let data ← IO.FS.readBinFile path
  return extractBank (ArchiveReader.bytes data)


#print axioms pinned_pc
#print axioms first_cap
#print axioms setup_size
#print axioms setup_slot
#print axioms setup_id
#print axioms unique_bank
#print axioms owner_order
#print axioms owner_source
#print axioms valid
#print axioms searched
#print axioms challenge
#print axioms prepared
#print axioms prepared_frame
#print axioms trailer_length
#print axioms header_length
#print axioms bounded
#print axioms assembled
#print axioms part_source
#print axioms main_msg
#print axioms standalone_msg
#print axioms message_eq
#print axioms machines_eq
#print axioms closed
#print axioms inspected
#print axioms whole
#print axioms occurrence
#print axioms bank_eq
#print axioms at_frame
#print axioms reader_guard
#print axioms production_reader
#print axioms remaining
#print axioms delivered
#print axioms drop_old
#print axioms first_three
#print axioms caller
#print axioms launch_position
#print axioms app_pc
#print axioms app_owner_rejected
#print axioms parent_head
#print axioms fixture_rejected
#print axioms fixture_input_rejected
#print axioms wrong_owner
#print axioms missing_call
#print axioms empty_parts
#print axioms covered_iff
#print axioms standalone_only
#print axioms retained
#print axioms forced
#print axioms extract_iff
#print axioms forced_input
#print axioms auto_iff
#print axioms unique_input
#print axioms independently_bound
#print axioms call_source
#print axioms calls_source
#print axioms raw_join

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.BankReadback
