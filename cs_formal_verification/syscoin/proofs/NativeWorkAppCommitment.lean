import NativeWorkDeliveries
import NativeWorkRegisterTrace
import NativeWorkEventWire

/-!
A registered 5757 Unrolled CPU memory commitment. The scalar guest
measurement and the owner have different timestamp encodings. The
comparison consumes all 33 cells before either PC limb is cleared.
No claim about other executions, proof completion or hash randomness.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open NC4.Sidecar (Word Words)
open ChunkEvidence
open RetainedEpilogue.Unified
open Blocks.Concrete
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def cell (i : Nat) := MemoryCells.triple RegisterTrace.observed i

def measured (i : Nat) : EndPoint :=
  ⟨(cell i).word, RegisterTrace.timeOf (cell i)⟩

theorem reencode :
    (List.range 33).flatMap (fun i => (measured i).emit) = RegisterTrace.observed ∧
    (∀ i : Fin 33, (measured i.val).time < 2^38 ∧
       (measured i.val).emit = RegisterTrace.tripleWords (cell i.val)) := by
  decide +kernel

theorem same_emit (e f : EndPoint) (he : e.time < 2^38) (hf : f.time < 2^38) :
    e.emit = f.emit ↔ e = f := by
  constructor
  · intro h
    simp only [EndPoint.emit, List.cons.injEq] at h
    have t := time_exact e he
    rw [h.2.1,h.2.2.1,time_exact f hf] at t
    cases e; cases f
    exact congrArg₂ EndPoint.mk h.1 t.symm
  · rintro rfl; rfl

def registerJoin (ws : Words) : Bool :=
  (List.range 33).all fun i => decide (Producer.endpoint ws i = some (measured i))

theorem register_join_iff (ws : Words) :
    registerJoin ws = true ↔ ∀ i : Fin 33,
      ws[9+3*i.val]? = some (cell i.val).word ∧
      ws[10+3*i.val]? = some (word ((measured i.val).time % 2^32)) ∧
      ws[11+3*i.val]? = some (word ((measured i.val).time / 2^32)) := by
  simp only [registerJoin,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Producer.endpoint_iff]
  exact ⟨fun h i => (h i.val i.isLt).2,
    fun h i hi => ⟨(reencode.2 ⟨i,hi⟩).1,h ⟨i,hi⟩⟩⟩

theorem scalar_iff (ws : Words) :
    registerJoin ws = true ↔ ∀ i : Fin 33, ∃ e,
      Producer.endpoint ws i.val = some e ∧
      e.emit = RegisterTrace.tripleWords (cell i.val) := by
  simp only [registerJoin,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · exact fun h i => ⟨_,h i.val i.isLt,(reencode.2 i).2⟩
  · intro h i hi
    obtain ⟨e,read,eq⟩ := h ⟨i,hi⟩
    obtain ⟨bound,enc⟩ := reencode.2 ⟨i,hi⟩
    have same := (same_emit e (measured i)
      ((Producer.endpoint_iff ws i e).mp read).1 bound).mp (eq.trans enc.symm)
    exact read.trans (congrArg some same)

/-- One standalone sequence, six machine families, and four delegation
families with one sequence apiece. Two-coset joins are already in tree
order. Only 1991 needs three-bit reversal. -/
def machines : Words := [1,2,3,4,16,17]
def others : Words := [1996,1997,1998]
def batch : ChunkEvidence.Batch := ⟨0x50607080,0x10203040⟩

structure View where
  tops : Words
  init : Words
  main : List Words
  blake : List Words
  rest : List Words
  deriving DecidableEq

def pair (w : Words) : Words := [2,8] ++ w.take 64 ++ [8] ++ w.drop 64

def families (tags : Words) (cs : List Words) : Words :=
  (tags.zip cs).flatMap fun (tag,c) => [tag,1] ++ pair c

def prefixWords : Words :=
  [0x43393046,batch.lo,batch.hi,0,0,0,1,0,0] ++
    (List.range 33).flatMap (fun i => Producer.raw (measured i))

theorem measured_prefix :
    prefixWords.length = 108 ∧ registerJoin prefixWords = true := by decide +kernel

def image (x : View) : Words :=
  prefixWords ++ [1,0,8] ++ x.tops ++ [1] ++ pair x.init ++
  [6] ++ families machines x.main ++ [4,1991,1,8] ++
  Producer.records 2 x.blake ++ families others x.rest

def pick (ws : Words) (k : Nat) : Words :=
  (ws.drop (k+2)).take 64 ++ (ws.drop (k+67)).take 64

def parse (ws : Words) : View :=
  ⟨(ws.drop 111).take 8, pick ws 120,
   (List.range 6).map (fun i => pick ws (254+133*i)),
   (List.range 8).map (fun i => (ws.drop (1055+17*i)).take 16),
   (List.range 3).map (fun i => pick ws (1192+133*i))⟩

def geometry (x : View) : Bool :=
  decide (x.tops.length = 8 ∧ x.init.length = 128 ∧
    x.main.map List.length = List.replicate 6 128 ∧
    x.blake.map List.length = List.replicate 8 16 ∧
    x.rest.map List.length = List.replicate 3 128)

def decode (ws : Words) : Option View :=
  let x := parse ws
  if ws.length == 1589 && registerJoin ws && geometry x && decide (ws = image x)
    then some x else none

variable {ws : Words} {x : View}

theorem canonical_owner (h : decode ws = some x) :
    ws.length = 1589 ∧ registerJoin ws = true ∧ geometry x = true ∧
    ws = image x ∧ parse ws = x := by
  simp only [decode,Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨len,reg⟩,geom⟩,eq⟩,rfl⟩ := h
  exact ⟨len,reg,geom,eq,rfl⟩

def tagged (k : Word) (c : Words) : Words := k :: (List.replicate 15 0 ++ c)
def sectionWords (keys : Words) (cs : List Words) : Words :=
  (keys.zip cs).flatMap fun (k,c) => tagged k c

/-- The Unrolled hash puts the main circuits first, although the
serialized owner holds the standalone commitment before the machines. -/
def beforeBlake (x : View) : Words :=
  RegisterTrace.observed ++ List.replicate 13 0 ++ sectionWords machines x.main ++
    tagged 255 x.init ++ x.tops ++ List.replicate 8 0 ++ tagged 1991 []

def message (x : View) : Words :=
  beforeBlake x ++ joinCap false x.blake ++ sectionWords others x.rest

def seed (x : View) := Blake.hashes.hash (message x)

def attached (x : View) (d : Delivery) : Bool :=
  decide (d.owner = 0 ∧ d.plan.batch = batch ∧ d.plan.sequence = 0 ∧
    d.plan.unified = false ∧ d.cosets = x.blake)

theorem packet_preimage {ps : List Packet} {row : Words} {scope : Scope} {d : Delivery}
    (ok : Deliveries.checked 1 1 ps [row] = some scope)
    (mem : d ∈ scope.jobs) (link : attached x d = true) (h : decode ws = some x) :
    ws = image x ∧ registerJoin ws = true ∧
    d.owner = 0 ∧ d.plan.batch = batch ∧ d.plan.sequence = 0 ∧
    ∃ part : Piece, d.plan.read (project d.id ps) = some part ∧
      project d.id ps = d.plan.encode part ∧
      x.blake = splitCap false part.cap ∧
      message x = beforeBlake x ++ part.cap ++ sectionWords others x.rest := by
  obtain ⟨_,reg,_,eq,_⟩ := canonical_owner h
  obtain ⟨_,_,_,_,_,part,rd,_,cosets,flat,pkts⟩ :=
    Deliveries.at_delivery (Deliveries.owner_bound ok).1 mem
  simp only [attached,decide_eq_true_eq] at link
  obtain ⟨owner,b,seq,u,c⟩ := link
  refine ⟨eq,reg,owner,b,seq,part,rd,pkts,?_,?_⟩
  · rw [← c,cosets,u]
  · rw [message,← c,← u,← flat]; rfl

open CPU.Bridge.Sequence
open Observed (StartRow Event)
open NC4.Sparse (Byte)

/-- This diagnostic has one two-worker search. Both finalization and the
host draw must check the same winner. No verifier call is synthesized. -/
structure Run where
  winner : UInt64
  lengths : List Nat
  passing : List (Option Nat)
  deriving DecidableEq

def Run.lo (r : Run) := word r.winner.toNat
def Run.hi (r : Run) := word (r.winner.toNat / 2^32)

def launches (s : Seed) : List StartRow := [⟨List.ofFn s,19,2,some 0,some 1⟩]

def events (s : Seed) (r : Run) : List Event :=
  let v := Event.verification (List.ofFn s) r.winner 19
  [v,.search (List.ofFn s) 19 r.lengths r.passing r.winner,v]

def checkedDraw (s : Seed) (r : Run) (st ev : List Byte) (out : Words) : Bool :=
  let p := Statement.workSeed s r.lo r.hi
  decide (EventWire.checkPair st ev = some (launches s,events s r) ∧
    r.lengths.length = 2 ∧ r.passing.length = 2 ∧
    some r.winner.toNat ∈ r.passing ∧ (p 0).toNat ≤ Statement.threshold ∧
    out = Statement.challenges p)

variable {s : Seed} {r : Run} {st ev : List Byte} {out : Words}

theorem launch_words (h : checkedDraw s r st ev out = true) :
    StartWire.inventory 3 st = some (launches s) ∧
    EventWire.encode (events s r) = some ev ∧
    SuffixWire.nonce r.lo r.hi = r.winner ∧
    r.lengths.length = 2 ∧ r.passing.length = 2 ∧ some r.winner.toNat ∈ r.passing ∧
    (Statement.workSeed s r.lo r.hi 0).toNat ≤ 8191 := by
  simp only [checkedDraw,decide_eq_true_eq] at h
  exact ⟨(EventWire.paired h.1).1,(EventWire.checkPair_iff.mp h.1).1,
    (SuffixWire.nonce_iff _ _ _).mpr ⟨rfl,rfl⟩,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- Index j = 6 is the additive part. Position zero belongs to the work test. -/
theorem tower_words (h : checkedDraw s r st ev out = true) :
    out.length = 42 ∧ out.all canonical = true ∧
    ∀ (j : Fin 7) (i : Fin 6), out[j.val*6+i.val]? =
      some (reduceRaw (Statement.asWord
        (NativeSampler.DrawLayout.sample (Statement.result s r.lo r.hi) j.val i))) := by
  simp only [checkedDraw,decide_eq_true_eq] at h
  rw [h.2.2.2.2.2]
  have lengths := Statement.canonical_draw (Statement.workSeed s r.lo r.hi)
  refine ⟨lengths.1,lengths.2,?_⟩
  intro j i
  rw [Statement.challenge_at _ (by omega)]
  dsimp only [NativeSampler.DrawLayout.sample, NativeSampler.DrawLayout.position]
  rw [Statement.concrete,← Nat.add_assoc]
  rfl

/-- Read the report from the checked pair. The only free values left
below are supplied by the files themselves. -/
def readRun (st ev : List Byte) : Option Run := do
  let (_,es) ← EventWire.checkPair st ev
  let Observed.Event.search _ _ ns ps winner ← es[1]? | none
  return ⟨winner,ns,ps⟩

def verify (ps : List Packet) (row ws : Words) (st ev : List Byte) (out : Words) :
    Option (View × Run) := do
  let scope ← Deliveries.checked 1 1 ps [row]
  let d ← scope.jobs.head?
  let v ← decode ws
  let job ← readRun st ev
  if scope.standard && attached v d && checkedDraw (seed v) job st ev out
    then some (v,job) else none

theorem linked {ps : List Packet} {row : Words}
    (ok : verify ps row ws st ev out = some (x,r)) :
    ws = image x ∧ registerJoin ws = true ∧
    (∃ d : Delivery, d.owner = 0 ∧ d.plan.batch = batch ∧ d.plan.sequence = 0 ∧
      ∃ part : Piece, d.plan.read (project d.id ps) = some part ∧
        project d.id ps = d.plan.encode part ∧ x.blake = splitCap false part.cap ∧
        message x = beforeBlake x ++ part.cap ++ sectionWords others x.rest) ∧
    StartWire.inventory 3 st = some (launches (seed x)) ∧
    EventWire.encode (events (seed x) r) = some ev ∧
    (Statement.workSeed (seed x) r.lo r.hi 0).toNat ≤ 8191 ∧
    out.length = 42 ∧ out.all canonical = true ∧
    ∀ (j : Fin 7) (i : Fin 6), out[j.val*6+i.val]? =
      some (reduceRaw (Statement.asWord
        (NativeSampler.DrawLayout.sample (Statement.result (seed x) r.lo r.hi) j.val i))) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,Prod.mk.injEq] at ok
  obtain ⟨scope,sc,d,head,_,dec,_,_,⟨⟨_,att⟩,draw⟩,rfl,rfl⟩ := ok
  obtain ⟨eq,reg,slot⟩ := packet_preimage sc (List.mem_of_head? head) att dec
  obtain ⟨inv,enc,_,_,_,_,work⟩ := launch_words draw
  exact ⟨eq,reg,⟨d,slot⟩,inv,enc,work,tower_words draw⟩

#print axioms linked
#print axioms measured_prefix
#print axioms canonical_owner
#print axioms packet_preimage
#print axioms launch_words
#print axioms tower_words
#print axioms reencode
#print axioms same_emit
#print axioms register_join_iff
#print axioms scalar_iff
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
