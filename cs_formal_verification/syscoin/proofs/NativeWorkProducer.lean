import NativeWorkRegistration

/-!
Decode the terminal Standard FF09 commitment snapshot F09C on the
one-Unified, one-delegation path only. Caller identity and ordinal come
from the independent dispatch and start logs. The two sets of cosets are
still in natural order. No payload equality is used as an owner id.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.Producer
open NC4.Sidecar (Word Words)
open ChunkEvidence
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open Blocks.Concrete
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def wireTime (lo hi : Word) : Nat :=
  lo.toNat + 2^32 * hi.toNat

def readTime (lo hi : Word) : Option Nat :=
  if wireTime lo hi < 2^38 then some (wireTime lo hi) else none

theorem readTime_iff (lo hi : Word) (n : Nat) :
    readTime lo hi = some n ↔
      n < 2^38 ∧
      n % 2^32 = lo.toNat ∧
      n / 2^32 = hi.toNat := by
  have low : lo.toNat < 2^32 := lo.toFin.isLt
  unfold readTime wireTime
  split
  · rw [Option.some.injEq]; omega
  · constructor
    · intro h; cases h
    · rintro ⟨hn,hl,hh⟩; omega

theorem readTime_encode (n : Nat) (h : n < 2^38) :
    readTime (word (n % 2^32)) (word (n / 2^32)) =
      some n := by
  rw [readTime_iff]
  simp only [word, BitVec.toNat_ofNat]
  omega

theorem readTime_reject (lo hi : Word)
    (h : 64 ≤ hi.toNat) :
    readTime lo hi = none := by
  unfold readTime wireTime
  split
  · omega
  · rfl

theorem readTime_emit (lo hi : Word) (e : EndPoint)
    (h : readTime lo hi = some e.time) :
    (word (e.time % 524288)).toNat +
      524288 * (word (e.time / 524288)).toNat =
        wireTime lo hi := by
  obtain ⟨lt,hl,hh⟩ :=
    (readTime_iff lo hi e.time).mp h
  refine (time_exact e lt).trans ?_
  unfold wireTime
  omega

def raw (e : EndPoint) : Words :=
  [e.value, word (e.time % 2^32), word (e.time / 2^32)]

def endpoint (ws : Words) (i : Nat) : Option EndPoint := do
  let v ← ws[9+3*i]?
  let lo ← ws[10+3*i]?
  let hi ← ws[11+3*i]?
  let time ← readTime lo hi
  some ⟨v,time⟩

theorem endpoint_iff (ws : Words) (i : Nat) (e : EndPoint) :
    endpoint ws i = some e ↔ e.time < 2^38 ∧
      ws[9+3*i]? = some e.value ∧
      ws[10+3*i]? = some (word (e.time % 2^32)) ∧
      ws[11+3*i]? = some (word (e.time / 2^32)) := by
  constructor
  · intro ok
    simp only [endpoint,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨v,hv,lo,hl,hi,hh,t,ht,rfl⟩ := ok
    obtain ⟨lt,a,b⟩ := (readTime_iff lo hi t).mp ht
    refine ⟨lt,hv,?_,?_⟩
    · rw [a]; simpa [word] using hl
    · rw [b]; simpa [word] using hh
  · rintro ⟨lt,hv,hl,hh⟩
    rw [endpoint,hv,hl,hh]
    simp only [Option.bind_eq_bind,Option.bind_some,readTime_encode e.time lt]

structure View where
  boundary : Boundary
  main : List Words
  delegation : List Words
  deriving DecidableEq

def records (n : Word) (caps : List Words) : Words :=
  caps.flatMap (fun ws => n :: ws)

def encode (binary : ChunkEvidence.Batch) (x : View) : Words :=
  let b := x.boundary
  [0x43393046,b.batch.lo,b.batch.hi,binary.lo,binary.hi,1,1,0,0] ++
    (b.registers ++ [b.pc]).flatMap raw ++
    [1,0,2,b.top 0,b.top 1,0,1,128,1,4] ++ records 4 x.main ++
    [1,1991,1,8] ++ records 2 x.delegation

def parse (owner : Nat) (batch : ChunkEvidence.Batch) (ws : Words) : Option View := do
  let rs ← (List.range 32).mapM (endpoint ws)
  let pc ← endpoint ws 32
  let b : Boundary := ⟨owner,batch,0,[(0,0),(128,1),(1991,1)],(ws.drop 111).take 2,rs,pc⟩
  some ⟨b,(List.range 4).map (fun i => (ws.drop (119+33*i)).take 32),
    (List.range 8).map (fun i => (ws.drop (255+17*i)).take 16)⟩

def decode (owner : Nat) (batch binary : ChunkEvidence.Batch) (ws : Words) : Option View := do
  let x ← parse owner batch ws
  if ws.length == 390 && x.boundary.valid && decide (x.main.length = 4 ∧ x.delegation.length = 8) &&
    x.main.all (fun a => a.length == 32) && x.delegation.all (fun a => a.length == 16) &&
    decide (ws = encode binary x) then some x else none

variable {k : Nat} {batch binary : ChunkEvidence.Batch} {ws : Words} {x : View}

theorem decoded (ok : decode k batch binary ws = some x) :
    ws.length = 390 ∧ x.boundary.owner = k ∧ x.boundary.batch = batch ∧
    x.boundary.valid = true ∧ ws = encode binary x ∧
    x.main.length = 4 ∧ x.delegation.length = 8 ∧
    (∀ a ∈ x.main, a.length = 32) ∧ (∀ a ∈ x.delegation, a.length = 16) ∧
    (List.range 32).mapM (endpoint ws) = some x.boundary.registers ∧
    endpoint ws 32 = some x.boundary.pc := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
    Option.some.injEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨y,p,⟨⟨⟨⟨⟨len,valid⟩,shape⟩,a⟩,b⟩,eq⟩,rfl⟩ := ok
  simp only [parse,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at p
  obtain ⟨_,regs,_,pc,rfl⟩ := p
  exact ⟨len,rfl,rfl,valid,eq,shape.1,shape.2,a,b,regs,pc⟩

def payload (x : View) : Words :=
  let b := x.boundary
  InvocationJoin.message ⟨b.top 0,b.top 1,b.terminal,joinCap true x.main,joinCap false x.delegation⟩

def digest (x : View) : Words := List.ofFn (Blake.hashes.hash (payload x)).get

theorem agrees {s : Scope} {p : Pair} (ok : decode k batch binary ws = some x)
    (pair : choose s x.boundary = some p)
    (m : p.main.cosets = x.main) (d : p.blake.cosets = x.delegation) :
    (source x.boundary p).message = payload x ∧
    List.ofFn (source x.boundary p).seed.get = digest x := by
  have u : p.main.plan.unified = true := (routing pair true).2.2.1
  have v : p.blake.plan.unified = false := (routing pair false).2.2.1
  have eq : (source x.boundary p).message = payload x := by
    rw [message (decoded ok).2.2.2.1,frame,Delivery.flat,Delivery.flat,u,v,m,d]
    rfl
  exact ⟨eq,by rw [HashRead.Source.seed,eq]; rfl⟩

def link (s : Scope) (x : View) : Bool :=
  match choose s x.boundary with
  | some p => decide (p.main.cosets = x.main ∧ p.blake.cosets = x.delegation)
  | none => false

/-- The start id comes from the independent reservation log. The payload
is reconstructed from the pre-flattening snapshot and the checked routing. -/
theorem reservation {t : Observed.Capture} {os : Roles} {es : List Entry}
    {s : Scope} {ids : List (Option Nat)} {bs : List Boundary} {i upper : Nat}
    (ok : decode k batch binary ws = some x)
    (reg : Registration.attach upper t bs ids = some os)
    (book : build s t os = some es)
    (member : x.boundary ∈ bs)
    (tag : ids[i]? = some (some k))
    (caps : link s x = true) :
    ∃ r, t.starts[i]? = some r ∧ r.seed = digest x ∧ r.bits = 19 ∧
      0 < r.cores ∧ r.cores ≤ CPU.workers ∧
      t.obs[ticket t i]? = some (.start i) ∧ t.obs.count (.start i) = 1 := by
  obtain ⟨_,_,_,pick⟩ := Registration.bridge reg
  obtain ⟨_,b,_,_,atB,unique⟩ := pick i k tag
  have eq := unique _ member (decoded ok).2.1
  subst b
  obtain ⟨e,_,_,res⟩ := find_entry book atB
  obtain ⟨b,p,r,_,atB',hp,hr,_,req,_,_⟩ := ingredients res
  rw [atB,Option.join_some] at atB'
  cases Option.some.inj atB'
  rw [link,hp] at caps
  have pair := of_decide_eq_true caps
  have same := (agrees ok hp pair.1 pair.2).2
  have n := (List.getElem?_eq_some_iff.mp hr).choose
  obtain ⟨a,_,c⟩ := located (built book).2.1 n
  rw [request,decide_eq_true_eq] at req
  exact ⟨r,hr,req.1.trans same,req.2.1,req.2.2.1,req.2.2.2,a,c⟩

#print axioms readTime_iff
#print axioms readTime_encode
#print axioms readTime_reject
#print axioms readTime_emit
#print axioms endpoint_iff
#print axioms decoded
#print axioms agrees
#print axioms reservation

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.Producer
