import NativeBlakeGkr

/-! SYSCOIN. Initial WHIR with zero folds. No sumcheck, fold nonce, or
coordinate is consumed before the first intermediate cap. Each oracle
commits one value per column. Tree-order sorting leaves the original
challenge-power index intact. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Delegation
open Ext
open NC4.Sidecar (Word Words Plan Walk Event)
open NC4.Sidecar.Setup (Cache)
open Whir (Query Result BaseEntry Triple Paths Pending)
variable {A : Type}

structure Input where
  cap : Words
  oodNonce : Words
  value : Words
  queryNonce : Words

def Input.words (x : Input) := x.cap ++ x.oodNonce ++ x.value ++ x.queryNonce

def Input.oodSeed (x : Input) (h : Hashes) (o : Gkr.Output) :=
  Gkr.proofSeed h (h.chain o.seed x.cap) x.oodNonce

def Input.querySeed (x : Input) (h : Hashes) (o : Gkr.Output) :=
  Gkr.proofSeed h (h.chain (x.oodSeed h o) x.value) x.queryNonce

def preamble (h : Hashes) (o : Gkr.Output) (k : Input → Plan A) : Plan A :=
  readN 128 fun cap =>
  readN 2 fun oodNonce =>
  let ood := Gkr.proofSeed h (h.chain o.seed cap) oodNonce
  requireOK (Whir.work 9 ood) <|
  readFields 6 fun vals =>
  readN 2 fun queryNonce =>
  let q := Gkr.proofSeed h (h.chain ood vals) queryNonce
  requireOK (Whir.work 19 q) <|
  k ⟨cap,oodNonce,vals,queryNonce⟩

def reverseThree (n : Nat) := 4*(n%2) + 2*(n/2%2) + n/4

def treeIndex (n : Nat) := reverseThree (n%8) * 4194304 + n/8

def readQuery (ws : Words) (i : Nat) : Query :=
  let raw := Whir.bitsAt ws i
  ⟨i,raw,treeIndex raw⟩

def ordered (ws : Words) := ((List.range 164).map (readQuery ws)).mergeSort Whir.first

theorem query_count (ws : Words) : (ordered ws).length = 164 := by
  rw [ordered,List.length_mergeSort,List.length_map,List.length_range]

theorem query_positions (ws : Words) : ((ordered ws).map Query.q).Perm (List.range 164) := by
  have h := (List.mergeSort_perm ((List.range 164).map (readQuery ws)) Whir.first).map Query.q
  rw [List.map_map] at h
  change List.Perm _ ((List.range 164).map id) at h
  rw [List.map_id] at h
  exact h

def generator := Whir.generator * Whir.generator % prime

theorem root_order :
    Whir.powBase generator (2^25) = 1 ∧ Whir.powBase generator (2^24) = prime - 1 :=
  by decide +kernel

structure Begin where
  seed : Seed
  queries : List Query
  gamma : List Elem
  weights : Array Elem
  delta : Elem
  cap : Words
  oodPoint : Elem
  claim : Elem
  correction : Elem

def beginRound (h : Hashes) (o : Gkr.Output) (x : Input) : Begin :=
  let gamma := Whir.powers o.batch 194
  let (drawn,last) := Gkr.draw h (x.querySeed h o) 17
  let fresh := h.hash (List.ofFn last)
  let delta := get ((List.ofFn fresh).map reduceRaw) 0
  ⟨fresh,ordered (drawn.drop 1),gamma,((Whir.powers delta 166).drop 2).toArray,
    delta,x.cap,Whir.afterPow (x.oodSeed h o),dot gamma (o.claims.take 194),mul (get x.value 0) delta⟩

def entry (s : Begin) (q : Query) : BaseEntry :=
  ⟨Whir.ofNat (Whir.powBase generator q.raw),s.weights[q.q]?.getD zero⟩

def openThree (p : Initial) (i j : Nat) (prev : Option Nat) (s : Paths) : Plan Triple :=
  bind (readFields 57 (Whir.path p.memory i j prev s.memory)) fun mem =>
  bind (readFields 135 (Whir.path p.witness i j prev s.witness)) fun wit =>
  bind (readFields 2 (Whir.path p.setup i j prev s.setup)) fun setup =>
  .done ⟨mem,wit,setup⟩

def step (s : Begin) (a : Pending) (q : Query) (x : Triple) : Pending :=
  let val := dot s.gamma (x.words.map Whir.embed)
  let weighted := mul val (s.weights[q.q]?.getD zero)
  ⟨x.paths,some q.tree,add a.correction weighted⟩

def scan (p : Initial) (s : Begin) : List Query → Pending → Plan Pending
  | [],a => .done a
  | q::qs,a => bind (openThree p q.tree (Whir.successor qs) a.prev a.paths) fun x =>
      scan p s qs (step s a q x)

def startScan (s : Begin) : Pending := { correction := s.correction }

def finish (s : Begin) (a : Pending) : Result :=
  ⟨s.seed,add s.claim a.correction,s.cap,one,s.oodPoint,s.delta,s.queries.map (entry s)⟩

def initial (p : Initial) (o : Gkr.Output) : Plan Result :=
  preamble Blake.hashes o fun x =>
    let s := beginRound Blake.hashes o x
    bind (scan p s s.queries (startScan s)) fun a => .done (finish s a)

theorem result_shape (h : Hashes) (o : Gkr.Output) (x : Input) (a : Pending) :
    let r := finish (beginRound h o x) a
    r.baseEntries.length = 164 ∧ r.initialPrefactor = one ∧ r.cap = x.cap ∧
    r.oodPoint = Whir.afterPow (x.oodSeed h o) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  rw [finish]
  change (List.map _ _).length = _
  rw [List.length_map]
  exact query_count _

#print axioms query_count
#print axioms query_positions
#print axioms root_order
#print axioms result_shape
end RetainedEpilogue.Unified.Delegation
