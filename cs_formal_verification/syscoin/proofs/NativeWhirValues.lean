import NativeWhirLeaf

/-! SYSCOIN. Arithmetic projection for the initial WHIR round through
the next sumcheck claim. Digests and claims use the same raw Montgomery
representations as the GKR callback. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Plan Walk)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext

def embed (raw : Word) : Elem := packed fun i => if i.val = 0 then raw else 0
def ofNat (n : Nat) := embed (limb (n*R))
def generator := cfg.generator * cfg.generator % prime
def generatorInv := invBase generator
def half := ofNat ((prime + 1)/2)

def powBase (x e : Nat) : Nat := Id.run do
  let mut a := x
  let mut y := 1
  for i in [:cfg.domainLog+1] do
    if e.testBit i then y := y*a%prime
    a := a*a%prime
  return y

/-- These equalities are checked in the kernel, including the numeric
generator selected by the 26-bit domain and its inverse. -/
theorem roots :
    generator * generatorInv % prime = 1 ∧
    powBase generator (2^26) = 1 ∧ powBase generator (2^25) = prime-1 ∧
    2*((prime+1)/2) % prime = 1 := by decide +kernel

structure Starting where
  seed : Seed
  queries : List Query
  alphas : List Elem
  gamma : List Elem
  delta : Elem
  weights : List Elem
  initialPrefactor : Elem
  oodPoint : Elem
  foldedClaim : Elem
  correction : Elem
  cap : Words

def queryWords (h : Hashes) (o : Gkr.Output) (x : Input) :=
  (drawWords h (x.querySeed h o)).1.drop 1

def beginRound (h : Hashes) (o : Gkr.Output) (x : Input) : Starting :=
  let alpha := afterPow (x.alphaSeed h o)
  let z := o.point.headD zero
  let eq := add (sub one alpha) (mul (sub (add alpha alpha) one) z)
  let folded := horner [get x.coeff 0,get x.coeff 1,packed (omitted o x.coeff)] alpha
  let (drawn,last) := drawWords h (x.querySeed h o)
  let fresh := h.hash (List.ofFn last)
  let delta := get ((List.ofFn fresh).map reduceRaw) 0
  let correction := mul (get x.value 0) delta
  ⟨fresh,ordered (drawn.drop 1),[alpha],powers o.batch cfg.cols,delta,
    (powers delta (cfg.count+2)).drop 2,eq,afterPow (x.oodSeed h o),folded,correction,x.cap⟩

/-- Column j contributes a pair of base coefficients. The concatenation
is memory 0…37, witness 38…95 and setup 96…105. -/
def batchPair (gamma : List Elem) (ws : Words) : Elem × Elem :=
  let vals := (List.range cfg.cols).map fun i =>
    (embed (atWord ws (2*i)),embed (atWord ws (2*i+1)))
  (dot gamma (vals.map Prod.fst),dot gamma (vals.map Prod.snd))

def contribution (s : Starting) (q : Query) (x : Triple) : Elem :=
  let (a,b) := batchPair s.gamma x.words
  let alpha := s.alphas.headD zero
  let ratio := mul alpha (ofNat (powBase generatorInv q.raw))
  let folded := mul (add (add a b) (mul (sub a b) ratio)) half
  mul folded (s.weights[q.q]?.getD zero)

structure BaseEntry where
  scalar : Elem
  coefficient : Elem

def entry (s : Starting) (q : Query) : BaseEntry :=
  ⟨ofNat (powBase generator (2*q.raw)),s.weights[q.q]?.getD zero⟩

structure Pending where
  paths : Paths := {}
  prev : Option Nat := none
  correction : Elem

def initial (s : Starting) : Pending := { correction := s.correction }

def step (s : Starting) (acc : Pending) (q : Query) (x : Triple) : Pending :=
  ⟨x.paths,some q.tree,add acc.correction (contribution s q x)⟩

def endIndex : Nat := 2^64-1
def successor (xs : List Query) := (xs.head?.map Query.tree).getD endIndex

def scan (p : Initial) (s : Starting) : List Query → Pending → Plan Pending
  | [],a => .done a
  | q::qs,a => bind (openThree p q.tree (successor qs) a.prev a.paths) fun x =>
      scan p s qs (step s a q x)

structure Result where
  seed : Seed
  claim : Elem
  cap : Words
  initialPrefactor : Elem
  oodPoint : Elem
  oodCoefficient : Elem
  baseEntries : List BaseEntry

def finish (s : Starting) (a : Pending) : Result :=
  ⟨s.seed,add s.foldedClaim a.correction,s.cap,s.initialPrefactor,
    s.oodPoint,s.delta,s.queries.map (entry s)⟩

def round (p : Initial) (o : Gkr.Output) : Plan Result :=
  preamble Blake.hashes o fun x =>
  let s := beginRound Blake.hashes o x
  bind (scan p s s.queries (initial s)) fun a => .done (finish s a)

theorem count (h : Hashes) (o : Gkr.Output) (x : Input) (a : Pending) :
    (finish (beginRound h o x) a).baseEntries.length = 201 := by
  rw [finish]
  change (List.map _ _).length = _
  rw [List.length_map]
  exact length _

#print axioms roots
#print axioms count
end RetainedEpilogue.Unified.Whir
