import NativeLaterProfile

/-! SYSCOIN. The internal and final WHIR folding reader. The initial folded
claim, scalar entries and cap all come from the preceding WHIR invocation.
All arithmetic is expressed in raw Montgomery limbs. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RetainedEpilogue.Unified.Whir.Later
open NC4.Sidecar
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext
open RetainedEpilogue.Counted (explicit_stream)

structure Entry where
  point : Elem
  factor : Elem
  coefficient : Elem

structure Accumulator where
  remaining : List Elem
  prefactor : Elem
  ood : List Entry
  base : List Entry

structure State where
  seed : Seed
  claim : Elem
  cap : Words
  acc : Accumulator

def init (s : Scheme) (point : List Elem) (r : Result) : State :=
  ⟨r.seed,r.claim,r.cap,point.drop s.skip,r.initialPrefactor,[⟨r.oodPoint,one,r.oodCoefficient⟩],
    r.baseEntries.map fun e => ⟨e.scalar,one,e.coefficient⟩⟩

def square (x : Elem) := mul x x

def advance (a : Accumulator) (alpha : Elem) : Accumulator :=
  let c := sub one alpha
  let d := sub (add alpha alpha) one
  let advanceFactor := fun x f => mul f (add c (mul d x))
  { a with remaining := a.remaining.drop 1
           prefactor := advanceFactor (a.remaining.headD zero) a.prefactor
           ood := a.ood.map fun e => ⟨square e.point,advanceFactor e.point e.factor,e.coefficient⟩ }

/-- The native base-entries helper specializes to pairs of challenges.
Two pairs are applied, after rather than inside the four scalar updates. -/
def extendPair (ws : List Elem) (alpha : Elem) : List Elem :=
  let c := sub one alpha
  let d := sub alpha c
  ws.map (mul · c) ++ ws.map (mul · d)

def basePair (a b : Elem) (entries : List Entry) : List Entry :=
  let ws := extendPair (extendPair [one] a) b
  entries.map fun e =>
    ⟨square (square e.point),mul e.factor (horner ws e.point),e.coefficient⟩

def batch (s : State) (alphas : List Elem) : State :=
  let a := s.acc
  let base := basePair (alphas[2]?.getD zero) (alphas[3]?.getD zero)
    (basePair (alphas[0]?.getD zero) (alphas[1]?.getD zero) a.base)
  { s with acc := { a with base := base } }

def omitted (s : State) (xs : Words) :=
  Coef.tail2 s.claim (get xs 0) (get xs 1)

def polynomial (s : State) (xs : Words) :=
  let a := get xs 0
  let b := get xs 1
  equal (add a (add (add a b) (packed (omitted s xs)))) s.claim

theorem inferred_unique {s : State} {xs : Words} (hc : Coef.valid s.claim)
    (ok : xs.all canonical = true) :
    Coef.valid (omitted s xs) ∧
    ∀ d, Coef.valid d → (omitted s xs = d ↔
      Coef.add (get xs 0) (Coef.add (Coef.add (get xs 0) (get xs 1)) d) = s.claim) :=
  ⟨Coef.valid2 hc (Gkr.valid_get ok) (Gkr.valid_get ok),
    fun d hd => Coef.implicit_iff _ _ _ d hc (Gkr.valid_get ok) (Gkr.valid_get ok) hd⟩

def seed (s : State) (xs nonce : Words) :=
  Gkr.proofSeed Blake.hashes
    (Blake.hashes.chain s.seed (xs ++ List.ofFn (omitted s xs))) nonce

def update (s : State) (xs : Words) (fresh : Seed) : State :=
  let alpha := afterPow fresh
  let y := horner [get xs 0,get xs 1,packed (omitted s xs)] alpha
  ⟨fresh,y,s.cap,advance s.acc alpha⟩

def step (p : Phase) (s : State) : Plan (State × Elem) :=
  readFields 12 fun xs =>
  .infer (omitted s xs) <|
  requireOK (polynomial s xs) <|
  readN 2 fun nonce =>
  let fresh := seed s xs nonce
  requireOK (work p.foldBits fresh) <|
  .done (update s xs fresh,afterPow fresh)

def folds (p : Phase) : Nat → State → Plan (State × List Elem)
  | 0, s => .done (s,[])
  | n+1, s => bind (step p s) fun a =>
      bind (folds p n a.1) fun b => .done (b.1,a.2::b.2)

variable {t : Cache} {p : Phase} {s : State} {es : List Event}

theorem step_accept {x : State × Elem} (w : Walk t (step p s) es x) :
    ∃ xs nonce, xs.length = 12 ∧ xs.all canonical = true ∧ nonce.length = 2 ∧
      polynomial s xs = true ∧ work p.foldBits (seed s xs nonce) = true ∧
      x = (update s xs (seed s xs nonce),afterPow (seed s xs nonce)) ∧
      es = xs.map Event.explicit ++ Event.inferred (omitted s xs) :: nonce.map Event.explicit := by
  obtain ⟨xs,_,lx,cx,rfl,w0⟩ := fields_iff.mp w
  cases w0 with
  | inferred next =>
    obtain ⟨poly,w1⟩ := splitGuard next
    obtain ⟨nonce,_,ln,rfl,w2⟩ := splitRead w1
    obtain ⟨pow,w3⟩ := splitGuard w2
    cases w3
    exact ⟨xs,nonce,lx,cx,ln,poly,pow,rfl,by rw [List.append_nil]⟩

theorem step_width {x : State × Elem} (w : Walk t (step p s) es x) :
    (stream false es).length = 14 ∧ (stream true es).length = 20 := by
  obtain ⟨xs,nonce,lx,_,ln,_,_,_,rfl⟩ := step_accept w
  have h (enc : Bool) (d : Event) (es : List Event) :
      stream enc (d::es) = d.source enc ++ stream enc es := by rw [stream,List.flatMap_cons];rfl
  simp only [stream_cat,h,explicit_stream,List.length_append,lx,ln,Event.source,Event.all,
    Event.kept]
  simp

theorem folds_width {x : State × List Elem} {n : Nat} (w : Walk t (folds p n s) es x) :
    (stream false es).length = 14*n ∧ (stream true es).length = 20*n ∧
    x.2.length = n ∧ x.1.cap = s.cap := by
  induction n generalizing s es x with
  | zero => rw [folds] at w; cases w; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [folds] at w
    obtain ⟨a,_,_,rfl,wa,wb⟩ := splitBind w
    obtain ⟨b,_,_,rfl,wc,wd⟩ := splitBind wb
    cases wd
    obtain ⟨l,r⟩ := step_width wa
    obtain ⟨l',r',m,k⟩ := ih wc
    obtain ⟨xs,nonce,_,_,_,_,_,rfl,_⟩ := step_accept wa
    simp only [List.append_nil,stream_cat,List.length_append,List.length_cons,k,update]
    exact ⟨by omega,by omega,by omega,trivial⟩

#print axioms inferred_unique
#print axioms step_accept
#print axioms folds_width
end RetainedEpilogue.Unified.Whir.Later
