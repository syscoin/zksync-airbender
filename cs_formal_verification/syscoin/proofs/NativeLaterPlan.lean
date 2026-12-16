import NativeLaterLeaf

/-! SYSCOIN. Internal and final WHIR callback continuation for the
unified and Blake schedules. No decoded opening tape or query indices
are parameters. The previous oracle is checked before advancing. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace RetainedEpilogue.Unified.Whir.Later
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext

structure Opened where
  query : Query
  data : Words

def scan (p : Phase) (cap : Words) :
    List Query → Option Nat → Saved → List Opened → Plan (List Opened)
  | [],_,_,seen => .done seen.reverse
  | q::qs,prev,s,seen => bind (leaf p cap q.tree (successor qs) prev s) fun x =>
      scan p cap qs (some q.tree) x.saved (⟨q,x.data⟩::seen)

def samples (p : Phase) (cap : Words) (querySeed : Seed) :=
  scan p cap (ordered p querySeed) none {} []

def tensor (alphas : List Elem) :=
  alphas.foldl (fun ws a => ws ++ ws.map (mul · a)) [one]

def foldLeaf (weights : List Elem) (ws : Words) := dot (group 16 ws) weights

structure Sample where
  point : Elem
  value : Elem
  querySeed : Seed
  newCap : Words

def sample (p : Phase) (s : State) : Plan Sample :=
  readN 128 fun cap =>
  readN 2 fun oodNonce =>
  let oodSeed := Gkr.proofSeed Blake.hashes (Blake.hashes.chain s.seed cap) oodNonce
  requireOK (work p.oodBits oodSeed) <|
  readFields 6 fun value =>
  readN 2 fun queryNonce =>
  let q := Gkr.proofSeed Blake.hashes (Blake.hashes.chain oodSeed value) queryNonce
  requireOK (work p.bits q) <|
  .done ⟨afterPow oodSeed,get value 0,q,cap⟩

def next (p : Phase) (s : State) (alphas : List Elem) (r : Sample) (xs : List Opened) : State :=
  let fresh := Blake.hashes.hash (List.ofFn (draws p r.querySeed).2)
  let delta := get ((List.ofFn fresh).map reduceRaw) 0
  let coefficients := (powers delta (p.n+2)).drop 2
  let weights := tensor alphas
  let coefficient := fun (x : Opened) => coefficients[x.query.q]?.getD zero
  let correction := xs.foldl (fun a x =>
    add a (mul (foldLeaf weights x.data) (coefficient x))) (mul r.value delta)
  let entries := xs.map fun x => Entry.mk (basePoint p x.query) one (coefficient x)
  let acc := s.acc
  ⟨fresh,add s.claim correction,r.newCap,
    { acc with ood := acc.ood ++ [⟨r.point,one,delta⟩], base := acc.base ++ entries }⟩

def internal (p : Phase) (s : State) : Plan State :=
  bind (folds p 4 s) fun f =>
  let a := batch f.1 f.2
  bind (sample p a) fun r =>
  bind (samples p a.cap r.querySeed) fun xs =>
  .done (next p a f.2 r xs)

def rounds : List Phase → State → Plan State
  | [],s => .done s
  | p::ps,s => bind (internal p s) fun r => rounds ps r

def coeffs (scheme : Scheme) (s : State) : Plan (List Elem × Seed) :=
  readFields (scheme.monomials*6) fun xs =>
  readN 2 fun nonce =>
  let q := Gkr.proofSeed Blake.hashes (Blake.hashes.chain s.seed xs) nonce
  requireOK (work scheme.last.bits q) <|
  .done (group scheme.monomials xs,q)

def reducePairs (z : Elem) : List Elem → List Elem
  | a::b::tail => add a (mul b z) :: reducePairs z tail
  | _ => []

def expected (a : Accumulator) (mono : List Elem) : Elem :=
  let f := a.remaining.foldl (fun ws z => reducePairs z ws) mono
  let initial := mul a.prefactor (f.headD zero)
  let term := fun (acc : Elem) (e : Entry) =>
    add acc (mul (mul (horner mono e.point) e.factor) e.coefficient)
  a.base.foldl term (a.ood.foldl term initial)

def agree (p : Phase) (mono alphas : List Elem) (xs : List Opened) :=
  let ws := tensor alphas
  xs.all fun x => equal (horner mono (basePoint p x.query)) (foldLeaf ws x.data)

def finish (scheme : Scheme) (s : State) : Plan Unit :=
  bind (folds scheme.last 4 s) fun f =>
  let a := batch f.1 f.2
  bind (coeffs scheme a) fun c =>
  bind (samples scheme.last a.cap c.2) fun xs =>
  requireOK (agree scheme.last c.1 f.2 xs) <|
  requireOK (equal (expected a.acc c.1) a.claim) <|
  .done ()

/-- The shape guard protects the generic interface only. Both generated
specializations discharge it by the source-projected kernel theorem. -/
def verify (scheme : Scheme) (point : List Elem) (r : Result) :=
  requireOK (decide scheme.sized) <|
  bind (rounds scheme.inner (init scheme point r)) (finish scheme)

theorem actual_unified (point : List Elem) (r : Result) :
    verify unified point r =
    bind (rounds unified.inner (init unified point r)) (finish unified) := by
  rw [verify,decide_eq_true validated.1]
  rfl

theorem actual_blake (point : List Elem) (r : Result) :
    verify blake point r =
    bind (rounds blake.inner (init blake point r)) (finish blake) := by
  rw [verify,decide_eq_true validated.2.1]
  rfl

theorem final_checks {t : Cache} {scheme : Scheme} {s : State} {es : List Event}
    (w : Walk t (finish scheme s) es ()) :
    ∃ f c xs a b d, es = a ++ (b ++ d) ∧
      Walk t (folds scheme.last 4 s) a f ∧
      Walk t (coeffs scheme (batch f.1 f.2)) b c ∧
      Walk t (samples scheme.last (batch f.1 f.2).cap c.2) d xs ∧
      agree scheme.last c.1 f.2 xs = true ∧
      equal (expected (batch f.1 f.2).acc c.1) (batch f.1 f.2).claim = true := by
  obtain ⟨f,a,_,rfl,wa,x⟩ := splitBind w
  obtain ⟨c,b,_,rfl,wb,y⟩ := splitBind x
  obtain ⟨xs,d,_,rfl,wd,z⟩ := splitBind y
  obtain ⟨accepted,v⟩ := splitGuard z
  obtain ⟨last,u⟩ := splitGuard v
  cases u
  exact ⟨f,c,xs,a,b,d,by rw [List.append_nil],wa,wb,wd,accepted,last⟩

#print axioms actual_unified
#print axioms actual_blake
#print axioms final_checks
end RetainedEpilogue.Unified.Whir.Later
