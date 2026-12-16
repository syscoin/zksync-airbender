import NativeWhirValues

/-! SYSCOIN. Both native140 schedules specialize the same later-round
reader. Numeric projections are extracted at elaboration from the exact
constants in the two generated programs and checked in the kernel. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace RetainedEpilogue.Unified.Whir.Later

structure Phase where
  n : Nat
  bits : Nat
  foldBits : Nat
  oodBits : Nat
  width : Nat
  depth : Nat
  cosetLog : Nat
  domain : Nat
  draws : Nat
  deriving Lean.ToExpr, Repr, DecidableEq

structure Scheme where
  coordinates : Nat
  skip : Nat
  initialQueries : Nat
  maxEntries : Nat
  monomials : Nat
  inner : List Phase
  last : Phase
  deriving Lean.ToExpr, Repr

def parseScheme (raw : String) : Option Scheme := do
  let lines := ((raw.replace "=\n    [" "= [").splitOn "\n").map fields
  let [point] :: [skip,4,4,4,4,4] :: [base,n0,n1,n2,n3,n4] :: [_,b0,b1,b2,b3,b4] ::
    more := lines | none
  let [
       [_,f0,f1,f2,f3,f4],[1,1,1,1,1],[_,o0,o1,o2,o3],[m],[mono],[d0,d1,d2,d3,d4],[16],[128],
       [4],[w0,w1,w2,w3],[c0,c1,c2,c3],[l0,l1,l2,l3],[t0,t1,t2,t3],[g0,g1,g2,g3],
       [a0,a1,a2,a3],[maxN],[maxA],[4],[q],[16],[w4],[g4],[c4],[l4],[t4],[a4],[u],[v],[4],[]] :=
    more | none
  guard (q == n4 && u == b4 && v == f4)
  let mk := fun (n b f o w d l g a : Nat) => Phase.mk n b f o w d l g a
  let phases := [mk n0 b0 f0 o0 w0 d0 l0 g0 a0,mk n1 b1 f1 o1 w1 d1 l1 g1 a1,
    mk n2 b2 f2 o2 w2 d2 l2 g2 a2,mk n3 b3 f3 o3 w3 d3 l3 g3 a3]
  let last := mk n4 b4 f4 0 w4 d4 l4 g4 a4
  let all := phases ++ [last]
  guard (all.all fun p => p.n ≤ maxN && p.draws ≤ maxA)
  guard (all.map (fun p => 2^p.cosetLog) == [c0,c1,c2,c3,c4])
  guard (all.map (fun p => 2^(p.width-p.cosetLog)) == [t0,t1,t2,t3,t4])
  pure ⟨point,skip,base,m,mono,phases,last⟩

def unifiedRust : String := include_str "later_unified.rs"
def blakeRust : String := include_str "later_blake.rs"

elab "unifiedPlan" : term => do
  let some v := parseScheme unifiedRust | throwError "unsupported unified schedule"
  return Lean.toExpr v
elab "blakePlan" : term => do
  let some v := parseScheme blakeRust | throwError "unsupported Blake schedule"
  return Lean.toExpr v

def unified : Scheme := unifiedPlan
def blake : Scheme := blakePlan

def Phase.multi (p : Phase) := decide (32 ≤ p.n)
def Phase.room (p : Phase) := decide (p.width < 32 ∧ p.depth + 4 = p.width ∧ p.depth ≠ 21 ∧
  p.width + 4 = p.domain ∧ p.domain ≤ 26 ∧ p.cosetLog ≤ p.width ∧ p.draws % 8 = 0 ∧
  p.n * p.width ≤ (p.draws-1) * 32 ∧ 0 < p.draws ∧ 0 < p.bits ∧ 0 < p.foldBits)

def Scheme.phases (s : Scheme) := s.inner ++ [s.last]
def Scheme.queries (s : Scheme) := (s.phases.map Phase.n).sum

def Scheme.sized (s : Scheme) : Prop :=
  s.inner.length = 4 ∧ s.phases.all Phase.room = true ∧
  (s.inner.all fun p => p.multi && p.oodBits > 0) = true ∧
  s.coordinates = s.skip + 20 + s.monomials.log2 ∧
  s.initialQueries + (s.inner.map Phase.n).sum + 5 = s.maxEntries
instance (s : Scheme) : Decidable s.sized := by unfold Scheme.sized; infer_instance

theorem validated :
    unified.sized ∧ blake.sized ∧ unified.queries = 243 ∧ blake.queries = 239 ∧
    unified.monomials = 8 ∧ blake.monomials = 4 ∧
    unified.last.multi = false ∧ blake.last.multi = true := by decide +kernel

theorem widths :
    unified.phases.map Phase.depth = [18,18,15,12,9] ∧
    blake.phases.map Phase.depth = [18,16,13,10,7] ∧
    unified.phases.map Phase.n = [99,43,38,33,30] ∧
    blake.phases.map Phase.n = [74,51,43,38,33] ∧
    unified.phases.map Phase.foldBits = [18,18,17,16,15] ∧
    blake.phases.map Phase.foldBits = [17,15,15,14,13] := by decide +kernel

#print axioms validated
#print axioms widths
end RetainedEpilogue.Unified.Whir.Later
