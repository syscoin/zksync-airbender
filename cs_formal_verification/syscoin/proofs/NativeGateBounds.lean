import NativeGateSource

/-! SYSCOIN. Close the generated-program shape obligations in the kernel.
Check all instruction inputs and constants, the cached-claim indices, and
the precise position of omitted (zero) output coefficients. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace RetainedEpilogue.Unified.Gkr.Generated

def Block.fits (n : Nat) : Block → Bool
  | .poly p => Poly.fits n p
  | .simple gs => gs.all (Simple.fits n)
  | .ram _ => decide (94 < n)

def Block.terms : Block → Nat
  | .poly _ | .ram _ => 1
  | .simple gs => (gs.map Simple.arity).sum

def Block.count : Block → Nat
  | .poly p => p.code.length
  | _ => 0

def BlockKind : Block → Nat
  | .poly _ => 0
  | .simple gs => gs.length
  | .ram true => 1
  | .ram false => 2

def total (i : Nat) := ((blocks i).map Block.terms).sum

theorem schedule :
    (blocks 0).map BlockKind = List.replicate 79 0 ++ [13] ++ List.replicate 41 0 ++ [1,2,5] ∧
    (blocks 1).map BlockKind = [16] ∧ (blocks 2).map BlockKind = [12] ∧
    (blocks 3).map BlockKind = [7] ∧ ((blocks 0).map Block.count).sum = 1082 := by
  decide +kernel

theorem input_bounds :
    (blocks 0).all (Block.fits 111) = true ∧ (blocks 1).all (Block.fits 37) = true ∧
    (blocks 2).all (Block.fits 25) = true ∧ (blocks 3).all (Block.fits 16) = true := by
  decide +kernel

theorem profile (c : Config) (mem : c ∈ Gkr.stages) :
    (blocks c.idx).all (Block.fits c.regular) = true ∧
    claims[c.idx]? = some (List.range c.used) ∧ total c.idx = c.used + if c.idx = 0 then 79 else 0 := by
  simp only [Gkr.stages,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> decide +kernel

theorem target_sets :
    relations.l1.map Lookup.Check.target = List.range' 72 5 ∧
    relations.perm.map Permutation.Check.target = List.range' 110 8 ∧
    relations.l0.map Lookup.Check.target = List.range' 118 8 := by decide +kernel

theorem cache_bounds :
    relations.l1.all (Lookup.fits 77) = true ∧ relations.l0.all (Lookup.fits 126) = true ∧
    relations.perm.all (Permutation.fits 126) = true := by decide +kernel

#print axioms schedule
#print axioms input_bounds
#print axioms profile
#print axioms target_sets
#print axioms cache_bounds
end RetainedEpilogue.Unified.Gkr.Generated
