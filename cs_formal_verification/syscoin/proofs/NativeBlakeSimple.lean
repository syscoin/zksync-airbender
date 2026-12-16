import NativeBlakeGkr
import NativeSimple

/-! SYSCOIN. The Blake selector table supplies eight lists in increasing
layer order. The emitted reader visits those lists in the opposite order. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Words)
open Ext

def rawSimple : String := include_str "gate_simple.rs"

def parseStages (s : String) : Option (List (List Gkr.Simple.Gate)) := do
  let ""::blocks := s.splitOn "        const SIMPLE_GATES:" | none
  guard (blocks.length == 8)
  blocks.mapM fun block => Gkr.Simple.parse ("const SIMPLE_GATES:" ++ block)

elab "simpleLevels" : term => do
  let some ss := parseStages rawSimple | throwError "unrecognized Blake simple gate table"
  return Lean.toExpr ss

def simple : List (List Gkr.Simple.Gate) := simpleLevels
def gates (i : Nat) := simple[i]?.getD []
def sizes := [707,328,167,87,45,25,15,8]
def arities := [327,167,87,45,25,15,8,6]

theorem stage_shapes :
    simple.length = 8 ∧
    (mains.reverse.map Gkr.Config.regular) = sizes ∧
    simple.map List.length = [186,97,52,27,16,11,5,5] ∧
    (simple.map (fun gs => (gs.map Gkr.Simple.arity).sum)) = arities ∧
    (sizes.zip simple).all (fun z => z.2.all (Gkr.Simple.fits z.1)) = true := by
  decide +kernel

theorem reverse_simple (i : Nat) (lookup base acc : Elem) (xs : Words) :
    Gkr.Simple.accumulate (gates i) lookup base acc xs =
    (gates i).reverse.foldl (fun r g => Gkr.Simple.hornerFrom (Gkr.Simple.eval g lookup xs) base r) acc :=
  Gkr.Simple.reverse_order _ _ _ _ _

#print axioms stage_shapes
#print axioms reverse_simple
end RetainedEpilogue.Unified.Delegation.Gate
