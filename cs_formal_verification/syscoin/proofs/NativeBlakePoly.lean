import NativeGatePoly

/-! SYSCOIN. Each generated prefix block contributes one scalar constraint
before the vector lookup and reverse simple-gate accumulation. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 9500000
namespace RetainedEpilogue.Unified.Delegation.Gate
open Gkr.Poly (Polynomial)
open NC4.Sidecar (Words)
open Ext

def rawPolys : String := include_str "gate_poly.rs"

def parsePolys (s : String) : Option (List Polynomial) := do
  let ""::back := (s.splitOn "\n    }\n").reverse | none
  guard (back.length == 220)
  back.reverse.mapM fun body => Gkr.Poly.parse (body ++ "\n    }")

elab "blakePrefix" : term => do
  let some ps := parsePolys rawPolys | throwError "unrecognized Blake polynomial"
  return Lean.toExpr ps

def polys : List Polynomial := blakePrefix

theorem poly_shape : polys.length = 220 ∧ polys.all (Gkr.Poly.fits 707) = true := by
  decide +kernel

def evaluatePrefix (base : Elem) (xs : Words) :=
  polys.foldl (fun (a : Elem) p => add (Gkr.Poly.eval p xs) (mul a base)) zero

theorem reversed_prefix (base : Elem) (xs : Words) :
    evaluatePrefix base xs = horner ((polys.map (fun p => Gkr.Poly.eval p xs)).reverse) base := by
  have rev (ps : List Polynomial) (a : Elem) :
      ps.foldl (fun b p => add (Gkr.Poly.eval p xs) (mul b base)) a =
      Gkr.Simple.hornerFrom ((ps.map (fun p => Gkr.Poly.eval p xs)).reverse) base a := by
    induction ps generalizing a with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,List.map_cons,List.reverse_cons,ih]
      unfold Gkr.Simple.hornerFrom
      rw [List.foldr_append,List.foldr_cons,List.foldr_nil]
  exact rev polys zero

theorem prefix_valid (base : Elem) (xs : Words) :
    NC4.Sidecar.Coef.valid (evaluatePrefix base xs) := by
  suffices ∀ ps : List Polynomial, ∀ x : Elem, NC4.Sidecar.Coef.valid x →
      NC4.Sidecar.Coef.valid (ps.foldl (α:=Elem) (fun (a : Elem) p => add (Gkr.Poly.eval p xs) (mul a base)) x)
    from this _ _ (by rw [zero,packed_raw];intro _;exact Nat.zero_lt_succ _ : NC4.Sidecar.Coef.valid zero)
  intro ps
  induction ps with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro _ _
    rw [List.foldl_cons]
    exact ih _ (add_valid _ _)

#print axioms poly_shape
#print axioms reversed_prefix
#print axioms prefix_valid
end RetainedEpilogue.Unified.Delegation.Gate
