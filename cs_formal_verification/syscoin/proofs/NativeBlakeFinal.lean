import NativeBlakeSimple
import NativeBlakePoly
import NativeBlakeCached

/-! SYSCOIN. The Blake final step starts with 220 scalar constraints,
then one vector lookup and 327 batched claim coefficients on layer
zero. Other layers use only the emitted simple gates. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Words)
open Gkr (Layer EndRounds)
open Ext

def beforeSimple (i : Nat) (alpha base : Elem) (xs : Words) :=
  if i = 0 then
    add (Gkr.Lookup.evalVector vector alpha xs) (mul (evaluatePrefix base xs) base)
  else zero

def accumulator (i : Nat) (alpha lookup base : Elem) (xs : Words) :=
  Gkr.Simple.accumulate (gates i) lookup base (beforeSimple i alpha base xs) xs

def finalStep (alpha lookup : Elem) (i : Nat) (s : Layer) (m : EndRounds) (xs : Words) :=
  equal (mul (accumulator i alpha lookup s.base xs) m.req.weight) m.req.claim

def cached (external : Words) (alpha : Elem) (i : Nat) (s : Layer) :=
  if i = 0 then allCached external alpha s else true

def emitted : Gates := fun external _ challenges =>
  let alpha := get challenges 0
  let lookup := get challenges 1
  ⟨finalStep alpha lookup,cached external alpha⟩

theorem cache_relation {ext ch : Words} {p : Initial} {s : Layer}
    (ok : (emitted ext p ch).cached 0 s = true) : Verified ext (get ch 0) s :=
  cached_ok ok

theorem emitted_order (i : Nat) (alpha lookup base : Elem) (xs : Words) :
    accumulator i alpha lookup base xs =
      (gates i).reverse.foldl
        (fun r g => Gkr.Simple.hornerFrom (Gkr.Simple.eval g lookup xs) base r)
        (beforeSimple i alpha base xs) := reverse_simple _ _ _ _ _

theorem bottom (alpha lookup base : Elem) (xs : Words) :
    accumulator 0 alpha lookup base xs =
      Gkr.Simple.accumulate (gates 0) lookup base
        (add (Gkr.Lookup.evalVector vector alpha xs)
          (mul (horner ((polys.map (fun p => Gkr.Poly.eval p xs)).reverse) base) base)) xs := by
  rw [←reversed_prefix]
  rfl

theorem ordinary {i : Nat} (nz : i ≠ 0) (alpha lookup base : Elem) (xs : Words) :
    accumulator i alpha lookup base xs =
      horner (Gkr.Simple.values (gates i) lookup xs) base := by
  rw [accumulator,beforeSimple,ite_eq_right nz]
  exact Gkr.Simple.initialized _ _ _ _

#print axioms cache_relation
#print axioms emitted_order
#print axioms bottom
#print axioms ordinary
end RetainedEpilogue.Unified.Delegation.Gate
