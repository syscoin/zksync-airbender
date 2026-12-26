import NativeTowerBlocks

/-! SYSCOIN. Rebuild both accumulated products with host word operations.
The input projections use the exact callback events in order. No intermediate
states, product values, flags or indices are taken from the witness. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower.Replay
open NC4.Sidecar (Word Words Event Walk stream)
open NC4.Sidecar.Setup (Cache)
open Counted
open Statement (Totals Main CompleteSlice iterations)
attribute [local irreducible] Ext.mul mul span advance Gkr.rangeProduct pairOf

/-- The host uses both global permutation products, plus the two
initialization and teardown products only on the trailing machines. -/
def machines (h : Words) : Nat → Values → List Words → Values
  | _, x, [] => x
  | j, x, v::vs => machines h (j+1) (advance (folded h j) x v) vs

def blakes (x : Values) (blocks : List Words) :=
  blocks.foldl (advance false) x

def machineData (enc : Bool) (us : List (Call Main)) :=
  us.map fun u => unifiedWords enc u.events

def blakeData (enc : Bool) (bs : List (Call Totals)) :=
  bs.map fun b => blakeWords enc b.events

def accumulated (h : Words) (uv bv : List Words) :=
  blakes (machines h 0 (Ext.one,Ext.one) uv) bv

def replay (h : Words) (b : Word) (enc : Bool) (us : List (Call Main))
    (bs : List (Call Totals)) : Totals :=
  let p := accumulated h (machineData enc us) (blakeData enc bs)
  ⟨Statement.preimage h b enc us bs,p.1,p.2⟩

variable {t : Cache} {h : Words} {j : Nat} {s z : Main} {a d : Totals} {b : Word}
    {us : List (Call Main)} {bs : List (Call Totals)} {sl : CompleteSlice}

theorem machines_agree (enc : Bool) (q : Series t (machineStep iterations h) j s us z)
    (ok : admissible s.data) :
    machines h j (pairOf s.data) (machineData enc us) = pairOf z.data := by
  induction q with
  | nil => rfl
  | @step i x y _ es xs w _ ih =>
    change machines h (i+1)
      (advance (folded h i) (pairOf x.data) (unifiedWords enc es)) (machineData enc xs) = _
    rw [unified_step enc w ok]
    exact ih (machine_valid w)

theorem blakes_agree (enc : Bool) (q : Series t (iterations.blake h s b) j a bs d)
    (ok : admissible a) :
    blakes (pairOf a) (blakeData enc bs) = pairOf d := by
  induction q with
  | nil => rfl
  | @step i x y _ es xs w _ ih =>
    change blakes (advance false (pairOf x) (blakeWords enc es)) (blakeData enc xs) = _
    rw [blake_step (s:=s) (n:=b) enc w ok]
    exact ih (blake_valid (s:=s) (n:=b) w)

theorem both (enc : Bool) (q : Partition t iterations sl us bs) :
    accumulated sl.h (machineData enc us) (blakeData enc bs) = pairOf sl.d := by
  have start : admissible (iterations.initMachine sl.h).data := ⟨unit_valid,unit_valid⟩
  have front := machines_agree enc q.machines start
  have mid := machine_preserves q.machines start
  have joined : admissible (Statement.beginBlake sl.h sl.a.data sl.b) := by
    unfold Statement.beginBlake
    split <;> exact mid
  have same : pairOf (Statement.beginBlake sl.h sl.a.data sl.b) = pairOf sl.a.data := by
    unfold Statement.beginBlake pairOf
    split <;> rfl
  have last := blakes_agree enc q.blakes joined
  change blakes (pairOf (Statement.beginBlake sl.h sl.a.data sl.b))
    (blakeData enc bs) = pairOf sl.d at last
  rw [same,← front] at last
  unfold pairOf at last ⊢
  exact last

theorem terminal (enc : Bool) (q : Partition t iterations sl us bs) :
    replay sl.h sl.b enc us bs = sl.d := by
  rw [replay,both enc q,← (Statement.exact_message enc q).1]
  unfold pairOf
  rfl

theorem both_streams (q : Partition t iterations sl us bs) :
    replay sl.h sl.b true us bs = replay sl.h sl.b false us bs :=
  (terminal true q).trans (terminal false q).symm

theorem checked (enc : Bool) (q : Partition t iterations sl us bs) :
    checkMemory sl.h sl.b (replay sl.h sl.b enc us bs) sl.lo sl.hi = true := by
  rw [terminal enc q]
  exact (accepted q).2.1

#print axioms machines_agree
#print axioms blakes_agree
#print axioms both
#print axioms terminal
#print axioms both_streams
#print axioms checked
end RetainedEpilogue.Unified.Host.Tower.Replay
