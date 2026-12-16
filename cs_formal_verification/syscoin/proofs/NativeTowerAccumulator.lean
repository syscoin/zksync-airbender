import NativeTowerInitial

/-! SYSCOIN. Recover the canonical domain of the final accumulators from
the accepted unified and Blake callback walks, including a zero-Blake
suffix. No canonicality hypothesis is added to Statement.iterations. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower
open NC4.Sidecar (Word Words Event Walk)
open NC4.Sidecar.Setup (Cache)
open Counted
open Statement (Totals iterations fixed Main CompleteSlice)
attribute [local irreducible] Ext.mul

def admissible (z : Totals) : Prop := good z.read ∧ good z.write

theorem running (it : Bool) (z r e : Ext.Elem) : good (Statement.product it z r e) := by
  cases it <;> exact Ext.mul_valid _ _

theorem updated (tag : Words) (it : Bool) (z : Totals) (p : Initial) (o : Gkr.Output) :
    admissible (Statement.contribute tag it z p o) :=
  ⟨running _ _ _ _,running _ _ _ _⟩

variable {t : Cache} {h : Words} {j : Nat} {s z : Main}
    {m d : Totals} {n : Word} {es : List Event}
    {us : List (Call Main)} {bs : List (Call Totals)} {sl : CompleteSlice}

theorem machine_valid (w : Walk t (machineStep iterations h j s) es z) :
    admissible z.data := by
  obtain ⟨x,_,_,_,o,_, _, _, _, _, _, _, _, _, _,_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,eq,_⟩ :=
    Whir.Complete.inspect (v:=Delegation.Complete.join fixed) w
  rw [eq]
  exact updated (Statement.machineTag x.init) (folded h j) s.data x.init o

theorem blake_valid (w : Walk t (iterations.blake h s n j m) es d) :
    admissible d := by
  obtain ⟨_,_,_,x,o,_,_,_,_,_,_,_,_,eq⟩ := Delegation.decompose (v:=fixed.delegation) (hdr:=h) w
  rw [eq]
  exact updated [] false m x.init o

theorem machine_preserves (q : Series t (machineStep iterations h) j s us z)
    (init : admissible s.data) : admissible z.data := by
  induction q with
  | nil => exact init
  | step w _ ih => exact ih (machine_valid w)

theorem blake_preserves (q : Series t (iterations.blake h s n) j m bs d)
    (init : admissible m) : admissible d := by
  induction q with
  | nil => exact init
  | step w _ ih => exact ih (blake_valid (s:=s) (n:=n) w)

theorem final_valid (q : Partition t iterations sl us bs) : admissible sl.d := by
  have start : admissible (iterations.initMachine sl.h).data := ⟨unit_valid,unit_valid⟩
  have earlier := machine_preserves q.machines start
  apply blake_preserves q.blakes
  change admissible (Statement.beginBlake sl.h sl.a.data sl.b)
  unfold Statement.beginBlake
  split <;> exact earlier

#print axioms running
#print axioms updated
#print axioms machine_valid
#print axioms blake_valid
#print axioms final_valid
end RetainedEpilogue.Unified.Host.Tower
