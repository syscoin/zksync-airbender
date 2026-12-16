import NativeTowerWalk

/-! SYSCOIN. The memory check can be rerun using the raw callback blocks.
Each block begins at the boundary derived from the successful partition.
The witness is a pair of lists of Words, without any intermediate states. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower.Replay
open NC4.Sidecar (Word Words stream)
open NC4.Sidecar.Setup (Cache)
open Counted
open Statement (Totals Main CompleteSlice iterations)

def machineCap (fields : Words) :=
  let tops := fields.take 2
  [128,atWord tops 0,atWord tops 1] ++ List.replicate 13 0 ++ (fields.drop 130).take 128

def blakeCap (fields : Words) := (fields.drop 128).take 128

def fromBlocks (h : Words) (b : Word) (ms ds : List Words) : Totals :=
  let z := accumulated h (ms.map fun v => (v.drop 388).take 960)
    (ds.map fun v => (v.drop 386).take 576)
  let message := (Statement.header h ++ ms.flatMap machineCap) ++
    Statement.tag b ++ ds.flatMap blakeCap
  ⟨message,z.1,z.2⟩

def blocks {A : Type} (enc : Bool) (cs : List (Call A)) : List Words :=
  cs.map fun x => stream enc x.events

theorem inputs (enc : Bool) (h : Words) (b : Word) (us : List (Call Main))
    (bs : List (Call Totals)) :
    fromBlocks h b (blocks enc us) (blocks enc bs) = replay h b enc us bs := by
  simp only [fromBlocks,replay,blocks,List.flatMap_map,List.map_map,Statement.preimage,
    Statement.prefixWords,Statement.machines,Statement.blakes,machineData,blakeData]
  rfl

variable {t : Cache} {us : List (Call Main)} {bs : List (Call Totals)} {sl : CompleteSlice}

theorem exact_inputs (enc : Bool) (q : Partition t iterations sl us bs) :
    fromBlocks sl.h sl.b (blocks enc us) (blocks enc bs) = sl.d :=
  (inputs enc sl.h sl.b us bs).trans (terminal enc q)

theorem check_from_inputs (enc : Bool) (q : Partition t iterations sl us bs) :
    checkMemory sl.h sl.b (fromBlocks sl.h sl.b (blocks enc us) (blocks enc bs))
      sl.lo sl.hi = true := by
  rw [inputs]
  exact checked enc q

#print axioms inputs
#print axioms exact_inputs
#print axioms check_from_inputs
end RetainedEpilogue.Unified.Host.Tower.Replay
