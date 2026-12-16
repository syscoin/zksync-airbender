import NativeStatementTrace
import NativeInitialProducts
import NativeStatementDraw

/-!
SYSCOIN. Derive the external words compared by the top-level memory check
from the exact events of every accepted component, in either encoding.
No count, tag, cap, seed, nonce or final product is supplied by the caller.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words Event Walk stream)
open NC4.Sidecar.Setup (Cache)
open Counted

def fixed := values challengeOK initialProducts
def iterations := Delegation.Complete.model fixed
abbrev Main := State Totals
abbrev CompleteSlice := Slice Main Totals

variable {t : Cache} {h : Words} {j : Nat} {s z : Main} {a d : Totals} {b : Word}
    {us : List (Call Main)} {bs : List (Call Totals)} {sl : CompleteSlice}

def machines (enc : Bool) (us : List (Call Main)) :=
  us.flatMap fun u => machineBlock enc u.events

def blakes (enc : Bool) (bs : List (Call Totals)) :=
  bs.flatMap fun v => delegationBlock enc v.events

def prefixWords (h : Words) (enc : Bool) (us : List (Call Main)) :=
  header h ++ machines enc us

def tag (b : Word) : Words := if b.toNat = 0 then [] else blakeTag

def preimage (h : Words) (b : Word) (enc : Bool) (us : List (Call Main)) (bs : List (Call Totals)) :=
  prefixWords h enc us ++ tag b ++ blakes enc bs

theorem machine_loop (enc : Bool) (q : Series t (machineStep iterations h) j s us z) :
    z.data.message = s.data.message ++ machines enc us ∧
      (machines enc us).length = 144 * us.length := by
  induction q with
  | nil => simp [machines]
  | @step i x y _ es xs w _ ih =>
    obtain ⟨next,width⟩ := machine_step (check:=challengeOK) (init:=initialProducts) enc w
    have parts : machines enc (⟨i,x,y,es⟩::xs) = machineBlock enc es ++ machines enc xs := rfl
    rw [parts,ih.1,next,List.append_assoc,List.length_append,width,ih.2,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem delegation_loop (enc : Bool) (q : Series t (iterations.blake h s b) j a bs d) :
    d.message = a.message ++ blakes enc bs ∧ (blakes enc bs).length = 128 * bs.length := by
  induction q with
  | nil => simp [blakes]
  | @step i x y _ es xs w _ ih =>
    obtain ⟨next,width⟩ := delegation_step (check:=challengeOK) (init:=initialProducts)
      (s:=s) (b:=b) enc w
    have parts : blakes enc (⟨i,x,y,es⟩::xs) = delegationBlock enc es ++ blakes enc xs := rfl
    rw [parts,ih.1,next,List.append_assoc,List.length_append,width,ih.2,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem exact_message (enc : Bool) (q : Partition t iterations sl us bs) :
    sl.d.message = preimage sl.h sl.b enc us bs ∧
      sl.d.message.length = 112 + 144 * us.length +
        (if bs.length = 0 then 0 else 16) + 128 * bs.length := by
  obtain ⟨first,l1⟩ := machine_loop enc q.machines
  obtain ⟨last,l2⟩ := delegation_loop enc q.blakes
  change sl.a.data.message = header sl.h ++ machines enc us at first
  change sl.d.message = (beginBlake sl.h sl.a.data sl.b).message ++ blakes enc bs at last
  have cut : (beginBlake sl.h sl.a.data sl.b).message = sl.a.data.message ++ tag sl.b := by
    simp only [beginBlake,tag]
    split <;> simp
  rw [cut,first] at last
  refine ⟨last,?_⟩
  have size : (tag sl.b).length = if bs.length = 0 then 0 else 16 := by
    rw [tag,q.blakeCount]
    split <;> rfl
  rw [last,List.length_append,List.length_append,List.length_append,
    header_width q.matched.headlen,l1,size,l2]

theorem same_seed (q : Partition t iterations sl us bs) :
    Blake.hashes.hash (preimage sl.h sl.b false us bs) =
    Blake.hashes.hash (preimage sl.h sl.b true us bs) := by
  rw [← (exact_message false q).1, ← (exact_message true q).1]

theorem agreement (enc : Bool) (q : Partition t iterations sl us bs) :
    let seed := Blake.hashes.hash (preimage sl.h sl.b enc us bs)
    let work := workSeed seed sl.lo sl.hi
    (work 0).toNat ≤ 8191 ∧ externalWords sl.h = challenges work ∧
    (∀ i, Ext.mul sl.d.read (initialProducts sl.h).1 i =
          Ext.mul sl.d.write (initialProducts sl.h).2 i) := by
  have checked := (memory_iff challengeOK initialProducts sl.h sl.a.data sl.d sl.b sl.lo sl.hi
    q.matched.cap).mp q.matched.memory
  rw [(exact_message enc q).1,challengeOK_iff] at checked
  exact ⟨checked.1.1,checked.1.2,checked.2⟩

#print axioms machine_loop
#print axioms delegation_loop
#print axioms exact_message
#print axioms same_seed
#print axioms agreement
end RetainedEpilogue.Unified.Statement
