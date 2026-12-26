import NativeAnchorCaps

/-! SYSCOIN. The numerical answers below are for a setup request that
is actually made. Reuse, shared paths and duplicate queries need not
ask for a sibling. No assertion concerns a witness or a memory request. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace V33.Pinned.Anchors
open NC4.Sidecar (Words Digest)
open NC4.Sidecar.Setup
open NC4.Sidecar.Path (addressAt queryAt allowed_iff node_bounds ascend flat_index)
open RetainedEpilogue.Unified

def picks (ws : Words) (i l : Nat) := queryAt (Whir.nodes ws) i l

def rawPair (c : Component) (r : Fin WIDTH) (d : Digest) : Prop :=
  ∀ j : Fin 8, ∀ k : Fin 4,
    let p := position r j k
    p < WIDTH*32 ∧ 2*p+1 < (text c).size ∧
      ∃ a b : UInt8, (text c)[2*p]? = some a ∧ (text c)[2*p+1]? = some b ∧
        (d j).extractLsb' (8*k.val) 8 = combine a.toNat b.toNat

theorem raw_pair (passed : checkedCaps = true) (c : Component) (r : Fin WIDTH) :
    rawPair c r (heap c (WIDTH+r.val)) := by
  intro j k p
  have size := (checked_iff.mp passed c).1
  exact ⟨(offsets r j k).2.2.2.1,by rw [size];exact (offsets r j k).2.2.2.2.2.1,
    decoded c r j k size⟩

structure SetupEvidence (c : Component) (ws : Words) : Prop where
  fixed : ws = registeredCap c
  physical : cap (heap c) = ws
  slots : ∀ r : Fin 16, ∀ j : Fin 8, r.val*8+j.val < 128 ∧
    ws[r.val*8+j.val]? = some (heap c (16+r.val) j)
  ordinary : ∀ i l, l < 9 → sibling fastTables (picks ws i l) = none
  cached : ∀ i, i < 2^25 → ∀ l, 9 ≤ l → l < 21 →
    let q := picks ws i l
    sibling fastTables q = some (heap c (address q)) ∧
    32 ≤ address q ∧ address q < 2*WIDTH ∧
    (WIDTH ≤ address q ↔ l = 9)
  anchor : ∀ i, i < 2^25 → ∃ r : Fin WIDTH, r.val = (i >>> 9) ^^^ 1 ∧
    ∃ d, sibling fastTables (picks ws i 9) = some d ∧ rawPair c r d
  result : ∀ i, i < 2^25 →
    let d := NC4.Sidecar.Stack.readCap (Whir.nodes ws) i
    ascend fastTables (heap c) Whir.parent i (leaf (raw c) (addressAt i 9)) 12 = some d ∧
      ∀ j : Fin 8, (i >>> 21)*8+j.val < 128 ∧ ws[(i >>> 21)*8+j.val]? = some (d j)

theorem reader (passed : checkedCaps = true) {c : Component} {ws : Words}
    (bound : ws = registeredCap c) : SetupEvidence c ws := by
  have physical := (checked_iff.mp passed c).2.trans bound.symm
  refine ⟨bound,physical,?_,?_,?_,?_,opens passed bound⟩
  · intro r j
    rw [← physical]
    exact cap_slot c r j
  · exact NC4.Sidecar.Path.ordinary _
  · exact fun _ idx _ low high => request passed bound idx low high
  · intro i idx
    have low : 9 < 21 := by decide
    have valid := (allowed_iff (Whir.nodes ws) idx low).mpr (Nat.le_refl _)
    have below : (i >>> 9) ^^^ 1 < WIDTH := valid.2.2.2.2
    exact ⟨⟨_,below⟩,rfl,_,(request passed bound idx (Nat.le_refl _) low).1,
      raw_pair passed c ⟨_,below⟩⟩

#print axioms raw_pair
#print axioms reader
end V33.Pinned.Anchors
