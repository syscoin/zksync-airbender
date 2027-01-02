import NativeWorkCoreResult

/-! The two carriers for the same 320-transfer statement are computed
separately. Changing only the first 32 bytes is a negative control.
The second carrier is not evidence of an execution of the release guest. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreReceiptControl

open NativeChain.Boundary (typed)
open V33.Guest (Buf be hashVector keccak key)
open CoreResult (archiveBytes archiveCounts sysnat check)

def archived : Buf :=
  2 :: be 32 0x1d7011819ef85d5cba61763245aaa783ef0ccb91764619aa7f4ac4f8aabfc796

def exchanged : Buf :=
  2 :: be 32 0x55123793e2c36c22da132f8c754376b7c7abf0cd08fc0cd2fa96712ab99e722c

def withReleaseKey : Buf :=
  List.ofFn key ++ ReleaseBinding.ercRegisters.take 32

theorem payload_bytes :
    archiveBytes = be 64 0xff09ebc1e29e9640af5e393a7cb85d8747eaf8426188ff36fe96e3f1b57a9ee35bdb824660893b91f768ffaf9f21141525350b1ac5d05b5721d233d35c0f3612 ∧
    withReleaseKey = be 64 0x5a752aa7920add421d7ed8c1608cda26ecc8aafcc465c86bce268e54175f99c05bdb824660893b91f768ffaf9f21141525350b1ac5d05b5721d233d35c0f3612 ∧
    archiveBytes.drop 32 = withReleaseKey.drop 32 := by
  decide +kernel

theorem archive_vector : 2 :: (hashVector archiveBytes).toList = archived := by
  decide +kernel

theorem exchanged_vector : 2 :: (hashVector withReleaseKey).toList = exchanged := by
  decide +kernel

theorem typed_bytes (xs : Buf) :
    typed (keccak xs) = 2 :: (hashVector xs).toList := by
  unfold typed keccak
  have h : List.ofFn (hashVector xs).get = (hashVector xs).toList := by
    rw [← Vector.toList_ofFn]
    apply congrArg Vector.toList
    ext i h
    rw [Vector.getElem_ofFn]
    rfl
  exact congrArg (List.cons 2) h

theorem control_ids :
    typed (keccak archiveBytes) = archived ∧
    typed (keccak withReleaseKey) = exchanged ∧ exchanged ≠ archived := by
  exact ⟨(typed_bytes _).trans archive_vector, (typed_bytes _).trans exchanged_vector,
    by decide +kernel⟩

/-- Given the observed successful byte copy, the caller admits exactly one carrier. -/
theorem exact_carrier {wire : Buf}
    (copied : sysnat true true .joined wire = some archiveBytes) (x : Buf) :
    check .joined wire x = true ↔ x = archived := by
  rw [CoreResult.call_iff]
  constructor
  · rintro ⟨b,h,eq⟩
    have same := Option.some.inj (h.symm.trans copied)
    exact eq.trans ((congrArg (fun v => typed (keccak v)) same).trans control_ids.1)
  · intro h
    exact ⟨archiveBytes,copied,h.trans control_ids.1.symm⟩

theorem compare {wire : Buf}
    (copied : sysnat true true .joined wire = some archiveBytes) :
    check .joined wire archived = true ∧
    check .joined wire (typed (keccak withReleaseKey)) = false := by
  refine ⟨(exact_carrier copied _).mpr rfl,Bool.eq_false_iff.mpr ?_⟩
  intro hit
  exact control_ids.2.2 (control_ids.2.1.symm.trans ((exact_carrier copied _).mp hit))

theorem compare_file {wire : Buf} {f : ReleaseStream.Files} {d : ReleaseStream.Report}
    (read : ReleaseStream.check wire f = some d)
    (bank : f.registers = ReleaseBinding.ercRegisters) (counts : f.counts = archiveCounts) :
    f.carrier = archived ∧ check .joined wire exchanged = false ∧
    ReleaseStream.release wire f = none := by
  obtain ⟨copied,bytes,_⟩ := CoreResult.archive_call read bank counts
  refine ⟨bytes.trans control_ids.1,?_,?_⟩
  · rw [← control_ids.2.1]
    exact (compare copied).2
  · apply ReleaseBinding.other_bank
    rw [bank]
    exact ReleaseBinding.historical_mismatch

#print axioms payload_bytes
#print axioms archive_vector
#print axioms exchanged_vector
#print axioms typed_bytes
#print axioms control_ids
#print axioms exact_carrier
#print axioms compare
#print axioms compare_file

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreReceiptControl
