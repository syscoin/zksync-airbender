import NativeWorkCoreConnect
import NativeWorkCoreReceiptControl

/-! Compare local decisions with the extracted Core functions in check_core_presence.cpp.
The input is the historical NC4 file. No release identity is substituted. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open CoreOmission

private def b (x : Bool) : Nat := if x then 1 else 0

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected one historical wire file"
  let wire := (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec
  let digest := readId CoreReceiptControl.archived.tail
  for salt in [0, 0x10005] do
    for bits in [:8] do
      for done in [false,true] do
        for mode in [:3] do
          let status := salt + bits * 8192
          let result := checkMissing (statusBits status) done (mode == 2)
          for initial in [false,true] do
            let pending := decide (result ≠ some Admission.priorCheck)
            IO.println s!"missing {status} {b done} {mode} {b initial} {b result.isSome} {b pending}"
  let full : Payload := ⟨.native, ⟨0, digest, some wire, .joined⟩⟩
  let cases : Array Payload := #[
    ⟨.native, ⟨0, digest, none, .joined⟩⟩,
    ⟨.native, ⟨0, digest, some [], .joined⟩⟩,
    full,
    ⟨.native, ⟨0, digest, some [0], .joined⟩⟩]
  let context : Runtime := ⟨⟨false,0,none,false⟩,none,fun _ => digest⟩
  -- On native rows queued does not inspect the clock. Share the expensive
  -- archive replay across observations at different median times.
  let checks := cases.map (queued context)
  unless checks[2]? == some true && checks[3]? == some false do
    throw <| IO.userError "unexpected native replay"
  for age in [7199,7200,7201,28801] do
    for disk in [false,true] do
      let ref := if disk then none else some 50000
      let r := {context with ctx := ⟨false,50000 - (age : Int),ref,false⟩}
      for p in cases, kind in [:cases.size] do
        let passed := (screens r [p]).isNone && checks[kind]!
        IO.println s!"presence {age} {b disk} {kind} {b passed}"
