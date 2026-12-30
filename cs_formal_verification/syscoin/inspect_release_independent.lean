import NativeWorkReleaseIndependent
import NativeWorkSubmissionBinding
import NativeWorkSampleCrosscheck

/-!
Read-only server regression. Pass app.bin, app.text, fields/, and
optionally a separate LE32 copy of the pre-dispatch input. Without that
fourth path this is a consistency test using the sample tape twice.
The scope, request number and opaque configuration tag are test labels.
No settlement data or successful NC4 delivery is constructed here.
-/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open V33.Guest (Buf regs key)
open ReleaseIndependent

private def readBuf (p : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile p).data.toList.map UInt8.toBitVec

private def runSample (bin text dir prior : System.FilePath) : IO Unit := do
  let image ← IO.FS.readBinFile bin
  let code ← IO.FS.readBinFile text
  let original ← readBuf prior
  let some nd := ReleaseStream.le32 original | throw (IO.userError "Original LE32 input")
  unless nd.length == 3886 && NC4.Sparse.bytesOf nd == original do
    throw (IO.userError "Original tape size or encoding")
  let cfg : FixedExecution.Config Nat := ⟨true,true,true,true,17⟩
  let app : FixedExecution.App Nat := ⟨7,cfg,41,⟨image,code⟩,nd⟩
  let limit := 677131
  let batch := SampleCrosscheck.batch
  let data ← SampleCrosscheck.load dir
  unless (V33.Guest.hashVector data.tape).toList == List.ofFn SampleCrosscheck.tapeHash do
    throw (IO.userError "Unexpected sample tape digest")
  let q : GuestPublication.Command Nat :=
    ⟨7,cfg,41,⟨← IO.FS.readBinFile bin,← IO.FS.readBinFile text⟩,limit,data⟩
  let rejected := { q with config := { cfg with plain := false } }
  let rows := prepare [rejected,q]
  let previous := { rejected with scope := 8 }
  unless SubmissionBinding.index [previous,q] 7 == some 1 &&
      (SubmissionBinding.index [rejected,q] 7).isNone &&
      (SubmissionBinding.index [q,q] 7).isNone &&
      (SubmissionBinding.index [previous] 7).isNone do
    throw (IO.userError "Original scope membership or a duplicate assignment")
  IO.println "PASS original position, rejected duplicate, repeated command and absent scope"
  unless rows.length == 2 && (cache rows).length == 1 &&
      (atSlot rows none).isNone && (atSlot rows (some 0)).isNone &&
      (atSlot rows (some 2)).isNone do
    throw (IO.userError "Original command slot handling")
  let some e := atSlot rows (some 1) | throw (IO.userError "Missing successful command")
  unless e.run.cycles == limit && e.run.guest.tape.length == 3886 &&
      assigned app limit batch e do
    throw (IO.userError "Original App, independent batch or replay cycles")
  IO.println s!"PASS registered guest, {nd.length} words, {e.run.cycles} cycles, slot 1 of 2"
  let changed := nd.set 3885 ((nd[3885]?).getD 0 + 1)
  let mutations : List (FixedExecution.App Nat) :=
    [{app with scope := 8}, {app with id := 42},
     {app with config := { cfg with rest := 18 }},
     {app with config := { cfg with cpu := false }},
     {app with config := { cfg with unified := false }},
     {app with config := { cfg with ethproofs := false }},
     {app with config := { cfg with plain := false }},
     {app with loaded := ⟨image.push 0,code⟩},
     {app with loaded := ⟨image,code.push 0⟩}, {app with nd := changed}]
  if mutations.any (fun a => assigned a limit batch e) ||
      assigned app (limit + 1) batch e ||
      assigned app limit {batch with countL2 := batch.countL2 + 1} e then
    throw (IO.userError "Changed assignment passed")
  IO.println "PASS rejected profile kept its position and 12 changed assignments failed"

  -- Known-answer layout tests. These values are never used to populate
  -- a successful CPU observation, a Bound, a database or a sender.
  let id := regs key
  let claim := regs SampleCrosscheck.statement
  let pair : BudgetProjection.Result := some (id,claim)
  let swapped : BudgetProjection.Result := some (claim,id)
  let last : NativeChain.Digest := fun i => if i.val = 7 then claim i + 1 else claim i
  let first : NativeChain.Digest := fun i => if i.val = 0 then id i + 1 else id i
  let bytes := SampleCrosscheck.terminalBytes
  let layout : Readback := ⟨true,bytes,none⟩
  unless reference e == bytes && !(disagrees e pair) && !(disagrees e none) &&
      disagrees e swapped && disagrees e (some (id,last)) &&
      disagrees e (some (first,claim)) do
    throw (IO.userError "Wrong identity, claim or bank order")
  unless flagOK layout pair && !(flagOK layout none) &&
      !(flagOK {layout with returned := false} pair) &&
      flagOK {layout with returned := false} none &&
      !(flagOK {layout with registers := bytes.take 63} pair) &&
      !(flagOK {layout with registers := bytes ++ [0]} pair) &&
      !(flagOK {layout with registers := NC4.Sparse.bytesOf SampleCrosscheck.cli} pair) do
    throw (IO.userError "Flag, exact length or guest upper bank")
  let fallback : Ledger.NativeAdaptiveOracle.Adapter.Reader := fun _ => 0
  unless wireOK 64 fallback none none && !(wireOK 64 fallback none pair) &&
      wireOK 64 fallback (some []) none && !(wireOK 64 fallback (some []) pair) do
    throw (IO.userError "Absent or empty submission")
  let absent : Readback := ⟨false,bytes,none⟩
  let empty : Readback := ⟨false,bytes,some []⟩
  let short : Readback := ⟨true,bytes.take 63,some []⟩
  let long : Readback := ⟨true,bytes ++ [0],some []⟩
  unless (SubmissionBinding.resolve absent).isSome &&
      (SubmissionBinding.resolve empty).isSome &&
      (SubmissionBinding.resolve layout).isNone &&
      (SubmissionBinding.resolve short).isNone && (SubmissionBinding.resolve long).isNone do
    throw (IO.userError "Negative return or inconsistent register record")
  for sample in [absent,empty,short,long,layout,{layout with sent := some []}] do
    unless SubmissionBinding.matchesRead sample == SubmissionBinding.reference 64 fallback sample do
      throw (IO.userError "Native reader and release reference differ")
  IO.println "PASS absent and empty submissions, return flags and inconsistent positive records"
  IO.println "PASS layout, flag, malformed dump and empty-wire controls. No release return supplied."

def main (args : List String) : IO Unit := do
  match args with
  | [bin,text,dir] =>
    let d : System.FilePath := dir
    IO.println "Using the public tape for both reads. No separate prior capture."
    runSample bin text d (d / "words.le32")
  | [bin,text,dir,prior] => runSample bin text dir prior
  | _ => throw (IO.userError "Expected app.bin app.text fields/ [original.le32]")
