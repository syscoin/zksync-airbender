import NativeWorkWorkerRecords
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Observed ObservationWire.Sample
open Ledger.NativeAdaptiveOracle.Blocks.Concrete

structure Counts where
  live : Option Nat := none
  issues : Nat := 0
  events : Nat := 0
  digests : Nat := 0
  starts : Nat := 0
  suffixRev : List Observation := []

def advance (s : Counts) (base : Nat) (xs : List Observation) : Option Counts := do
  let mut h := s
  let mut i := base
  for obs in xs do
    if i ≥ 22329550 then return ← none
    if i ≥ 22329550-136 then h := {h with suffixRev := obs :: h.suffixRev}
    match obs with
    | .work (.probe _ _) =>
      if h.live.isSome then return ← none
      h := {h with live := some i, issues := h.issues+1}
    | .work (.complete ticket) =>
      if h.live != some ticket then return ← none
      h := {h with live := none}
    | .work _ => pure ()
    | .start j =>
      if j != h.starts then return ← none
      h := {h with starts := j+1}
    | .event j =>
      if j != h.events then return ← none
      h := {h with events := j+1}
    | .digest j _ =>
      if j+1 != h.events then return ← none
      h := {h with digests := h.digests+1}
    i := i+1
  return h

def countStream (p : System.FilePath) (nObs nIssues nStarts nEvents nDigests : Nat) : IO Counts := do
  let some (x,n) ← ObservationWire.foldFile (p/"observations.bin") 32749 {} advance
    | throw (IO.userError "Failed to decode observations or ordered tickets")
  unless x.live.isNone && n == nObs && x.issues == nIssues && x.starts == nStarts &&
      x.events == nEvents && x.digests == nDigests do throw (IO.userError "Wrong stream totals")
  IO.println s!"PASS {p} {n} observations, {x.issues} paired issues, {x.starts} starts, {x.events} events, {x.digests} digests"
  return x

def main (args : List String) : IO Unit := do
  let [s,c] := args | throw (IO.userError "expected two sample directories")
  let small : System.FilePath := s
  unless ← EventWire.runFiles small EventWire.Tests.rows EventWire.Tests.events do
    throw (IO.userError "small event stream")
  let st ← IO.FS.readBinFile (small/"starts.bin")
  let ev ← IO.FS.readBinFile (small/"events.bin")
  let obs ← IO.FS.readBinFile (small/"observations.bin")
  let check := fun a b c => checkFiles EventWire.decode (ArchiveReader.bytes a)
    (ArchiveReader.bytes b) (ArchiveReader.bytes c)
  unless check st ev obs do throw (IO.userError "worker files")
  for n in [1,3,7,20,31,128,32749] do
    unless ← streamed (small/"observations.bin") n do throw (IO.userError "chunk")
  if check (st.extract 0 (st.size-1)) ev obs || check st (ev.extract 0 (ev.size-1)) obs ||
      check st ev (obs.extract 0 (obs.size-1)) || check st ev (obs ++ obs) ||
      check st (ev ++ ev) obs || check (st ++ st) ev obs then throw (IO.userError "size control")
  IO.println "PASS small fixture, 3 complete files, 7 chunk sizes and 6 length controls"
  unless ← EventWire.runFiles c StartWire.Joined2.rows EventWire.Combined.events do
    throw (IO.userError "combined event stream")
  IO.println "PASS combined starts and events, all 124 starts and 316 events"
  let _ ← countStream small 466 228 2 5 3
  let large : System.FilePath := c
  let x ← countStream large 22329550 11164355 124 316 192
  let r ← IO.FS.readBinFile (large/"reader.bin")
  let s ← IO.FS.readBinFile (large/"suffix.bin")
  let data : SuffixProjection.Slice :=
    ⟨x.events,22329550,EventWire.Combined.terminal,x.suffixRev.reverse⟩
  unless (SuffixProjection.check data r s).isSome do throw (IO.userError "Terminal observation mismatch")
  IO.println "PASS 68 verifier calls matched the streamed terminal observations"
