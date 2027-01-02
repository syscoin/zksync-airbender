import NativeWorkConsecutive
import NativeWorkAppRecommit
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open CommitmentBook CommitmentBook.Deliveries ChunkEvidence
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sidecar (Word Words)
open NC4.Sparse (wordsOf)
open RetainedEpilogue.Unified

/-! CPU test fixtures only. The modes use an independent, small
callback construction or the full recorded BLAKE2 delegation stream.
These captures have no release proof. -/

def readWords (path : String) (size : Nat) : IO Words := do
  let b ← IO.FS.readBinFile path
  unless b.size == 4*size do throw (IO.userError "unexpected file size")
  let some ws := wordsOf (ArchiveReader.bytes b) | throw (IO.userError "LE32")
  return ws

def boundedPackets (u : Bool) (occ : Nat) : List Packet :=
  let p : Plan := ⟨⟨0x55667788,0x11223344⟩,0,word occ,u,1⟩
  let cap := (order u).flatMap fun i =>
    (List.range (span u)).map fun j => word ((if u then 0 else 4096)+i*1024+j)
  let blank : ByteArray := ⟨Array.replicate p.bytes 0⟩
  [p.cell 17 0 blank,p.last 17 cap]

def boundedRun (path owner : String) : IO Unit := do
  let ws ← readWords path (4*144)
  let xs := (List.range 4).map (fun i => (ws.drop (144*i)).take 144)
  let packets := [boundedPackets true 3,boundedPackets false 2,
    boundedPackets true 1,boundedPackets false 0].flatten
  let some s := checked 2 4 packets xs | throw (IO.userError "delivery refused")
  unless !s.standard && s.jobs.map (fun d => d.owner) == [0,0,1,1] do
    throw (IO.userError "wrong owner or production eligibility")
  let snap := (← readWords owner 400).take 390
  for i in [:2] do
    let some x := Producer.decode i ⟨0x55667788,0x11223344⟩ ⟨7,0⟩ snap
      | throw (IO.userError "snapshot")
    unless Producer.link s x do throw (IO.userError "producer and delivered cosets differ")
  for j in [:144] do
    let some v := ws[j]? | throw (IO.userError "index")
    let other := xs.set 0 ((ws.take 144).set j (v ^^^ 1))
    if (checked 2 4 packets other).isSome then
      throw (IO.userError s!"unexpected acceptance of changed field {j}")
  for bad in [xs.reverse,xs.drop 1,xs ++ xs] do
    if (checked 2 4 packets bad).isSome then throw (IO.userError "wrong request inventory")
  for bad in [packets.reverse,packets.drop 1,packets ++ packets] do
    if (checked 2 4 bad xs).isSome then throw (IO.userError "wrong packet inventory")
  IO.println "PASS two repeated owners, four deliveries, reverse callback order, natural cap join and bounded eligibility"

open DelegationCells.Consecutive

def checkRounds (packets : List Packet) (ws : Words) : IO Unit := do
  let some a := readSegment packets ws 0 10 5 | throw (IO.userError "round sequence refused")
  unless a.used == 10 do throw (IO.userError "expected exactly ten active rows")
  for (start,len,time) in [(0,0,5),(0,10,9),(1,10,9),(0,11,5)] do
    if segment a start len time then throw (IO.userError "wrong interval accepted")
  for i in [:10] do
    let m := a.row false i
    unless MemoryCells.std (MemoryCells.load m 219) == 8 * 2^i &&
        MemoryCells.std (MemoryCells.load m 221) == (if i == 9 then 0 else 16 * 2^i) do
      throw (IO.userError s!"control register at round {i}")
    if i > 0 then
      let prev := a.row false (i-1)
      for j in [:43] do
        let col := (DelegationCells.query j).prior
        let some v := m[col]? | throw (IO.userError "missing time column")
        if carries prev (m.setIfInBounds col (v ^^^ 1)) then
          throw (IO.userError s!"changed read timestamp accepted at {i}, {j}")
  IO.println "PASS ten invocations, control updates, 387 read-after-write links, 387 altered timestamps and four interval controls"
  (← IO.getStdout).flush

def alter (xs : Words) (i : Nat) : Words := xs.set i ((xs[i]?.getD 0) ^^^ 1)

def checkApp (dir : String) (ps : List Packet) (row : Words) : IO App.View := do
  unless ← System.FilePath.pathExists (dir ++ "/complete") do
    throw (IO.userError "incomplete capture")
  let owner ← readWords (dir ++ "/owner.le32") 1589
  let out ← readWords (dir ++ "/challenges.le32") 42
  let starts ← readWords (dir ++ "/starts.le32") 13
  let events ← readWords (dir ++ "/events.le32") 47
  let check := fun snapshot st ev draws => App.verify ps row snapshot
    (NC4.Sparse.bytesOf st) (NC4.Sparse.bytesOf ev) draws
  let some (v,r) := check owner starts events out
    | throw (IO.userError "application commitment or draw rejected")
  unless (App.message v).length == 1712 do throw (IO.userError "wrong preimage length")
  IO.println "PASS 1589 owner words, 33 register/PC triples, 11 caps, 1712 transcript words, two work checks and 42 coefficients"
  IO.println s!"PASS {r.lengths.sum} reported candidate evaluations"
  (← IO.getStdout).flush
  for i in [:1589] do
    if App.decode (alter owner i) == some v then
      throw (IO.userError s!"unchanged owner at {i}")
  for i in [0,5,9,10,11,105,106,107,109,111,122,252,256,389,522,655,788,921,
      1051,1055,1072,1194,1327,1460,1588] do
    if (check (alter owner i) starts events out).isSome then
      throw (IO.userError s!"changed owner accepted at {i}")
  let seed := App.seed v
  let challenge := fun st ev draws => App.checkedDraw seed r
    (NC4.Sparse.bytesOf st) (NC4.Sparse.bytesOf ev) draws
  for i in [:42] do
    if challenge starts events (alter out i) then throw (IO.userError "altered draw")
  for i in [:13] do
    if challenge (alter starts i) events out then throw (IO.userError "altered start")
  for i in [:47] do
    if challenge starts (alter events i) out then throw (IO.userError "altered event for fixed report")
  if (App.decode (owner.drop 1)).isSome || (App.decode (owner ++ [0])).isSome ||
      (Producer.decode 0 App.batch ⟨0,0⟩ owner).isSome then
    throw (IO.userError "wrong size or execution family accepted")
  IO.println "PASS 1589 one-word edits detected by decoder or changed view, 25 end-to-end edits rejected"
  IO.println "PASS fixed report rejected 13 start, 47 event and 42 challenge edits"
  (← IO.getStdout).flush
  return v

def checkCap (path : String) (ps : List Packet) (v : App.View) : IO Piece := do
  let flat ← readWords path 128
  let some p := App.Recommit.read ps flat v | throw (IO.userError "recomputed cap mismatch")
  unless List.ofFn (App.Recommit.rebuilt v flat) == List.ofFn (App.seed v) do throw (IO.userError "different launch seed")
  for i in [:128] do
    if (App.Recommit.read ps (alter flat i) v).isSome then
      throw (IO.userError s!"changed cap accepted at {i}")
  if (App.Recommit.read ps (flat.take 127) v).isSome ||
      (App.Recommit.read ps (flat ++ [0]) v).isSome ||
      (App.Recommit.read ps.reverse flat v).isSome then
    throw (IO.userError "wrong cap size or reversed packets accepted")
  IO.println "PASS recomputed tree cap, eight owner cosets, 128 cap edits and three framing controls"
  return p

def fullRun (dir : String) (expected : Nat) (recomputed : Option String := none) : IO Unit := do
  let ws ← readWords (dir ++ "/delivery.le32") 144
  let file ← IO.FS.Handle.mk (dir ++ "/packets.le32") .read
  let mut ps : Array Packet := #[]
  for i in [:257] do
    let head ← file.read 40
    let n : Nat := if i == 256 then 512 else 4*225*4096
    let body ← file.read n.toUSize
    unless head.size == 40 && body.size == n do throw (IO.userError "truncated callback")
    ps := ps.push ⟨ChunkEvidence.raw head,body⟩
  unless (← file.read 1).size == 0 do throw (IO.userError "trailing data")
  let packets := ps.toList
  let some s := checked 1 1 packets [ws] | throw (IO.userError "full delivery refused")
  unless s.standard do throw (IO.userError "unexpected geometry")
  let [d] := s.jobs | throw (IO.userError "unexpected count")
  unless !d.plan.unified && d.owner == 0 && d.plan.rows == 2^20 do
    throw (IO.userError "unexpected delivery")
  let some part := d.plan.read (project d.id packets) | throw (IO.userError "tape decode")
  unless part.tape.used == expected do throw (IO.userError "wrong active row count")
  IO.println s!"PASS {expected} active rows in the delivery"
  if expected == 10 then checkRounds packets ws
  let part ← match recomputed with
    | some path => do checkCap path packets (← checkApp dir packets ws)
    | none => do
      if expected == 4090 then discard <| checkApp dir packets ws
      pure part
  let start ← IO.monoMsNow
  for k in [:part.tape.chunks.size] do
    unless DelegationCells.scan false part.tape.used k (part.tape.chunk k) do
      throw (IO.userError s!"delegation cell mismatch in chunk {k}")
    if k == 0 || k % 64 == 63 then
      IO.println s!"PASS {k+1} chunks with semantic row checks in {(← IO.monoMsNow)-start}ms"
      (← IO.getStdout).flush
  for j in [:144] do
    let some v := ws[j]? | throw (IO.userError "index")
    if (checked 1 1 packets [ws.set j (v ^^^ 1)]).isSome then
      throw (IO.userError s!"unexpected acceptance at {j}")
  if (checked 1 1 (packets.drop 1) [ws]).isSome || (checked 1 1 packets.reverse [ws]).isSome then
    throw (IO.userError "missing or reordered callbacks")
  IO.println "PASS 256 cells packets and cap, 1048576 rows, 225 columns, 43 RAM accesses, 8 cosets and 16 digests"
  IO.println "PASS 144 single-word changes, missing or reversed packets, given one owner and one issued callback stream"

def main (args : List String) : IO Unit := do
  match args with
  | ["--active",dir] => fullRun dir 10
  | ["--empty",dir] => fullRun dir 0
  | ["--app",dir] => fullRun dir 4090
  | ["--recommit",dir,path] => fullRun dir 4090 (some path)
  | [path,owner] => boundedRun path owner
  | _ => throw (IO.userError "expected deliveries and owner files or --empty/--active/--app and a directory, or --recommit DIR CAP")
