import NativeWorkAppDenseUnpack

/-! Check the generated standalone GKR body against the verifier and the
recorded requests. Rebuild the first WHIR message from the exported
suffix evaluations and compare the fold with the production kernel. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseLookup
open App.DenseDispatch (Oracle concrete)
open App.DenseCharges (shortKey longKey)
open App.DenseDriver (Result Exposure)
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws


private def winner (r : Result) : IO (Nat × Words) := do
  let .report report :: .digest ds :: .join n :: _ := r.signals.reverse
    | throw (IO.userError "missing serial return")
  unless r.reason == .stopped && report.best == n && report.counts == [n+1] &&
    report.hits == [some n] && ds.length == 8 && r.reads.length == n+2 do
    throw (IO.userError "inconsistent worker report")
  return (n,ds)

def main (args : List String) : IO Unit := do
  let checkQueries := args.head? == some "--first-queries"
  let checkOutside := checkQueries || args.head? == some "--first-outside"
  let checkFold := checkOutside || args.head? == some "--first-fold"
  let [a,b,t,g] := (if checkFold then args.drop 1 else args) | throw (IO.userError "expected application, reduced products, component and generated prefix")
  let app : System.FilePath := a
  let generated : System.FilePath := g
  let dir : System.FilePath := t
  unless (← (generated/"complete").pathExists) && (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
    throw (IO.userError "missing completion")
  let owner ← readWords (app/"owner.le32") 1589
  let some v := App.decode owner
    | throw (IO.userError "owner")
  let st := NC4.Sparse.bytesOf (← readWords (app/"starts.le32") 13)
  let ev := NC4.Sparse.bytesOf (← readWords (app/"events.le32") 47)
  let some r := App.readRun st ev | throw (IO.userError "memory report")
  let e ← readWords (app/"challenges.le32") 42
  unless App.checkedDraw (App.seed v) r st ev e do throw (IO.userError "external challenges")
  let xs := ((← readWords b 2112).drop (192*6)).take 192
  let bodyWords ← readWords (generated/"gkr.le32") 9294
  let pre ← readWords (generated/"batch-input.le32") 8
  let ds ← readWords (generated/"batch-digest.le32") 8
  let gamma ← readWords (generated/"gamma.le32") 6
  let sent ← readWords (generated/"batched.le32") 9296
  let calls ← readWords (dir/"requests.le32") 5110
  let reads ← readWords (dir/"reads.le32") 2227
  let actions ← readWords (dir/"actions.le32") 18509
  unless App.Masks.TopOK v.tops && (header v e).length == 178 do throw (IO.userError "header")
  let entry := App.DenseGates.lookupRead v e 0 0
  let verify := fun (t : Words) => App.DenseWhir.front v e xs t (calls.take 4788)
    (reads.take (entry.length+517)) (actions.take 16944)
  let some u := verify bodyWords | throw (IO.userError "verifier rejected generated body")
  let s := u.layer
  unless u.rest.pos == 9294 && u.rest.prior == 50 && u.rest.tape.isEmpty &&
    u.rest.calls.isEmpty && u.rest.actions.isEmpty && u.rest.reads.isEmpty &&
    s.point.length == 24 && s.claims.length == 34 && List.ofFn s.seed == pre do
    throw (IO.userError "unexpected terminal state")
  let r := fromHeader v e bodyWords concrete
  let .launched _ g job := r.value | throw (IO.userError "no batch")
  let (n,digest) ← winner job
  unless digest == ds && pre == List.ofFn g.result.seed && r.log.length == n+29 &&
      gamma == Ext.toList (App.DenseWhir.field ds) &&
      sent == bodyWords ++ [App.DenseDispatch.low n,App.DenseDispatch.high n] do
    throw (IO.userError "batch derivation")
  let gate := fun n => App.DenseWhir.begin? v e 0 0
    {u with rest := {u.rest with tape := sent.drop 9294, reads := (reads.drop (entry.length+517)).take n}}
  if (gate 30).isSome then throw (IO.userError "short batch read accepted")
  let some w := gate 31
    | throw (IO.userError "batch gate")
  unless w.s.c.reads.isEmpty && w.s.c.tape.isEmpty && w.s.c.pos == 9296 &&
    List.ofFn w.s.seed == digest && Ext.equal w.claim (Ext.dot (s.claims.take 32) (Whir.powers (Ext.get gamma 0) 32)) do
    throw (IO.userError "batch value")
  IO.println s!"PASS generated GKR body, {n+1} batch probes and 32 physical claims"
  let saved ← readWords (dir/"proof.le32") 141692
  unless saved.take 9296 == sent do throw (IO.userError "capture differs")
  for i in [7290,7866,7890,8466,8514,9090,9282,9288,9293] do
    if (verify (bodyWords.set i ((bodyWords[i]?.getD 0) ^^^ 1))).isSome then
      throw (IO.userError s!"accepted altered transcript at {i}")
  IO.println "PASS nine altered packets rejected under the fixed recorded requests and actions"

  unless checkFold do return
  let full ← readWords (generated/"folded.le32") 9316
  let point ← readWords (generated/"fold-point.le32") 144
  let input ← readWords (generated/"fold-input.le32") 36
  let output ← readWords (generated/"fold-output.le32") 18
  let mid ← readWords (generated/"fold-seed.le32") 8
  let digest2 ← readWords (generated/"fold-digest.le32") 8
  let z :: zs := w.z | throw (IO.userError "empty point")
  let h := App.DenseParabola.coeff (Ext.get input 0) (Ext.get input 1) z w.scale
  let msg := App.DenseParabola.packet h
  unless full.take 9296 == sent && point == App.DensePackets.pack w.z &&
      zs.length == 23 && w.entries.isEmpty && Ext.equal w.scale Ext.one &&
      Ext.equal (Ext.get input 2) w.claim && (full.drop 9296).take 18 == msg do
    throw (IO.userError "fold input, point or evaluated endpoints")
  let seed := Blake.hashes.chain w.s.seed msg
  unless List.ofFn seed == mid do throw (IO.userError "fold seed")
  let work := App.DenseJournal.search ⟨seed,7⟩ concrete
  let (k,dd) ← winner work.value
  let lo := App.DenseDispatch.low k
  let hi := App.DenseDispatch.high k
  unless full == sent ++ msg ++ [lo,hi] && dd == digest2 && work.log.length == k+2 do
    throw (IO.userError "fold work")
  let words := full.drop 9296
  let req := (calls.drop 4788).take 14
  let rd := (reads.drop (entry.length+548)).take 31
  let act := (actions.drop 16944).take 29
  let run := fun xs cs rs acts => App.DenseWhir.foldOne 7
    ({w with s := {w.s with c := {w.s.c with tape := xs,calls := cs,reads := rs,actions := acts}}},[])
  let some (next,[alpha]) := run words req rd act | throw (IO.userError "fold verifier")
  let cp := next.s.c
  unless cp.pos == 9316 && cp.prior == 54 && cp.reads.isEmpty && cp.tape.isEmpty &&
      cp.calls.isEmpty && cp.actions.isEmpty && next.z.length == 23 &&
      List.ofFn next.s.seed == dd && Ext.equal alpha (Ext.get output 0) &&
      Ext.equal next.claim (Ext.get output 1) && Ext.equal next.claim (Ext.mul next.scale (Ext.get output 2)) do
    throw (IO.userError "fold result")
  let half := Whir.half
  unless Ext.equal (Ext.add half half) Ext.one do throw (IO.userError "midpoint encoding")
  for (j,x) in [(3,Ext.zero),(4,Ext.one),(5,half)] do
    unless Ext.equal (Ext.horner (Ext.group 3 msg) x) (Ext.get input j) do
      throw (IO.userError s!"three-point CPU check {j}")
  IO.println s!"PASS 9316 words, {k+1} fold probes, 23 coordinates remain, CPU values at zero, one and half"
  for i in [0,6,12,17,18,19] do
    if (run (words.set i ((words[i]?.getD 0) ^^^ 1)) req rd act).isSome then
      throw (IO.userError "altered fold words")
  if (run words (req.take 13) rd act).isSome || (run words req (rd.take 30) act).isSome ||
      (run words req rd (act.take 28)).isSome || (run (words.take 19) req rd act).isSome then
    throw (IO.userError "truncated fold stream")
  IO.println "PASS six fold word changes and four truncated streams rejected under fixed records"
  unless saved.take 9316 == full do throw (IO.userError "captured fold differs")
  unless checkOutside do return
  let sentMore ← readWords (generated/"outside.le32") 9452
  unless sentMore.take 9316 == full do throw (IO.userError "outside prefix")
  let tail := sentMore.drop 9316
  let rs := (reads.drop (entry.length+579)).take 31
  let acts := (actions.drop 16973).take 156
  let inspect := fun tape rs acts => App.DenseBoundary.read
    {next.s with c := {cp with tape,reads := rs,actions := acts}}
  let some (cap,outside,values,u) := inspect tail rs acts | throw (IO.userError "outside reader")
  let nonceSeed ← readWords (generated/"cap-seed.le32") 8
  let winnerDigest ← readWords (generated/"outside-digest.le32") 8
  let sample ← readWords (generated/"outside-point.le32") 6
  let finalSeed ← readWords (generated/"outside-seed.le32") 8
  let spec := App.DenseOutside.work next.s.seed cap
  let r3 := App.DenseJournal.search spec concrete
  let (i3,d3) ← winner r3.value
  let some (i4,d4) := App.DenseHarvest.answer r3.value | throw (IO.userError "no worker return")
  unless i4 == i3 && List.ofFn d4 == d3 && spec.bits == 11 &&
      cap.length == 128 && List.ofFn spec.seed == nonceSeed &&
      d3 == winnerDigest && outside == winnerDigest &&
      Ext.toList (App.DenseWhir.field outside) == sample &&
      values.length == 6 && List.ofFn u.seed == finalSeed &&
      tail == cap ++ [App.DenseDispatch.low i3, App.DenseDispatch.high i3] ++ values &&
      u.c.pos == 9452 && u.c.prior == 56 && u.c.tape.isEmpty && u.c.reads.isEmpty &&
      u.c.actions.isEmpty && u.c.calls.isEmpty && r3.log.length == i3+2 do
    throw (IO.userError "outside output or record mismatch")
  unless sentMore == saved.take 9452 do throw (IO.userError "captured outside differs")
  IO.println s!"PASS 9452 words, 16 digests and {i3+1} outside probes, read cursor 56"
  for i in [0,7,8,127,128,129,130,135] do
    if (inspect (tail.set i ((tail[i]?.getD 0) ^^^ 1)) rs acts).isSome then
      throw (IO.userError s!"altered cap, nonce or evaluation at {i}")
  if (inspect (tail.take 135) rs acts).isSome || (inspect tail (rs.take 30) acts).isSome ||
      (inspect tail rs (acts.take 155)).isSome then throw (IO.userError "short outside record")
  let sentinel : Words := [123,456]
  let some (_,_,_,last) := inspect (tail ++ sentinel) (rs ++ sentinel) (acts ++ sentinel)
    | throw (IO.userError "suffix")
  unless last.c.tape == sentinel && last.c.reads == sentinel && last.c.actions == sentinel do
    throw (IO.userError "changed suffix")
  IO.println "PASS eight outside mutations, three short streams and three preserved suffixes"

  unless checkQueries do return
  let query ← readWords (generated/"query.le32") 9454
  unless query.take 9452 == sentMore do throw (IO.userError "query prefix")
  let suffix := query.drop 9452
  let qrs := (reads.drop (entry.length+610)).take 372
  let qact := (actions.drop 17129).take 19
  let accept := fun tape rd act => App.DenseUnpack.read
    {u with c := {u.c with tape,reads := rd,actions := act}}
  let some (raw,delta,afterQuery) := accept suffix qrs qact
    | throw (IO.userError "query records")
  let packetRaw ← readWords (generated/"query-raw.le32") 248
  let idx ← readWords (generated/"query-indices.le32") 328
  let order ← readWords (generated/"query-order.le32") 984
  let fresh ← readWords (generated/"query-fresh.le32") 8
  let correction ← readWords (generated/"query-delta.le32") 6
  let [lo,hi] := suffix | throw (IO.userError "query nonce")
  let n := Statement.packedNonce lo hi
  let d := Statement.workSeed u.seed lo hi
  let packet := (App.DenseSqueeze.expand n d concrete).value
  let framed := App.DenseUnpack.prepare u d packet
  let cells := packet.order.flatMap fun x =>
    [BitVec.ofNat 32 x.tree,BitVec.ofNat 32 x.index,BitVec.ofNat 32 x.input]
  let bits := (List.range 328).map fun j => BitVec.ofNat 32
    (App.DensePacking.collect (App.DensePacking.source raw) (j*24) 24)
  unless saved.take 9454 == query && packetRaw == raw && raw == packet.raw &&
      packet.words == suffix && framed.c.tape == suffix && framed.c.reads == qrs &&
      framed.c.actions == qact && Ext.toList delta == correction &&
      List.ofFn afterQuery.seed == fresh && List.ofFn packet.fresh == fresh &&
      order == cells && idx == bits && (App.DenseSqueeze.expand n d concrete).log.length == 31 &&
      afterQuery.c.pos == 9454 && afterQuery.c.prior == 89 && afterQuery.c.calls.isEmpty &&
      afterQuery.c.actions.isEmpty && afterQuery.c.reads.isEmpty && afterQuery.c.tape.isEmpty do
    throw (IO.userError "query draw, order or verifier cursor")
  IO.println s!"PASS 9454 words, query {n}, 328 indices, 31 blocks, fresh challenge and prior 89"
  for i in [0,1] do
    if (accept (suffix.set i ((suffix[i]?.getD 0) ^^^ 1)) qrs qact).isSome then
      throw (IO.userError s!"changed query nonce at {i}")
  for i in [0,1,9,11,12,19,20,21,22,23,33,34,349,350,351,359,360,361,362,363,364,371] do
    if (accept suffix (qrs.set i ((qrs[i]?.getD 0) ^^^ 1)) qact).isSome then
      throw (IO.userError s!"changed query read at {i}")
  for i in [0,1,2,3,10,11,18] do
    if (accept suffix qrs (qact.set i ((qact[i]?.getD 0) ^^^ 1))).isSome then
      throw (IO.userError s!"changed advance at {i}")
  if (accept (suffix.take 1) qrs qact).isSome || (accept suffix (qrs.take 360) qact).isSome ||
      (accept suffix (qrs.take 371) qact).isSome || (accept suffix qrs (qact.take 18)).isSome then
    throw (IO.userError "truncated query")
  let some (_,_,lastQuery) := accept (suffix ++ sentinel) (qrs ++ sentinel) (qact ++ sentinel)
    | throw (IO.userError "missing query suffix")
  unless lastQuery.c.tape == sentinel && lastQuery.c.reads == sentinel &&
      lastQuery.c.actions == sentinel do throw (IO.userError "changed query suffix")
  IO.println "PASS 31 query mutations, four truncations and three preserved suffixes"
