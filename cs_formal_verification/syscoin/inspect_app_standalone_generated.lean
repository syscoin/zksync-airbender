import NativeWorkAppDenseAbscissa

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
  let checkStorage := args.head? == some "--base-storage"
  let checkBase := checkStorage || args.head? == some "--base-openings"
  let checkQueries := checkBase || args.head? == some "--first-queries"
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
  unless checkBase do return
  let complete ← readWords (generated/"base.le32") 68798
  let branches ← readWords (generated/"base-paths.le32") (328*224)
  let counts ← readWords (generated/"base-counts.le32") 328
  let split := fun (ws : Words) =>
    let nodes := (List.range 20).map fun j => (ws.drop (64+8*j)).take 8
    App.DenseLeaf.Branch.mk (ws.take 64) nodes
  let mut bufBranches : Array App.DenseLeaf.Branch := #[]
  let mut rest := branches
  for _ in [:328] do
    bufBranches := bufBranches.push (split (rest.take 224))
    rest := rest.drop 224
  let bs := bufBranches.toList
  unless rest.isEmpty && next.cap == (complete.drop 8).take 128 &&
      App.DenseSupply.check next.cap packet.order bs do throw (IO.userError "full paths")
  let some payload := App.DenseShipment.assemble next.cap packet.order bs {}
    | throw (IO.userError "pruned path assembly")
  unless App.DensePruning.emit packet.order bs [] == some payload &&
      payload.length == 59344 && query ++ payload == complete &&
      saved.take 68798 == complete && (counts.map BitVec.toNat).sum == 4794 do
    throw (IO.userError "shipped branch stream")
  let constructed := App.DenseLanding.before next.s cap i3 (Ext.get values 0) packet d payload
  unless constructed.c.tape == complete.drop 9316 && constructed.c.reads == rs ++ qrs &&
      constructed.c.actions == acts ++ qact && constructed.c.calls.isEmpty &&
      constructed.c.pos == 9316 && constructed.c.prior == 54 do
    throw (IO.userError "constructed first update")
  let some direct := App.DenseWhir.update App.DenseBoundary.base {next with s := constructed} [alpha]
    | throw (IO.userError "generated first update")
  unless direct.s.c.tape.isEmpty && direct.s.c.reads.isEmpty && direct.s.c.actions.isEmpty &&
      direct.s.c.calls.isEmpty && direct.s.c.pos == 68798 && direct.s.c.prior == 89 &&
      (calls.drop 4802).take 14 == App.DenseWhir.record direct.s.c.pos direct.claim do
    throw (IO.userError "generated update cursor or claim")
  IO.println "PASS independently framed first update with both work records and next verifier request"
  let fromGate := fun tape => App.DenseWhir.update App.DenseBoundary.base
    {next with s := {next.s with c := {cp with
      tape := tail ++ suffix ++ tape, reads := rs ++ qrs, actions := acts ++ qact}}} [alpha]
  let some round := fromGate (payload ++ sentinel) | throw (IO.userError "complete base update")
  let cursor := round.s.c
  unless cursor.pos == 68798 && cursor.prior == 89 && cursor.tape == sentinel &&
      cursor.actions.isEmpty && cursor.reads.isEmpty && cursor.calls.isEmpty &&
      round.entries.length == 329 && round.cap == cap &&
      List.ofFn round.s.seed == fresh &&
      (calls.drop 4802).take 14 == App.DenseWhir.record cursor.pos round.claim do
    throw (IO.userError "next claim or cursor mismatch")
  IO.println "PASS 328 complete paths, 4794 shipped siblings, 68798 words, 329 terms and next recorded claim"
  let b0::b1::bsTail := bs | throw (IO.userError "empty paths")
  let q0::qs := packet.order | throw (IO.userError "empty draw")
  let change := fun (xs : Words) (i : Nat) => xs.set i ((xs[i]?.getD 0) ^^^ 1)
  for i in [0,1,31,32,62,63,64,71,72,223] do
    let b := split (change (branches.take 224) i)
    if App.DenseSupply.valid next.cap q0 b then throw (IO.userError s!"altered branch at {i}")
  let some twice := App.DenseShipment.assemble next.cap (q0::q0::qs) (b0::bs) {}
    | throw (IO.userError "duplicate leaf")
  unless twice == b0.data ++ payload do throw (IO.userError "duplicate consumed another path")
  let firstCount := (counts.headD 0).toNat
  unless firstCount < 20 do throw (IO.userError "missing deferred branch control")
  let edited := split (change (branches.take 224) (64+8*firstCount))
  unless !App.DenseSupply.valid next.cap q0 edited &&
      App.DensePruning.emit packet.order (edited::b1::bsTail) [] == some payload &&
      App.DensePruning.emit (q0::q0::qs) (b0::bs) [] == some twice do
    throw (IO.userError "omitted sibling or duplicate emission")
  IO.println "PASS omitted sibling change rejected by full-path check with identical shipped stream"
  let bad := {b0 with data := change b0.data 0}
  if (App.DenseShipment.assemble next.cap (q0::q0::qs) (bad::bs) {}).isSome ||
      (App.DenseShipment.assemble next.cap packet.order (b1::b0::bsTail) {}).isSome ||
      (App.DenseShipment.assemble next.cap packet.order (b1::bsTail) {}).isSome ||
      (fromGate (change payload 0)).isSome || (fromGate (change payload 64)).isSome ||
      (fromGate (payload.take 59343)).isSome then throw (IO.userError "altered base stream")
  IO.println "PASS ten path mutations, valid and inconsistent duplicates, order, missing branch and three wire edits"
  unless checkStorage do return
  let offsets ← readWords (generated/"base-offsets.le32") (328*64)
  let offsets := offsets.toArray
  let mut pending := []
  let mut total := 0
  let mut items := packet.order
  for (b,c) in bs.zip counts do
    let q::more := items | throw (IO.userError "missing position")
    let row := (offsets.extract (64*q.input) (64*q.input+64)).toList
    let step := App.DenseHeightPlan.one q.tree (more.head?.map App.DenseWhir.Query.tree) pending
    unless row.length == 64 && App.DenseGather.pack row == b.data &&
        App.DenseGather.unpack b.data == row && step.1 == c.toNat do
      throw (IO.userError s!"row or sibling schedule at {q.input}")
    total := total + step.1
    pending := step.2
    items := more
  unless items.isEmpty && pending.isEmpty && total == 4794 &&
      App.DenseBaseReady.siblings packet == total && App.DenseBaseReady.size packet == payload.length &&
      App.DenseRevisit.touched packet == ⟨true,true⟩ &&
      App.DenseRevisit.visits (App.DenseRevisit.touched packet) == 33554416 do
    throw (IO.userError "base commitment and length plan")
  IO.println "PASS 328 offset-major reads in draw order and every per-leaf sibling count, both cosets"
  let allSame : List App.DenseWhir.Query := List.replicate 328 q0
  let allBranches := List.replicate 328 b0
  let some sameBytes := App.DensePruning.emit allSame allBranches []
    | throw (IO.userError "one repeated leaf")
  unless App.DenseHeightPlan.plan allSame [] == (20,[]) &&
      sameBytes.length == 64*328+8*20 do throw (IO.userError "duplicate plan")
  let seq : Words := (List.range 64).map (BitVec.ofNat 32)
  let interleaved := App.DenseGather.pack seq
  unless interleaved.take 6 == [0,32,1,33,2,34] && interleaved.drop 62 == [31,63] &&
      App.DenseGather.unpack interleaved == seq && App.DenseGather.pack (change seq 32) != interleaved do
    throw (IO.userError "column and offset order")
  IO.println "PASS 328 identical positions send one path, offset transpose and boundary edits"
  let weights := Whir.powers (Ext.get gamma 0) 32
  for i in [0,1,2,2^24-2,2^24-1] ++ packet.order.map (·.index) do
    let x := App.DenseAbscissa.point i
    let z := Ext.mul x x
    let make := fun (p q : Ext.Elem) =>
      [p.raw ⟨0,by decide⟩,q.raw ⟨0,by decide⟩] ++ List.replicate 62 (0 : Word)
    let y := Ext.sub Ext.zero x
    let s := Ext.mul x z
    let t := Ext.mul y z
    for r in [alpha,Ext.zero,Ext.one] do
      let check := fun p q want => Ext.equal (App.DenseWhir.baseFold weights r i (make p q)) want
      unless check Ext.one Ext.one Ext.one && check x y r && check y x (Ext.sub Ext.zero r) &&
          check z z z && check s t (Ext.mul r z) &&
          check (Ext.sub Ext.one x) (Ext.sub Ext.one y) (Ext.sub Ext.one r) do
        throw (IO.userError s!"opposite points at {i}")
  IO.println "PASS five basis polynomials, swapped offsets and three challenges on every draw and boundaries"
  let messages := (saved.drop 68798).take 100
  let gates := (reads.drop (entry.length+982)).take 155
  let commits := (actions.drop 17148).take 145
  let records := (calls.drop 4802).take 70
  let scan := fun (tape rd act recs : Words) =>
    let c := {direct.s.c with tape,reads := rd,actions := act,calls := recs}
    let f := {direct with s := {direct.s with c}}
    (List.range 5).foldlM (fun u _ => App.DenseWhir.foldOne 19 u) (f,[])
  let some (done,alphas) := scan (messages ++ sentinel) (gates ++ sentinel)
      (commits ++ sentinel) (records ++ sentinel)
    | throw (IO.userError "second round recorded folds")
  let endPos := done.s.c
  unless endPos.pos == 68898 && endPos.prior == 99 &&
      endPos.tape == sentinel && endPos.calls == sentinel && endPos.reads == sentinel &&
      endPos.actions == sentinel && done.z.length == 18 && done.entries.length == 329 &&
      done.cap == direct.cap && alphas.length == 5 &&
      (done.s.history.take 5).map (·.bits) == List.replicate 5 19 do
    throw (IO.userError "second round fold cursor")
  for j in [:5] do
    if (scan (change messages (20*j)) gates commits records).isSome ||
        (scan messages (change gates (31*j+12)) commits records).isSome ||
        (scan messages gates (change commits (29*j+11)) records).isSome ||
        (scan messages gates commits (change records (14*j+2))).isSome then
      throw (IO.userError s!"edited fold {j}")
  IO.println s!"PASS five recorded folds through 68898 and twenty edits, claim {(Ext.toList done.claim).map BitVec.toNat}"
