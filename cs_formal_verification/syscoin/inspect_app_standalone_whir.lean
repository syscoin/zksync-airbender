import NativeWorkAppDenseWhir
import NativeWorkAppDenseTapeCut
import NativeWorkAppDenseRateEnd
import NativeWorkAppDensePrefixProject
import NativeWorkAppDensePrefixCuts
import NativeWorkAppDenseFrameRate
import NativeWorkAppDenseVisitReport
import NativeWorkAppDenseWorkerReveal
import NativeWorkAppDenseMixSchedule

/-! Independent standalone WHIR replay from the verified component prefix. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseWhir
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

private def alterWord (ws : Words) (j : Nat) : Words :=
  ws.set j ((ws[j]?.getD 0) ^^^ 1)

private def combined (xs : Words) (g : Ext.Elem) :=
  Ext.dot ((Ext.group 34 xs).take 32) (Whir.powers g 32)

private def controls : IO Unit := do
  let basis := fun i => (List.range 34).flatMap fun j =>
    Ext.toList (if j == i then Ext.one else Ext.zero)
  for i in [0:34] do
    let xs := basis i
    let expected := if i < 32 then Whir.ofNat (2^i) else Ext.zero
    unless xs.length == 204 && Ext.equal (combined xs (Whir.ofNat 2)) expected &&
        Ext.equal (combined xs Ext.zero) (if i == 0 then Ext.one else Ext.zero) do
      throw (IO.userError s!"unexpected power at {i}")
  let a := Whir.ofNat 37
  let xs := Ext.toList (Ext.sub Ext.zero a) ++ Ext.toList Ext.one ++ List.replicate 192 0
  unless Ext.equal (combined xs a) Ext.zero &&
      !(Ext.equal (combined xs (Whir.ofNat 38)) Ext.zero) do
    throw (IO.userError "single challenge agreement")
  let aliases : Words := [0,0,0,0,0,0,0,0]
  for i in [1:7] do
    let changed := aliases.set i (BitVec.ofNat 32 RetainedEpilogue.Unified.prime)
    unless changed != aliases && Ext.equal (field changed) (field aliases) do
      throw (IO.userError "challenge reduction")
  IO.println "PASS 34 column positions at two challenges, one-point agreement and six raw aliases"

private def terminalIndices (cur : App.DenseWhir.Fold) (r : App.DenseWhir.Round) : IO Unit := do
  let some (p,_) := (List.range r.folds).foldlM (fun u _ => foldOne r.foldBits u) (cur,[])
    | throw (IO.userError "terminal folds")
  let some (_,s) := App.DenseWhir.commit p.s 12 true
    | throw (IO.userError "terminal coefficients")
  let some (raw,_) := gate s r.queryBits r.blocks | throw (IO.userError "terminal draw")
  let qs := ordered r raw
  let indices := (List.range r.queries).map (query r raw)
  let points := (indices.map fun i => Ext.toList (power r i)).eraseDups
  unless r.width == 14 && qs.length == 23 && p.entries.length == 576 &&
      (qs.map Query.input).mergeSort == List.range 23 &&
      qs.all (fun q => indices[q.input]? == some q.index) &&
      indices.eraseDups.length == points.length do
    throw (IO.userError "terminal ordering")
  IO.println s!"PASS 23 terminal indices, {points.length} distinct points, 576 entries"

private def checkPreQuery (v : App.View) (e tape : Words) (cur : App.DenseWhir.Fold) : IO Unit := do
  let some (folded,[alpha]) := foldOne 7 (cur,[])
    | throw (IO.userError "base coefficient packet")
  let some (cap,header) := App.DenseWhir.commit folded.s 128 false
    | throw (IO.userError "base cap")
  let some (out,point) := gate header 11 1
    | throw (IO.userError "outside work")
  let some (data,query) := App.DenseWhir.commit point 6 true
    | throw (IO.userError "outside answer")
  let key := fun xs => List.ofFn (App.DensePrefixQuery.querySeed v e xs)
  let pre := tape.take 9452
  let before := tape.take 9314
  let coefficients := App.DensePrefixRead.chunk before 9296 18
  let prior := App.DensePrefixFold.preFold v e before
  let some (ys,t) := App.DenseWhir.commit cur.s 18 true
    | throw (IO.userError "base fold commitment")
  unless e.length == 42 && pre.length == 9452 && ys == coefficients &&
      t.c.pos == 9314 && t.c.prior == 52 && List.ofFn prior == List.ofFn t.seed &&
      List.ofFn (App.DensePrefixFold.batch v e pre) == List.ofFn cur.s.seed &&
      List.ofFn (App.DensePrefixFold.foldKey v e pre) == List.ofFn folded.s.seed &&
      Ext.equal alpha (field (List.ofFn folded.s.seed)) &&
      Ext.equal folded.claim (Ext.horner (Ext.group 3 coefficients) alpha) do
    throw (IO.userError "projected first fold")
  unless folded.s.c.pos == 9316 && folded.s.c.prior == 54 &&
      cap == App.DensePrefixRead.chunk pre 9316 128 &&
      header.c.pos == 9444 && header.c.prior == 54 &&
      out == List.ofFn (App.DensePrefixQuery.outside v e pre) &&
      point.c.pos == 9446 && point.c.prior == 56 &&
      data == App.DensePrefixRead.chunk pre 9446 6 &&
      query.c.pos == 9452 && query.c.prior == 56 && query.c.tape == tape.drop 9452 &&
      key pre == List.ofFn query.seed && query.c.reads.take 9 == 0 :: key pre do
    throw (IO.userError "projected query cut")
  let some (raw,next) := gate query 21 31 | throw (IO.userError "query gate")
  let digest := App.DensePrefixRead.work query.seed tape 9452
  let (projectedRaw,finalSeed) := Gkr.draw Blake.hashes digest 31
  unless raw == projectedRaw && List.ofFn next.seed == List.ofFn finalSeed &&
      next.c.tape == tape.drop 9454 && next.c.pos == 9454 && next.c.prior == 88 do
    throw (IO.userError "projected query reply")
  let short := {point with c := {point.c with tape := data.take 5}}
  unless (App.DenseWhir.commit short 6 true).isNone &&
      key (alterWord pre 9451) != key pre && key (alterWord tape 9452) == key pre &&
      key (alterWord tape 9453) == key pre && key (pre ++ [42]) == key pre do
    throw (IO.userError "query cut boundary controls")
  IO.println "PASS proof-only batch, quadratic, cap, outside and query seed through 9452, 31 query blocks and cut controls"

private def checkRecordedSite (v : App.View) (e tape reads : Words)
    (s : App.DenseWhir.State) (st ev : List NC4.Sparse.Byte) : IO Unit := do
  let some jobs := App.DenseWorkers.inputs s st ev | throw (IO.userError "search records")
  let projected := App.DenseMixLaunch.seeds v e (tape.take 9452)
  let sameInputs := fun (xs : Words) => (App.DenseMixLaunch.seeds v e xs).map App.DenseMixLaunch.spec
  let earlier := projected.map App.DenseMixLaunch.spec
  unless earlier == ((jobs.take 5).map App.DenseWorkers.Job.key).map App.DenseMixLaunch.shape &&
      earlier == sameInputs tape && earlier.length == 5 do
    throw (IO.userError "reconstructed launches")
  for (endPos,i) in ([136,9294,9314,9444,9452] : List Nat).zipIdx do
    let prefixInputs := sameInputs (tape.take endPos)
    unless prefixInputs.take (i+1) == earlier.take (i+1) &&
        (sameInputs (alterWord tape endPos)).take (i+1) == earlier.take (i+1) &&
        (sameInputs (alterWord tape (endPos+1))).take (i+1) == earlier.take (i+1) do
      throw (IO.userError s!"launch {i} depends on current nonce or suffix")
  IO.println "PASS five launch seeds and widths before each nonce, five truncations and ten nonce edits"
  let some j := jobs[4]? | throw (IO.userError "missing fifth search")
  let w := App.DenseFrameSlot.item v e tape
  let k := App.DenseFramePath.request v e tape
  let H := App.DenseDispatch.concrete
  let n := SuffixWire.nonce w.lo w.hi
  let some (rs,es) := CPU.Bridge.Sequence.EventWire.checkPair st ev
    | throw (IO.userError "event decoding")
  unless s.history.reverse[4]? == some w && j.key == w && w.bits == 21 &&
      j.lengths.length == 2 && j.passing.contains (some n.toNat) &&
      rs[4]? == some ⟨w.pre,21,2,some 8,some 9⟩ &&
      es[8]? == some (.verification w.pre n 21) &&
      es[9]? == some (.search w.pre 21 j.lengths j.passing n) &&
      k == w.pre ++ [w.lo,w.hi] && j.digest == List.ofFn (H k) &&
      (reads.drop 652).take 20 == [0] ++ k ++ [21] ++ j.digest do
    throw (IO.userError "fifth search or winning digest")
  -- Construct the join state from the admitted job and exercise its next instruction.
  let z : App.DenseDriver.Result := {state := ⟨0,4,.verify (App.DenseControl.report j)⟩, reason := .fuel}
  let some node := App.DenseDriver.next z.state .digest | throw (IO.userError "missing digest")
  let change : App.DenseDispatch.Oracle := fun x i =>
    if x == k && i.val != 0 then (H x i) + 1 else H x i
  let [.full root reply] := node.see change | throw (IO.userError "full read")
  let .digest 8 answer := (node.run change).recorded | throw (IO.userError "digest observation")
  unless App.DenseWorkerOffer.nonce z == n.toNat && root == k && answer == List.ofFn reply &&
      answer.take 1 == j.digest.take 1 && answer.drop 1 == (j.digest.drop 1).map (· + 1) &&
      !((jobs.take 4).map App.DenseCharges.chosen).contains k do
    throw (IO.userError "join nonce or changed digest")
  IO.println "PASS joined nonce, four prior winner inputs and seven changed digest words"
  for p in [9452,9453] do
    if App.DenseFrameSlot.item v e (alterWord tape p) == j.key then
      throw (IO.userError "changed nonce limb")
  let mut address := k
  for i in [:32] do
    let off := 672 + 11*i
    let tag : Words := if i == 31 then [1,0,1] else [1,BitVec.ofNat 32 i,31]
    let answer := List.ofFn (H address)
    unless address == App.DenseLinks.path H k i &&
        (reads.drop off).take 11 == tag ++ answer do
      throw (IO.userError s!"query record {i}")
    if i == 31 then
      unless !(App.DenseLinks.links H k 30).contains address &&
          App.DenseFrameRate.samples H k == (answer.take 6).map BitVec.toNat do
        throw (IO.userError "separate correction read")
    address := answer
  IO.println "PASS fifth search, events 8 and 9, both nonce limbs, 31 blocks and full correction reply"

private def querySource (cur : App.DenseWhir.Fold) (r : App.DenseWhir.Round) :
    Option (Words × App.DenseWhir.State) := do
  let (p,_) ← (List.range r.folds).foldlM (fun u _ => foldOne r.foldBits u) (cur,[])
  let s ← if r.oodBits == 0 then do
      let (_,s) ← App.DenseWhir.commit p.s 12 true
      pure s
    else do
      let (_,u) ← App.DenseWhir.commit p.s 128 false
      let (_,v) ← gate u r.oodBits 1
      let (_,s) ← App.DenseWhir.commit v 6 true
      pure s
  gate s r.queryBits r.blocks

/-- Reconstruct a small log from each full CPU branch. This checks
the projection itself. It does not date the recorded hash requests. -/
private def checkBranchLogs (file : System.FilePath) (cap : Words)
    (rows : App.DenseTapeCut.Items) : IO Unit := do
  let mut src ← readWords file (328*224)
  (← IO.getStdout).flush
  unless rows.length == 328 do throw (IO.userError "branch count")
  for (q,xs) in rows do
    let data := src.take 64
    unless xs == data do throw (IO.userError "branch projection")
    let mut pos := q.tree
    let leafHash := App.DenseWhir.digest data
    let mut child := leafHash
    let mut parents : App.DensePrior.Log := []
    let mut steps := src.drop 64
    for _ in [0:20] do
      let input := App.DensePaths.pair pos child (steps.take 8)
      let parent := App.DenseWhir.digest input
      parents := .full input (fun i => parent[i.val]?.getD 0) :: parents
      child := parent
      pos := pos/2
      steps := steps.drop 8
    src := steps
    unless pos < 16 && (cap.drop (pos*8)).take 8 == child do
      throw (IO.userError "root disagreement")
    let result := fun i : Fin 8 => leafHash[i.val]?.getD 0
    let full := App.DenseDriver.Exposure.full data result
    let probe := App.DenseDriver.Exposure.partialWord data (result 0)
    let project := fun es => App.DenseLabels.leaves ⟨es,cap,20⟩ q.tree
    unless project (full::parents) == xs && project (probe::full::parents) == xs &&
        project (probe::parents) == [] && project (full::parents.tail) == [] do
      throw (IO.userError "full, partial or missing exposure")
  unless src.isEmpty do throw (IO.userError "branch suffix")
  IO.println "PASS 328 individual full-branch log projections, partial words and missing parents"

/-- Read the draw blocks in their recorded order. Only a continuation
block reads the previous digest as an ordinary eight-word input. -/
private def chains (tape : Words) : Option (List App.DenseDriver.Exposure × Words) := do
  let mut rest := tape
  let mut hits := []
  let mut last := []
  let plan := [(true,2),(false,4)] ++ List.replicate 20 (false,2) ++
    List.replicate 3 (false,1) ++ List.replicate 3 (true,1) ++ [(true,31)]
  for (paid,n) in plan do
    if paid then
      guard (rest.take 1 == [0] && rest.length ≥ 20)
      last := (rest.drop 12).take 8
      rest := rest.drop 20
    for i in [:n] do
      guard (rest.take 3 == [1,BitVec.ofNat 32 i,BitVec.ofNat 32 n])
      let digest := (rest.drop 3).take 8
      guard (digest.length == 8)
      if i > 0 then
        let d := App.DenseDispatch.concrete last
        guard (digest == List.ofFn d)
        hits := App.DenseDriver.Exposure.full last d :: hits
      else if paid then
        guard (last == digest)
      last := digest
      rest := rest.drop 11
  guard rest.isEmpty
  return (hits.reverse,last)

/-- The four serial work requests and the query contest are the
five work frames in this prefix. Check both the input with its nonce
and the eight-word response before testing for an earlier occurrence. -/
private def workKeys (reads : Words) (keys : List Words) : IO Unit := do
  let mut earlier := []
  for (j,bits) in [(0,0),(559,11),(590,7),(621,11),(652,21)] do
    let frame := (reads.drop j).take 20
    let k := (frame.drop 1).take 10
    let reply := List.ofFn (App.DenseDispatch.concrete k)
    unless frame == [0] ++ k ++ [BitVec.ofNat 32 bits] ++ reply &&
        (reply.headD 0).toNat ≤ ((2^32-1 : Nat) >>> bits) do
      throw (IO.userError "work request and digest")
    if bits == 21 then
      unless earlier.length == 4 && !earlier.contains k && !(keys.take 24).contains reply &&
          keys[24]? == some reply do
        throw (IO.userError "query contest overlap")
    earlier := k :: earlier
  IO.println "PASS four earlier serial work frames, distinct winning query input and new starting seed"

private def observe (xs : App.DensePrior.Log) : List (Words × Words) :=
  xs.map fun x => match x with
    | .partialWord k w => (k,[w])
    | .full k d => (k,List.ofFn d)

private def agrees (xs : App.DensePrior.Log) (h : App.DenseDispatch.Oracle) :=
  (observe xs).all fun (k,d) => (List.ofFn (h k)).take d.length == d

/-- An independent small control. Only the exposed words drive the
branch and two output lists. This does not enumerate production runs. -/
private def smallJournal : IO Unit := do
  let a : Words := [1,2,3,4,5,6,7,8,9,10]
  let b : Words := [0,2,3,4,5,6,7,8,9,10]
  let d := fun i : Fin 8 => BitVec.ofNat 32 i.val
  let c := List.ofFn d
  let read := App.DenseDriver.Exposure.partialWord
  let full := App.DenseDriver.Exposure.full
  let failed := read a 0xffffffff
  let xs := [failed,failed,read b 0,full b d,read b 0]
  let log := observe xs
  let fill := App.DenseFill.restore xs
  unless log.map (fun x => x.2.length) == [1,1,1,8,1] &&
      log.map Prod.fst == [a,a,b,b,b] && agrees xs fill &&
      List.ofFn (fill a) == [0xffffffff,0,0,0,0,0,0,0] && fill b == d &&
      List.ofFn (fill c) == List.replicate 8 0 do
    throw (IO.userError "partial and repeated visits")
  let bad := [read b 0,full b (fun i => if i.val == 0 then 1 else d i)]
  if agrees bad fill || agrees bad (App.DenseFill.restore bad) then
    throw (IO.userError "inconsistent partial and full observations")
  let control := fun (h : App.DenseDispatch.Oracle) (halt : Bool) => Id.run do
    let first := read a (h a 0)
    let second := read a (h a 0)
    let prefixLog := [first,second]
    if halt || h a 0 != 0xffffffff then return (observe prefixLog,[],[])
    let prior := prefixLog ++ [read b (h b 0),full b (h b),read b (h b 0)]
    let out := List.ofFn (h b)
    return (observe prior,out,[h a 0,h b 1,h b 2])
  let baseline : List (Words × Words) × Words × Words := (log,c,[0xffffffff,1,2])
  let mut six := Array.replicate 64 0
  let mut eight := Array.replicate 256 0
  for v in [:32768] do
    let bit := fun i => BitVec.ofNat 32 ((v >>> i) % 2)
    let h : App.DenseDispatch.Oracle := fun k i =>
      if k == a then if i.val == 0 then 0xffffffff else bit (i.val-1)
      else if k == b then d i
      else if k == c then bit (7+i.val)
      else 0
    unless control h false == baseline && control h true == (log.take 2,[],[]) do
      throw (IO.userError "completion changed prefix or halt")
    let mut code := 0
    for i in [:8] do
      code := code + (h c ⟨i%8,by omega⟩).toNat * 2^i
    six := six.modify (code%64) (·+1)
    eight := eight.modify code (·+1)
  let forced := full c d :: xs
  unless six.all (· == 512) && eight.all (· == 128) &&
      App.DenseFill.restore forced c == d && agrees forced (App.DenseFill.restore forced) do
    throw (IO.userError "completion counts and prior full reply")
  IO.println "PASS toy journal, 32768 binary completions, 64 prefixes at 512 and 256 replies at 128"

/-- Replay the eight-word projection independently of the full worker
log. A duplicate request must remain in the list but cannot receive
a second first-visit charge. -/
private def checkVisits (xs : App.DensePrior.Log) (last : Words) : IO Unit := do
  let h := App.DenseDispatch.concrete
  let ks := App.DenseEightKeys.keys xs
  let agenda := ks ++ [last,last]
  let a : App.DenseVisit.Policy 0 := fun pre =>
    match agenda[pre.length]? with
    | some k => if w : k.length ≤ 10 then .read k w else .stop
    | none => .stop
  let prior := App.DenseVisit.history a h ks.length
  let once := App.DenseVisit.history a h (ks.length+1)
  let after := App.DenseVisit.history a h (ks.length+3)
  let reply := App.DenseDriver.Exposure.full last (h last)
  unless observe prior == observe xs && observe once == observe (xs ++ [reply]) &&
      observe after == observe (xs ++ [reply,reply]) &&
      App.DenseVisitFirst.first a prior == some last &&
      App.DenseVisitFirst.first a once == none &&
      App.DenseVisitFirst.first a after == none do
    throw (IO.userError "projected visits or duplicate")
  let moved := reply :: prior
  if App.DenseVisitFirst.first a moved == some last then
    throw (IO.userError "previous reply was charged twice")
  IO.println "PASS 54 projected input occurrences, first correction, repeated read and stop"

/-- An exhaustive two-address control. The second forecast is chosen
after reading the first answer. The later selection can discard a hit.
Only lane zero at these two addresses varies. -/
private def postSelection : IO Unit := do
  let p : Words := [0,1,2,3,4,5,6,7]
  let q : Words := [1,1,2,3,4,5,6,7]
  let probe := p ++ [0,0]
  let a : App.DenseVisit.Policy 0 := fun xs =>
    match xs.length with
    | 0 => .probe probe (by decide)
    | 1 => .read p (by decide)
    | 2 => .read q (by decide)
    | 3 => .read p (by decide)
    | _ => .stop
  let mut counts := Array.replicate 14 0
  for i in [:16] do
    let x := i / 4
    let y := i % 4
    let h : App.DenseDispatch.Oracle := fun k j =>
      if j.val != 0 then 0
      else if k == p then BitVec.ofNat 32 x
      else if k == q then BitVec.ofNat 32 y
      else 0
    let seq := App.DenseVisit.history a h
    let some k := App.DenseVisitFirst.first a (seq 1) | throw (IO.userError "A missing")
    let some l := App.DenseVisitFirst.first a (seq 2) | throw (IO.userError "B missing")
    let some (App.DenseDriver.Exposure.full _ d) := (seq 2)[1]? | throw (IO.userError "A reply missing")
    let aa := (d 0).toNat
    let prefix6 := fun n : Nat => [n,0,0,0,0,0]
    let va := App.DenseSixCells.value h k
    let vb := App.DenseSixCells.value h l
    let bad := [prefix6 0,prefix6 1,prefix6 0]
    let one := bad.contains va
    let two := vb == prefix6 aa
    let retry := App.DenseDriver.Exposure.full p (fun _ => 9)
    unless k == p && l == q && va == prefix6 x && vb == prefix6 y &&
        App.DenseVisitFirst.first a (seq 0) == none &&
        App.DenseVisitFirst.first a (seq 3) == none &&
        observe (seq 5) == observe (seq 4) &&
        App.DenseEightKeys.keys (seq 4) == [p,q,p] &&
        agrees (seq 4) h && !agrees (seq 3 ++ [retry]) h &&
        one == (bad.take 2).contains va do
      throw (IO.userError "first exposure or retry consistency")
    let pick := if two then 2 else if one then 1 else 0
    let chooseAgain := if pick == 1 then 3 else pick
    let offers := fun (pos : Nat) => if pos == 1 then bad else if pos == 2 then [prefix6 aa] else []
    let timely := fun (pos : Nat) => Id.run do
      let some addr := App.DenseVisitFirst.first a (seq pos) | return false
      return (offers pos).contains (App.DenseSixCells.value h addr)
    let late := fun (pos : Nat) => if pos == 3 then offers 2 else if pos == 2 then [] else offers pos
    let lateB := pick == 2 && !(late pick).contains vb
    let movedA := chooseAgain == 3 && !timely chooseAgain
    unless pick == 0 || timely pick do
      throw (IO.userError "selected hit not covered")
    let facts := [one,two,one && two,one || two,pick == 2,pick == 1,one && pick != 1,
      pick == 0,(seq 4).length == 4,va == prefix6 1 || two,lateB,movedA,
      (seq 4).filterMap (fun x => match x with
        | .full _ _ => some true
        | _ => none) == [true,true,true],
      (App.DenseEightKeys.keys (seq 4)).eraseDups.length == 2]
    for j in [:facts.length] do
      if facts[j]! then counts := counts.modify j (· + 1)
  unless counts == #[8,4,2,10,4,6,2,6,16,7,4,6,16,16] do
    throw (IO.userError "small exhaustive counts")
  IO.println "PASS 16 tables, 10 hits, 4 selected B, 6 selected A, 2 discarded A hits, 6 halts"

/-- Two varying lanes and six constants give four possible digests.
Keep every table, including histories that fully read the selected input. -/
private def cachedChains : IO Unit := do
  let encode := fun (x : Nat) => ([BitVec.ofNat 32 (x/2),BitVec.ofNat 32 (x%2),0,0,0,0,0,0] : Words)
  let p := encode 0 ++ [0,0]
  let q := encode 1 ++ [0,0]
  let mut bins := Array.replicate 10 0
  for n in [:4096] do
    let h : App.DenseDispatch.Oracle := fun k i =>
      let a := if k == p then 4 else if k == q then 5
               else 2*(k[0]?.getD 0).toNat + (k[1]?.getD 0).toNat
      (encode ((n / 4^a) % 4))[i.val]?.getD 0
    let a := (h p 0).toNat
    let b := (h q 0).toNat
    let k := if a == 0 then p else q
    let earlier := if a == 0 then [encode 0] else [encode 0,encode 1]
    let log : App.DensePrior.Log :=
      [.partialWord p (h p 0),.partialWord p (h p 0),.partialWord q (h q 0),.partialWord q (h q 0)] ++
      (if b == 1 then [.full p (h p)] else []) ++ earlier.map (fun x => .full x (h x))
    let full := log.filterMap App.DenseCharges.longKey
    let known := full.contains k
    unless App.DenseEightKeys.keys log == earlier && known == (a == 0 && b == 1) do
      throw (IO.userError "partial probe or earlier full input")
    let mut x := k
    let mut visited : List Words := []
    let mut first := 31
    let mut cached := true
    for i in [:31] do
      let y := List.ofFn (h x)
      if !full.contains x then
        cached := false
        if first == 31 && earlier.contains y then
          if visited.contains x then throw (IO.userError "earlier eligible transition")
          first := i
      visited := x :: visited
      x := y
    let old := earlier.contains x
    unless x == App.DenseLinks.path h k 31 && (!old || cached == (first == 31)) do
      throw (IO.userError "cached chain or return")
    let flags := [known,!known && first == 0,!known && first == 1,!known && first == 2,
      !known && first == 3,!known && first == 31,!known && old,old && cached,
      known && old && !cached,a == 1 && b == 1 && !known]
    for (hit,i) in flags.zipIdx do
      if hit then bins := bins.modify i (·+1)
  unless bins.toList == [1024,1536,640,192,16,688,1376,128,224,1024] do
    throw (IO.userError s!"return counts {bins}")
  IO.println "PASS 4096 tables, 1376 new-root endpoints, 224 reentries and 128 cached chains"

private def mixSeed (i : Nat) : App.DenseDriver.Spec :=
  ⟨⟨#[BitVec.ofNat 32 i,0,0,0,0,0,0,0]⟩,([0,11,7,11,21][i]?).getD 0⟩

private def ordinaryKey : Words := [9,8,7,6,5,4,3,2]

/-- Two ordinary calls occur with outstanding worker tickets. The
policy branches only on the delivered test for ticket 26. -/
private def mixedPolicy (hs : List App.DenseMix.Notice) : App.DenseMix.Instruction 0 :=
  let i := hs.length
  if i < 24 then
    match i%6 with
    | 0 => .worker (.launch (mixSeed (i/6)))
    | 1 => .worker (.worker (.issue 0))
    | 2 => .worker (.worker (.complete (i-1)))
    | 3 => .worker .join
    | 4 => .worker .digest
    | _ => .worker .report
  else
    let retry := hs.any fun r => match r with
      | .worker (.worker (.complete 26 _ false)) => true
      | _ => false
    match i with
    | 24 => .worker (.launch (mixSeed 4))
    | 25 => .worker (.worker (.poll 0))
    | 26 => .worker (.worker (.issue 0))
    | 27 | 30 => .regular ordinaryKey (by decide)
    | 28 => .worker (.worker (.poll 1))
    | 29 => .worker (.worker (.issue 1))
    | 31 => .worker (.worker (.complete 26))
    | 32 => if retry then .worker (.worker (.issue 0)) else .worker (.worker (.publish 0))
    | 33 => .worker (.worker (.complete (if retry then 30 else 28)))
    | 34 => .worker (.worker (.publish (if retry then 0 else 1)))
    | 35 => if retry then .worker (.worker (.complete 28)) else .worker .join
    | 36 => .worker (.worker (.publish 1))
    | 37 => .worker .join
    | _ => .worker .digest

private def checkMixed (k : Words) (winner steps : Nat)
    (y early baseline same previous : App.DenseJournal.Entry App.DenseMix.Frame) : IO Unit := do
  let .verify report := y.value.cursor.mode | throw (IO.userError "missing mixed join")
  let mask := fun (log : List App.DenseMix.Notice) =>
    log.all fun r => match r with
    | .worker (.worker (.complete _ w _)) => w == 0
    | _ => true
  let before := fun (log : List App.DenseMix.Notice) =>
    log.filterMap fun r => match r with
    | .worker (.worker c) => some c
    | _ => none
  unless before early.value.history == before baseline.value.history &&
      observe early.log != [] && early.value.cursor.tick == 29 &&
      mask y.value.history && report.best == winner &&
      y.value.history.length == steps && y.value.cursor.tick+2 == steps &&
      y.value.cursor.sid == 4 && y.value.live && !App.DenseMix.proceed y.value &&
      observe y.log == observe same.log && y.value.records == same.value.records &&
      previous.value.history.length == steps-1 &&
      App.DenseEightKeys.keys y.log == [ordinaryKey,ordinaryKey] &&
      App.DenseEightKeys.keys y.value.other == [ordinaryKey,ordinaryKey] &&
      (y.log.filterMap App.DenseCharges.shortKey).length == 6+winner &&
      (y.log.filterMap App.DenseCharges.longKey).length == 6 &&
      !(y.log.filterMap App.DenseCharges.longKey).contains k do
    throw (IO.userError "mixed clock, hidden reply, winner or stop mismatch")

private def mixedControl : IO Unit := do
  let k := App.DenseDispatch.key (mixSeed 4) 0
  let table := fun (low high : BitVec 32) => fun (x : Words) (i : Fin 8) =>
    if x != k then 0 else if i.val == 0 then low else high
  let run := fun n lo hi => App.DenseMix.run mixedPolicy n App.DenseMix.boot (table lo hi)
  let mut bins := Array.replicate 2 0
  for low in ([0,1,2047,2048,2049,4294967295] : Words) do
    let retry := low.toNat >= 2048
    let steps := if retry then 38 else 36
    let winner := if retry then 1 else 0
    for high in ([0,1,4294967295] : Words) do
      let y := run 64 low high
      let early := run 31 low high
      let baseline := run 31 0 0
      checkMixed k winner steps y early baseline (run steps low 0) (run (steps-1) low high)
      bins := bins.modify winner (·+1)
  unless bins == #[9,9] do throw (IO.userError "mixed branch counts")
  IO.println "PASS 18 mixed schedules, 9 at 36 and 9 at 38, 2 ordinary calls, 2 pending probes"

private def readKeys (reads : Words) (s : App.DenseWhir.State) : IO Unit := do
  let cut := reads.take 1013
  let some (xs,last) := chains cut | throw (IO.userError "prior chains")
  let keys := App.DenseEightKeys.keys xs
  unless s.c.prior == 88 && reads == cut ++ s.c.reads && keys.length == 54 &&
      last == List.ofFn s.seed && !keys.contains last do
    throw (IO.userError "eight-word visits")
  checkVisits xs last
  workKeys reads keys
  for k in keys do
    unless App.DenseFill.restore xs k == App.DenseDispatch.concrete k do
      throw (IO.userError "earlier reply")
  for i in [:8] do
    unless App.DenseFill.restore xs last ⟨i%8,by omega⟩ == 0 do
      throw (IO.userError "read beyond prefix")
  let reply := App.DenseDispatch.concrete last
  let partialRead := App.DenseDriver.Exposure.partialWord last (reply 0)
  let full := App.DenseDriver.Exposure.full last reply
  let both := partialRead :: full :: xs
  unless App.DenseFill.restore both last == reply &&
      App.DenseFill.restore (full :: partialRead :: xs) last == reply &&
      App.DenseEightKeys.keys (full :: full :: xs) == last :: last :: keys do
    throw (IO.userError "partial and repeated full controls")
  if (chains (cut.take 1012)).isSome || (chains (cut ++ [0])).isSome ||
      (chains (alterWord cut 41)).isSome || (chains (alterWord cut 1012)).isSome then
    throw (IO.userError "earlier reply edit or framing")
  IO.println "PASS 54 earlier eight-word visits, final key absent, restored replies and repeated controls"

private def checkReply (s : App.DenseWhir.State) : IO Unit := do
  let some (d,post) := fresh s | throw (IO.userError "fresh draw")
  let k := List.ofFn s.seed
  let packet := App.DenseAnswerCut.reply App.DenseDispatch.concrete 0 [] s.seed
  unless Ext.equal packet.delta d && List.ofFn packet.fresh == List.ofFn post.seed &&
      App.DenseSixCells.value App.DenseDispatch.concrete k ==
        ((List.ofFn post.seed).take 6).map BitVec.toNat do
    throw (IO.userError "first six reply words")
  for i in [0:8] do
    let changed := fun key j =>
      let word := App.DenseDispatch.concrete key j
      if key == k && j.val == i then word ^^^ 1 else word
    let other := App.DenseAnswerCut.reply changed 0 [] s.seed
    unless Ext.equal packet.delta other.delta == decide (6 ≤ i) do
      throw (IO.userError "changed digest lane")
  IO.println "PASS checkpoint reply, six active words, two unused words"

/-- Compare an index-only projection with every step of the verifier.
Start before the fresh step, so the projection has no use for its result. -/
private def checkBaseRemainders (cur next : App.DenseWhir.Fold) (r : App.DenseWhir.Round) : IO Unit := do
  let a := cur.s.c
  let b := next.s.c
  let usedWords := fun (xs ys : Words) => xs.take (xs.length - ys.length)
  let proof := usedWords a.tape b.tape
  let calls := usedWords a.calls b.calls
  let reads := usedWords a.reads b.reads
  let actions := usedWords a.actions b.actions
  unless b.pos == 68798 && b.prior == 89 && proof.length == 68798 - 9296 &&
      calls.length == 14 && proof ++ b.tape == a.tape && calls ++ b.calls == a.calls &&
      reads ++ b.reads == a.reads && actions ++ b.actions == a.actions do
    throw (IO.userError "first correction boundaries")
  let d : Words := [81,82,83]
  let e : Words := [91]
  let f : Words := [101,102]
  let g : Words := [111,112,113,114]
  let c := {a with tape := proof ++ d, calls := calls ++ e, reads := reads ++ f, actions := actions ++ g}
  let some z := App.DenseWhir.round {cur with s := {cur.s with c}} r
    | throw (IO.userError "first correction suffix substitution")
  let terms := fun (w : App.DenseWhir.Fold) =>
    w.entries.map fun t => (Ext.toList t.base,Ext.toList t.coeff)
  unless z.s.c.tape == d && z.s.c.calls == e && z.s.c.reads == f && z.s.c.actions == g &&
      z.s.c.pos == b.pos && z.s.c.prior == b.prior && z.s.history == next.s.history &&
      List.ofFn z.s.seed == List.ofFn next.s.seed && z.cap == next.cap &&
      z.z.map Ext.toList == next.z.map Ext.toList && Ext.toList z.scale == Ext.toList next.scale &&
      z.gamma.map Ext.toList == next.gamma.map Ext.toList &&
      Ext.toList z.claim == Ext.toList next.claim && z.entries.length == 329 && terms z == terms next do
    throw (IO.userError "first correction state or unread suffix")
  IO.println "PASS first correction at 68798, all 329 terms and four independently replaced remainders"

private def checkCut (branches : Option System.FilePath) (cur next : App.DenseWhir.Fold) (r : App.DenseWhir.Round) : IO Unit := do
  let some (raw,s) := querySource cur r | throw (IO.userError "query source")
  let qs := ordered r raw
  let words := App.DenseTapeCut.count r qs []
  let wire := s.c.tape.take words
  let projected := App.DenseTapeCut.items r qs [] wire
  unless words == wire.length && s.c.tape == wire ++ next.s.c.tape &&
      s.c.pos + words == next.s.c.pos && projected.length == r.queries &&
      projected == App.DenseTapeCut.items r qs [] (wire ++ [17,23]) &&
      projected != App.DenseTapeCut.items r qs [] (alterWord wire 0) do
    throw (IO.userError "wire boundary or first leaf")
  if r.oodBits != 0 then checkReply s
  if r.folds == 1 then
    checkBaseRemainders cur next r
    if let some file := branches then checkBranchLogs file cur.cap projected
  let mut stack : App.DenseWhir.Stack := {c := s.c}
  for i in [0:projected.length] do
    let some (q,predicted) := projected[i]? | throw (IO.userError "missing leaf")
    let near := qs[i+1]?.map Query.tree
    let some (actual,post) := authenticate r cur.cap q.tree near stack
      | throw (IO.userError "authentication")
    unless qs[i]? == some q && predicted == actual && actual.length == App.DensePaths.length r do
      throw (IO.userError "wrong leaf")
    stack := post
  unless stack.c.pos == next.s.c.pos && stack.c.tape == next.s.c.tape &&
      stack.saved.isEmpty && stack.duplicate.isNone do
    throw (IO.userError "unconsumed path")
  -- Repeated addresses still consume all leaves. Only the multi path
  -- can share the siblings for consecutive equal queries.
  let repeated := ordered r (List.replicate (8*r.blocks) 0)
  let leaf := App.DensePaths.length r
  let paths := if r.queries ≥ 32 then 1 else r.queries
  let marked := ((List.range r.queries).flatMap fun i =>
    List.replicate leaf (BitVec.ofNat 32 i) ++
      if r.queries < 32 || i+1 == r.queries then List.replicate (8*(r.width-4)) 0 else [])
  let rows := App.DenseTapeCut.items r repeated [] marked
  unless marked.length == leaf*r.queries + 8*(r.width-4)*paths &&
      App.DenseTapeCut.count r repeated [] == marked.length &&
      (rows.map fun p => p.1.input) == List.range r.queries &&
      rows.all (fun p => p.2 == List.replicate leaf (BitVec.ofNat 32 p.1.input)) do
    throw (IO.userError "repeated occurrence offsets")
  IO.println s!"PASS wire {s.c.pos}..{next.s.c.pos}, {projected.length} authenticated leaves, {words} words and repeated-address offsets"

def main (args : List String) : IO Unit := do
  controls
  let (a,b,t,branches,generated) ← match args with
    | [a,b,t] => pure (a,b,t,none,none)
    | [a,b,t,f] => pure (a,b,t,some (System.FilePath.mk f),none)
    | [a,b,t,f,g] => pure (a,b,t,some (System.FilePath.mk f),some (System.FilePath.mk g))
    | _ => throw (IO.userError "expected application, reduced products, component and optional branch file and generated directory")
  let app : System.FilePath := a
  let dir : System.FilePath := t
  unless (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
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
  let tape ← readWords (dir/"proof.le32") 141692
  let calls ← readWords (dir/"requests.le32") 5110
  let reads ← readWords (dir/"reads.le32") 2227
  let actions ← readWords (dir/"actions.le32") 18509
  let some g := App.DenseWhir.front v e xs tape calls reads actions
    | throw (IO.userError "GKR prefix")
  let reconstructed := App.DensePrefixOnly.recover v e tape
  let encode := fun (a : Gkr.Layer) =>
    (List.ofFn a.seed,a.point.map Ext.toList,a.claims.map Ext.toList,Ext.toList a.base)
  unless encode reconstructed == encode g.layer && reconstructed.point.length == 24 &&
      reconstructed.claims.length == 34 && g.rest.tape == tape.drop 9294 &&
      g.rest.calls == calls.drop 4788 && g.rest.reads == reads.drop 559 &&
      g.rest.actions == actions.drop 16944 do
    throw (IO.userError "GKR projection or suffix")
  let front := fun np nc nr na => App.DenseWhir.front v e xs (tape.take np)
    (calls.take nc) (reads.take nr) (actions.take na)
  let some tight := front 9294 4788 559 16944
    | throw (IO.userError "GKR exact prefixes")
  unless encode tight.layer == encode reconstructed && tight.rest.pos == 9294 &&
      tight.rest.prior == 50 && tight.rest.tape.isEmpty && tight.rest.calls.isEmpty &&
      tight.rest.reads.isEmpty && tight.rest.actions.isEmpty do
    throw (IO.userError "GKR exact cut left residual input")
  if (front 9293 4788 559 16944).isSome || (front 9294 4787 559 16944).isSome ||
      (front 9294 4788 558 16944).isSome || (front 9294 4788 559 16943).isSome then
    throw (IO.userError "GKR accepted a truncated prefix")
  IO.println "PASS exact GKR prefixes, empty remainders and four independent one-word truncations"
  let marker : Words := [13,17,19,23,29,31,37]
  let some shifted := App.DenseWhir.front v e xs (tape.take 9294 ++ marker.take 1)
      (calls.take 4788 ++ marker.take 2) (reads.take 559 ++ marker.take 3)
      (actions.take 16944 ++ marker)
    | throw (IO.userError "unread suffixes affected the GKR reader")
  unless encode reconstructed == encode shifted.layer && shifted.rest.pos == 9294 &&
      shifted.rest.prior == 50 && shifted.rest.tape == marker.take 1 &&
      shifted.rest.calls == marker.take 2 && shifted.rest.reads == marker.take 3 &&
      shifted.rest.actions == marker do
    throw (IO.userError "GKR cursor or unread data")
  IO.println "PASS reconstructed GKR layer and 9294, 4788, 559, 16944 cuts with four different suffixes"
  if let some gen := generated then
    let body ← readWords (gen/"gkr.le32") 9294
    let seed ← readWords (gen/"batch-input.le32") 8
    let point ← readWords (gen/"fold-point.le32") 144
    let b := App.DensePrefixOnly.recover v e body
    unless body == tape.take 9294 && body[136]? == some 0 && body[137]? == some 0 &&
        encode b == encode g.layer && List.ofFn b.seed == seed &&
        b.point.flatMap Ext.toList == point &&
        b.claims.flatMap Ext.toList == body.drop 9090 do
      throw (IO.userError "generated GKR boundary")
    if encode b == encode (App.DensePrefixOnly.recover v e (alterWord body 9293)) then
      throw (IO.userError "last claim edit")
    IO.println "PASS CPU body, zero header, eight seed words, 24 coordinates, 34 claims and last claim edit"
  let lo := tape[136]?.getD 0
  let hi := tape[137]?.getD 0
  let trace := App.DenseAbsorbs.prefixRun v e (tape.take 9294) lo hi
  let first := App.DenseGates.lookupRead v e lo hi
  unless App.DenseAbsorbs.plan.length == 366 && trace.result.tape.isEmpty &&
      trace.result.prior == 50 && g.rest.prior == 50 && g.rest.pos == 9294 &&
      List.ofFn trace.result.seed == List.ofFn g.layer.seed &&
      first.length == 42 && trace.reads.length == 517 && trace.actions.length == 16944 &&
      reads == first ++ trace.reads ++ g.rest.reads &&
      actions == trace.actions ++ g.rest.actions do
    throw (IO.userError "GKR transcript regeneration")
  let changed := App.DenseAbsorbs.prefixRun v e (alterWord (tape.take 9294) 9293) lo hi
  unless changed.actions != trace.actions && changed.reads != trace.reads &&
      List.ofFn changed.result.seed != List.ofFn trace.result.seed do
    throw (IO.userError "last committed word control")
  let later := App.DenseAbsorbs.prefixRun v e (alterWord (alterWord tape 9294) 9295) lo hi
  unless later.reads == trace.reads && later.actions == trace.actions &&
      List.ofFn later.result.seed == List.ofFn trace.result.seed do
    throw (IO.userError "dependence on later nonce")
  IO.println "PASS 366 absorptions, 342 digest views, 47 GKR blocks, last payload and later nonce controls"
  let some f := App.DenseWhir.begin? v e (tape[136]?.getD 0) (tape[137]?.getD 0) g
    | throw (IO.userError "proximity work")
  let sample := field (List.ofFn f.s.seed)
  unless Ext.equal (combined ((tape.drop 9090).take 204) sample) f.claim &&
      f.s.c.pos == 9296 && f.s.c.prior == 52 do
    throw (IO.userError "gamma ordering or work boundary")
  let last := (tape.drop 9090).take 204
  unless virtual g.layer.point last do throw (IO.userError "virtual setup")
  for j in [192,197,198,203] do
    if virtual g.layer.point (alterWord last j) then throw (IO.userError "virtual limb")
  IO.println "PASS three standard equations and two virtual setup values"
  let some (_,cutState) := querySource f App.DenseBoundary.base
    | throw (IO.userError "base draw")
  checkPreQuery v e tape f
  smallJournal
  postSelection
  cachedChains
  mixedControl
  readKeys reads cutState
  let mut cur := f
  for k in App.DenseWhir.schedule do
    if k.oodBits == 0 then terminalIndices cur k
    let some next := App.DenseWhir.round cur k
      | throw (IO.userError s!"round at {cur.s.c.pos}")
    checkCut branches cur next k
    let wrong := {cur with s := {cur.s with c := {cur.s.c with calls := alterWord cur.s.c.calls 7}}}
    if (App.DenseWhir.round wrong k).isSome then throw (IO.userError "incorrect quadratic request")
    let opened := 20*k.folds + if k.oodBits == 0 then 14 else 138
    let leaf := if k.folds == 1 then 64 else 6*2^k.folds
    for pos in [opened,opened+leaf] do
      let c := {cur.s.c with tape := alterWord cur.s.c.tape pos}
      if (App.DenseWhir.round {cur with s := {cur.s with c}} k).isSome then
        throw (IO.userError "opening control")
    IO.println s!"PASS {k.folds} folds, {k.queries} queries, cursor {next.s.c.pos}, {next.s.c.prior} reads"
    (← IO.getStdout).flush
    cur := next
  unless finished cur.s do throw (IO.userError "trailing data")
  let starts := NC4.Sparse.bytesOf (← readWords (dir/"starts.le32") 468)
  let events := NC4.Sparse.bytesOf (← readWords (dir/"events.le32") 1220)
  checkRecordedSite v e tape reads cur.s starts events
  unless matchEvents cur.s starts events do throw (IO.userError "prover work events")
  if matchEvents cur.s (NC4.Sparse.bytesOf (alterWord (← readWords (dir/"starts.le32") 468) 1)) events ||
      matchEvents cur.s starts (events.drop 4) || matchEvents cur.s starts (events ++ events) then
    throw (IO.userError "changed start or unbalanced events")
  let complete := fun p q a b => registered owner e xs p q a b st ev starts events
  unless complete tape calls reads actions do throw (IO.userError "full replay")
  if complete (tape ++ [0]) calls reads actions || complete (tape.take 141691) calls reads actions ||
      complete tape calls (alterWord reads 2226) actions ||
      complete tape calls reads (alterWord actions 18508) then
    throw (IO.userError "last proof, action or draw word")
  IO.println "PASS virtual limbs, requests, opening words, final word and framing controls"
  IO.println "PASS all 36 prover work records matched in order"
  IO.println "PASS consumed full component, weighted and unweighted requests, reads and actions"
