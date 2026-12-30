import NativeWorkAppDenseWhir
import NativeWorkAppDenseTapeCut
import NativeWorkAppDenseAbsorbs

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

/-- Compare an index-only projection with every step of the verifier.
Start before the fresh step, so the projection has no use for its result. -/
private def checkCut (cur next : App.DenseWhir.Fold) (r : App.DenseWhir.Round) : IO Unit := do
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
  let [a,b,t] := args | throw (IO.userError "expected application, reduced products and component")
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
  let mut cur := f
  for k in App.DenseWhir.schedule do
    if k.oodBits == 0 then terminalIndices cur k
    let some next := App.DenseWhir.round cur k
      | throw (IO.userError s!"round at {cur.s.c.pos}")
    checkCut cur next k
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
