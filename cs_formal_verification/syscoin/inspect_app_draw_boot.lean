import NativeWorkAppDenseDrawBoot

/-!
Independent executable regression for the fixed-tape caller.

The expected ordinary requests are reconstructed from absolute tape
offsets, the public lookup digest and the ordinary table. The reference
does not use DrawTree, DrawPlan, DrawPolicy or the interpreter to
calculate those requests.

Run with --run and the supplemental modules on LEAN_PATH.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawChecks

open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (Oracle)
open DenseDriver (Spec Signal Controller)
open DenseMix (Notice Instruction Policy)
open ProbePacket (Packet)

private def baseSeed : Seed :=
  ⟨#[17,19,23,29,31,37,41,43]⟩

private def lookupKey : Words :=
  [17,19,23,29,31,37,41,43,0,0]

/-- A fixed, nonconstant synthetic tape. The two lookup nonce words
are zero. The ordinary draw schedule ends before word 9294. -/
private def testTape : Words :=
  (List.range 9294).map fun i =>
    if i == 136 || i == 137 then 0
    else BitVec.ofNat 32 (37*i + 101)

/-- Vary the exposed low word independently of all seven hidden words.
Both low words pass the zero-bit lookup. -/
private def rootDigest (lowBit upperBit : Bool) : Seed :=
  let w : Word := if lowBit then 0xffffffff else 0
  if upperBit then
    ⟨#[w,101,103,107,109,113,127,131]⟩
  else
    ⟨#[w,1,3,5,7,11,13,17]⟩

/-- Eight total deterministic tables. On ordinary eight-word inputs
the answer is either the input itself or an involution changing just
its last word. Distinct repeated inputs are never assigned fresh
answers. The third bit is independent of the work digest. -/
private def table (lowBit upperBit toggle : Bool) : Oracle :=
  fun k i =>
    if k == lookupKey then
      (rootDigest lowBit upperBit).get i
    else if k.length == 8 then
      let w : Word := k[i.val]?.getD 0
      if toggle && i.val == 7 then w ^^^ 1 else w
    else
      0

private def answer (H : Oracle) (k : Words) : Seed :=
  ⟨Array.ofFn (H k)⟩

private abbrev Row := Words × Words

/-- Independent absolute-offset reconstruction.

Lookup contributes one continuation.
The 192-word initial frame contributes three continuations.
Each product layer contributes one continuation.
The three final standard layers contribute no ordinary continuation.

The seeded chain uses the existing custom-IV implementation. -/
private def expectedRows (H : Oracle) (d : Words) : List Row := Id.run do
  let first := answer H d
  let mut rows : List Row := [(d,first.words.toList)]
  let mut state := Blake.hashes.chain first ((testTape.drop 138).take 192)
  for _ in [:3] do
    let key := state.words.toList
    let reply := answer H key
    rows := rows ++ [(key,reply.words.toList)]
    state := reply
  for dim in [4:24] do
    let off := 90 + 12*dim*(dim+1)
    for j in [:dim] do
      let payload := (testTape.drop (off + 24*j)).take 24
      state := Blake.hashes.chain state payload
    let evaluations := (testTape.drop (off + 24*dim)).take 24
    state := Blake.hashes.chain state evaluations
    let key := state.words.toList
    let reply := answer H key
    rows := rows ++ [(key,reply.words.toList)]
    state := reply
  return rows

/-- Check the independently specified absolute extent, including
the final three seeded-only layers. -/
private def scheduleOK : Bool := Id.run do
  let mut pos := 330
  let mut coefficients := 0
  let mut absorptions := 1
  let mut blocks := 4
  for dim in [4:24] do
    if pos != 90 + 12*dim*(dim+1) then return false
    pos := pos + 24*dim + 24
    coefficients := coefficients + dim
    absorptions := absorptions + dim + 1
    blocks := blocks + 2
  if pos != 7290 then return false
  for size in [24,48,204] do
    pos := pos + 576 + size
    coefficients := coefficients + 24
    absorptions := absorptions + 25
    blocks := blocks + 1
  return pos == 9294 && coefficients == 342 &&
    absorptions == 366 && blocks == 47

/-- Preserve the distinction between a partial observation and a
full eight-word observation. -/
private def observed (xs : DensePrior.Log) : List Row :=
  xs.map fun x =>
    match x with
    | .partialWord k w => (k,[w])
    | .full k h => (k,List.ofFn h)

/-- A local comparable representation of every public signal.
No instances are introduced for declarations in other modules. -/
private inductive Mark where
  | launch (s : Words) (bits : Nat)
  | work (p : DenseDispatch.Public)
  | joined (nonce : Nat)
  | digest (d : Words)
  | report (s : Words) (bits best : Nat)
      (counts : List Nat) (hits : List (Option Nat))
  | regular (key reply : Words)
  deriving DecidableEq

private def signalMark : Signal → Mark
  | .launch c => .launch c.seed.words.toList c.bits
  | .worker x => .work x
  | .join n => .joined n
  | .digest d => .digest d
  | .report r =>
    .report r.cfg.seed.words.toList r.cfg.bits r.best r.counts r.hits

private def noticeMark : Notice → Mark
  | .worker s => signalMark s
  | .regular k v => .regular k v.words.toList

private def publicHistory (hs : List Notice) : List Mark :=
  hs.reverse.map noticeMark

private def expectedWorker (d : Words) : List Mark :=
  [.launch baseSeed.words.toList 0,
   .work (.issue 0 0),
   .work (.complete 1 0 true),
   .joined 0,
   .digest d,
   .report baseSeed.words.toList 0 0 [1] [some 0]]

private def expectedPublic (d : Words) (rows : List Row) : List Mark :=
  expectedWorker d ++ rows.map fun row => .regular row.1 row.2

private def firstPacket (w : Word) : Packet :=
  ⟨0,0,0,w,true⟩

private def expectedRecords (w : Word) (d : Words) : List Observation :=
  [.start 0,
   .work (.probe 0 (firstPacket w)),
   .work (.complete 1),
   .event 0,
   .digest 0 d,
   .event 1]

private def expectedLog (w : Word) (d : Words) (rows : List Row) :
    List Row :=
  [(lookupKey,[w]),(lookupKey,d)] ++ rows

private def exposureCount (n : Nat) : Nat :=
  if n < 2 then 0
  else if n < 5 then 1
  else 2 + (n-6)

/-- A nontrivial continuation which checks that exactly the six
worker notices, in newest-first order, were handed back. The next
launch is a diagnostic 11-bit job determined by those notices alone.
It is not asserted to be the production batch seed. -/
private def later : Controller := fun ss =>
  match ss with
  | .report _ :: .digest d :: _ =>
    if d.length == 8 && ss.reverse.map signalMark == expectedWorker d then
      some (.launch ⟨⟨d.reverse.toArray⟩,11⟩)
    else
      none
  | _ => none

private def caller : Policy 0 :=
  DenseDrawBoot.caller 0 baseSeed testTape later

private def configOK (c : Spec) (s : Words) (bits : Nat) : Bool :=
  c.bits == bits && c.seed.words.toList == s

private def reportOK (r : DenseDriver.Report) : Bool :=
  configOK r.cfg baseSeed.words.toList 0 &&
    r.best == 0 && r.counts == [1] && r.hits == [some 0]

/-- Check the private state independently of the public history.
The busy worker may retain its hidden result. The public completion
notice must still carry zero in its masked word field. -/
private def modeOK (n : Nat) (w : Word) (d : Words) : DenseDriver.Mode → Bool
  | .idle => n == 0 || decide (6 ≤ n)
  | .live c pool =>
    match pool.lanes with
    | [lane] =>
      let sentinel : Nat := 2^64-1
      let base := configOK c baseSeed.words.toList 0
      match n with
      | 1 =>
        base && decide (lane.phase = .ready) &&
          lane.count == 0 && lane.hit == none &&
          pool.best == sentinel && pool.pending.isEmpty
      | 2 =>
        base && decide (lane.phase = .busy 1 w.toNat) &&
          lane.count == 1 && lane.hit == none &&
          pool.best == sentinel &&
          pool.pending == [(1,firstPacket w)]
      | 3 =>
        base && decide (lane.phase = .done) &&
          lane.count == 1 && lane.hit == some 0 &&
          pool.best == 0 && pool.pending.isEmpty
      | _ => false
    | _ => false
  | .verify r => n == 4 && reportOK r
  | .publish r ds => n == 5 && reportOK r && ds == d
  | .rejected => false

/-- Expected instruction at each of the 31 cuts, including the
worker action selected immediately after ordinary draw 24. -/
private def actionOK (n : Nat) (d : Words) (keys : List Words) :
    Instruction 0 → Bool
  | .worker (.launch c) =>
    if n == 0 then configOK c baseSeed.words.toList 0
    else n == 30 && configOK c d.reverse 11
  | .worker (.worker (.issue lane)) => n == 1 && lane == 0
  | .worker (.worker (.complete ticket)) => n == 2 && ticket == 1
  | .worker .join => n == 3
  | .worker .digest => n == 4
  | .worker .report => n == 5
  | .regular k _ =>
    decide (6 ≤ n ∧ n < 30) && keys[n-6]? == some k
  | _ => false

private def requireIV (ok : Bool) (message : String) : IO Unit := do
  unless ok do
    throw (IO.userError message)

/-- This deliberately invalid comparison controller consults the
answer to the first ordinary request before choosing that request.
It is only used as a negative control. -/
private def premature (H : Oracle) : Policy 0 := fun hs =>
  match hs with
  | .worker (.report _) :: .worker (.digest d) :: _ =>
    .regular (List.ofFn (H d)) (by rw [List.length_ofFn]; decide)
  | _ => caller hs

private def disclosureCheck (x y z : Bool) : IO Unit := do
  let H := table x y z
  let lowTwin := table (!x) y z
  let highTwin := table x (!y) z
  let futureTwin := table x y (!z)
  let label := s!"table {x} {y} {z}"

  -- No distinction in public history through the join.
  -- The zero-bit pass flag is the same for both low words.
  for n in [:5] do
    let a := DenseMix.run caller n DenseMix.boot H
    let b := DenseMix.run caller n DenseMix.boot lowTwin
    let c := DenseMix.run caller n DenseMix.boot highTwin
    let pub := publicHistory a.value.history
    requireIV (pub == publicHistory b.value.history &&
      pub == publicHistory c.value.history)
      s!"{label}: premature public disclosure at {n}"
    requireIV (observed a.log == observed c.log &&
      a.value.records == c.value.records)
      s!"{label}: hidden upper words entered private probe data at {n}"
    if n ≥ 2 then
      requireIV (observed a.log != observed b.log &&
        a.value.records != b.value.records)
        s!"{label}: missing low-word distinction at {n}"

  let a5 := DenseMix.run caller 5 DenseMix.boot H
  let b5 := DenseMix.run caller 5 DenseMix.boot lowTwin
  let c5 := DenseMix.run caller 5 DenseMix.boot highTwin
  requireIV (publicHistory a5.value.history != publicHistory b5.value.history &&
    publicHistory a5.value.history != publicHistory c5.value.history &&
    observed a5.log != observed c5.log)
    s!"{label}: full digest did not disclose the changed lanes"

  -- The ordinary-table bit first becomes visible at step seven.
  let a6 := DenseMix.run caller 6 DenseMix.boot H
  let b6 := DenseMix.run caller 6 DenseMix.boot futureTwin
  requireIV (publicHistory a6.value.history == publicHistory b6.value.history &&
    a6.value.records == b6.value.records &&
    observed a6.log == observed b6.log)
    s!"{label}: ordinary reply influenced the worker prefix"

  let .regular k _ := caller a6.value.history
    | throw (IO.userError s!"{label}: missing first ordinary request")
  let .regular k' _ := caller b6.value.history
    | throw (IO.userError s!"{label}: missing twin ordinary request")
  requireIV (k == k' && k == (rootDigest x y).words.toList)
    s!"{label}: different requests before the reply"

  let a7 := DenseMix.run caller 7 DenseMix.boot H
  let b7 := DenseMix.run caller 7 DenseMix.boot futureTwin
  requireIV (publicHistory a7.value.history != publicHistory b7.value.history &&
    observed a7.log != observed b7.log &&
    a7.value.records == b7.value.records)
    s!"{label}: missing distinction at first ordinary disclosure"

/-- Compare the faulty controller against the same independent
reference. It must fail on the four nonidentity ordinary tables. -/
private def negativeCheck (H : Oracle) (d : Words) (toggle : Bool) :
    IO Nat := do
  let clean := DenseMix.run caller 7 DenseMix.boot H
  let bad := DenseMix.run (premature H) 7 DenseMix.boot H
  let future := List.ofFn (H d)
  let changed := observed clean.log != observed bad.log
  requireIV (observed clean.value.other == [(d,future)] &&
    observed bad.value.other == [(future,d)] &&
    changed == toggle &&
    clean.value.records == bad.value.records &&
    (publicHistory clean.value.history).take 6 ==
      (publicHistory bad.value.history).take 6 &&
    clean.value.cursor.tick == 6 &&
    bad.value.cursor.tick == 6)
    "future-reply negative control failed"
  return if changed then 1 else 0

private def checkTable (x y z : Bool) :
    IO (Nat × Nat × Nat × Nat) := do
  let H := table x y z
  let d := (rootDigest x y).words.toList
  let w := (rootDigest x y).get 0
  let rows := expectedRows H d
  let keys := rows.map Prod.fst
  let expected := expectedPublic d rows
  let records := expectedRecords w d
  let audit := expectedLog w d rows
  let label := s!"table {x} {y} {z}"

  requireIV (rows.length == 24 && audit.length == 26 &&
    expected.length == 30 &&
    rows.all (fun r => r.1.length == 8 && r.2.length == 8))
    s!"{label}: reference dimensions"

  -- The first three GKR continuations start at ordinary indices
  -- 1, 2 and 3. The identity table repeats immediately. The other
  -- table returns to the same key after two applications.
  match keys with
  | first :: k1 :: k2 :: k3 :: _ =>
    requireIV (first == d && k1 == k3 &&
      (k1 != k2) == z &&
      keys.eraseDups.length < 24)
      s!"{label}: reference repeat pattern"
  | _ => throw (IO.userError s!"{label}: missing continuation keys")

  -- Every prefix is a new execution of the actual interpreter
  -- starting from boot. Never supply precomputed answers as history.
  let mut cuts := 0
  for n in [:31] do
    let result := DenseMix.run caller n DenseMix.boot H
    let f := result.value
    let consumed := n-6
    let workerSteps := min n 6
    let expectedSid := if n < 6 then 0 else 1

    requireIV (f.live && DenseMix.proceed f &&
      f.cursor.tick == workerSteps &&
      f.cursor.sid == expectedSid &&
      modeOK n w d f.cursor.mode)
      s!"{label}: cursor or private state at cut {n}"

    requireIV (f.history.length == n &&
      publicHistory f.history == expected.take n &&
      f.records == records.take workerSteps)
      s!"{label}: worker records or public notices at cut {n}"

    requireIV (observed result.log == audit.take (exposureCount n) &&
      observed f.other == rows.take consumed)
      s!"{label}: exposure order or contents at cut {n}"

    requireIV (actionOK n d keys (caller f.history))
      s!"{label}: next instruction at cut {n}"

    cuts := cuts + 1

  let complete := DenseMix.run caller 30 DenseMix.boot H
  let f := complete.value
  requireIV (observed complete.log == audit &&
    observed f.other == rows &&
    f.records == records &&
    publicHistory f.history == expected)
    s!"{label}: completed block"

  -- Check both alternatives at the identical handoff history.
  let stopping := DenseDrawBoot.caller 0 baseSeed testTape (fun _ => none)
  let .stop := stopping f.history
    | throw (IO.userError s!"{label}: stopping continuation ignored")
  let .worker (.launch nextCfg) := caller f.history
    | throw (IO.userError s!"{label}: next launch missing")
  requireIV (configOK nextCfg d.reverse 11)
    s!"{label}: wrong continuation configuration"

  -- Execute the selected next worker instruction. It must append
  -- one worker record and leave the entire ordinary ledger intact.
  let resumed := DenseMix.run caller 1 f H
  let g := resumed.value
  let .live actual pool := g.cursor.mode
    | throw (IO.userError s!"{label}: next job did not become live")
  requireIV (configOK actual d.reverse 11 &&
    g.live && g.cursor.tick == 7 && g.cursor.sid == 1 &&
    g.records == records ++ [.start 1] &&
    publicHistory g.history == expected ++ [.launch d.reverse 11] &&
    observed g.other == rows && resumed.log.isEmpty &&
    pool.pending.isEmpty && pool.lanes.length == 1)
    s!"{label}: handoff changed worker identity or ledger"

  disclosureCheck x y z
  let rejected ← negativeCheck H d z
  return (cuts,f.other.length,complete.log.length,rejected)

/-- Executable entry point. The checks use no files, captured
answers, external tables or native decision procedures. -/
def checkAll : IO Unit := do
  requireIV (scheduleOK && testTape.length == 9294 &&
    (testTape.drop 136).take 2 == [0,0] &&
    lookupKey == baseSeed.words.toList ++ [0,0])
    "invalid independent fixture"

  let mut casesChecked := 0
  let mut prefixChecks := 0
  let mut ordinary := 0
  let mut exposures := 0
  let mut futureRejected := 0

  for x in [false,true] do
    for y in [false,true] do
      for z in [false,true] do
        let (cuts,draws,reads,bad) ← checkTable x y z
        casesChecked := casesChecked + 1
        prefixChecks := prefixChecks + cuts
        ordinary := ordinary + draws
        exposures := exposures + reads
        futureRejected := futureRejected + bad

  requireIV (casesChecked == 8 && prefixChecks == 248 &&
    ordinary == 192 && exposures == 208 && futureRejected == 4)
    s!"unexpected totals {casesChecked} {prefixChecks} {ordinary} {exposures} {futureRejected}"

  IO.println s!"PASS {casesChecked} tables and {prefixChecks} boot-prefix checks"
  IO.println s!"PASS {ordinary} ordinary draws and {exposures} ordered exposures"
  IO.println "PASS repeated keys, hidden lanes and exact worker handoff"
  IO.println s!"PASS {futureRejected} future-reply disagreements out of eight tables"

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawChecks

def main : IO Unit := Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawChecks.checkAll
