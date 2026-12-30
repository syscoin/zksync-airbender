import NativeWorkAppDenseMixSchedule

/-! A single public caller on eight synthetic tables. The initial Q
reply determines lane service order. A retry repeats Q, adding an
ordinary step that cannot be charged to the worker clock. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)

deriving instance DecidableEq for Seed
deriving instance DecidableEq for App.DenseDispatch.Input
deriving instance DecidableEq for App.DenseDriver.Report
deriving instance DecidableEq for App.DenseDriver.Signal
deriving instance DecidableEq for App.DenseMix.Notice

private def observe (xs : App.DensePrior.Log) : List (Words × Words) :=
  xs.map fun x => match x with
    | .partialWord k w => (k,[w])
    | .full k d => (k,List.ofFn d)

private def mixSeed (i : Nat) : App.DenseDriver.Spec :=
  ⟨⟨#[BitVec.ofNat 32 i,0,0,0,0,0,0,0]⟩,([0,11,7,11,21][i]?).getD 0⟩

private def ordinaryKey : Words := [9,8,7,6,5,4,3,2]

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
    let oneFirst := hs.any fun r => match r with
      | .regular _ s => s.get 0 == 1
      | _ => false
    let first := if oneFirst then 28 else 26
    let lane := if oneFirst then 1 else 0
    match i with
    | 24 => .worker (.launch (mixSeed 4))
    | 25 => .worker (.worker (.poll 0))
    | 26 => .worker (.worker (.issue 0))
    | 27 => .worker (.worker (.poll 1))
    | 28 => .worker (.worker (.issue 1))
    | 29 => .regular ordinaryKey (by decide)
    | 30 => .worker (.worker (.complete first))
    | 31 => if retry then .regular ordinaryKey (by decide) else .worker (.worker (.publish lane))
    | 32 => if retry then .worker (.worker (.issue 0))
            else .worker (.worker (.complete (if oneFirst then 26 else 28)))
    | 33 => if retry && oneFirst then .regular ordinaryKey (by decide)
            else if retry then .worker (.worker (.complete 30))
            else .worker (.worker (.publish (1-lane)))
    | 34 => if !retry then .worker .join
            else if oneFirst then .worker (.worker (.issue 0)) else .worker (.worker (.publish 0))
    | 35 => .worker (.worker (.complete (if oneFirst then 32 else 28)))
    | 36 => .worker (.worker (.publish (1-lane)))
    | 37 => .worker .join
    | _ => .stop

private def run (x y a : Bool) (fuel : Nat) :=
  let k := App.DenseDispatch.key (mixSeed 4) 0
  let h := fun (u : Words) (i : Fin 8) =>
    if u == ordinaryKey && i.val == 0 && a then 1
    else if u != k then 0
    else if i.val == 0 && x then 4294967295
    else if i.val == 7 && y then 1 else 0
  App.DenseMix.run mixedPolicy fuel App.DenseMix.boot h

private def check (x y a : Bool) : IO (List Nat) := do
  let data := run x y a 38
  let frame := data.value
  let .verify report := frame.cursor.mode | throw (IO.userError "missing fifth join")
  let issued := (App.DenseWorkers.tickets 24 (frame.records.drop 24)).map Prod.fst
  let paid := (frame.records.drop 24).flatMap App.DenseWorkers.finishedAt
  let pushes := (frame.history.reverse.drop 24).filterMap fun r => match r with
    | .worker (.worker (.publish lane _ _)) => some lane
    | _ => none
  let joined := (frame.history.reverse.drop 24).filterMap fun r => match r with
    | .worker (.join best) => some best
    | _ => none
  let expected := if a then
      (if x then [28,26,32] else [28,26])
    else (if x then [26,30,28] else [26,28])
  let extras := if x then [if a then 32 else 30] else []
  let q := if x then 2 else 1
  let qs := App.DenseEightKeys.keys frame.other
  let steps := if x then 38 else 35
  let through := if a then 32 else 30
  let flipped := run (!x) y a 38
  let changed := run x (!y) a 38
  let seen := frame.history.reverse
  let early := flipped.value.history.reverse
  let expectedBest := if x then 1 else 0
  unless report.best == expectedBest && frame.cursor.sid == 4 && frame.live &&
      !App.DenseMix.proceed frame && seen.length == steps &&
      frame.cursor.tick == steps-q && frame.records.length == steps-q &&
      qs == List.replicate q ordinaryKey && App.DenseEightKeys.keys data.log == qs &&
      issued == [26,28] ++ extras && paid == expected &&
      pushes == (if a then [1,0] else [0,1]) && joined == [expectedBest] &&
      frame.history == changed.value.history && observe data.log == observe changed.log &&
      seen.take through == early.take through &&
      seen[through]? != early[through]? &&
      seen.take 29 == (run x y (!a) 38).value.history.reverse.take 29 &&
      (run x y a (steps-1)).value.history.length == steps-1 &&
      (run x y a 48).value.history == frame.history do
    throw (IO.userError s!"ticket, winner, public history or stop mismatch at {x} {y} {a}")
  -- Deliberately consult a hidden bit only in the negative control.
  let premature := if a != x then 28 else 26
  return [issued.length,paid.length,pushes.length,qs.length,joined.length,
    if paid.head? != some premature then 1 else 0]

def main : IO Unit := do
  let mut totals := List.replicate 6 0
  for x in [false,true] do
    for y in [false,true] do
      for a in [false,true] do
        totals := List.zipWith (· + ·) totals (← check x y a)
  unless totals == [20,20,16,12,8,4] do throw (IO.userError s!"counts {totals}")
  IO.println "PASS eight tables, 20 tickets, 20 completions, 16 publications, 12 ordinary reads, 8 joins"
  IO.println "PASS hidden high word, delayed pass, reversed completion order and four premature disagreements"
