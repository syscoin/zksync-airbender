import NativeWorkAppDenseSerial

/-!
All-table run equation for one serial search from an arbitrary idle
tick and search id. Both the miss prefix and final read are outputs.
The extra unit of fuel observes the public stop after the last command.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Run
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle Input key low high)
open DenseDriver (Spec Cursor Choice Signal Controller Node Exposure Result Reason run prepend)
open DenseSerial

def afterPair (H : Oracle) (c : Spec) (i t : Nat) (pre : List Signal) : List Signal :=
  .worker (.complete t (H (key c i) 0) (passes H c i)) :: .worker (.issue 0 i) :: pre

def addPair (H : Oracle) (c : Spec) (sid i t : Nat) (z : Result) : Result :=
  let w := H (key c i) 0
  {z with signals := .worker (.issue 0 i) :: .worker (.complete t w (passes H c i)) :: z.signals
          records := .work (.probe sid (packet c i w)) :: .work (.complete t) :: z.records
          reads := .partialWord (key c i) w :: z.reads}

def following (H : Oracle) (c : Spec) (i : Nat) :=
  if passes H c i then winner i else waiting c (i+1)

variable {c : Spec} {i start sid n : Nat} {pre : List Signal} {H : Oracle}

theorem pair (bits : c.bits ≤ 16) (lt : i < limit)
    (go : pick c start pre = some (.worker (.issue 0))) (m : Nat) :
    run H (pick c start) (m+2) ⟨ticket start i,sid,.live c (waiting c i)⟩ pre =
      addPair H c sid i (ticket start i)
        (run H (pick c start) m ⟨ticket start (i+1),sid,.live c (following H c i)⟩
          (afterPair H c i (ticket start i) pre)) := by
  have advance : ticket start (i+1) = ticket start i + 2 := by unfold ticket; omega
  rw [step H go (reserve bits lt _ _)]
  have again : pick c start (.worker (.issue 0 i) :: pre) =
      some (.worker (.complete (ticket start i))) := rfl
  simp only [issue,Node.run]
  rw [step H again (deliver bits lt _ _ _),advance]
  rfl

def success (H : Oracle) (c : Spec) (start sid i : Nat) : Result :=
  let r := DenseDriver.summary c (winner i)
  let d := H (key c i)
  {state := ⟨ticket start (i+1) + 3,sid+1,.idle⟩
   reason := .stopped
   signals := [.join i,.digest (List.ofFn d),.report r]
   records := [.event (2*sid),.digest (2*sid) (List.ofFn d),.event (2*sid+1)]
   reads := [.full (key c i) d]}

theorem finalize (lt : i < limit) (hit : passes H c i = true)
    (go : pick c start pre = some .join) (m : Nat) :
    run H (pick c start) (m+4) ⟨ticket start (i+1),sid,.live c (winner i)⟩ pre =
      success H c start sid i := by
  rw [step H go (DenseSerial.join lt _ _ _)]
  unfold passes at hit
  simp only [Node.run,run,pick,DenseDriver.next,DenseDriver.digest,
    DenseDriver.summary,winner,hit,↓reduceIte]
  rfl

def ending (H : Oracle) (c : Spec) (start sid n : Nat) : Result :=
  if n < limit then
    addPair H c sid n (ticket start n) (success H c start sid n)
  else {state := ⟨ticket start n,sid,.live c (waiting c n)⟩,reason := .stopped}

/-- Prepend exactly the failed probes in increasing physical nonce order. -/
def prefixOf (H : Oracle) (c : Spec) (start sid : Nat) (z : Result) : Nat → Nat → Result
  | _,0 => z
  | i,r+1 => addPair H c sid i (ticket start i) (prefixOf H c start sid z (i+1) r)

def choose (i : Nat) : Option Choice :=
  if i < limit then some (.worker (.issue 0)) else none

theorem after_miss (bad : passes H c i = false) (start : Nat) (pre : List Signal) :
    pick c start (afterPair H c i (ticket start i) pre) = choose (i+1) := by
  have eq : ticket start i + 2 < ticket start limit ↔ i + 1 < limit := by
    unfold ticket
    omega
  simp only [afterPair,bad,pick,eq,choose]

def tailCost (n : Nat) := if n < limit then 6 else 1

theorem at_end (bits : c.bits ≤ 16) (endAt : EndAt H c n)
    (go : pick c start pre = choose n) {fuel : Nat} (enough : tailCost n ≤ fuel) :
    run H (pick c start) fuel ⟨ticket start n,sid,.live c (waiting c n)⟩ pre =
      ending H c start sid n := by
  by_cases ok : n < limit
  · rw [tailCost,ite_eq_left ok] at enough
    have hit := endAt.hit ok
    rw [choose,ite_eq_left ok] at go
    obtain ⟨m,rfl⟩ : ∃ m, fuel = m+4+2 := ⟨fuel-6,by omega⟩
    rw [ending,ite_eq_left ok,pair bits ok go,following,hit,ite_eq_left rfl]
    have won : pick c start (afterPair H c n (ticket start n) pre) = some .join := by
      simp only [afterPair,hit,pick]
    rw [finalize ok hit won]
  · rw [tailCost,ite_eq_right ok] at enough
    rw [choose,ite_eq_right ok] at go
    obtain ⟨m,rfl⟩ : ∃ m, fuel = m+1 := ⟨fuel-1,by omega⟩
    simp only [run,go,ending,ok,↓reduceIte]

theorem iterate (bits : c.bits ≤ 16) (endAt : EndAt H c n)
    (go : pick c start pre = choose i) {left fuel : Nat}
    (remaining : i + left = n) (enough : 2*left + tailCost n ≤ fuel) :
    run H (pick c start) fuel ⟨ticket start i,sid,.live c (waiting c i)⟩ pre =
      prefixOf H c start sid (ending H c start sid n) i left := by
  induction left generalizing i pre fuel with
  | zero =>
    simp only [Nat.add_zero] at remaining
    subst i
    exact at_end bits endAt go (by omega)
  | succ r ih =>
    have lt : i < n := by omega
    have room := lt.trans_le endAt.bounded
    have bad := endAt.missed i lt
    rw [choose,ite_eq_left room] at go
    obtain ⟨m,rfl⟩ : ∃ m, fuel = m+2 := ⟨fuel-2,by omega⟩
    rw [pair bits room go,following,bad,ite_eq_right (by decide : ¬ false = true),
      ih (after_miss bad start pre) (by omega) (by omega),prefixOf]

def expected (H : Oracle) (c : Spec) (start sid n : Nat) : Result :=
  let z := prefixOf H c start sid (ending H c start sid n) 0 n
  {z with signals := .launch c :: z.signals, records := .start sid :: z.records}

def fuelBound := 2 * limit + 5

theorem sufficient (le : n ≤ limit) : 1 + 2*n + tailCost n ≤ fuelBound := by
  unfold fuelBound tailCost
  split <;> omega

theorem search (bits : c.bits ≤ 16) (endAt : EndAt H c n)
    {fuel : Nat} (enough : 1 + 2*n + tailCost n ≤ fuel) (start sid : Nat) :
    run H (pick c start) fuel ⟨start,sid,.idle⟩ [] = expected H c start sid n := by
  obtain ⟨m,rfl⟩ : ∃ m, fuel = m+1 := ⟨fuel-1,by omega⟩
  have go : pick c start [.launch c] = choose 0 := by
    rw [choose,ite_eq_left (by decide : 0 < limit)]
    rfl
  have first : pick c start [] = some (.launch c) := rfl
  rw [step H first (launch bits start sid)]
  simp only [Node.run]
  rw [iterate bits endAt go (Nat.zero_add n) (by omega)]
  rfl

theorem all_tables (bits : c.bits ≤ 16) (H : Oracle) (start sid : Nat) :
    ∃ n, EndAt H c n ∧
      run H (pick c start) fuelBound ⟨start,sid,.idle⟩ [] = expected H c start sid n := by
  obtain ⟨n,endAt,_⟩ := endpoint H c
  exact ⟨n,endAt,search bits endAt (sufficient endAt.bounded) start sid⟩

theorem prefix_state (H : Oracle) (c : Spec) (start sid : Nat) (z : Result) (i r : Nat) :
    (prefixOf H c start sid z i r).state = z.state ∧
    (prefixOf H c start sid z i r).reason = z.reason ∧
    (prefixOf H c start sid z i r).records.length = 2*r + z.records.length ∧
    (prefixOf H c start sid z i r).reads.length = r + z.reads.length := by
  induction r generalizing i with
  | zero => simp [prefixOf]
  | succ r ih =>
    obtain ⟨a,b,d,e⟩ := ih (i+1)
    simp only [prefixOf,addPair,a,b,d,e,List.length_cons,true_and]
    omega

theorem stopped (H : Oracle) (c : Spec) (start sid n : Nat) :
    let z := expected H c start sid n
    z.reason = .stopped ∧
    if n < limit then
      z.state = ⟨ticket start (n+1) + 3,sid+1,.idle⟩ ∧
      z.records.length = 2*n+6 ∧ z.reads.length = n+2
    else
      z.state = ⟨ticket start n,sid,.live c (waiting c n)⟩ ∧
      z.records.length = 2*n+1 ∧ z.reads.length = n := by
  obtain ⟨a,b,d,e⟩ := prefix_state H c start sid (ending H c start sid n) 0 n
  simp only [expected,a,b,d,e,List.length_cons]
  by_cases lt : n < limit <;>
    simp [ending,lt,addPair,success]

#print axioms pair
#print axioms finalize
#print axioms after_miss
#print axioms at_end
#print axioms iterate
#print axioms sufficient
#print axioms search
#print axioms all_tables
#print axioms prefix_state
#print axioms stopped

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Run
