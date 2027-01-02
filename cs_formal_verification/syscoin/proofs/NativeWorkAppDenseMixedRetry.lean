import NativeWorkAppDenseDrawBoot
import NativeWorkAppDenseSerial

/-!
Autonomous serial work in the mixed interpreter.

The route selects its launch specification from the public history
at a fixed cut. Subsequent commands use the newest public notice.
The endpoint is a proof parameter and is never an input to the policy.

The successful-run equation retains the complete observation stream,
the chronological low-word exposures and the winning full digest.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixedRetry

open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open NativeWorkSchedule (limit)
open DenseDispatch (Oracle key)
open DenseDriver (Spec Controller Choice Node Exposure)
open DenseMix (Frame Notice Policy Instruction)
open DenseDrawBoot (continueWith)

attribute [local irreducible] Blake.hashes Statement.hash
attribute [local irreducible] DenseDispatch.concrete DenseMix.run
attribute [local irreducible] DenseCascade.program DenseAbsorbs.plan

variable {m : Nat}

/-- The prior policy runs until the public cut. The job specification
may depend on every public reply delivered up to that cut. -/
structure Route (m : Nat) where
  prior : Policy m
  cut : Nat
  tick : Nat
  job : List Notice → Spec
  later : Policy m

/-- Only the public issue nonce, completion ticket and pass flag
are needed during the serial search. -/
def Route.respond (r : Route m) : Policy m
  | .worker (.launch _) :: _ =>
      .worker (.worker (.issue 0))
  | .worker (.worker (.issue _ i)) :: _ =>
      .worker (.worker (.complete (DenseSerial.ticket r.tick i)))
  | .worker (.worker (.complete _ _ true)) :: _ =>
      .worker .join
  | .worker (.worker (.complete t _ false)) :: _ =>
      if t + 2 < DenseSerial.ticket r.tick limit then
        .worker (.worker (.issue 0))
      else .stop
  | .worker (.join _) :: _ =>
      .worker .digest
  | .worker (.digest _) :: _ =>
      .worker .report
  | hs => r.later hs

/-- Once the cut has been crossed, checking that fact requires
inspecting at most cut+1 list cells. -/
def Route.policy (r : Route m) : Policy m := fun hs =>
  if (hs[r.cut]?).isSome then r.respond hs
  else if hs.length = r.cut then .worker (.launch (r.job hs))
  else r.prior hs

theorem Route.early (r : Route m) (hs : List Notice)
    (h : hs.length < r.cut) :
    r.policy hs = r.prior hs := by
  rw [Route.policy,List.getElem?_eq_none h.le]
  simp [Nat.ne_of_lt h]

theorem Route.beginning (r : Route m) (hs : List Notice)
    (h : hs.length = r.cut) :
    r.policy hs = .worker (.launch (r.job hs)) := by
  rw [Route.policy,List.getElem?_eq_none h.le]
  simp [h]

theorem Route.past (r : Route m) (hs : List Notice)
    (h : r.cut < hs.length) :
    r.policy hs = r.respond hs := by
  rw [Route.policy,List.getElem?_eq_getElem h]
  rfl

/-- Prefix an exposure list to an actual mixed-interpreter result. -/
def pay (xs : DensePrior.Log) (z : DenseJournal.Entry Frame) : DenseJournal.Entry Frame :=
  ⟨z.value,xs ++ z.log⟩

theorem pay_pay (xs ys : DensePrior.Log) (z : DenseJournal.Entry Frame) :
    pay xs (pay ys z) = pay (xs ++ ys) z := by
  simp only [pay,List.append_assoc]

def probe (H : Oracle) (c : Spec) (i : Nat) : Exposure :=
  .partialWord (key c i) (H (key c i) 0)

def probes (H : Oracle) (c : Spec) (count : Nat) : DensePrior.Log :=
  (List.range count).map (probe H c)

def jobLog (H : Oracle) (c : Spec) (n : Nat) : DensePrior.Log :=
  probes H c (n+1) ++ [.full (key c n) (H (key c n))]

theorem probes_succ (H : Oracle) (c : Spec) (i : Nat) :
    probes H c (i+1) = probes H c i ++ [probe H c i] := by
  simp only [probes,List.range_succ,List.map_append,List.map_singleton]

theorem probe_count (H : Oracle) (c : Spec) (i : Nat) :
    (probes H c i).length = i := by
  simp only [probes,List.length_map,List.length_range]

theorem exposure_order (H : Oracle) (c : Spec) (n : Nat) :
    (jobLog H c n).filterMap DenseCharges.shortKey =
      (List.range (n+1)).map (key c) ∧
    (jobLog H c n).filterMap DenseCharges.longKey = [key c n] := by
  have aux (xs : List Nat) :
      (xs.map (probe H c)).filterMap DenseCharges.shortKey =
        xs.map (key c) ∧
      (xs.map (probe H c)).filterMap DenseCharges.longKey = [] := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons i xs ih =>
      exact ⟨congrArg (fun ys => key c i :: ys) ih.1,ih.2⟩
  obtain ⟨a,b⟩ := aux (List.range (n+1))
  simp only [jobLog,probes,List.filterMap_append,a,b]
  exact ⟨List.append_nil _,rfl⟩

theorem exposure_counts (H : Oracle) (c : Spec) (n : Nat) :
    ((jobLog H c n).filterMap DenseCharges.shortKey).length = n+1 ∧
    ((jobLog H c n).filterMap DenseCharges.longKey).length = 1 ∧
    (jobLog H c n).length = n+2 := by
  obtain ⟨a,b⟩ := exposure_order H c n
  rw [a,b,List.length_map,List.length_range,jobLog,List.length_append,
    probe_count]
  exact ⟨rfl,rfl,rfl⟩

/-- Expected public notices after launch and i completed attempts.
Completion words are masked exactly as in DenseMix.publicSignal. -/
def notices (H : Oracle) (c : Spec) (t : Nat)
    (hs : List Notice) : Nat → List Notice
  | 0 => .worker (.launch c) :: hs
  | i+1 =>
    .worker (.worker (.complete (DenseSerial.ticket t i) 0 (DenseSerial.passes H c i))) ::
    .worker (.worker (.issue 0 i)) ::
    notices H c t hs i

/-- Expected audit records, including the private word in each packet. -/
def records (H : Oracle) (c : Spec) (t sid : Nat)
    (os : List Observation) : Nat → List Observation
  | 0 => os ++ [.start sid]
  | i+1 =>
    let w := H (key c i) 0
    (records H c t sid os i ++
      [.work (.probe sid (DenseSerial.packet c i w))]) ++
      [.work (.complete (DenseSerial.ticket t i))]

theorem notices_length (H : Oracle) (c : Spec) (t : Nat)
    (hs : List Notice) (i : Nat) :
    (notices H c t hs i).length = hs.length + 2*i + 1 := by
  induction i with
  | zero => simp [notices]
  | succ i ih =>
    rw [notices,List.length_cons,List.length_cons,ih]
    omega

theorem records_length (H : Oracle) (c : Spec) (t sid : Nat)
    (os : List Observation) (i : Nat) :
    (records H c t sid os i).length = os.length + 2*i + 1 := by
  induction i with
  | zero => simp [records]
  | succ i ih =>
    simp only [records,List.length_append,List.length_cons,
      List.length_nil,ih]
    omega

def active (H : Oracle) (c : Spec) (t sid : Nat) (f : Frame)
    (i : Nat) (pool : DenseWorkers.Pool) : Frame :=
  ⟨⟨DenseSerial.ticket t i,sid,.live c pool⟩,
    notices H c t f.history i,
    records H c t sid f.records i,f.other,true⟩

def result (H : Oracle) (c : Spec) (t sid : Nat)
    (f : Frame) (n : Nat) : Frame :=
  let r := DenseDriver.summary c (DenseSerial.winner n)
  let d := List.ofFn (H (key c n))
  ⟨⟨DenseSerial.ticket t (n+1)+3,sid+1,.idle⟩,
    .worker (.report r) :: .worker (.digest d) :: .worker (.join n) ::
      notices H c t f.history (n+1),
    ((records H c t sid f.records (n+1) ++ [.event (2*sid)]) ++
      [.digest (2*sid) d]) ++ [.event (2*sid+1)],
    f.other,true⟩

theorem result_cursor (H : Oracle) (c : Spec) (t sid : Nat)
    (f : Frame) (n : Nat) :
    (result H c t sid f n).cursor = ⟨t+2*n+6,sid+1,.idle⟩ := by
  have h : DenseSerial.ticket t (n+1) + 3 = t + 2*n + 6 := by
    unfold DenseSerial.ticket
    omega
  simp only [result,h]

theorem result_sizes (H : Oracle) (c : Spec) (t sid : Nat)
    (f : Frame) (n : Nat) :
    (result H c t sid f n).history.length =
      f.history.length + (2*n+6) ∧
    (result H c t sid f n).records.length =
      f.records.length + (2*n+6) := by
  simp only [result,List.length_cons,List.length_append,
    List.length_nil,notices_length,records_length]
  omega

variable {H : Oracle} {c : Spec} {n i : Nat}

/-- The next attempt is enabled by launch or by the preceding miss.
The proof of eligibility uses DenseSerial.EndAt, while the policy does not. -/
theorem issue_choice (r : Route m) (f : Frame)
    (cut : f.history.length = r.cut)
    (endpoint : DenseSerial.EndAt H c n) (won : n < limit) (le : i ≤ n) :
    r.policy (notices H c r.tick f.history i) =
      .worker (.worker (.issue 0)) := by
  have long : r.cut < (notices H c r.tick f.history i).length := by
    rw [notices_length,cut]
    omega
  rw [r.past _ long]
  cases i with
  | zero => rfl
  | succ i =>
    have bad := endpoint.missed i (by omega)
    have room : DenseSerial.ticket r.tick i + 2 < DenseSerial.ticket r.tick limit := by
      unfold DenseSerial.ticket
      omega
    simp only [notices,bad,Route.respond,room,↓reduceIte]

/-- One actual issue and its matching completion consume two worker
ticks and expose exactly one low word. -/
theorem attempt (r : Route m) (f : Frame) (sid : Nat)
    (cut : f.history.length = r.cut)
    (bits : c.bits ≤ 16)
    (endpoint : DenseSerial.EndAt H c n) (won : n < limit)
    (le : i ≤ n) (fuel : Nat) :
    DenseMix.run r.policy (fuel+2)
      (active H c r.tick sid f i (DenseSerial.waiting c i)) H =
    pay [probe H c i]
      (DenseMix.run r.policy fuel
        (active H c r.tick sid f (i+1)
          (if DenseSerial.passes H c i then DenseSerial.winner i else DenseSerial.waiting c (i+1))) H) := by
  have room : i < limit := lt_of_le_of_lt le won
  let x := active H c r.tick sid f i (DenseSerial.waiting c i)
  let u := DenseSerial.issue c sid i (DenseSerial.ticket r.tick i)
  let y := continueWith H x u
  have first : r.policy x.history =
      .worker (.worker (.issue 0)) :=
    issue_choice r f cut endpoint won le
  have long : r.cut < y.history.length := by
    change r.cut <
      (Notice.worker (.worker (.issue 0 i)) ::
        notices H c r.tick f.history i).length
    rw [List.length_cons,notices_length,cut]
    omega
  have second : r.policy y.history =
      .worker (.worker (.complete (DenseSerial.ticket r.tick i))) :=
    r.past y.history long
  have a := DenseDrawBoot.step (q := r.policy) (f := x)
    (node := u) H (fuel+1) rfl first
    (DenseSerial.reserve bits room sid (DenseSerial.ticket r.tick i))
  have b := DenseDrawBoot.step (q := r.policy) (f := y)
    H fuel rfl second
    (DenseSerial.deliver bits room sid (DenseSerial.ticket r.tick i)
      (H (key c i) 0))
  exact a.trans (congrArg (pay [probe H c i]) b)

/-- Every proper prefix ending before the winning issue is the exact
increasing sequence of failed probes. The remaining fuel is arbitrary. -/
theorem retries (r : Route m) (f : Frame) (sid : Nat)
    (cut : f.history.length = r.cut)
    (cur : f.cursor = ⟨r.tick,sid,.idle⟩)
    (live : f.live = true)
    (job : r.job f.history = c)
    (bits : c.bits ≤ 16)
    (endpoint : DenseSerial.EndAt H c n) (won : n < limit)
    (i fuel : Nat) (le : i ≤ n) :
    DenseMix.run r.policy (fuel+(2*i+1)) f H =
      pay (probes H c i)
        (DenseMix.run r.policy fuel
          (active H c r.tick sid f i (DenseSerial.waiting c i)) H) := by
  induction i generalizing fuel with
  | zero =>
    have go : DenseMix.proceed f = true := by
      rw [DenseMix.proceed,live,cur]
      rfl
    have cmd : r.policy f.history = .worker (.launch c) := by
      rw [r.beginning f.history cut,job]
    have launch : DenseDriver.next f.cursor (.launch c) =
        some (.skip
          ⟨⟨DenseSerial.ticket r.tick 0,sid,.live c (DenseSerial.waiting c 0)⟩,
            .launch c,.start sid⟩) := by
      rw [cur]
      exact DenseSerial.launch bits r.tick sid
    exact DenseDrawBoot.step (q := r.policy) (f := f)
      H fuel go cmd launch
  | succ i ih =>
    have lt : i < n := by omega
    have bad := endpoint.missed i lt
    have run := attempt r f sid cut bits endpoint won
      (i := i) lt.le fuel
    rw [bad,ite_eq_right (by decide : ¬ false = true)] at run
    have pre := ih (fuel+2) lt.le
    have eq := pre.trans (congrArg (pay (probes H c i)) run)
    rw [pay_pay,← probes_succ] at eq
    rw [show fuel + (2*(i+1)+1) = fuel+2+(2*i+1) by omega]
    exact eq

/-- Join, verify the same key through the shared table, and report.
The strict sid bound is needed because DenseMix stops at join five. -/
theorem finalize (r : Route m) (f : Frame) (sid : Nat)
    (cut : f.history.length = r.cut)
    (early : sid < 4)
    (won : n < limit) (hit : DenseSerial.passes H c n = true)
    (fuel : Nat) :
    DenseMix.run r.policy (fuel+3)
      (active H c r.tick sid f (n+1) (DenseSerial.winner n)) H =
      pay [.full (key c n) (H (key c n))]
        (DenseMix.run r.policy fuel (result H c r.tick sid f n) H) := by
  let t := DenseSerial.ticket r.tick (n+1)
  let x := active H c r.tick sid f (n+1) (DenseSerial.winner n)
  let rep := DenseDriver.summary c (DenseSerial.winner n)
  let j : Node :=
    .skip ⟨⟨t+1,sid,.verify rep⟩,.join n,.event (2*sid)⟩
  let y := continueWith H x j
  let v : Node :=
    .verify (key c n) (DenseDriver.digest ⟨t+1,sid,.verify rep⟩ rep)
  let d := List.ofFn (H (key c n))
  let z := continueWith H y
    (.skip ⟨⟨t+2,sid,.publish rep d⟩,
      .digest d,.digest (2*sid) d⟩)
  have lx : r.cut < x.history.length := by
    change r.cut < (notices H c r.tick f.history (n+1)).length
    rw [notices_length,cut]
    omega
  have ly : r.cut < y.history.length := Nat.lt_succ_of_lt lx
  have lz : r.cut < z.history.length := Nat.lt_succ_of_lt ly
  have cj : r.policy x.history = .worker .join := by
    rw [r.past x.history lx]
    change r.respond (notices H c r.tick f.history (n+1)) = _
    simp only [notices,hit,Route.respond]
  have cd : r.policy y.history = .worker .digest :=
    r.past y.history ly
  have cr : r.policy z.history = .worker .report :=
    r.past z.history lz
  have gy : DenseMix.proceed y = true := by
    have ne : (sid == 4) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    exact congrArg (fun b : Bool => true && !b) ne
  have publish : continueWith H y v = z := by
    have good : HashRead.passes (H (key c n) 0) rep.cfg.bits = true :=
      hit
    simp only [v,z,d,continueWith,Node.run,DenseDriver.digest,
      good,↓reduceIte]
  have nextReport : DenseDriver.next z.cursor .report =
      some (.skip ⟨⟨t+3,sid+1,.idle⟩,.report rep,
        .event (2*sid+1)⟩) := rfl
  have a := DenseDrawBoot.step (q := r.policy) (f := x)
    (node := j) H (fuel+2) rfl cj (DenseSerial.join won c sid t)
  have b := DenseDrawBoot.step (q := r.policy) (f := y)
    (node := v) H (fuel+1) gy cd rfl
  have e := DenseDrawBoot.step (q := r.policy) (f := z)
    H fuel rfl cr nextReport
  rw [publish] at b
  exact a.trans
    (b.trans (congrArg (pay [.full (key c n) (H (key c n))]) e))

/-- The complete successful serial segment with a free fuel suffix.
Its policy has no endpoint, table, expected digest or expected count
among its arguments. -/
theorem serial (r : Route m) (f : Frame) (sid : Nat)
    (cut : f.history.length = r.cut)
    (cur : f.cursor = ⟨r.tick,sid,.idle⟩)
    (live : f.live = true)
    (job : r.job f.history = c)
    (width : 0 < c.bits ∧ c.bits ≤ 16)
    (early : sid < 4)
    (endpoint : DenseSerial.EndAt H c n) (won : n < limit)
    (fuel : Nat) :
    DenseMix.run r.policy (fuel+(2*n+6)) f H =
      pay (jobLog H c n)
        (DenseMix.run r.policy fuel (result H c r.tick sid f n) H) := by
  have hit := endpoint.hit won
  have pre := retries r f sid cut cur live job width.2
    endpoint won n (fuel+5) (le_refl n)
  have last := attempt r f sid cut width.2 endpoint won
    (i := n) (le_refl n) (fuel+3)
  rw [hit,ite_eq_left rfl] at last
  have finish := finalize r f sid cut early won hit fuel
  have a := pre.trans (congrArg (pay (probes H c n)) last)
  have b := a.trans
    (congrArg (fun z => pay (probes H c n) (pay [probe H c n] z))
      finish)
  rw [pay_pay,pay_pay,← probes_succ] at b
  rw [show fuel + (2*n+6) = fuel+5+(2*n+1) by omega]
  exact b

/-- Exact-fuel version. The terminal frame is still live, so the
next mixed instruction can be supplied by a continuation. -/
theorem successful (r : Route m) (f : Frame) (sid : Nat)
    (cut : f.history.length = r.cut)
    (cur : f.cursor = ⟨r.tick,sid,.idle⟩)
    (live : f.live = true)
    (job : r.job f.history = c)
    (width : 0 < c.bits ∧ c.bits ≤ 16)
    (early : sid < 4)
    (endpoint : DenseSerial.EndAt H c n) (won : n < limit) :
    DenseMix.run r.policy (2*n+6) f H =
      ⟨result H c r.tick sid f n,jobLog H c n⟩ := by
  have h := serial r f sid cut cur live job width early endpoint won 0
  rw [Nat.zero_add,DenseMix.run,DenseJournal.fixed,pay,List.append_nil] at h
  exact h

/-- Standalone entry point from an arbitrary live idle frame.
The cut and clock are independent of the oracle's future answers. -/
def caller (m t : Nat) (f : Frame) (c : Spec)
    (later : Policy m) : Route m :=
  ⟨fun _ => .stop,f.history.length,t,fun _ => c,later⟩

theorem retry_loop (m t sid : Nat) (f : Frame) (c : Spec)
    (later : Policy m) (H : Oracle) (n : Nat)
    (cur : f.cursor = ⟨t,sid,.idle⟩)
    (live : f.live = true)
    (width : 0 < c.bits ∧ c.bits ≤ 16)
    (early : sid < 4)
    (endpoint : DenseSerial.EndAt H c n) (won : n < limit) :
    let y := DenseMix.run (caller m t f c later).policy (2*n+6) f H
    y.value.cursor = ⟨t+2*n+6,sid+1,.idle⟩ ∧
    y.value.live = true ∧
    y.value.other = f.other ∧
    y.log = jobLog H c n ∧
    (y.log.filterMap DenseCharges.shortKey).length = n+1 ∧
    y.log.filterMap DenseCharges.longKey = [key c n] ∧
    y.value.history =
      .worker (.report (DenseDriver.summary c (DenseSerial.winner n))) ::
      .worker (.digest (List.ofFn (H (key c n)))) ::
      .worker (.join n) :: notices H c t f.history (n+1) ∧
    y.value.records =
      ((records H c t sid f.records (n+1) ++ [.event (2*sid)]) ++
        [.digest (2*sid) (List.ofFn (H (key c n)))]) ++
        [.event (2*sid+1)] := by
  intro y
  have h := successful (caller m t f c later) f sid rfl
    cur live rfl width early endpoint won
  dsimp only [y]
  rw [h]
  exact ⟨result_cursor H c t sid f n,rfl,rfl,rfl,
    (exposure_counts H c n).1,(exposure_order H c n).2,rfl,rfl⟩

theorem next_frame (p : Policy m) (f : Frame) (H : Oracle) (k : Nat)
    (go : DenseMix.proceed f = true) :
    DenseMix.run p (k+1) f H =
      pay (DenseMix.advance f (p f.history) H).log
        (DenseMix.run p k (DenseMix.advance f (p f.history) H).value H) := by
  rw [DenseMix.run,ite_eq_left go]
  rfl

theorem initial_live (p : Policy m) (k : Nat) (f : Frame) (H : Oracle)
    (go : DenseMix.proceed (DenseMix.run p k f H).value = true) :
    DenseMix.proceed f = true := by
  by_contra no
  cases k with
  | zero =>
    rw [DenseMix.run] at go
    exact no go
  | succ k =>
    rw [DenseMix.run,ite_eq_right no] at go
    exact no go

theorem advance_length (f : Frame) (a : Instruction m) (H : Oracle)
    (ok : DenseMix.proceed (DenseMix.advance f a H).value = true) :
    (DenseMix.advance f a H).value.history.length =
      f.history.length + 1 := by
  cases a with
  | regular k len => rfl
  | stop =>
    change false = true at ok
    contradiction
  | worker a =>
    cases h : DenseDriver.next f.cursor a with
    | none =>
      change DenseMix.proceed
        (DenseMix.worker f
          (DenseDriver.run H (fun _ => some a) 1 f.cursor [])) = true at ok
      cases mode : f.cursor.mode <;>
        simp [DenseMix.proceed,DenseMix.worker,DenseDriver.run,mode,h] at ok
    | some node =>
      have one := DenseSerial.step H (ctl := fun _ => some a)
        (pre := []) (cmd := a) rfl h 0
      change
        ((DenseDriver.run H (fun _ => some a) 1 f.cursor []).signals.map
          DenseMix.publicSignal ++ f.history).length =
          f.history.length + 1
      rw [one]
      rfl

/-- A successful prior prefix may be followed by a new public policy
without changing any earlier reply or exposure. -/
theorem splice (r : Route m) (H : Oracle) (j k : Nat) (f : Frame)
    (cut : f.history.length + j = r.cut)
    (ok : DenseMix.proceed (DenseMix.run r.prior j f H).value = true) :
    (DenseMix.run r.prior j f H).value.history.length = r.cut ∧
    DenseMix.run r.policy (k+j) f H =
      pay (DenseMix.run r.prior j f H).log
        (DenseMix.run r.policy k (DenseMix.run r.prior j f H).value H) := by
  induction j generalizing f with
  | zero =>
    rw [DenseMix.run]
    exact ⟨cut, rfl⟩
  | succ j ih =>
    have go := initial_live r.prior (j+1) f H ok
    rw [next_frame _ _ _ _ go] at ok ⊢
    let d := DenseMix.advance f (r.prior f.history) H
    change DenseMix.proceed (DenseMix.run r.prior j d.value H).value = true at ok
    have step := advance_length f (r.prior f.history) H
      (initial_live r.prior j d.value H ok)
    have pos : d.value.history.length + j = r.cut := by
      unfold d
      rw [step]
      omega
    obtain ⟨len, run⟩ := ih d.value pos ok
    refine ⟨len, ?_⟩
    rw [Nat.add_succ,next_frame _ _ _ _ go,r.early f.history (by omega)]
    change pay d.log (DenseMix.run r.policy (k+j) d.value H) = _
    rw [run,pay_pay]
    rfl


#print axioms Route.early
#print axioms Route.beginning
#print axioms Route.past
#print axioms pay_pay
#print axioms probes_succ
#print axioms probe_count
#print axioms exposure_order
#print axioms exposure_counts
#print axioms notices_length
#print axioms records_length
#print axioms result_cursor
#print axioms result_sizes
#print axioms issue_choice
#print axioms attempt
#print axioms retries
#print axioms finalize
#print axioms serial
#print axioms successful
#print axioms retry_loop
#print axioms next_frame
#print axioms initial_live
#print axioms advance_length
#print axioms splice

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixedRetry
