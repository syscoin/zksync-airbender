import NativeWorkTerminalReturn
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseSerialMass
import NativeWorkAppDenseSerialRun
import NativeWorkAppDenseDriver
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseCaller
import NativeWorkProbePacket
import NativeWorkStartWire
import NativeWorkFirstExternal
import NativeWorkFirstJoint
import NativeWorkFirstAdaptive
import NativeWorkAppDenseVisitLabels
import NativeWorkReducedLimits
import NativeWorkReducedCapture
import NativeWorkWorkerRecords
import NativeWorkEventWire
import NativeWorkObservationWire
import NativeWorkObservedSequence
import NativeWorkWidths
import NativeWorkReservation
import NativeWorkSlots
import NativeWorkMatches
import NativeWorkDispatch
import NativeWorkCounters
import NativeWorkSchedule
import NativeWorkMemoryTail
import NativeWorkAppDenseSpill
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseSerial
import NativeWorkHashRead

/-!
FF09 v33. Lean 4.35.0. Source revision 0c189d12d43c9d8d3cfb9b9271b44e71c23b0427.
F9PC-1 field 20 in parent_capture_test.patch, prover_pipeline/src/work_schedule.rs,
common_constants/src/circuit_families.rs and the delegation_types modules,
transcript/src/pow.rs and pow/audit/packets.rs.

The checks below are additional checks on the same data. A terminal return alone
does not certify them. Program IDs and start IDs are occurrence indices. The
physical scan is global, so overlapping jobs need no permutation of the wire.
The model measures storage in observation slots and encoded bytes. There is no
change to the reservation, security ledger or capture parameters.
-/

set_option autoImplicit false
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ParentDemand
open NativeChain
open NC4.Sidecar (Word Words)
open V33.Guest (Buf Batch)
open Ledger.NativeAdaptiveOracle.WorkStops
open CPU CPU.Bridge.Sequence
open Observed (Observation StartRow Capture)
open ReducedReader.BankReadback.ParentCapture
open ReducedReader.BankReadback.ParentCapture.ReducedLimits
open Ledger.NativeWorkSchedule.Counters (Width Counts delta tally)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App

variable {α : Type}

theorem sum_perm {xs ys : List α} (p : xs.Perm ys) (g : α → Nat) :
    total g xs = total g ys := (p.map g).sum_eq

theorem sum_map {β : Type} (f : α → β) (g : β → Nat) (xs : List α) :
    total g (xs.map f) = total (fun a => g (f a)) xs := by
  simp only [total,List.map_map,Function.comp_def]

def unitCost (_ : Nat) : Nat := 1
def atBits (w b : Nat) := if b = w then 1 else 0
def wide (b : Nat) := if 16 < b then 1 else 0

theorem units (xs : List α) (f : α → Nat) :
    total (fun x => unitCost (f x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total_cons,ih,List.length_cons]; exact Nat.add_comm _ _

/-! ## Reconstruct program demands

One lookup for each result slot, including a zero-width lookup. WHIR entries
are extracted from the physical width column in actual occurrence order.
The last field of field 20 is a lane index, never a nonce.
-/

namespace Route

abbrev Row := Words × StartRow
def width (r : Row) := r.2.bits
def lookup (k : Matches.Key) := (table .ff09 k.1).work

def tag : Kind → Nat × Nat
  | .add_sub_lui_auipc_mop => (1,1)
  | .jump_branch_slt => (1,2)
  | .shift_binop => (1,3)
  | .unsigned_mul_div => (1,4)
  | .mem_word_only => (1,16)
  | .mem_subword_only => (1,17)
  | .unified_reduced_machine => (1,128)
  | .inits_and_teardowns => (2,255)
  | .blake2_with_extended_control => (3,1991)
  | .blake2_g_function => (3,1992)
  | .bigint_with_extended_control => (3,1994)
  | .keccak_special5 => (3,1995)
  | .keccak_theta_rho => (3,1996)
  | .keccak_column_parity => (3,1997)
  | .keccak_chi5 => (3,1998)
  | .sha256_group4 => (3,2002)

def allowed (p : Nat) : Kind → Bool
  | .blake2_with_extended_control => true
  | .unified_reduced_machine => decide (2 ≤ p)
  | .inits_and_teardowns | .add_sub_lui_auipc_mop | .jump_branch_slt
  | .shift_binop | .mem_word_only => decide (p < 2)
  | _ => decide (p = 0)

def label (p : Nat) : Matches.Event → List Nat
  | .memory .. => [0,p,1,p,0,0,0]
  | .lookup k _ => [1,p,0,0,(tag k.1).1,(tag k.1).2,k.2]
  | .whir k => [2,p,0,0,(tag k.1).1,(tag k.1).2,k.2]

def nonceOK (e : Matches.Event) (u : UInt64) : Bool :=
  match e with
  | .memory _ n | .lookup _ n => decide (n = u)
  | .whir _ => true

def identifies (p : Nat) (ev : List Observed.Event) (e : Matches.Event) (z : Row) : Bool :=
  match z.2.report.bind (fun j => ev[j]?) with
  | some (.search seed b _ _ u) =>
    decide ((z.1.take 7).map BitVec.toNat = label p e ∧
      seed = z.2.seed ∧ b = width z) && nonceOK e u
  | _ => false

def operand (b : Nat) : Matches.Event → Bool
  | .memory .. => decide (b = 19)
  | .lookup k _ => decide (b = lookup k)
  | .whir _ => true

def readRows (p : Nat) (ev : List Observed.Event) :
    List Matches.Event → List Row → Option (List Widths.Entry)
  | [],[] => some []
  | e :: es,z :: zs => do
    if identifies p ev e z && operand (width z) e then
      let tail ← readRows p ev es zs
      match e with
      | .whir k => return (k,width z) :: tail
      | _ => return tail
    else none
  | _,_ => none

def memory (g : Nat → Nat) : Matches.Event → Nat
  | .memory .. => g 19
  | _ => 0

def hitCost (g : Nat → Nat) (v : Matches.Winner) := g (lookup v.1)
def foldCost (g : Nat → Nat) (e : Widths.Entry) := g e.2

variable {p : Nat} {ev : List Observed.Event} {es : List Matches.Event}
  {zs : List Row} {log : List Widths.Entry}

theorem columns (ok : readRows p ev es zs = some log) (g : Nat → Nat) :
    log.map Prod.fst = es.filterMap Widths.whir ∧
    total (fun z => g (width z)) zs =
      total (memory g) es + total (hitCost g) (es.filterMap Matches.winner) +
        total (foldCost g) log := by
  induction es generalizing zs log with
  | nil =>
    cases zs with
    | nil => rw [readRows] at ok; cases Option.some.inj ok; exact ⟨rfl,rfl⟩
    | cons => simp [readRows] at ok
  | cons e es ih =>
    cases zs with
    | nil => simp [readRows] at ok
    | cons z zs =>
      rw [readRows] at ok
      split at ok
      · rename_i gate
        have op := (Bool.and_eq_true_iff.mp gate).2
        obtain ⟨ls,h,eq⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨keys,cost⟩ := ih h
        cases e with
        | memory n u =>
          change some ls = some log at eq
          cases Option.some.inj eq
          refine ⟨keys,?_⟩
          have bits : width z = 19 := of_decide_eq_true op
          simp only [total_cons,memory,List.filterMap_cons,Matches.winner,cost,bits]
          omega
        | lookup k u =>
          change some ls = some log at eq
          cases Option.some.inj eq
          refine ⟨keys,?_⟩
          have bits : width z = lookup k := of_decide_eq_true op
          simp only [total_cons,memory,List.filterMap_cons,Matches.winner,cost,hitCost,bits]
          omega
        | whir k =>
          change some ((k,width z)::ls) = some log at eq
          cases Option.some.inj eq
          constructor
          · simp only [List.map_cons,List.filterMap_cons,Widths.whir,keys]
          · simp only [total_cons,memory,List.filterMap_cons,Matches.winner,cost,foldCost]
            omega
      · contradiction

theorem noSecond {seen : Slots} {left : List Matches.Winner}
    (ok : Matches.consume seen left es = true) (g : Nat → Nat) :
    total (memory g) es = 0 := by
  induction es generalizing seen left with
  | nil => rfl
  | cons e es ih =>
    rw [total_cons]
    cases e with
    | memory => contradiction
    | lookup | whir =>
      simp only [memory,ih (Bool.and_eq_true_iff.mp ok).2,Nat.add_zero]

variable {r : Matches.Capture α} {l : Layer}

def checkProgram (p : Nat) (ev : List Observed.Event) (r : Matches.Capture α)
    (zs : List Row) : Bool :=
  match readRows p ev r.events zs with
  | none => false
  | some log =>
    Widths.widthsOK Widths.ff09 (Matches.results r) log &&
    (Matches.results r).all (fun k => allowed p k.1)

theorem recover (stage : Matches.stageOK r = true)
    (ok : checkProgram p ev r zs = true) :
    ∃ log, readRows p ev r.events zs = some log ∧
      Widths.captureOK Widths.ff09 r log = true ∧
      ∀ k ∈ Matches.results r, allowed p k.1 = true := by
  unfold checkProgram at ok
  cases h : readRows p ev r.events zs with
  | none => rw [h] at ok; contradiction
  | some log =>
    rw [h] at ok
    obtain ⟨cost,keys⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨_,rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨stage,decide_eq_true (columns h unitCost).1⟩,cost⟩,
      List.all_eq_true.mp keys⟩

theorem ordered (stage : Matches.stageOK r = true)
    (ok : checkProgram p ev r zs = true)
    (jobs : dispatchOK r.dispatch (Matches.results r) l = true) :
    ∃ log, readRows p ev r.events zs = some log ∧
      (∀ k ∈ indices l.bins, Widths.forSlot k log = Widths.plan Widths.ff09 k) ∧
      ∀ pre k post, r.events = pre ++ .whir k :: post →
        ∃ n, Matches.Event.lookup k n ∈ pre := by
  obtain ⟨log,src,pass,_⟩ := recover stage ok
  exact ⟨_,src,(Widths.program pass jobs).2.2,fun _ _ _ h => Widths.after_lookup pass h⟩

def component (g : Nat → Nat) (k : Kind) :=
  g (table .ff09 k).work + total g (Widths.ff09 k)

def per (g : Nat → Nat) (k : Matches.Key) := component g k.1
def due (g : Nat → Nat) (l : Layer) := g 19 + total (per g) (indices l.bins)

theorem grouped (g : Nat → Nat) (ks : Slots) :
    total (fun k => g (lookup k)) ks +
      total (foldCost g) (ks.flatMap (Widths.plan Widths.ff09)) = total (per g) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h : total (foldCost g) (Widths.plan Widths.ff09 k) =
        total g (Widths.ff09 k.1) := by
      exact sum_map (Prod.mk k) (foldCost g) (Widths.ff09 k.1)
    rw [List.flatMap_cons,total_append,h,total_cons,total_cons]
    change _ = (g (lookup k) + total g (Widths.ff09 k.1)) + total (per g) ks
    omega

theorem one (stage : Matches.stageOK r = true)
    (ok : checkProgram p ev r zs = true)
    (jobs : dispatchOK r.dispatch (Matches.results r) l = true)
    (g : Nat → Nat) :
    total (fun z => g (width z)) zs = due g l ∧
    (∀ k ∈ indices l.bins, allowed p k.1 = true) ∧
    (indices l.bins).length = r.dispatch.caps.count := by
  obtain ⟨log,src,pass,domain⟩ := recover stage ok
  obtain ⟨⟨tail,h⟩,hits,_⟩ := Matches.stage_matches stage jobs
  obtain ⟨_,_,caps,slots⟩ := (dispatch_spec _ _ _).mp jobs
  have mem : total (memory g) r.events = g 19 := by
    rw [Matches.stageOK,h] at stage
    have rest : Matches.consume [] r.lookups tail = true :=
      (Bool.and_eq_true_iff.mp stage).2
    rw [h,total_cons,noSecond rest,memory,Nat.add_zero]
  have look : total (hitCost g) r.lookups =
      total (fun k => g (lookup k)) (indices l.bins) := by
    rw [← sum_perm slots]
    exact (sum_map Prod.fst (fun k => g (lookup k)) r.lookups).symm
  refine ⟨?_,fun k hk => domain k (slots.mem_iff.mpr hk),?_⟩
  · rw [(columns src g).2,mem,sum_perm hits,look,sum_perm (Widths.program pass jobs).1,
      Nat.add_assoc,grouped,due]
  · rw [cap_count,← slots.length_eq,caps.length_eq]

/-- Only program traversal is reversed. In particular the split uses the
last r.events.length rows of the remaining chronological input. -/
def audit (ev : List Observed.Event) : List (Matches.Capture α) → List Row → Bool
  | [],zs => zs.isEmpty
  | r::rs,zs =>
    let n := zs.length - r.events.length
    checkProgram rs.length ev r (zs.drop n) && audit ev rs (zs.take n)

def saving (n d : Nat) := (n-2)*d
def profile (g : Nat → Nat) (base discount : Nat) : Prop :=
  ∀ p k, allowed p k = true →
    component g k + (if 2 ≤ p then discount else 0) ≤ base

theorem scheduleBounds (k : Kind) :
    component unitCost k ≤ 36 ∧ component wide k ≤ 28 ∧
    component (fun b => if b ≤ 21 then 0 else 1) k = 0 := by
  cases k <;> decide +kernel

theorem light {p : Nat} {k : Kind} (hp : 2 ≤ p) (h : allowed p k = true) :
    k = .unified_reduced_machine ∨ k = .blake2_with_extended_control := by
  cases k <;> simp [allowed] at h ⊢ <;> omega

theorem numberProfile : profile unitCost 36 2 := by
  intro p k h
  split
  · next hp => rcases light hp h with rfl | rfl <;> decide +kernel
  · exact (scheduleBounds k).1

theorem wideProfile : profile wide 28 10 := by
  intro p k h
  split
  · next hp => rcases light hp h with rfl | rfl <;> decide +kernel
  · exact (scheduleBounds k).2.1

theorem slotLimit {g : Nat → Nat} {base d : Nat}
    (price : profile g base d) (ks : Slots) (legal : ∀ k ∈ ks, allowed p k.1 = true) :
    total (per g) ks + ks.length * (if 2 ≤ p then d else 0) ≤ ks.length * base := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih =>
    have a : per g k + (if 2 ≤ p then d else 0) ≤ base :=
      price _ _ (legal k List.mem_cons_self)
    have b := ih (fun v hv => legal v (List.mem_cons_of_mem _ hv))
    rw [total_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

theorem saved (n d : Nat) :
    saving (n+1) d = saving n d + (if 2 ≤ n then d else 0) := by
  unfold saving
  split
  · rw [show n+1-2 = (n-2)+1 by omega,Nat.succ_mul]
  · simp [show n+1-2 = 0 by omega,show n-2 = 0 by omega]

variable {rs : List (Matches.Capture α)} {ls : List Layer}

theorem chain (stages : rs.all Matches.stageOK = true)
    (jobs : chainOK (rs.map Matches.Capture.dispatch) (rs.map Matches.results) ls = true)
    (ok : audit ev rs zs = true) (g : Nat → Nat) :
    total (fun z => g (width z)) zs = total (due g) ls := by
  induction rs generalizing ls zs with
  | nil =>
    cases ls with
    | nil => cases zs <;> first | rfl | contradiction
    | cons => contradiction
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨st,more⟩ := Bool.and_eq_true_iff.mp stages
      obtain ⟨job,jobs⟩ := Bool.and_eq_true_iff.mp jobs
      obtain ⟨read,rest⟩ := Bool.and_eq_true_iff.mp ok
      have cut := congrArg (total (fun z => g (width z)))
        (List.take_append_drop (zs.length - r.events.length) zs)
      rw [total_append, (one st read job g).1,ih more jobs rest] at cut
      rw [total_cons,← cut,Nat.add_comm]

theorem ceiling {g : Nat → Nat} {base d : Nat}
    (price : profile g base d)
    (positive : ∀ r ∈ rs, 0 < r.dispatch.caps.count)
    (stages : rs.all Matches.stageOK = true)
    (jobs : chainOK (rs.map Matches.Capture.dispatch) (rs.map Matches.results) ls = true)
    (ok : audit ev rs zs = true) :
    total (due g) ls + saving ls.length d ≤
      ls.length * g 19 + (components ls).length * base := by
  induction rs generalizing ls zs with
  | nil =>
    cases ls with
    | nil => simp [total,saving,components]
    | cons => contradiction
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨st,more⟩ := Bool.and_eq_true_iff.mp stages
      obtain ⟨job,jobs⟩ := Bool.and_eq_true_iff.mp jobs
      obtain ⟨read,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_,domain,len⟩ := one st read job g
      have sz := (chain_coverage jobs).2.1
      rw [List.length_map] at sz
      have pos : 1 ≤ (indices l.bins).length := by
        rw [len]
        exact positive r List.mem_cons_self
      have localCost := slotLimit price _ domain
      have sub := ih (fun x hx => positive x (List.mem_cons_of_mem _ hx)) more jobs rest
      rw [sz,index_count] at localCost
      rw [index_count] at pos
      have extra := Nat.mul_le_mul_right (if 2 ≤ ls.length then d else 0) pos
      rw [Nat.one_mul] at extra
      rw [total_cons,due,List.length_cons,saved,Nat.succ_mul]
      simp only [components,List.flatMap_cons,List.length_append,Nat.add_mul] at sub ⊢
      omega

end Route

variable {wire : Buf} {batch : Batch} {b : TerminalReturn.Bundle}
  {x : TerminalReturn.Scope α} {y : TerminalReturn.Success α}

def linked (y : TerminalReturn.Success α) : Bool :=
  Route.audit y.pair.records.events y.ticket.runs.reverse
    (y.pair.parent.launches.zip y.pair.records.starts)

theorem physicalRows (ok : TerminalReturn.evaluate wire batch b x = some y) :
    y.pair.parent.launches.length = y.pair.records.starts.length ∧
    ∀ z ∈ y.pair.parent.launches.zip y.pair.records.starts,
      launchOK y.pair.parent.programs.length y.pair.records.events z.1 z.2 = true := by
  have h := (TerminalReturn.paired (TerminalReturn.checked ok).input).1
  obtain ⟨_,_,a⟩ := h.recovery
  obtain ⟨rs,es,pair,_,inv,n,all⟩ := rows_exact a.inventory
  obtain ⟨start,ev,_⟩ := WorkerRecords.read_iff.mp h.read
  have he := Option.some.inj
    ((EventWire.decode_iff.mpr (EventWire.checkPair_iff.mp pair).1).symm.trans
      (EventWire.decode_iff.mpr ev))
  subst es
  have hr := Option.some.inj (inv.symm.trans start)
  subst rs
  exact ⟨n,all⟩

theorem zipped (ws : List Words) (rs : List StartRow) (n : ws.length = rs.length)
    (g : Nat → Nat) :
    total (fun z => g (Route.width z)) (ws.zip rs) = total (fun r : StartRow => g r.bits) rs := by
  induction ws generalizing rs with
  | nil => cases rs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [List.zip_cons_cons,total_cons,total_cons]
      exact congrArg (fun k => g r.bits + k) (ih rs (Nat.succ.inj n))

theorem history (ok : TerminalReturn.evaluate wire batch b x = some y)
    (rows : linked y = true) (g : Nat → Nat) :
    total (fun r : StartRow => g r.bits) y.pair.records.starts = total (Route.due g) y.ticket.layers ∧
    ∀ base d, Route.profile g base d →
      total (fun r : StartRow => g r.bits) y.pair.records.starts +
          Route.saving (y.cert.report.rounds+3) d ≤
        (y.cert.report.rounds+3)*g 19 + y.cert.report.components*base := by
  obtain ⟨_,_,_,_,_,matched,_,_,_,_,bill,size,_⟩ := TerminalReturn.reservation ok
  obtain ⟨stage,run⟩ := Bool.and_eq_true_iff.mp matched
  obtain ⟨jobs,_,final⟩ := (run_spec _ _ _ _ _).mp run
  rw [← List.map_reverse,← List.map_reverse] at jobs
  have n : (components y.ticket.layers).length = y.cert.report.components :=
    congrArg Prod.snd (final.symm.trans bill)
  have stages : y.ticket.runs.reverse.all Matches.stageOK = true := by
    apply List.all_eq_true.mpr
    exact fun r hr => List.all_eq_true.mp stage r (List.mem_reverse.mp hr)
  have pos : ∀ r ∈ y.ticket.runs.reverse, 0 < r.dispatch.caps.count := by
    intro r hr
    have valid := (TerminalReturn.checked ok).positive
    unfold TerminalReturn.amounts at valid
    exact of_decide_eq_true (List.all_eq_true.mp valid r.dispatch.caps.count
      (List.mem_map.mpr ⟨r,List.mem_reverse.mp hr,rfl⟩))
  unfold linked at rows
  have h := Route.chain stages jobs rows g
  rw [zipped _ _ (physicalRows ok).1] at h
  refine ⟨h,fun base d price => ?_⟩
  have le := Route.ceiling price pos stages jobs rows
  rw [size,n] at le
  rw [h]
  exact le

def above (b : Nat) := if b ≤ 21 then 0 else 1

theorem five (ok : TerminalReturn.evaluate wire batch b x = some y)
    (rows : linked y = true) (rounds : y.cert.report.rounds = 2)
    (size : y.cert.report.components = 54) :
    ((Reservation.launches x.attempts).map Start.memoryCount).sum = 5 ∧
    ((Reservation.launches x.attempts).map Start.lookupCount).sum = 54 ∧
    y.pair.records.starts.length ≤ 1943 ∧
    total (fun r : StartRow => wide r.bits) y.pair.records.starts ≤ 1487 ∧
    ∀ r ∈ y.pair.records.starts, r.bits ≤ 21 := by
  obtain ⟨_,_,_,_,lk,_,mm⟩ := TerminalReturn.chronology ok
  have a := (history ok rows unitCost).2 _ _ Route.numberProfile
  have w := (history ok rows wide).2 _ _ Route.wideProfile
  have none : Route.profile above 0 0 := by
    intro p k _
    simp only [ite_self,Nat.add_zero]
    exact Nat.le_of_eq (Route.scheduleBounds k).2.2
  have no := (history ok rows above).2 _ _ none
  rw [units _ StartRow.bits,rounds,size] at a
  rw [rounds,size] at w no
  refine ⟨by rw [mm,rounds],lk.trans size,?_,?_,?_⟩
  · change _ + 6 ≤ 1949 at a
    omega
  · change _ + 30 ≤ 1517 at w
    omega
  · intro r hr
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp hr
    rw [eq,total_append,total_cons] at no
    change _ + (above r.bits + _) + 0 ≤ 0 at no
    by_contra h
    rw [show above r.bits = 1 from ite_eq_right h] at no
    omega

/-! ## Wire accounting

Every start has a separate pair of local ordinals. No successful report
or hint is needed at the time of issue. The input array provides earlier
ticket addresses. An unfinished in-memory Rust placeholder is not a
valid exported packet. Only its start and lane are needed to reserve it.
-/

namespace Scan

structure Job where
  sid : Nat
  bits : Nat
  a : Nat
  b : Nat

structure Ticket where
  id : Nat
  sid : Nat
  lane : Nat
  bits : Nat

structure State where
  tick : Nat
  next : Nat
  event : Nat
  future : List Observed.Event
  active : List Job
  pending : List Ticket

def initial (es : List Observed.Event) : State := ⟨0,0,0,es,[],[]⟩

def pull (key : α → Nat) (i : Nat) : List α → Option (α × List α)
  | [] => none
  | a::as' => if key a = i then some (a,as') else
      (pull key i as').map (fun z => (z.1,a::z.2))

theorem pulled {key : α → Nat} {i : Nat} {xs ys : List α} {a : α}
    (ok : pull key i xs = some (a,ys)) (f : α → Nat) :
    key a = i ∧ total f xs = f a + total f ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [pull] at ok
    split at ok
    · next eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨eq,total_cons ..⟩
    · obtain ⟨⟨u,v⟩,h,eq⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨left,cost⟩ := ih h
      rw [total_cons,total_cons,cost]
      exact ⟨left, Nat.add_left_comm ..⟩

abbrev Starts := Array StartRow
abbrev Tape := Array Observation

def bits (rs : Starts) (sid : Nat) := (rs[sid]?.map StartRow.bits).getD 33

def origin (rs : Starts) (tape : Tape) (i : Nat) : Nat :=
  match tape[i]? with
  | some (.work (.probe sid _)) => bits rs sid
  | _ => 33

def newWork (rs : Starts) (g : Nat → Nat) : Observation → Nat
  | .work (.probe sid _) => g (bits rs sid)
  | _ => 0

def returned (rs : Starts) (tape : Tape) (g : Nat → Nat) : Observation → Nat
  | .work (.complete i) => g (origin rs tape i)
  | _ => 0

def debt (g : Nat → Nat) (j : Job) := g j.bits * (j.a+j.b)
def live (g : Nat → Nat) (t : Ticket) := g t.bits

def reported (g : Nat → Nat) : Observed.Event → Nat
  | .search _ w ns _ _ => g w * ns.sum
  | .verification .. => 0

def lanes (w : Nat) := if w ≤ 16 then 1 else 2
def bump (j : Job) (i : Nat) :=
  if i = 0 then {j with a := j.a+1} else {j with b := j.b+1}

def counts (j : Job) := if j.bits ≤ 16 then [j.a] else [j.a,j.b]

def idle (sid lane : Nat) (ts : List Ticket) :=
  ts.all fun t => decide (sid ≠ t.sid ∨ lane ≠ t.lane)

def reportKey (rs : Starts) (j : Job) :=
  ((rs[j.sid]?).bind StartRow.report).getD (2^64)

def reference (tape : Tape) (i : Nat) (q : Ticket) : Bool :=
  match tape[i]? with
  | some (.work (.probe sid p)) => decide (q.sid = sid ∧ q.lane = p.index)
  | _ => false

def tick (s : State) := {s with tick := s.tick + 1}

def beginJob (rs : Starts) (s : State) (sid : Nat) : Option State :=
  if sid = s.next ∧ bits rs sid ≤ 32 then
    some {(tick s) with next := s.next+1, active := ⟨sid,bits rs sid,0,0⟩ :: s.active}
  else none

def post (rs : Starts) (s : State) (sid : Nat) (p : ProbePacket.Packet) :
    Option State := do
  let (j,js) ← pull Job.sid sid s.active
  if j.bits = bits rs sid ∧ p.index < lanes j.bits ∧ idle sid p.index s.pending = true ∧
     p.value = Ledger.NativeWorkSchedule.nonce (lanes j.bits) p.index
       (if p.index = 0 then j.a else j.b) then
    some { (tick s) with
      active := bump j p.index :: js
      pending := ⟨s.tick,sid,p.index,j.bits⟩ :: s.pending }
  else none

def finish (rs : Starts) (tape : Tape) (s : State) (i : Nat) : Option State := do
  let (q,qs) ← pull Ticket.id i s.pending
  if i < s.tick ∧ q.bits = origin rs tape i ∧ reference tape i q = true then
     some {(tick s) with pending := qs} else none

def retire (rs : Starts) (s : State) (i : Nat) : Option State :=
  if i = s.event then
    match s.future with
    | [] => none
    | .verification .. :: es => some {(tick s) with event := i+1, future := es}
    | .search _ w ns _ _ :: es => do
      let (j,js) ← pull (reportKey rs) i s.active
      if j.bits = w ∧ counts j = ns ∧ (j.bits ≤ 16 → j.b = 0) ∧
          s.pending.all (fun q => decide (q.sid ≠ j.sid)) = true then
        some {(tick s) with event := i+1, future := es, active := js}
      else none
  else none

/-- Controls and digests are charged as recorded. The Rust atomic order
and digest values require separate validation. -/
def step (rs : Starts) (tape : Tape) (s : State) : Observation → Option State
  | .start i => beginJob rs s i
  | .work (.probe sid p) => post rs s sid p
  | .work (.complete i) => finish rs tape s i
  | .event i => retire rs s i
  | _ => some (tick s)

variable {rs : Starts} {tape : Tape} {s u : State} {i sid : Nat} {p : ProbePacket.Packet}

def Change (g : Nat → Nat) (s u : State) (issued done : Nat) : Prop :=
  u.tick = s.tick + 1 ∧
  total (live g) u.pending + done = total (live g) s.pending + issued ∧
  total (debt g) u.active + total (reported g) s.future =
    total (debt g) s.active + issued + total (reported g) u.future

theorem post_cost (ok : post rs s sid p = some u) (g : Nat → Nat) :
    Change g s u (g (bits rs sid)) 0 := by
  unfold post at ok
  obtain ⟨⟨j,js⟩,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  have old := (pulled h (debt g)).2
  try dsimp only at rest
  generalize (if p.index = 0 then j.a else j.b) = offset at rest
  split at rest
  · next gate =>
    cases Option.some.inj rest
    have more : debt g (bump j p.index) = debt g j + g j.bits := by
      by_cases ix : p.index = 0 <;> simp [bump, ix, debt, Nat.mul_add] <;> omega
    refine ⟨rfl,?_,?_⟩
    · simp only [total_cons,live,gate.1]
      omega
    · simp only [tick,total_cons,more,old,gate.1]
      omega
  · contradiction

theorem finish_cost (ok : finish rs tape s i = some u) (g : Nat → Nat) :
    Change g s u 0 (g (origin rs tape i)) := by
  unfold finish at ok
  obtain ⟨⟨q,qs⟩,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  try dsimp only at rest
  split at rest
  · next gate =>
    cases Option.some.inj rest
    have old := (pulled h (live g)).2
    refine ⟨rfl,?_,rfl⟩
    simp only [old,live,gate.2.1]
    omega
  · contradiction

theorem retire_cost (ok : retire rs s i = some u) (g : Nat → Nat) :
    Change g s u 0 0 := by
  unfold retire at ok
  split at ok
  · cases h : s.future with
    | nil => rw [h] at ok; contradiction
    | cons e es =>
      cases e with
      | verification =>
        rw [h] at ok
        cases Option.some.inj ok
        refine ⟨rfl,rfl,?_⟩
        simp [tick,h,total_cons,reported]
      | search seed w ns ps n =>
        rw [h] at ok
        obtain ⟨⟨j,js⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
        try dsimp only at rest
        split at rest
        · next gate =>
          cases Option.some.inj rest
          have old := (pulled hit (debt g)).2
          have same : j.a+j.b = ns.sum := by
            rw [← gate.2.1,counts]
            split
            · next small => simp [gate.2.2.1 small]
            · simp
          have eq : debt g j = g w * ns.sum := by rw [debt,same,gate.1]
          refine ⟨rfl,rfl,?_⟩
          simp only [h,total_cons,reported,old,eq]
          omega
        · contradiction
  · contradiction

theorem step_cost {o : Observation} (ok : step rs tape s o = some u) (g : Nat → Nat) :
    Change g s u (newWork rs g o) (returned rs tape g o) := by
  cases o with
  | start i =>
    change beginJob rs s i = some u at ok
    unfold beginJob at ok
    split at ok
    · cases Option.some.inj ok
      refine ⟨rfl,rfl,?_⟩
      simp [tick,total_cons,debt,newWork]
    · contradiction
  | event i => exact retire_cost (i := i) (rs := rs) ok g
  | digest => cases Option.some.inj ok; exact ⟨rfl,rfl,rfl⟩
  | work op =>
    cases op with
    | probe sid p => exact post_cost (rs := rs) (sid := sid) (p := p) ok g
    | complete i => exact finish_cost (rs := rs) (tape := tape) (i := i) ok g
    | poll | publish => cases Option.some.inj ok; exact ⟨rfl,rfl,rfl⟩

theorem fold {os : List Observation} (ok : os.foldlM (step rs tape) s = some u)
    (g : Nat → Nat) :
    u.tick = s.tick + os.length ∧
    total (live g) u.pending + total (returned rs tape g) os =
      total (live g) s.pending + total (newWork rs g) os ∧
    total (debt g) u.active + total (reported g) s.future =
      total (debt g) s.active + total (newWork rs g) os + total (reported g) u.future := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,rest⟩ := ok
    obtain ⟨a,c,d⟩ := step_cost h g
    obtain ⟨e,f,k⟩ := ih rest
    rw [List.length_cons,total_cons,total_cons]
    omega

def scan (t : Capture) :=
  t.obs.foldlM (step t.starts.toArray t.obs.toArray) (initial t.events)

def issued (g : Nat → Nat) (t : Capture) := total (newWork t.starts.toArray g) t.obs
def completed (g : Nat → Nat) (t : Capture) :=
  total (returned t.starts.toArray t.obs.toArray g) t.obs

theorem balance {t : Capture} (ok : scan t = some u) (g : Nat → Nat) :
    u.tick = t.obs.length ∧
    issued g t = completed g t + total (live g) u.pending ∧
    issued g t + total (reported g) u.future =
      total (reported g) t.events + total (debt g) u.active := by
  unfold scan at ok
  have h := fold ok g
  simp only [initial,show ∀ f : Ticket → Nat, total f [] = 0 from fun _ => rfl,
    show ∀ f : Job → Nat, total f [] = 0 from fun _ => rfl,Nat.zero_add] at h
  unfold issued completed
  omega

theorem split {t : Capture} (ok : scan t = some u) :
    total issue t.obs = total ReducedLimits.complete t.obs + u.pending.length := by
  have h := (balance ok unitCost).2.1
  have a : newWork t.starts.toArray unitCost = issue := by
    funext o
    cases o with
    | work op => cases op <;> rfl
    | _ => rfl
  have b : returned t.starts.toArray t.obs.toArray unitCost = ReducedLimits.complete := by
    funext o
    cases o with
    | work op => cases op <;> rfl
    | _ => rfl
  have c : total (live unitCost) u.pending = u.pending.length := units _ Ticket.bits
  unfold issued completed at h
  rw [a,b,c] at h
  exact h

def closed (t : Capture) : Bool :=
  match scan t with
  | none => false
  | some u => decide (u.next = t.starts.length) && u.future.isEmpty &&
      u.active.isEmpty && u.pending.isEmpty

theorem settled {t : Capture} (ok : closed t = true) (g : Nat → Nat) :
    issued g t = completed g t ∧ issued g t = total (reported g) t.events := by
  unfold closed at ok
  cases h : scan t with
  | none => rw [h] at ok; contradiction
  | some u =>
    rw [h] at ok
    simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
    obtain ⟨_,a,b⟩ := balance h g
    rw [ok.2] at a
    rw [ok.1.2,ok.1.1.2] at b
    exact ⟨a,b⟩

end Scan

/-! ## Snapshots and storage -/

namespace Bill

open Ledger.NativeWorkSchedule.Counters (Event add zero)

theorem bucket {e : Observed.Event} {x : Event} (row : counterRow e = some x)
    (w : Width) : (delta w x).tested = Scan.reported (atBits w.val) e := by
  cases e with
  | search seed b ns ps n =>
    simp only [counterRow] at row
    split at row <;> try contradiction
    split at row <;> try contradiction
    cases Option.some.inj row
    by_cases h : b = w.val <;>
      simp [delta,Scan.reported,atBits,Fin.ext_iff,h,zero]
  | verification =>
    simp only [counterRow] at row
    split at row <;> try contradiction
    split at row <;> try contradiction
    cases Option.some.inj row
    simp [delta,Scan.reported,zero,apply_ite Counts.tested]

theorem byWidth {es : List Observed.Event} {xs : List Event} (rows : counterRows es = some xs)
    (w : Width) : (tally (delta w) xs).tested = total (Scan.reported (atBits w.val)) es := by
  induction es generalizing xs with
  | nil =>
    rw [counterRows] at rows
    cases Option.some.inj rows
    rfl
  | cons e es ih =>
    rw [counterRows] at rows
    obtain ⟨x,h,rest⟩ := Option.bind_eq_some_iff.mp rows
    obtain ⟨ys,tail,last⟩ := Option.bind_eq_some_iff.mp rest
    change some (x::ys) = some xs at last
    cases Option.some.inj last
    simp only [total_cons,tally,add,bucket h,ih tail]

variable {t : Capture} {lo hi : Width → Counts}

theorem snapshot (endOK : Scan.closed t = true) (diff : checkCounters lo hi t = true) :
    ∃ xs, counterRows t.events = some xs ∧ ∀ w : Width,
      let g := atBits w.val
      Scan.completed g t = Scan.issued g t ∧
      (hi w).tested = (lo w).tested + Scan.issued g t ∧
      (hi w).passing = (lo w).passing + (tally (delta w) xs).passing ∧
      (hi w).checks = (lo w).checks + (tally (delta w) xs).checks := by
  obtain ⟨xs,rows,snap⟩ := (physical_counters diff).2
  refine ⟨xs,rows,fun w => ?_⟩
  obtain ⟨done,paid⟩ := Scan.settled endOK (atBits w.val)
  have a := (snap w).1
  rw [byWidth rows,← paid] at a
  exact ⟨done.symm,a,(snap w).2⟩

/-- For a cut, even nonwrapping counters do not justify zero discrepancy.
A candidate can already be counted before the probe gets its ticket. -/
theorem gaps {u : Scan.State} (ok : Scan.scan t = some u) (w : Width)
    (before after : Counts) :
    let g := atBits w.val
    let due := before.tested + Scan.issued g t
    after.tested + (due - after.tested) =
      before.tested + Scan.completed g t + total (Scan.live g) u.pending +
        (after.tested - due) := by
  dsimp only
  have h := (Scan.balance ok (atBits w.val)).2.1
  omega

def mark : Observation → Option (Bool × Nat)
  | .start i => some (false,i)
  | .event i => some (true,i)
  | _ => none

def dg : Observation → Option Nat
  | .digest i _ => some i
  | _ => none

def verifies : Observed.Event → Bool
  | .verification .. => true
  | _ => false

def indicesOf (p : Observed.Event → Bool) (es : List Observed.Event) :=
  (es.zipIdx.filter (fun z => p z.1)).map Prod.snd

def sameIDs (xs ys : List Nat) : Bool :=
  decide (xs.mergeSort (fun a b => decide (a ≤ b)) =
          ys.mergeSort (fun a b => decide (a ≤ b)))

theorem sameLength {xs ys : List Nat} (ok : sameIDs xs ys = true) :
    xs.length = ys.length := by
  unfold sameIDs at ok
  have h := congrArg List.length (of_decide_eq_true ok)
  rw [(List.mergeSort_perm _ _).length_eq,(List.mergeSort_perm _ _).length_eq] at h
  exact h

def code (v : Bool × Nat) := 2*v.2 + v.1.toNat

/-- Check all occurrence IDs. Independent digest postings can interleave. -/
def layout (t : Capture) : Bool :=
  sameIDs ((t.obs.filterMap mark).map code)
    (((List.range t.starts.length).map (fun i => 2*i)) ++
      ((List.range t.events.length).map (fun i => 2*i+1))) &&
  sameIDs (t.obs.filterMap dg) (indicesOf verifies t.events) &&
  sameIDs (t.starts.map (fun r => r.report.getD (2^64)))
    (indicesOf (fun e => !verifies e) t.events)

theorem marks (os : List Observation) :
    total marker os = (os.filterMap mark).length ∧
    total digest os = (os.filterMap dg).length := by
  induction os with
  | nil => exact ⟨rfl,rfl⟩
  | cons o os ih =>
    cases o <;> simp only [total_cons,dg,mark,digest,marker,List.filterMap_cons,
      List.length_cons] <;> omega

theorem shape (ok : layout t = true) :
    total marker t.obs = t.starts.length + t.events.length ∧
    total digest t.obs + t.starts.length = t.events.length := by
  simp only [layout,Bool.and_eq_true] at ok
  have a := sameLength ok.1.1
  have b := sameLength ok.1.2
  have c := sameLength ok.2
  simp only [List.length_append,List.length_map,List.length_range] at a c
  have split := (List.filter_append_perm
    (fun z : Observed.Event × Nat => verifies z.1) t.events.zipIdx).length_eq
  have len : t.events.zipIdx.length = t.events.length := by simp
  simp only [List.length_append,len] at split
  rw [(marks t.obs).1,(marks t.obs).2,a,b,c]
  simp only [indicesOf,List.length_map]
  exact ⟨trivial,split⟩

theorem openFile {u : Scan.State} (run : Scan.scan t = some u)
    (fit : t.obs.all ObservationWire.fits = true) :
    t.obs.length + u.pending.length =
      2*total issue t.obs + total control t.obs + total marker t.obs + total digest t.obs ∧
    (ObservationWire.wire t.obs).length + 12*u.pending.length =
      40*total issue t.obs + 28*total control t.obs + 8*total marker t.obs +
        40*total digest t.obs := by
  have h := Scan.split run
  obtain ⟨bytes,size,_⟩ := physical fit
  unfold obsBytes at bytes
  omega

theorem exactFile (ok : TerminalReturn.evaluate wire batch b x = some y)
    (done : Scan.closed y.pair.records = true) (ids : layout y.pair.records = true) :
    let z := y.pair.records
    z.obs.length = 2*total issue z.obs + total control z.obs + 2*z.events.length ∧
    b.observations.length + 32*z.starts.length =
      40*total issue z.obs + 28*total control z.obs + 48*z.events.length := by
  dsimp only
  obtain ⟨_,_,_,bytes,size⟩ := TerminalReturn.paired (TerminalReturn.checked ok).input
  obtain ⟨m,d⟩ := shape ids
  have h : total issue y.pair.records.obs = total ReducedLimits.complete y.pair.records.obs := by
    unfold Scan.closed at done
    cases run : Scan.scan y.pair.records with
    | none => rw [run] at done; contradiction
    | some u =>
      rw [run] at done
      have p := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp done).2
      have eq := Scan.split run
      rw [p] at eq
      exact eq
  unfold obsBytes at bytes
  omega

end Bill

/-! ## Poll and publication headroom

Each wide start gets four control records, then one more per complete
65536 probes. This independent check consumes starts once, keeps the
credit local to the issuing job and works without reports. It never
grants credit for future probes. Rust controls still need their own
semantics. A rejected check does not erase the observation. -/

namespace Space

structure Credit where
  next : Nat
  rest : List StartRow
  bank : List (Nat × Nat)

def allowance (r : StartRow) := 262144 * wide r.bits
def funds (s : Credit) := total allowance s.rest + total Prod.snd s.bank

def adjust (s : Credit) (i : Nat) (give pay : Nat) : Option Credit := do
  let (r,rs) ← Scan.pull Prod.fst i s.bank
  if pay ≤ r.2 + give then
    some {s with bank := (i,r.2 + give - pay) :: rs}
  else none

def next (s : Credit) : Observation → Option Credit
  | .start i =>
    match s.rest with
    | [] => none
    | r::rs => if i = s.next then some ⟨i+1,rs,(i,allowance r)::s.bank⟩ else none
  | .work (.probe i _) => adjust s i 1 0
  | .work (.poll i ..) | .work (.publish i ..) => adjust s i 0 65536
  | _ => some s

variable {s u : Credit} {o : Observation} {t : Capture}

theorem localPrice {i give pay : Nat} (h : adjust s i give pay = some u) :
    funds u + pay = funds s + give := by
  unfold adjust at h
  obtain ⟨⟨r,rs⟩,take,rest⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at rest
  split at rest
  · cases Option.some.inj rest
    have c := (Scan.pulled take Prod.snd).2
    simp only [funds,total_cons,c]
    omega
  · contradiction

theorem move (h : next s o = some u) :
    funds u + 65536 * control o = funds s + issue o := by
  cases o with
  | start i =>
    cases hr : s.rest with
    | nil => simp [next,hr] at h
    | cons r rs =>
      simp only [next,hr] at h
      split at h
      · cases Option.some.inj h
        simp only [funds,hr,total_cons,ReducedLimits.control,issue]
        omega
      · contradiction
  | event | digest => cases Option.some.inj h; rfl
  | work op =>
    cases op with
    | probe i _ => exact localPrice (i := i) (give := 1) (pay := 0) h
    | poll i _ _ _ | publish i _ _ _ =>
      exact localPrice (i := i) (give := 0) (pay := 65536) h
    | complete => cases Option.some.inj h; rfl

theorem cost {os : List Observation} (h : os.foldlM next s = some u) :
    funds u + 65536 * total control os = funds s + total issue os := by
  induction os generalizing s with
  | nil => cases Option.some.inj h; rfl
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,a,b⟩ := h
    have paid := move a
    have tail := ih b
    rw [total_cons,total_cons]
    omega

def check (t : Capture) := t.obs.foldlM next ⟨0,t.starts,[]⟩

theorem controls (h : check t = some u) :
    total control t.obs ≤ total issue t.obs / 65536 +
      4 * total (fun r : StartRow => wide r.bits) t.starts := by
  have c := cost (s := ⟨0,t.starts,[]⟩) (os := t.obs) h
  have eq (rs : List StartRow) :
      total allowance rs = 262144 * total (fun r : StartRow => wide r.bits) rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [total_cons,ih,allowance,Nat.mul_add]
  change funds u + 65536 * total control t.obs = total allowance t.starts + 0 + _ at c
  rw [eq] at c
  omega

/-- Sufficient bounds for a returned export or a cut. The cut envelope
also allows starts lacking reports. E is a common cap on event markers
and on digests. K is a single process-wide probe limit. -/
def atomics (K W : Nat) := K/65536 + 4*W
def slotsDone (K W E : Nat) := 2*K + atomics K W + 2*E
def bytesDone (K W E : Nat) := 40*K + 28*atomics K W + 48*E
def slotsOpen (K W E S : Nat) := slotsDone K W E + S
def bytesOpen (K W E S : Nat) := 40*K + 28*atomics K W + 56*E + 8*S

theorem completeBound {K : Nat}
    (ok : TerminalReturn.evaluate wire batch b x = some y)
    (rows : linked y = true) (rounds : y.cert.report.rounds = 2)
    (size : y.cert.report.components = 54)
    (done : Scan.closed y.pair.records = true) (ids : Bill.layout y.pair.records = true)
    (paid : check y.pair.records = some u)
    (probes : total issue y.pair.records.obs ≤ K)
    (events : y.pair.parent.eventCount.toNat ≤ eventLimit) :
    y.pair.records.obs.length ≤ slotsDone K 1487 eventLimit ∧
    b.observations.length ≤ bytesDone K 1487 eventLimit := by
  obtain ⟨_,_,_,w,_⟩ := five ok rows rounds size
  rw [(TerminalReturn.ordered_tail (TerminalReturn.checked ok).input).1] at events
  have price := controls paid
  obtain ⟨s,d⟩ := Bill.exactFile ok done ids
  unfold slotsDone bytesDone atomics
  omega

theorem cutBound {K W E S : Nat} {v : Scan.State}
    (run : Scan.scan t = some v) (fit : t.obs.all ObservationWire.fits = true)
    (paid : check t = some u) (probes : total issue t.obs ≤ K)
    (starts : total (fun r : StartRow => wide r.bits) t.starts ≤ W)
    (marks : total marker t.obs ≤ S+E) (digests : total digest t.obs ≤ E) :
    t.obs.length + v.pending.length ≤ slotsOpen K W E S ∧
    (ObservationWire.wire t.obs).length + 12*v.pending.length ≤ bytesOpen K W E S := by
  have price := controls paid
  obtain ⟨s,d⟩ := Bill.openFile run fit
  unfold slotsOpen slotsDone bytesOpen atomics
  omega

theorem illustration (K : Nat) :
    (slotsDone K 1487 eventLimit ≤ slotCapacity ↔ K ≤ 33485667) ∧
    (slotsOpen K 1487 eventLimit 1943 ≤ slotCapacity ↔ K ≤ 33484695) ∧
    bytesDone 33485667 1487 eventLimit = 1342753232 ∧
    bytesOpen 33484695 1487 eventLimit 1943 = 1343254184 ∧
    diagnostic.probes = 33324802 ∧ 33485667 < MemoryTail.Diagnostic.span := by
  refine ⟨?_,?_,by decide +kernel⟩
  · change 2*K + (K/65536 + 4*1487) + 2*65536 ≤ 67108864 ↔ _
    omega
  · change 2*K + (K/65536 + 4*1487) + 2*65536 + 1943 ≤ 67108864 ↔ _
    omega

/-- The larger illustration in MemoryTail, now for the whole log.
The last inequality compares recorder peaks only. It says nothing
about the prover's simultaneous allocations or a safe live setting. -/
theorem headroom (K : Nat) :
    (slotsOpen K 1487 eventLimit 1943 ≤ 2^28 ↔ K ≤ 134147223) ∧
    bytesOpen 134147223 1487 eventLimit 1943 = 5369798312 ∧
    MemoryTail.budget + 46722198 = 134147223 ∧
    movingPeak 48 (2^28) + 8*GiB = ram ∧ ram < movingPeak 48 (2^29) := by
  refine ⟨?_,by decide +kernel⟩
  change 2*K + (K/65536 + 4*1487) + 2*65536 + 1943 ≤ 268435456 ↔ _
  omega

end Space

/-! ## Applying the checks

Invoke fileOK on the result of TerminalReturn.evaluate, with the original
five configuration limits. Check the terminal entry balance separately
with TerminalReturn.limited. Use Bill.snapshot only if both independent
arrays of 33 counters were retained. F9PC-1 does not supply those arrays.
On an incomplete trace use Scan.scan, Scan.balance and Space.check directly.
-/

def fileOK (k : Limits) (y : TerminalReturn.Success α) : Bool :=
  decide (y.cert.report.rounds = 2 ∧ y.cert.report.components = 54 ∧
    y.pair.parent.eventCount.toNat ≤ eventLimit) &&
  linked y && Scan.closed y.pair.records && Bill.layout y.pair.records &&
  (Space.check y.pair.records).isSome &&
  (usage y.pair.parent y.pair.records y.cert.actions).within k

theorem registered {k : Limits} (ok : TerminalReturn.evaluate wire batch b x = some y)
    (pass : fileOK k y = true) :
    let z := y.pair.records
    x.used = false ∧ Reservation.returned x.attempts = [y.ticket] ∧
    ((Reservation.launches x.attempts).map Start.memoryCount).sum = 5 ∧
    ((Reservation.launches x.attempts).map Start.lookupCount).sum = 54 ∧
    z.starts.length ≤ 1943 ∧ total (fun r : StartRow => wide r.bits) z.starts ≤ 1487 ∧
    z.obs.length ≤ Space.slotsDone k.probes 1487 eventLimit ∧
    b.observations.length ≤ Space.bytesDone k.probes 1487 eventLimit ∧
    ∀ w : Nat,
      let g := atBits w
      total (fun r : StartRow => g r.bits) z.starts = total (Route.due g) y.ticket.layers ∧
      Scan.issued g z = Scan.completed g z ∧
      Scan.issued g z = total (Scan.reported g) z.events := by
  dsimp only
  simp only [fileOK,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨rounds,size,events⟩,rows⟩,endOK⟩,ids⟩,credit⟩,fits⟩ := pass
  obtain ⟨_,fresh,_,ret,_⟩ := TerminalReturn.reservation ok
  obtain ⟨mm,lk,starts,wider,_⟩ := five ok rows rounds size
  have probes := ((debited _ _ _ _).mp fits).1
  cases paid : Space.check y.pair.records with
  | none => rw [paid] at credit; contradiction
  | some u =>
    obtain ⟨s,d⟩ := Space.completeBound ok rows rounds size endOK ids paid probes events
    exact ⟨fresh,ret,mm,lk,starts,wider,s,d,fun w =>
      ⟨(history ok rows (atBits w)).1,Scan.settled endOK _⟩⟩

/-- A failed entered claim can carry any logical prefix as far as
Reservation.replay alone is concerned. This is an interface fact,
not physical realizability of arbitrary starts. -/
theorem quotaGap (jobs : Nat) (es : List Matches.Event) :
    let a : Reservation.Attempt α := ⟨true,true,jobs,es,none⟩
    Reservation.replay ⟨54,54,5⟩ false [a] = true ∧
    Reservation.returned [a] = [] ∧ Reservation.claims [a] = [a] ∧
    Reservation.jobs [a] = jobs ∧ Reservation.observed [a] = es := by
  simp [Reservation.replay,Reservation.valid,Reservation.returned,Reservation.claims,
    Reservation.jobs,Reservation.observed]

/-! ## Simultaneous ideal-table bound

A body is a serial run cut at any record, or a two-worker source cut.
Local traces can be interleaved. The accounting projection below retains
every packet and its multiplicity, and forgets absolute completion IDs
only for this upper bound. The global ticket check uses the original IDs.
-/

noncomputable section
namespace Envelope

open DenseDispatch (Input Oracle key)
open DenseDomain (domain oracle)
open DenseSpill.Window (laneWindow rare Short)
open DenseLaneBounds (atLane bucket mem_bucket)
open DenseMinimum (addr)
open DenseExposure (Cell Value)
open Finset
open scoped Classical

attribute [local irreducible] Fintype.card DenseSpill.Window.rare Finset.univ
  DenseDispatch.concrete DenseDriver.run DenseDomain.domain DenseCaller.execute

variable {H : Oracle} {c : Input} {m : Nat} {t : Blocks.Table m}

theorem stronger {v : Word} {b : Nat} (small : b ≤ 21)
    (miss : HashRead.passes v b = false) : HashRead.passes v 21 = false := by
  cases pos : HashRead.passes v 21 with
  | false => rfl
  | true =>
    have a : HashRead.passes v b = true := by
      simp only [HashRead.passes,decide_eq_true_eq,Nat.shiftRight_eq_div_pow] at pos ⊢
      exact pos.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) small) (by positivity))
    rw [a] at miss
    contradiction

theorem liftMiss (bits : c.bits ≤ 21) {j : Nat}
    (miss : DenseSerial.passes H c j = false) :
    DenseSerial.passes H (DenseParallelFifth.spec c.seed) j = false := by
  unfold DenseSerial.passes at miss ⊢
  rw [DenseParallelFifth.spec_key]
  exact stronger bits miss

theorem wideLimit {ns : List Nat} {w : Nat} {es : List DenseDriver.Exposure}
    (short : Short H) (bits : c.bits ≤ 21)
    (bill : DenseLaneBounds.Slice H c w ns es) : ns.sum ≤ 2 * laneWindow := by
  have cap (i : Nat) (hi : i < 2) : atLane ns i ≤ laneWindow := by
    by_contra! long
    apply short c.seed i hi
    obtain ⟨_,h⟩ := bill.lanes i hi
    intro j small
    exact liftMiss bits (h.2.1 j (by omega))
  rw [DenseLaneBounds.total_two bill.len]
  have a := cap 0 (by decide)
  have b := cap 1 (by decide)
  omega

theorem serialLimit {n : Nat} (short : Short H) (bits : c.bits ≤ 16)
    (stop : DenseSerial.EndAt H c n) : DenseSerial.Mass.count n ≤ 2 * laneWindow := by
  have lim : n < 2 * laneWindow := by
    by_contra! long
    apply short c.seed 0 (by decide)
    intro j small
    have pos : addr 0 j < n := by
      unfold DenseMinimum.addr Ledger.NativeWorkSchedule.nonce
      omega
    exact liftMiss (by omega : c.bits ≤ 21) (stop.missed _ pos)
  unfold DenseSerial.Mass.count
  split <;> omega

structure Body where
  input : Input
  id : Nat
  start : Nat
  rows : List Observation

def serialRows (H : Oracle) (q : Body) :=
  (DenseDriver.run H (DenseSerial.pick q.input q.start) DenseSerial.Run.fuelBound
    ⟨q.start,q.id,.idle⟩ []).records

def valid (H : Oracle) (q : Body) : Prop :=
  if q.input.bits ≤ 16 then ∃ k, q.rows = (serialRows H q).take k
  else MemoryTail.Source.Cut H q.input q.id q.start q.input.initial q.rows

def calls (q : Body) := total issue q.rows

theorem bodyPrice {q : Body} (ok : valid H q) (bits : q.input.bits ≤ 21)
    (short : Short H) : calls q ≤ 2 * laneWindow ∧
    total control q.rows ≤ calls q / 65536 + 4 * wide q.input.bits := by
  unfold valid at ok
  split at ok
  · next small =>
    obtain ⟨k,h⟩ := ok
    obtain ⟨n,endAt,paid,_,ctrl,_⟩ := serial_exact small H q.start q.id
    change total issue (serialRows H q) = DenseSerial.Mass.count n at paid
    change total control (serialRows H q) = 0 at ctrl
    have bound := serialLimit short small endAt
    have v := List.take_append_drop k (serialRows H q)
    rw [← v,total_append,← h] at paid ctrl
    unfold calls
    omega
  · next small =>
    have big : 16 < q.input.bits := Nat.lt_of_not_ge small
    obtain ⟨_,cost,_,_,_,bill,le⟩ := MemoryTail.Source.cut_control big ok
    rw [wide,ite_eq_left big]
    exact ⟨le.trans (wideLimit short bits bill),cost⟩

def packet : Observation → Option (Nat × ProbePacket.Packet)
  | .work (.probe i p) => some (i,p)
  | _ => none

theorem packetCount (os : List Observation) :
    (os.filterMap packet).length = total issue os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | work op =>
      cases op <;> simp only [packet,List.filterMap_cons,List.length_cons,total_cons,issue,ih] <;>
        omega
    | _ => simp only [packet,List.filterMap_cons,total_cons,issue,Nat.zero_add,ih]

theorem allPackets (qs : List Body) :
    (qs.flatMap (fun q => q.rows.filterMap packet)).length = total calls qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons,List.length_append,packetCount,ih,total_cons,calls]

def header (q : Body) := (q.id,List.ofFn q.input.seed.get,q.input.bits)
def expected (r : StartRow × Nat) := (r.2,r.1.seed,r.1.bits)

/-- Local source witnesses must use the same starts and all probe occurrences.
This is a projection requirement, not a scheduling or return theorem. -/
structure Covers (H : Oracle) (z : Capture) (qs : List Body) : Prop where
  runs : ∀ q ∈ qs, valid H q
  starts : (qs.map header).Perm (z.starts.zipIdx.map expected)
  probes : (z.obs.filterMap packet).Perm (qs.flatMap (fun q => q.rows.filterMap packet))

theorem bodySum (qs : List Body) (short : Short H)
    (runs : ∀ q ∈ qs, valid H q) (small : ∀ q ∈ qs, q.input.bits ≤ 21) :
    total calls qs ≤ qs.length * (2 * laneWindow) := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    have a := (bodyPrice (runs q List.mem_cons_self) (small q List.mem_cons_self) short).1
    have b := ih (fun r h => runs r (List.mem_cons_of_mem _ h))
      (fun r h => small r (List.mem_cons_of_mem _ h))
    rw [total_cons,List.length_cons,Nat.succ_mul]
    omega

theorem covered {z : Capture} {qs : List Body} (h : Covers H z qs)
    (small : ∀ r ∈ z.starts, r.bits ≤ 21) (short : Short H) :
    total issue z.obs ≤ z.starts.length * (2 * laneWindow) := by
  have eq := h.starts.length_eq
  have len : z.starts.zipIdx.length = z.starts.length := by simp
  rw [List.length_map,List.length_map,len] at eq
  have p := h.probes.length_eq
  rw [packetCount,allPackets] at p
  rw [p,← eq]
  apply bodySum qs short h.runs
  intro q hq
  obtain ⟨⟨r,i⟩,mem,same⟩ := List.mem_map.mp
    (h.starts.mem_iff.mp (List.mem_map.mpr ⟨q,hq,rfl⟩))
  have hr : r ∈ z.starts := by
    have a : r ∈ z.starts.zipIdx.map Prod.fst := List.mem_map.mpr ⟨(r,i),mem,rfl⟩
    rw [List.zipIdx_map_fst] at a
    exact a
  have b : r.bits = q.input.bits := congrArg (fun v : Nat × Words × Nat => v.2.2) same
  rw [← b]
  exact small r hr

def maxIssued := 1943 * (2 * laneWindow)

theorem alarm {qs : List Body} (ok : TerminalReturn.evaluate wire batch b x = some y)
    (rows : linked y = true) (rounds : y.cert.report.rounds = 2)
    (size : y.cert.report.components = 54) (h : Covers (oracle t) y.pair.records qs)
    (excess : maxIssued < total issue y.pair.records.obs) : t ∈ rare m := by
  by_contra off
  obtain ⟨_,_,length,_,small⟩ := five ok rows rounds size
  exact Nat.not_lt_of_ge ((covered h small (DenseSpill.Window.outside off)).trans
    (Nat.mul_le_mul_right _ length)) excess

/-- No multiplication of event mass by the number of jobs, schedules,
seeds, or adaptively selected files. Missing provenance remains outside. -/
theorem simultaneous (m : Nat) :
    (rare m).card * 2^210 ≤ Fintype.card (Blocks.Table m) ∧
    ∀ t : Blocks.Table m, t ∉ rare m → ∀ z qs, Covers (oracle t) z qs →
      (∀ r ∈ z.starts, r.bits ≤ 21) →
      total issue z.obs ≤ z.starts.length * (2 * laneWindow) :=
  ⟨DenseSpill.Window.mass m,fun _ off _ _ h small =>
    covered h small (DenseSpill.Window.outside off)⟩

/-- All cuts of every supported history are tested simultaneously.
This event uses the registered maximum number of starts. -/
def high (t : Blocks.Table m) :=
  ∃ z qs, Covers (oracle t) z qs ∧ z.starts.length ≤ 1943 ∧
    (∀ r ∈ z.starts, r.bits ≤ 21) ∧ maxIssued < total issue z.obs

theorem high_sub (h : high t) : t ∈ rare m := by
  obtain ⟨_,_,src,n,small,large⟩ := h
  by_contra off
  exact Nat.not_lt_of_ge ((covered src small (DenseSpill.Window.outside off)).trans
    (Nat.mul_le_mul_right _ n)) large

open DenseFirstJoint (Population chance sample)

/-- Use in place of MemoryTail.joined. The outside event for the FS
residuals is unchanged. No additional comparison or rounding unit. -/
theorem common {r : DenseFirstAdaptive.Route} (spec : DenseFirstAdaptive.Spec m 5 r)
    (idle : DenseVisitLabels.Offer) (xs : List DenseFirstExternal.Commitment)
    (room : 1712 ≤ m+10) (small : xs.length ≤ 4096) :
    chance (fun x : Population m =>
      sample x ∈ MemoryTail.together m idle r xs ∨ high (sample x)) ≤
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  have eq : (fun x : Population m =>
      sample x ∈ MemoryTail.together m idle r xs ∨ high (sample x)) =
      (fun x => sample x ∈ MemoryTail.together m idle r xs) := by
    funext x
    apply propext
    refine ⟨fun h => h.elim id ?_,Or.inl⟩
    intro h
    unfold MemoryTail.together MemoryTail.extra
    exact mem_union.mpr (.inr (mem_union.mpr (.inl (high_sub h))))
  rw [eq]
  exact MemoryTail.joined spec idle xs room small

/-! ## Thresholds below the simultaneous ceiling

Fixed rectangles are indexed by *raw* word addresses and widths. Overlap
means intersecting constraints on the same coordinate. In particular two
identical requests increase physical demand twice and do not square a
probability. The product is over the original table domain.
-/

abbrev Test := Cell × Nat
abbrev Tests := List Test
def losses (c : Input) (pos : Nat → Nat) (n : Nat) : Tests :=
  (List.range n).map fun j => ((key c (pos j),0),c.bits)

def missed (H : Oracle) (xs : Tests) : Prop :=
  ∀ x ∈ xs, HashRead.passes (H x.1.1 x.1.2) x.2 = false

theorem missList {pos : Nat → Nat} {n : Nat}
    (h : ∀ i < n, DenseSerial.passes H c (pos i) = false) : missed H (losses c pos n) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact h j (List.mem_range.mp hj)

theorem join {xs ys : Tests} (left : missed H xs) (right : missed H ys) :
    missed H (xs ++ ys) :=
  fun x h => (List.mem_append.mp h).elim (left x) (right x)

def pattern (c : Input) (xs : Tests) : Prop :=
  if c.bits ≤ 16 then ∃ n, xs = losses c id n
  else ∃ a b, xs = losses c (addr 0) a ++ losses c (addr 1) b

inductive Patterns : List Body → Tests → Prop where
  | nil : Patterns [] []
  | cons {q : Body} {qs : List Body} {xs ys : Tests}
      (head : pattern q.input xs) (tail : Patterns qs ys) :
      Patterns (q::qs) (xs ++ ys)

/-- Necessary losing prefixes. A completion, a passing last probe or
an unresolved final ticket cannot be used as an additional miss. An
extension to a join supplies an upper witness for an interrupted cut. -/
theorem witness {q : Body} (run : valid H q) :
    ∃ xs, pattern q.input xs ∧ missed H xs ∧ calls q ≤ xs.length + Scan.lanes q.input.bits := by
  unfold valid at run
  split at run
  · next small =>
    obtain ⟨k,h⟩ := run
    obtain ⟨n,last,paid,_⟩ := serial_exact small H q.start q.id
    change total issue (serialRows H q) = DenseSerial.Mass.count n at paid
    rw [← List.take_append_drop k (serialRows H q),total_append,← h] at paid
    refine ⟨losses q.input id n,?_,missList (fun i hi => last.missed i hi),?_⟩
    · rw [pattern,ite_eq_left small]; exact ⟨n,rfl⟩
    rw [losses,List.length_map,List.length_range,Scan.lanes,ite_eq_left small]
    unfold calls
    unfold DenseSerial.Mass.count at paid
    split at paid <;> omega
  · next big =>
    obtain ⟨_,_,_,ns,_,bill,le⟩ := MemoryTail.Source.cut_control (Nat.lt_of_not_ge big) run
    obtain ⟨_,l⟩ := bill.lanes 0 (by decide)
    obtain ⟨_,r⟩ := bill.lanes 1 (by decide)
    refine ⟨losses q.input (addr 0) (atLane ns 0 - 1) ++
      losses q.input (addr 1) (atLane ns 1 - 1),?_,
      join (missList (fun i hi => l.2.1 i (by omega)))
        (missList (fun i hi => r.2.1 i (by omega))),?_⟩
    · rw [pattern,ite_eq_right big]; exact ⟨_,_,rfl⟩
    rw [DenseLaneBounds.total_two bill.len] at le
    simp only [calls,List.length_append,losses,List.length_map,List.length_range,Scan.lanes,ite_eq_right big]
    omega

theorem batchWitness {qs : List Body} (runs : ∀ q ∈ qs, valid H q) :
    ∃ xs, Patterns qs xs ∧ missed H xs ∧ total calls qs ≤ xs.length +
      total (fun q : Body => Scan.lanes q.input.bits) qs := by
  induction qs with
  | nil => exact ⟨[],.nil,by simp [missed],Nat.le_refl _⟩
  | cons q qs ih =>
    obtain ⟨xs,f,l,a⟩ := witness (runs q List.mem_cons_self)
    obtain ⟨ys,d,r,b⟩ := ih (fun j hj => runs j (List.mem_cons_of_mem _ hj))
    refine ⟨xs ++ ys,.cons f d,join l r,?_⟩
    rw [total_cons,List.length_append,total_cons]
    omega

theorem required {z : Capture} {qs : List Body} (h : Covers H z qs) :
    ∃ xs, Patterns qs xs ∧ missed H xs ∧ total issue z.obs ≤ xs.length + z.starts.length +
      total (fun r : StartRow => wide r.bits) z.starts := by
  obtain ⟨xs,pat,miss,le⟩ := batchWitness h.runs
  have p := h.probes.length_eq
  rw [packetCount,allPackets] at p
  have amount := sum_perm h.starts (fun v => Scan.lanes v.2.2)
  rw [ParentDemand.sum_map,ParentDemand.sum_map] at amount
  change total (fun q : Body => Scan.lanes q.input.bits) qs =
    total (fun v : StartRow × Nat => Scan.lanes v.1.bits) z.starts.zipIdx at amount
  have eq : total (fun v : StartRow × Nat => Scan.lanes v.1.bits) z.starts.zipIdx =
      total (fun r : StartRow => Scan.lanes r.bits) z.starts := by
    have a := ParentDemand.sum_map (fun v : StartRow × Nat => v.1)
      (fun r : StartRow => Scan.lanes r.bits) z.starts.zipIdx
    rw [List.zipIdx_map_fst] at a
    exact a.symm
  have price (rs : List StartRow) :
      total (fun r : StartRow => Scan.lanes r.bits) rs = rs.length + total (fun r : StartRow => wide r.bits) rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have one : Scan.lanes r.bits = 1 + wide r.bits := by
        by_cases small : r.bits ≤ 16
        · rw [Scan.lanes,wide,ite_eq_left small,ite_eq_right (Nat.not_lt_of_ge small)]
        · rw [Scan.lanes,wide,ite_eq_right small,ite_eq_left (Nat.lt_of_not_ge small)]
      rw [total_cons,total_cons,List.length_cons,ih,one]
      omega
  rw [amount,eq,price] at le
  exact ⟨xs,pat,miss,by omega⟩

def choices (xs : Tests) (c : Cell) : Finset Value :=
  univ.filter fun v => ∀ x ∈ xs, x.1 = c →
    HashRead.passes (BitVec.ofFin v) x.2 = false

def box (m : Nat) (xs : Tests) :=
  bucket fun t : Blocks.Table m => missed (oracle t) xs

def product (m : Nat) (xs : Tests) :=
  ∏ i : domain m, (choices xs i.val).card

theorem inside {xs : Tests} (h : missed (oracle t) xs) :
    DenseDomain.encode t ∈ Fintype.piFinset (fun i : domain m => choices xs i.val) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold choices
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro x hx same
  simp only [DenseDomain.encode,BitVec.ofFin_toFin,← same]
  exact h x hx

theorem productEq (m : Nat) (xs : Tests) : product m xs =
    (Fintype.piFinset (fun i : domain m => choices xs i.val)).card := by
  rw [Fintype.card_piFinset,product]

theorem box_le (m : Nat) (xs : Tests) : (box m xs).card ≤ product m xs := by
  rw [productEq]
  apply card_le_card_of_injOn (DenseDomain.encode (e := m))
  · intro t ht
    exact inside (mem_bucket.mp ht).2
  · intro t _ u _ eq
    simpa only [DenseDomain.restore_encode] using congrArg DenseDomain.restore eq

theorem exactBox {xs : Tests} (sub : ∀ x ∈ xs, x.1 ∈ domain m) :
    (box m xs).card = product m xs := by
  apply Nat.le_antisymm (box_le m xs)
  rw [productEq]
  apply card_le_card_of_injOn (DenseDomain.restore (e := m))
  · intro v hv
    refine mem_bucket.mpr ⟨mem_univ _,?_⟩
    intro x hx
    let i : domain m := ⟨x.1,sub x hx⟩
    have use : v i ∈ choices xs i.val := Fintype.mem_piFinset.mp hv i
    unfold choices at use
    have h := (mem_filter.mp use).2 x hx rfl
    rw [← DenseDomain.encode_restore v] at h
    change HashRead.passes (BitVec.ofFin
      ((oracle (DenseDomain.restore v) x.1.1 x.1.2).toFin)) x.2 = false at h
    rw [BitVec.ofFin_toFin] at h
    exact h
  · intro v _ w _ eq
    simpa only [DenseDomain.encode_restore] using congrArg DenseDomain.encode eq

theorem addresses (m : Nat) (c : Input) (f : Nat → Nat) (n : Nat) :
    ∀ x ∈ losses c f n, x.1 ∈ domain m := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  change (key c (f i),0) ∈ domain m
  rw [DenseDomain.mem_iff,MemoryTail.key_length]
  omega

theorem onDomain {qs : List Body} {xs : Tests} (h : Patterns qs xs) (m : Nat) :
    ∀ x ∈ xs, x.1 ∈ domain m := by
  induction h with
  | nil => simp
  | @cons q qs xs ys head _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with first | tail
    · unfold pattern at head
      split at head
      · obtain ⟨n,rfl⟩ := head
        exact addresses m _ _ _ _ first
      · obtain ⟨a,b,rfl⟩ := head
        rcases List.mem_append.mp first with l | r
        · exact addresses m _ _ _ _ l
        · exact addresses m _ _ _ _ r
    · exact ih x tail

/-- All but at most one issue per effective lane can be charged to
losing prefixes on this same table. The product is the mass numerator
for a fixed rectangle. It cannot be applied to a selected rectangle
without paying for the selection. -/
theorem registeredLosses {qs : List Body}
    (ok : TerminalReturn.evaluate wire batch b x = some y)
    (rows : linked y = true) (rounds : y.cert.report.rounds = 2)
    (size : y.cert.report.components = 54) (h : Covers (oracle t) y.pair.records qs) :
    ∃ xs, Patterns qs xs ∧ total issue y.pair.records.obs ≤ xs.length + 3430 ∧
      t ∈ box m xs ∧ (box m xs).card = product m xs := by
  obtain ⟨_,_,s,w,_⟩ := five ok rows rounds size
  obtain ⟨xs,pat,miss,count⟩ := required h
  exact ⟨xs,pat,by omega,mem_bucket.mpr ⟨mem_univ _,miss⟩,exactBox (onDomain pat m)⟩

theorem overlap (m : Nat) (xs ys : Tests) :
    box m (xs ++ ys) = box m xs ∩ box m ys := by
  ext t
  simp only [box,mem_bucket,mem_univ,true_and,mem_inter]
  exact ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx),
    fun x hx => h x (List.mem_append_right _ hx)⟩,fun h => join h.1 h.2⟩

def menu (m : Nat) : List Tests → Finset (Blocks.Table m)
  | [] => ∅
  | xs::rest => box m xs ∪ menu m rest

theorem menuBound (m : Nat) (sets : List Tests) :
    (menu m sets).card ≤ total (product m) sets := by
  induction sets with
  | nil => simp [menu,total]
  | cons xs sets ih =>
    rw [menu,total_cons]
    exact (card_union_le ..).trans (Nat.add_le_add (box_le m xs) ih)

theorem inMenu {sets : List Tests} {xs : Tests} (mem : xs ∈ sets)
    (h : missed (oracle t) xs) : t ∈ menu m sets := by
  induction sets with
  | nil => contradiction
  | cons ys sets ih =>
    rw [menu]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact mem_union.mpr (.inl (mem_bucket.mpr ⟨mem_univ _,h⟩))
    · exact mem_union.mpr (.inr (ih rest))

/-- The log family is indexed by the entire population. An absent export
is retained. A present but unsupported export is also a residual. No
second rate for the already paid rare event is added. -/
def missing (m : Nat) (log : Blocks.Table m → Option Capture) :=
  bucket fun t : Blocks.Table m => ¬ ∃ z qs, log t = some z ∧ Covers (oracle t) z qs

def rate (m K : Nat) (log : Blocks.Table m → Option Capture) (sets : List Tests) :=
  bucket fun t : Blocks.Table m => ∃ z qs xs, log t = some z ∧
    Covers (oracle t) z qs ∧ Patterns qs xs ∧ missed (oracle t) xs ∧
    K < total issue z.obs ∧ total issue z.obs ≤ xs.length + z.starts.length +
      total (fun r : StartRow => wide r.bits) z.starts ∧
    ∀ ys ∈ sets, ¬ (∀ x ∈ ys, x ∈ xs)

def alarmSet (m K : Nat) (log : Blocks.Table m → Option Capture) :=
  bucket fun t : Blocks.Table m => ¬ ∃ z, log t = some z ∧ total issue z.obs ≤ K

theorem inclusion (K : Nat) (log : Blocks.Table m → Option Capture) (sets : List Tests) :
    alarmSet m K log ⊆ missing m log ∪ menu m sets ∪ rate m K log sets := by
  intro t ht
  by_cases h : ∃ z qs, log t = some z ∧ Covers (oracle t) z qs
  · obtain ⟨z,qs,atZ,ok⟩ := h
    have big : K < total issue z.obs :=
      Nat.lt_of_not_ge (fun le => (mem_bucket.mp ht).2 ⟨z,atZ,le⟩)
    obtain ⟨xs,pat,miss,count⟩ := required ok
    by_cases cover : ∃ ys ∈ sets, ∀ x ∈ ys, x ∈ xs
    · obtain ⟨ys,mem,sub⟩ := cover
      exact mem_union.mpr (.inl (mem_union.mpr
        (.inr (inMenu mem (fun x hx => miss x (sub x hx))))))
    · refine mem_union.mpr (.inr (mem_bucket.mpr ⟨mem_univ _,z,qs,xs,atZ,ok,pat,miss,big,count,?_⟩))
      exact fun ys mem sub => cover ⟨ys,mem,sub⟩
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_bucket.mpr ⟨mem_univ _,h⟩))))

theorem additional (paid : Finset (Blocks.Table m)) (K : Nat)
    (log : Blocks.Table m → Option Capture) (sets : List Tests) :
    let a := missing m log
    let b := menu m sets
    let c := rate m K log sets
    (paid ∪ alarmSet m K log).card ≤ paid.card + (a \ paid).card +
      (b \ (paid ∪ a)).card + (c \ (paid ∪ a ∪ b)).card := by
  dsimp only
  rw [← DenseCallerCharge.union_count,← DenseCallerCharge.union_count,
    ← DenseCallerCharge.union_count]
  apply card_le_card
  intro t ht
  have hit := inclusion K log sets
  simp only [mem_union] at ht ⊢
  rcases ht with a | b
  · exact Or.inl (Or.inl (Or.inl a))
  · have sub := hit b
    simp only [mem_union] at sub
    tauto

/-- A fixed valid first owner already obstructs *every* K satisfying
this 2^26-slot sufficient preflight, even after exact paid overlap.
This is a full-dispatch subexperiment, not an assertion of reachability
for every registered input. -/
def noRoom (m K : Nat) (a : DenseFirstExternal.Commitment) :=
  bucket fun t : Blocks.Table m => ∀ p : DenseCaller.Policy,
    let H := oracle t
    let z := DenseCaller.execute H (MemoryTail.active a H) 0 0 p
    K < total issue z.records ∧ slotCapacity < z.records.length

theorem obstruction {a : DenseFirstExternal.Commitment} {K v : Nat}
    (validOwner : a.valid = true) (room : 1712 ≤ m+10)
    (fit : Space.slotsDone K 1487 eventLimit ≤ slotCapacity)
    (paid : Finset (Blocks.Table m)) (small : v ≤ 2916) :
    DenseFirstJoint.units v * 2^47 * Fintype.card (Blocks.Table m) <
      (paid.card + (noRoom m K a \ paid).card) * 2^256 := by
  have cap := (Space.illustration K).1.mp fit
  have sub : MemoryTail.Diagnostic.omitted m a ⊆ noRoom m K a := by
    intro t ht
    refine mem_bucket.mpr ⟨mem_univ _,?_⟩
    intro p
    have hit := (mem_bucket.mp ht).2 p
    obtain ⟨_,slots,gap⟩ := hit
    have cost : diagnostic.probes = 33324802 := rfl
    exact ⟨by omega,slots⟩
  refine lt_of_lt_of_le (MemoryTail.Diagnostic.obstruction validOwner room paid small)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _))
  exact card_le_card (fun _ h => mem_sdiff.mpr
    ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)

end Envelope
end


#print axioms sum_perm
#print axioms sum_map
#print axioms unitCost
#print axioms atBits
#print axioms wide
#print axioms units
#print axioms Route.Row
#print axioms Route.width
#print axioms Route.lookup
#print axioms Route.tag
#print axioms Route.allowed
#print axioms Route.label
#print axioms Route.nonceOK
#print axioms Route.identifies
#print axioms Route.operand
#print axioms Route.readRows
#print axioms Route.memory
#print axioms Route.hitCost
#print axioms Route.foldCost
#print axioms Route.columns
#print axioms Route.noSecond
#print axioms Route.checkProgram
#print axioms Route.recover
#print axioms Route.ordered
#print axioms Route.component
#print axioms Route.per
#print axioms Route.due
#print axioms Route.grouped
#print axioms Route.one
#print axioms Route.audit
#print axioms Route.saving
#print axioms Route.profile
#print axioms Route.scheduleBounds
#print axioms Route.light
#print axioms Route.numberProfile
#print axioms Route.wideProfile
#print axioms Route.slotLimit
#print axioms Route.saved
#print axioms Route.chain
#print axioms Route.ceiling
#print axioms linked
#print axioms physicalRows
#print axioms zipped
#print axioms history
#print axioms above
#print axioms five
#print axioms Scan.Job
#print axioms Scan.Ticket
#print axioms Scan.State
#print axioms Scan.initial
#print axioms Scan.pull
#print axioms Scan.pulled
#print axioms Scan.Starts
#print axioms Scan.Tape
#print axioms Scan.bits
#print axioms Scan.origin
#print axioms Scan.newWork
#print axioms Scan.returned
#print axioms Scan.debt
#print axioms Scan.live
#print axioms Scan.reported
#print axioms Scan.lanes
#print axioms Scan.bump
#print axioms Scan.counts
#print axioms Scan.idle
#print axioms Scan.reportKey
#print axioms Scan.reference
#print axioms Scan.tick
#print axioms Scan.beginJob
#print axioms Scan.post
#print axioms Scan.finish
#print axioms Scan.retire
#print axioms Scan.step
#print axioms Scan.Change
#print axioms Scan.post_cost
#print axioms Scan.finish_cost
#print axioms Scan.retire_cost
#print axioms Scan.step_cost
#print axioms Scan.fold
#print axioms Scan.scan
#print axioms Scan.issued
#print axioms Scan.completed
#print axioms Scan.balance
#print axioms Scan.split
#print axioms Scan.closed
#print axioms Scan.settled
#print axioms Bill.bucket
#print axioms Bill.byWidth
#print axioms Bill.snapshot
#print axioms Bill.gaps
#print axioms Bill.mark
#print axioms Bill.dg
#print axioms Bill.verifies
#print axioms Bill.indicesOf
#print axioms Bill.sameIDs
#print axioms Bill.sameLength
#print axioms Bill.code
#print axioms Bill.layout
#print axioms Bill.marks
#print axioms Bill.shape
#print axioms Bill.openFile
#print axioms Bill.exactFile
#print axioms Space.Credit
#print axioms Space.allowance
#print axioms Space.funds
#print axioms Space.adjust
#print axioms Space.next
#print axioms Space.localPrice
#print axioms Space.move
#print axioms Space.cost
#print axioms Space.check
#print axioms Space.controls
#print axioms Space.atomics
#print axioms Space.slotsDone
#print axioms Space.bytesDone
#print axioms Space.slotsOpen
#print axioms Space.bytesOpen
#print axioms Space.completeBound
#print axioms Space.cutBound
#print axioms Space.illustration
#print axioms Space.headroom
#print axioms fileOK
#print axioms registered
#print axioms quotaGap
#print axioms Envelope.stronger
#print axioms Envelope.liftMiss
#print axioms Envelope.wideLimit
#print axioms Envelope.serialLimit
#print axioms Envelope.Body
#print axioms Envelope.serialRows
#print axioms Envelope.valid
#print axioms Envelope.calls
#print axioms Envelope.bodyPrice
#print axioms Envelope.packet
#print axioms Envelope.packetCount
#print axioms Envelope.allPackets
#print axioms Envelope.header
#print axioms Envelope.expected
#print axioms Envelope.Covers
#print axioms Envelope.bodySum
#print axioms Envelope.covered
#print axioms Envelope.maxIssued
#print axioms Envelope.alarm
#print axioms Envelope.simultaneous
#print axioms Envelope.high
#print axioms Envelope.high_sub
#print axioms Envelope.common
#print axioms Envelope.Test
#print axioms Envelope.Tests
#print axioms Envelope.losses
#print axioms Envelope.missed
#print axioms Envelope.missList
#print axioms Envelope.join
#print axioms Envelope.pattern
#print axioms Envelope.Patterns
#print axioms Envelope.witness
#print axioms Envelope.batchWitness
#print axioms Envelope.required
#print axioms Envelope.choices
#print axioms Envelope.box
#print axioms Envelope.product
#print axioms Envelope.inside
#print axioms Envelope.productEq
#print axioms Envelope.box_le
#print axioms Envelope.exactBox
#print axioms Envelope.addresses
#print axioms Envelope.onDomain
#print axioms Envelope.registeredLosses
#print axioms Envelope.overlap
#print axioms Envelope.menu
#print axioms Envelope.menuBound
#print axioms Envelope.inMenu
#print axioms Envelope.missing
#print axioms Envelope.rate
#print axioms Envelope.alarmSet
#print axioms Envelope.inclusion
#print axioms Envelope.additional
#print axioms Envelope.noRoom
#print axioms Envelope.obstruction

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ParentDemand
