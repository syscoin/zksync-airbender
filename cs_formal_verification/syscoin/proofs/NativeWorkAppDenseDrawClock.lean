import NativeWorkAppDenseDrawOrder
import NativeWorkAppDenseExtended

/-!
Retain the absolute worker count immediately after each event.
A report is an odd event. It follows verification and the digest.
The worker count includes every packet, even those with no event.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawClock
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete

structure Clock where
  tick : Nat := 0
  rev : List (Nat × Nat) := []

def emit (tick : Nat) : Observation → List (Nat × Nat)
  | .event k => [(k,tick+1)]
  | _ => []

def step (c : Clock) (o : Observation) : Clock :=
  ⟨c.tick+1, emit c.tick o ++ c.rev⟩

def chunk (c : Clock) (pos : Nat) (xs : List Observation) : Option Clock :=
  if c.tick = pos then some (xs.foldl step c) else none

def events : Nat → List Observation → List (Nat × Nat)
  | _, [] => []
  | t, o::os => emit t o ++ events (t+1) os

def checked (c : Clock) (n : Nat) : Option (List Nat) := do
  let rows := c.rev.reverse
  guard (c.tick == n && rows.map Prod.fst == List.range 72)
  return rows.map Prod.snd

def stops (ts : List Nat) := (List.range 36).map fun i => ts[2*i+1]?.getD 0

variable {c d : Clock} {p n : Nat} {os xs ys : List Observation}

theorem summary (t : Nat) (rows : List (Nat × Nat)) (os : List Observation) :
    os.foldl step ⟨t,rows⟩ = ⟨t+os.length,(events t os).reverse ++ rows⟩ := by
  induction os generalizing t rows with
  | nil => rfl
  | cons o os ih =>
    rw [List.foldl_cons,step,ih,events,List.reverse_append,List.append_assoc,
      List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    cases o <;> rfl

theorem indexed (t : Nat) (i k : Nat) (os : List Observation) :
    (k,t+i+1) ∈ events t os ↔ os[i]? = some (.event k) := by
  induction os generalizing t i with
  | nil => simp [events]
  | cons o os ih =>
    rw [events,List.mem_append]
    cases i with
    | zero =>
      have miss : (k,t+0+1) ∉ events (t+1) os := by
        have greater : ∀ t u, u ≤ t → (k,u) ∉ events t os := by
          clear ih
          induction os with
          | nil => simp [events]
          | cons y ys hyp =>
            intro t u h
            have a : u ≠ t+1 := by omega
            have b := hyp (t+1) u (by omega)
            cases y <;> simp [events,emit,a,b]
        exact greater _ _ (by omega)
      cases o <;> simp [emit,miss,eq_comm]
    | succ i =>
      rw [show t+i.succ+1 = t+1+i+1 by omega,ih,List.getElem?_cons_succ]
      have a : t+1+i ≠ t := by omega
      cases o <;> simp [emit,a]

inductive Trace : List NC4.Sparse.Byte → ObservationWire.Stream → Clock → Prop where
  | init : Trace [] ObservationWire.initial {}
  | push {bs more a b c d xs} : Trace bs a c →
      ObservationWire.feed a more = some (xs,b) →
      chunk c a.count xs = some d → Trace (bs ++ more) b d

theorem trace {bs : List NC4.Sparse.Byte} {s : ObservationWire.Stream} (h : Trace bs s c) :
    ∃ os, ObservationWire.Reached bs os s ∧ c = os.foldl step {} := by
  induction h with
  | init => exact ⟨[],ObservationWire.empty,rfl⟩
  | @push bs more a b c d xs _ feed take ih =>
    obtain ⟨ys,prev,rfl⟩ := ih
    refine ⟨ys++xs,(ObservationWire.feed_iff prev).mp feed,?_⟩
    rw [List.foldl_append]
    unfold chunk at take
    split at take <;> first | exact (Option.some.inj take).symm | contradiction

theorem in_range (t : Nat) (os : List Observation) (k u : Nat)
    (atPos : (k,u) ∈ events t os) : t < u ∧ u ≤ t + os.length := by
  induction os generalizing t with
  | nil => simp [events] at atPos
  | cons o os ih =>
    rw [events,List.mem_append] at atPos
    rw [List.length_cons]
    rcases atPos with hd | tl
    · cases o <;> simp [emit] at hd
      omega
    · have := ih _ tl
      omega

theorem position {ts : List Nat} (ok : checked (os.foldl step {}) n = some ts) :
    os.length = n ∧ ts.length = 72 ∧
    ∀ i < 36, ∃ j, (stops ts)[i]? = some (j+1) ∧ os[j]? = some (.event (2*i+1)) := by
  simp only [summary,Nat.zero_add,List.append_nil,checked,List.reverse_reverse,
    guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,test,r⟩ := ok
  split at test <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  cases r
  have len := congrArg List.length h.2
  rw [List.length_map,List.length_range] at len
  refine ⟨h.1,by rw [List.length_map,len],?_⟩
  intro i lt
  have short : 2*i+1 < (events 0 os).length := by omega
  obtain ⟨k,u,atPos⟩ : ∃ k u, (events 0 os)[2*i+1]? = some (k,u) := by
    rw [List.getElem?_eq_getElem short]
    exact ⟨_,_,rfl⟩
  have id := congrArg (fun l : List Nat => l[2*i+1]?) h.2
  simp only [List.getElem?_map,atPos,Option.map_some,List.getElem?_range
    (show 2*i+1 < 72 by omega),Option.some.injEq] at id
  subst k
  have mem := List.mem_of_getElem? atPos
  have pos := (in_range _ _ _ _ mem).1
  cases u with
  | zero => omega
  | succ j =>
    refine ⟨j,?_,(indexed 0 j (2*i+1) os).mp (by rwa [Nat.zero_add])⟩
    simp only [stops,List.getElem?_map,List.getElem?_range lt,Option.map_some,atPos,
      Option.getD_some]

theorem reports {bs : List NC4.Sparse.Byte} {s : ObservationWire.Stream} {ts : List Nat}
    (h : Trace bs s c) (eof : ObservationWire.finish s = true)
    (ok : checked c s.count = some ts) :
    ∃ os, ObservationWire.decode bs = some os ∧ os.length = s.count ∧ ts.length = 72 ∧
      ∀ i < 36, ∃ j, (stops ts)[i]? = some (j+1) ∧ os[j]? = some (.event (2*i+1)) := by
  obtain ⟨os,prev,rfl⟩ := trace h
  exact ⟨os,(ObservationWire.finish_iff prev).mp eof,position ok⟩

def widths := (1 + (DenseAbsorbs.plan.map (fun k => k.blocks-1)).sum) ::
  DenseResume.schedule.map DenseResume.added

def expand (ts : List Nat) :=
  ((stops ts).zip widths).flatMap fun r => List.replicate r.2 r.1

theorem layout : widths.length = 36 ∧ widths.sum = 77 ∧
    widths.take 5 = [24,0,0,0,31] := by
  rw [widths,DenseAbsorbs.sizes.2.2.2.2]
  decide +kernel

theorem counts (ts : List Nat) : (expand ts).length = 77 := by
  have len : (stops ts).length = widths.length := by
    rw [stops,List.length_map,List.length_range,layout.1]
  have count (ys xs : List Nat) (eq : ys.length = xs.length) :
      ((ys.zip xs).flatMap (fun r => List.replicate r.2 r.1)).length = xs.sum := by
    induction ys generalizing xs with
    | nil => cases xs <;> simp_all
    | cons y ys ih =>
      cases xs with
      | nil => simp at eq
      | cons x xs =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        simp only [List.zip_cons_cons,List.flatMap_cons,List.length_append,List.length_replicate,
          List.sum_cons,ih _ eq]
  exact (count _ _ len).trans layout.2.1

#print axioms summary
#print axioms indexed
#print axioms trace
#print axioms in_range
#print axioms position
#print axioms reports
#print axioms layout
#print axioms counts

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawClock
