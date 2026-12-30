import NativeWorkAppDenseRace
import NativeWorkAppDenseShuffle

/-!
Draw the query stream on the same table as the search. Reuse
the verified winner as the first block. Keep the entire last block
as the input of the fresh draw, including its unused query word.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSqueeze
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseContest (Policy search)
open DenseRace (spec)
open DenseHarvest (answer)
open DenseDispatch (Oracle concrete key low high)
open DenseJournal (Call Checked nextCall fixed)
open DenseCascade (hashes)
open DenseBoundary (base)
open DenseDriver (Result)
local notation "dec6" => Host.Tower.decode

structure Packet where
  nonce : Nat
  raw : Words
  last : Seed
  fresh : Seed

def Packet.delta (p : Packet) := Ext.get ((List.ofFn p.fresh).map reduceRaw) 0
def Packet.order (p : Packet) := DenseWhir.ordered base p.raw
def Packet.words (p : Packet) : Words := [low p.nonce,high p.nonce]

def expand (n : Nat) (d : Seed) : Call Packet :=
  nextCall (DenseCascade.draw d 31) fun pair =>
  nextCall (DenseJournal.read (List.ofFn pair.2)) fun fresh =>
  DenseJournal.fixed ⟨n,pair.1,pair.2,fresh⟩

def packet (H : Oracle) (n : Nat) (d : Seed) : Packet :=
  let ch := Gkr.draw (hashes H) d 31
  ⟨n,ch.1,ch.2,(hashes H).hash (List.ofFn ch.2)⟩

structure Response where
  worker : Result
  output : Option Packet

def after (r : Result) : Call Response :=
  match answer r with
  | none => DenseJournal.fixed ⟨r,none⟩
  | some (n,d) => nextCall (expand n d) fun p => DenseJournal.fixed ⟨r,some p⟩

def send (s : Seed) (a : Policy) := nextCall (search (spec s) a) after

variable {H : Oracle} {s d : Seed} {n : Nat} {a : Policy}

theorem certified (m : Nat) (n : Nat) (d : Seed) : Checked m (expand n d) := by
  apply DenseJournal.compose (DenseCascade.drawn ..)
  intro x
  apply DenseJournal.compose (DenseJournal.ordinary (by simp))
  exact fun _ => DenseJournal.constant ..

theorem checked (m : Nat) (s : Seed) (a : Policy) : Checked m (send s a) := by
  apply DenseJournal.compose (DenseContest.checked ..)
  intro r
  unfold after
  split
  · exact DenseJournal.constant ..
  · exact DenseJournal.compose (certified ..) (fun _ => DenseJournal.constant ..)

theorem sequence_length (h : Hashes) (d : Seed) (k : Nat) :
    (Gkr.draw h d k).1.length = 8*k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Gkr.draw,List.length_append,List.length_ofFn]
    by_cases eq : k = 0
    · subst k; rfl
    · rw [ite_eq_right eq,ih,Nat.mul_succ,Nat.add_comm]

attribute [local irreducible] Gkr.draw DenseCascade.draw DenseWhir.ordered DenseContest.search

theorem exact_draw (H : Oracle) (n : Nat) (d : Seed) :
    let e := expand n d H
    let p := packet H n d
    e.value = p ∧ p.raw.length = 248 ∧ p.order.length = 328 ∧
      e.log = (DenseCascade.draw d 31 H).log ++
        [.full (List.ofFn p.last) (H (List.ofFn p.last))] ∧ e.log.length = 31 := by
  obtain ⟨eq,len⟩ := DenseCascade.drawn_value d 31 H
  dsimp only [expand,nextCall,DenseJournal.fixed,packet]
  rw [eq]
  refine ⟨rfl,sequence_length (hashes H) d 31,DenseShuffle.slot_count _,rfl,?_⟩
  rw [List.length_append,len]
  rfl

theorem no_return (miss : answer (search (spec s) a H).value = none) :
    let q := search (spec s) a H
    send s a H = ⟨⟨q.value,none⟩,q.log⟩ := by
  simp only [send,nextCall,after,miss,DenseJournal.fixed,List.append_nil]

theorem success (win : answer (search (spec s) a H).value = some (n,d)) :
    let q := search (spec s) a H
    let r := send s a H
    r.value = ⟨q.value,some (packet H n d)⟩ ∧
      r.log = q.log ++ (expand n d H).log ∧ r.log.length = q.log.length + 31 := by
  obtain ⟨same,_,_,_,length⟩ := exact_draw H n d
  simp only [send,nextCall,after,win,DenseJournal.fixed,List.append_nil,same,List.length_append,length,
    and_self]

theorem from_scan {t : Nat} {os : List CPU.Bridge.Sequence.Observed.Observation}
    {u : DenseRace.Scan}
    (ok : (.start 4::os).foldlM (DenseRace.step s) (DenseRace.initial t) = some u)
    (win : DenseRace.result u.phase = some (n,d)) :
    let a := DenseRace.policy s t os
    let r := send s a concrete
    r.value.output = some (packet concrete n d) ∧
      r.value.worker.records = .start 4::os ∧
      r.log.length = r.value.worker.reads.length + 31 := by
  obtain ⟨seq,_,out,reads⟩ := DenseRace.match_search ok
  have h := out.symm.trans win
  obtain ⟨eq,_,len⟩ := success h
  simp only [eq,len,seq,reads,and_self]

#print axioms certified
#print axioms checked
#print axioms sequence_length
#print axioms exact_draw
#print axioms no_return
#print axioms success
#print axioms from_scan

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSqueeze
