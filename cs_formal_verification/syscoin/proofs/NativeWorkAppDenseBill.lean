import NativeWorkAppDensePump
import NativeWorkAppDenseSerialMass

/-!
Charge every parallel issue, including misses, candidates in unfinished
blocks, and the losing lane. Uniqueness here is scoped to one launch.
The final full digest may have a sentinel address absent from the probes.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBill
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
open DenseDispatch (Command Plan Public dispatch reservation visible mask clean)
open Observed (Pending pop idle)
open DenseLocks (Safe Valid)
variable {c : Input} {s : Pool} {t k i sid : Nat} {x : Lane} {p : Packet} {ps qs : Pending}
open DenseCaller (Segment execute Policy)
open DenseDriver (partialKey)
open DenseMinimum (ResultOK sentinel)
open DenseExposure (seen slots)
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] Fintype.card

def probe (H : Oracle) (c : Input) (n : Nat) : Exposure :=
  .partialWord (key c n) (H (key c n) 0)

structure Account (H : Oracle) (c : Input) (ns : List Nat) (es : List Exposure) : Prop where
  count : es.length = ns.sum
  unique : (es.map partialKey).Nodup
  entry : ∀ e ∈ es, ∃ i n j, ns[i]? = some n ∧ i < c.width ∧ j < n ∧
    nonce c.width i j < limit ∧ e = probe H c (nonce c.width i j)

variable {H : Oracle} {es : List Exposure} {ns : List Nat} {n : Nat}

theorem initial (H : Oracle) (c : Input) : Account H c (c.initial.lanes.map Lane.count) [] := by
  refine ⟨?_,by simp,by simp⟩
  simp [Input.initial]

theorem increment {xs : List Nat} (pos : xs[i]? = some n) :
    (xs.set i (n+1)).sum = xs.sum + 1 := by
  induction xs generalizing i with
  | nil => simp at pos
  | cons a tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst a
      simp [Nat.add_right_comm]
    | succ j =>
      rw [List.getElem?_cons_succ] at pos
      simp [ih pos,Nat.add_assoc]

theorem add (prev : Account H c ns es) (pos : ns[i]? = some n)
    (lane : i < c.width) (lt : nonce c.width i n < limit) :
    Account H c (ns.set i (n+1)) (es ++ [probe H c (nonce c.width i n)]) := by
  refine ⟨by simp [prev.count,increment pos],?_,?_⟩
  · rw [List.map_append,List.nodup_append]
    refine ⟨prev.unique,by simp,?_⟩
    intro a ha b hb eq
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,m,j,read,hw,hi,bound,rfl⟩ := prev.entry e mem
    simp only [List.map_singleton,List.mem_singleton] at hb
    rw [hb] at eq
    have same := ((DenseSerial.Mass.key_iff bound lt).mp
      (show key c (nonce c.width w j) = key c (nonce c.width i n) from eq)).2
    obtain ⟨rfl,rfl⟩ := NativeWorkSchedule.nonce_injective hw lane same
    rw [pos] at read
    cases read
    omega
  · intro e mem
    have updated := List.getElem?_set_self (a := n+1) (List.getElem?_eq_some_iff.mp pos).choose
    rcases List.mem_append.mp mem with old|fresh
    · obtain ⟨w,m,j,read,hw,hi,bound,rfl⟩ := prev.entry _ old
      by_cases eq : i = w
      · subst w
        rw [pos] at read
        cases read
        exact ⟨_,_,_,updated,hw,by omega,bound,rfl⟩
      · exact ⟨w,m,j,by rw [List.getElem?_set_ne eq,read],hw,hi,bound,rfl⟩
    · exact ⟨i,n+1,n,updated,lane,by omega,lt,List.mem_singleton.mp fresh⟩

theorem unchanged {xs : List Lane} {y : Lane} (pos : xs[i]? = some x) (eq : y.count = x.count) :
    (xs.set i y).map Lane.count = xs.map Lane.count := by
  rw [List.map_set,eq]
  have h : (xs.map Lane.count)[i]? = some x.count := by rw [List.getElem?_map,pos]; rfl
  obtain ⟨lt,atPos⟩ := List.getElem?_eq_some_iff.mp h
  rw [← atPos,List.set_getElem_self]

theorem next (ok : Safe c t s) (prev : Account H c (s.lanes.map Lane.count) es)
    {cmd : Command} {v : Plan} (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    Account H c ((v.action.run H).pool.lanes.map Lane.count)
      (es ++ (DenseDriver.worker ⟨t,sid,.live c s⟩ c v).see H) := by
  cases cmd with
  | issue w =>
    obtain ⟨y,pos,_,bound,rfl⟩ := DenseDispatch.issue step
    have read : (s.lanes.map Lane.count)[w.toNat]? = some y.count := by
      rw [List.getElem?_map,pos]; rfl
    simp only [reservation,DenseDispatch.Request.run,List.map_set,DenseDriver.worker,Node.see]
    exact add prev read (DenseEnabled.bit_index ok pos).1 bound
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨x,lane,_,_,out⟩ := step
    cases out
    simp only [DenseDispatch.Request.run,DenseDriver.worker,Node.see,List.append_nil]
    rw [unchanged lane]
    · exact prev
    · rfl
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨x,lane,_,_,_,_,out⟩ := step
    cases out
    simp only [DenseDispatch.Request.run,DenseDriver.worker,Node.see,List.append_nil]
    rw [unchanged lane]
    · exact prev
    · rfl
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,_,x,lane,_,_,out⟩ := step
    cases out
    simp only [DenseDispatch.Request.run,DenseDriver.worker,Node.see,List.append_nil]
    rw [unchanged lane]
    · exact prev
    · rfl

theorem path {notices : List Signal} {os : List Observation} {reads : List Exposure}
    {last : Nat} {u : Pool} (seg : Segment H c sid t s notices os reads last u)
    (ok : Safe c t s) (prev : Account H c (s.lanes.map Lane.count) es) :
    Account H c (u.lanes.map Lane.count) (es ++ reads) := by
  induction seg generalizing es with
  | done => simpa only [List.append_nil] using prev
  | more step _ ih =>
    rw [← List.append_assoc]
    exact ih (DenseLocks.advance H ok step) (next ok prev step)

theorem footprint (record : Account H c ns es) :
    seen es = (es.map partialKey).toFinset ×ˢ ({0} : Finset (Fin 8)) := by
  ext p
  simp only [seen,mem_biUnion,List.mem_toFinset,mem_product,mem_singleton,List.mem_map]
  constructor
  · rintro ⟨e,mem,h⟩
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := record.entry _ mem
    simp only [probe,slots,mem_singleton] at h
    subst p
    exact ⟨⟨_,mem,rfl⟩,rfl⟩
  · rintro ⟨⟨e,mem,eq⟩,zero⟩
    refine ⟨e,mem,?_⟩
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := record.entry _ mem
    rw [probe,slots,mem_singleton]
    exact Prod.ext eq.symm zero

def cost (ns : List Nat) (n : Nat) := ns.sum + if n = sentinel then 8 else 7

theorem support (record : Account H c ns es) (out : ResultOK H c es n) :
    (seen (es ++ [.full (key c n) (H (key c n))])).card = cost ns n := by
  let k := key c n
  let cells := (es.map partialKey).toFinset
  have width : cells.card = ns.sum := by
    unfold cells
    rw [List.toFinset_card_of_nodup record.unique,List.length_map,record.count]
  have inj : Function.Injective (fun i : Fin 8 => (k,i)) := fun _ _ h => (Prod.mk.inj h).2
  let a := cells ×ˢ ({0} : Finset (Fin 8))
  let b := (univ : Finset (Fin 8)).image (fun i => (k,i))
  have ca : a.card = ns.sum := by simp [a,width]
  have cb : b.card = 8 := by
    unfold b
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  rw [DenseExposure.append,footprint record,DenseExposure.cons,DenseExposure.empty,union_empty,slots]
  change (a ∪ b).card = _
  have sum := card_union_add_card_inter a b
  have overlap : a ∩ b = if k ∈ cells then {(k,0)} else ∅ := by
    ext ⟨x,i⟩
    by_cases eq : x = k
    · subst x
      by_cases h : k ∈ cells <;> simp [a,b,h]
      exact eq_comm
    · simp [a,b,Ne.symm eq]
      split <;> simp [eq]
  unfold cost
  rcases out.best_ok with eq|⟨small,visit,_⟩
  · have absent : k ∉ cells := by
      intro h
      obtain ⟨e,inLog,keyEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨_,_,_,_,_,_,lt,rfl⟩ := record.entry _ inLog
      have keyNe : ∀ m < limit, key c m ≠ key c sentinel := by
        intro m bound same
        have lo : low m = low sentinel := by
          simp [key] at same
          exact same.1
        have hi : high m = high sentinel := by
          simp [key] at same
          exact same.2
        have packed := DenseSerial.packed bound
        rw [lo,hi] at packed
        have x : Statement.packedNonce (low sentinel) (high sentinel) = sentinel := by decide +kernel
        rw [x] at packed
        unfold limit at bound
        unfold sentinel at packed
        omega
      exact keyNe _ lt (keyEq.trans (congrArg (key c) eq))
    rw [overlap,ite_eq_right absent,card_empty] at sum
    rw [ite_eq_left eq]
    omega
  · have present : k ∈ cells := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,visit,rfl⟩)
    have ne : n ≠ sentinel := by
      have := DenseRank.constants.1
      unfold DenseMinimum.endIndex at small
      unfold sentinel
      omega
    rw [overlap,ite_eq_left present,card_singleton] at sum
    rw [ite_eq_right ne]
    omega

theorem tally {os : List Observation} {signals : List Signal} {last : Nat} {u : Pool}
    (seg : Segment H c sid t c.initial signals os es last u) :
    Account H c (u.lanes.map Lane.count) es :=
  path seg (DenseLocks.start _ _) (initial _ _)

theorem exact_count (e : Nat) (H : Oracle) (policy : Policy) (multi : 16 < c.bits)
    (bits : c.bits ≤ 32) :
    ∃ ns os es last u, Segment H c 0 1 c.initial ns os es last u ∧
      Account H c (u.lanes.map Lane.count) es ∧
      (execute H c 0 0 policy).reads = es ++ [.full (key c u.best) (H (key c u.best))] ∧
      (DenseDomain.matching e H (DenseCaller.control c 0 policy) DenseCaller.fuelBound).card *
          (2^32)^(cost (u.lanes.map Lane.count) u.best) = Fintype.card (Blocks.Table e) := by
  obtain ⟨ns,os,es,last,u,seg,out,eq,_⟩ := DenseMinimum.first H policy multi bits 0 0
  have recd := tally seg
  refine ⟨ns,os,es,last,u,seg,recd,eq,?_⟩
  have h := DenseDomain.exact_count e H (DenseCaller.control c 0 policy) DenseCaller.fuelBound
  change _ * (2^32)^(seen (execute H c 0 0 policy).reads).card = _ at h
  rwa [eq,support recd out] at h

theorem measured {selector : DensePump.Selector} (multi : 16 < c.bits) (bits : c.bits ≤ 32)
    {last start : Nat} {u : Pool} (done : DensePump.pump H c start sid selector = some (last,u)) :
    (seen (execute H c start sid (fun _ => selector)).reads).card =
      cost (u.lanes.map Lane.count) u.best := by
  obtain ⟨_,_,_,_,_,result,path,out,eq⟩ := DensePump.correct H selector multi bits start sid
  rw [done] at result
  cases result
  rw [eq]
  exact support (tally path) out

#print axioms initial
#print axioms increment
#print axioms add
#print axioms unchanged
#print axioms next
#print axioms path
#print axioms footprint
#print axioms support
#print axioms tally
#print axioms exact_count
#print axioms measured

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBill
