import NativeWorkAppDenseDrawReceipt

/-!
Relate the worker checker to the stream of draw records. The fifth
join marker is followed immediately by its digest and report even in
the mixed stream. No advance can use either intervening position.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawJoin
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDrawOrder (Advances before stamp)
open DenseDrawClock (expand checked)
open DenseDrawReceipt (tick)
open DenseMixTrace (Row)
open DenseWorkers (Job)
variable {ts : List Nat} {os : List Observation} {n : Nat} {ds : Advances} {js : List Job}
variable {pre post : List DenseMixTrace.Row} {job : Job}

theorem marker {k i : Nat} (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (found : os[i]? = some (.event k)) : tick ts k = i+1 := by
  simp only [DenseDrawClock.summary,Nat.zero_add,List.append_nil,checked,List.reverse_reverse,
    guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,test,r⟩ := ok
  split at test <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  cases r
  have mem : (k,i+1) ∈ DenseDrawClock.events 0 os := by
    simpa only [Nat.zero_add] using (DenseDrawClock.indexed 0 i k os).mpr found
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
  have len := congrArg List.length h.2
  rw [List.length_map,List.length_range] at len
  have atPos := (List.getElem?_eq_getElem hj).trans (congrArg some eq)
  have id := congrArg (fun l : List Nat => l[j]?) h.2
  simp only [List.getElem?_map,atPos,Option.map_some,List.getElem?_range
    (show j < 72 by omega),Option.some.injEq] at id
  subst k
  simp only [tick,List.getElem?_map,atPos,Option.map_some,Option.getD_some]

theorem gap (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (p : Nat) (lo : tick ts 8 ≤ p) (hi : p < tick ts 9) :
    p ∉ expand ts := by
  obtain ⟨_,left,_⟩ := DenseDrawReceipt.fifth ok
  obtain ⟨rest,r⟩ := DenseDrawReceipt.first ts
  have sorted := (DenseDrawWeave.ordered ok).1
  rw [r,List.pairwise_append] at sorted
  rw [r]
  intro mem
  rcases List.mem_append.mp mem with l | tail
  · have := (List.mem_replicate.mp l).2
    omega
  rcases List.mem_append.mp tail with h | h
  · have := (List.mem_replicate.mp h).2
    omega
  exact Nat.not_le_of_gt hi ((List.pairwise_append.mp sorted.2.1).2.2 _ (by simp) _ h)

theorem markerAfter (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    {k : Nat} {x y : List Observation} (seq : os = x ++ .event k :: y) :
    tick ts k = x.length+1 := by
  apply marker ok
  rw [seq,List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero]

theorem matched (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (cut : DenseMixCut.Fifth js pre job)
    (seq : os = pre.flatMap DenseMixTrace.events ++ post.flatMap DenseMixTrace.events) :
    tick ts 8 = (pre.flatMap DenseMixTrace.events).length := by
  obtain ⟨earlier,eq⟩ := cut.front.last
  rw [eq,List.append_assoc,List.singleton_append] at seq
  rw [markerAfter ok seq,eq,List.length_append,List.length_singleton]


theorem nextRow {rows : List DenseMixTrace.Row} {o : Observation} {ys : List Observation}
    {p : Nat} (head : rows.flatMap DenseMixTrace.events = o :: ys)
    (miss : p ∉ (stamp p rows).map Prod.fst) :
    ∃ tail, rows = .worker o :: tail ∧ tail.flatMap DenseMixTrace.events = ys := by
  cases rows with
  | nil => simp at head
  | cons row rows =>
    cases row with
    | regular k => simp [stamp] at miss
    | worker x =>
      simp only [List.flatMap_cons,DenseMixTrace.events,List.singleton_append,
        List.cons.injEq] at head
      exact ⟨rows,by rw [head.1],head.2⟩

theorem immediate (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (mix : DenseDrawOrder.decode os ds = some (pre ++ post))
    (clk : ds.map Prod.fst = expand ts)
    (cut : DenseMixCut.Fifth js pre job)
    {ys : List Observation}
    (later : post.flatMap DenseMixTrace.events = .digest 8 job.digest :: .event 9 :: ys) :
    tick ts 8 = (pre.flatMap DenseMixTrace.events).length ∧
    tick ts 9 = tick ts 8+2 ∧
    ∃ tail, post = .worker (.digest 8 job.digest) :: .worker (.event 9) :: tail := by
  obtain ⟨ev,eq⟩ := (DenseDrawOrder.corresponds ..).mp mix
  rw [List.flatMap_append] at ev
  have mark := matched ok cut ev.symm
  have seq : os = (pre.flatMap DenseMixTrace.events ++ [.digest 8 job.digest]) ++ .event 9 :: ys := by
    rw [← ev,later,List.append_assoc,List.singleton_append]
  have next := markerAfter ok seq
  rw [List.length_append,List.length_singleton,← mark] at next
  rw [DenseDrawOrder.appended,Nat.zero_add,← mark] at eq
  rw [← eq,List.map_append] at clk
  have miss (p : Nat) (lo : tick ts 8 ≤ p) (hi : p < tick ts 9) :
      p ∉ (stamp (tick ts 8) post).map Prod.fst := by
    intro mem
    exact gap ok _ lo hi (by rw [← clk]; exact List.mem_append.mpr (Or.inr mem))
  obtain ⟨rows,r,step⟩ := nextRow later (miss _ le_rfl (by omega))
  have none := miss (tick ts 8+1) (by omega) (by omega)
  rw [r,stamp] at none
  obtain ⟨tail,l,_⟩ := nextRow step none
  exact ⟨mark,next,tail,by rw [r,l]⟩

theorem visible (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (mix : DenseDrawOrder.decode os ds = some (pre ++ post))
    (clk : ds.map Prod.fst = expand ts)
    (cut : DenseMixCut.Fifth js pre job) :
    stamp 0 pre = ds.take 24 ∧ pre.length = tick ts 8 + 24 := by
  obtain ⟨ev,eq⟩ := (DenseDrawOrder.corresponds ..).mp mix
  rw [List.flatMap_append] at ev
  have mark := matched ok cut ev.symm
  have rd : before (tick ts 8) ds = stamp 0 pre := by
    rw [mark,← eq,DenseDrawOrder.cut cut.last]
  rw [DenseDrawReceipt.earlier ok clk] at rd
  have len := congrArg List.length clk
  rw [List.length_map,DenseDrawClock.counts] at len
  refine ⟨rd.symm,?_⟩
  rw [← DenseDrawOrder.width 0 pre,← mark,← rd,List.length_take,len]
  rfl

#print axioms marker
#print axioms gap
#print axioms markerAfter
#print axioms matched
#print axioms nextRow
#print axioms immediate
#print axioms visible

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawJoin
