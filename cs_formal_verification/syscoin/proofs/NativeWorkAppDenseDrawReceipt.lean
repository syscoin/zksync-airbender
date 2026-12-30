import NativeWorkAppDenseDrawWeave

/-!
Identify the strict prefix at worker event 8 from the decoded
bytes. No successful mixed-stream decoder is assumed. This statement
does not require distinct keys or sorted input from the producer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawReceipt
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseDrawOrder (Advances before stamp)
open DenseDrawClock (checked expand stops widths)
variable {ts : List Nat} {os : List Observation} {n : Nat} {ds : Advances}
variable {v : View} {e ref tape calls reads actions ws : Words} {f : DenseWhir.Fold}

def tick (ts : List Nat) (i : Nat) := ts[i]?.getD 0

theorem first (ts : List Nat) :
    ∃ rest, expand ts = List.replicate 24 (tick ts 1) ++
      (List.replicate 31 (tick ts 9) ++ rest) := by
  have s : stops ts = tick ts 1 :: tick ts 3 :: tick ts 5 :: tick ts 7 :: tick ts 9 ::
      (stops ts).drop 5 := by rfl
  rw [expand,s,← List.take_append_drop 5 widths,DenseDrawClock.layout.2.2]
  simp only [List.cons_append,List.nil_append,List.zip_cons_cons,List.flatMap_cons,
    List.replicate_zero]
  exact ⟨_,rfl⟩

theorem fifth (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts) :
    (∃ j, tick ts 8 = j+1 ∧ os[j]? = some (.event 8)) ∧
    tick ts 1 < tick ts 8 ∧ tick ts 8 < tick ts 9 := by
  simp only [DenseDrawClock.summary,Nat.zero_add,List.append_nil,checked,List.reverse_reverse,
    guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,test,r⟩ := ok
  split at test <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  cases r
  let es := DenseDrawClock.events 0 os
  have len : es.length = 72 := by simpa [es] using congrArg List.length h.2
  have lt (i j : Nat) (b : i < j) (c : j < 72) :
      tick (es.map Prod.snd) i < tick (es.map Prod.snd) j := by
    have hi : i < (es.map Prod.snd).length := by rw [List.length_map,len];omega
    have hj : j < (es.map Prod.snd).length := by rw [List.length_map,len];omega
    rw [tick,tick,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    exact List.pairwise_iff_getElem.mp (DenseDrawWeave.increasing 0 os) _ _ hi hj b
  refine ⟨?_,lt 1 8 (by decide) (by decide),lt 8 9 (by decide) (by decide)⟩
  obtain ⟨k,u,atPos⟩ : ∃ k u, es[8]? = some (k,u) := by
    rw [List.getElem?_eq_getElem (show 8 < es.length by omega)]
    exact ⟨_,_,rfl⟩
  have id := congrArg (fun l : List Nat => l[8]?) h.2
  change (es.map Prod.fst)[8]? = _ at id
  simp only [List.getElem?_map,atPos,Option.map_some,List.getElem?_range
    (show 8 < 72 by decide),Option.some.injEq] at id
  subst k
  have mem := List.mem_of_getElem? atPos
  have pos := (DenseDrawClock.in_range 0 os _ _ mem).1
  cases u with
  | zero => omega
  | succ j =>
    refine ⟨j,?_,(DenseDrawClock.indexed 0 j 8 os).mp (by rwa [Nat.zero_add])⟩
    change tick (es.map Prod.snd) 8 = _
    simp only [tick,List.getElem?_map,atPos,Option.map_some,Option.getD_some]


theorem earlier (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (eq : ds.map Prod.fst = expand ts) :
    before (tick ts 8) ds = ds.take 24 := by
  obtain ⟨_,a,b⟩ := fifth ok
  obtain ⟨rest,r⟩ := first ts
  rw [r] at eq
  have left : (ds.take 24).filter (fun d => decide (d.1 < tick ts 8)) = ds.take 24 := by
    apply List.filter_eq_self.mpr
    intro d mem
    have atPos : d.1 ∈ (ds.take 24).map Prod.fst := List.mem_map_of_mem mem
    rw [List.map_take,eq,List.take_append_of_le_length (by simp),
      List.take_replicate,Nat.min_self] at atPos
    rw [(List.mem_replicate.mp atPos).2]
    exact decide_eq_true a
  have right : (ds.drop 24).filter (fun d => decide (d.1 < tick ts 8)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d mem
    have atPos : d.1 ∈ (ds.drop 24).map Prod.fst := List.mem_map_of_mem mem
    have sorted := (DenseDrawWeave.ordered ok).1
    rw [r,List.pairwise_append] at sorted
    rw [List.map_drop,eq,List.drop_append_of_le_length (by simp),
      List.drop_replicate,Nat.sub_self,List.replicate_zero,List.nil_append] at atPos
    have ub : tick ts 9 ≤ d.1 := by
      rcases List.mem_append.mp atPos with h | h
      · exact (List.mem_replicate.mp h).2.symm.le
      exact (List.pairwise_append.mp sorted.2.1).2.2 _ (by simp) _ h
    simpa using (b.trans_le ub).le
  rw [before,← List.take_append_drop 24 ds,List.filter_append,left,right,List.append_nil,
    List.take_append_of_le_length (by
      have len := congrArg List.length eq
      simp only [List.length_map,List.length_append,List.length_replicate] at len
      rw [List.length_take];omega),List.take_take,Nat.min_self]

theorem prefixKeys (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (acc : DenseDrawWire.demand f tape ws = some ds)
    (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (clk : DenseDrawWire.offsets 77 ws = expand ts) :
    ∃ l h g p seed, DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      (before (tick ts 8) ds).map Prod.snd =
      DenseDrawPlan.stage (DenseGates.header v e l h) tape concrete ∧
      (before (tick ts 8) ds).length = 24 := by
  obtain ⟨r,keys⟩ := DenseDrawWire.accepted acc
  have eq := (DenseDrawWire.ticks r).symm.trans clk
  obtain ⟨l,h,g,p,seed,_,init,_,_,inputs,_⟩ := DenseDrawPlan.replay rep
  have len := (DenseDrawPlan.start (DenseGates.header v e l h) tape concrete).1
  rw [earlier ok eq,List.map_take,keys,inputs,List.take_append_of_le_length (by rw [len])]
  refine ⟨l,h,g,p,seed,init,?_,?_⟩
  · exact List.take_of_length_le (by rw [len])
  · rw [List.length_take,(DenseDrawWire.decoded r).1];decide


theorem receipt {bs : List NC4.Sparse.Byte} {s : ObservationWire.Stream}
    {c : DenseDrawClock.Clock}
    (rep : DenseWhir.replay v e ref tape calls reads actions = some f)
    (stream : DenseDrawClock.Trace bs s c) (eof : ObservationWire.finish s = true)
    (ok : checked c s.count = some ts) (acc : DenseDrawWire.demand f tape ws = some ds)
    (clk : DenseDrawWire.offsets 77 ws = expand ts) :
    ∃ os rows j l h g p seed,
      ObservationWire.decode bs = some os ∧ os.length = s.count ∧
      tick ts 8 = j+1 ∧ os[j]? = some (.event 8) ∧
      DenseDrawOrder.decode os ds = some rows ∧
      (∀ ys, List.flatMap DenseMixTrace.events ys = os → stamp 0 ys = ds → ys = rows) ∧
      ds = (expand ts).zip (DenseDrawPlan.inputs tape concrete f.s.history.reverse) ∧
      ds.length = 77 ∧ ws = ds.flatMap DenseDrawWire.frame ∧
      DenseGates.Start v e ref tape calls reads actions l h g p seed ∧
      (before (j+1) ds).map Prod.snd =
        DenseDrawPlan.stage (DenseGates.header v e l h) tape concrete ∧
      (before (j+1) ds).length = 24 := by
  obtain ⟨os,prev,rfl⟩ := DenseDrawClock.trace stream
  have decoded := (ObservationWire.finish_iff prev).mp eof
  have same := (DenseDrawClock.position ok).1
  have order := (DenseDrawWire.ticks (DenseDrawWire.accepted acc).1).symm.trans clk
  obtain ⟨rows,joined,only⟩ := DenseDrawWeave.uniqueStream ok order
  obtain ⟨⟨j,pos,ev⟩,_⟩ := fifth ok
  obtain ⟨eq,len,wire⟩ := DenseDrawWire.bound acc clk
  obtain ⟨l,h,g,p,seed,start,keys,count⟩ := prefixKeys rep acc ok clk
  rw [pos] at keys count
  exact ⟨os,rows,j,l,h,g,p,seed,decoded,same,pos,ev,(DenseDrawOrder.corresponds ..).mpr joined,
    fun ys a b => only ys ⟨a,b⟩,eq,len,wire,start,keys,count⟩

#print axioms first
#print axioms fifth
#print axioms earlier
#print axioms prefixKeys
#print axioms receipt

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawReceipt
