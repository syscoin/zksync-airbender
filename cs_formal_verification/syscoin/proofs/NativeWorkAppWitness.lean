import NativeWorkAppReplay

/-!
The CPU diagnostic commits the full witness's memory columns for a
second run of the registered application. Its file contains eleven
tagged tree-order caps followed by the new owner in natural coset order.
No new work search is part of this diagnostic. Agreement across runs
is about values, not identity of dispatch occurrences.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Witness

open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte)
open ChunkEvidence (word)
open RetainedEpilogue.Unified
open CPU.Bridge.Sequence.Observed (Observation scan)
open CPU.Bridge.Worker.RecordedRun (scheduler)
open CPU.Bridge.Worker.Events (plan)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

abbrev Index := Fin 11
abbrev Flat := Index → Words

def tag : Index → Word := ![1,2,3,4,16,17,255,1991,1996,1997,1998]
def width : Index → Nat := ![26,26,30,26,29,29,32,225,72,75,66]

def header (i : Index) : Words :=
  let c := App.layout i
  let shape := Positions.factors c.kind
  [tag i,0,word shape.1,word (width i),word (shape.2 - 1),word (Positions.windows c),
   if i = 7 then 8 else 2,if i = 7 then 2 else 0]

theorem distinct_tags : Function.Injective tag := by
  unfold Function.Injective
  decide +kernel

theorem tag_order : List.ofFn tag = machines ++ [255,1991] ++ others := by decide +kernel

def flat (ws : Words) (i : Index) : Words :=
  (ws.drop (136*i.val + 8)).take 128

def owner (ws : Words) := ws.drop 1496

def packed (c : Flat) : Words := (List.ofFn fun i => header i ++ c i).flatten

def main (c : Flat) : List Words := List.ofFn fun i : Fin 6 => c ⟨i.val, by omega⟩
def rest (c : Flat) : List Words := List.ofFn fun i : Fin 3 => c ⟨8 + i.val, by omega⟩

def natural (c : Flat) (tops : Words) : View :=
  ⟨tops,c 6,main c,splitCap false (c 7),rest c⟩

/-- Both owner decodings must pass the independent register and PC checks.
Compare individual slots before hashing any new memory message. -/
def check (recorded ws : Words) : Bool :=
  let c := flat ws
  let v := natural c ((owner ws).drop 111 |>.take 8)
  decide (ws.length = 3085 ∧ ws = packed c ++ owner ws ∧
    decode (owner ws) = some v ∧ decode recorded = some v)

/-- Tree order is already the transcript order, including family 1991. -/
def fresh (c : Flat) (tops : Words) : Words :=
  Blocks.Concrete.RegisterTrace.observed ++ List.replicate 13 0 ++ sectionWords machines (main c) ++
    tagged 255 (c 6) ++ tops ++ List.replicate 8 0 ++ tagged 1991 [] ++
    c 7 ++ sectionWords others (rest c)

variable {ws recorded : Words} {v : View}

theorem full_cap (h : ws.length = 3085) (i : Index) : (flat ws i).length = 128 := by
  rw [flat,List.length_take,List.length_drop,h]
  omega

theorem exact_file (ok : check recorded ws = true) :
    ws.length = 3085 ∧ ws = packed (flat ws) ++ recorded ∧
    owner ws = recorded ∧ ∀ i, (flat ws i).length = 128 := by
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨len,parts,a,b⟩ := ok
  have same := (canonical_owner a).2.2.2.1.trans (canonical_owner b).2.2.2.1.symm
  exact ⟨len,by rw [← same]; exact parts,same,full_cap len⟩

theorem slots (ok : check recorded ws = true) (h : decode recorded = some v) :
    v = natural (flat ws) v.tops := by
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,b⟩ := ok
  cases Option.some.inj (h.symm.trans b)
  rfl

theorem preimage (ok : check recorded ws = true) (h : decode recorded = some v) :
    fresh (flat ws) v.tops = message v := by
  have shape := slots ok h
  have eq : joinCap false v.blake = flat ws 7 := by
    rw [congrArg View.blake shape]
    exact rejoin false _ ((exact_file ok).2.2.2 7)
  unfold message beforeBlake
  rw [eq,congrArg View.main shape,congrArg View.init shape,congrArg View.rest shape]
  rfl

theorem unique_flat {a b : Flat} {ts us : Words}
    (ha : (a 7).length = 128) (hb : (b 7).length = 128)
    (same : natural a ts = natural b us) : a = b := by
  have left : main a = main b := congrArg View.main same
  have right : rest a = rest b := congrArg View.rest same
  have mid : splitCap false (a 7) = splitCap false (b 7) := congrArg View.blake same
  have both := congrArg (joinCap false) mid
  rw [rejoin false _ ha,rejoin false _ hb] at both
  funext i
  by_cases lo : i.val < 6
  · exact congrFun (List.ofFn_injective left) ⟨i.val,lo⟩
  by_cases hi : 8 ≤ i.val
  · let k : Fin 3 := ⟨i.val - 8,by omega⟩
    have e : a ⟨8 + k.val, by omega⟩ = b ⟨8 + k.val, by omega⟩ :=
      congrFun (List.ofFn_injective right) k
    have id : (⟨8 + k.val, by omega⟩ : Index) = i := Fin.ext (by dsimp [k];omega)
    rwa [id] at e
  have midIndex : i.val = 6 ∨ i.val = 7 := by omega
  have idx : i = 6 ∨ i = 7 := midIndex.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
  rcases idx with rfl | rfl
  · exact congrArg View.init same
  · exact both

/-- The entire accepted file is determined by the original owner.
In particular the ordering is independent of any hash assumption. -/
theorem unique_file {ys : Words} (a : check recorded ws = true)
    (b : check recorded ys = true) : ws = ys := by
  obtain ⟨_,wa,_,sa⟩ := exact_file a
  obtain ⟨_,wb,_,sb⟩ := exact_file b
  simp only [check,decide_eq_true_eq] at a b
  have e := Option.some.inj (a.2.2.2.symm.trans b.2.2.2)
  have caps := unique_flat (sa 7) (sb 7) e
  exact wa.trans ((congrArg (fun c => packed c ++ recorded) caps).trans wb.symm)

theorem recovered (ok : check recorded ws = true) (h : decode recorded = some v) :
    Blake.hashes.hash (fresh (flat ws) v.tops) = seed v ∧
    flat ws 7 = joinCap false v.blake := by
  refine ⟨congrArg Blake.hashes.hash (preimage ok h),?_⟩
  rw [congrArg View.blake (slots ok h)]
  exact (rejoin false _ ((exact_file ok).2.2.2 7)).symm

theorem original_piece {ps : List ChunkEvidence.Packet} {a : ChunkEvidence.Piece}
    {old : Words} (ok : check recorded ws = true) (h : decode recorded = some v)
    (prev : Recommit.read ps old v = some a) :
    flat ws 7 = old := by
  obtain ⟨_,_,_,eq⟩ := Recommit.original prev
  have len : old.length = 128 := (Recommit.flat_cap prev).2.1
  rw [(recovered ok h).2, eq, rejoin false _ len]

theorem caller {K : Type} (b : Blocks.Concrete.Scenario Blocks.Request K)
    (d : Emission.Table App.layout) {r : Run} {st ev : List Byte} {out : Words}
    {obs : List Observation}
    (ok : check recorded ws = true) (h : decode recorded = some v)
    (passes : replay (seed v) r st ev out obs = true) :
    let s := Blake.hashes.hash (fresh (flat ws) v.tops)
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      scan 0 0 1 [] os = some xs ∧
      Blocks.Concrete.complete (application (forTable b d) s xs) (history s r xs) ∧
      history s r xs = Blocks.Concrete.fixed (application (forTable b d) s xs) ∧
      (history s r xs).length = (CPU.Bridge.Sequence.Observed.packets os).length + 2 ∧
      out = Statement.challenges (Statement.workSeed s r.lo r.hi) ∧
      ∀ f, CPU.Bridge.Simulates (application (forTable b d) s xs)
        CPU.workers f (plan (config s) (scheduler xs)) := by
  rw [(recovered ok h).1]
  obtain ⟨os,xs,trace,sc,_,done,same,n,_⟩ := fixed_replay (forTable b d) passes
  have draw := (split_replay passes).1
  exact ⟨os,xs,trace,sc,done,same,n,(of_decide_eq_true draw).2.2.2.2.2,
    all_tables (forTable b d) _ (fun _ => ⟨11,App.layout,le_rfl,emitted11 d⟩) (scheduler xs)⟩

/-- Even two equal payloads occupy different typed records. -/
theorem keyed {i j : Index} {a b : Words} (h : header i ++ a = header j ++ b) :
    i = j ∧ a = b := by
  have e : tag i = tag j := (List.cons.inj h).1
  cases distinct_tags e
  exact ⟨rfl,List.append_cancel_left h⟩

theorem total_cells :
    (List.ofFn fun i : Index => (Positions.factors (App.layout i).kind).1 * width i).sum =
      4233101312 := by decide +kernel

theorem coverage (i : Index) :
    (header i).length = 8 ∧ (header i)[0]? = some (tag i) ∧
    (header i)[2]?.map BitVec.toNat = some (Positions.factors (App.layout i).kind).1 ∧
    (header i)[3]?.map BitVec.toNat = some (width i) ∧
    (header i)[4]?.map BitVec.toNat = some ((Positions.factors (App.layout i).kind).2 - 1) ∧
    (header i)[5]?.map BitVec.toNat = some (Positions.windows (App.layout i)) := by
  revert i
  decide +kernel

#print axioms caller
#print axioms original_piece
#print axioms recovered
#print axioms preimage
#print axioms unique_file
#print axioms unique_flat
#print axioms slots
#print axioms exact_file
#print axioms full_cap
#print axioms keyed
#print axioms coverage
#print axioms total_cells
#print axioms distinct_tags
#print axioms tag_order
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Witness
