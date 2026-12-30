import NativeWorkAppDenseJoint

/-!
Apply the finite count to the actual ordered lookup, batching, fold,
outside and query streams of the standalone checker. This accounts for
the gated draws only. Absorptions and separate draws require their own
evidence on the very same table.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGrouped
open RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseWorkers (Job State)
open DenseGates (Site Slot)
open DenseDispatch (input concrete)
open DenseControl (controls expose)
open DenseLinks (Plan rootInput children)
open DenseJoint (matchesPlan)
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card

variable {js : List Job} {u : State} {os : List Observation} {xs : List Site}
variable {v : View} {e ref tape calls reads actions : Words} {l h : Word}
variable {st ev : List NC4.Sparse.Byte} {n : Nat} {f : DenseWhir.Fold}

def task (x : Site) := (rootInput x.source.seed x.lo x.hi,x.slot.blocks-1)

def plan (v : View) (e : Words) (l h : Word) (xs : List Site) : Plan :=
  (rootInput (DenseGkr.incoming v e) l h,1) :: xs.map task

def tail (d : Slot) := d.blocks - 1

theorem extra : (DenseGates.schedule.map tail).sum = 48 := by decide +kernel

theorem blocks (table : xs.map Site.slot = DenseGates.schedule)
    (v : View) (e : Words) (l h : Word) :
    (plan v e l h xs).length = 36 ∧
      (children concrete (plan v e l h xs)).length = 49 := by
  have len := congrArg List.length table
  rw [List.length_map,DenseGates.sizes.1] at len
  refine ⟨by simp only [plan,List.length_cons,List.length_map,len],?_⟩
  rw [(DenseLinks.lengths _ _).1,plan,List.map_cons,List.sum_cons]
  change 1 + ((xs.map task).map Prod.snd).sum = _
  have eq : (xs.map task).map Prod.snd = DenseGates.schedule.map tail := by
    rw [← table,List.map_map,List.map_map]
    rfl
  rw [eq,extra]

theorem member {k : Nat} {s : Seed} {b : Nat}
    (ok : DenseOccurrence.Bound js os k s l h b) :
    rootInput s l h ∈ DenseCharges.fullKeys (expose js os concrete).reads := by
  obtain ⟨_,_,_,_,_,_,_,pos,_⟩ := ok
  exact List.mem_toFinset.mpr (List.mem_of_getElem? pos)

theorem covered (jobs : DenseWorkers.inputs f.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true)
    (table : xs.map Site.slot = DenseGates.schedule)
    (chain : DenseGates.Chain [DenseGates.header v e l h] xs f.s.history) :
    DenseJoint.Covered concrete (controls (js.map input) os) os.length (plan v e l h xs) := by
  obtain ⟨first,sites⟩ := DenseOccurrence.all jobs steps finish table chain
  intro k hk
  rw [plan,List.map_cons,List.mem_cons] at hk
  obtain rfl|m := hk
  · exact member first
  obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have pos : DenseGates.schedule[i]? = some x.slot := by
    rw [← table,List.getElem?_map,hit]
    rfl
  obtain ⟨y,hy,_,_,_,bound,_⟩ := sites i _ pos
  have eq : y = x := Option.some.inj (hy.symm.trans hit)
  subst y
  exact member bound

def words (js : List Job) (os : List Observation) (p : Plan) :=
  (DenseCharges.partialKeys (expose js os concrete).reads).card +
    (js.map DenseCharges.chosen).toFinset.card * 7 + (children concrete p).toFinset.card * 8

theorem budget (jobs : DenseWorkers.inputs f.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true)
    (table : xs.map Site.slot = DenseGates.schedule)
    (chain : DenseGates.Chain [DenseGates.header v e l h] xs f.s.history) :
    let p := plan v e l h xs
    words js os p ≤ u.issued + 644 ∧
    ∀ extraWords : Nat, (matchesPlan extraWords concrete
      (controls (js.map input) os) os.length p).card * (2^32)^(words js os p) =
        Fintype.card (Blocks.Table extraWords) := by
  obtain ⟨_,_,_,card,bound,_⟩ := DenseCharges.totals jobs steps finish
  have sub := List.toFinset_card_le (l := children concrete (plan v e l h xs))
  rw [(blocks table v e l h).2] at sub
  dsimp only [words]
  rw [← card]
  exact ⟨by omega,fun r => DenseJoint.count r (covered jobs steps finish table chain)⟩

def Drawn (p : Plan) (i blocks : Nat) (ws : Words) : Prop :=
  ∃ k, p[i]? = some (k,blocks - 1) ∧ 0 < blocks ∧
    ∀ j < blocks, ∀ t : Fin 8, ws[8*j+t.val]? = some (DenseLinks.block concrete k j t)

theorem draws (table : xs.map Site.slot = DenseGates.schedule)
    (chain : DenseGates.Chain [DenseGates.header v e l h] xs f.s.history) :
    let p := plan v e l h xs
    Drawn p 0 2 (Gkr.draw Blake.hashes (DenseGates.lookup v e l h) 2).1 ∧
    ∀ i x, xs[i]? = some x → Drawn p (i+1) x.slot.blocks x.raw := by
  constructor
  · refine ⟨rootInput (DenseGkr.incoming v e) l h,rfl,by decide,?_⟩
    intro j hj t
    rw [DenseLinks.physical]
    exact Statement.draw_at _ _ _ _ hj
  · intro i x hit
    have good := DenseGates.sizes.2.2.1
    rw [← table,List.all_eq_true] at good
    have h := List.mem_map_of_mem (f := Site.slot) (List.mem_of_getElem? hit)
    have valid := (DenseGates.position chain hit).1
    refine ⟨rootInput x.source.seed x.lo x.hi,?_,of_decide_eq_true (good _ h),?_⟩
    · rw [plan,List.getElem?_cons_succ,List.getElem?_map,hit]
      rfl
    · exact fun _ hj t => DenseLinks.recorded valid hj t

theorem stream {bs : List NC4.Sparse.Byte} {r : ObservationWire.Stream}
    (check : DenseWhir.replay v e ref tape calls reads actions = some f)
    (jobs : DenseWorkers.inputs f.s st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true) :
    ∃ os l h g y seed xs, ObservationWire.decode bs = some os ∧
      (expose js os concrete).records = os ∧
      DenseGates.Start v e ref tape calls reads actions l h g y seed ∧
      xs.map Site.slot = DenseGates.schedule ∧
      DenseGates.Chain [DenseGates.header v e l h] xs f.s.history ∧
      let p := plan v e l h xs
      p.length = 36 ∧ (children concrete p).length = 49 ∧
      Drawn p 0 2 (Gkr.draw Blake.hashes (DenseGates.lookup v e l h) 2).1 ∧
      (∀ i x, xs[i]? = some x → Drawn p (i+1) x.slot.blocks x.raw) ∧
      words js os p ≤ u.issued + 644 ∧
      ∀ extraWords : Nat, (matchesPlan extraWords concrete
        (controls (js.map input) os) os.length p).card * (2^32)^(words js os p) =
        Fintype.card (Blocks.Table extraWords) := by
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream ok eof finish
  obtain ⟨l,h,g,y,seed,init,xs,table,chain⟩ := DenseGates.replay check
  obtain ⟨a,b⟩ := blocks table v e l h
  obtain ⟨c,d⟩ := draws (f := f) table chain
  exact ⟨os,l,h,g,y,seed,xs,decode,(DenseControl.recovery jobs steps finish).1,
    init,table,chain,a,b,c,d,budget jobs steps finish table chain⟩

#print axioms extra
#print axioms blocks
#print axioms member
#print axioms covered
#print axioms budget
#print axioms draws
#print axioms stream

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGrouped
