import NativeWorkAppDenseQueryError

/-!
Every internal update on an arbitrary received wire. Its exact
error polynomial reads only the computed opening prefix of the tape.
This is verifier data dependence. It does not place those tape bytes
in a producer's transcript before its fresh draw.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireShift
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Round Fold State)
open DensePaths (Hit History)
open DenseTapeCut (items observed count)
open DenseBaseError (Receipt)
open DenseShift (context start finish offset)
open DenseQuadratic (Table truth Wrong)
open DenseAffineBase (gap)
open DenseQueryError (Item index poly)
open Polynomial
attribute [local irreducible] DenseWhir.ordered DenseWhir.opens DenseWhir.fresh
attribute [local irreducible] DenseWhir.commit DenseWhir.gate Host.Tower.decode
local notation "dec6" => Host.Tower.decode
structure Recorded (r : Round) (f z : Fold) (as : List Elem) (p : Receipt) : Prop where
  header : DenseWhir.commit f.s 128 false = some (p.cap,p.u)
  outside : DenseWhir.gate p.u r.oodBits 1 = some (p.outside,p.v)
  value : DenseWhir.commit p.v 6 true = some (p.data,p.s)
  query : DenseWhir.gate p.s r.queryBits r.blocks = some (p.raw,p.x)
  fresh : DenseWhir.fresh p.x = some (p.d,p.y)
  draw : DenseShift.Fresh p.x p.y p.d
  read : DenseWhir.opens (context r f as p.d) (DenseWhir.ordered r p.raw)
    (DenseShift.start f p.outside p.data p.d p.y) = some p.last
  history : History (context r f as p.d) (DenseWhir.ordered r p.raw)
    {c := p.y.c} p.last.stack p.hits
  result : z = DenseShift.finish f p.cap p.y p.last

variable {r : Round} {f z : Fold} {as : List Elem} {p : Receipt}

theorem recorded (ok : DenseWhir.update r f as = some z) :
    ∃ p, Recorded r f z as p := by
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨cap,u⟩,head,⟨out,v⟩,draw,⟨data,s⟩,value,⟨raw,x⟩,gate,⟨d,y⟩,fresh,b,opened,eq⟩ := ok
  have run : DenseWhir.opens (context r f as d) (DenseWhir.ordered r raw)
      (DenseShift.start f out data d y) = some b := opened
  obtain ⟨hs,hist⟩ := DensePaths.project run
  exact ⟨⟨cap,u,out,v,data,s,raw,x,d,y,b,hs⟩,head,draw,value,gate,fresh,DenseShift.fresh_at fresh,
    run,hist,(Option.some.inj eq).symm⟩

theorem base {a : Elem} (h : DenseBaseError.Recorded f z a p) :
    Recorded DenseBoundary.base f z [a] p :=
  ⟨h.header,h.outside,h.value,h.query,h.fresh,h.draw,h.read,h.history,h.result⟩

theorem cursor {x y : State} {d : Elem} (ok : DenseWhir.fresh x = some (d,y)) :
    y.c.tape = x.c.tape ∧ y.c.pos = x.c.pos := by
  unfold DenseWhir.fresh at ok
  simp only [guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,last⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  exact ⟨rfl,rfl⟩

def cut (r : Round) (p : Receipt) :=
  p.x.c.tape.take (DenseTapeCut.count r (DenseWhir.ordered r p.raw) [])

theorem bytes (h : Recorded r f z as p) :
    (cut r p).length = DenseTapeCut.count r (DenseWhir.ordered r p.raw) [] ∧
    p.x.c.tape = cut r p ++ z.s.c.tape ∧ z.s.c.pos = p.x.c.pos + (cut r p).length ∧
    DenseTapeCut.observed p.hits = items r (DenseWhir.ordered r p.raw) [] (cut r p) := by
  have eq := DenseTapeCut.exact_cut h.history
  obtain ⟨tape,pos⟩ := cursor h.fresh
  simp only [DensePathWidth.heights,List.map_nil,tape,pos,context] at eq
  rw [h.result,cut,eq.1]
  exact ⟨rfl,eq.2⟩

theorem slots (h : Recorded r f z as p) :
    ((DenseTapeCut.observed p.hits).map DenseQueryError.index).Perm (List.range r.queries) := by
  obtain ⟨order,_,_,_⟩ := DensePaths.occurrence (c := context r f as p.d) (raw := p.raw) h.history
  rw [DenseTapeCut.observed,List.map_map]
  exact order

noncomputable section

def errorAt (t : DenseQuadratic.Table) (r : Round) (f : Fold) (as : List Elem) (i : Item) :=
  DenseShift.err t f.z.length (DenseWhir.power r i.1.index)
    (DenseShift.opened r f.gamma as i.1 i.2)

def slope (t : DenseQuadratic.Table) (f : Fold) (outside data : Words) :=
  DenseShift.err t f.z.length (DenseWhir.field outside) (Ext.get data 0)

def fromWire (t : DenseQuadratic.Table) (r : Round) (f : Fold) (as : List Elem)
    (outside data raw wire : Words) :=
  poly (gap t f) (slope t f outside data) (errorAt t r f as)
    (items r (DenseWhir.ordered r raw) [] wire)

def received (t : DenseQuadratic.Table) (r : Round) (f : Fold) (as : List Elem) (p : Receipt) :=
  fromWire t r f as p.outside p.data p.raw (cut r p)

theorem round_trip (h : Recorded r f z as p) (t : DenseQuadratic.Table) :
    received t r f as p =
      poly (gap t f) (slope t f p.outside p.data) (errorAt t r f as) (DenseTapeCut.observed p.hits) := by
  rw [received,fromWire,← (bytes h).2.2.2]

theorem evaluate (h : Recorded r f z as p) (t : DenseQuadratic.Table) :
    (received t r f as p).eval (dec6 p.d) = gap t z := by
  obtain ⟨hs,hist,eq⟩ := DenseShift.accounting (r := r) (f := f) (as := as)
    (d := p.d) t (fun _ => DenseShift.bounded) h.read
  have align : hs = p.hits := (DensePaths.unique hist h.history).2
  subst hs
  rw [round_trip h,h.result]
  simp only [poly,DenseQueryError.terms,DenseTapeCut.observed,List.map_map]
  simp only [offset,DenseShift.start,DenseQuadratic.terms,model_mul] at eq
  simp only [gap,eval_add,eval_mul,eval_X,eval_C,slope,DenseShift.err,DenseShift.finish,truth,model_add]
  rw [sub_eq_iff_eq_add.mp eq]
  simp only [Function.comp_def,errorAt,DenseQueryError.index,DenseShift.piece,DenseShift.err]
  ring

theorem coefficient (h : Recorded r f z as p) (t : DenseQuadratic.Table)
    (j : Hit) (mem : j ∈ p.hits) :
    (received t r f as p).coeff (j.q.input+2) = errorAt t r f as (j.q,j.data) := by
  rw [round_trip h]
  exact DenseQueryError.slot _ _ _ ((slots h).nodup_iff.mpr List.nodup_range)
    (List.mem_map_of_mem (f := fun b : Hit => (b.q,b.data)) mem)

theorem linear (h : Recorded r f z as p) (t : DenseQuadratic.Table) :
    (received t r f as p).natDegree ≤ 1 ↔ ∀ j ∈ p.hits, errorAt t r f as (j.q,j.data) = 0 := by
  rw [round_trip h,DenseQueryError.affine_iff _ _ _ ((slots h).nodup_iff.mpr List.nodup_range)]
  simp only [DenseTapeCut.observed,List.forall_mem_map]

theorem bound (h : Recorded r f z as p) {t : DenseQuadratic.Table} (bad : Wrong t f) :
    received t r f as p ≠ 0 ∧ (received t r f as p).natDegree ≤ r.queries+1 := by
  rw [round_trip h]
  refine DenseQueryError.fixed _ _ _ (fun eq => bad (sub_eq_zero.mp eq)) ?_
  intro b mem
  exact List.mem_range.mp ((slots h).mem_iff.mp (List.mem_map_of_mem mem))

theorem carry (h : Recorded r f z as p) {t : DenseQuadratic.Table} (bad : Wrong t f) :
    DenseShift.Root (received t r f as p) r p.x ∨ Wrong t z := by
  by_cases last : Wrong t z
  · exact .inr last
  obtain ⟨nz,degree⟩ := bound h bad
  refine .inl (DenseShift.price h.draw nz degree ?_)
  rw [evaluate h,gap,sub_eq_zero]
  exact not_not.mp last

#print axioms recorded
#print axioms base
#print axioms cursor
#print axioms bytes
#print axioms slots
#print axioms round_trip
#print axioms evaluate
#print axioms coefficient
#print axioms linear
#print axioms bound
#print axioms carry

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireShift
