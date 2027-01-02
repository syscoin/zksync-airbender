import NativeWorkAppDenseProduct

/-!
Ordered standard gates for the standalone CPU component. Each reference
term is a product of two interpolated children. We interpolate a row
product only at the entry to a sumcheck, never at its terminal point.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3800000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStandard
open RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open Blocks.Concrete
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open NativeSampler.Layer (interp relation)
open DenseAddress (combine)
open DenseGkr (State)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
noncomputable section

abbrev Column := List Bool → L
abbrev Pair := Column × Column

def row (p : Pair) : Column := fun bs => p.1 bs * p.2 bs

def claims (gs : List Pair) (p : List L) := gs.map fun gate => interp (row gate) p

def expanded (gs : List Pair) (p : List L) :=
  gs.map fun gate => interp gate.1 p * interp gate.2 p

def terms (b : L) : L → List Pair → Local.Terms
  | _, [] => []
  | a, g :: gs => (a,g.1,g.2) :: terms b (a*b) gs

theorem value (gs : List Pair) (p : List L) (a b : L) :
    relation (terms b a gs) p = a * combine (expanded gs p) b := by
  induction gs generalizing a with
  | nil => simp [terms,relation,combine,expanded]
  | cons g gs ih =>
    rw [terms,relation,ih]
    simp only [expanded,List.map_cons,combine,List.foldr_cons]
    ring

theorem sum (gs : List Pair) (p : List L) (b : L) :
    NativeSampler.Layer.weighted p (Local.remainingFn (terms b 1 gs) []) =
      combine (claims gs p) b := by
  induction gs with
  | nil =>
    have zero : NativeSampler.Layer.weighted p (fun _ => (0 : L)) = 0 := by
      induction p with
      | nil => rfl
      | cons a p ih =>
        change (1-a) * NativeSampler.Layer.weighted p (fun _ => (0 : L)) +
          a * NativeSampler.Layer.weighted p (fun _ => (0 : L)) = 0
        rw [ih,mul_zero,mul_zero,add_zero]
    exact zero
  | cons g gs ih =>
    let fn := fun t => interp g.1 t * interp g.2 t
    let tail := Local.remainingFn (terms b 1 gs) []
    have eq : Local.remainingFn (terms b 1 (g::gs)) [] = fun t => fn t + tail t * b := by
      funext t
      simp only [tail,fn,Local.remainingFn,value,one_mul,List.nil_append,
        expanded,List.map_cons,combine,List.foldr_cons]
    rw [eq,Weighted.combine p fn tail b]
    change NativeSampler.Layer.weighted p (fun t => interp g.1 t * interp g.2 t) +
      NativeSampler.Layer.weighted p (Local.remainingFn (terms b 1 gs) []) * b = _
    rw [Weighted.vertices,ih]
    rfl

def TrueClaim (gs : List Pair) (s : Layer) :=
  Host.Tower.decode s.request.claim =
    combine (claims gs (s.point.map Host.Tower.decode)) (Host.Tower.decode s.base)

def Refers (gs : List Pair) (s : Layer) :=
  Local.correct (terms (Host.Tower.decode s.base) 1 gs) [] s.point s.request

theorem entry (gs : List Pair) (s : Layer) : Refers gs s ↔ TrueClaim gs s := by
  rw [Refers,Local.correct,sum,show s.request.weight = Ext.one from rfl,Reduction.model_one,mul_one]
  rfl

structure Context where
  d : Masks.Jobs
  tops : Words
  e : Words

def window (c : Context) (k : Nat) (t : Bool) : Column :=
  fun bs => Products.inlineWord c.d c.tops c.e (Weighted.index bs) k (!t)

def bottom (c : Context) (i : Nat) (t : Bool) : Pair :=
  (window c (2*i) t,window c (2*i+1) t)

def eight (c : Context) :=
  (List.range 4).flatMap fun i => [false,true].map (bottom c i)

def middle (c : Context) (i : Nat) (t : Bool) : Pair :=
  (row (bottom c (2*i) t),row (bottom c (2*i+1) t))

def four (c : Context) :=
  [middle c 0 true,middle c 1 true,middle c 0 false,middle c 1 false]

def top (c : Context) (t : Bool) : Pair :=
  (row (middle c 0 t),row (middle c 1 t))

def two (c : Context) := [top c true,top c false]

theorem bottom_eq (c : Context) (p : List Ext.Elem) :
    expanded (eight c) (p.map Host.Tower.decode) = DenseAddress.reference c.d c.tops c.e p := rfl

theorem column_eq (c : Context) (wr : Bool) (p : List L) (len : p.length = 24) :
    DenseProduct.value (Weighted.leaf c.d c.tops c.e 6 wr) p = interp (row (top c (!wr))) p := by
  apply DenseAddress.interp_congr
  intro bs n
  have bound := Weighted.bound bs
  rw [n,len] at bound
  have rows : Cells.rows 6 = 2^24 := by decide +kernel
  have inBounds : Weighted.index bs < Cells.rows 6 := rows.symm ▸ bound
  simp only [Weighted.leaf,Reduction.extend,dite_eq_left inBounds,Products.result,↓reduceIte]
  have inline (k : Fin 8) := Products.inline_factor c.d c.tops c.e (Weighted.index bs) k.val wr
  simp only [← inline,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,Fin.prod_univ_zero,mul_one,
    top,row,middle,bottom,window,Bool.not_not,mul_assoc]

theorem bridge (c : Context) (s : Layer) (h : s.point.length = 24) :
    DenseProduct.RightAt (DenseProduct.reads c.d c.tops c.e) (DenseProduct.writes c.d c.tops c.e)
      0 s ↔ Refers (two c) s := by
  have len : (s.point.map Host.Tower.decode).length = 24 := by rw [List.length_map,h]
  rw [entry,TrueClaim,DenseProduct.RightAt,DenseProduct.reads,DenseProduct.writes,
    column_eq c false _ len,column_eq c true _ len]
  simp only [DenseGkr.combine,claims,two,List.map_cons,List.map_nil,combine,
    List.foldr_cons,List.foldr_nil,zero_mul,add_zero,Bool.not_true,Bool.not_false]


def offered (n : Nat) (xs : Words) := (Ext.group n xs).map Host.Tower.decode

def Routes (c : Context) (n m : Nat) (gs next : List Pair) :=
  ∀ p xs, offered m xs = claims next p →
    (DenseWhir.gates n c.tops c.e xs).map Host.Tower.decode = expanded gs p

theorem routes2 (c : Context) : Routes c 2 4 (two c) (four c) := by
  intro p xs eq
  change [DenseAddress.coord xs 0,DenseAddress.coord xs 1,DenseAddress.coord xs 2,
    DenseAddress.coord xs 3] = _ at eq
  simp only [claims,four,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨a,b,d,e⟩ := eq
  simp only [DenseWhir.gates,↓reduceIte,List.map_cons,List.map_nil,Host.Tower.model_mul,
    expanded,two,top]
  unfold DenseAddress.coord at a b d e
  rw [a,b,d,e]

theorem routes4 (c : Context) : Routes c 4 8 (four c) (eight c) := by
  intro p xs eq
  change [DenseAddress.coord xs 0,DenseAddress.coord xs 1,DenseAddress.coord xs 2,
    DenseAddress.coord xs 3,DenseAddress.coord xs 4,DenseAddress.coord xs 5,
    DenseAddress.coord xs 6,DenseAddress.coord xs 7] = _ at eq
  have layout : eight c = [bottom c 0 false,bottom c 0 true,bottom c 1 false,bottom c 1 true,
      bottom c 2 false,bottom c 2 true,bottom c 3 false,bottom c 3 true] := rfl
  simp only [claims,layout,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨a,b,d,e,f,g,h,i⟩ := eq
  simp only [DenseWhir.gates,show ¬(4 : Nat) = 2 by decide,↓reduceIte,List.map_cons,List.map_nil,
    Host.Tower.model_mul,expanded,four,middle]
  unfold DenseAddress.coord at a b d e f g h i
  rw [a,b,d,e,f,g,h,i]

def Walk (a : State) (m : DenseGkr.End) :=
  DenseGkr.consume Blake.hashes a.layer.point a.layer.seed a.layer.request a.rest = some m

def Valid (c : Context) (n m : Nat) (a b : State) :=
  DenseWhir.checkedLayer c.tops c.e a (.standard n m) = some b

theorem transfer {c : Context} {n m : Nat} {a b : State}
    (ok : Valid c n m a b) :
    a.layer.point.length = 24 ∧ ∃ z, Walk a z ∧
      let xs := z.rest.tape.take (6*m)
      DenseGkr.fields xs (6*m) = true ∧ b.layer.point = z.point ∧
      b.layer.claims = Ext.group m xs ∧ b.layer.base =
        Ext.get ((List.ofFn (Blake.hashes.chain z.seed xs)).map reduceRaw) 0 ∧
      Host.Tower.decode z.req.claim = combine
        ((DenseWhir.gates n c.tops c.e xs).map Host.Tower.decode)
        (Host.Tower.decode a.layer.base) * Host.Tower.decode z.req.weight := by
  obtain ⟨good,run⟩ := DenseWhir.layer_checked ok
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,pure,guard] at run
  obtain ⟨_,shape,z,walk,_,f,layer,tr,r,_,eq⟩ := run
  split at f <;> try contradiction
  rename_i valid
  split at shape <;> try contradiction
  rename_i len
  simp only [Bool.and_eq_true,beq_iff_eq] at len
  change some _ = some layer at tr
  cases tr
  cases eq
  refine ⟨len.1,z,walk,valid,rfl,rfl,rfl,?_⟩
  simp only [DenseWhir.standard,walk,Id.run,pure,Bool.and_eq_true,Ext.equal,
    beq_iff_eq,List.ofFn_inj] at good
  have same {x y : Ext.Elem} (h : x.raw = y.raw) : Host.Tower.decode x = Host.Tower.decode y := by
    unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2
    rw [h]
  rw [← same good.1,Host.Tower.model_mul,DenseAddress.model_horner]
  rfl

def Round (gs : List Pair) (a : State) :=
  ∃ i, i < 24 ∧ DenseProduct.RoundLoss Blake.hashes
    (terms (Host.Tower.decode a.layer.base) 1 gs) a i

theorem lost {gs : List Pair} {a : State} {m : DenseGkr.End} (len : a.layer.point.length = 24)
    (walk : Walk a m) (bad : ¬ Refers gs a.layer)
    (eq : Host.Tower.decode m.req.claim =
      combine (expanded gs (m.point.map Host.Tower.decode)) (Host.Tower.decode a.layer.base) *
        Host.Tower.decode m.req.weight) : Round gs a := by
  unfold Refers at bad
  have h := DenseGkr.consume_loss _ _ walk bad
  simp only [List.nil_append,value,one_mul] at h
  obtain ⟨z,mem,loss⟩ := h eq
  obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp mem
  refine ⟨i,?_,z,List.getElem?_eq_some_iff.mpr ⟨lt,get⟩,loss⟩
  rwa [Local.scan_length,len] at lt

def Batch (gs : List Pair) (s : Layer) :=
  let xs := s.claims.map Host.Tower.decode
  let truth := claims gs (s.point.map Host.Tower.decode)
  xs ≠ truth ∧ combine xs (Host.Tower.decode s.base) = combine truth (Host.Tower.decode s.base)

theorem through {c : Context} {n m : Nat} {gs next : List Pair} {a b : State}
    (route : Routes c n m gs next) (ok : Valid c n m a b) (bad : ¬ Refers gs a.layer) :
    Round gs a ∨ Batch next b.layer ∨ ¬ Refers next b.layer := by
  obtain ⟨len,z,walk,_,point,values,_,eq⟩ := transfer ok
  by_cases correct : Refers next b.layer
  · by_cases matchAll : b.layer.claims.map Host.Tower.decode =
        claims next (b.layer.point.map Host.Tower.decode)
    · rw [point,values] at matchAll
      rw [route _ _ matchAll] at eq
      exact .inl (lost len walk bad eq)
    · have ok' := (entry next b.layer).mp correct
      rw [TrueClaim,Layer.request,Layer.total,DenseAddress.model_horner] at ok'
      exact .inr (.inl ⟨matchAll,ok'⟩)
  · exact .inr (.inr correct)


def Missing (c : Context) (a : State) :=
  ∃ z, Walk a z ∧
    let xs := z.rest.tape.take 204
    DenseGkr.fields xs 204 = true ∧ DenseWhir.virtual z.point xs = true ∧
    ∃ i : Fin 32, ¬ DenseAddress.Opens c.d z.point xs i.val

theorem final_step {c : Context} {a b : State} (top : Masks.TopOK c.tops = true)
    (ok : Valid c 8 34 a b) (bad : ¬ Refers (eight c) a.layer) :
    Round (eight c) a ∨ Missing c a := by
  obtain ⟨z,walk,fields,_,_,virt,result⟩ := DenseAddress.terminal_columns ok top c.d
  rcases result with mismatch | eq
  · exact .inr ⟨z,walk,fields,virt,mismatch⟩
  · rw [← bottom_eq c] at eq
    exact .inl (lost (transfer ok).1 walk bad eq)

def Residual (c : Context) (a u : State) :=
  ∃ b r, Valid c 2 4 a b ∧ Valid c 4 8 b r ∧ Valid c 8 34 r u ∧
    (Round (two c) a ∨ Batch (four c) b.layer ∨ Round (four c) b ∨
      Batch (eight c) r.layer ∨ Round (eight c) r ∨ Missing c r)

theorem standard_layers {c : Context} {a u : State} (top : Masks.TopOK c.tops = true)
    (ok : DenseProduct.standards.foldlM (DenseWhir.checkedLayer c.tops c.e) a = some u)
    (bad : ¬ DenseProduct.RightAt (DenseProduct.reads c.d c.tops c.e)
      (DenseProduct.writes c.d c.tops c.e) 0 a.layer) : Residual c a u := by
  simp only [DenseProduct.standards,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨b,x,r,y,_,z,eq⟩ := ok
  have last : Valid c 8 34 r u := z.trans eq
  refine ⟨b,r,x,y,last,?_⟩
  have start : ¬ Refers (two c) a.layer :=
    fun h => bad ((bridge c a.layer (transfer (c:=c) x).1).mpr h)
  rcases through (routes2 c) x start with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · right; right
    rcases through (routes4 c) y h with j | j | j
    · exact .inl j
    · exact .inr (.inl j)
    · exact .inr (.inr (final_step top last j))

theorem chain {v : View} {e ref tape calls log actions : Words} {u : State}
    (ok : DenseWhir.front v e ref tape calls log actions = some u)
    (top : Masks.TopOK v.tops = true) (d : Masks.Jobs) :
    let f := DenseProduct.reads d v.tops e
    let g := DenseProduct.writes d v.tops e
    ∃ a b,
      DenseGkr.begin? v e ref ⟨0,tape,calls,0,log,actions⟩ = some a ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      b.rest.pos = 7290 ∧ b.rest.tape = tape.drop 7290 ∧ b.rest.calls = calls.drop 3780 ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some u ∧
      ((¬ Local.correct (Weighted.batch d v.tops e 6 a.layer.base) [] a.layer.point a.layer.request) →
        DenseProduct.First f g Blake.hashes a b DenseProduct.products ∨
        (DenseProduct.Prior f g Blake.hashes 20 a DenseProduct.products b ∧
          Residual ⟨d,v.tops,e⟩ b u)) := by
  obtain ⟨a,b,entry,prod,pos,words,requests,tail,fall⟩ := DenseProduct.actual ok d
  refine ⟨a,b,entry,prod,pos,words,requests,tail,?_⟩
  intro bad
  rcases fall bad with hit | ⟨prior,last⟩
  · exact .inl hit
  · exact .inr ⟨prior,standard_layers top tail last⟩


def referenceClaim (c : Context) (wr : Bool) (p : List Ext.Elem) :=
  NativeSampler.Layer.weighted (p.map Host.Tower.decode)
    (Local.remainingFn (Weighted.memoryTerms c.d c.tops c.e 6 wr) [])

def vectors (c : Context) (frame : Words) (p : List Ext.Elem) : (L × L) × (L × L) :=
  let claim := fun wr => Host.Tower.decode (Reduction.claim frame wr p)
  ((claim false,claim true),(referenceClaim c false p,referenceClaim c true p))

theorem reference_basis (c : Context) (wr : Bool) (j : Fin 16) :
    referenceClaim c wr (Weighted.basis j) =
      Reduction.table16 c.d c.tops c.e wr 6 j := by
  have point : (Weighted.basis j).map Host.Tower.decode =
      (Weighted.bits j).map (fun b => if b then (1 : L) else 0) := by
    unfold Weighted.basis
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> simp [Reduction.model_zero,Reduction.model_one]
  rw [referenceClaim,Weighted.memoryTerms,← Weighted.weighted_step,← Weighted.depths 6,
    Weighted.coefficients,point,Weighted.select,(Weighted.positions j).1]
  rfl

def EntryEvent (c : Context) (frame : Words) (s : Layer) :=
  let v := vectors c frame s.point
  (v.1 = v.2 ∧ ∃ j : Fin 16, (vectors c frame (Weighted.basis j)).1 ≠
    (vectors c frame (Weighted.basis j)).2) ∨
  (v.1 ≠ v.2 ∧ DenseGkr.combine (Host.Tower.decode s.base) v.1 =
    DenseGkr.combine (Host.Tower.decode s.base) v.2)

theorem entry_separation {c : Context} {frame : Words}
    (diff : ¬ Weighted.Matches c.d c.tops c.e 6 frame) :
    ∃ j : Fin 16, (vectors c frame (Weighted.basis j)).1 ≠
      (vectors c frame (Weighted.basis j)).2 := by
  by_contra! same
  apply diff
  intro wr j
  have pair := same j
  simp only [vectors,Prod.mk.injEq,Weighted.basis_claim,reference_basis] at pair
  cases wr
  · exact pair.1
  · exact pair.2

theorem entry_event {c : Context} {frame : Words} {s : Layer}
    (link : s.request = Weighted.request frame s.point s.base)
    (diff : ¬ Weighted.Matches c.d c.tops c.e 6 frame)
    (eq : Local.correct (Weighted.batch c.d c.tops c.e 6 s.base) [] s.point s.request) :
    EntryEvent c frame s := by
  let a := Host.Tower.decode s.base
  let side := fun wr => Local.remainingFn (Weighted.memoryTerms c.d c.tops c.e 6 wr) []
  have split : Local.remainingFn (Weighted.batch c.d c.tops c.e 6 s.base) [] =
      fun x => side false x + side true x * a := by
    funext x
    simp only [side,a,Weighted.batch,Local.remainingFn,List.nil_append,
      Weighted.memoryTerms,Weighted.terms,relation]
    ring
  rw [Local.correct,link,split,Weighted.combine] at eq
  simp only [Weighted.request,Ext.horner,List.foldr_cons,List.foldr_nil,Reduction.model_add,
    Host.Tower.model_mul,Reduction.model_zero,Reduction.model_one,zero_mul,add_zero,mul_one] at eq
  by_cases point : (vectors c frame s.point).1 = (vectors c frame s.point).2
  · exact .inl ⟨point,entry_separation diff⟩
  · exact .inr ⟨point,eq⟩

/-- The externally supplied frame need not be the honest one. A wrong
frame compared to the specified CPU columns must be accounted for in
the initial draw, the actual twenty product layers, or the three
following layers. This is a deterministic event inclusion. -/
theorem discrepancy {v : View} {e frame tape calls log actions : Words} {u : DenseWhir.Fold}
    (ok : DenseWhir.replay v e frame tape calls log actions = some u)
    (top : Masks.TopOK v.tops = true) (d : Masks.Jobs)
    (diff : ¬ Weighted.Matches d v.tops e 6 frame) :
    let c : Context := ⟨d,v.tops,e⟩
    let f := DenseProduct.reads d v.tops e
    let g := DenseProduct.writes d v.tops e
    ∃ a b s,
      DenseGkr.begin? v e frame ⟨0,tape,calls,0,log,actions⟩ = some a ∧
      (tape.drop 138).take 192 = frame ∧ Reduction.frame frame 6 = true ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      b.rest.pos = 7290 ∧ b.rest.tape = tape.drop 7290 ∧ b.rest.calls = calls.drop 3780 ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s ∧
      DenseWhir.front v e frame tape calls log actions = some s ∧
      (EntryEvent c frame a.layer ∨
        DenseProduct.First f g Blake.hashes a b DenseProduct.products ∨
        (DenseProduct.Prior f g Blake.hashes 20 a DenseProduct.products b ∧ Residual c b s)) := by
  simp only [DenseWhir.replay,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨s,pre,_⟩ := ok
  obtain ⟨a,b,begin',prod,pos,words,requests,tail,fall⟩ := chain pre top d
  obtain ⟨lo,hi,_,_,_,slice,frameOK,start,_⟩ := DenseGkr.checked_front begin'
  refine ⟨a,b,s,begin',slice,frameOK,prod,pos,words,requests,tail,pre,?_⟩
  by_cases good : Local.correct (Weighted.batch d v.tops e 6 a.layer.base) []
      a.layer.point a.layer.request
  · have link : a.layer.request = Weighted.request frame a.layer.point a.layer.base := by
      rw [start]
      exact (DenseGkr.first v e lo hi frame).2
    exact .inl (entry_event link diff good)
  · exact .inr (fall good)

#print axioms value
#print axioms sum
#print axioms entry
#print axioms bottom_eq
#print axioms column_eq
#print axioms bridge
#print axioms routes2
#print axioms routes4
#print axioms transfer
#print axioms lost
#print axioms through
#print axioms final_step
#print axioms standard_layers
#print axioms chain
#print axioms reference_basis
#print axioms entry_separation
#print axioms entry_event
#print axioms discrepancy
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStandard
