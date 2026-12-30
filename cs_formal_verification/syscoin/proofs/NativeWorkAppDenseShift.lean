import NativeWorkAppDenseQuadratic
import NativeWorkAppDensePaths
import NativeWorkWhirLists

/-!
Shifting a discrepancy through the five nonterminal batches.
The forecast reads reference leaves by tree address. It uses the
original input position for each exponent even after sorting.
The cap binding alternative is kept separate from the root count.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3800000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseShift
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (model_mul)
open Reduction (model_add model_zero)
open NativeSampler.Layer (interp)
open DenseWhir (Round Query Window Context Stack Term Fold power)
open DenseQuadratic (Table terms powers truth Wrong)
open DensePaths (History Hit Leaves Bound)
open Polynomial Finset
open scoped Classical
local notation "readExt" => Host.Tower.decode
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash NativeSampler.support
noncomputable section

def weights (d : Ext.Elem) (n : Nat) := ((Whir.powers d (n+2)).drop 2).toArray

theorem weight {d w : Ext.Elem} {n i : Nat} (hi : i < n)
    (h : (weights d n)[i]? = some w) : readExt w = readExt d ^ (i+2) := by
  have p := WhirLocal.ShiftLists.power_at d (n+2) (i+2) (by omega)
  simp only [weights,List.getElem?_toArray,List.getElem?_drop] at h
  rw [Nat.add_comm 2] at h
  rw [h] at p
  exact p

def opened (r : Round) (gamma as : List Ext.Elem) (q : Query) (data : Words) :=
  if r.folds = 1 then DenseWhir.baseFold gamma (as.headD Ext.zero) q.index data
  else Ext.dot (Ext.group (2^r.folds) data) (DenseWhir.tensor as)

def offset (t : DenseQuadratic.Table) (n : Nat) (a : Window) :=
  readExt a.correction - terms t n a.entries

def err (t : DenseQuadratic.Table) (n : Nat) (base value : Ext.Elem) :=
  readExt value - interp t (powers base n)

def piece (t : DenseQuadratic.Table) (n : Nat) (r : Round) (gs as : List Ext.Elem)
    (q : Query) (data : Words) : L[X] :=
  C (err t n (power r q.index) (opened r gs as q data)) * X^(q.input+2)

def context (r : Round) (f : Fold) (as : List Ext.Elem) (d : Ext.Elem) : Context :=
  ⟨r,f.cap,f.gamma,as,DenseWhir.tensor as,weights d r.queries,none⟩

theorem accounting {r : Round} {f : Fold} {as : List Ext.Elem} {d : Ext.Elem}
    {qs : List Query} {a b : Window} (t : DenseQuadratic.Table)
    (small : ∀ q ∈ qs, q.input < r.queries)
    (ok : DenseWhir.opens (context r f as d) qs a = some b) :
    ∃ hs, History (context r f as d) qs a.stack b.stack hs ∧
      offset t f.z.length b = offset t f.z.length a +
      ((hs.map fun h => piece t f.z.length r f.gamma as h.q h.data).sum).eval (readExt d) := by
  induction qs generalizing a with
  | nil =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    exact ⟨[],.nil,by simp⟩
  | cons q qs ih =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨data,u⟩,read,step⟩ := ok
    have h : (context r f as d).finalCoeffs = none := rfl
    simp only [h,Option.bind_eq_some_iff] at step
    obtain ⟨w,found,_,eq,rest⟩ := step
    cases eq
    obtain ⟨hs,hist,value⟩ := ih (fun x hx => small x (List.mem_cons_of_mem q hx)) rest
    have coeff := weight (d := d) (small q List.mem_cons_self) found
    refine ⟨_,.cons read hist,?_⟩
    rw [value,List.map_cons,List.sum_cons,eval_add,← add_assoc]
    apply congrArg (· + _)
    simp only [offset,context,terms,model_add,model_mul,coeff,piece,eval_mul,eval_C,
      eval_pow,eval_X,err,opened]
    have linear (a b c d e : L) : a + b*c - (d*c + e) = a - e + (b-d)*c := by ring
    exact linear _ (readExt (opened r f.gamma as q data)) _ _ _

theorem bounded {r : Round} {raw : Words} {q : Query}
    (mem : q ∈ DenseWhir.ordered r raw) : q.input < r.queries := by
  have h := List.mem_map_of_mem (f := Query.input) mem
  exact List.mem_range.mp ((DenseWhir.order_preserved r raw).mem_iff.mp h)

def queryPoly (t : DenseQuadratic.Table) (f : Fold) (r : Round) (as : List Ext.Elem) (leaves : Leaves)
    (qs : List Query) : L[X] :=
  (qs.map fun q => piece t f.z.length r f.gamma as q (leaves q.tree)).sum

theorem posted {ctx : Context} {qs : List Query} {hs : List Hit} {a b : Stack}
    {leaves : Leaves} (hist : History ctx qs a b hs) (same : ∀ h ∈ hs, h.data = leaves h.q.tree)
    (t : DenseQuadratic.Table) (f : Fold) (r : Round) (as : List Ext.Elem) :
    (hs.map fun h => piece t f.z.length r f.gamma as h.q h.data).sum =
      queryPoly t f r as leaves qs := by
  rw [queryPoly,← (DensePaths.queries hist).1,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x hx => by simp only [Function.comp_apply,same x hx])

theorem short (t : DenseQuadratic.Table) (f : Fold) (r : Round) (as : List Ext.Elem) (leaves : Leaves)
    (qs : List Query) (small : ∀ q ∈ qs, q.input < r.queries) :
    (queryPoly t f r as leaves qs).natDegree ≤ r.queries+1 ∧
      (queryPoly t f r as leaves qs).eval 0 = 0 := by
  induction qs with
  | nil => simp [queryPoly]
  | cons q qs ih =>
    obtain ⟨deg,e⟩ := ih (fun x hx => small x (List.mem_cons_of_mem q hx))
    change (piece _ _ _ _ _ _ _ + queryPoly t f r as leaves qs).natDegree ≤ _ ∧
      (piece _ _ _ _ _ _ _ + queryPoly t f r as leaves qs).eval 0 = 0
    have b := small q List.mem_cons_self
    refine ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_X_pow_le _ _).trans (by omega)) deg,?_⟩
    rw [eval_add,e,piece,eval_mul,eval_pow,eval_X,zero_pow (by omega),mul_zero,add_zero]


def key (x : DenseWhir.State) := List.ofFn x.seed

def answer (x : DenseWhir.State) := Blake.hashes.hash (key x)

def sample (x : DenseWhir.State) := NativeSampler.words (Gkr.Local.firstSix (answer x))

structure Fresh (x y : DenseWhir.State) (d : Ext.Elem) : Prop where
  reply : y.seed = answer x
  actions : x.c.actions.take 19 =
    [2,BitVec.ofNat 32 x.c.prior,8] ++ key x ++ List.ofFn (answer x)
  reads : x.c.reads.take 11 = VerifierReads.raw 1 (List.ofFn (answer x))
  next : y.c.actions = x.c.actions.drop 19 ∧ y.c.reads = x.c.reads.drop 11 ∧
    y.c.prior = x.c.prior+1 ∧ y.history = x.history
  lane : readExt d = Native.point (sample x)

theorem fresh_at {x y : DenseWhir.State} {d : Ext.Elem}
    (ok : DenseWhir.fresh x = some (d,y)) : Fresh x y d := by
  simp only [DenseWhir.fresh,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,valid,last⟩ := ok
  split at valid <;> try contradiction
  rename_i yes
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  cases last
  exact ⟨rfl,yes.1,yes.2,⟨rfl,rfl,rfl,rfl⟩,Gkr.Local.decode_draw _⟩

theorem same_key {x y x' y' : DenseWhir.State} {d d' : Ext.Elem}
    (one : Fresh x y d) (two : Fresh x' y' d') (eq : key x = key x') :
    y.seed = y'.seed ∧ readExt d = readExt d' := by
  rw [one.reply,two.reply,one.lane,two.lane,sample,sample,answer,answer,eq]
  exact ⟨rfl,rfl⟩

def forecast (t : DenseQuadratic.Table) (f : Fold) (r : Round) (as : List Ext.Elem)
    (leaves : Leaves) (outside data raw : Words) : L[X] :=
  C (readExt f.claim - truth t f) +
    C (err t f.z.length (DenseWhir.field outside) (Ext.get data 0)) * X +
    queryPoly t f r as leaves (DenseWhir.ordered r raw)

theorem fixed {t : DenseQuadratic.Table} {f : Fold} (bad : Wrong t f)
    (r : Round) (as : List Ext.Elem) (leaves : Leaves) (outside data raw : Words) :
    let p := forecast t f r as leaves outside data raw
    p ≠ 0 ∧ p.natDegree ≤ r.queries+1 := by
  obtain ⟨deg,eq⟩ := short t f r as leaves (DenseWhir.ordered r raw) (fun _ => bounded)
  dsimp only
  constructor
  · intro zero
    have same := congrArg (Polynomial.eval (0 : L)) zero
    rw [forecast,eval_add,eval_add,eval_C,eval_mul,eval_X,eq,mul_zero,add_zero,add_zero,
      eval_zero,sub_eq_zero] at same
    exact bad same
  · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega)))) deg

def Root (p : L[X]) (r : Round) (x : DenseWhir.State) :=
  p ≠ 0 ∧ p.natDegree ≤ r.queries+1 ∧
    sample x ∈ NativeSampler.Residue.PolynomialMass.hits p ∧
    (NativeSampler.Residue.PolynomialMass.hits p).card ≤ 729*(r.queries+1)

theorem price {p : L[X]} {r : Round} {x y : DenseWhir.State} {d : Ext.Elem}
    (fresh : Fresh x y d) (nz : p ≠ 0) (deg : p.natDegree ≤ r.queries+1)
    (vanish : p.eval (readExt d) = 0) : Root p r x := by
  have mem (n : Nat) (a : NativeSampler.Draw n) :
      NativeSampler.words a ∈ NativeSampler.support n := by
    rw [NativeSampler.support]
    exact mem_image_of_mem _ (mem_univ a)
  rw [fresh.lane] at vanish
  exact ⟨nz,deg,mem_filter.mpr ⟨mem _ _,vanish⟩,
    (NativeSampler.Residue.PolynomialMass.mass_le p nz).trans (Nat.mul_le_mul_left _ deg)⟩

def start (f : Fold) (outside data : Words) (d : Ext.Elem) (y : DenseWhir.State) : Window :=
  ⟨{c := y.c},Ext.mul (Ext.get data 0) d,⟨DenseWhir.field outside,d⟩::f.entries⟩

def finish (f : Fold) (cap : Words) (y : DenseWhir.State) (b : Window) : Fold :=
  { f with s := {y with c := b.stack.c}, claim := Ext.add f.claim b.correction,
           entries := b.entries, cap }

theorem difference {t : DenseQuadratic.Table} {f : Fold} {r : Round} {as : List Ext.Elem}
    {leaves : Leaves} {outside data raw : Words} {d : Ext.Elem}
    {y : DenseWhir.State} {b : Window} {cap : Words}
    (eq : offset t f.z.length b = offset t f.z.length (start f outside data d y) +
      (queryPoly t f r as leaves (DenseWhir.ordered r raw)).eval (readExt d)) :
    (forecast t f r as leaves outside data raw).eval (readExt d) =
      readExt (finish f cap y b).claim - truth t (finish f cap y b) := by
  simp only [offset,start,terms,model_mul] at eq
  simp only [forecast,eval_add,eval_mul,eval_X,eval_C,err,finish,truth,model_add]
  rw [sub_eq_iff_eq_add.mp eq]
  ring

def Loss (t : DenseQuadratic.Table) (r : Round) (f : Fold) (as : List Ext.Elem)
    (leaves : Leaves) (g : Fold) :=
  ∃ cap u outside v data s raw x d y b hs,
    DenseWhir.commit f.s 128 false = some (cap,u) ∧
    DenseWhir.gate u r.oodBits 1 = some (outside,v) ∧
    DenseWhir.commit v 6 true = some (data,s) ∧
    DenseWhir.gate s r.queryBits r.blocks = some (raw,x) ∧
    DenseWhir.fresh x = some (d,y) ∧ Fresh x y d ∧
    DenseWhir.opens (context r f as d) (DenseWhir.ordered r raw) (start f outside data d y) = some b ∧
    History (context r f as d) (DenseWhir.ordered r raw)
      (start f outside data d y).stack b.stack hs ∧ g = finish f cap y b ∧
    (¬ Bound leaves (r.width-4) f.cap ∨
      (∃ h ∈ hs, Hit.bad (context r f as d) leaves h) ∨
      Root (forecast t f r as leaves outside data raw) r x)

theorem branch {t : DenseQuadratic.Table} {f g : Fold} {r : Round} {as : List Ext.Elem}
    (ok : DenseWhir.update r f as = some g) (leaves : Leaves) (bad : Wrong t f) :
    Loss t r f as leaves g ∨ Wrong t g := by
  by_cases carry : Wrong t g
  · exact .inr carry
  have right := not_not.mp carry
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨cap,u⟩,head,⟨outside,v⟩,draw,⟨data,s⟩,value,⟨raw,x⟩,gate,⟨d,y⟩,fresh,b,opened,eq⟩ := ok
  have run : DenseWhir.opens (context r f as d) (DenseWhir.ordered r raw)
      (start f outside data d y) = some b := opened
  obtain ⟨hs,hist,e⟩ := accounting t (fun _ => bounded) run
  have done : finish f cap y b = g := Option.some.inj eq
  have record := fresh_at fresh
  refine .inl ⟨cap,u,outside,v,data,s,raw,x,d,y,b,hs,head,draw,value,gate,fresh,record,run,
    hist,done.symm,?_⟩
  by_cases matchesCap : Bound leaves (r.width-4) f.cap
  · rcases DensePaths.agreement (c := context r f as d) matchesCap hist with same | other
    · rw [posted hist same] at e
      obtain ⟨nz,deg⟩ := fixed bad r as leaves outside data raw
      refine .inr (.inr (price record nz deg ?_))
      rw [difference (cap := cap) e,done,sub_eq_zero]
      exact right
    · exact .inr (.inl other)
  · exact .inl matchesCap

#print axioms weight
#print axioms accounting
#print axioms bounded
#print axioms posted
#print axioms short
#print axioms fresh_at
#print axioms same_key
#print axioms fixed
#print axioms price
#print axioms difference
#print axioms branch
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseShift
