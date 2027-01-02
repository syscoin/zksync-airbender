import NativeWorkAppDenseStandard
import NativePolynomialMass

/-!
The standalone WHIR batch takes only the 32 physical claims, in order.
A difference can disappear at this gate only at a root of a nonzero
polynomial determined by the incoming state and reference columns.
The finite count is over raw six-word tuples, with no distribution
assumed for the gated digest or for the winning work attempt.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBatch
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (model_mul)
local notation "readExt" => Host.Tower.decode
open NativeSampler.Layer (interp)
open NativeSampler.Residue.PolynomialMass (hits mass_le support_iff)
open Finset Polynomial
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash NativeSampler.support
noncomputable section

def atClaim (xs : List Ext.Elem) (i : Nat) := readExt (xs[i]?.getD Ext.zero)

theorem ordered (xs : List Ext.Elem) (g : Ext.Elem) (n : Nat) (len : n ≤ xs.length) :
    readExt (Ext.dot (xs.take n) (Whir.powers g n)) =
      ∑ i ∈ range n, atClaim xs i * readExt g ^ i := by
  let step : Nat → StateM Ext.Elem Ext.Elem := fun _ => do
    let a ← MonadState.get
    MonadState.set (Ext.mul a g)
    return a
  have aux (ks : List Nat) (a : Ext.Elem) (ys : List Ext.Elem) (h : ks.length ≤ ys.length) :
      Reduction.dot ((ys.take ks.length).map readExt)
        (((ks.mapM step).run' a).map readExt) =
        (∑ i ∈ range ks.length, atClaim ys i * readExt g ^ i) * readExt a := by
    induction ks generalizing ys a with
    | nil => simp [Reduction.dot]
    | cons k ks ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        have e : ((k::ks).mapM step).run' a =
            a :: (ks.mapM step).run' (Ext.mul a g) := by rw [List.mapM_cons]; rfl
        rw [e,List.length_cons,List.take_succ_cons,List.map_cons,List.map_cons,
          Finset.sum_range_succ']
        change readExt y * readExt a + Reduction.dot _ _ = _
        rw [ih _ _ (Nat.le_of_succ_le_succ h),model_mul]
        simp only [atClaim,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
          pow_zero,mul_one,pow_succ,← mul_assoc,← Finset.sum_mul]
        ring
  rw [Reduction.inner,Whir.powers]
  simpa only [List.length_range,Reduction.model_one,mul_one] using
    aux (List.range n) Ext.one xs (by simpa only [List.length_range])

def mix (d : Masks.Jobs) (g : L) (bs : List Bool) :=
  ∑ i ∈ range 32, DenseAddress.physical d i bs * g^i

theorem distribute (p : List L) (g : L) (f : Nat → List Bool → L) :
    interp (fun bs => ∑ i ∈ range 32, f i bs * g^i) p =
      ∑ i ∈ range 32, interp (f i) p * g^i := by
  induction p generalizing f with
  | nil => simp only [interp]
  | cons z p ih =>
    rw [interp,ih (fun i bs => f i (false::bs)),ih (fun i bs => f i (true::bs)),
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [interp]
    ring

def coeffAt (d : Masks.Jobs) (s : DenseGkr.State) (i : Nat) : L :=
  atClaim s.layer.claims i - interp (DenseAddress.physical d i) (s.layer.point.map readExt)

def gap (d : Masks.Jobs) (s : DenseGkr.State) : L[X] :=
  ∑ i ∈ range 32, C (coeffAt d s i) * X^i

theorem degree (d : Masks.Jobs) (s : DenseGkr.State) : (gap d s).natDegree ≤ 31 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem coordinate (d : Masks.Jobs) (s : DenseGkr.State) (i : Fin 32) :
    (gap d s).coeff i.val = coeffAt d s i.val := by
  have idx : i.val ∈ range 32 := mem_range.mpr i.isLt
  rw [gap,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,ite_eq_left idx]

theorem physical_gap {c : DenseStandard.Context} {r s : DenseGkr.State}
    (last : DenseStandard.Valid c 8 34 r s) (miss : DenseStandard.Missing c r) :
    gap c.d s ≠ 0 := by
  obtain ⟨z,walk,_,_,i,bad⟩ := miss
  obtain ⟨m,run,_,point,claims,_,_⟩ := DenseAddress.checked_last last
  have same : m = z := Option.some.inj (run.symm.trans walk)
  subst m
  intro hz
  have h := coordinate c.d s i
  rw [hz,coeff_zero,eq_comm,coeffAt,sub_eq_zero,point,claims,atClaim,Ext.group,
      List.getElem?_map,List.getElem?_range (show i.val < 34 from by omega)] at h
  exact bad h

theorem identity (d : Masks.Jobs) (s : DenseGkr.State) (len : s.layer.claims.length = 34)
    (g : Ext.Elem) :
    (gap d s).eval (readExt g) =
      readExt (Ext.dot (s.layer.claims.take 32) (Whir.powers g 32)) -
      interp (mix d (readExt g)) (s.layer.point.map readExt) := by
  unfold mix
  rw [gap,eval_finsetSum,ordered _ _ _ (by omega),distribute]
  simp only [eval_mul,eval_C,eval_pow,eval_X,coeffAt,sub_mul,Finset.sum_sub_distrib]

def rawLane (s : Seed) : NativeSampler.Draw NativeSampler.limit :=
  fun i => (s ⟨i.val+1,by omega⟩).toFin

theorem projected (s : Seed) :
    readExt (DenseWhir.field (List.ofFn s)) = Native.point (NativeSampler.words (rawLane s)) := by
  have red (w : Word) : ((reduceRaw w).toNat : F) = (w.toNat : F) := by
    rw [(reduce_raw w).1,Host.Tower.cast_limb]
  change Native.triple
    (Host.Tower.norm ((reduceRaw (s 1)).toNat,(reduceRaw (s 2)).toNat))
    (Host.Tower.norm ((reduceRaw (s 3)).toNat,(reduceRaw (s 4)).toNat))
    (Host.Tower.norm ((reduceRaw (s 5)).toNat,(reduceRaw (s 6)).toNat)) = _
  simp only [Host.Tower.norm,Host.Tower.interp,red]
  rfl

theorem lane_mem (s : Seed) : NativeSampler.words (rawLane s) ∈
    NativeSampler.support NativeSampler.limit := by
  have anyDraw (n : Nat) (d : NativeSampler.Draw n) :
      NativeSampler.words d ∈ NativeSampler.support n := by
    rw [NativeSampler.support]
    exact mem_image_of_mem _ (mem_univ d)
  exact anyDraw _ (rawLane s)


def before (v : View) (e : Words) (lo hi : Word) (s : DenseGkr.State) : DenseWhir.State :=
  ⟨s.layer.seed,s.rest,[⟨List.ofFn (DenseGkr.incoming v e),lo,hi,0⟩]⟩

def gamma (seed : Seed) := DenseWhir.field (List.ofFn seed)

structure Batch (v : View) (e : Words) (lo hi : Word) (s : DenseGkr.State)
    (f : DenseWhir.Fold) (seed : Seed) : Prop where
  pos : s.rest.pos = 9294
  prior : s.rest.prior = 50
  length : s.layer.claims.length = 34
  dimension : s.layer.point.length = 24
  nonce : ∃ a b tail, s.rest.tape = a :: b :: tail ∧ seed = Statement.workSeed s.layer.seed a b
  work : HashRead.passes (seed 0) 11 = true
  read : DenseWhir.gate (before v e lo hi s) 11 1 = some (List.ofFn seed,f.s)
  result : f.s.seed = seed
  state : f.s.c.pos = 9296 ∧ f.s.c.prior = 52
  point : f.z = s.layer.point
  weights : f.gamma = Whir.powers (gamma seed) 32
  claim : f.claim = Ext.dot (s.layer.claims.take 32) f.gamma
  init : f.scale = Ext.one ∧ f.entries = [] ∧ f.cap = v.init

theorem actual {v : View} {e : Words} {lo hi : Word} {s : DenseGkr.State} {f : DenseWhir.Fold}
    (start : DenseWhir.begin? v e lo hi s = some f) :
    ∃ seed, Batch v e lo hi s f seed := by
  simp only [DenseWhir.begin?,guard,pure,Bind.bind,Option.bind_eq_some_iff] at start
  obtain ⟨_,guarded,⟨ws,t⟩,gate,eq⟩ := start
  split at guarded <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨⟨pos,prior⟩,size⟩,dim⟩ := good
  obtain ⟨a,b,tail,tape,_,next,offset,_,work,draw⟩ := DenseWhir.work_step gate
  simp only [Gkr.draw,↓reduceIte,List.append_nil,Prod.mk.injEq] at draw
  obtain ⟨rfl,same⟩ := draw
  cases eq
  refine ⟨_,pos,prior,size,dim,⟨a,b,tail,tape,rfl⟩,work,gate,same,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨next.trans (by rw [pos]),offset.trans (by rw [prior])⟩

def Wrong (d : Masks.Jobs) (f : DenseWhir.Fold) (seed : Seed) :=
  readExt f.claim ≠ interp (mix d (readExt (gamma seed))) (f.z.map readExt)

def RootHit (p : L[X]) (k : Nat) (seed : Seed) : Prop :=
  p ≠ 0 ∧ p.natDegree ≤ k ∧ NativeSampler.words (rawLane seed) ∈ hits p ∧
    (hits p).card ≤ 729*k

theorem counted {p : L[X]} {k : Nat} {seed : Seed} (nz : p ≠ 0) (deg : p.natDegree ≤ k)
    (root : p.eval (readExt (gamma seed)) = 0) : RootHit p k seed := by
  refine ⟨nz,deg,mem_filter.mpr ⟨lane_mem seed,?_⟩,(mass_le p nz).trans (Nat.mul_le_mul_left _ deg)⟩
  rw [gamma,projected] at root
  exact root

theorem branch {v : View} {e : Words} {lo hi : Word} {s : DenseGkr.State} {f : DenseWhir.Fold}
    {seed : Seed} (step : Batch v e lo hi s f seed) {d : Masks.Jobs} (nz : gap d s ≠ 0) :
    RootHit (gap d s) 31 seed ∨ Wrong d f seed := by
  by_cases h : Wrong d f seed
  · exact .inr h
  · refine .inl (counted nz (degree d s) ?_)
    rw [identity _ _ step.length,← step.weights,← step.claim,← step.point,sub_eq_zero]
    exact not_not.mp h

def Early (c : DenseStandard.Context) (a s : DenseGkr.State) :=
  ∃ b r, DenseStandard.Valid c 2 4 a b ∧ DenseStandard.Valid c 4 8 b r ∧
    DenseStandard.Valid c 8 34 r s ∧
    (DenseStandard.Round (DenseStandard.two c) a ∨
      DenseStandard.Batch (DenseStandard.four c) b.layer ∨
      DenseStandard.Round (DenseStandard.four c) b ∨
      DenseStandard.Batch (DenseStandard.eight c) r.layer ∨
      DenseStandard.Round (DenseStandard.eight c) r)

theorem standard {c : DenseStandard.Context} {a s : DenseGkr.State}
    (res : DenseStandard.Residual c a s) : Early c a s ∨ gap c.d s ≠ 0 := by
  obtain ⟨b,r,x,y,z,alt⟩ := res
  rcases alt with first | second | third | fourth | fifth | missing
  · exact .inl ⟨b,r,x,y,z,.inl first⟩
  · exact .inl ⟨b,r,x,y,z,.inr (.inl second)⟩
  · exact .inl ⟨b,r,x,y,z,.inr (.inr (.inl third))⟩
  · exact .inl ⟨b,r,x,y,z,.inr (.inr (.inr (.inl fourth)))⟩
  · exact .inl ⟨b,r,x,y,z,.inr (.inr (.inr (.inr fifth)))⟩
  · exact .inr (physical_gap z missing)

def Earlier (c : DenseStandard.Context) (frame : Words) (a b s : DenseGkr.State) :=
  DenseStandard.EntryEvent c frame a.layer ∨
    DenseProduct.First (DenseProduct.reads c.d c.tops c.e) (DenseProduct.writes c.d c.tops c.e)
      Blake.hashes a b DenseProduct.products ∨ Early c b s

/-- The gate, column state and remaining WHIR folds are from the same
execution. The reference need not be authenticated for this deterministic
inclusion. Pricing requires a reference fixed before the response. -/
theorem discrepancy {v : View} {e frame tape calls log actions : Words} {u : DenseWhir.Fold}
    (ok : DenseWhir.replay v e frame tape calls log actions = some u)
    (top : Masks.TopOK v.tops = true) (d : Masks.Jobs)
    (diff : ¬ Weighted.Matches d v.tops e 6 frame) :
    ∃ a b s lo hi f seed,
      DenseGkr.begin? v e frame ⟨0,tape,calls,0,log,actions⟩ = some a ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s ∧
      DenseWhir.front v e frame tape calls log actions = some s ∧
      tape[136]? = some lo ∧ tape[137]? = some hi ∧
      DenseWhir.begin? v e lo hi s = some f ∧ Batch v e lo hi s f seed ∧
      DenseWhir.schedule.foldlM DenseWhir.round f = some u ∧
      (Earlier ⟨d,v.tops,e⟩ frame a b s ∨ RootHit (gap d s) 31 seed ∨ Wrong d f seed) := by
  obtain ⟨a,b,s,start,_,_,prod,_,_,_,steps,front,alt⟩ :=
    DenseStandard.discrepancy ok top d diff
  simp only [DenseWhir.replay,front,Bind.bind,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,rfl,lo,hlo,hi,hhi,f,begin',tail⟩ := ok
  obtain ⟨seed,batch⟩ := actual begin'
  refine ⟨a,b,s,lo,hi,f,seed,start,prod,steps,front,hlo,hhi,begin',batch,tail,?_⟩
  rcases alt with entry | product | ⟨_,res⟩
  · exact .inl (.inl entry)
  · exact .inl (.inr (.inl product))
  · rcases standard res with early | nz
    · exact .inl (.inr (.inr early))
    · exact .inr (branch batch nz)


/-- A change confined to either virtual column cannot affect this dot
product. This says nothing about the separate virtual gate checks. -/
theorem virtual_tail (xs ys zs : List Ext.Elem) (h : xs.length = 32) (g : Ext.Elem) :
    Ext.dot ((xs ++ ys).take 32) (Whir.powers g 32) =
      Ext.dot ((xs ++ zs).take 32) (Whir.powers g 32) := by
  rw [← h,List.take_left,List.take_left]

theorem single (xs : List Ext.Elem) (g : Ext.Elem) (len : xs.length = 34)
    (i : Fin 32) (only : ∀ j < 32, j ≠ i.val → atClaim xs j = 0) :
    readExt (Ext.dot (xs.take 32) (Whir.powers g 32)) = atClaim xs i.val * readExt g ^ i.val := by
  rw [ordered _ _ _ (by omega),Finset.sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
  intro j hj ne
  rw [only j (mem_range.mp hj) ne,zero_mul]

theorem zero_challenge (xs : List Ext.Elem) (len : xs.length = 34) :
    readExt (Ext.dot (xs.take 32) (Whir.powers Ext.zero 32)) = atClaim xs 0 := by
  rw [ordered _ _ _ (by omega),Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by decide)),
    pow_zero,mul_one]
  intro j _ ne
  rw [Reduction.model_zero,zero_pow ne,mul_zero]

#print axioms ordered
#print axioms distribute
#print axioms degree
#print axioms coordinate
#print axioms physical_gap
#print axioms identity
#print axioms projected
#print axioms lane_mem
#print axioms actual
#print axioms counted
#print axioms branch
#print axioms standard
#print axioms discrepancy
#print axioms virtual_tail
#print axioms single
#print axioms zero_challenge
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBatch
