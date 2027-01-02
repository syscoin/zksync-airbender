import NativeWorkAppDenseBatch

/-!
Quadratic WHIR propagation on the actual standalone fold. Every term
contributes its own equality factor. A zero factor is allowed. No
division, random-oracle premise or conditioning on acceptance is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQuadratic
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (model_mul cast_limb)
open Reduction (model_add model_zero model_one)
open NativeSampler.Layer (interp factor)
open NativeSampler (eqLine eq_eval eq_degree)
open DenseWhir (Fold Term advance)
open DenseBatch (gamma RootHit)
open Polynomial
open scoped Classical
local notation "readExt" => Host.Tower.decode
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
noncomputable section
abbrev Table := List Bool → L

theorem factor_value (z a : Ext.Elem) :
    readExt (Gkr.equalityFactor z a) = factor (readExt z) (readExt a) := by
  have triple (a b c d e f : K) :
      Native.triple (a-d) (b-e) (c-f) = Native.triple a b c - Native.triple d e f := by
    simp only [Native.triple_eq,map_sub]
    ring
  have cast (a b : Nat) : ((a + prime - b % prime : Nat) : F) = (a : F) - b := by
    have hb : b % prime ≤ a + prime :=
      le_trans (Nat.mod_lt b (by decide +kernel : 0 < prime)).le (Nat.le_add_left _ _)
    rw [Nat.cast_sub hb,Nat.cast_add,cast_limb,show (prime : F) = 0 from ZMod.natCast_self _,add_zero]
  have sub (x y : Ext.Elem) : readExt (Ext.sub x y) = readExt x - readExt y := by
    unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.sub
    rw [Ext.packed_raw]
    simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,cast,sub_mul,
      Host.Tower.pair_sub,triple]
  simp only [Gkr.equalityFactor,model_add,sub,model_mul,model_one,factor]

def bindRow (t : Table) (x : L) : Table :=
  fun bs => (1-x) * t (false::bs) + x * t (true::bs)

theorem bind_value (t : Table) (p : List L) (x : L) :
    interp (bindRow t x) p = interp t (x::p) := by
  have aux (p : List L) (f g : Table) :
      interp (fun bs => (1-x)*f bs + x*g bs) p =
      (1-x)*interp f p + x*interp g p := by
    induction p generalizing f g with
    | nil => rfl
    | cons z p ih =>
      rw [interp,ih (fun bs => f (false::bs)) (fun bs => g (false::bs)),
        ih (fun bs => f (true::bs)) (fun bs => g (true::bs)),interp,interp]
      ring
  exact aux p (fun bs => t (false::bs)) (fun bs => t (true::bs))

def line (t : Table) (p : List L) (z w : L) : L[X] :=
  let a := interp (fun bs => t (false::bs)) p
  let b := interp (fun bs => t (true::bs)) p
  (C a + C (b-a) * X) * eqLine z * C w

theorem small (t : Table) (p : List L) (z w : L) :
    (line t p z w).natDegree ≤ 2 := by
  apply le_trans (natDegree_mul_C_le _ _)
  apply le_trans natDegree_mul_le
  exact Nat.add_le_add (natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)) (eq_degree z)

theorem endpoints (t : Table) (p : List L) (z w : L) :
    (line t p z w).eval 0 + (line t p z w).eval 1 = interp t (z::p) * w := by
  simp only [line,eval_mul,eval_add,eval_C,eval_X,eq_eval,interp]
  ring

theorem fold_value (t : Table) (p : List L) (z w a : Ext.Elem) :
    (line t p (readExt z) (readExt w)).eval (readExt a) =
    interp (bindRow t (readExt a)) p * readExt (Ext.mul w (Gkr.equalityFactor z a)) := by
  rw [bind_value,model_mul,factor_value]
  simp only [line,eval_mul,eval_add,eval_C,eval_X,eq_eval,interp,factor]
  ring

def powers (z : Ext.Elem) : Nat → List L
  | 0 => []
  | n+1 => readExt z :: powers (Ext.mul z z) n

def terms (t : Table) (n : Nat) : List Term → L
  | [] => 0
  | h::hs => interp t (powers h.base n) * readExt h.coeff + terms t n hs

def lines (t : Table) (n : Nat) : List Term → L[X]
  | [] => 0
  | h::hs => line t (powers (Ext.mul h.base h.base) n) (readExt h.base) (readExt h.coeff) +
      lines t n hs

theorem terms_short (t : Table) (n : Nat) (hs : List Term) :
    (lines t n hs).natDegree ≤ 2 := by
  induction hs with
  | nil => simp [lines]
  | cons h hs ih => exact natDegree_add_le_of_degree_le (small _ _ _ _) ih

theorem terms_sum (t : Table) (n : Nat) (hs : List Term) :
    (lines t n hs).eval 0 + (lines t n hs).eval 1 = terms t (n+1) hs := by
  induction hs with
  | nil => simp [lines,terms]
  | cons h hs ih =>
    rw [lines,eval_add,eval_add,add_add_add_comm,endpoints,ih]
    rfl

theorem terms_next (t : Table) (n : Nat) (hs : List Term) (a : Ext.Elem) :
    (lines t n hs).eval (readExt a) =
      terms (bindRow t (readExt a)) n (hs.map (DenseWhir.advance a)) := by
  induction hs with
  | nil => simp [lines,terms]
  | cons h hs ih =>
    rw [lines,eval_add,fold_value,ih]
    rfl

def truth (t : Table) (f : Fold) :=
  interp t (f.z.map readExt) * readExt f.scale + terms t f.z.length f.entries

def honest (t : Table) (f : Fold) (z : Ext.Elem) (zs : List Ext.Elem) :=
  line t (zs.map readExt) (readExt z) (readExt f.scale) + lines t zs.length f.entries

theorem formula (t : Table) (f : Fold) {z : Ext.Elem} {zs : List Ext.Elem}
    (shape : f.z = z::zs) :
    (honest t f z zs).natDegree ≤ 2 ∧
    (honest t f z zs).eval 0 + (honest t f z zs).eval 1 = truth t f := by
  refine ⟨natDegree_add_le_of_degree_le (small _ _ _ _) (terms_short _ _ _),?_⟩
  rw [honest,eval_add,eval_add,add_add_add_comm,endpoints,terms_sum,truth,shape]
  rfl

def proposed (xs : Words) : L[X] :=
  C (readExt (Ext.get xs 0)) +
    (C (readExt (Ext.get xs 1)) + C (readExt (Ext.get xs 2))*X)*X

theorem bound (xs : Words) : (proposed xs).natDegree ≤ 2 := by
  have horner {f : L[X]} {n : Nat} (k : L) (h : f.natDegree ≤ n) :
      (C k + f * X).natDegree ≤ n+1 :=
    natDegree_add_le_of_degree_le (by simp)
      (le_trans natDegree_mul_le (Nat.add_le_add h natDegree_X_le))
  exact horner _ (horner _ (by simp))

theorem scalar (xs : Words) (a : Ext.Elem) :
    readExt (Ext.horner (Ext.group 3 xs) a) = (proposed xs).eval (readExt a) := by
  change readExt (Ext.horner [Ext.get xs 0,Ext.get xs 1,Ext.get xs 2] a) = _
  simp only [Ext.horner,List.foldr_cons,List.foldr_nil,model_add,model_mul,model_zero,
    zero_mul,add_zero,proposed,eval_add,eval_C,eval_mul,eval_X]

theorem sum {q : Ext.Elem} {xs : Words} (ok : Ext.equal q (DenseWhir.endpoints xs) = true) :
    (proposed xs).eval 0 + (proposed xs).eval 1 = readExt q := by
  have same : Ext.toList q = Ext.toList (DenseWhir.endpoints xs) := beq_iff_eq.mp ok
  have eq : readExt q = readExt (DenseWhir.endpoints xs) :=
    congrArg (fun ws : Words => Native.point (ws.map BitVec.toNat)) same
  rw [eq]
  simp only [DenseWhir.endpoints,model_add,proposed,eval_add,eval_mul,eval_X,eval_C]
  ring


def transition (f : Fold) (zs : List Ext.Elem) (s : DenseWhir.State) (q a : Ext.Elem) : Fold :=
  { f with
    s, claim := q, z := zs,
    scale := Ext.mul f.scale (Gkr.equalityFactor (f.z.headD Ext.zero) a),
    entries := f.entries.map (DenseWhir.advance a) }

theorem updated (t : Table) (f : Fold) {z : Ext.Elem} {zs : List Ext.Elem}
    (shape : f.z = z::zs) (s : DenseWhir.State) (q a : Ext.Elem) :
    (honest t f z zs).eval (readExt a) =
      truth (bindRow t (readExt a)) (transition f zs s q a) := by
  rw [honest,eval_add,fold_value,terms_next]
  simp only [truth,transition,shape,List.headD_cons]

/-- Three explicit coefficients are absorbed before the work nonce. The
word after the work word starts the six-limb sample. -/
structure Draw (bits : Nat) (f g : Fold) (z : Ext.Elem) (zs : List Ext.Elem)
    (xs : Words) (seed : Seed) : Prop where
  shape : f.z = z::zs
  words : xs = f.s.c.tape.take 18 ∧ xs.length = 18 ∧ xs.all canonical = true
  tape : ∃ lo hi tail, f.s.c.tape.drop 18 = lo :: hi :: tail ∧
    seed = Statement.workSeed (Blake.hashes.chain f.s.seed xs) lo hi
  work : HashRead.passes (seed 0) bits = true
  replay : ∃ mid dest, DenseWhir.commit f.s 18 true = some (xs,mid) ∧
    DenseWhir.gate mid bits 1 = some (List.ofFn seed,dest) ∧ dest.seed = seed
  endpoints : (proposed xs).eval 0 + (proposed xs).eval 1 = readExt f.claim
  at_point : (proposed xs).eval (readExt (gamma seed)) = readExt g.claim
  next : g = transition f zs g.s g.claim (gamma seed)

theorem step {bits : Nat} {f g : Fold} {as bs : List Ext.Elem}
    (ok : DenseWhir.foldOne bits (f,as) = some (g,bs)) :
    ∃ z zs xs seed, Draw bits f g z zs xs seed ∧ bs = as ++ [gamma seed] := by
  unfold DenseWhir.foldOne at ok
  cases shape : f.z with
  | nil => simp only [shape] at ok; contradiction
  | cons z zs =>
    simp only [shape,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨s,q,a⟩,quad,last⟩ := ok
    obtain ⟨xs,mid,raw,dest,commit,_,ep,work,ha,hq,_,_⟩ := DenseWhir.quadratic_step quad
    obtain ⟨slice,len,canon,key,rem,_⟩ := DenseWhir.commit_words commit
    obtain ⟨lo,hi,tail,tape,_,_,_,_,pass,digest⟩ := DenseWhir.work_step work
    simp only [Gkr.draw,↓reduceIte,List.append_nil,Prod.mk.injEq] at digest
    obtain ⟨rfl,same⟩ := digest
    cases last
    subst q a
    refine ⟨z,zs,xs,_,⟨shape,⟨slice,len,canon rfl⟩,⟨lo,hi,tail,rem.symm.trans tape,?_⟩,
      pass,⟨mid,dest,commit,work,same⟩,sum ep,(scalar _ _).symm,?_⟩,rfl⟩
    · rw [key]
    · simp only [transition,shape,List.headD_cons,gamma]

def Wrong (t : Table) (f : Fold) := readExt f.claim ≠ truth t f

theorem initial {v : View} {e : Words} {lo hi : Word} {s : DenseGkr.State} {f : Fold}
    {seed : Seed} (h : DenseBatch.Batch v e lo hi s f seed) {d : Masks.Jobs}
    (bad : DenseBatch.Wrong d f seed) :
    Wrong (DenseBatch.mix d (readExt (gamma seed))) f := by
  obtain ⟨scale,entries,_⟩ := h.init
  rw [Wrong,truth,scale,entries,terms,model_one,mul_one,add_zero]
  exact bad

def delta (t : Table) (f : Fold) (z : Ext.Elem) (zs : List Ext.Elem) (xs : Words) :=
  proposed xs - honest t f z zs

theorem nonzero {t : Table} {bits : Nat} {f g : Fold} {z : Ext.Elem} {zs : List Ext.Elem}
    {xs : Words} {seed : Seed} (h : Draw bits f g z zs xs seed) (bad : Wrong t f) :
    delta t f z zs xs ≠ 0 ∧ (delta t f z zs xs).natDegree ≤ 2 := by
  obtain ⟨deg,eq⟩ := formula t f h.shape
  constructor
  · intro zero
    have same := sub_eq_zero.mp zero
    apply bad
    rw [← h.endpoints,same,eq]
  · exact (natDegree_sub_le _ _).trans (max_le (bound xs) deg)

theorem branch {t : Table} {bits : Nat} {f g : Fold} {z : Ext.Elem} {zs : List Ext.Elem}
    {xs : Words} {seed : Seed} (h : Draw bits f g z zs xs seed) (bad : Wrong t f) :
    RootHit (delta t f z zs xs) 2 seed ∨ Wrong (bindRow t (readExt (gamma seed))) g := by
  by_cases diff : Wrong (bindRow t (readExt (gamma seed))) g
  · exact .inr diff
  · obtain ⟨nz,deg⟩ := nonzero h bad
    refine .inl (DenseBatch.counted nz deg ?_)
    rw [delta,eval_sub,h.at_point,updated t f h.shape g.s g.claim,← h.next,sub_eq_zero]
    exact not_not.mp diff


def restrict (t : Table) (as : List Ext.Elem) :=
  as.foldl (fun u a => bindRow u (readExt a)) t

def Run (bits : Nat) (f : Fold) (as : List Ext.Elem) (ks : List Nat) (g : Fold)
    (bs : List Ext.Elem) :=
  ks.foldlM (fun u _ => DenseWhir.foldOne bits u) (f,as) = some (g,bs)

def Loss (t : Table) (bits : Nat) (f : Fold) (as : List Ext.Elem) (ks : List Nat) (g : Fold)
    (bs : List Ext.Elem) :=
  ∃ left i right a us b vs z zs xs seed,
    ks = left ++ i :: right ∧ Run bits f as left a us ∧
    DenseWhir.foldOne bits (a,us) = some (b,vs) ∧ Run bits b vs right g bs ∧
    Draw bits a b z zs xs seed ∧ Wrong (restrict t us) a ∧
    RootHit (delta (restrict t us) a z zs xs) 2 seed

theorem block {t : Table} {bits : Nat} {f g : Fold} {as bs : List Ext.Elem} {ks : List Nat}
    (run : Run bits f as ks g bs) (bad : Wrong (restrict t as) f) :
    Loss t bits f as ks g bs ∨ Wrong (restrict t bs) g := by
  induction ks generalizing f as with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (f,as) = some (g,bs) from run))
    exact .inr bad
  | cons k ks ih =>
    simp only [Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨m,ms⟩,one,rest⟩ := run
    obtain ⟨z,zs,xs,seed,draw,extend⟩ := step one
    rcases branch draw bad with root | carry
    · exact .inl ⟨[],k,ks,f,as,m,ms,z,zs,xs,seed,rfl,rfl,one,rest,draw,bad,root⟩
    have next : Wrong (restrict t ms) m := by
      rw [extend,restrict,List.foldl_append]
      exact carry
    rcases ih rest next with ⟨left,i,right,a,us,b,vs,y,ys,ws,d,h,pre,post⟩ | loss
    · refine .inl ⟨k::left,i,right,a,us,b,vs,y,ys,ws,d,by rw [h]; rfl,?_,post⟩
      rw [Run,List.foldlM_cons,one]
      exact pre
    · exact .inr loss

#print axioms factor_value
#print axioms bind_value
#print axioms small
#print axioms endpoints
#print axioms fold_value
#print axioms terms_short
#print axioms terms_sum
#print axioms terms_next
#print axioms formula
#print axioms bound
#print axioms scalar
#print axioms sum
#print axioms updated
#print axioms step
#print axioms initial
#print axioms nonzero
#print axioms branch
#print axioms block
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQuadratic
