import NativeWorkAppDensePriorReadback
import NativeWorkAppDensePrefixCuts
import NativeWorkAppDensePrefixProject
import NativeWorkAppDensePrefixFold
import NativeWorkAppDensePrefixQuery
import NativeWorkAppDenseShuffle
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseHolds
import NativeWorkAppDenseMixing
import NativeWorkAppDenseMobius
import NativeWorkAppDenseCubic
import NativeWorkAppDenseOutside
import NativeWorkAppMasks
import NC4Sparse

/-!
FF09, slot 6. Produce both endpoint evaluations before the sixth
commitment. The computational inputs are a masked job, a view, the
external challenge words and at most the first 9454 component words.
No work search, action data, submitted sixth coefficients, openings,
retained evaluations or supplied monomial vector enter this producer.

The reference implementation indexes the masked stripes directly.
The coefficient transform shares subproblems. A second theorem covers
the equivalent order used by first_fold/outside.rs, in which the
Möbius transform precedes the fold. The large field loops belong on
the producer host. No concrete execution is asserted here.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEvalPairs

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf)
open Syscoin.BabyBear6.E39610A6
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open DenseVectors (Col evaluate)
open DenseChildren (address mix model_sub)
open DenseMobius (side coeff vector)
open DenseWhir (Fold Term Query Window Context)
open DenseReceived (Verified Session)
open DenseBoundary (base)
open DensePriorReadback (Received pairWords extraWords evaluationFile)
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseWhir.ordered DenseWhir.front DenseWhir.update
attribute [local irreducible] DenseWhir.foldOne DenseWhir.replay DenseWhir.field
attribute [local irreducible] DensePrefixOnly.recover DensePrefixFold.batch DensePrefixFold.foldKey
attribute [local irreducible] DensePrefixQuery.outside DensePrefixQuery.querySeed
attribute [local irreducible] DensePrefixRead.work Host.Tower.decode DenseDispatch.concrete
local notation "dec6" => Host.Tower.decode

/-! Physical rows and the first low-bit fold. -/

def row (job : Masks.Job) (powers : List Elem) (i : Nat) : Elem :=
  Ext.dot ((List.range 32).map fun j =>
    Poly.raw (MemoryCells.raw (job.read j i).toNat).val) powers

def mixed (job : Masks.Job) (g : Elem) : Nat → Elem :=
  row job (Whir.powers g 32)

def bindLow (u : Nat → Elem) (a : Elem) (i : Nat) : Elem :=
  mix (u (2*i)) (u (2*i+1)) a

def child (u : Nat → Elem) (b : Bool) (i : Nat) := u (2*i+b.toNat)

theorem mixed_at (job : Masks.Job) (g : Elem) (bs : List Bool) :
    mixed job g (address bs) = DenseMixing.mix job g bs := rfl

theorem bound (bs : List Bool) : address bs < 2^bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_succ _
  | cons b bs ih =>
    rw [address,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem lanes (i : Fin (2^22)) (b : Bool) :
    let k := 4*i.val + 2*b.toNat
    k+1 < 2^24 ∧ 2*(2*i.val + b.toNat) = k := by
  intro k
  have hi := i.isLt
  dsimp only [k]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

/-- This is the physical evidence behind the total reader. Both lookups
succeed and embedding the stored Montgomery word requires no reduction. -/
theorem physical {job : Masks.Job} {ws tops : Words}
    (ok : job.check ws tops 6 = true) (j : Fin 32) (i : Fin (2^24)) :
    ∃ col stripe, job.cols[j.val]? = some col ∧ col[i.val/4096]? = some stripe ∧
      job.read j.val i.val = stripe.get (i.val%4096) ∧
      (job.read j.val i.val).toNat < 2013265921 ∧
      (MemoryCells.raw (job.read j.val i.val).toNat).val = (job.read j.val i.val).toNat := by
  obtain ⟨c,t,hc,ht,read,lt⟩ := Masks.source ok ⟨j.val,j.isLt⟩ ⟨i.val,i.isLt⟩
  exact ⟨c,t,hc,ht,read,lt,Nat.mod_eq_of_lt lt⟩

theorem folded_at (jobs : Masks.Jobs) (g a : Elem) (bs : List Bool) :
    bindLow (mixed (jobs 6) g) a (address bs) = DenseHolds.column jobs g a bs := by
  change mix (mixed (jobs 6) g (address (false::bs)))
    (mixed (jobs 6) g (address (true::bs))) a = _
  rw [mixed_at,mixed_at]
  rfl

/-- Materialize T after alpha. The n remaining suffix coordinates
exclude the endpoint selector, hence there are 2^(n+1) entries. -/
def table (job : Masks.Job) (g a : Elem) (n : Nat) : Array Elem :=
  let f := bindLow (mixed job g) a
  Array.ofFn fun i : Fin (2^(n+1)) => f i.val

def fetch (xs : Array Elem) (i : Nat) := xs[i]?.getD Ext.zero

theorem table_at (job : Masks.Job) (g a : Elem) {n i : Nat} (lt : i < 2^(n+1)) :
    fetch (table job g a n) i = bindLow (mixed job g) a i := by
  dsimp only [fetch,table]
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact lt),
    Array.getElem_ofFn,Option.getD_some]

theorem table_column (jobs : Masks.Jobs) (g a : Elem) {n : Nat}
    (bs : List Bool) (len : bs.length = n+1) :
    fetch (table (jobs 6) g a n) (address bs) = DenseHolds.column jobs g a bs := by
  rw [table_at _ _ _ (by rw [← len]; exact bound bs),folded_at]

theorem table_pair (job : Masks.Job) (g a : Elem) (i : Fin (2^22)) (b : Bool) :
    let k := 4*i.val + 2*b.toNat
    child (fetch (table job g a 22)) b i.val =
      mix (mixed job g k) (mixed job g (k+1)) a := by
  intro k
  obtain ⟨small,eq⟩ := lanes i b
  have lt : 2*i.val+b.toNat < 2^(22+1) := by omega
  rw [child,table_at _ _ _ lt,bindLow,eq]

/-! A simultaneous MLE and coefficient transform. Recursion splits
by the low bit. At each merge, a pair of child coefficients l,r
contributes l at the even exponent and r-l at the odd exponent. -/

def weave (l r : List Elem) : List Elem :=
  (l.zip r).flatMap fun p => [p.1,Ext.sub p.2 p.1]

def sweep : List Elem → (Nat → Elem) → Elem × List Elem
  | [],u => let c := u 0; (c,[c])
  | z::zs,u =>
    let l := sweep zs (child u false)
    let r := sweep zs (child u true)
    (mix l.1 r.1 z,weave l.2 r.2)

theorem weave_coeff (t : Col) (xs : List (List Bool)) :
    weave (xs.map (coeff (side t false))) (xs.map (coeff (side t true))) =
      (xs.flatMap fun bs => [false::bs,true::bs]).map (coeff t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change coeff (side t false) x :: Ext.sub (coeff (side t true) x) (coeff (side t false) x) ::
      weave (xs.map (coeff (side t false))) (xs.map (coeff (side t true))) = _
    rw [ih]
    rfl

theorem weave_vector (t : Col) (n : Nat) :
    weave (vector (side t false) n) (vector (side t true) n) = vector t (n+1) :=
  weave_coeff t (DenseMobius.order n)

def Represents (u : Nat → Elem) (t : Col) (n : Nat) : Prop :=
  ∀ bs : List Bool, bs.length = n → u (address bs) = t bs

theorem descend {u : Nat → Elem} {t : Col} {n : Nat}
    (h : Represents u t (n+1)) (b : Bool) : Represents (child u b) (side t b) n := by
  intro bs len
  exact h (b::bs) (by rw [List.length_cons,len])

theorem sweep_exact (ps : List Elem) (u : Nat → Elem) (t : Col)
    (h : Represents u t ps.length) :
    sweep ps u = (evaluate t ps,vector t ps.length) := by
  induction ps generalizing u t with
  | nil =>
    change (u 0,[u 0]) = (t [],[t []])
    rw [show u 0 = t [] from h [] rfl]
  | cons z zs ih =>
    have hs : Represents u t (zs.length+1) := h
    rw [sweep,ih _ _ (descend hs false),ih _ _ (descend hs true)]
    dsimp only
    rw [weave_vector]
    all_goals rfl

theorem coefficient_order (ps : List Elem) (u : Nat → Elem) (t : Col)
    (h : Represents u t ps.length) :
    (sweep ps u).2.length = 2^ps.length ∧
    (sweep ps u).2 = (DenseMobius.order ps.length).map (coeff t) ∧
    (DenseMobius.order ps.length).map address = List.range (2^ps.length) := by
  rw [sweep_exact ps u t h]
  exact ⟨DenseMobius.width t _,rfl,DenseMobius.positions _⟩

/-! Horner with two accumulators. On the full post-fold polynomial
the odd part is a difference. The endpoint at one adds it back.
There is no division and no nonzero condition on any point. -/

def parity (cs : List Elem) (x : Elem) : Elem × Elem :=
  cs.foldr (fun c p => (Ext.add c (Ext.mul p.2 x),p.1)) (Ext.zero,Ext.zero)

theorem parity_step (c : Elem) (cs : List Elem) (x : Elem) :
    parity (c::cs) x = (Ext.add c (Ext.mul (parity cs x).2 x),(parity cs x).1) := rfl

theorem parity_valid (cs : List Elem) (x : Elem) : Host.good (parity cs x).1 := by
  cases cs with
  | nil => exact Ext.horner_valid [] x
  | cons c cs => exact Ext.add_valid _ _

theorem split_polynomial (t : Col) (xs : List (List Bool)) (x : Elem) :
    let p := parity ((xs.flatMap fun bs => [false::bs,true::bs]).map (coeff t)) x
    dec6 p.1 = dec6 (Ext.horner (xs.map (coeff (side t false))) x) ∧
    dec6 (Ext.add p.1 p.2) = dec6 (Ext.horner (xs.map (coeff (side t true))) x) := by
  induction xs with
  | nil =>
    change dec6 Ext.zero = dec6 Ext.zero ∧ dec6 (Ext.add Ext.zero Ext.zero) = dec6 Ext.zero
    exact ⟨rfl,by rw [model_add,Reduction.model_zero,add_zero]⟩
  | cons bs xs ih =>
    obtain ⟨even,both⟩ := ih
    rw [model_add] at both
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      parity_step,coeff,Ext.horner,List.foldr_cons,model_add,model_sub,model_mul]
    unfold Ext.horner at even both
    rw [← even,← both]
    exact ⟨rfl,by ring⟩

theorem same_words {x y : Elem} (hx : Host.good x) (hy : Host.good y)
    (eq : dec6 x = dec6 y) : Ext.toList x = Ext.toList y := by
  have raw := (DenseCubic.eq_iff hx hy).mpr eq
  rw [Ext.equal,beq_iff_eq] at raw
  exact raw

theorem horner_words (t : Col) (ht : ∀ bs, Host.good (t bs)) (x : Elem) (n : Nat) :
    Ext.toList (Ext.horner (vector t n) x) =
      Ext.toList (evaluate t (DenseParabola.squares x n)) := by
  have valid (ps : List Elem) : Host.good (evaluate t ps) := by
    cases ps with
    | nil => exact ht []
    | cons z zs => exact Ext.add_valid _ _
  apply same_words (Ext.horner_valid _ _) (valid _)
  rw [DenseMobius.eval,DenseVectors.evaluated,DenseParabola.square_list]

def limbs (p : Elem × Elem) : Words := Ext.toList p.1 ++ Ext.toList p.2

theorem limb_order (l r : Elem) :
    limbs (l,r) = [l 0,l 1,l 2,l 3,l 4,l 5,r 0,r 1,r 2,r 3,r 4,r 5] := rfl

theorem packed (l r : Elem) : DensePackets.pack [l,r] = limbs (l,r) := by
  simp only [DensePackets.pack,List.flatMap_cons,List.flatMap_nil,List.append_nil,limbs]

def powerPair (cs : List Elem) (b : Elem) : Elem × Elem :=
  let p := parity cs (Ext.mul b b)
  (p.1,Ext.add p.1 p.2)

theorem power_pair (t : Col) (ht : ∀ bs, Host.good (t bs)) (n : Nat) (b : Elem) :
    limbs (powerPair (vector t (n+1)) b) =
      pairWords t (DenseParabola.squares (Ext.mul b b) n) := by
  let x := Ext.mul b b
  let p := parity (vector t (n+1)) x
  have split : dec6 p.1 = dec6 (Ext.horner (vector (side t false) n) x) ∧
      dec6 (Ext.add p.1 p.2) = dec6 (Ext.horner (vector (side t true) n) x) :=
    split_polynomial t (DenseMobius.order n) x
  rw [pairWords,packed]
  change Ext.toList p.1 ++ Ext.toList (Ext.add p.1 p.2) =
    Ext.toList (evaluate (side t false) (DenseParabola.squares x n)) ++
    Ext.toList (evaluate (side t true) (DenseParabola.squares x n))
  rw [same_words (parity_valid _ _) (Ext.horner_valid _ _) split.1,
    same_words (Ext.add_valid _ _) (Ext.horner_valid _ _) split.2,
    horner_words (side t false) (fun bs => ht (false::bs)),
    horner_words (side t true) (fun bs => ht (true::bs))]

/-- The transform-before-fold convention of the Rust buffer. -/
theorem parity_congr (x : Elem) {cs ds : List Elem} (e : cs.map dec6 = ds.map dec6) :
    dec6 (parity cs x).1 = dec6 (parity ds x).1 ∧
    dec6 (parity cs x).2 = dec6 (parity ds x).2 := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact ⟨rfl,rfl⟩
    | cons d ds => contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨head,tail⟩ := List.cons.inj e
      obtain ⟨even,odd⟩ := ih (ds := ds) tail
      constructor
      · simp only [parity_step,model_add,model_mul,head,odd]
      · exact even

theorem buffer_congr (b : Elem) {cs ds : List Elem} (e : cs.map dec6 = ds.map dec6) :
    limbs (powerPair cs b) = limbs (powerPair ds b) := by
  obtain ⟨even,odd⟩ := parity_congr (Ext.mul b b) e
  dsimp only [limbs,powerPair]
  apply congrArg₂ (· ++ ·)
  · exact same_words (parity_valid _ _) (parity_valid _ _) even
  · apply same_words (Ext.add_valid _ _) (Ext.add_valid _ _)
    rw [model_add,model_add,even,odd]

theorem before_fold (t : Col) (a b : Elem) (n : Nat) :
    limbs (powerPair (DenseMobius.folded t (n+1) a) b) =
      pairWords (DenseParabola.fold t a) (DenseParabola.squares (Ext.mul b b) n) := by
  rw [buffer_congr b (DenseMobius.agrees t (n+1) a)]
  exact power_pair (DenseParabola.fold t a) (fun _ => Ext.add_valid _ _) n b

/-! The base opening loop pushes one entry per occurrence. Its terminal
stack check cannot introduce a row. Neither values nor weights are used
to choose the list of bases. -/

def root (q : Query) := DenseWhir.power base q.index

def bases (raw : Words) (outside : Elem) :=
  ((DenseWhir.ordered base raw).map root).reverse ++ [outside]

theorem root_index (q : Query) :
    root q = Whir.ofNat (Whir.powBase Whir.generator (4*q.index)) := rfl

theorem occurrences (raw : Words) (outside : Elem) :
    let qs := DenseWhir.ordered base raw
    (qs.map Query.input).Perm (List.range 328) ∧
    (∀ q ∈ qs, q.index = DenseWhir.query base raw q.input ∧
      q.tree = (q.index%2)*2^23 + q.index/2) ∧
    qs.Pairwise (fun a b => a.tree < b.tree ∨ (a.tree = b.tree ∧ a.input ≤ b.input)) ∧
    (bases raw outside).length = 329 := by
  intro qs
  refine ⟨DenseShuffle.slots raw,?_,DenseShuffle.sorted raw,?_⟩
  · intro q mem
    have p := DenseShuffle.indexed (xs := raw) mem
    exact ⟨p.2.1,p.2.2.1⟩
  · rw [bases,List.length_append,List.length_reverse,List.length_map,DenseShuffle.slot_count]
    all_goals rfl

def weighted (r : DenseWhir.Round) (ws : Array Elem) (q : Query) : Term :=
  ⟨DenseWhir.power r q.index,ws[q.input]?.getD Ext.zero⟩

def terms (raw : Words) (outside d : Elem) : List Term :=
  let ws := ((Whir.powers d (base.queries+2)).drop 2).toArray
  ((DenseWhir.ordered base raw).map (weighted base ws)).reverse ++ [⟨outside,d⟩]

theorem opened_entries {c : Context} {qs : List Query} {a b : Window}
    (mode : c.finalCoeffs = none) (ok : DenseWhir.opens c qs a = some b) :
    b.entries = (qs.map (weighted c.r c.weights)).reverse ++ a.entries := by
  induction qs generalizing a with
  | nil =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rfl
  | cons q qs ih =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨data,u⟩,_,step⟩ := ok
    simp only [mode,Option.bind_eq_some_iff] at step
    obtain ⟨w,found,_,eq,rest⟩ := step
    cases eq
    rw [ih rest]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      weighted,found,Option.getD_some]

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem entries_exact (h : Verified v e ref tape calls reads actions u s) :
    s.post.entries = terms s.opening.raw (DenseWhir.field s.opening.outside) s.opening.d := by
  have read := opened_entries (c := DenseBaseError.ctx s.next
    (DenseBatch.gamma s.foldSeed) s.opening) rfl h.receipt.read
  rw [h.receipt.result]
  change s.opening.last.entries = _
  rw [read]
  simp only [DenseBaseError.first,DenseShift.start,(DenseReceived.fields h).2.2.2]
  all_goals rfl

theorem entry_order (h : Verified v e ref tape calls reads actions u s) :
    s.post.entries.map Term.base = bases s.opening.raw (DenseWhir.field s.opening.outside) := by
  rw [entries_exact h]
  dsimp only [terms,bases]
  rw [List.map_append,List.map_reverse,List.map_map]
  all_goals rfl

structure Plan where
  g : Elem
  a : Elem
  suffix : List Elem
  points : List Elem

def lane (d : Seed) := DenseWhir.field (List.ofFn d)

def plan (v : View) (e tape : Words) : Plan :=
  let xs := tape.take 9454
  ⟨lane (DensePrefixFold.batch v e xs),lane (DensePrefixFold.foldKey v e xs),
    (DensePrefixOnly.recover v e xs).point.tail.tail,
    bases (DensePriorReadback.queryRaw v e xs) (lane (DensePrefixQuery.outside v e xs))⟩

theorem query_cut (v : View) (e tape : Words) :
    DensePriorReadback.queryRaw v e (tape.take 9454) = DensePriorReadback.queryRaw v e tape := by
  unfold DensePriorReadback.queryRaw
  rw [DensePrefixCuts.seed v e tape (by decide : 9452 ≤ 9454),
    DensePrefixRead.restrict_work tape _ (i := 9452) (k := 9454) (by decide)]

theorem suffix_cut (h : Verified v e ref tape calls reads actions u s) :
    (DensePrefixOnly.recover v e (tape.take 9454)).point.tail.tail = s.post.z.tail := by
  rw [DensePrefixCuts.layer v e tape (by decide : 9294 ≤ 9454),
    DensePrefixProject.reconstruct h.front,← h.batch.point,h.draw.shape,h.receipt.result]
  change s.zs.tail = s.next.z.tail
  rw [h.draw.next]
  all_goals rfl

theorem plan_exact (h : Verified v e ref tape calls reads actions u s) :
    plan v e tape = ⟨DenseBatch.gamma s.batchSeed,DenseBatch.gamma s.foldSeed,
      s.post.z.tail,s.post.entries.map Term.base⟩ := by
  dsimp only [plan]
  rw [DensePrefixCuts.previous v e tape (by decide : 9296 ≤ 9454),
    DensePrefixCuts.alpha v e tape (by decide : 9316 ≤ 9454),
    ← (DensePrefixFold.batch_at h).1,← (DensePrefixFold.folded h).2.1,
    suffix_cut h,query_cut,← (DensePriorReadback.cursor h).1,
    DensePrefixCuts.point v e tape (by decide : 9446 ≤ 9454),entry_order h,
    (DensePrefixQuery.before h).2.1]
  all_goals rfl

/-! The reference output is a list of ordered pairs. The main pair
uses ordinary coordinates. The remaining pairs use successive squares
starting with the square of the corresponding base. -/

structure Prepared where
  endpoints : Elem × Elem
  polynomial : List Elem

def prepare (job : Masks.Job) (g a : Elem) (ps : List Elem) : Prepared :=
  let u := fetch (table job g a ps.length)
  let l := sweep ps (child u false)
  let r := sweep ps (child u true)
  ⟨(l.1,r.1),weave l.2 r.2⟩

def mainPair (t : Col) (ps : List Elem) :=
  (evaluate (side t false) ps,evaluate (side t true) ps)

theorem prepare_exact (jobs : Masks.Jobs) (g a : Elem) (ps : List Elem) :
    let t := DenseHolds.column jobs g a
    prepare (jobs 6) g a ps = ⟨mainPair t ps,vector t (ps.length+1)⟩ := by
  intro t
  have h : Represents (fetch (table (jobs 6) g a ps.length)) t (ps.length+1) :=
    fun bs len => table_column jobs g a bs len
  dsimp only [prepare]
  rw [sweep_exact ps _ _ (descend h false),sweep_exact ps _ _ (descend h true)]
  dsimp only
  rw [weave_vector]
  all_goals rfl

theorem main_words (t : Col) (ps : List Elem) : limbs (mainPair t ps) = pairWords t ps :=
  (packed (evaluate (side t false) ps) (evaluate (side t true) ps)).symm

def pairs (job : Masks.Job) (p : Plan) : List (Elem × Elem) :=
  let m := prepare job p.g p.a p.suffix
  m.endpoints :: p.points.map (powerPair m.polynomial)

def produce (job : Masks.Job) (v : View) (e tape : Words) : Words :=
  (pairs job (plan v e tape)).flatMap limbs

theorem independent (job : Masks.Job) (v : View) (e : Words) {xs ys : Words}
    (same : xs.take 9454 = ys.take 9454) :
    produce job v e xs = produce job v e ys := by
  dsimp only [produce,plan]
  rw [same]

theorem extras_exact (t : Col) (ht : ∀ bs, Host.good (t bs)) (n : Nat) (es : List Term) :
    ((es.map Term.base).map (powerPair (vector t (n+1)))).flatMap limbs =
      extraWords t n es := by
  induction es with
  | nil => rfl
  | cons h es ih =>
    rw [List.map_cons,List.map_cons,List.flatMap_cons,power_pair t ht,ih,extraWords]

/-- No assumption about an execution, an endpoint or a comparison.
This holds for arbitrary jobs, challenges and post-fold records. -/
theorem file_for_fold (jobs : Masks.Jobs) (g a : Elem) (f : Fold) :
    (pairs (jobs 6) ⟨g,a,f.z.tail,f.entries.map Term.base⟩).flatMap limbs =
      evaluationFile (DenseHolds.column jobs g a) f := by
  have good : ∀ bs, Host.good (DenseHolds.column jobs g a bs) :=
    fun _ => Ext.add_valid _ _
  dsimp only [pairs]
  rw [prepare_exact]
  dsimp only
  rw [List.flatMap_cons,main_words,extras_exact _ good,evaluationFile]

theorem generated (jobs : Masks.Jobs) (h : Verified v e ref tape calls reads actions u s) :
    produce (jobs 6) v e tape = evaluationFile (DenseNextCommit.column s jobs) s.post := by
  rw [produce,plan_exact h]
  exact file_for_fold jobs _ _ _

/-! Also compute the reducer's inputs from this same short prefix.
The fresh delta uses the first six reduced words of the ordinary
digest. A query uses its original draw number for its weight. -/

def correction (v : View) (e xs : Words) : Elem :=
  let key := DensePrefixRead.work (DensePrefixQuery.querySeed v e xs) xs 9452
  let last := (Gkr.draw Blake.hashes key 31).2
  DenseNextCommit.delta (Blake.hashes.hash (List.ofFn last))

theorem correction_cut (h : Verified v e ref tape calls reads actions u s) :
    correction v e (tape.take 9454) = s.opening.d := by
  dsimp only [correction]
  rw [DensePrefixCuts.seed v e tape (by decide : 9452 ≤ 9454),
    DensePrefixRead.restrict_work tape _ (i := 9452) (k := 9454) (by decide),
    ← (DensePrefixQuery.checked h).2.2.2]
  have eq := DenseNextCommit.lane h.receipt.fresh
  rw [h.receipt.draw.reply] at eq
  exact eq

def reduce (v : View) (e tape ws : Words) : Words :=
  let xs := tape.take 9454
  let ps := (DensePrefixOnly.recover v e xs).point
  let alpha := lane (DensePrefixFold.foldKey v e xs)
  let scale := Ext.mul Ext.one (Gkr.equalityFactor (ps.headD Ext.zero) alpha)
  let os := terms (DensePriorReadback.queryRaw v e xs)
    (lane (DensePrefixQuery.outside v e xs)) (correction v e xs)
  DenseParabola.packet (DenseParabola.combine
    (DensePriorReadback.term ws (ps.tail.headD Ext.zero) scale)
    (DensePriorReadback.extras os (ws.drop 12)))

theorem scale_at (h : Verified v e ref tape calls reads actions u s) :
    s.post.z = s.zs ∧ s.post.scale =
      Ext.mul Ext.one (Gkr.equalityFactor s.z (DenseBatch.gamma s.foldSeed)) := by
  rw [h.receipt.result]
  change s.next.z = s.zs ∧ s.next.scale = _
  rw [h.draw.next]
  refine ⟨rfl,?_⟩
  change Ext.mul s.f.scale
    (Gkr.equalityFactor (s.f.z.headD Ext.zero) (DenseBatch.gamma s.foldSeed)) = _
  rw [h.batch.init.1,h.draw.shape,List.headD_cons]

theorem reduce_cut (h : Verified v e ref tape calls reads actions u s) (ws : Words) :
    reduce v e tape ws = DensePriorReadback.reduceRows s.post ws := by
  dsimp only [reduce,DensePriorReadback.reduceRows]
  rw [correction_cut h,query_cut,← (DensePriorReadback.cursor h).1,
    DensePrefixCuts.point v e tape (by decide : 9446 ≤ 9454),
    DensePrefixCuts.alpha v e tape (by decide : 9316 ≤ 9454),
    ← (DensePrefixFold.folded h).2.1,DensePrefixCuts.layer v e tape (by decide : 9294 ≤ 9454),
    DensePrefixProject.reconstruct h.front,← h.batch.point,h.draw.shape,
    (scale_at h).1,(scale_at h).2,entries_exact h,(DensePrefixQuery.before h).2.1]
  all_goals rfl

def forecast (job : Masks.Job) (v : View) (e tape : Words) :=
  reduce v e tape (produce job v e tape)

theorem forecast_independent (job : Masks.Job) (v : View) (e : Words) {xs ys : Words}
    (same : xs.take 9454 = ys.take 9454) :
    forecast job v e xs = forecast job v e ys := by
  rw [forecast,forecast,independent job v e same]
  dsimp only [reduce]
  rw [same]

theorem forecast_exact (jobs : Masks.Jobs) (h : Verified v e ref tape calls reads actions u s) :
    forecast (jobs 6) v e tape = (DenseNextCommit.candidate s jobs).coeffs := by
  rw [forecast,reduce_cut h,generated jobs h,
    DensePriorReadback.coefficients (DensePriorReadback.serialized _ _),
    DenseNextCommit.candidate_eq h]
  all_goals rfl

/-! Serialization and consumer contract. Inputs longer than the cut
can be the independently generated base file or a complete tape. -/

def emit (job : Masks.Job) (v : View) (e tape : Words) :=
  bytesOf (produce job v e tape)

theorem byte_size (xs : Words) : (bytesOf xs).length = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    all_goals rfl

variable {x : ActionReadback.Data}

theorem dimensions (jobs : Masks.Jobs) (h : Received x u s) :
    let p := plan (App.parse x.owner) x.challenges x.proof
    p.suffix.length = 22 ∧ p.points.length = 329 ∧
      (pairs (jobs 6) p).length = 330 ∧
      (prepare (jobs 6) p.g p.a p.suffix).polynomial.length = 2^23 := by
  intro p
  have dims : p.suffix.length = 22 ∧ p.points.length = 329 := by
    unfold p
    rw [plan_exact h]
    dsimp only
    rw [List.length_map]
    exact ⟨(DensePriorReadback.row_count h).2,(DensePriorReadback.row_count h).1⟩
  refine ⟨dims.1,dims.2,?_,?_⟩
  · dsimp only [pairs]
    rw [List.length_cons,List.length_map,dims.2]
  · rw [prepare_exact]
    dsimp only
    rw [DenseMobius.width,dims.1]

theorem contract (jobs : Masks.Jobs) (h : Received x u s) {saved : Words}
    (cut : saved.take 9454 = x.proof.take 9454) :
    let v := App.parse x.owner
    let ws := produce (jobs 6) v x.challenges saved
    let bs := emit (jobs 6) v x.challenges saved
    ws = evaluationFile (DenseNextCommit.column s jobs) s.post ∧
    DensePriorReadback.Provenance jobs x ws ∧ ws.length = 3960 ∧
    bs.length = 15840 ∧ wordsOf bs = some ws ∧
    DensePriorReadback.predict x ws = some (forecast (jobs 6) v x.challenges saved) ∧
    DensePriorReadback.compareSix x ws =
      some (decide (DensePriorReadback.actionBody x = (DenseNextCommit.candidate s jobs).coeffs)) := by
  intro view ws bs
  have eq : ws = evaluationFile (DenseNextCommit.column s jobs) s.post :=
    (independent _ _ _ cut).trans (generated jobs h)
  have cert : DensePriorReadback.Provenance jobs x ws := by
    rw [eq]
    exact (DensePriorReadback.export_contract h jobs).1
  obtain ⟨length,pred⟩ := DensePriorReadback.predicted h cert
  refine ⟨eq,cert,length,?_,NC4.Sparse.words_bytes ws,?_,DensePriorReadback.candidate_test h cert⟩
  · change (bytesOf ws).length = _
    rw [byte_size,length]
  · rw [forecast_independent _ _ _ cut,forecast_exact jobs h]
    exact pred

/-! Remove the earlier archive's two evaluation premises as well.
Use a separate endpoint pass before alpha and the polynomial at the
outside point itself. The small test is on earlier records only. -/

open DensePriorReadback (Archive Four receipt Origin query)
open DenseDispatch (concrete)
open DenseFifthDelivery (baseView)

def atPoint : List Elem → (Nat → Elem) → Elem
  | [],u => u 0
  | z::zs,u => mix (atPoint zs (child u false)) (atPoint zs (child u true)) z

theorem at_point (ps : List Elem) (u : Nat → Elem) (t : Col)
    (h : Represents u t ps.length) : atPoint ps u = evaluate t ps := by
  induction ps generalizing u t with
  | nil => exact h [] rfl
  | cons z zs ih =>
    have hs : Represents u t (zs.length+1) := h
    rw [atPoint,ih _ _ (descend hs false),ih _ _ (descend hs true)]
    all_goals rfl

def priorPair (job : Masks.Job) (r : DenseSignal.Result) :=
  let u := mixed job (lane r.d)
  let ps := r.l.point.tail
  limbs (atPoint ps (child u false),atPoint ps (child u true))

theorem prior_pair (jobs : Masks.Jobs) (r : DenseSignal.Result) :
    priorPair (jobs 6) r = pairWords (DenseSavedCall.mix jobs r) r.l.point.tail := by
  have h : Represents (mixed (jobs 6) (lane r.d)) (DenseSavedCall.mix jobs r)
      (r.l.point.tail.length+1) := fun bs _ => mixed_at (jobs 6) (lane r.d) bs
  dsimp only [priorPair]
  rw [at_point _ _ _ (descend h false),at_point _ _ _ (descend h true)]
  exact main_words (DenseSavedCall.mix jobs r) r.l.point.tail

/-- The earlier sample needs coefficients only. -/
def transform : Nat → (Nat → Elem) → List Elem
  | 0,u => [u 0]
  | n+1,u => weave (transform n (child u false)) (transform n (child u true))

theorem transform_exact (n : Nat) (u : Nat → Elem) (t : Col)
    (h : Represents u t n) : transform n u = vector t n := by
  induction n generalizing u t with
  | zero =>
    change [u 0] = [t []]
    rw [show u 0 = t [] from h [] rfl]
  | succ n ih =>
    rw [transform,ih _ _ (descend h false),ih _ _ (descend h true),weave_vector]

def priorSample (job : Masks.Job) (r : DenseSignal.Result) :=
  let u := bindLow (mixed job (lane r.d)) (lane r.s)
  Ext.toList (Ext.horner (transform 23 u) (lane r.b))

theorem prior_sample (jobs : Masks.Jobs) (r : DenseSignal.Result) :
    priorSample (jobs 6) r = Ext.toList (DenseOutside.value (DenseSavedCall.mix jobs r)
      (DenseBatch.gamma r.s) r.b) := by
  have h : Represents (bindLow (mixed (jobs 6) (lane r.d)) (lane r.s))
      (DenseParabola.fold (DenseSavedCall.mix jobs r) (lane r.s)) 23 :=
    fun bs _ => folded_at jobs (lane r.d) (lane r.s) bs
  dsimp only [priorSample]
  rw [transform_exact 23 _ _ h,DenseOutside.value]
  apply same_words (Ext.horner_valid _ _) (Ext.horner_valid _ _)
  exact (DenseMobius.eq_horner (lane r.b) _ _
    (DenseMobius.agrees (DenseSavedCall.mix jobs r) 23 (lane r.s))).symm

def checkEarlier (job : Masks.Job) (g : Archive) (d : Four) (v : View) (e : Words) : Bool :=
  let r := receipt g d v e
  decide (r.l.point.length = 24 ∧ g.foldInput.length = 36 ∧
    g.foldInput.take 12 = priorPair job r ∧ g.value = priorSample job r)

/-- The remaining producer boundary for the archived route. It contains
no evaluation pair, outside scalar or message-six claim. -/
structure Source (jobs : Masks.Jobs) (g : Archive) (d : Four) (v : View) (e : Words) : Prop where
  script : g.gkr =
    (DenseGkrPosted.complete (jobs 6) (baseView jobs v) e
      (DenseGkrPosted.result concrete
        (DenseGkrPosted.generated (jobs 6) (baseView jobs v) e concrete))).sent
  foldedCap : let r := receipt g d v e
    g.cap = DenseQueryCall.cap (DenseSavedCall.mix jobs r) r.s concrete
  leaves : g.full = (query d).order.map (DenseSupply.branch (DenseAffineBase.leaves jobs))

variable {jobs : Masks.Jobs} {g : Archive} {d : Four}

theorem origin (src : Source jobs g d v e)
    (checked : checkEarlier (jobs 6) g d v e = true) : Origin jobs g d v e := by
  simp only [checkEarlier,decide_eq_true_eq] at checked
  obtain ⟨_,_,pair,value⟩ := checked
  rw [prior_pair] at pair
  rw [prior_sample] at value
  refine ⟨src.script,?_,src.foldedCap,value,src.leaves⟩
  let r := receipt g d v e
  have recovered := DensePriorReadback.pair_read (DenseSavedCall.mix jobs r)
    r.l.point.tail (g.foldInput.drop 12)
  have eq : pairWords (DenseSavedCall.mix jobs r) r.l.point.tail ++ g.foldInput.drop 12 =
      g.foldInput := by
    rw [← pair,List.take_append_drop]
  rw [eq] at recovered
  exact recovered

/-! Guarded word-level export for a decoded slot-6 job. The guards
check the cap witness, slot and input sizes. They do not authenticate
the producer or claim a successful component replay. -/

def export? (job : Masks.Job) (owner caps e saved : Words) :
    Option (ActionReadback.Bytes × Words) := do
  let v := App.parse owner
  guard (Witness.check owner caps && job.check caps v.tops 6)
  guard ((saved.take 9454).length == 9454)
  let p := plan v e saved
  guard (p.suffix.length == 22 && p.points.length == 329)
  let ws := (pairs job p).flatMap limbs
  return (bytesOf ws,reduce v e saved ws)

theorem exported (jobs : Masks.Jobs) (h : Received x u s) {saved caps : Words}
    (cap : Witness.check x.owner caps = true)
    (shape : (jobs 6).check caps (App.parse x.owner).tops 6 = true)
    (cut : saved.take 9454 = x.proof.take 9454) :
    export? (jobs 6) x.owner caps x.challenges saved =
      some (bytesOf (evaluationFile (DenseNextCommit.column s jobs) s.post),
        (DenseNextCommit.candidate s jobs).coeffs) := by
  have len : (saved.take 9454).length = 9454 := by
    rw [cut,List.length_take,Nat.min_eq_left (DensePrefixQuery.checked h).1]
  have eq : plan (App.parse x.owner) x.challenges saved =
      plan (App.parse x.owner) x.challenges x.proof := by
    dsimp only [plan]
    rw [cut]
  obtain ⟨size,count,_,_⟩ := dimensions jobs h
  rw [← eq] at size count
  have out := (independent (jobs 6) (App.parse x.owner) x.challenges cut).trans (generated jobs h)
  have result := (forecast_independent (jobs 6) (App.parse x.owner) x.challenges cut).trans
    (forecast_exact jobs h)
  simp only [export?,cap,shape,len,size,count,beq_self_eq_true,Bool.and_self,guard,
    ↓reduceIte,Bind.bind,Option.bind_some,pure]
  rw [← out,← result]
  all_goals rfl

/-! Specialize the registered theorem. The generating file can come
from the rebuilt archive itself. The only comparison involving the
submitted prefix is the existing independent source association. -/

open DensePriorReadback (associate rebuild capture comparison predict compareSix)
open DensePhysicalPrefix (Arbiter)
open DensePhysicalStream (Audit)
open Observed (Observation)
open DenseDispatch (input key)
open DenseWinners (winner)

theorem associated_cut (test : associate x g d = some true) :
    ∃ saved, rebuild g d (App.parse x.owner) x.challenges = some saved ∧
      saved.take 9454 = x.proof.take 9454 := by
  simp only [associate,Bind.bind,pure,Option.bind_eq_some_iff] at test
  obtain ⟨saved,built,eq⟩ := test
  have ok := Option.some.inj eq
  rw [DensePriorReadback.content,decide_eq_true_eq] at ok
  exact ⟨saved,built,ok.2.2⟩

attribute [local irreducible] DensePriorReadback.rebuild DensePriorReadback.associate
attribute [local irreducible] DenseRegisteredPrior.run DenseNextCommit.run DensePhysicalPrefix.run
attribute [local irreducible] DenseWorkers.advance DenseWorkers.done DenseWorkers.inputs
attribute [local irreducible] DenseRegisteredPrior.Capture.wordsOK DenseRegisteredPrior.Capture.sourceOK
attribute [local irreducible] DenseControl.expose DensePriorReadback.predict DensePriorReadback.compareSix

variable {arb : Arbiter} {p : ActionReadback.Prepared} {bs : ActionReadback.Bytes}
variable {reader : ObservationWire.Stream} {audit : Audit}
variable {es : List ConcreteActions.Event} {os : List Observation}

theorem registered (m : Nat) (space : 192 ≤ m+10)
    (meas : DensePriorReadback.Measured arb x p bs reader audit es os)
    (loc : DensePriorReadback.locate p.jobs = some d)
    (src : Source jobs g d (App.parse x.owner) x.challenges)
    (earlier : checkEarlier (jobs 6) g d (App.parse x.owner) x.challenges = true)
    (test : associate x g d = some true) :
    let v := App.parse x.owner
    let pol := DensePriorReadback.comparison arb p.jobs
    let a := capture x bs
    a.sourceOK jobs pol v = true ∧
    ∃ saved s j k r ks f ops w dig msg,
      rebuild g d v x.challenges = some saved ∧
      DenseRegisteredPrior.Checked a p.fold s p.jobs os audit.worker ∧
      DensePriorReadback.BoundReview arb m jobs x bs p.fold s p.jobs os j k r ks f ops w dig msg ∧
      d.query = j ∧
      DensePhysicalStream.commands p.jobs 4 j os = ops.map DenseDispatch.forget ∧
      let ws := produce (jobs 6) v x.challenges saved
      ws = evaluationFile (DenseNextCommit.column s jobs) s.post ∧
      forecast (jobs 6) v x.challenges saved = msg.coeffs ∧
      predict x ws = some msg.coeffs ∧
      compareSix x ws = some (a.wordsOK arb m jobs pol v) ∧
      (compareSix x ws = some true ↔ DenseRegisteredPrior.actionAt x.actions = msg.action) ∧
      (compareSix x ws = some false →
        DensePriorReadback.actionBody x ≠ msg.coeffs ∧ DensePriorReadback.tapeBody x ≠ msg.coeffs) ∧
      (audit.agreed = true →
        DenseRegisteredPrior.compareSchedule pol p.jobs os = true ∧
        (DenseNextCommit.run m jobs pol v x.challenges concrete).log =
          (DenseRegisteredPrior.run arb m jobs v x.challenges concrete).log ∧
        (compareSix x ws = some true →
          let z := DensePhysicalPrefix.run arb m 31 jobs v x.challenges concrete
          let t := DenseFifthDelivery.clock (DenseRegisteredPrior.rows jobs v x.challenges r ks) ops
          msg.work = input k ∧
          (∃ rest, x.proof.drop (DensePriorReadback.offset x) = msg.coeffs ++ k.key.lo :: k.key.hi :: rest) ∧
          DenseRegisteredPrior.run arb m jobs v x.challenges concrete =
            ⟨DenseFifthDelivery.launched z.value (t+2) (input k),z.log⟩ ∧
          key msg.work (winner k) = DenseLinks.rootInput
            (DenseRegisteredPrior.nextSeed s) k.key.lo k.key.hi ∧
          k.digest = List.ofFn (Statement.workSeed msg.work.seed k.key.lo k.key.hi))) := by
  intro view pol cap
  obtain ⟨saved,built,cut⟩ := associated_cut test
  obtain ⟨source,session,j,k,r,ks,f,ops,w,dig,msg,c,rev,job,cmd,tests,sched⟩ :=
    DensePriorReadback.registered m space meas loc (origin src earlier) test
  have read : Received x p.fold session := c.verified
  let ws := produce (jobs 6) view x.challenges saved
  obtain ⟨file,cert,_,_,_,made,_⟩ := contract jobs read cut
  obtain ⟨pred,result,frame,miss⟩ := tests ws cert
  refine ⟨source,saved,session,j,k,r,ks,f,ops,w,dig,msg,built,c,rev,job,cmd,
    file,Option.some.inj (made.symm.trans pred),pred,result,frame,miss,?_⟩
  intro agreed
  obtain ⟨calendar,log,launch⟩ := sched agreed
  exact ⟨calendar,log,launch ws cert⟩

/-! Contiguous array implementation of the main pair. The same kernel
can also be run on any power suffix as a transform-free cross-check.
Bind the highest coordinate first while retaining a low block of width
m. Split into equal halves and overwrite only the lower half. -/

def halve (m : Nat) (xs : Array Elem) (z : Elem) : Array Elem :=
  Array.ofFn fun i : Fin m => mix (fetch xs i.val) (fetch xs (i.val+m)) z

def highFirst : List Elem → Nat → Array Elem → Array Elem
  | [],_,xs => xs
  | z::zs,m,xs => halve m (highFirst zs (2*m) xs) z

theorem halve_at (xs : Array Elem) (z : Elem) {i m : Nat} (hi : i < m) :
    fetch (halve m xs z) i = mix (fetch xs i) (fetch xs (i+m)) z := by
  rw [fetch,halve,Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
    Array.getElem_ofFn,Option.getD_some]

theorem high_at (ps : List Elem) (xs : Array Elem) {i m : Nat} (hi : i < m) :
    fetch (highFirst ps m xs) i =
      evaluate (fun bs => fetch xs (i + m*address bs)) ps := by
  induction ps generalizing i m with
  | nil => simp only [highFirst,evaluate,address,Nat.mul_zero,Nat.add_zero]
  | cons z zs ih =>
    have lo (bs : List Bool) :
        i + m*address (false::bs) = i + (2*m)*address bs := by
      rw [address,Bool.toNat_false]
      ring
    have up (bs : List Bool) :
        i + m*address (true::bs) = i+m + (2*m)*address bs := by
      rw [address,Bool.toNat_true]
      ring
    rw [highFirst,halve_at _ _ hi,ih (i := i) (m := 2*m) (by omega),
      ih (i := i+m) (m := 2*m) (by omega),evaluate]
    simp only [lo,up]

theorem direct_side (jobs : Masks.Jobs) (g a : Elem) (ps : List Elem) (b : Bool) :
    fetch (highFirst ps 2 (table (jobs 6) g a ps.length)) b.toNat =
      evaluate (side (DenseHolds.column jobs g a) b) ps := by
  let u := fetch (table (jobs 6) g a ps.length)
  have h : Represents u (DenseHolds.column jobs g a) (ps.length+1) :=
    fun bs len => table_column jobs g a bs len
  rw [high_at ps _ (show b.toNat < 2 by cases b <;> decide)]
  have k : Represents (child u b) (fun bs => u (b.toNat+2*address bs)) ps.length := by
    intro bs _
    rw [child,Nat.add_comm]
  exact (at_point ps _ _ k).symm.trans (at_point ps _ _ (descend h b))

def direct (xs : Array Elem) (ps : List Elem) :=
  let last := highFirst ps 2 xs
  limbs (fetch last 0,fetch last 1)

theorem direct_pair (jobs : Masks.Jobs) (g a : Elem) (ps : List Elem) :
    direct (table (jobs 6) g a ps.length) ps =
      pairWords (DenseHolds.column jobs g a) ps := by
  let last := highFirst ps 2 (table (jobs 6) g a ps.length)
  have lo : fetch last 0 = evaluate (side (DenseHolds.column jobs g a) false) ps :=
    direct_side jobs g a ps false
  have hi : fetch last 1 = evaluate (side (DenseHolds.column jobs g a) true) ps :=
    direct_side jobs g a ps true
  change limbs (fetch last 0,fetch last 1) = _
  rw [lo,hi]
  exact main_words (DenseHolds.column jobs g a) ps

/-! Equivalent export from the full transient post-fold coefficient
buffer in ascending exponent order. In particular, the vector argument
does not come from the observed outside value. -/

def takeCoefficient (a c : Elem) (p : Option Elem × List Elem) : Option Elem × List Elem :=
  match p.1 with
  | none => (some c,p.2)
  | some d => (none,Ext.add c (Ext.mul d a) :: p.2)

def adjacent (a : Elem) (cs : List Elem) :=
  (cs.foldr (takeCoefficient a) (none,[])).2

theorem adjacent_order (t : Col) (a : Elem) (xs : List (List Bool)) :
    ((xs.flatMap fun bs => [false::bs,true::bs]).map (coeff t)).foldr
        (takeCoefficient a) (none,[]) =
      (none,xs.map (DenseMobius.foldCoeff t a)) := by
  induction xs with
  | nil => rfl
  | cons bs xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.foldr_cons,ih]
    all_goals rfl

def hostBuffer (job : Masks.Job) (g a : Elem) (n : Nat) :=
  adjacent a (transform (n+1) (mixed job g))

theorem host_buffer (job : Masks.Job) (g a : Elem) (n : Nat) :
    hostBuffer job g a n = DenseMobius.folded (DenseMixing.mix job g) n a := by
  have h : Represents (mixed job g) (DenseMixing.mix job g) (n+1) :=
    fun bs _ => mixed_at job g bs
  rw [hostBuffer,transform_exact _ _ _ h,adjacent]
  exact congrArg Prod.snd (adjacent_order (DenseMixing.mix job g) a (DenseMobius.order n))

def transformFirst (job : Masks.Job) (p : Plan) : Words :=
  let cs := hostBuffer job p.g p.a (p.suffix.length+1)
  let main := direct (table job p.g p.a p.suffix.length) p.suffix
  main ++ (p.points.map (powerPair cs)).flatMap limbs

theorem transform_first (jobs : Masks.Jobs) (p : Plan) :
    transformFirst (jobs 6) p = (pairs (jobs 6) p).flatMap limbs := by
  dsimp only [transformFirst,pairs]
  rw [host_buffer,direct_pair,List.flatMap_cons,prepare_exact]
  dsimp only
  rw [main_words]
  apply congrArg (fun xs => pairWords (DenseHolds.column jobs p.g p.a) p.suffix ++ xs)
  have transfer (bs : List Elem) :
      (bs.map (powerPair (DenseMobius.folded (DenseMixing.mix (jobs 6) p.g)
        (p.suffix.length+1) p.a))).flatMap limbs =
      (bs.map (powerPair (vector (DenseHolds.column jobs p.g p.a)
        (p.suffix.length+1)))).flatMap limbs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons,List.map_cons,List.flatMap_cons,List.flatMap_cons,ih,
        buffer_congr b (DenseMobius.agrees _ _ _)]
      all_goals rfl
  exact transfer p.points

theorem host_file (jobs : Masks.Jobs) (h : Verified v e ref tape calls reads actions u s) :
    transformFirst (jobs 6) (plan v e tape) =
      evaluationFile (DenseNextCommit.column s jobs) s.post :=
  (transform_first jobs (plan v e tape)).trans (generated jobs h)

/-!
Producer notes for feb1dfec73e2fa687c58b6de12470e83f9550257

In prover/src/gkr/prover/dimension_reduction/app_reduction, use
causal.rs::rebuild's slot-6 validation on the registered owner, caps,
challenges and FF09_COLUMN_OUTPUT/255.le32. Check the 149-word header,
including the slot cap and all eight owner tops. Use the existing
columns(&words[149..], 1 << 24, 32) from app_reduction.rs. Each column
has an index and 4096 blocks. A tag of 0xffffffff precedes 4096 raw
nonconstant limbs. Any other tag is the repeated raw limb. Require
reduced limbs and EOF. Use raw(v), including for the six consecutive
limbs of every exported field element. Never apply a second Montgomery
conversion to these limbs.

Obtain g, alpha, point and the outside point by replay of the earlier
prefix or cross-check their side files against that replay. In order
they are gamma.le32 (one E), fold-output.le32 (first E only),
fold-point.le32 (24 E), and outside-point.le32 (one E). If the last
file is absent, use lane (DensePrefixQuery.outside v e xs) with xs the
first 9454 words of base.le32. The six words at 9446 hold the value.
Verify the 328 query-order.le32 triples against the prefix draw and
first_fold/query.rs::ordered, including input ordinals. The query
weight for a triple with draw number j is delta^(j+2).

Use rows = mixed(&cols, g) in causal/standard/first_fold.rs and poly =
coefficients(&rows, alpha, worker) in first_fold/outside.rs. Reuse
these helpers on retained inputs without entering a nonce search.
Neither folded.le32 nor fold-output.le32 contains poly. The following
is a host extraction recipe in the scope of outside.rs. The array pass
matches direct_pair. The rest implements parity in pairs of steps.
The query square is a base-field scalar, so scale is sufficient.
The outside square needs a full extension multiplication.

For a reproducible host test append the following block to
prover/src/gkr/prover/dimension_reduction/app_reduction/causal/standard/first_fold/outside.rs
in a disposable checkout. Set FF09_PAIRS_INPUT to a directory holding
only 255.le32, caps.le32 (the 3085-word all-caps input), owner.le32,
gamma.le32, fold-output.le32, fold-point.le32, outside-point.le32 and
query-order.le32. Set FF09_CAUSAL_DIR to a new absolute path. Use the
same pinned offline build environment as the original causal test.

```sh
cargo test --locked --offline -p prover --lib gkr::prover::dimension_reduction::app_reduction::causal::standard::first_fold::outside::export_prior_pairs -- --exact --ignored --nocapture --test-threads=1
```

```rust
fn export_eval_pairs(rows: &[E], poly: &[E], alpha: E,
                     point: &[E], outside: E, order: &[u32]) {
    assert_eq!(rows.len(), 1 << 24);
    assert_eq!(poly.len(), 1 << 23);
    assert_eq!(point.len(), 24);
    assert_eq!(order.len(), 328 * 3);
    let mut t: Vec<E> = rows.chunks_exact(2)
        .map(|ab| line(ab[0], ab[1], alpha)).collect();
    for &z in point[2..].iter().rev() {
        let half = t.len() / 2;
        let (lo, hi) = t.split_at_mut(half);
        for (a, &b) in lo.iter_mut().zip(hi.iter()) {
            *a = line(*a, b, z);
        }
        t.truncate(half);
    }
    assert_eq!(t.len(), 2);
    let mut out = Vec::with_capacity(660);
    out.extend_from_slice(&t);
    drop(t);
    for q in order.chunks_exact(3).rev() {
        let i = q[1];
        assert!(i < 1 << 24 && q[2] < 328);
        assert_eq!(q[0], ((i & 1) << 23) | (i >> 1));
        let x = F::new(440564289).pow(16 * i);
        let (mut a, mut d) = (E::ZERO, E::ZERO);
        for c in poly.chunks_exact(2).rev() {
            a = plus(c[0], scale(a, x));
            d = plus(c[1], scale(d, x));
        }
        out.extend_from_slice(&[a, plus(a, d)]);
    }
    let x = times(outside, outside);
    let (mut a, mut d) = (E::ZERO, E::ZERO);
    for c in poly.chunks_exact(2).rev() {
        a = plus(c[0], times(a, x));
        d = plus(c[1], times(d, x));
    }
    out.extend_from_slice(&[a, plus(a, d)]);
    assert_eq!(out.len(), 660);
    export("eval-pairs.le32", &out);
}

// Run using only the original producer columns and the previous fold.
#[test]
#[ignore]
fn export_prior_pairs() {
    let dir = path("FF09_CAUSAL_DIR");
    fs::create_dir(&dir).unwrap();
    let src = path("FF09_PAIRS_INPUT");
    let words = read(src.join("255.le32"));
    let caps = read(src.join("caps.le32"));
    let owner = read(src.join("owner.le32"));
    assert_eq!(caps.len(), 3085);
    assert_eq!(&caps[1496..], &owner);
    let hdr = &caps[6*136..7*136];
    let top = &owner[111..119];
    assert_eq!(&words[..13], &[0x31433946,0x50607080,0x10203040,255,0,1<<24,32,0,8,2,0,u32::MAX,0]);
    assert_eq!(words[3..11],hdr[..8]);
    assert!(words[13..141]==hdr[8..] && words[141..149]==*top);
    let cols = columns(&words[149..], 1<<24, 32);
    let fields = |n:&str, len:usize| -> Vec<E> {
        let limbs=read(src.join(n));
        assert_eq!(limbs.len(),6*len);
        limbs.chunks_exact(6).map(|v|E::from_array_of_base(std::array::from_fn(|i|raw(v[i])))).collect()
    };
    let gamma=fields("gamma.le32",1)[0];
    let alpha=fields("fold-output.le32",3)[0];
    let outside=fields("outside-point.le32",1)[0];
    let point=fields("fold-point.le32",24);
    let order=read(src.join("query-order.le32"));
    let worker=Worker::new_with_num_threads(2);
    let rows=mixed(&cols,gamma);
    println!("PASS original header, 32 physical stripes, {} mixed rows",rows.len());
    let poly=coefficients(&rows,alpha,&worker);
    println!("PASS {} low bit folds against inverse transform",poly.len());
    export_eval_pairs(&rows,&poly,alpha,&point,outside,&order);
}
```

The existing export helper flattens in field order and writes u32 LE
using create_new. Use a fresh output directory. No additional captured
values are needed with the genuine masked data and public inputs.
The compact transfer is 660 * 6 * 4 = 15840 bytes. A retained T or P
buffer alone is 2^23 * 6 * 4 = 201326592 bytes. P suffices for the main
pair after the inverse Boolean transform. Any such external buffer or
compact export still needs linkage to this job and these challenges.
The Lean proofs concern the specified pure operations. They do not
certify Rust execution, machine provenance or a successful file run.
-/

#print axioms mixed_at
#print axioms bound
#print axioms lanes
#print axioms physical
#print axioms folded_at
#print axioms table_at
#print axioms table_column
#print axioms table_pair
#print axioms weave_coeff
#print axioms weave_vector
#print axioms descend
#print axioms sweep_exact
#print axioms coefficient_order
#print axioms parity_step
#print axioms parity_valid
#print axioms split_polynomial
#print axioms same_words
#print axioms horner_words
#print axioms limb_order
#print axioms packed
#print axioms power_pair
#print axioms parity_congr
#print axioms buffer_congr
#print axioms before_fold
#print axioms root_index
#print axioms occurrences
#print axioms opened_entries
#print axioms entries_exact
#print axioms entry_order
#print axioms query_cut
#print axioms suffix_cut
#print axioms plan_exact
#print axioms prepare_exact
#print axioms main_words
#print axioms independent
#print axioms extras_exact
#print axioms file_for_fold
#print axioms generated
#print axioms correction_cut
#print axioms scale_at
#print axioms reduce_cut
#print axioms forecast_independent
#print axioms forecast_exact
#print axioms byte_size
#print axioms dimensions
#print axioms contract
#print axioms at_point
#print axioms prior_pair
#print axioms transform_exact
#print axioms prior_sample
#print axioms origin
#print axioms exported
#print axioms associated_cut
#print axioms registered
#print axioms halve_at
#print axioms high_at
#print axioms direct_side
#print axioms direct_pair
#print axioms adjacent_order
#print axioms host_buffer
#print axioms transform_first
#print axioms host_file

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEvalPairs
