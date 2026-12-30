import NativeWorkAppDenseEvalPairs
import NativeWorkAppDensePriorReadback
import NativeWorkAppDenseSerialFFT
import NativeWorkAppDenseAffineBase
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseBranches
import NativeWorkAppDenseSupply
import NativeWorkAppDenseDepot
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseQueryCall
import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseBaseComplete
import NativeWorkAppDenseRetrieval
import NativeWorkAppDenseCanopy
import NativeWorkAppDenseShuffle
import NativeWorkAppDenseSteps
import NativeWorkAppDenseChildren
import NativeWorkAppDenseOrigin
import NativeWorkAppDensePassage
import NativeWorkAppDenseCascade
import NativeWorkAppDenseLookup
import NativeWorkAppDenseAbscissa
import NativeWorkAppDenseStripes
import NativeWorkWhirLists
import NativeWorkAppDenseGenConnect
import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseArrival
import NativeWorkAppDenseWinners
import NativeWorkAppDensePhysicalStream
import NativeWorkEventWire
import NativeWorkSchedule
import NativeWorkAppMasks
import NativeWorkAppWitness

/-!
FF09 • independent slot-6 producer for the 6342795 pin.

The payload, caps, GKR coefficients, sampled values, query addresses
and paths are outputs. Read back four reports or recompute the three
serial winners and project only the fifth job's nonce. The registered
comparison and the separate physical schedule check remain with the
integrated readers. This module is a functional model, with no new
worker execution, policy, trial, price or admission rule.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.BaseFFT

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (cast_limb)
open DenseInterleave (value)
open DenseGather (Columns leafAt)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Whir.powBase Whir.generator
attribute [local irreducible] DenseSerialFFT.columns DenseOffsets.domain DenseOffsets.offset

/-! The samples stay in Montgomery representation. Twiddles are
ordinary residues. At each depth the two child grids coincide after
squaring, so compute each child array once. -/

def get (xs : Array Nat) (i : Nat) := xs[i]?.getD 0

def line (l r x : Nat) : Nat :=
  ((1 + prime - x%prime)*l + x*r) % prime

def tab (n : Nat) (f : Nat → Nat) := Array.ofFn fun i : Fin n => f i.val

theorem tab_get {n i : Nat} (f : Nat → Nat) (h : i < n) :
    get (tab n f) i = f i := by
  rw [get,tab,Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact h),
    Array.getElem_ofFn,Option.getD_some]

theorem line_value (l r x : Nat) :
    Native.fromRaw (line l r x) =
      (1-(x:F))*Native.fromRaw l + (x:F)*Native.fromRaw r := by
  have hb : x%prime ≤ 1+prime := by
    have := Nat.mod_lt x (show 0 < prime by decide)
    omega
  unfold Native.fromRaw
  rw [line,cast_limb,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,
    Nat.cast_add,Nat.cast_one,cast_limb,show (prime : F) = 0 from ZMod.natCast_self _]
  ring

theorem stored (x : Nat) :
    Ext.limb x = Ext.limb (Native.raw (Native.fromRaw x)) := by
  rw [Native.raw,Native.fromRaw,inv_mul_cancel_right₀ Native.radix_ne_zero,ZMod.val_natCast]
  change Ext.limb x = Ext.limb (x%prime)
  rw [Ext.limb,Ext.limb,Nat.mod_mod]

inductive Grid where
  | bottom
  | stage (n : Nat) (xs : Array Nat) (rest : Grid)

def square (xs : Array Nat) (i : Nat) := (get xs i * get xs i) % prime

def grid : Nat → (Nat → Nat) → Grid
  | 0,_ => .bottom
  | n+1,z =>
    let xs := tab (2^(n+1)) z
    .stage n xs (grid n (square xs))

def part (u : Nat → Nat) (b i : Nat) := u (2*i+b)

def combine (n : Nat) (xs l r : Array Nat) (i : Nat) :=
  line (get l (i%2^n)) (get r (i%2^n)) (get xs i)

def run : Grid → (Nat → Nat) → Array Nat
  | .bottom,u => #[u 0]
  | .stage n xs rest,u =>
    let l := run rest (part u 0)
    let r := run rest (part u 1)
    tab (2^(n+1)) (combine n xs l r)

noncomputable def decode (u : Nat → Nat) : DenseStride.Buffer := fun i => Native.fromRaw (u i)

def Points (n : Nat) (z : Nat → Nat) (d w : F) : Prop :=
  ∀ i, i < 2^n → (z i : F) = d*w^i

theorem squared {n : Nat} {z : Nat → Nat} {d w : F} (pts : Points (n+1) z d w) :
    Points n (square (tab (2^(n+1)) z)) (d*d) (w*w) := by
  intro i lt
  have hi : i < 2^(n+1) := by rw [Nat.pow_succ]; omega
  rw [square,tab_get _ hi,cast_limb,Nat.cast_mul,pts i hi,mul_pow]
  ring

theorem wrapped {n : Nat} {w : F} (root : DenseButterfly.Root (n+1) w) (d : F) (i : Nat) :
    (d*d)*(w*w)^(i%2^n) = (d*w^i)*(d*w^i) := by
  have period : (w*w)^(2^n) = 1 := by
    rw [mul_pow,root n rfl,neg_one_mul,neg_neg]
  have eq : (w*w)^i = (w*w)^(i%2^n) := by
    calc
      _ = (w*w)^(i%2^n+2^n*(i/2^n)) := congrArg (fun k : Nat => (w*w)^k)
        (Nat.mod_add_div i (2^n)).symm
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  rw [← eq,mul_pow]
  ring

theorem run_exact (n : Nat) (u z : Nat → Nat) (d w : F)
    (pts : Points n z d w) (root : DenseButterfly.Root n w) (i : Nat) (lt : i < 2^n) :
    Native.fromRaw (get (run (grid n z) u) i) = value n (decode u) (d*w^i) := by
  induction n generalizing u z d w i with
  | zero =>
    have zero : i = 0 := by rw [pow_zero] at lt; omega
    subst i
    rw [DenseInterleave.exact_value,DenseReference.coordinates,DenseReference.evaluate]
    all_goals rfl
  | succ n ih =>
    have small : i%2^n < 2^n := Nat.mod_lt _ (by positivity)
    have l := ih (part u 0) _ _ _ (squared pts) (DenseButterfly.next root) _ small
    have r := ih (part u 1) _ _ _ (squared pts) (DenseButterfly.next root) _ small
    rw [wrapped root] at l r
    simp only [grid,run]
    rw [tab_get _ lt,combine,tab_get _ lt,line_value,l,r,pts _ lt,DenseInterleave.halve]
    all_goals rfl

/-- The fallback extends the model to arbitrary coset indices. Only
the two registered cosets and 32 columns are needed by the tree. -/
def offsetPower : Nat → Nat
  | 0 => 1
  | a+1 => (offsetPower a * (Whir.generator*Whir.generator)) % prime

def points (a i : Nat) :=
  (offsetPower a * Whir.powBase Whir.generator (4*i)) % prime

theorem offset_power (a : Nat) :
    (offsetPower a : F) = (Whir.generator : F)^(2*a) := by
  induction a with
  | zero => rw [offsetPower,Nat.cast_one,Nat.mul_zero,pow_zero]
  | succ a ih =>
    rw [offsetPower,cast_limb,Nat.cast_mul,Nat.cast_mul,ih,Nat.mul_succ,pow_add,pow_two]

theorem point_grid (a : Nat) :
    Points 24 (points a) (DenseOffsets.offset a) (DenseOffsets.domain 24) := by
  intro i lt
  rw [points,cast_limb,Nat.cast_mul,offset_power,
    WhirLocal.ShiftLists.pow_value _ _ (by omega),DenseOffsets.point,DenseReference.root,
    ← pow_add,show 2*a + 4*i = 2*(2*i+a) by omega]

def source (job : Masks.Job) (j i : Nat) :=
  (MemoryCells.raw (job.read j i).toNat).val

def sample (job : Masks.Job) (a j : Nat) :=
  run (grid 24 (points a)) (source job j)

theorem sample_word (jobs : Masks.Jobs) (a j : Nat) {i : Nat} (lt : i < 2^24) :
    Ext.limb (get (sample (jobs 6) a j) i) = DenseSerialFFT.columns jobs a j i := by
  rw [DenseSerialFFT.word jobs a j lt,DenseReference.columns,stored,sample,
    run_exact _ _ _ _ _ (point_grid a) DenseOffsets.root _ lt,DenseOffsets.point]
  exact congrArg (fun x => Ext.limb (Native.raw x)) (DenseInterleave.column jobs a j i)

def coset (job : Masks.Job) (a : Nat) :=
  let mesh := grid 24 (points a)
  Array.ofFn fun j : Fin 32 => run mesh (source job j.val)

def banks (job : Masks.Job) := Array.ofFn fun a : Fin 2 => coset job a.val

def select (job : Masks.Job) (cache : Array (Array (Array Nat))) (a j : Nat) :=
  match cache[a]?.bind (fun col => col[j]?) with
  | some xs => xs
  | none => sample job a j

def columns (job : Masks.Job) : Columns :=
  let cache := banks job
  fun a j i => Ext.limb (get (select job cache a j) i)

def leaves (job : Masks.Job) : DensePaths.Leaves := leafAt (columns job)

theorem cached (job : Masks.Job) (a j : Nat) :
    select job (banks job) a j = sample job a j := by
  by_cases ha : a < 2
  · have ca : (banks job)[a]? = some (coset job a) := by
      rw [banks,Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact ha),Array.getElem_ofFn]
    rw [select,ca,Option.bind_some]
    by_cases hj : j < 32
    · have col : (coset job a)[j]? = some (sample job a j) := by
        dsimp only [coset]
        rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hj),Array.getElem_ofFn]
        all_goals rfl
      rw [col]
    · have col : (coset job a)[j]? = none := by
        apply Array.getElem?_eq_none
        simpa only [coset,Array.size_ofFn] using Nat.le_of_not_gt hj
      rw [col]
  · have ca : (banks job)[a]? = none := by
      apply Array.getElem?_eq_none
      simpa only [banks,Array.size_ofFn] using Nat.le_of_not_gt ha
    rw [select,ca]
    all_goals rfl

theorem leaves_eq (jobs : Masks.Jobs) : leaves (jobs 6) = DenseAffineBase.leaves jobs := by
  funext i
  unfold leaves DenseAffineBase.leaves leafAt
  apply congrArg (fun f : Fin 64 → Word => List.ofFn f)
  funext k
  dsimp only [columns]
  rw [cached]
  exact sample_word jobs _ _ (by omega)

#print axioms tab_get
#print axioms line_value
#print axioms stored
#print axioms squared
#print axioms wrapped
#print axioms run_exact
#print axioms offset_power
#print axioms point_grid
#print axioms sample_word
#print axioms cached
#print axioms leaves_eq

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.BaseFFT

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.Tree

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open DenseDispatch (concrete)
open DensePaths (Leaves)
open DenseLeaf (Branch)
open DenseWhir (Query)
open DenseSqueeze (Packet)

attribute [local irreducible] DenseWhir.digest DenseWhir.ordered DensePaths.node
attribute [local irreducible] DenseBranches.node DenseBranches.forest DenseDispatch.concrete
attribute [local irreducible] DenseSerialFFT.columns DenseAffineBase.leaves

/-! Build the digest arrays once, from bottom to top. A shared lookup
closure keeps the levels reachable when extracting siblings. The fallback
makes the abstract array equality total, including nonphysical indices.
The image restricts all exposed node lookups to the actual tree. -/

structure Row where
  cells : Array Words
  fallback : Nat → Words

def Row.read (r : Row) (i : Nat) : Words :=
  if h : i < r.cells.size then r.cells[i] else r.fallback i

def materialize (width : Nat) (f : Nat → Words) : Row :=
  ⟨Array.ofFn (fun i : Fin width => f i.val),f⟩

theorem cell (width : Nat) (f : Nat → Words) (i : Nat) :
    (materialize width f).read i = f i := by
  dsimp only [Row.read,materialize]
  split
  · rw [Array.getElem_ofFn]
  · rfl

structure Bank where
  row : Nat → Row

def build (f : Leaves) (depth : Nat) : Nat → Bank
  | 0 =>
    let bottom := materialize (16*2^depth) (fun i => DenseWhir.digest (f i))
    ⟨fun _ => bottom⟩
  | n+1 =>
    let lower := build f depth n
    let child := lower.row n
    let top := materialize (16*2^(depth-(n+1))) (fun i =>
      DenseWhir.digest (child.read (2*i) ++ child.read (2*i+1)))
    ⟨fun l => if l = n+1 then top else lower.row l⟩

theorem node_at (f : Leaves) (depth n : Nat) {l : Nat} (le : l ≤ n) (i : Nat) :
    ((build f depth n).row l).read i = DensePaths.node f l i := by
  induction n generalizing l i with
  | zero =>
    have h : l = 0 := by omega
    subst l
    rw [build,DensePaths.node]
    exact cell _ _ _
  | succ n ih =>
    by_cases h : l = n+1
    · subst l
      simp only [build,↓reduceIte,cell,ih (l := n) (Nat.le_refl n),DensePaths.node]
    · simp only [build,h,↓reduceIte]
      exact ih (l := l) (i := i) (by omega)

def cap (f : Leaves) (depth : Nat) : Words :=
  let top := (build f depth depth).row depth
  (List.range 16).flatMap top.read

theorem cap_eq (f : Leaves) (n : Nat) : cap f n = DenseCanopy.cap f n := by
  have top : ((build f n n).row n).read = DensePaths.node f n :=
    funext (node_at f n n (Nat.le_refl n))
  dsimp only [cap]
  rw [top]
  all_goals rfl

def image (f : Leaves) : DenseDepot.Image :=
  let bank := build f 20 20
  ⟨(List.range 16).flatMap (bank.row 20).read,
   fun l i => if DenseDepot.contains l i then (bank.row l).read i else []⟩

theorem image_eq (f : Leaves) : image f = (DenseDepot.build f concrete).value := by
  have root : cap f 20 = (DenseDepot.tree f concrete).value := by
    rw [cap_eq,DenseDepot.tree,DenseBranches.concrete_list]
    all_goals rfl
  have access :
      (fun l i => if DenseDepot.contains l i then ((build f 20 20).row l).read i else []) =
      (fun l i => if DenseDepot.contains l i then (DenseBranches.node f l i concrete).value else []) := by
    funext l i
    by_cases h : DenseDepot.contains l i
    · rw [ite_eq_left h,ite_eq_left h,node_at f 20 20 h.1,DenseBranches.concrete_node]
    · rw [ite_eq_right h,ite_eq_right h]
  exact congrArg₂ DenseDepot.Image.mk root access

theorem view_eq (jobs : Masks.Jobs) (v : View) :
    DenseBaseCall.input v (image (DenseAffineBase.leaves jobs)) =
      DenseFifthDelivery.baseView jobs v := by
  rw [image_eq,DenseAffineBase.leaves,DenseFifthDelivery.baseView,DenseBaseComplete.view]

theorem init_eq (jobs : Masks.Jobs) (v : View) :
    (image (DenseAffineBase.leaves jobs)).cap = (DenseFifthDelivery.baseView jobs v).init := by
  rw [image_eq,DenseAffineBase.leaves,DenseFifthDelivery.baseView,DenseBaseComplete.initial]

/-! Every path in the full archive, before the separate pruning pass.
Coordinates and repeated occurrences are inherited from the packet. -/

def record (b : Branch) : Words := b.data ++ b.path.flatten

def paths (f : Leaves) (img : DenseDepot.Image) (p : Packet) : Words :=
  (p.order.map (DenseRetrieval.get f img)).flatMap record

theorem flat_size (xs : List Words) (sizes : xs.all (fun v => v.length == 8) = true) :
    xs.flatten.length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at sizes
    rw [List.flatten_cons,List.length_append,sizes.1,ih sizes.2,List.length_cons]
    omega

theorem flat_at (xs : List Words) (sizes : xs.all (fun v => v.length == 8) = true)
    (i : Nat) (lt : i < xs.length) : (xs.flatten.drop (8*i)).take 8 = xs[i] := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at sizes
    rw [List.flatten_cons]
    cases i with
    | zero => rw [Nat.mul_zero,List.drop_zero,List.take_left' sizes.1,List.getElem_cons_zero]
    | succ i =>
      rw [show 8*(i+1)=x.length+8*i by omega,← List.drop_drop,List.drop_left,
        ih (i := i) sizes.2 (by simpa using lt),List.getElem_cons_succ]

theorem parse_record (b : Branch) (width : b.data.length = 64)
    (count : b.path.length = 20) (sizes : b.path.all (fun v => v.length == 8) = true) :
    (record b).length = 224 ∧ DensePriorReadback.branch (record b) = b := by
  constructor
  · rw [record,List.length_append,width,flat_size b.path sizes,count]
  · have siblings :
        (List.range 20).map (fun i => ((record b).drop (64+8*i)).take 8) = b.path := by
      apply List.ext_getElem
      · rw [List.length_map,List.length_range,count]
      intro i hi hj
      rw [List.getElem_map,List.getElem_range,record,← List.drop_drop,
        List.drop_left' width,flat_at b.path sizes i hj]
    rw [DensePriorReadback.branch,siblings,record,List.take_left' width]

theorem rows (f : Leaves) (width : ∀ i, (f i).length = 64) (qs : List Query) :
    ((qs.map (DenseSupply.branch f)).flatMap record).length = 224*qs.length ∧
    DensePriorReadback.branches qs.length ((qs.map (DenseSupply.branch f)).flatMap record) =
      qs.map (DenseSupply.branch f) := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨count,sizes⟩ := DenseSupply.dimensions f 20 0 q.tree
    obtain ⟨size,read⟩ := parse_record (DenseSupply.branch f q) (width q.tree) count sizes
    rw [List.map_cons,List.flatMap_cons,List.length_cons]
    constructor
    · rw [List.length_append,size,ih.1]
      omega
    · rw [DensePriorReadback.branches,List.take_left' size,List.drop_left' size,read,ih.2]

theorem paths_eq (f : Leaves) (p : Packet) (width : ∀ i, (f i).length = 64) :
    DensePriorReadback.branches 328 (paths f (image f) p) = p.order.map (DenseSupply.branch f) := by
  have r := (rows f width p.order).2
  have slots : p.order.length = 328 := DenseShuffle.slot_count p.raw
  rw [slots] at r
  rw [paths,image_eq,DenseRetrieval.supplied]
  exact r

theorem path_size (f : Leaves) (p : Packet) (width : ∀ i, (f i).length = 64) :
    (paths f (image f) p).length = 328*224 := by
  have slots : p.order.length = 328 := DenseShuffle.slot_count p.raw
  rw [paths,image_eq,DenseRetrieval.supplied,(rows f width p.order).1,slots,Nat.mul_comm]

theorem checked (f : Leaves) (p : Packet) (width : ∀ i, (f i).length = 64) :
    DenseSupply.check (image f).cap p.order
      (DensePriorReadback.branches 328 (paths f (image f) p)) = true := by
  rw [paths_eq f p width,image_eq]
  exact DenseSupply.ordered (DenseDepot.bound f) p

#print axioms cell
#print axioms node_at
#print axioms Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.Tree.cap_eq
#print axioms image_eq
#print axioms view_eq
#print axioms init_eq
#print axioms flat_size
#print axioms flat_at
#print axioms parse_record
#print axioms rows
#print axioms paths_eq
#print axioms path_size
#print axioms checked

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.Tree

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.GkrRun

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete
open Ext (Elem)
open DenseDispatch (concrete)
open DenseChildren (address)
attribute [local irreducible] Blake.hashes Statement.hash Gkr.step DenseDispatch.concrete
attribute [local irreducible] DensePassage.complete DenseWindow.column DenseChildren.pack
attribute [local irreducible] DenseCubic.msg DenseMoments.collect DenseGkrPosted.enter

/-! Cache adjacent products once and materialize each remaining child table
after the preceding challenge, with the first coordinate as the low bit.
The fallback outside the array makes the proofs extensional for every
input, including stops. No response or column is read from a proof. -/

def memo {α : Type} (n : Nat) (u : Nat → α) : Nat → α :=
  let a := Array.ofFn fun i : Fin n => u i.val
  fun i => if hi : i < a.size then a[i] else u i

theorem memo_eq {α : Type} (n : Nat) (u : Nat → α) : memo n u = u := by
  funext i
  dsimp only [memo]
  split
  · rw [Array.getElem_ofFn]
  · rfl

def bits : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,i => (i%2 == 1) :: bits n (i/2)

theorem digits (bs : List Bool) : bits bs.length (address bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have half : (2*address bs+b.toNat)/2 = address bs := by
      cases b
      · rw [Bool.toNat_false]; omega
      · rw [Bool.toNat_true]; omega
    have bit : ((2*address bs+b.toNat)%2 == 1) = b := by
      cases b
      · rw [Bool.toNat_false,show (2*address bs+0)%2 = 0 by omega]
        all_goals rfl
      · rw [Bool.toNat_true,show (2*address bs+1)%2 = 1 by omega]
        all_goals rfl
    rw [List.length_cons,address,bits,half,bit,ih]

def compact (n : Nat) (t : DenseChildren.Table) : DenseChildren.Table :=
  let a := memo (2^n) (fun i => t (bits n i))
  fun bs => if bs.length = n then a (address bs) else t bs

theorem compact_eq (n : Nat) (t : DenseChildren.Table) : compact n t = t := by
  funext bs
  dsimp only [compact]
  rw [memo_eq]
  split
  · next h => rw [← h,digits]
  · rfl

def levels (u : Nat → Elem) : Nat → Nat → Nat → Nat → Elem
  | 0,w =>
    let bottom := memo w u
    fun k => if k = 0 then bottom else Reduction.collapse u k
  | n+1,w =>
    let prev := levels u n (2*w)
    let top := memo w (fun i => Ext.mul (prev n (2*i)) (prev n (2*i+1)))
    fun k => if k = n+1 then top else prev k

theorem levels_eq (u : Nat → Elem) (n w : Nat) : levels u n w = Reduction.collapse u := by
  induction n generalizing w with
  | zero =>
    funext k i
    simp only [levels,memo_eq]
    split
    · next h => subst k; rfl
    · rfl
  | succ n ih =>
    funext k i
    simp only [levels,memo_eq,ih]
    split
    · next h => subst k; rfl
    · rfl

def rounds (b : Elem) : List Elem → Seed → Gkr.Request → DenseChildren.Table → DenseSteps.Report
  | [],s,q,t => ⟨s,q,[],[],.done (t [])⟩
  | p::ps,s,q,t =>
    match DenseCubic.guardAt q p with
    | some why => ⟨s,q,[],[],.stopped why⟩
    | none =>
      let a := compact (ps.length+1) t
      let w := DenseCubic.msg p (DenseMoments.collect (DenseMoments.leaf a b) ps)
      let u := Gkr.step Blake.hashes s p w
      (rounds b ps u.1 u.2.2 (DenseChildren.plug a u.2.1)).prepend w u.2.1

theorem rounds_eq (b : Elem) (ps : List Elem) (s : Seed) (q : Gkr.Request) (t : DenseChildren.Table) :
    rounds b ps s q t = DenseSteps.generate Blake.hashes b ps s q t := by
  induction ps generalizing s q t with
  | nil => rfl
  | cons p ps ih =>
    rw [rounds,DenseSteps.generate]
    cases DenseCubic.guardAt q p with
    | some why => rfl
    | none => simp only [compact_eq,ih]

abbrev Store := Nat → Nat → Elem

def children (x y : Store) (k : Nat) : DenseChildren.Table := fun bs =>
  let i := 2*address bs
  ⟨x k i,x k (i+1),y k i,y k (i+1)⟩

def stage (x y : Store) (k : Nat) (a : Layer) : DenseSteps.Report :=
  rounds a.base a.point a.seed a.request (children x y k)

theorem stage_eq (x y : Nat → Elem) (k : Nat) (a : Layer) :
    stage (Reduction.collapse x) (Reduction.collapse y) k a = DenseStages.stage x y k a := by
  exact rounds_eq a.base a.point a.seed a.request (DenseChildren.children x y k)

theorem read_eq (k : Words) : (DenseJournal.read k concrete).value = Blake.hashes.hash k := by
  change (DenseCascade.hashes concrete).hash k = _
  rw [DenseCascade.honest]

def products (x y : Store) : Nat → Layer → DenseStages.Output
  | 0,a => ⟨[],.ready a⟩
  | k+1,a =>
    let r := stage x y k a
    match r.result with
    | .stopped why => ⟨r.sent,.stopped (k+1) why⟩
    | .done v =>
      let key := List.ofFn (DenseGkrPosted.splitSeed r v)
      let next := DenseGkrPosted.liftedAt r v (Blake.hashes.hash key)
      (products x y k next).prepend (r.sent ++ DenseChildren.pack v)

attribute [local irreducible] DenseStages.stage DenseGkrPosted.liftedAt DenseGkrPosted.splitSeed

theorem products_eq (x y : Nat → Elem) (n : Nat) (a : Layer) :
    products (Reduction.collapse x) (Reduction.collapse y) n a =
      DenseGkrPosted.result concrete (DenseGkrPosted.layers x y n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [products,DenseGkrPosted.layers,stage_eq]
    cases (DenseStages.stage x y k a).result with
    | stopped why => rfl
    | done v => simp only [DenseGkrPosted.result,read_eq,ih]

def start (frame key : Words) :=
  let d := Blake.hashes.hash key
  let u := Blake.hashes.hash (List.ofFn (DenseGkrPosted.introSeed d frame))
  let w := Blake.hashes.hash (List.ofFn u)
  let z := Blake.hashes.hash (List.ofFn w)
  DenseGkrPosted.enter frame d u w z

theorem start_eq (lead frame key : Words) (go : Layer → DenseGkrPosted.Script) :
    DenseGkrPosted.result concrete (DenseGkrPosted.start lead frame key go) =
      (DenseGkrPosted.result concrete (go (start frame key))).prepend (lead ++ frame) := by
  simp only [DenseGkrPosted.start,DenseGkrPosted.result,read_eq,start,
    DenseStages.Output.prepend,List.nil_append]

def initialKey (v : View) (e : Words) :=
  List.ofFn (Blake.hashes.hash (List.ofFn (DenseGkr.incoming v e) ++ [0,0]))

theorem initial_key (v : View) (e : Words) :
    DenseGkrPosted.publicKey (DenseGkrPosted.initial v e concrete) concrete = initialKey v e := by
  rw [DenseGkrPosted.initial_eq]
  unfold DenseGkrPosted.publicKey DenseDispatch.concrete
  all_goals rfl

theorem zero_nonce (v : View) (e : Words) :
    DenseSerial.EndAt concrete (DenseLookup.initial (DenseGkr.incoming v e)) 0 :=
  DenseLookup.always _ _

def frame (x y : Store) :=
  DenseOrigin.flattened fun j => if j < 16 then x 20 j else y 20 (j-16)

theorem frame_eq (x y : Nat → Elem) :
    frame (Reduction.collapse x) (Reduction.collapse y) = DenseOrigin.frame x y 20 := rfl

def body (x y : Nat → Elem) (v : View) (key : Words) :=
  let xs := levels x 20 16
  let ys := levels y 20 16
  let ws := frame xs ys
  (products xs ys 20 (start ws key)).prepend (DenseCausal.lead v ++ ws)

attribute [local irreducible] DenseGkrPosted.layers DenseOrigin.frame products frame

theorem body_eq (x y : Nat → Elem) (v : View) (key : Words) :
    body x y v key = DenseGkrPosted.result concrete (DenseGkrPosted.script x y v key) := by
  dsimp only [body,DenseGkrPosted.script]
  rw [levels_eq,levels_eq,frame_eq,products_eq,start_eq]

def run (job : Masks.Job) (v : View) (e : Words) : DenseStages.Output :=
  let x := DenseWindow.column job v.tops e false
  let y := DenseWindow.column job v.tops e true
  let r := body x y v (initialKey v e)
  DensePassage.complete ⟨job,v.tops,e⟩ r

theorem exact_run (job : Masks.Job) (v : View) (e : Words) :
    run job v e = DenseGkrPosted.complete job v e
      (DenseGkrPosted.result DenseDispatch.concrete
        (DenseGkrPosted.generated job v e DenseDispatch.concrete)) := by
  dsimp only [run,DenseGkrPosted.generated,DenseGkrPosted.build,DenseGkrPosted.complete]
  rw [initial_key,body_eq]

#print axioms memo_eq
#print axioms digits
#print axioms compact_eq
#print axioms levels_eq
#print axioms rounds_eq
#print axioms stage_eq
#print axioms read_eq
#print axioms products_eq
#print axioms start_eq
#print axioms initial_key
#print axioms zero_nonce
#print axioms frame_eq
#print axioms body_eq
#print axioms exact_run

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.GkrRun

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.FoldCap

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open DenseVectors (Col)
open DenseChildren (address)
open DenseEvalPairs (fetch hostBuffer)
open Host.Tower (model_mul)
open Reduction (model_add model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Host.Tower.decode DensePaths.node DenseWhir.digest
attribute [local irreducible] Whir.generator Whir.powBase DenseDispatch.concrete
attribute [local irreducible] DenseBranches.make DenseMixing.mix DenseEvalPairs.hostBuffer
local notation "dec6" => Host.Tower.decode

/-! First intermediate commitment. Split the ascending coefficient
buffer into 32 lanes. Each radix-two transform produces all 2^20
evaluations of 2^18 coefficients, with the fourfold expansion already
present at the constant case. Twiddles are indexed in natural order.
The cap uses the pinned physical permutation after the transforms. -/

def span (n : Nat) := 4 * 2^n

def series (u : Nat → Elem) (n : Nat) := (DenseMobius.order n).map fun bs => u (address bs)

def fft : Nat → (Nat → Elem) → Elem → Array Elem
  | 0,u,_ => Array.ofFn fun _ : Fin (span 0) => Ext.horner [u 0] Ext.zero
  | n+1,u,w =>
    let w2 := Ext.mul w w
    let left := fft n (DenseEvalPairs.child u false) w2
    let right := fft n (DenseEvalPairs.child u true) w2
    let ws := (Whir.powers w (span (n+1))).toArray
    Array.ofFn fun i : Fin (span (n+1)) =>
      let j := i.val % span n
      Ext.add (fetch left j) (Ext.mul (fetch right j) (fetch ws i.val))

theorem at_fn {n i : Nat} (f : Fin n → Elem) (lt : i < n) :
    fetch (Array.ofFn f) i = f ⟨i,lt⟩ := by
  rw [fetch,Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact lt),
    Array.getElem_ofFn,Option.getD_some]

theorem twiddle (w : Elem) {n i : Nat} (hi : i < n) :
    dec6 (fetch (Whir.powers w n).toArray i) = dec6 w ^ i := by
  rw [fetch,List.getElem?_toArray]
  exact WhirLocal.ShiftLists.power_at w n i hi

theorem split_horner (u : Nat → Elem) (x : Elem) (xs : List (List Bool)) :
    dec6 (Ext.horner ((xs.flatMap fun bs => [false::bs,true::bs]).map
      (fun bits => u (address bits))) x) =
    dec6 (Ext.horner (xs.map (fun bs => DenseEvalPairs.child u false (address bs))) (Ext.mul x x)) +
    dec6 (Ext.horner (xs.map (fun bs => DenseEvalPairs.child u true (address bs))) (Ext.mul x x)) * dec6 x := by
  induction xs with
  | nil => simp [Ext.horner,model_zero]
  | cons bs xs ih =>
    unfold Ext.horner at ih ⊢
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.foldr_cons,model_add,model_mul,ih]
    simp only [DenseEvalPairs.child,DenseChildren.address]
    ring

theorem step_horner (u : Nat → Elem) (x : Elem) (n : Nat) :
    dec6 (Ext.horner (series u (n+1)) x) =
      dec6 (Ext.horner (series (DenseEvalPairs.child u false) n) (Ext.mul x x)) +
      dec6 (Ext.horner (series (DenseEvalPairs.child u true) n) (Ext.mul x x)) * dec6 x :=
  split_horner u x (DenseMobius.order n)

theorem period (w : L) (i m : Nat) (h : w^m = 1) : w^i = w^(i%m) := by
  calc
    w^i = w^(i%m + m*(i/m)) := congrArg (fun k : Nat => w^k) (Nat.mod_add_div i m).symm
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem lower_root {w : Elem} {n : Nat} (root : dec6 w ^ span (n+1) = 1) :
    dec6 (Ext.mul w w) ^ span n = 1 := by
  have sz : span (n+1) = 2 * span n := by unfold span; rw [Nat.pow_succ]; ring
  rw [model_mul,← pow_two,← pow_mul,← sz,root]

theorem lower_point {w z : Elem} {n i : Nat}
    (root : dec6 w ^ span (n+1) = 1) (eq : dec6 z = dec6 w ^ i) :
    dec6 (Ext.mul z z) = dec6 (Ext.mul w w) ^ (i % span n) := by
  rw [← period _ i _ (lower_root root),model_mul,model_mul,eq,← pow_two,← pow_two,
    ← pow_mul,← pow_mul,Nat.mul_comm i 2]

theorem fft_value (n : Nat) (u : Nat → Elem) (w z : Elem) {i : Nat} (hi : i < span n)
    (root : dec6 w ^ span n = 1) (eq : dec6 z = dec6 w ^ i) :
    Host.good (fetch (fft n u w) i) ∧
    dec6 (fetch (fft n u w) i) = dec6 (Ext.horner (series u n) z) := by
  induction n generalizing u w z i with
  | zero =>
    rw [fft,at_fn _ hi]
    refine ⟨Ext.horner_valid _ _,?_⟩
    change dec6 (Ext.horner [u 0] Ext.zero) = dec6 (Ext.horner [u 0] z)
    simp only [Ext.horner,List.foldr_cons,List.foldr_nil,model_add,model_mul,model_zero,
      zero_mul]
  | succ n ih =>
    have lt : i % span n < span n := Nat.mod_lt _ (by unfold span; positivity)
    have left := (ih (DenseEvalPairs.child u false) (Ext.mul w w) (Ext.mul z z) (i := i % span n)
      lt (lower_root root) (lower_point root eq)).2
    have right := (ih (DenseEvalPairs.child u true) (Ext.mul w w) (Ext.mul z z) (i := i % span n)
      lt (lower_root root) (lower_point root eq)).2
    simp only [fft]
    rw [at_fn _ hi]
    refine ⟨Ext.add_valid _ _,?_⟩
    rw [model_add,model_mul,left,right,twiddle w hi,← eq,step_horner]

def root := Whir.ofNat (Whir.powBase Whir.generator 64)

theorem root_value : dec6 root = (Whir.generator : L)^64 :=
  DenseAbscissa.pow Whir.generator 64 (by decide)

theorem root_period : dec6 root ^ span 18 = 1 := by
  rw [root_value,← pow_mul,show 64 * span 18 = 2^25 * 2 by decide,
    pow_mul,DenseAbscissa.negative]
  ring

theorem root_point {i : Nat} (lt : i < 2^20) :
    dec6 (DenseWhir.power DenseStripes.internal i) = dec6 root ^ i := by
  change dec6 (Whir.ofNat (Whir.powBase Whir.generator (64*i))) = _
  rw [DenseAbscissa.pow _ _ (by omega),root_value,pow_mul]

attribute [local irreducible] fft

theorem member (bs : List Bool) : bs ∈ DenseMobius.order bs.length := by
  induction bs with
  | nil =>
    change ([] : List Bool) ∈ [[]]
    exact List.mem_cons_self
  | cons b bs ih =>
    rw [List.length_cons,DenseMobius.order]
    apply List.mem_flatMap.mpr
    exact ⟨bs,ih,by cases b <;> simp⟩

theorem index_read (f : List Bool → Elem) {n : Nat} (bs : List Bool)
    (dim : bs.length = n) :
    fetch ((DenseMobius.order n).map f).toArray (address bs) = f bs := by
  have mem : bs ∈ DenseMobius.order n := by rw [← dim]; exact member bs
  obtain ⟨j,lt,atJ⟩ := List.mem_iff_getElem.mp mem
  have atPos : (DenseMobius.order n)[j]? = some bs :=
    (List.getElem?_eq_getElem lt).trans (congrArg some atJ)
  have small : j < 2^n := by rwa [DenseMobius.size] at lt
  have pos := congrArg (fun xs : List Nat => xs[j]?) (DenseMobius.positions n)
  simp only [List.getElem?_map,atPos,Option.map_some,List.getElem?_range small,
    Option.some.injEq] at pos
  rw [fetch,List.getElem?_toArray,pos,List.getElem?_map,atPos,Option.map_some,Option.getD_some]

def lane (p : Array Elem) (lo : List Bool) : Nat → Elem :=
  fun i => fetch p (address lo + 32*i)

theorem lane_order (job : Masks.Job) (g a : Elem) (lo : List Bool) (ok : lo ∈ DenseMobius.order 5) :
    series (lane (hostBuffer job g a 23).toArray lo) 18 =
      DenseStripes.stripe (DenseMixing.mix job g) a lo := by
  rw [DenseEvalPairs.host_buffer,series,DenseStripes.stripe]
  apply List.map_congr_left
  intro hi mem
  obtain ⟨eq,len⟩ := DenseStripes.index lo hi ok mem
  rw [lane,← eq]
  exact index_read (DenseMobius.foldCoeff (DenseMixing.mix job g) a) (lo ++ hi) len

def buffers (p : Array Elem) := (DenseMobius.order 5).map fun lo => fft 18 (lane p lo) root

def leaf (xs : List (Array Elem)) (j : Nat) : Words :=
  let i := DenseStripes.inverse j
  DensePackets.pack (xs.map fun ys => fetch ys i)

private theorem pack_at (is : List (List Bool)) (f : List Bool → Array Elem)
    (z : List Bool → Elem) (i : Nat)
    (eq : ∀ lo ∈ is, Ext.toList (fetch (f lo) i) = Ext.toList (z lo)) :
    DensePackets.pack ((is.map f).map fun ys => fetch ys i) =
      DensePackets.pack (is.map z) := by
  rw [List.map_map]
  simp only [DensePackets.pack,List.flatMap_map]
  apply List.flatMap_congr
  exact eq

private theorem read_lane (u : Nat → Elem) (i : Nat) (hi : i < 2^20)
    (xs : List Elem) (same : series u 18 = xs) :
    Ext.toList (fetch (fft 18 u root) i) =
      Ext.toList (Ext.horner xs (DenseWhir.power DenseStripes.internal i)) := by
  let z := DenseWhir.power DenseStripes.internal i
  have eval := fft_value 18 u root z (i := i) hi root_period (root_point hi)
  apply DenseEvalPairs.same_words eval.1 (Ext.horner_valid xs z)
  rw [eval.2]
  exact congrArg (fun cs => dec6 (Ext.horner cs z)) same

theorem leaf_at (job : Masks.Job) (g a : Elem) (j : Nat) (lt : j < 2^20) :
    leaf (buffers (hostBuffer job g a 23).toArray) j =
      DenseStripes.leaf (DenseMixing.mix job g) a j := by
  exact pack_at (DenseMobius.order 5)
    (fun lo => fft 18 (lane (hostBuffer job g a 23).toArray lo) root)
    (DenseStripes.sample (DenseMixing.mix job g) a (DenseStripes.inverse j))
    (DenseStripes.inverse j) (fun lo mem =>
      read_lane _ _ (DenseStripes.logical j lt).1 _ (lane_order job g a lo mem))

def cap (job : Masks.Job) (g a : Elem) : Words :=
  let xs := buffers (hostBuffer job g a 23).toArray
  DenseCanopy.cap (leaf xs) 16

theorem nodes {f h : DensePaths.Leaves} (eq : ∀ j, j < 2^20 → f j = h j)
    (n i : Nat) (hi : (i+1)*2^n ≤ 2^20) :
    DensePaths.node f n i = DensePaths.node h n i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Nat.mul_one] at hi
    rw [DensePaths.node,DensePaths.node,eq i hi]
  | succ n ih =>
    have le : (2*i+1)*2^n ≤ 2^20 := by
      apply Nat.le_trans _ hi
      rw [pow_succ',← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have ri : (2*i+1+1)*2^n ≤ 2^20 := by
      rw [show 2*i+1+1 = (i+1)*2 by omega,Nat.mul_assoc,← pow_succ']
      exact hi
    rw [DensePaths.node,DensePaths.node,ih _ le,ih _ ri]

theorem cap_eq (job : Masks.Job) (g a : Elem) :
    cap job g a = DenseCanopy.first (DenseMixing.mix job g) a := by
  simp only [cap,DenseCanopy.first,DenseCanopy.cap,DenseCanopy.list]
  apply List.flatMap_congr
  intro i mem
  have hi := List.mem_range.mp mem
  exact nodes (leaf_at job g a) 16 i (by omega)

theorem exact_cap (job : Masks.Job) (g : Elem) (s : Seed) :
    cap job g (DenseBatch.gamma s) = DenseQueryCall.cap (DenseMixing.mix job g) s DenseDispatch.concrete :=
  (cap_eq job g (DenseBatch.gamma s)).trans
    (DenseBranches.commitment (DenseMixing.mix job g) (DenseBatch.gamma s)).1.symm

theorem cap_size (job : Masks.Job) (g a : Elem) : (cap job g a).length = 128 := by
  rw [cap_eq]
  exact (DenseCanopy.committed _ _).1

#print axioms at_fn
#print axioms twiddle
#print axioms split_horner
#print axioms step_horner
#print axioms period
#print axioms lower_root
#print axioms lower_point
#print axioms fft_value
#print axioms root_value
#print axioms root_period
#print axioms root_point
#print axioms member
#print axioms index_read
#print axioms lane_order
#print axioms pack_at
#print axioms read_lane
#print axioms leaf_at
#print axioms nodes
#print axioms Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.FoldCap.cap_eq
#print axioms exact_cap
#print axioms cap_size

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource.FoldCap

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open DenseDispatch (concrete input key Input)
open DenseWorkers (Job State)
open Observed (Observation)
open DenseFifthDelivery (baseView)
open DensePriorReadback (Archive Four receipt query compatible matchesInput matches_iff
  Origin associate rebuild capture locate)
open DenseEvalPairs (lane Source checkEarlier)
open DenseRegisteredPrior (Checked)
open DenseWinners (winner)
open DenseWhir (Fold)
open DenseReceived (Session)
open Ext (Elem)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseWhir.ordered DenseWhir.front DenseWhir.update DenseWhir.replay
attribute [local irreducible] DenseDispatch.concrete DenseSerialFFT.columns DenseDepot.build
attribute [local irreducible] DenseGkrPosted.generated DenseGkrPosted.result DenseGkrPosted.complete
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseWhir.field
attribute [local irreducible] DensePrefixOnly.recover DenseEvalPairs.hostBuffer DenseOutside.value
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance DenseWorkers.done
attribute [local irreducible] BaseFFT.leaves Tree.image GkrRun.run FoldCap.buffers

/-! Construct the header and execute the script. No owner cap is
passed in. Preserve the status and the complete posted prefix. -/

def publicView (tops : Words) : View := ⟨tops,[],[],[],[]⟩

structure Front where
  leaves : DensePaths.Leaves
  image : DenseDepot.Image
  out : DenseStages.Output

def beginRun (job : Masks.Job) (tops e : Words) : Front :=
  let f := BaseFFT.leaves job
  let img := Tree.image f
  ⟨f,img,GkrRun.run job (DenseBaseCall.input (publicView tops) img) e⟩

theorem only_tops (job : Masks.Job) (v : View) (img : DenseDepot.Image) (e : Words) :
    GkrRun.run job (DenseBaseCall.input (publicView v.tops) img) e =
      GkrRun.run job (DenseBaseCall.input v img) e := by
  simp only [GkrRun.run,GkrRun.initialKey,GkrRun.body,DenseGkr.incoming,DenseCausal.lead,
    DenseBaseCall.input,publicView]

theorem script_run (jobs : Masks.Jobs) (v : View) (e : Words) :
    (beginRun (jobs 6) v.tops e).out =
      DenseGkrPosted.complete (jobs 6) (baseView jobs v) e
        (DenseGkrPosted.result concrete
          (DenseGkrPosted.generated (jobs 6) (baseView jobs v) e concrete)) := by
  dsimp only [beginRun]
  rw [only_tops _ v,BaseFFT.leaves_eq,Tree.view_eq,GkrRun.exact_run]

theorem launch (jobs : Masks.Jobs) (v : View) (e : Words) :
    (beginRun (jobs 6) v.tops e).out =
      (DenseLaunch.gkr (jobs 6) (baseView jobs v) e concrete).value := by
  rw [DenseGkrPosted.journal]
  exact script_run jobs v e

variable {jobs : Masks.Jobs} {v : View} {e : Words} {l : Layer}

theorem stopped (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    {n : Nat} {why : DenseCubic.Halt}
    (stop : (beginRun (jobs 6) v.tops e).out.status = .stopped n why) :
    (beginRun (jobs 6) v.tops e).out.sent.length < 9294 := by
  have size := DenseGkrPosted.lead_size jobs v concrete eight
  have proof := DenseLaunch.through (baseView jobs v) e jobs concrete top size
  rw [← launch jobs v e,DensePassage.Reaches,stop] at proof
  exact proof

theorem ready (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (state : (beginRun (jobs 6) v.tops e).out.status = .ready l) :
    let w := (beginRun (jobs 6) v.tops e).out.sent
    w.length = 9294 ∧ l.point.length = 24 ∧
    (w.drop 8).take 128 = (baseView jobs v).init ∧
    DensePrefixOnly.recover (baseView jobs v) e w = l := by
  have size : (DenseCausal.lead (baseView jobs v)).length = 138 :=
    DenseGkrPosted.lead_size jobs v concrete eight
  rw [launch jobs v e] at state
  intro w
  unfold w
  rw [launch jobs v e]
  have proof := DenseLaunch.through (baseView jobs v) e jobs concrete top size
  rw [DensePassage.Reaches,state] at proof
  have returned := DenseGenReturn.complete (v := baseView jobs v) (e := e) (jobs := jobs)
    (b := l) top size state
  refine ⟨proof.1,proof.2.1,?_,returned.2.2⟩
  obtain ⟨ws,tail,_,lead,_⟩ := DenseGenConnect.whole (v := baseView jobs v) (e := e)
    (jobs := jobs) (b := l) size state
  have hc : (baseView jobs v).init.length = 128 := by
    rw [baseView,DenseBaseComplete.initial]
    exact (DenseDepot.count _ _).1
  rw [lead,DenseCausal.lead,List.append_assoc ((baseView jobs v).tops ++ (baseView jobs v).init),
    List.append_assoc ((baseView jobs v).tops ++ (baseView jobs v).init)]
  exact DensePriorReadback.cap_slice (baseView jobs v).tops (baseView jobs v).init
    (([0,0] ++ ws) ++ tail) eight hc

/-! Four nonce occurrences suffice to recompute the subsequent
producer data. This projection gives no authority to choose them. -/

structure Nonces where
  batch : Nat
  fold : Nat
  outside : Nat
  query : Nat

def nonces (d : Four) : Nonces :=
  ⟨winner d.batch,winner d.fold,winner d.outside,winner d.query⟩

def pay (c : Input) (n : Nat) : Seed := Blake.hashes.hash (key c n)

theorem nonce_words (j : Job) :
    DenseQuerySender.nonce (winner j) = [j.key.lo,j.key.hi] := by
  obtain ⟨lo,hi⟩ := DenseDispatch.split_nonce j.key.lo j.key.hi
  rw [DenseQuerySender.nonce,winner,lo,hi]

theorem actual_reply {j : Job} {c : Input} (ok : DenseControl.Authorized j)
    (same : input j = c) : pay c (winner j) = DensePriorReadback.reply j := by
  subst c
  rw [pay,DensePriorReadback.reply,ok.2.2.1,
    DenseHarvest.seed concrete (key (input j) (winner j)),DenseCascade.honest]

def restrictions (job : Masks.Job) (l : Layer) (d : Seed) : Words :=
  let u := DenseEvalPairs.mixed job (lane d)
  let ps := l.point.tail
  DenseEvalPairs.limbs (DenseEvalPairs.atPoint ps (DenseEvalPairs.child u false),
    DenseEvalPairs.atPoint ps (DenseEvalPairs.child u true))

theorem restriction_size (job : Masks.Job) (l : Layer) (d : Seed) :
    (restrictions job l d).length = 12 := by
  simp only [restrictions,DenseEvalPairs.limbs,Ext.toList,List.length_append,List.length_ofFn]

def quad (l : Layer) (p : Words) :=
  DensePriorReadback.term p (l.point.headD Ext.zero) Ext.one

def message (l : Layer) (p : Words) :=
  DenseParabola.packet (DenseParabola.combine (quad l p) ⟨Ext.zero,Ext.zero,Ext.zero⟩)

def evalQuad (q : DenseParabola.Coeff) (z : Elem) :=
  Ext.add q.a (Ext.mul z (Ext.add q.b (Ext.mul z q.c)))

/-- Retain the full earlier diagnostic record. Only the first twelve
words are consumed as endpoints by the integrated prior reader. -/
def foldRecord (job : Masks.Job) (l : Layer) (d : Seed) :=
  let p := restrictions job l d
  let q := quad l p
  let claim := Ext.dot (l.claims.take 32) (Whir.powers (lane d) 32)
  p ++ DensePackets.pack [claim,evalQuad q Ext.zero,evalQuad q Ext.one,evalQuad q Whir.half]

theorem fold_record (job : Masks.Job) (l : Layer) (d : Seed) :
    (foldRecord job l d).length = 36 ∧
    (foldRecord job l d).take 12 = restrictions job l d := by
  dsimp only [foldRecord]
  constructor
  · rw [List.length_append,restriction_size,DensePackets.length]
    all_goals rfl
  · exact List.take_left' (restriction_size job l d)

theorem message_size (l : Layer) (p : Words) : (message l p).length = 18 := by
  rw [message,DenseParabola.packet,DensePackets.length]
  all_goals rfl

def coefficients (job : Masks.Job) (d s : Seed) :=
  DenseEvalPairs.hostBuffer job (lane d) (lane s) 23

def commit (cs : List Elem) : Words :=
  let xs := FoldCap.buffers cs.toArray
  DenseCanopy.cap (FoldCap.leaf xs) 16

def sample (cs : List Elem) (o : Seed) : Words := Ext.toList (Ext.horner cs (lane o))

theorem commit_eq (job : Masks.Job) (d s : Seed) :
    commit (coefficients job d s) =
      DenseQueryCall.cap (DenseMixing.mix job (lane d)) s concrete :=
  FoldCap.exact_cap job (lane d) s

theorem sample_eq (job : Masks.Job) (d s o : Seed) :
    sample (coefficients job d s) o =
    Ext.toList (DenseOutside.value (DenseMixing.mix job (lane d)) (lane s) o) := by
  rw [sample,coefficients,DenseEvalPairs.host_buffer,DenseOutside.value]
  all_goals rfl

theorem commit_size (cs : List Elem) : (commit cs).length = 128 :=
  DenseCanopy.length (FoldCap.leaf (FoldCap.buffers cs.toArray)) 16

theorem sample_size (cs : List Elem) (o : Seed) : (sample cs o).length = 6 := by
  rw [sample,Ext.toList,List.length_ofFn]

/-! The computation below has no parameters for the four seeds,
digests or target answers. Keep its expected requests so a caller can
compare them with the four actual occurrences. -/

structure Issued where
  batch : Input
  fold : Input
  outside : Input
  query : Input
  record : Words
  cap : Words
  value : Words
  packet : DenseSqueeze.Packet

def issue (job : Masks.Job) (l : Layer) (n : Nonces) : Issued :=
  let b : Input := ⟨l.seed,11⟩
  let d := pay b n.batch
  let recd := foldRecord job l d
  let f : Input := ⟨Blake.hashes.chain d (message l recd),7⟩
  let s := pay f n.fold
  let poly := coefficients job d s
  let cap := commit poly
  let o := DenseOutside.work s cap
  let t := pay o n.outside
  let val := sample poly t
  let q := DenseRace.spec (Blake.hashes.chain t val)
  ⟨b,f,o,q,recd,cap,val,DenseSqueeze.packet concrete n.query (pay q n.query)⟩

/-- Local equations for a generated call. These are consequences of
the producer and are never fields of an external capture. -/
structure Wiring (job : Masks.Job) (l : Layer) (n : Nonces) (a : Issued) : Prop where
  first : a.batch = ⟨l.seed,11⟩
  record : a.record = foldRecord job l (pay a.batch n.batch)
  second : a.fold = ⟨Blake.hashes.chain (pay a.batch n.batch) (message l a.record),7⟩
  cap : a.cap = commit (coefficients job (pay a.batch n.batch) (pay a.fold n.fold))
  third : a.outside = DenseOutside.work (pay a.fold n.fold) a.cap
  value : a.value = sample (coefficients job (pay a.batch n.batch) (pay a.fold n.fold))
    (pay a.outside n.outside)
  fourth : a.query = DenseRace.spec (Blake.hashes.chain (pay a.outside n.outside) a.value)
  packet : a.packet = DenseSqueeze.packet concrete n.query (pay a.query n.query)

theorem wiring (job : Masks.Job) (l : Layer) (n : Nonces) :
    Wiring job l n (issue job l n) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def aligned (a : Issued) (d : Four) :=
  matchesInput d.batch a.batch && matchesInput d.fold a.fold &&
    matchesInput d.outside a.outside && matchesInput d.query a.query

def throughFold (script : Words) (l : Layer) (n : Nonces) (a : Issued) :=
  ((script ++ DenseQuerySender.nonce n.batch) ++ message l a.record) ++
    DenseQuerySender.nonce n.fold

def outsideFile (script : Words) (l : Layer) (n : Nonces) (a : Issued) :=
  ((throughFold script l n a ++ a.cap) ++ DenseQuerySender.nonce n.outside) ++ a.value

def archive (h : Front) (l : Layer) (n : Nonces) (a : Issued) : Archive :=
  ⟨h.out.sent,a.record,outsideFile h.out.sent l n a,Tree.paths h.leaves h.image a.packet⟩

theorem through_size {script : Words} (len : script.length = 9294)
    (l : Layer) (n : Nonces) (a : Issued) :
    (throughFold script l n a).length = 9316 := by
  simp only [throughFold,List.length_append,len,message_size,DenseQuerySender.nonce,
    List.length_cons,List.length_nil]

theorem slices {h : Front} {a : Issued} (len : h.out.sent.length = 9294)
    (cap : a.cap.length = 128) (val : a.value.length = 6) (l : Layer) (n : Nonces) :
    let g := archive h l n a
    g.outside.length = 9452 ∧ g.cap = a.cap ∧ g.value = a.value := by
  let pre := throughFold h.out.sent l n a
  let head := (pre ++ a.cap) ++ DenseQuerySender.nonce n.outside
  have sz : pre.length = 9316 := through_size len l n a
  have total : head.length = 9446 := by
    rw [show head = (pre ++ a.cap) ++ DenseQuerySender.nonce n.outside from rfl,
      List.length_append,List.length_append,sz,cap]
    all_goals rfl
  intro g
  change (head ++ a.value).length = 9452 ∧ ((head ++ a.value).drop 9316).take 128 = a.cap ∧
    ((head ++ a.value).drop 9446).take 6 = a.value
  refine ⟨by rw [List.length_append,total,val],?_,?_⟩
  · unfold head
    rw [List.append_assoc (pre ++ a.cap),List.append_assoc pre,List.drop_left' sz,
      List.take_left' cap]
  · rw [List.drop_left' total,List.take_of_length_le val.le]

/-- No branch is supplied by the archive reader. Compute each one
from the same initial image used by the GKR seed. -/
theorem paths (jobs : Masks.Jobs) (tops e : Words) (l : Layer) (n : Nonces) (a : Issued) :
    let h := beginRun (jobs 6) tops e
    let g := archive h l n a
    g.paths.length = 328*224 ∧
    g.full = a.packet.order.map (DenseSupply.branch (DenseAffineBase.leaves jobs)) ∧
    DenseSupply.check h.image.cap a.packet.order g.full = true := by
  have width : ∀ i, (DenseAffineBase.leaves jobs i).length = 64 :=
    DenseGather.width (DenseSerialFFT.columns jobs)
  dsimp only [archive,Archive.full,beginRun]
  rw [BaseFFT.leaves_eq]
  exact ⟨Tree.path_size (DenseAffineBase.leaves jobs) a.packet width,
    Tree.paths_eq (DenseAffineBase.leaves jobs) a.packet width,
    Tree.checked (DenseAffineBase.leaves jobs) a.packet width⟩

structure Admitted (d : Four) : Prop where
  batch : DenseControl.Authorized d.batch
  fold : DenseControl.Authorized d.fold
  outside : DenseControl.Authorized d.outside
  query : DenseControl.Authorized d.query

variable {d : Four} {a : Issued}

theorem admitted {c : DenseRegisteredPrior.Capture} {u : Fold} {s : Session}
    {js : List Job} {os : List Observation} {stop : State}
    (checked : Checked c u s js os stop) (loc : locate js = some d) : Admitted d := by
  have auth := DenseControl.admitted checked.plan checked.steps checked.done
  obtain ⟨b,f,o,q⟩ := DensePriorReadback.positions loc
  exact ⟨auth _ (List.mem_of_getElem? b),auth _ (List.mem_of_getElem? f),
    auth _ (List.mem_of_getElem? o),auth _ (List.mem_of_getElem? q)⟩

theorem replies (auth : Admitted d) (ok : aligned a d = true) :
    pay a.batch (nonces d).batch = DensePriorReadback.reply d.batch ∧
    pay a.fold (nonces d).fold = DensePriorReadback.reply d.fold ∧
    pay a.outside (nonces d).outside = DensePriorReadback.reply d.outside ∧
    pay a.query (nonces d).query = DensePriorReadback.reply d.query := by
  simp only [aligned,Bool.and_eq_true_iff,matches_iff] at ok
  exact ⟨actual_reply auth.batch ok.1.1.1,actual_reply auth.fold ok.1.1.2,
    actual_reply auth.outside ok.1.2,actual_reply auth.query ok.2⟩

/-- Algebraic extraction independent of the transcript matcher. -/
theorem derived (jobs : Masks.Jobs) (l : Layer) (auth : Admitted d)
    (ok : aligned (issue (jobs 6) l (nonces d)) d = true) :
    let z := issue (jobs 6) l (nonces d)
    z.record = foldRecord (jobs 6) l (DensePriorReadback.reply d.batch) ∧
    z.cap = commit (coefficients (jobs 6)
      (DensePriorReadback.reply d.batch) (DensePriorReadback.reply d.fold)) ∧
    z.value = sample (coefficients (jobs 6)
      (DensePriorReadback.reply d.batch) (DensePriorReadback.reply d.fold)) (DensePriorReadback.reply d.outside) ∧
    z.packet = query d ∧
    input d.batch = ⟨l.seed,11⟩ ∧
    input d.fold = ⟨Blake.hashes.chain (DensePriorReadback.reply d.batch) (message l z.record),7⟩ ∧
    input d.outside = DenseOutside.work (DensePriorReadback.reply d.fold) z.cap ∧
    input d.query = DenseRace.spec (Blake.hashes.chain (DensePriorReadback.reply d.outside) z.value) := by
  intro z
  change aligned z d = true at ok
  have h : Wiring (jobs 6) l (nonces d) z := wiring (jobs 6) l (nonces d)
  obtain ⟨b,f,o,q⟩ := replies (a := z) auth ok
  simp only [aligned,Bool.and_eq_true_iff,matches_iff] at ok
  refine ⟨?_,?_,?_,?_,ok.1.1.1.trans h.first,?_,?_,?_⟩
  · exact h.record.trans (congrArg (foldRecord (jobs 6) l) b)
  · rw [h.cap,b,f]
  · rw [h.value,b,f,o]
  · rewrite [h.packet,q]
    rfl
  · rw [ok.1.1.2,h.second,b]
  · rw [ok.1.2,h.third,f]
  · rw [ok.2,h.fourth,o]

attribute [local irreducible] issue coefficients commit sample foldRecord message pay
attribute [local irreducible] DenseSqueeze.packet DenseEvalPairs.priorSample
attribute [local irreducible] DenseMixing.mix DenseQueryCall.cap

def made (job : Masks.Job) (tops e : Words) (l : Layer) (n : Nonces) :=
  archive (beginRun job tops e) l n (issue job l n)

structure Certified (jobs : Masks.Jobs) (v : View) (e : Words) (d : Four) (g : Archive) : Prop where
  src : Source jobs g d v e
  earlier : checkEarlier (jobs 6) g d v e = true
  sized : DensePriorReadback.sized g = true
  agrees : compatible g d (receipt g d v e) = true
  supplied : DenseSupply.check (g.view v).init (query d).order g.full = true
  prior : g.outside = DensePriorReadback.priorWords g (receipt g d v e)

theorem certify (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (state : (beginRun (jobs 6) v.tops e).out.status = .ready l) (auth : Admitted d)
    (ok : aligned (issue (jobs 6) l (nonces d)) d = true) :
    Certified jobs v e d (made (jobs 6) v.tops e l (nonces d)) := by
  let h := beginRun (jobs 6) v.tops e
  let z := issue (jobs 6) l (nonces d)
  let g := archive h l (nonces d) z
  let r := receipt g d v e
  change Certified jobs v e d g
  obtain ⟨len,point,head,recov⟩ := ready (jobs := jobs) (v := v) (e := e) (l := l) top eight state
  obtain ⟨recEq,capEq,valEq,pktEq,batch,fold,outside,last⟩ := derived jobs l auth ok
  change (h.out.sent.drop 8).take 128 = (baseView jobs v).init at head
  change z.cap = commit (coefficients (jobs 6)
    (DensePriorReadback.reply d.batch) (DensePriorReadback.reply d.fold)) at capEq
  change z.value = sample (coefficients (jobs 6)
    (DensePriorReadback.reply d.batch) (DensePriorReadback.reply d.fold))
    (DensePriorReadback.reply d.outside) at valEq
  change z.packet = query d at pktEq
  have view : g.view v = baseView jobs v := by
    change {v with init := (h.out.sent.drop 8).take 128} = _
    rewrite [head]
    rfl
  have layer : r.l = l := by
    change DensePrefixOnly.recover (g.view v) e h.out.sent = l
    rw [view]
    exact recov
  have capLen : z.cap.length = 128 := by rw [capEq,commit_size]
  have valLen : z.value.length = 6 := by rw [valEq,sample_size]
  obtain ⟨ol,cap,val⟩ := slices (h := h) (a := z) len capLen valLen l (nonces d)
  obtain ⟨pl,full,good⟩ := paths jobs v.tops e l (nonces d) z
  change g.cap = z.cap at cap
  change g.value = z.value at val
  have recd : g.foldInput = foldRecord (jobs 6) l (DensePriorReadback.reply d.batch) := recEq
  have data : g.foldInput.length = 36 ∧
      g.foldInput.take 12 = restrictions (jobs 6) l (DensePriorReadback.reply d.batch) := by
    rw [recd]
    exact fold_record (jobs 6) l (DensePriorReadback.reply d.batch)
  have early : DensePriorReadback.early g r = message l z.record := by
    rewrite [DensePriorReadback.early,layer,message,quad]
    rfl
  have sampleAt : g.value = Ext.toList (DenseOutside.value (DenseSavedCall.mix jobs r)
      (DenseBatch.gamma r.s) r.b) := by
    rewrite [val,valEq,sample_eq]
    rfl
  have source : Source jobs g d v e := by
    refine ⟨congrArg DenseStages.Output.sent (script_run jobs v e),?_,?_⟩
    · change g.cap = DenseQueryCall.cap (DenseSavedCall.mix jobs r) r.s concrete
      rewrite [cap,capEq,commit_eq]
      rfl
    · exact full.trans (congrArg (fun p : DenseSqueeze.Packet =>
        p.order.map (DenseSupply.branch (DenseAffineBase.leaves jobs))) pktEq)
  have earlier : checkEarlier (jobs 6) g d v e = true := by
    dsimp only [checkEarlier]
    rw [decide_eq_true_eq]
    refine ⟨?_,data.1,?_,sampleAt.trans (DenseEvalPairs.prior_sample jobs r).symm⟩
    · change r.l.point.length = 24
      rw [layer]
      exact point
    · have pair (u : DenseSignal.Result) :
          DenseEvalPairs.priorPair (jobs 6) u = restrictions (jobs 6) u.l u.d := rfl
      have eq := pair r
      rw [layer] at eq
      exact data.2.trans eq.symm
  have sized : DensePriorReadback.sized g = true := by
    simp only [DensePriorReadback.sized,Bool.and_eq_true_iff,beq_iff_eq]
    exact ⟨⟨⟨len,data.1⟩,ol⟩,pl⟩
  have valid : compatible g d r = true := by
    simp only [compatible,Bool.and_eq_true_iff,matches_iff]
    rw [layer,early,cap,val]
    exact ⟨⟨⟨batch,fold⟩,outside⟩,last⟩
  refine ⟨source,earlier,sized,valid,?_,?_⟩
  · rw [view,← Tree.init_eq jobs v,← pktEq]
    have eq : h.image = Tree.image (DenseAffineBase.leaves jobs) :=
      congrArg Tree.image (BaseFFT.leaves_eq jobs)
    rw [← eq]
    exact good
  · change g.outside = DensePriorReadback.priorWords g r
    rewrite [DensePriorReadback.priorWords,early,cap,val]
    rfl

/-! A stopped GKR run returns its unmodified prefix and the precise halt.
On a ready run, check the seed and width of each original job before
associating any archive. No success bit is inferred from file names. -/

inductive Outcome where
  | halted (posted : Words) (remaining : Nat) (why : DenseCubic.Halt)
  | unaligned (posted : Words) (requests : Issued)
  | built (g : Archive)

def produce (job : Masks.Job) (tops e : Words) (d : Four) : Outcome :=
  let h := beginRun job tops e
  match h.out.status with
  | .stopped n why => .halted h.out.sent n why
  | .ready layer =>
    let z := issue job layer (nonces d)
    if aligned z d then .built (archive h layer (nonces d) z)
    else .unaligned h.out.sent z

theorem halt {job : Masks.Job} {tops : Words} {n : Nat} {why : DenseCubic.Halt}
    (stop : (beginRun job tops e).out.status = .stopped n why) :
    produce job tops e d = .halted (beginRun job tops e).out.sent n why := by
  simp only [produce,stop]

theorem built {g : Archive} (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (auth : Admitted d) (got : produce (jobs 6) v.tops e d = .built g) :
    Certified jobs v e d g := by
  cases state : (beginRun (jobs 6) v.tops e).out.status with
  | stopped n why => rw [halt state] at got; contradiction
  | ready layer =>
    simp only [produce,state] at got
    split at got
    · next ok =>
      cases got
      exact certify (jobs := jobs) (v := v) top eight state auth ok
    · contradiction

theorem failed_input (z : Issued) (d : Four) :
    aligned z d = false ↔
      input d.batch ≠ z.batch ∨ input d.fold ≠ z.fold ∨
      input d.outside ≠ z.outside ∨ input d.query ≠ z.query := by
  classical
  have neg (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
  rw [neg]
  simp only [aligned,Bool.and_eq_true_iff,matches_iff]
  tauto

/-! Necessity. There is no hypothesis about a second archive. In the
reverse direction only, a successful source test recovers the submitted
slots. Serial uniqueness at widths 11, 7, 11 then forces our inputs.
The last slot is an occurrence, with no serial search at width 21. -/

attribute [local irreducible] DenseJournal.search DenseContest.search DenseProposal.produce
attribute [local irreducible] DenseRegisteredPrior.Capture.sourceOK
attribute [local irreducible] DenseRegisteredPrior.Capture.wordsOK DenseBatchPosting.budget
attribute [local irreducible] DenseKeptWire.wire DensePriorReadback.rebuild DensePriorReadback.associate

theorem fold_message (jobs : Masks.Jobs) (v : View) (e : Words) (z : DenseSignal.Result) :
    message z.l (foldRecord (jobs 6) z.l z.d) = DenseProposal.packet
      (DenseSavedCall.mix jobs z) (DenseSavedCall.start (baseView jobs v) e z) := by
  let p := foldRecord (jobs 6) z.l z.d
  have pair : p.take 12 =
      DensePriorReadback.pairWords (DenseSavedCall.mix jobs z) z.l.point.tail :=
    (fold_record (jobs 6) z.l z.d).2.trans (DenseEvalPairs.prior_pair jobs z)
  have read := DensePriorReadback.pair_read (DenseSavedCall.mix jobs z) z.l.point.tail (p.drop 12)
  rw [← pair,List.take_append_drop] at read
  change message z.l p = _
  rewrite [message,quad,DensePriorReadback.pair_term read]
  rfl

variable {u : Fold} {s : Session} {js : List Job} {os : List Observation} {stop : State}
variable {c : DenseRegisteredPrior.Capture} {g : Archive}

theorem requests (jobs : Masks.Jobs) (v : View) (e : Words) (z : DenseSignal.Result)
    (auth : Admitted d)
    (one : input d.batch = DenseBatchPosting.second z)
    (two : input d.fold = DenseBatchPosting.third (DenseRegisteredPrior.setup jobs v e) concrete z)
    (three : input d.outside =
      DenseBatchPosting.fourth (DenseRegisteredPrior.setup jobs v e) concrete z)
    (four : input d.query = DenseSavedCall.spec jobs z)
    (bd : DensePriorReadback.reply d.batch = z.d) (fs : DensePriorReadback.reply d.fold = z.s)
    (ob : DensePriorReadback.reply d.outside = z.b) :
    aligned (issue (jobs 6) z.l (nonces d)) d = true := by
  let r := issue (jobs 6) z.l (nonces d)
  have h : Wiring (jobs 6) z.l (nonces d) r := wiring (jobs 6) z.l (nonces d)
  have b : input d.batch = r.batch := one.trans h.first.symm
  have db : pay r.batch (nonces d).batch = z.d := (actual_reply auth.batch b).trans bd
  have f : input d.fold = r.fold := by
    rw [h.second,h.record,db,fold_message jobs v e z]
    exact two
  have sf : pay r.fold (nonces d).fold = z.s := (actual_reply auth.fold f).trans fs
  have o : input d.outside = r.outside := by
    rw [h.third,h.cap,db,sf,commit_eq]
    exact three
  have bo : pay r.outside (nonces d).outside = z.b := (actual_reply auth.outside o).trans ob
  have q : input d.query = r.query := by
    rw [h.fourth,h.value,db,sf,bo,sample_eq]
    exact four
  simp only [aligned,Bool.and_eq_true_iff,matches_iff]
  exact ⟨⟨⟨b,f⟩,o⟩,q⟩

theorem necessary (checked : Checked c u s js os stop) (loc : locate js = some d)
    {pol : DenseContest.Policy} (src : c.sourceOK jobs pol (App.parse c.owner) = true) :
    ∃ l, (beginRun (jobs 6) (App.parse c.owner).tops c.e).out.status = .ready l ∧
      aligned (issue (jobs 6) l (nonces d)) d = true := by
  let v := App.parse c.owner
  let b := DenseRegisteredPrior.setup jobs v c.e
  have eight : v.tops.length = 8 := (DenseGkrPosted.front_room checked.verified.front).1
  obtain ⟨view,front,large⟩ := DenseRegisteredPrior.source_fields checked.verified src
  obtain ⟨_,hit⟩ := (DenseRegisteredPrior.issued_iff checked.top eight).mpr large
  obtain ⟨z,n,y,win,_⟩ := DenseIssuedRun.iff_issued.mp hit
  obtain ⟨one,two,three,four⟩ :=
    DensePriorReadback.recover_slots checked loc v view checked.top eight front win
  obtain ⟨hb,hf,ho,_⟩ := DensePriorReadback.positions loc
  have first : (winner d.batch,DensePriorReadback.reply d.batch) = (z.n,z.d) :=
    Option.some.inj ((DensePriorReadback.serial checked hb (cfg := DenseBatchPosting.second z)
      (by decide : 11 ≤ 16) one).symm.trans win.batch)
  have second : (winner d.fold,DensePriorReadback.reply d.fold) = (z.k,z.s) :=
    Option.some.inj ((DensePriorReadback.serial checked hf (cfg := DenseBatchPosting.third b concrete z)
      (by decide : 7 ≤ 16) two).symm.trans win.fold)
  have third : (winner d.outside,DensePriorReadback.reply d.outside) = (z.i,z.b) :=
    Option.some.inj ((DensePriorReadback.serial checked ho (cfg := DenseBatchPosting.fourth b concrete z)
      (by decide : 11 ≤ 16) three).symm.trans win.outside)
  refine ⟨z.l,?_,requests jobs v c.e z (admitted checked loc) one two three four
    (congrArg Prod.snd first) (congrArg Prod.snd second) (congrArg Prod.snd third)⟩
  rw [launch jobs (App.parse c.owner) c.e]
  exact win.ready

theorem generated_wire (checked : Checked c u s js os stop) (loc : locate js = some d)
    (got : produce (jobs 6) (App.parse c.owner).tops c.e d = .built g)
    (t : Nat) (policy : DenseCaller.Policy) :
    rebuild g d (App.parse c.owner) c.e =
      some (DenseKeptWire.wire jobs (DensePriorReadback.contest t policy) (App.parse c.owner) c.e) := by
  have cert := built (jobs := jobs) (v := App.parse c.owner) checked.top
    (DenseGkrPosted.front_room checked.verified.front).1 (admitted checked loc) got
  exact DensePriorReadback.can_rebuild checked loc (DenseEvalPairs.origin cert.src cert.earlier)
    cert.sized cert.agrees t policy

/-! Only this final comparison may read the submitted prefix. -/

variable {x : ActionReadback.Data} {bs : ActionReadback.Bytes}

def decision (job : Masks.Job) (x : ActionReadback.Data) (d : Four) : Bool :=
  match produce job (App.parse x.owner).tops x.challenges d with
  | .built g => decide (associate x g d = some true)
  | _ => false

theorem decided (job : Masks.Job) :
    decision job x d = true ↔
    ∃ g, produce job (App.parse x.owner).tops x.challenges d = .built g ∧
      associate x g d = some true := by
  unfold decision
  cases produce job (App.parse x.owner).tops x.challenges d <;> simp

theorem decision_iff (checked : Checked (capture x bs) u s js os stop)
    (loc : locate js = some d) (t : Nat) (policy : DenseCaller.Policy) :
    decision (jobs 6) x d = true ↔
      (capture x bs).sourceOK jobs (DensePriorReadback.contest t policy) (App.parse x.owner) = true := by
  have matchAt (g : Archive)
      (got : produce (jobs 6) (App.parse x.owner).tops x.challenges d = .built g) :
      associate x g d = some true ↔
        (capture x bs).sourceOK jobs (DensePriorReadback.contest t policy) (App.parse x.owner) = true := by
    have cert := built (jobs := jobs) (v := App.parse x.owner) checked.top
      (DenseGkrPosted.front_room checked.verified.front).1 (admitted checked loc) got
    exact DensePriorReadback.association_iff checked loc
      (DenseEvalPairs.origin cert.src cert.earlier) cert.sized t policy
  rw [decided]
  constructor
  · rintro ⟨g,got,ok⟩
    exact (matchAt g got).mp ok
  · intro src
    obtain ⟨l,state,ok⟩ := necessary checked loc src
    change (beginRun (jobs 6) (App.parse x.owner).tops x.challenges).out.status = .ready l at state
    let g := made (jobs 6) (App.parse x.owner).tops x.challenges l (nonces d)
    have got : produce (jobs 6) (App.parse x.owner).tops x.challenges d = .built g := by
      unfold g made
      simp only [produce,state,ok,↓reduceIte]
    exact ⟨g,got,(matchAt g got).mpr src⟩

/-! A stand-alone wire producer. This is a function of one masked job,
the two public vectors and four nonce numbers only. The statuses and
requests in produce are retained for diagnosis. A raw serialization
alone is never evidence of authorization or of a successful search. -/

def packWire (g : Archive) (n : Nonces) (p : DenseSqueeze.Packet) : Option Words := do
  let data ← DensePruning.emit p.order g.full []
  return g.outside ++ DenseQuerySender.nonce n.query ++ data

def serialize (job : Masks.Job) (tops e : Words) (n : Nonces) : Option Words :=
  let h := beginRun job tops e
  match h.out.status with
  | .stopped _ _ => none
  | .ready l =>
    let z := issue job l n
    packWire (archive h l n z) n z.packet

theorem packed (cert : Certified jobs v e d g) :
    packWire g (nonces d) (query d) = rebuild g d v e := by
  have sizes := cert.sized
  unfold DensePriorReadback.sized at sizes
  simp only [rebuild,sizes,cert.agrees,cert.supplied,guard,↓reduceIte,Bind.bind,
    Option.bind_some,pure]
  rewrite [packWire,cert.prior]
  rfl

theorem serialize_eq (checked : Checked c u s js os stop) (loc : locate js = some d)
    (got : produce (jobs 6) (App.parse c.owner).tops c.e d = .built g) :
    serialize (jobs 6) (App.parse c.owner).tops c.e (nonces d) = rebuild g d (App.parse c.owner) c.e := by
  have auth := admitted checked loc
  have cert := built (jobs := jobs) (v := App.parse c.owner) checked.top
    (DenseGkrPosted.front_room checked.verified.front).1 auth got
  rw [← packed cert]
  cases state : (beginRun (jobs 6) (App.parse c.owner).tops c.e).out.status with
  | stopped n why => rw [halt state] at got; contradiction
  | ready l =>
    simp only [produce,state] at got
    split at got
    · next ok =>
      cases got
      have packet : (issue (jobs 6) l (nonces d)).packet = query d :=
        (derived jobs l auth ok).2.2.2.1
      simp only [serialize,state,packet]
    · contradiction

theorem pure_wire (checked : Checked c u s js os stop) (loc : locate js = some d)
    (got : produce (jobs 6) (App.parse c.owner).tops c.e d = .built g)
    (t : Nat) (policy : DenseCaller.Policy) :
    serialize (jobs 6) (App.parse c.owner).tops c.e (nonces d) =
      some (DenseKeptWire.wire jobs (DensePriorReadback.contest t policy) (App.parse c.owner) c.e) :=
  (serialize_eq (jobs := jobs) checked loc got).trans (generated_wire (jobs := jobs) checked loc got t policy)

/-! Reuse the full action and physical stream reader. Schedule
agreement remains a separate antecedent, also on a positive decision. -/

open DensePhysicalPrefix (Arbiter)
open DensePhysicalStream (Audit)
open DensePriorReadback (evaluationFile predict compareSix)
attribute [local irreducible] DenseRegisteredPrior.run DenseNextCommit.run DensePhysicalPrefix.run
attribute [local irreducible] DenseControl.expose DensePriorReadback.predict DensePriorReadback.compareSix
attribute [local irreducible] DenseEvalPairs.produce DenseEvalPairs.forecast
variable {arb : Arbiter} {p : ActionReadback.Prepared}
variable {reader : ObservationWire.Stream} {audit : Audit} {es : List ConcreteActions.Event}

theorem registered (m : Nat) (space : 192 ≤ m+10)
    (meas : DensePriorReadback.Measured arb x p bs reader audit es os)
    (loc : DensePriorReadback.locate p.jobs = some d)
    (yes : decision (jobs 6) x d = true) :
    ∃ g, produce (jobs 6) (App.parse x.owner).tops x.challenges d = .built g ∧
      Certified jobs (App.parse x.owner) x.challenges d g ∧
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
      let ws := DenseEvalPairs.produce (jobs 6) v x.challenges saved
      ws = evaluationFile (DenseNextCommit.column s jobs) s.post ∧
      DenseEvalPairs.forecast (jobs 6) v x.challenges saved = msg.coeffs ∧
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
  obtain ⟨g,got,test⟩ := (decided (x := x) (d := d) (jobs 6)).mp yes
  obtain ⟨_,checked⟩ := DenseRegisteredPrior.inspect meas.inspected
  have cert := built (jobs := jobs) (v := App.parse x.owner) checked.top
    (DenseGkrPosted.front_room checked.verified.front).1 (admitted checked loc) got
  exact ⟨g,got,cert,DenseEvalPairs.registered m space meas loc cert.src cert.earlier test⟩


/-! Read the four occurrences from the component event stream alone.
The report carries a seed, width, lane counts, per-lane hits and a u64
winner. Recompute the digest. Reading a report does not validate it.
The full starts, events and worker stream remain with Checked. -/

open Observed (Event)
open NC4.Sparse (Byte bytesOf)
attribute [local irreducible] EventWire.decode EventWire.checkPair

def report (es : List Event) (k : Nat) : Option Job := do
  let Observed.Event.search pre bits counts hits n ← es[2*k+1]? | none
  let lo := DenseDispatch.low n.toNat
  let hi := DenseDispatch.high n.toNat
  let seed : Seed := ⟨pre.toArray⟩
  return ⟨⟨pre,lo,hi,bits⟩,seed,counts,hits,List.ofFn (Statement.workSeed seed lo hi)⟩

def reports (raw : List Byte) : Option Four := do
  let es ← EventWire.decode raw
  let b ← report es 1
  let f ← report es 2
  let o ← report es 3
  let q ← report es 4
  return ⟨b,f,o,q⟩

theorem report_at {st ev : List Byte} {f : DenseWhir.State} {es : List Event}
    (plan : DenseWorkers.inputs f st ev = some js) (read : EventWire.decode ev = some es)
    {k : Nat} {j : Job} (pos : js[k]? = some j) : report es k = some j := by
  obtain ⟨_,_,_,_,rs,ys,log,_,_,atPos⟩ := DenseWorkers.inputs_index plan
  have eq : ys = es := Option.some.inj
    ((EventWire.decode_iff.mpr (EventWire.checkPair_iff.mp log).1).symm.trans read)
  subst ys
  obtain ⟨⟨seed,digest,pre,bits,n,entry⟩,r,a,b,_,_,atB,ok⟩ := atPos k j pos
  have same := Option.some.inj (atB.symm.trans entry)
  subst b
  simp only [DenseWhir.recordOK,decide_eq_true_eq] at ok
  obtain ⟨_,nonce,_,hp,hb,_⟩ := ok
  obtain ⟨lo,hi⟩ := (SuffixWire.nonce_iff _ _ _).mp nonce.symm
  change DenseDispatch.low n.toNat = j.key.lo at lo
  change DenseDispatch.high n.toNat = j.key.hi at hi
  simp only [report,entry,Bind.bind,Option.bind_some,pure,lo,hi,hp,hb]
  rw [← seed,← digest]

theorem reports_eq {st ev : List Byte} {f : DenseWhir.State}
    (plan : DenseWorkers.inputs f st ev = some js) (loc : locate js = some d) :
    reports ev = some d := by
  obtain ⟨_,_,_,_,rs,es,log,_⟩ := DenseWorkers.inputs_index plan
  have read := EventWire.decode_iff.mpr (EventWire.checkPair_iff.mp log).1
  obtain ⟨b,f,o,q⟩ := DensePriorReadback.positions loc
  simp only [reports,read,Bind.bind,Option.bind_some,report_at plan read b,
    report_at plan read f,report_at plan read o,report_at plan read q,pure]

theorem occurrences (checked : Checked c u s js os stop) (loc : locate js = some d) :
    reports c.ev = some d ∧
    (∃! i, DenseWinners.Occurs os 1 d.batch i) ∧
    (∃! i, DenseWinners.Occurs os 2 d.fold i) ∧
    (∃! i, DenseWinners.Occurs os 3 d.outside i) ∧
    (∃! i, DenseWinners.Occurs os 4 d.query i) := by
  obtain ⟨b,f,o,q⟩ := DensePriorReadback.positions loc
  exact ⟨reports_eq checked.plan loc,DenseWinners.once checked.plan checked.steps checked.done b,
    DenseWinners.once checked.plan checked.steps checked.done f,
    DenseWinners.once checked.plan checked.steps checked.done o,
    DenseWinners.once checked.plan checked.steps checked.done q⟩

def fromEvents (job : Masks.Job) (tops e : Words) (ev : List Byte) : Option Outcome :=
  (reports ev).map (produce job tops e)

theorem from_events (checked : Checked c u s js os stop) (loc : locate js = some d)
    (job : Masks.Job) (tops e : Words) :
    fromEvents job tops e c.ev = some (produce job tops e d) := by
  rw [fromEvents,reports_eq checked.plan loc,Option.map_some]


def fifth (ev : List Byte) : Option Nat := do
  let rows ← EventWire.decode ev
  let q ← report rows 4
  return winner q

theorem fifth_eq (checked : Checked c u s js os stop) (loc : locate js = some d) :
    fifth c.ev = some (winner d.query) := by
  obtain ⟨_,_,_,_,rs,rows,log,_⟩ := DenseWorkers.inputs_index checked.plan
  have read := EventWire.decode_iff.mpr (EventWire.checkPair_iff.mp log).1
  have hit := report_at checked.plan read (DensePriorReadback.positions loc).2.2.2
  simp only [fifth,read,hit,Bind.bind,Option.bind_some,pure]


/-! A causal file cut. For a component stream with a verified plan,
the first ten events end at exactly 155 words. Decode that prefix
alone. No sixth verification or subsequent report is consulted. -/

def eventCost (bits : Nat) := 25 + 5 * (if bits ≤ 16 then 1 else 2)

theorem event_size (n : Nat) {i : Nat} {ws : List DenseWhir.Work}
    {rs : List Observed.StartRow} {rows : List Event}
    (linked : DenseWhir.linked i ws rs rows = true) (fit : rows.all EventWire.fits = true) :
    (EventWire.stream (rows.take (2*n))).length =
      (((ws.map DenseWhir.Work.bits).take n).map eventCost).sum := by
  induction n generalizing i ws rs rows with
  | zero => simp [EventWire.stream]
  | succ n ih =>
    cases ws with
    | nil =>
      have short : rows.length = 0 := (DenseWhir.linked_at linked).2.1
      have empty := List.length_eq_zero_iff.mp short
      simp [empty,EventWire.stream]
    | cons w ws =>
      cases rs with
      | nil => simp [DenseWhir.linked] at linked
      | cons r rs =>
        match rows with
        | [] | [_] => simp [DenseWhir.linked] at linked
        | a::b::rows =>
          simp only [DenseWhir.linked,Bool.and_eq_true] at linked
          simp only [List.all_cons,Bool.and_eq_true] at fit
          have tail := ih (i := i+1) (ws := ws) (rs := rs) (rows := rows) linked.2 fit.2.2
          have ok := linked.1
          have left := EventWire.record_width fit.1
          have right := EventWire.record_width fit.2.1
          cases b with
          | verification => simp [DenseWhir.recordOK] at ok
          | search seed bits counts hits nonce =>
            simp only [DenseWhir.recordOK,decide_eq_true_eq] at ok
            obtain ⟨_,_,verify,_,_,lanes,_⟩ := ok
            rw [verify,EventWire.width] at left
            rw [EventWire.width,lanes] at right
            rw [show 2*(n+1) = 2*n+1+1 by omega,List.take_succ_cons,List.take_succ_cons,
              List.map_cons,List.take_succ_cons,List.map_cons,List.sum_cons]
            unfold EventWire.stream at tail
            simp only [EventWire.stream,List.flatMap_cons]
            rw [List.length_append,List.length_append,verify,left,right,tail,eventCost]
            omega

theorem event_prefix {st ev : List Byte} {f : DenseWhir.State}
    (plan : DenseWorkers.inputs f st ev = some js) :
    ∃ rows, EventWire.decode ev = some rows ∧
      EventWire.decode (ev.take 620) = some (rows.take 10) ∧ (ev.take 620).length = 620 := by
  obtain ⟨done,link,_,_,rs,rows,log,_⟩ := DenseWorkers.inputs_index plan
  have read := EventWire.decode_iff.mpr (EventWire.checkPair_iff.mp log).1
  obtain ⟨fit,bytes⟩ := EventWire.encode_iff.mp (EventWire.decode_iff.mp read)
  have matchRows : DenseWhir.linked 0 f.history.reverse rs rows = true := by
    rw [DenseWhir.matchEvents,log] at link
    exact link
  have sizes := event_size 5 (i := 0) (ws := f.history.reverse) (rs := rs) (rows := rows)
    matchRows fit
  simp only [DenseWhir.finished,Bool.and_eq_true,beq_iff_eq] at done
  rw [done.2] at sizes
  have count : (EventWire.stream (rows.take 10)).length = 155 :=
    sizes.trans (by decide)
  have len : (bytesOf (EventWire.stream (rows.take 10))).length = 620 := by
    rw [DenseEvalPairs.byte_size,count]
  have split : ev = bytesOf (EventWire.stream (rows.take 10)) ++
      bytesOf (EventWire.stream (rows.drop 10)) := by
    rw [← bytes]
    unfold EventWire.stream bytesOf
    rw [← List.flatMap_append,← List.flatMap_append,List.take_append_drop]
  have cut : ev.take 620 = bytesOf (EventWire.stream (rows.take 10)) := by
    rw [split,List.take_left' len]
  have prefixFit : (rows.take 10).all EventWire.fits = true :=
    List.all_eq_true.mpr fun y mem => List.all_eq_true.mp fit y (List.mem_of_mem_take mem)
  refine ⟨rows,read,?_,?_⟩
  · rw [cut]
    exact EventWire.roundtrip prefixFit
  · rw [cut,len]

theorem first_reports (checked : Checked c u s js os stop) (loc : locate js = some d) :
    reports (c.ev.take 620) = some d ∧ fifth (c.ev.take 620) = some (winner d.query) := by
  obtain ⟨rows,read,cut,_⟩ := event_prefix checked.plan
  have same (k : Nat) (lt : 2*k+1 < 10) : report (rows.take 10) k = report rows k := by
    unfold report
    rw [List.getElem?_take_of_lt lt]
  constructor
  · rw [← reports_eq checked.plan loc]
    simp only [reports,cut,read,Bind.bind,Option.bind_some,same 1 (by decide),same 2 (by decide),
      same 3 (by decide),same 4 (by decide)]
  · rw [← fifth_eq checked loc]
    simp only [fifth,cut,read,Bind.bind,Option.bind_some,same 4 (by decide)]

def fromPrefix (job : Masks.Job) (tops e : Words) (ev : List Byte) : Option Outcome :=
  fromEvents job tops e (ev.take 620)

theorem prefix_result (checked : Checked c u s js os stop) (loc : locate js = some d)
    (job : Masks.Job) (tops e : Words) :
    fromPrefix job tops e c.ev = some (produce job tops e d) := by
  rw [fromPrefix,fromEvents,(first_reports checked loc).1,Option.map_some]

/-- The control reader and comparison use the submitted files. The producer
above has no access to the application proof, requests, actions or reads. -/
def review (job : Masks.Job) (x : ActionReadback.Data) : Option Bool :=
  (reports ((bytesOf x.events).take 620)).map (decision job x)

theorem reviewed (checked : Checked (capture x bs) u s js os stop)
    (loc : locate js = some d) (t : Nat) (policy : DenseCaller.Policy) :
    review (jobs 6) x =
      some ((capture x bs).sourceOK jobs (DensePriorReadback.contest t policy) (App.parse x.owner)) := by
  have found : reports ((bytesOf x.events).take 620) = some d := (first_reports checked loc).1
  rw [review,found,Option.map_some]
  exact congrArg some (Bool.eq_iff_iff.mpr
    (decision_iff (jobs := jobs) (x := x) (bs := bs) (d := d) checked loc t policy))

/-! Without the first three reports the *values* can still be generated
by the serial rule. This does not recover observations. The iteration
bound is the original exclusive limit, also on exhaustion. Never use
this rule for the two-worker query. -/

open NativeWorkSchedule (limit)
attribute [local irreducible] DenseSerial.passes

def seek (cfg : Input) : Nat → Nat → Option Nat
  | 0,_ => none
  | fuel+1,i => if DenseSerial.passes concrete cfg i then some i else seek cfg fuel (i+1)

theorem seek_hit {cfg : Input} {n : Nat} (fin : DenseSerial.EndAt concrete cfg n)
    (lt : n < limit) (fuel i : Nat) (le : i ≤ n) (room : n < i+fuel) :
    seek cfg fuel i = some n := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rcases Nat.lt_or_eq_of_le le with missed | eq
    · rw [seek,fin.missed i missed,ite_eq_right (by decide : ¬ false = true)]
      exact ih (i+1) missed (by omega)
    · subst i
      rw [seek,fin.hit lt,ite_eq_left rfl]

theorem seek_empty {cfg : Input} (fin : DenseSerial.EndAt concrete cfg limit)
    (fuel i : Nat) (endAt : i+fuel = limit) : seek cfg fuel i = none := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [seek,fin.missed i (by omega),ite_eq_right (by decide : ¬ false = true)]
    exact ih (i+1) (by omega)

def first (cfg : Input) := seek cfg limit 0

theorem serial_at (checked : Checked c u s js os stop) {k : Nat} {j : Job} {cfg : Input}
    (pos : js[k]? = some j) (small : cfg.bits ≤ 16) (same : input j = cfg) :
    first cfg = some (winner j) := by
  subst cfg
  obtain ⟨auth,order⟩ := DenseArrival.every checked.plan checked.steps checked.done j
    (List.mem_of_getElem? pos)
  exact seek_hit (cfg := input j) (n := winner j) (order small).1 auth.2.1 limit 0
    (Nat.zero_le (winner j)) (by rw [Nat.zero_add]; exact auth.2.1)

attribute [local irreducible] first

/-- Feed each winning nonce into its own request. Save the computed
cap and polynomial for the remainder of the same run. -/
def serialIssue (job : Masks.Job) (l : Layer) (qNonce : Nat) : Option (Nonces × Issued) := do
  let b : Input := ⟨l.seed,11⟩
  let nb ← first b
  let d := pay b nb
  let recd := foldRecord job l d
  let f : Input := ⟨Blake.hashes.chain d (message l recd),7⟩
  let nf ← first f
  let s := pay f nf
  let poly := coefficients job d s
  let cap := commit poly
  let o := DenseOutside.work s cap
  let no ← first o
  let t := pay o no
  let val := sample poly t
  let q := DenseRace.spec (Blake.hashes.chain t val)
  return (⟨nb,nf,no,qNonce⟩,⟨b,f,o,q,recd,cap,val,DenseSqueeze.packet concrete qNonce (pay q qNonce)⟩)

private theorem serial_bind {α : Type} (b : Input) (f : Nat → Input)
    (o : Nat → Nat → Input) (result : Nat → Nat → Nat → α)
    {nb nf no : Nat} (hb : first b = some nb)
    (hf : first (f nb) = some nf) (ho : first (o nb nf) = some no) :
    (do
      let i ← first b
      let j ← first (f i)
      let k ← first (o i j)
      pure (result i j k) : Option α) = some (result nb nf no) := by
  simp only [hb, Option.bind_eq_bind, Option.bind_some, hf, ho, pure]

private theorem serial_inputs (job : Masks.Job) (l : Layer) (ns : Nonces)
    (b : first (issue job l ns).batch = some ns.batch)
    (f : first (issue job l ns).fold = some ns.fold)
    (o : first (issue job l ns).outside = some ns.outside) :
    serialIssue job l ns.query = some (ns, issue job l ns) := by
  have composed := serial_bind (issue job l ns).batch
    (fun i => (issue job l {ns with batch := i}).fold)
    (fun i j => (issue job l {ns with batch := i, fold := j}).outside)
    (fun i j k =>
      let n : Nonces := ⟨i,j,k,ns.query⟩
      (n,issue job l n)) b f o
  unfold issue at composed ⊢
  exact composed

theorem serial_issue (checked : Checked c u s js os stop) (loc : locate js = some d)
    {job : Masks.Job} (ok : aligned (issue job l (nonces d)) d = true) :
    serialIssue job l (winner d.query) = some (nonces d,issue job l (nonces d)) := by
  let z := issue job l (nonces d)
  have h : Wiring job l (nonces d) z := wiring job l (nonces d)
  change aligned z d = true at ok
  obtain ⟨b,f,o,_⟩ := DensePriorReadback.positions loc
  simp only [aligned,Bool.and_eq_true_iff,matches_iff] at ok
  have e1 : first z.batch = some (nonces d).batch :=
    serial_at checked b (cfg := z.batch) (by rw [h.first]; exact (by decide : 11 ≤ 16)) ok.1.1.1
  have e2 : first z.fold = some (nonces d).fold :=
    serial_at checked f (cfg := z.fold) (by rw [h.second]; exact (by decide : 7 ≤ 16)) ok.1.1.2
  have e3 : first z.outside = some (nonces d).outside :=
    serial_at checked o (cfg := z.outside) (by rw [h.third]; exact (by decide : 11 ≤ 16)) ok.1.2
  exact serial_inputs job l (nonces d) e1 e2 e3

def oneNonce (job : Masks.Job) (tops e : Words) (qNonce : Nat) : Option Words :=
  let h := beginRun job tops e
  match h.out.status with
  | .stopped _ _ => none
  | .ready l => do
    let a ← serialIssue job l qNonce
    packWire (archive h l a.1 a.2) a.1 a.2.packet

theorem one_nonce (checked : Checked c u s js os stop) (loc : locate js = some d)
    {job : Masks.Job} {tops : Words} (got : produce job tops e d = .built g) :
    oneNonce job tops e (winner d.query) = serialize job tops e (nonces d) := by
  cases state : (beginRun job tops e).out.status with
  | stopped n why => rw [halt state] at got; contradiction
  | ready l =>
    simp only [produce,state] at got
    split at got
    · next ok =>
      simp only [oneNonce,serialize,state,
        serial_issue (job := job) (l := l) (d := d) checked loc ok,Bind.bind,Option.bind_some]
    · contradiction


/-! Erase the column header from computation. The metadata checks are
indispensable when identifying a capture. They are independent of the
actual functions which read stripes and produce the wire. -/

theorem same_reads {j k : Masks.Job} (eq : j.cols = k.cols) : j.read = k.read := by
  funext a i
  simp only [Masks.Job.read,Masks.Job.chunk,Masks.Job.col,eq]

theorem same_leaves {j k : Masks.Job} (eq : j.cols = k.cols) :
    BaseFFT.leaves j = BaseFFT.leaves k := by
  have src : BaseFFT.source j = BaseFFT.source k := by
    funext c i
    simp only [BaseFFT.source,same_reads eq]
  funext i
  unfold BaseFFT.leaves DenseGather.leafAt
  apply congrArg (fun f : Fin 64 → Word => List.ofFn f)
  funext c
  simp only [BaseFFT.columns,BaseFFT.cached,BaseFFT.sample,src]

theorem same_run {j k : Masks.Job} (eq : j.cols = k.cols) (v : View) (e : Words) :
    GkrRun.run j v e = GkrRun.run k v e := by
  have factors : DenseWindow.factorAt j = DenseWindow.factorAt k := by
    funext tops extra x a wr
    simp only [DenseWindow.factorAt,same_reads eq]
  have products : DenseWindow.column j = DenseWindow.column k := by
    funext tops extra wr x
    simp only [DenseWindow.column,factors]
  let a : DenseHierarchy.Job := ⟨j,v.tops,e⟩
  let b : DenseHierarchy.Job := ⟨k,v.tops,e⟩
  have gates : DenseHierarchy.window a = DenseHierarchy.window b := by
    funext i t bs
    simp only [a,b,DenseHierarchy.window,factors]
  have bottoms : DenseHierarchy.bottom a = DenseHierarchy.bottom b := by
    funext i t
    simp only [DenseHierarchy.bottom,gates]
  have read : a.source.read = b.source.read := same_reads eq
  have physical : DensePackets.physical a.source = DensePackets.physical b.source := by
    funext i bs
    simp only [DensePackets.physical,read]
  have terminal : DensePackets.terminal a.source = DensePackets.terminal b.source := by
    funext z
    simp only [DensePackets.terminal,physical]
  have std : DensePassage.complete a = DensePassage.complete b := by
    funext r
    simp only [DensePassage.complete,DensePassage.start,DensePassage.middle,DensePassage.endAt,
      DenseHierarchy.first,DenseHierarchy.second,DenseHierarchy.third,DenseHierarchy.upper,
      DenseHierarchy.middle,bottoms,terminal]
  unfold a b at std
  simp only [GkrRun.run,products,std]

theorem same_front {j k : Masks.Job} (eq : j.cols = k.cols) (tops e : Words) :
    beginRun j tops e = beginRun k tops e := by
  simp only [beginRun,same_leaves eq,same_run eq]

theorem same_fold {j k : Masks.Job} (eq : j.cols = k.cols) :
    foldRecord j = foldRecord k ∧ coefficients j = coefficients k := by
  have rows : DenseEvalPairs.mixed j = DenseEvalPairs.mixed k := by
    funext g i
    simp only [DenseEvalPairs.mixed,DenseEvalPairs.row,same_reads eq]
  constructor
  · funext layer digest
    simp only [foldRecord,restrictions,rows]
  · funext d t
    simp only [coefficients,DenseEvalPairs.hostBuffer,rows]

theorem same_one {j k : Masks.Job} (eq : j.cols = k.cols) (tops e : Words) (q : Nat) :
    oneNonce j tops e q = oneNonce k tops e q := by
  obtain ⟨r,p⟩ := same_fold eq
  have step : serialIssue j = serialIssue k := by
    funext layer n
    simp only [serialIssue,r,p]
  simp only [oneNonce,same_front eq,step]

/-- Storage only. This has no claim to be an admissible capture. -/
def fromStripes (cols : Array (Array Masks.Stripe)) (tops e : Words) (q : Nat) :=
  oneNonce ⟨[],0,cols⟩ tops e q

theorem minimal_wire (checked : Checked c u s js os stop) (loc : locate js = some d)
    (got : produce (jobs 6) (App.parse c.owner).tops c.e d = .built g)
    (t : Nat) (policy : DenseCaller.Policy) :
    fromStripes (jobs 6).cols (App.parse c.owner).tops c.e (winner d.query) =
      some (DenseKeptWire.wire jobs (DensePriorReadback.contest t policy) (App.parse c.owner) c.e) := by
  unfold fromStripes
  rw [same_one (j := ⟨[],0,(jobs 6).cols⟩) (k := jobs 6) rfl,
    one_nonce (job := jobs 6) (tops := (App.parse c.owner).tops) (e := c.e) (d := d)
      checked loc got]
  exact pure_wire (jobs := jobs) checked loc got t policy

/-! File-level use. No extra source file is supplied to exportPairs.
The query nonce is read only from the fifth component job. Starts,
events and completed observations validate the report independently
of this projection. The slot and owner checks in export? are guards. -/

theorem located (checked : Checked c u s js os stop) : ∃ d, locate js = some d := by
  have len : js.length = 36 := (DenseWorkers.inputs_index checked.plan).2.2.2.1
  have read (i : Nat) (lt : i < 36) : ∃ j, js[i]? = some j :=
    ⟨_,List.getElem?_eq_getElem (show i < js.length by omega)⟩
  obtain ⟨b,hb⟩ := read 1 (by decide)
  obtain ⟨f,hf⟩ := read 2 (by decide)
  obtain ⟨o,ho⟩ := read 3 (by decide)
  obtain ⟨q,hq⟩ := read 4 (by decide)
  refine ⟨⟨b,f,o,q⟩,?_⟩
  simp only [locate,hb,hf,ho,hq,pure,Bind.bind,Option.bind_some]


def exportPairs (job : Masks.Job) (owner caps e : Words) (ev : List Byte) :
    Option (ActionReadback.Bytes × Words) := do
  let q ← fifth (ev.take 620)
  let wire ← fromStripes job.cols (App.parse owner).tops e q
  DenseEvalPairs.export? job owner caps e wire

theorem export_pairs (checked : Checked (capture x bs) u s js os stop)
    {caps : Words} (cap : Witness.check x.owner caps = true)
    (shape : (jobs 6).check caps (App.parse x.owner).tops 6 = true)
    (yes : review (jobs 6) x = some true) :
    exportPairs (jobs 6) x.owner caps x.challenges (bytesOf x.events) =
      some (bytesOf (evaluationFile (DenseNextCommit.column s jobs) s.post),
        (DenseNextCommit.candidate s jobs).coeffs) := by
  obtain ⟨d,loc⟩ := located checked
  have read : reports ((bytesOf x.events).take 620) = some d := (first_reports checked loc).1
  rw [review,read,Option.map_some] at yes
  obtain ⟨g,got,test⟩ := (decided (x := x) (d := d) (jobs 6)).mp (Option.some.inj yes)
  obtain ⟨saved,rebuilt,cut⟩ := DenseEvalPairs.associated_cut (x := x) (g := g) (d := d) test
  have wire : fromStripes (jobs 6).cols (App.parse x.owner).tops x.challenges (winner d.query) =
      some saved := by
    unfold fromStripes
    rw [same_one (j := ⟨[],0,(jobs 6).cols⟩) (k := jobs 6) rfl,
      one_nonce (job := jobs 6) (tops := (App.parse x.owner).tops) (e := x.challenges)
        (d := d) checked loc got]
    exact (serialize_eq (jobs := jobs) (c := capture x bs) (d := d) (g := g)
      checked loc got).trans rebuilt
  have q : fifth ((bytesOf x.events).take 620) = some (winner d.query) := (first_reports checked loc).2
  have received : DensePriorReadback.Received x u s := checked.verified
  simp only [exportPairs,q,wire,Bind.bind,Option.bind_some]
  exact DenseEvalPairs.exported (x := x) (saved := saved) (caps := caps) jobs received cap shape cut

/-- Recompute the memory challenge vector using the computed initial
cap. The other owner families and memory occurrence are external.
The supplied initial cap is overwritten before constructing the seed. -/
def memoryDraw (job : Masks.Job) (v : View) (r : App.Run) : Words :=
  let img := Tree.image (BaseFFT.leaves job)
  let w := DenseBaseCall.input v img
  Statement.challenges (Statement.workSeed (App.seed w) r.lo r.hi)

theorem draw_eq (jobs : Masks.Jobs) (v : View) (r : App.Run) :
    memoryDraw (jobs 6) v r =
      Statement.challenges (Statement.workSeed (App.seed (baseView jobs v)) r.lo r.hi) := by
  dsimp only [memoryDraw]
  rw [BaseFFT.leaves_eq,Tree.view_eq]

theorem draw_ignores_init (job : Masks.Job) (v : View) (r : App.Run) (ws : Words) :
    memoryDraw job {v with init := ws} r = memoryDraw job v r := rfl

theorem owner_and_draw (checked : Checked c u s js os stop) {pol : DenseContest.Policy}
    (ok : c.sourceOK jobs pol (App.parse c.owner) = true) {caps : Words}
    (capsOK : Witness.check c.owner caps = true) :
    let v := App.parse c.owner
    (Tree.image (BaseFFT.leaves (jobs 6))).cap = Witness.flat caps 6 ∧
    ∃ r, App.readRun c.sm c.em = some r ∧
      App.checkedDraw (App.seed v) r c.sm c.em c.e = true ∧
      c.e.length = 42 ∧ memoryDraw (jobs 6) v r = c.e := by
  intro v
  have same : v = baseView jobs v := (DenseRegisteredPrior.source_fields checked.verified ok).1
  have owner : App.decode c.owner = some v := by
    have h := capsOK
    simp only [Witness.check,decide_eq_true_eq] at h
    have entry := h.2.2.2
    have eq := (App.canonical_owner entry).2.2.2.2
    exact entry.trans (congrArg some eq.symm)
  have initial : v.init = Witness.flat caps 6 :=
    congrArg View.init (Witness.slots capsOK owner)
  obtain ⟨r,read,accepted⟩ := checked.memory
  refine ⟨?_,r,read,accepted,(App.tower_words accepted).1,?_⟩
  · rw [BaseFFT.leaves_eq,Tree.init_eq jobs v,← same,initial]
  · rw [draw_eq,← same]
    simp only [App.checkedDraw,decide_eq_true_eq] at accepted
    exact accepted.2.2.2.2.2.symm

theorem files (checked : Checked (capture x bs) u s js os stop)
    (t : Nat) (policy : DenseCaller.Policy) :
    review (jobs 6) x =
      some ((capture x bs).sourceOK jobs (DensePriorReadback.contest t policy) (App.parse x.owner)) := by
  obtain ⟨_,loc⟩ := located checked
  exact reviewed (jobs := jobs) (x := x) (bs := bs) checked loc t policy


/-! End-to-end output with no witness file or owner cap in the
generator. Only the prior wire built above is used for the 9454-word cut.
The correctness theorem still requires the independent association. -/

def shortView (v : View) : View := ⟨v.tops,v.init,[],[],[]⟩

def evaluateWire (job : Masks.Job) (v : View) (e wire : Words) :=
  let ws := DenseEvalPairs.produce job v e wire
  (bytesOf ws,DenseEvalPairs.reduce v e wire ws)

theorem short_view (job : Masks.Job) (v : View) (e wire : Words) :
    evaluateWire job (shortView v) e wire = evaluateWire job v e wire := by
  have start_eq (lo hi : Word) (frame : Words) :
      DenseGkr.start (shortView v) e lo hi frame = DenseGkr.start v e lo hi frame := rfl
  have recover (xs : Words) :
      DensePrefixOnly.recover (shortView v) e xs = DensePrefixOnly.recover v e xs := by
    simp only [DensePrefixOnly.recover,start_eq]
  simp only [evaluateWire,DenseEvalPairs.produce,DenseEvalPairs.plan,DenseEvalPairs.reduce,
    DenseEvalPairs.correction,DensePriorReadback.queryRaw,DensePrefixQuery.querySeed,
    DensePrefixQuery.outside,DensePrefixFold.foldKey,DensePrefixFold.preFold,
    DensePrefixFold.batch,recover]

theorem same_evaluation {j k : Masks.Job} (eq : j.cols = k.cols) (v : View) (e wire : Words) :
    evaluateWire j v e wire = evaluateWire k v e wire := by
  have mix : DenseEvalPairs.mixed j = DenseEvalPairs.mixed k := by
    funext g i
    simp only [DenseEvalPairs.mixed,DenseEvalPairs.row,same_reads eq]
  simp only [evaluateWire,DenseEvalPairs.produce,DenseEvalPairs.pairs,DenseEvalPairs.prepare,
    DenseEvalPairs.table,mix]

def rawExport (cols : Array (Array Masks.Stripe)) (tops e : Words) (qNonce : Nat) :
    Option (Words × ActionReadback.Bytes × Words) := do
  let wire ← fromStripes cols tops e qNonce
  let v : View := ⟨tops,(wire.take 136).drop 8,[],[],[]⟩
  return (wire,evaluateWire ⟨[],0,cols⟩ v e wire)

theorem wire_cap (received : DensePriorReadback.Received x u s) {saved : Words}
    (cut : saved.take 9454 = x.proof.take 9454) :
    (saved.take 136).drop 8 = (App.parse x.owner).init := by
  have eight := (DenseGkrPosted.front_room received.front).1
  have rep := DenseWhir.from_prefix received.front
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at rep
  obtain ⟨_,start,_⟩ := rep
  obtain ⟨_,_,lead,_⟩ := DenseGkr.checked_front start
  have firstWords := congrArg (List.take 136) cut
  simp only [List.take_take,Nat.min_eq_left (by decide : 136 ≤ 9454)] at firstWords
  rw [firstWords,lead,List.drop_left' eight]

theorem evaluate_wire (jobs : Masks.Jobs) (received : DensePriorReadback.Received x u s)
    {saved : Words} (cut : saved.take 9454 = x.proof.take 9454) :
    evaluateWire (jobs 6) (App.parse x.owner) x.challenges saved =
      (bytesOf (evaluationFile (DenseNextCommit.column s jobs) s.post),
        (DenseNextCommit.candidate s jobs).coeffs) := by
  let v := App.parse x.owner
  have gen := (DenseEvalPairs.independent (jobs 6) v x.challenges cut).trans
    (DenseEvalPairs.generated jobs received)
  have msg := (DenseEvalPairs.forecast_independent (jobs 6) v x.challenges cut).trans
    (DenseEvalPairs.forecast_exact jobs received)
  unfold DenseEvalPairs.forecast at msg
  exact congrArg₂ Prod.mk (congrArg bytesOf gen) msg

theorem raw_export (checked : Checked (capture x bs) u s js os stop)
    (yes : review (jobs 6) x = some true) :
    ∃ q saved, fifth ((bytesOf x.events).take 620) = some q ∧
      saved.take 9454 = x.proof.take 9454 ∧
      rawExport (jobs 6).cols (App.parse x.owner).tops x.challenges q =
        some (saved,bytesOf (evaluationFile (DenseNextCommit.column s jobs) s.post),
          (DenseNextCommit.candidate s jobs).coeffs) := by
  obtain ⟨d,loc⟩ := located checked
  have read : reports ((bytesOf x.events).take 620) = some d := (first_reports checked loc).1
  rw [review,read,Option.map_some] at yes
  obtain ⟨g,got,test⟩ := (decided (x := x) (d := d) (jobs 6)).mp (Option.some.inj yes)
  obtain ⟨saved,rebuilt,cut⟩ := DenseEvalPairs.associated_cut (x := x) (g := g) (d := d) test
  have wire : fromStripes (jobs 6).cols (App.parse x.owner).tops x.challenges (winner d.query) =
      some saved := by
    unfold fromStripes
    rw [same_one (j := ⟨[],0,(jobs 6).cols⟩) (k := jobs 6) rfl,
      one_nonce (job := jobs 6) (tops := (App.parse x.owner).tops) (e := x.challenges)
        (d := d) checked loc got]
    exact (serialize_eq (jobs := jobs) (c := capture x bs) (d := d) (g := g)
      checked loc got).trans rebuilt
  have received : DensePriorReadback.Received x u s := checked.verified
  refine ⟨winner d.query,saved,(first_reports checked loc).2,cut,?_⟩
  simp only [rawExport,wire,Bind.bind,Option.bind_some,pure,wire_cap received cut]
  change some (saved,evaluateWire ⟨[],0,(jobs 6).cols⟩ (shortView (App.parse x.owner))
    x.challenges saved) = _
  rw [same_evaluation (j := ⟨[],0,(jobs 6).cols⟩) (k := jobs 6) rfl,
    short_view (jobs 6) (App.parse x.owner) x.challenges saved,
    evaluate_wire (x := x) (saved := saved) jobs received cut]

/-!
Server reproduction notes for 63427950951f35c9aa767a3279ddae7624a60961
===================================================================

Use the pin's Lean 4.35.0 environment, first checking this module and
then replaying its declarations. The large transforms are reference
algorithms. No concrete multi-gigabyte constant is reduced in a proof.

Independent data (zero-based word offsets, little-endian u32)
-------------------------------------------------------------

* Use the slot-6 data section of 255.le32. The 149-word header has
  13 metadata words, the old 128-word cap and the 8 tops. Use the
  decoder in inspect_app_columns.lean, including the column ordinals,
  exact EOF and stripe validation. Each of 32 columns contains 4096
  stripes of 4096 rows. A tag of 0xffffffff is followed by 4096
  literal residues. Otherwise the tag is the repeated residue. The
  logical array has 2^24 rows. Keep Montgomery residues in storage.
  Run Witness.check on owner and all-caps and Masks.checkSlot on this
  exact decoded job for attribution checks. Those checks alone do not
  establish that these bytes came from the registered worker.
* Use the eight tops at owner.le32[111..119] and challenges.le32
  (42 words). Validate the latter with the application memory starts
  and events. Alternatively memoryDraw uses the other owner families,
  the tops and the memory winner after recomputing the missing cap.
* rawExport needs only those stripes, tops, external challenges and
  the u64 winner from component search event 9. Use fifth on the
  component events. The first ten records are 620 bytes. Four
  30-word pairs precede a 12-word verification and a 23-word
  two-lane search. Event 9 starts at word 132. Its nonce is the
  LE32 pair at words 142 and 143. rawExport recomputes the three
  small serial winners. fromPrefix reads search events 3, 5, 7
  and 9 in that same 620-byte prefix. Keep the full starts, events
  and physical trace to validate the recorded run.
  There is no second copy of the submitted answers in either input.
  Do not substitute a freshly scheduled run for the recorded job.
* The Rust generator lives under
  prover/src/gkr/prover/dimension_reduction/app_reduction/causal.rs
  and causal/standard/. The current test through_base_openings reads
  hdr[8..] before recomputing the base tree. In the independent test
  driver run the commitment portion of first_fold/base.rs FIRST.
  Expand columns in ordinal order. Use the same twiddles of size
  2^24 and commit_trace_part with (2,1,16,24) or the equivalent
  CosetByCosetBaseCommitment. Serialize get_cap in tree order. Use
  those 128 words in BOTH commit_initial(top ++ external ++ cap)
  and the initial posted top ++ cap ++ [0,0]. Retain the tree or
  reconstruct it deterministically from the same columns for queries.
  Compare the generated cap separately with the recorded cap. Never
  choose input columns or a branch based on that comparison.
* Run the two product trees, the 20 guarded reductions and the three
  standard layers with the pinned transcript. Preserve intermediate output
  and the first halt if a guard fails. Success boundaries are 330,
  7290, 7890, 8514 and 9294 words. The initial nonce is zero. The
  next three serial widths are 11, 7 and 11. Check the recorded jobs
  against the generated requests before claiming an association.
  The batch and fold nonce pairs begin at 9294 and 9314 respectively.
  Use first_fold.rs for the two weighted endpoints and the quadratic.
  The last four fields of fold-input.le32 are extra diagnostics. Only
  its first 12 words and total length are used by checkEarlier.
* Reuse first_fold/outside.rs coefficients on the mixed column with
  the fold draw. Use the 2^23 ascending Ext6 coefficients in both
  the Horner evaluation and the fourfold intermediate LDE. Invoke
  compute_column_major_lde_from_monomial_form with 4 and
  commit_single_ext_poly_for_test with leaf width 32 and cap size 16.
  The cap occupies [9316..9444]. Append the outside nonce at 9444
  and six sample words at 9446. Absorb before the 21-bit request.
  For a recorded run use the observed fifth nonce against this seed,
  verify its work, and draw exactly as in first_fold/query.rs. The
  new nonce starts at 9452. Keep the final unused draw word.
* Parse the 328 little-endian triples from raw[1..247] of the 248
  query words. Order by ((i % 2)*2^23 + i/2, original position).
  For each occurrence take the column pairs at rows i/2 and
  i/2 + 2^23 in coset i % 2, interleaved by column. Append all
  twenty 8-word sibling digests from the leaf upwards. The file
  base-paths.le32 is 73472 words, including repeated positions.
  DensePruning.emit then produces the pruned payload.
  Its length depends on addresses. No observed length is a bound.
* Compare the independently generated gkr.le32, fold-input.le32,
  outside.le32 and base-paths.le32 to the archive only after generation.
  Check the pruned base wire, then the 3960 evaluation words (15840
  bytes) and the 18 coefficients against the integrated readers.
  The four earlier files support readback. Their origin requires
  an independent connection to the job. A byte match alone leaves
  Rust execution, record provenance and all-history coverage open.
* Use DensePriorReadback.files and DenseRegisteredPrior.inspect for
  the full imported checks. With Checked, files above equates review
  to the source decision for either truth value. Missing/invalid
  events or a failed inspection give no such identification. With a
  positive decision use registered above. audit.agreed remains an
  explicit additional condition. A failed preselected schedule stays
  failed, including the reported first divergence at tick 7829.
-/


#print axioms only_tops
#print axioms script_run
#print axioms launch
#print axioms stopped
#print axioms ready
#print axioms nonce_words
#print axioms actual_reply
#print axioms restriction_size
#print axioms fold_record
#print axioms message_size
#print axioms commit_eq
#print axioms sample_eq
#print axioms commit_size
#print axioms sample_size
#print axioms wiring
#print axioms through_size
#print axioms slices
#print axioms paths
#print axioms admitted
#print axioms replies
#print axioms derived
#print axioms certify
#print axioms halt
#print axioms built
#print axioms failed_input
#print axioms fold_message
#print axioms requests
#print axioms necessary
#print axioms generated_wire
#print axioms decided
#print axioms decision_iff
#print axioms packed
#print axioms serialize_eq
#print axioms pure_wire
#print axioms registered
#print axioms report_at
#print axioms reports_eq
#print axioms occurrences
#print axioms from_events
#print axioms fifth_eq
#print axioms event_size
#print axioms event_prefix
#print axioms first_reports
#print axioms prefix_result
#print axioms reviewed
#print axioms seek_hit
#print axioms seek_empty
#print axioms serial_at
#print axioms serial_bind
#print axioms serial_inputs
#print axioms serial_issue
#print axioms one_nonce
#print axioms same_reads
#print axioms same_leaves
#print axioms same_run
#print axioms same_front
#print axioms same_fold
#print axioms same_one
#print axioms minimal_wire
#print axioms located
#print axioms export_pairs
#print axioms draw_eq
#print axioms draw_ignores_init
#print axioms owner_and_draw
#print axioms files
#print axioms short_view
#print axioms same_evaluation
#print axioms wire_cap
#print axioms evaluate_wire
#print axioms raw_export

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorSource
