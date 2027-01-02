import NativeWorkAppProducts

/-!
Row halving in the forward memory reduction and the two explicit
sixteen-element slices at the verifier. The same slice feeds a product
and a dot product. Only the former is the reported memory multiplier.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24576
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Reduction
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Cells (Slot)
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (model_mul cast_limb)
attribute [local instance] pPrime quadFact cubicFact
noncomputable section

def depth (i : Slot) := (Products.circuit i).ports.length

theorem heights : ∀ i : Slot, 16 * 2^(depth i) = Cells.rows i := by
  decide +kernel

def foldRows (f : Nat → L) : Nat → Nat → L
  | 0, j => f j
  | k+1, j => foldRows f k (2*j) * foldRows f k (2*j+1)

theorem interval (f : Nat → L) (k j : Nat) :
    foldRows f k j = ∏ r ∈ Finset.range (2^k), f (j * 2^k + r) := by
  induction k generalizing j with
  | zero => simp [foldRows]
  | succ k ih =>
    rw [foldRows,ih,ih,pow_succ,Nat.mul_two,Finset.prod_range_add]
    apply congrArg₂ (· * ·) <;> refine Finset.prod_congr rfl fun r _ => ?_
    · congr 1; ring
    · congr 1; ring

theorem prefix_product (f : Nat → L) (k n : Nat) :
    (∏ j ∈ Finset.range n, foldRows f k j) = ∏ j ∈ Finset.range (n*2^k), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Nat.succ_mul,Finset.prod_range_add,interval]

/-- The value outside the finite row domain is irrelevant. -/
def extend {n : Nat} (f : Fin n → L) (j : Nat) :=
  if h : j < n then f ⟨j,h⟩ else 1

def reduced (i : Slot) (f : Fin (Cells.rows i) → L) (j : Fin 16) :=
  foldRows (extend f) (depth i) j.val

theorem slot_range (i : Slot) (j : Fin 16) (r : Fin (2^depth i)) :
    j.val * 2^depth i + r.val < Cells.rows i := by
  rw [← heights i]
  have h := Nat.mul_le_mul_right (2^depth i) (show j.val+1 ≤ 16 from j.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem reduce_total (i : Slot) (f : Fin (Cells.rows i) → L) :
    (∏ j, reduced i f j) = ∏ r, f r := by
  unfold reduced
  rw [Fin.prod_univ_eq_prod_range,prefix_product,heights,Finset.prod_fin_eq_prod_range f]
  rfl

variable {ws tops : Words} {d : Masks.Jobs}

def table16 (d : Masks.Jobs) (tops e : Words) (wr : Bool) (i : Slot) :=
  reduced i (Products.result d tops e wr i)

theorem reduced_trace (ok : Masks.capture ws tops d = true)
    (e : Words) (safe : Host.safe e) (wr : Bool) :
    let tr := trace11 (Factors.table d tops)
    NativeSampler.Memory.accumulated id (Products.challenge e) (if wr then tr.writes else tr.reads) =
      (∏ i, ∏ j, table16 d tops e wr i j) * Products.terminal e wr := by
  dsimp only
  rw [(Products.correspondence ok e safe wr).2]
  simp only [table16,reduce_total]

theorem model_one : Host.Tower.decode Ext.one = 1 := by
  have h : (Ext.R : F) = Native.R := (cast_limb (2^32)).trans (by rfl)
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.one
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,cast_limb,h,Native.radix_ne_zero]

theorem product (xs : List Ext.Elem) (z : Ext.Elem) :
    Host.Tower.decode (xs.foldl Ext.mul z) = Host.Tower.decode z * (xs.map Host.Tower.decode).prod := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,model_mul,List.map_cons,List.prod_cons,mul_assoc]

def offset (wr : Bool) := if wr then 16 else 0

def element (xs : Words) (wr : Bool) (j : Fin 16) :=
  Ext.get xs (offset wr + j.val)

def slice (xs : Words) (wr : Bool) :=
  Ext.group 16 (xs.drop (6 * offset wr))

theorem order (xs : Words) (wr : Bool) : slice xs wr = List.ofFn (element xs wr) := by
  apply List.ext_getElem
  · simp [slice,Ext.group]
  intro i lt lt'
  simp only [slice,Ext.group,List.getElem_map,List.getElem_range,List.getElem_ofFn,element]
  unfold Ext.get
  apply congrArg Ext.packed
  funext c
  rw [RetainedEpilogue.atWord,RetainedEpilogue.atWord,List.getElem?_drop]
  congr 2
  ring

theorem reported (xs : Words) (wr : Bool) :
    Host.Tower.decode (rangeProduct xs (offset wr)) = ∏ j, Host.Tower.decode (element xs wr j) := by
  change Host.Tower.decode ((slice xs wr).foldl Ext.mul Ext.one) = _
  rw [product,model_one,one_mul,order,List.map_ofFn,Fin.prod_ofFn]
  rfl

-- Same raw field identities as the private lemmas in NativeWorkGkrLocal.
private theorem triple_add (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem triple_sub (a b c d e f : K) :
    Native.triple (a-d) (b-e) (c-f) = Native.triple a b c - Native.triple d e f := by
  simp only [Native.triple_eq,map_sub]
  ring

theorem model_add (x y : Ext.Elem) : Host.Tower.decode (Ext.add x y) = Host.Tower.decode x + Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,Host.Tower.pair_add,triple_add]

private theorem cast_diff (a b : Nat) : ((a + prime - b % prime : Nat) : F) = (a : F) - b := by
  have hb : b % prime ≤ a + prime :=
    le_trans (Nat.mod_lt b (by decide +kernel : 0 < prime)).le (Nat.le_add_left _ _)
  rw [Nat.cast_sub hb,Nat.cast_add,cast_limb,show (prime : F) = 0 from ZMod.natCast_self _,add_zero]

private theorem model_sub (x y : Ext.Elem) : Host.Tower.decode (Ext.sub x y) = Host.Tower.decode x - Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.sub
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,cast_diff,sub_mul,Host.Tower.pair_sub,triple_sub]

theorem model_zero : Host.Tower.decode Ext.zero = 0 := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq]


def weights : List L → List L
  | [] => [1]
  | c::cs => (weights cs).flatMap fun p => [p*(1-c),p*c]

theorem eq_order (point : List Ext.Elem) :
    (Ext.eqs point).map Host.Tower.decode = weights (point.map Host.Tower.decode) := by
  induction point with
  | nil => simp [Ext.eqs,weights,model_one]
  | cons c cs ih =>
    rw [Ext.eqs,List.map_cons,weights,← ih,List.flatMap_map,List.map_flatMap]
    simp only [List.map_cons,List.map_nil,model_mul,model_sub,mul_sub,mul_one]

/-- The generated common helper doubles its buffer in place, storing
the new high-bit coefficients in the upper half. -/
def grow (xs : List L) (c : L) :=
  xs.map (fun x => x - x*c) ++ xs.map (fun x => x*c)

theorem newest (cs : List L) (c : L) :
    weights (cs ++ [c]) = grow (weights cs) c := by
  induction cs with
  | nil => simp [weights,grow]
  | cons a cs ih =>
    rw [List.cons_append,weights,ih,weights]
    generalize weights cs = xs
    unfold grow
    rw [List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap,List.map_flatMap]
    apply congrArg₂ (· ++ ·)
    · apply congrArg (fun f => xs.flatMap f)
      funext p
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      constructor <;> ring
    · apply congrArg (fun f => xs.flatMap f)
      funext p
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      constructor <;> ring

theorem least_first (cs : List L) : cs.foldl grow [1] = weights cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih => rw [List.foldl_append,ih,newest]; rfl

def dot (xs ys : List L) := ((xs.zip ys).map fun z => z.1 * z.2).sum

theorem inner (xs ys : List Ext.Elem) :
    Host.Tower.decode (Ext.dot xs ys) =
      dot (xs.map Host.Tower.decode) (ys.map Host.Tower.decode) := by
  let step := fun (a : Ext.Elem) (p : Ext.Elem × Ext.Elem) => Ext.add a (Ext.mul p.1 p.2)
  have fold (a : Ext.Elem) : Host.Tower.decode ((xs.zip ys).foldl step a) =
      Host.Tower.decode a + dot (xs.map Host.Tower.decode) (ys.map Host.Tower.decode) := by
    induction xs generalizing a ys with
    | nil => simp [dot]
    | cons x xs ih =>
      cases ys with
      | nil => simp [dot]
      | cons y ys =>
        rw [List.zip_cons_cons,List.foldl_cons,ih]
        simp [step,model_add,model_mul,dot,add_assoc]
  exact (fold Ext.zero).trans (by rw [model_zero,zero_add])

def claim (xs : Words) (wr : Bool) (point : List Ext.Elem) :=
  Ext.dot (slice xs wr) (Ext.eqs point)

theorem initial_claim (xs : Words) (wr : Bool) (point : List Ext.Elem)
    (size : point.length = 4) :
    let ws := weights (point.map Host.Tower.decode)
    ws.length = 16 ∧ Host.Tower.decode (claim xs wr point) =
      dot (List.ofFn fun j => Host.Tower.decode (element xs wr j)) ws := by
  dsimp only
  constructor
  · rw [← eq_order,List.length_map,Ext.eqs_len,size]
  · rw [claim,inner,eq_order,order,List.map_ofFn]
    rfl

/-- Use the declared number of explicit outputs, including the lookup
slices after these two memory products. -/
def width : Slot → Nat := ![8,8,8,8,8,8,2,6,6,6,6]

def frame (xs : Words) (i : Slot) : Bool :=
  xs.length == 96 * width i && xs.all fun w => decide (w.toNat < prime)

def check (xs : Words) (i : Slot) (wr : Bool) (ref : Fin 16 → Ext.Elem) : Bool :=
  frame xs i && (List.finRange 16).all fun j => Ext.equal (element xs wr j) (ref j)

theorem sizes : ∀ i : Slot, 2 ≤ width i ∧
    ((Products.circuit i).layers.head?.map (fun x => x.ops.length)) = some (width i) := by
  decide +kernel

theorem boundary {xs : Words} {i : Slot} (ok : frame xs i = true)
    (wr : Bool) (j : Fin 16) (c : Fin 6) :
    let pos := 6*(offset wr + j.val) + c.val
    xs[pos]? = some (element xs wr j c) ∧ (element xs wr j c).toNat < prime := by
  simp only [frame,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  have lt : 6*(offset wr + j.val) + c.val < xs.length := by
    have := (sizes i).1
    cases wr <;> simp only [offset,Bool.false_eq_true,↓reduceIte] <;> omega
  dsimp only
  rw [element,Ext.get,Ext.packed_raw,RetainedEpilogue.atWord,List.getElem?_eq_getElem lt,
    Option.getD_some]
  exact ⟨rfl,ok.2 _ (List.getElem_mem lt)⟩

theorem exact_limb {xs : Words} {i : Slot} {wr : Bool} {ref : Fin 16 → Ext.Elem}
    (ok : check xs i wr ref = true) (j : Fin 16) :
    (element xs wr j).raw = (ref j).raw := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,Ext.equal,beq_iff_eq] at ok
  have eq := ok.2 j (List.mem_finRange _)
  exact List.ofFn_injective eq

theorem checked {xs : Words} {i : Slot} {wr : Bool} {ref : Fin 16 → Ext.Elem}
    (ok : check xs i wr ref = true) (j : Fin 16) :
    Host.Tower.decode (element xs wr j) = Host.Tower.decode (ref j) :=
  congrArg (fun z => Native.point ((List.ofFn z).map BitVec.toNat)) (exact_limb ok j)

/-- Executable reduction on raw Ext6 elements, independent of the
verifier's product and dot computations. Only access rows in range. -/
def collapse (f : Nat → Ext.Elem) : Nat → Nat → Ext.Elem
  | 0, j => f j
  | k+1, j => Ext.mul (collapse f k (2*j)) (collapse f k (2*j+1))

def reference (i : Slot) (f : Fin (Cells.rows i) → Ext.Elem) (j : Fin 16) :=
  collapse (fun k => if h : k < Cells.rows i then f ⟨k,h⟩ else Ext.one) (depth i) j.val

theorem collapse_value (f : Nat → Ext.Elem) (k j : Nat) :
    Host.Tower.decode (collapse f k j) = foldRows (Host.Tower.decode ∘ f) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [collapse,foldRows,model_mul,ih,ih]

theorem reference_value (i : Slot) (f : Fin (Cells.rows i) → Ext.Elem)
    (j : Fin 16) :
    Host.Tower.decode (reference i f j) = reduced i (Host.Tower.decode ∘ f) j := by
  rw [reference,collapse_value,reduced]
  apply congrArg (fun x => foldRows x (depth i) j.val)
  funext r
  simp only [Function.comp_apply,extend]
  split <;> first | rfl | exact model_one

abbrev Column := (i : Slot) → Bool → Fin (Cells.rows i) → Ext.Elem

def RowsMatch (d : Masks.Jobs) (tops e : Words) (cols : Column) :=
  ∀ i wr r, Host.Tower.decode (cols i wr r) = Products.result d tops e wr i r

def compareSlices (xs : Slot → Words) (cols : Column) :=
  (List.finRange 11).all fun i =>
    check (xs i) i false (reference i (cols i false)) &&
    check (xs i) i true (reference i (cols i true))

variable {e : Words} {xs : Slot → Words} {cols : Column}

theorem at_slot (ok : compareSlices xs cols = true)
    (rows : RowsMatch d tops e cols) (i : Slot) (wr : Bool) (j : Fin 16) :
    Host.Tower.decode (element (xs i) wr j) = table16 d tops e wr i j := by
  simp only [compareSlices,List.all_eq_true,Bool.and_eq_true] at ok
  have h := ok i (List.mem_finRange _)
  have test : check (xs i) i wr (reference i (cols i wr)) = true := by
    cases wr
    · exact h.1
    · exact h.2
  rw [checked test,reference_value,table16]
  exact congrArg (fun f => reduced i f j) (funext (rows i wr))

/-- A checked capture of both slices suffices for both consumers. This
assumes a row source bound to the physical gate evaluation, never just
agreement of the final product or equality of a single dot product. -/
theorem consume (ok : compareSlices xs cols = true) (rows : RowsMatch d tops e cols)
    (i : Slot) (wr : Bool) (point : List Ext.Elem) (size : point.length = 4) :
    Host.Tower.decode (rangeProduct (xs i) (offset wr)) = (∏ j, table16 d tops e wr i j) ∧
    Host.Tower.decode (claim (xs i) wr point) =
      dot (List.ofFn (table16 d tops e wr i)) (weights (point.map Host.Tower.decode)) := by
  rw [reported,(initial_claim _ _ _ size).2]
  simp only [at_slot ok rows,and_self]

theorem consume_trace (cap : Masks.capture ws tops d = true)
    (safe : Host.safe e) (ok : compareSlices xs cols = true)
    (rows : RowsMatch d tops e cols) (wr : Bool) :
    let tr := trace11 (Factors.table d tops)
    (∏ i, Host.Tower.decode (rangeProduct (xs i) (offset wr))) * Products.terminal e wr =
      NativeSampler.Memory.accumulated id (Products.challenge e)
        (if wr then tr.writes else tr.reads) := by
  dsimp only
  rw [reduced_trace cap e safe]
  simp only [reported,at_slot ok rows]

/-- Universal before selecting the table-dependent challenge. Missing
draws remain missing on both sides of the equality. -/
theorem transport {T : Type} (cap : Masks.capture ws tops d = true)
    (draw : T → Option {q : Words // Host.safe q}) (wr : Bool) :
    let tr := trace11 (Factors.table d tops)
    (fun t => (draw t).map fun q =>
      (∏ i, ∏ j, table16 d tops q.val wr i j) * Products.terminal q.val wr) =
    (fun t => (draw t).map fun q => NativeSampler.Memory.accumulated id
      (Products.challenge q.val) (if wr then tr.writes else tr.reads)) := by
  funext t
  cases draw t with
  | none => rfl
  | some q => exact congrArg some (reduced_trace cap q.val q.property wr).symm

open Blocks.Concrete.RegisterTrace (observed)

def terminalWords (e : Words) (wr : Bool) : Ext.Elem :=
  let regs := List.ofFn fun j : Fin 32 =>
    if wr then Host.first e j.val else Host.last e j.val (MemoryCells.triple observed j.val)
  Ext.mul (regs.foldl Ext.mul Ext.one)
    (Host.pc e (if wr then Statement.initialPC else MemoryCells.triple observed 32))

/-- The diagnostic exports just the two memory slices per family.
It does not construct lookup claims or a verifier receipt. -/
def total (e : Words) (xs : Slot → Words) (wr : Bool) : Ext.Elem :=
  let blocks := List.ofFn fun i : Slot => rangeProduct (xs i) (offset wr)
  Ext.mul (blocks.foldl Ext.mul Ext.one) (terminalWords e wr)

def balance (e : Words) (xs : Slot → Words) :=
  e.length == 42 && e.all (fun w => decide (w.toNat < prime)) &&
  (List.finRange 11).all (fun i =>
    (xs i).length == 192 && (xs i).all fun w => decide (w.toNat < prime)) &&
  Ext.equal (total e xs false) (total e xs true)

theorem terminal_value (e : Words) (wr : Bool) :
    Host.Tower.decode (terminalWords e wr) = Products.terminal e wr := by
  rw [terminalWords,model_mul,product,model_one,one_mul,List.map_ofFn,Fin.prod_ofFn]
  rfl

theorem total_value (e : Words) (xs : Slot → Words) (wr : Bool) :
    Host.Tower.decode (total e xs wr) =
      (∏ i, ∏ j, Host.Tower.decode (element (xs i) wr j)) * Products.terminal e wr := by
  rw [total,model_mul,product,model_one,one_mul,List.map_ofFn,Fin.prod_ofFn,terminal_value]
  simp only [Function.comp_apply,reported]

theorem balanced (ok : balance e xs = true) :
    (∀ i : Slot, (xs i).length = 192 ∧ ∀ x ∈ xs i, x.toNat < prime) ∧
    (∏ i, ∏ j, Host.Tower.decode (element (xs i) false j)) * Products.terminal e false =
    (∏ i, ∏ j, Host.Tower.decode (element (xs i) true j)) * Products.terminal e true := by
  simp only [balance,Bool.and_eq_true,List.all_eq_true,Ext.equal,beq_iff_eq,decide_eq_true_eq] at ok
  refine ⟨fun i => ok.1.2 i (List.mem_finRange _),?_⟩
  rw [← total_value,← total_value]
  exact congrArg (fun z => Native.point (z.map BitVec.toNat)) ok.2

theorem challenge_safe (ok : balance e xs = true) : Host.safe e := by
  simp only [balance,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have h := ok.1.1
  intro j hj c
  have lt : 6*j+c.val < e.length := by rw [h.1]; omega
  rw [Ext.get,Ext.packed_raw,RetainedEpilogue.atWord,List.getElem?_eq_getElem lt,Option.getD_some]
  exact h.2 _ (List.getElem_mem lt)

/-- One sufficient bridge for a captured memory-only dump. Checking
balance alone does not establish equality to the reference intervals. -/
theorem matching_intervals (cap : Masks.capture ws tops d = true) (ok : balance e xs = true)
    (match16 : ∀ i wr j, Host.Tower.decode (element (xs i) wr j) = table16 d tops e wr i j) :
    let tr := trace11 (Factors.table d tops)
    NativeSampler.Memory.accumulated id (Products.challenge e) tr.reads =
      NativeSampler.Memory.accumulated id (Products.challenge e) tr.writes := by
  have h := (balanced ok).2
  simp only [match16] at h
  exact (reduced_trace cap e (challenge_safe ok) false).trans
    (h.trans (reduced_trace cap e (challenge_safe ok) true).symm)

end
#print axioms matching_intervals
#print axioms challenge_safe
#print axioms balanced
#print axioms total_value
#print axioms terminal_value
#print axioms transport
#print axioms model_one
#print axioms model_zero
#print axioms model_add
#print axioms consume_trace
#print axioms consume
#print axioms at_slot
#print axioms reference_value
#print axioms collapse_value
#print axioms checked
#print axioms exact_limb
#print axioms boundary
#print axioms sizes
#print axioms initial_claim
#print axioms inner
#print axioms least_first
#print axioms newest
#print axioms eq_order
#print axioms reported
#print axioms order
#print axioms product
#print axioms reduced_trace
#print axioms reduce_total
#print axioms slot_range
#print axioms prefix_product
#print axioms interval
#print axioms heights
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Reduction
