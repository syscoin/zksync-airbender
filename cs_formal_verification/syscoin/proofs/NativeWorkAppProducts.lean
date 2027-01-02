import NativeWorkAppFactors

/-!
Trace both memory outputs of the eleven application families through the
dimension indices, active Horner slots and raw-to-canonical gathers. Keep
the order of operands until after this check. An unsupported operation,
missing input or masked subexpression inside a product cannot be a leaf.

This is pointwise semantics on the Boolean row domain. The verifier also
uses evaluations away from this domain. No claim about those evaluations
follows from substituting field values into a pointwise product.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24576
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Products
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Cells (Slot)
open MemoryCells (num load Flat rowClaims factor)
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

inductive Op
  | copy (a : Nat)
  | mul (a b : Nat)
  | mask (a b : Nat)
  | pair (k : Nat) (wr : Bool)
  | other
  deriving Lean.ToExpr

structure Stage where
  gather : List Nat
  ops : List Op
  deriving Lean.ToExpr

structure Circuit where
  ports : List (Nat × Nat)
  layers : List Stage
  deriving Lean.ToExpr

def parseOps : List Nat → Option (List Op)
  | [] => some []
  | tag::a::b::xs => do
    let op ← match tag with
      | 0 => some Op.other
      | 1 => some (.copy a)
      | 2 => some (.mul a b)
      | 3 => some (.mask a b)
      | 4 => if b ≤ 1 then some (.pair a (b == 1)) else none
      | _ => none
    return op :: (← parseOps xs)
  | _ => none

def readLayers : List (List Nat) → Option (List Stage)
  | [] => some []
  | (level::d::n::xs)::rest => do
    guard (level == rest.length && xs.length == d + 3*n)
    let ops ← parseOps (xs.drop d)
    return ⟨xs.take d,ops⟩ :: (← readLayers rest)
  | _ => none

def source : String := include_str "app_products.txt"

elab "productCircuits" : term => do
  let mut rows : List (List Nat) := []
  for line in source.trimAscii.toString.splitOn "\n" do
    let some xs := (line.splitOn " ").mapM String.toNat? | throwError "invalid product index"
    rows := xs :: rows
  let mut rest := rows.reverse
  let mut circuits : List Circuit := []
  for i in [:11] do
    let (k::n::xs)::ys := rest | throwError "invalid product header"
    let [m] := xs.drop (2*n) | throwError "invalid reduction dimensions"
    unless k == i && n > 0 && m > 0 && m ≤ ys.length do throwError "invalid family"
    let ports := (List.range n).map fun j => (xs[2*j]!,xs[2*j+1]!)
    let some layers := readLayers (ys.take m) | throwError "invalid product stage"
    circuits := ⟨ports,layers⟩ :: circuits
    rest := ys.drop m
  unless rest.isEmpty do throwError "extra family"
  return Lean.toExpr circuits.reverse

def circuits : List Circuit := productCircuits
def circuit (i : Slot) := circuits[i.val]?.getD ⟨[],[]⟩

/-- The first two claim coordinates persist until the innermost reduction. -/
def port : List (Nat × Nat) → Bool → Option Nat
  | [], _ => none
  | [p], wr => some (if wr then p.2 else p.1)
  | p::q::rest, wr => if p = (0,1) then port (q::rest) wr else none

def root : Slot → Nat := ![2,2,4,6,2,2,0,2,0,0,0]

theorem placement : circuits.length = 11 ∧
    ∀ (i : Slot) (wr : Bool), port (circuit i).ports wr = some (root i + wr.toNat) := by
  decide +kernel

inductive Atom
  | wire (j : Nat)
  | window (k : Nat) (wr : Bool)
  deriving DecidableEq

inductive Shape
  | plain (xs : List Atom)
  | masked (xs : List Atom) (s : Nat)
  deriving DecidableEq

def combine : Shape → Shape → Option Shape
  | .plain xs, .plain ys => some (.plain (xs ++ ys))
  | _, _ => none

def protect : Shape → Shape → Option Shape
  | .plain xs, .plain [.wire s] => some (.masked xs s)
  | _, _ => none

def route {α : Type} (s : Stage) (read : Nat → Option α) (a : Nat) :=
  s.gather[a]?.bind read

def follow : List Stage → Nat → Option Shape
  | [], j => some (.plain [.wire j])
  | s::ss, j => do
    let get := route s (follow ss)
    match ← s.ops[j]? with
    | .copy a => get a
    | .mul a b => combine (← get a) (← get b)
    | .mask a b => protect (← get a) (← get b)
    | .pair k wr =>
      guard ss.isEmpty
      return .plain [.window k wr,.window (k+1) wr]
    | .other => none

def wires (i : Slot) (wr : Bool) := List.ofFn fun j : Fin (Factors.width i) =>
  Atom.wire (Factors.first i + Factors.position i j.val wr)

def windows (wr : Bool) := List.ofFn fun k : Fin 8 => Atom.window k.val wr

def expected (i : Slot) (wr : Bool) : Shape :=
  if i = 6 then .plain (windows wr) else .masked (wires i wr) (Masks.selector i)

theorem wiring : ∀ (i : Slot) (wr : Bool),
    follow (circuit i).layers (root i + wr.toNat) = some (expected i wr) := by
  decide +kernel

noncomputable section
variable (v : Atom → L)

def value : Shape → L
  | .plain xs => (xs.map v).prod
  | .masked xs s => ((xs.map v).prod - 1) * v (.wire s) + 1

/-- Direct scalar execution, without flattening product trees. -/
def run : List Stage → Nat → Option L
  | [], j => some (v (.wire j))
  | s::ss, j => do
    let get := route s (run ss)
    match ← s.ops[j]? with
    | .copy a => get a
    | .mul a b => return (← get a) * (← get b)
    | .mask a b => return ((← get a) - 1) * (← get b) + 1
    | .pair k wr =>
      guard ss.isEmpty
      return v (.window k wr) * v (.window (k+1) wr)
    | .other => none

private theorem times {x y z : Shape} (h : combine x y = some z) :
    value v x * value v y = value v z := by
  cases x <;> cases y <;> simp only [combine,Option.some.injEq,reduceCtorEq] at h
  · subst z
    simp [value,List.prod_append]

private theorem masked {x y z : Shape} (h : protect x y = some z) :
    (value v x - 1) * value v y + 1 = value v z := by
  unfold protect at h
  split at h
  · cases h; simp [value]
  · contradiction

theorem evaluate (ss : List Stage) (j : Nat) (z : Shape)
    (ok : follow ss j = some z) : run v ss j = some (value v z) := by
  induction ss generalizing j z with
  | nil =>
    cases ok
    simp [run,value]
  | cons s ss ih =>
    have read {a : Nat} {x : Shape} (h : route s (follow ss) a = some x) :
        route s (run v ss) a = some (value v x) := by
      unfold route at *
      cases he : s.gather[a]? with
      | none => rw [he] at h; contradiction
      | some u => rw [he] at h; exact ih u x h
    rw [follow] at ok
    rw [run]
    cases op : s.ops[j]? with
    | none => rw [op] at ok; contradiction
    | some g =>
      rw [op] at ok
      cases g with
      | other => contradiction
      | copy a => exact read ok
      | pair k wr =>
        cases ss <;> simp [guard] at ok
        subst z
        simp [guard,value]
      | mul a b | mask a b =>
        cases aEq : route s (follow ss) a with
        | none => simp [aEq] at ok
        | some x =>
          cases bEq : route s (follow ss) b with
          | none => simp [aEq,bEq] at ok
          | some y =>
            simp [aEq,bEq] at ok
            simp [read aEq,read bEq]
            first | exact times v ok | exact masked v ok

def output (i : Slot) (wr : Bool) :=
  (port (circuit i).ports wr).bind (run v (circuit i).layers)

theorem at_port (i : Slot) (wr : Bool) :
    output v i wr = some (value v (expected i wr)) := by
  rw [output,placement.2 i wr]
  exact evaluate v _ _ _ (wiring i wr)

open Native (liftWord)
open MemoryCells (lift_num)

def inlineWord (d : Masks.Jobs) (tops e : Words) (x k : Nat) (wr : Bool) : L :=
  let c := fun i => Host.Tower.decode (Ext.get e i)
  let f := fun j => liftWord (MemoryCells.raw ((d 6).read (4*k+j) x).toNat).val
  let a := c 6 + 1 + c 0 * ↑(4*x % 65536) +
    c 1 * (↑(x / 16384) + ↑((tops[k]?.getD 0) <<< 10).toNat)
  if wr then a else a + c 2 * f 2 + c 3 * f 3 + c 4 * f 0 + c 5 * f 1

theorem inline_factor (d : Masks.Jobs) (tops e : Words) (x k : Nat) (wr : Bool) :
    inlineWord d tops e x k wr =
      factor e (DelegationCells.pick wr (Masks.window d tops k x)) := by
  cases wr <;>
    simp [inlineWord,factor,NativeSampler.Memory.mix,Fin.sum_univ_succ,
      DelegationCells.pick,Masks.window,LayoutRead.Cell.row,lift_num] <;> ring

def input (d : Masks.Jobs) (tops e : Words) (i : Slot) (r : Fin (Cells.rows i)) : Atom → L
  | .window k wr => inlineWord d tops e r.val k wr
  | .wire a =>
    let m := Masks.physical d i r
    if a < Factors.first i then liftWord (load m a).val
    else (((Factors.checks i)[a - Factors.first i]?).map (fun c =>
      Host.Tower.decode (Permutation.expected e (rowClaims m) c))).getD 0

def lane (d : Masks.Jobs) (e : Words) (i : Slot) (r : Fin (Cells.rows i))
    (wr : Bool) (j : Fin (Factors.width i)) :=
  factor e (DelegationCells.pick wr (Factors.leaf i (Masks.physical d i r) j.val))

theorem cached (d : Masks.Jobs) (tops e : Words) (i : Slot) (r : Fin (Cells.rows i))
    (wr : Bool) (j : Fin (Factors.width i)) :
    input d tops e i r (.wire (Factors.first i + Factors.position i j.val wr)) =
      lane d e i r wr j := by
  rw [input,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
    (Factors.lookup i j wr).1,Option.map_some,Option.getD_some,Factors.generated]
  rfl

private theorem all_true {f : Nat → Bool} {n : Nat} (h : MemoryCells.every f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MemoryCells.every] at h
    split at h
    · next e =>
      intro j lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with p|p
      · exact ih h j p
      · exact p.symm ▸ e
    · contradiction

theorem before : ∀ i : Slot, i ≠ 6 → Masks.selector i < Factors.first i := by
  decide +kernel

variable {d : Masks.Jobs} {ws tops : Words}
open Masks (Job Stripe selector)

theorem selector_value (ok : Masks.capture ws tops d = true)
    (e : Words) (i : Slot) (ordinary : i ≠ 6) (r : Fin (Cells.rows i)) :
    input d tops e i r (.wire (selector i)) =
      if r.val < Masks.lengths i then 1 else 0 := by
  simp only [Masks.capture,Masks.checkSlot,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨good,used⟩ := ok.2 i (List.mem_finRange _)
  simp only [Job.check,Job.shape,Bool.and_eq_true] at good
  have lt := (Masks.geometry i).2.1 ordinary
  have mask := (Bool.and_eq_true _ _ |>.mp (all_true good.1.2 (selector i) lt)).2
  rw [ite_eq_left rfl] at mask
  have div := (Masks.geometry i).1
  have m := Stripe.exact (all_true mask (r.val / 4096) (by omega)) (r.val % 4096) (by omega)
  rw [Nat.div_add_mod,used] at m
  rw [input,ite_eq_left (before i ordinary),load,Masks.physical,Array.getElem?_ofFn,
    dite_eq_left lt,Option.getD_some,Masks.columns,Job.read,m]
  split
  · exact (lift_num 1).trans Nat.cast_one
  · exact (lift_num 0).trans Nat.cast_zero

theorem ordinary_product (ok : Masks.capture ws tops d = true)
    (e : Words) (i : Slot) (ordinary : i ≠ 6) (r : Fin (Cells.rows i)) (wr : Bool) :
    output (input d tops e i r) i wr =
      some (if r.val < Masks.lengths i then (List.ofFn (lane d e i r wr)).prod else 1) := by
  rw [at_port,expected,ite_eq_right ordinary,value,wires,List.map_ofFn,
    selector_value ok e i ordinary r]
  simp only [Function.comp_def,cached]
  split <;> simp

theorem window_product (d : Masks.Jobs) (tops e : Words) (r : Fin (Cells.rows 6)) (wr : Bool) :
    output (input d tops e 6 r) 6 wr = some (List.ofFn fun k : Fin 8 =>
      factor e (DelegationCells.pick wr (Masks.window d tops k.val r.val))).prod := by
  rw [at_port,expected,ite_eq_left rfl,value,windows,List.map_ofFn]
  simp only [Function.comp_def,input,inline_factor]

open Blocks.Concrete.RegisterTrace (observed)

def challenge (e : Words) : NativeSampler.Memory.Challenges L :=
  (fun j => Host.Tower.decode (Ext.get e j.val), Host.Tower.decode (Ext.get e 6))

def select (wr : Bool) : Emission.Pair → NativeSampler.Memory.Row L :=
  if wr then Emission.Pair.write else Emission.Pair.read

def contribution (e : Words) (wr : Bool) (p : Emission.Pair) : L :=
  NativeSampler.Memory.mix id (challenge e).1 (select wr p) + (challenge e).2

theorem decoded (e : Words) (wr : Bool) (p : LayoutRead.Entry) :
    contribution e wr (LayoutRead.decode p) = factor e (DelegationCells.pick wr p) := by
  cases wr <;> rfl

variable (t : Emission.Table App.layout)

def ordinaryValue (e : Words) (wr : Bool) (i : Slot) (r : Fin (Cells.rows i)) :=
  ∏ j, contribution e wr ((t.cycle i r).atLane j)

def ordinaryTotal (e : Words) (wr : Bool) (i : Slot) :=
  ∏ r : t.Active i, ordinaryValue t e wr i r.val

def windowTotal (e : Words) (wr : Bool) (i : Slot) :=
  ∏ k, ∏ x, contribution e wr (t.word i k x)

def ends (e : Words) (wr : Bool) :=
  (∏ j, contribution e wr (t.reg j)) * contribution e wr t.pc

theorem split_trace (e : Words) (wr : Bool) :
    NativeSampler.Memory.accumulated id (challenge e)
      (if wr then (trace11 t).writes else (trace11 t).reads) =
      (∏ i, ordinaryTotal t e wr i * windowTotal t e wr i) * ends t e wr := by
  have side : (if wr then (trace11 t).writes else (trace11 t).reads) = t.side (select wr) := by
    have dec := Rows.decodes t (by decide)
    cases wr
    · exact dec.1
    · exact dec.2
  rw [side,NativeSampler.Memory.accumulated,Table.side,Multiset.map_map]
  change (∏ o, contribution e wr (t.leaf o)) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,
      Fintype.prod_sigma,Fintype.prod_sigma,Finset.prod_mul_distrib,Fintype.prod_unique (ι := Unit)]
  simp only [Fintype.prod_prod_type,Table.leaf,ordinaryTotal,ordinaryValue,windowTotal,ends]

def result (d : Masks.Jobs) (tops e : Words) (wr : Bool) (i : Slot)
    (r : Fin (Cells.rows i)) : L :=
  if i = 6 then
    ∏ k : Fin 8, factor e (DelegationCells.pick wr (Masks.window d tops k.val r.val))
  else if r.val < Masks.lengths i then ∏ j, lane d e i r wr j else 1

theorem result_exact (ok : Masks.capture ws tops d = true)
    (e : Words) (wr : Bool) (i : Slot) (r : Fin (Cells.rows i)) :
    output (input d tops e i r) i wr = some (result d tops e wr i r) := by
  unfold result
  split
  · next eq => subst i; rw [window_product,Fin.prod_ofFn]
  · next ne => rw [ordinary_product ok e i ne,Fin.prod_ofFn]

theorem aggregate (ok : Masks.capture ws tops d = true)
    (e : Words) (wr : Bool) (i : Slot) :
    ordinaryTotal (Factors.table d tops) e wr i * windowTotal (Factors.table d tops) e wr i =
      ∏ r, result d tops e wr i r := by
  by_cases eq : i = 6
  · subst i
    have empty : IsEmpty ((Factors.table d tops).Active 6) := by
      constructor
      intro r
      have h := r.property
      change false = true at h
      contradiction
    rw [ordinaryTotal,Fintype.prod_empty,one_mul,windowTotal,Finset.prod_comm]
    change (∏ x : Fin (Cells.rows 6), ∏ k : Fin 8,
        contribution e wr (LayoutRead.decode (Masks.window d tops k.val x.val))) = _
    simp only [decoded,result,↓reduceIte]
  have none : IsEmpty (Fin (Positions.windows (App.layout i))) := by
    rw [Masks.windows,ite_eq_right eq]; infer_instance
  rw [windowTotal,Fintype.prod_empty,mul_one,ordinaryTotal]
  let p := fun r : Fin (Cells.rows i) => ((Factors.table d tops).cycle i r).execute = true
  have all : ∀ r : Fin (Cells.rows i), r ∈ Finset.univ.filter p ↔ p r := by simp
  refine Eq.trans (Finset.prod_subtype _ all (ordinaryValue (Factors.table d tops) e wr i)).symm ?_
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun r _ => ?_
  have mask := (Factors.captured ok).2.2.2 i r
  rw [result,ite_eq_right eq]
  change (if ((Factors.table d tops).cycle i r).execute = true then _ else _) = _
  rw [if_congr mask rfl rfl]
  congr 1
  unfold ordinaryValue
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (congrArg (contribution e wr) (Masks.at_lane d Factors.leaf tops i r j)).trans
    (decoded e wr _)

def terminal (e : Words) (wr : Bool) :=
  (∏ j : Fin 32, Host.Tower.decode (if wr then Host.first e j.val
      else Host.last e j.val (MemoryCells.triple observed j.val))) *
    Host.Tower.decode (Host.pc e (if wr then Statement.initialPC
      else MemoryCells.triple observed 32))

theorem endpoints (d : Masks.Jobs) (tops e : Words) (safe : Host.safe e) (wr : Bool) :
    ends (Factors.table d tops) e wr = terminal e wr := by
  unfold ends terminal
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun j _ => ?_
    change contribution e wr (LayoutRead.decode (MemoryCells.reg observed j.val)) = _
    rw [decoded]
    have h := MemoryCells.terminal_factors e safe observed j
    cases wr
    · exact h.1.symm
    · exact h.2.1.symm
  · change contribution e wr (LayoutRead.decode (MemoryCells.pc observed)) = _
    rw [decoded]
    have h := MemoryCells.terminal_factors e safe observed 0
    cases wr
    · exact h.2.2.1.symm
    · exact h.2.2.2.symm

/-- On each side the same table drives the ordered generated paths and
the multiset product in the soundness model. This does not assert that
the sixteen values read by the verifier are honest partial products. -/
theorem correspondence (ok : Masks.capture ws tops d = true)
    (e : Words) (safe : Host.safe e) (wr : Bool) :
    let tr := trace11 (Factors.table d tops)
    (∀ i r, output (input d tops e i r) i wr = some (result d tops e wr i r)) ∧
    NativeSampler.Memory.accumulated id (challenge e) (if wr then tr.writes else tr.reads) =
      (∏ i, ∏ r, result d tops e wr i r) * terminal e wr := by
  refine ⟨result_exact ok e wr,?_⟩
  rw [split_trace,endpoints _ _ _ safe]
  exact congrArg (· * terminal e wr) (Finset.prod_congr rfl fun i _ => aggregate ok e wr i)

end
#print axioms correspondence
#print axioms endpoints
#print axioms aggregate
#print axioms result_exact
#print axioms split_trace
#print axioms decoded
#print axioms window_product
#print axioms ordinary_product
#print axioms selector_value
#print axioms before
#print axioms cached
#print axioms inline_factor
#print axioms evaluate
#print axioms at_port
#print axioms wiring
#print axioms placement
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Products
