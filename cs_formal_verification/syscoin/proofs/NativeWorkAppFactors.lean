import NativeWorkAppMasks

/-!
Read the nine remaining Unrolled families' generated permutation cache
relations. Reuse the existing delegation decoder for family 1991.
Indices are physical memory columns. Interpret each linear form at a
row before making any assertion about a committed polynomial.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24576
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Factors
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Cells (Slot)
open MemoryCells (num raw load Scalar Flat rowClaims factor)
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

namespace Source
open Permutation (render)
def field := Poly.renderField

def space (s : String) : Option Lookup.Col := do
  if let some c := Permutation.readSpace s then return c
  let [v,6,6] := Simple.numerals s | none
  guard (s == "letas_claim=" ++ Permutation.source v ++
    ";letmutas_term:BabyBearExt6=BabyBearExt6::from_base(BabyBearField::ONE);" ++
    "field_ops::sub_assign(&mutas_term,&as_claim);field_ops::add_assign(&mutexpected,&as_term);")
  return ⟨Ext.R,[(p-Ext.R,v)]⟩

def indirect (s : String) : Option (Nat × Lookup.Col) := do
  if let some c := Permutation.readPart s then return c
  let [6,i,a,k,b,m] := Simple.numerals (s.replace "u32" "") | none
  guard (s == render "low" i
    ("letmutlow=" ++ Permutation.source a ++ ";field_ops::add_assign_base(&mutlow,&" ++ field k ++
      ",);letmutvar_offset=" ++ Permutation.source b ++ ";field_ops::mul_assign_by_base(&mutvar_offset,&" ++
      field m ++ ",);field_ops::add_assign(&mutlow,&var_offset);" ++
      "field_ops::mul_assign(&mutt_low,&low);"))
  return (i,⟨k,[(Ext.R,a),(m,b)]⟩)

def packed (s t : String) : Option (Nat × Lookup.Col) := do
  let [a,b,m] := Simple.numerals (s.replace "u32" "") | none
  let [6,i] := Simple.numerals t | none
  guard (s == "byteletlow=" ++ Permutation.source a ++ ";letmutcombined=" ++ Permutation.source b ++
    ";field_ops::mul_assign_by_base(&mutcombined,&" ++ field m ++
    ",);field_ops::add_assign(&mutcombined,&low);")
  guard (t == render "val" i "field_ops::mul_assign(&mutt_val,&combined);")
  return (i,⟨0,[(Ext.R,a),(m,b)]⟩)

def parts : List String → Option (List (Nat × Lookup.Col))
  | [] => some []
  | s::rest => do
    if s.startsWith "byte" then
      match rest with
      | [] => none
      | t::tail => return (← packed s t) :: (← parts tail)
    else return (← indirect s) :: (← parts rest)

def relation (n : Nat) (s : String) : Option Permutation.Check := do
  let [before,after] := s.splitOn "letcached=" | none
  let [target,0,index] := Simple.numerals after | none
  guard (index == n && after == Permutation.source target ++
    ";ifexpected!=cachedreturnErr(E::gkr_permutation_cache_relation_failed(0usize," ++
    toString n ++ "usize));")
  let hd::rest := (before.replace "letlow=" "letmutt_byteletlow=").splitOn Permutation.pre | none
  guard (!rest.isEmpty)
  return ⟨target,← space hd,← parts rest⟩

def text : String := include_str "app_permutation.rs"

elab "appChecks" : term => do
  let ""::xs := (Poly.clean text).splitOn Permutation.start | throwError "cache preamble"
  let mut rows : List (List Permutation.Check) := []
  let mut rest := xs
  for len in [8,8,8,8,8,8,0,0,34,30,26] do
    let mut group : List Permutation.Check := []
    for k in [:len] do
      let s::tail := rest | throwError "missing cache relation"
      let some c := relation (k+1) s | throwError "cache relation {rows.length} {k+1}"
      group := c::group
      rest := tail
    rows := group.reverse::rows
  unless rest.isEmpty do throwError "trailing cache relation"
  return Lean.toExpr rows.reverse

def groups : List (List Permutation.Check) := appChecks
end Source

def checks (i : Slot) : List Permutation.Check :=
  if i = 7 then Delegation.Gate.permutations else Source.groups[i.val]?.getD []

def width (i : Slot) := arity (App.layout i).kind 3
def first : Slot → Nat := ![58,67,70,61,51,57,0,770,209,176,201]

theorem targets : ∀ i : Slot, (checks i).length = 2*width i ∧
    (checks i).map Permutation.Check.target = List.range' (first i) (2*width i) := by
  decide +kernel

open LayoutRead (Cell Entry)

def accumulate (m : Flat) (x : Scalar) (t : Nat × Nat) : Scalar :=
  MemoryCells.add x (MemoryCells.std (load m t.2) * MemoryCells.std (raw t.1))

def project (m : Flat) (c : Lookup.Col) : Scalar :=
  c.terms.foldl (accumulate m) (raw c.constant)

/-- In the generated checks, missing high address, timestamp or value
terms denote zero. Refuse every other order or duplication. -/
def readCell (m : Flat) (c : Permutation.Check) : Option Cell :=
  let z := num 0
  let s := project m c.space
  let f := project m
  match c.parts with
  | [(0,a),(1,b),(2,t),(3,u),(4,v),(5,w)] => some ⟨s,f a,f b,f t,f u,f v,f w⟩
  | [(0,a),(2,t),(3,u),(4,v),(5,w)] => some ⟨s,f a,z,f t,f u,f v,f w⟩
  | [(0,a),(2,t),(3,u)] => some ⟨s,f a,z,f t,f u,z,z⟩
  | [(0,a)] => some ⟨s,f a,z,z,z,z,z⟩
  | _ => none

section Interpretation
open Host.Tower (model_mul cast_limb pair_add)
open Native (liftWord)
noncomputable section

private theorem triple_sum (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem model_add (x y : Ext.Elem) :
    Host.Tower.decode (Ext.add x y) = Host.Tower.decode x + Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [Host.Tower.norm,Host.Tower.interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,pair_add,triple_sum]

private theorem scalar (n : Nat) : Host.Tower.decode (Poly.raw n) = liftWord n := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Poly.raw
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,cast_limb,
    liftWord,Native.fromRaw]

private theorem zero_raw : liftWord 0 = 0 := by
  simp [liftWord,Native.fromRaw]

private theorem model_zero : Host.Tower.decode Ext.zero = 0 := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq]

private theorem claim (m : Flat) (i : Nat) :
    Host.Tower.decode ((rowClaims m)[i]?.getD Ext.zero) = liftWord (load m i).val := by
  rw [rowClaims,List.getElem?_map,Array.getElem?_toList,load]
  cases m[i]? with
  | none => exact model_zero.trans zero_raw.symm
  | some w =>
    change Host.Tower.decode (Poly.raw w.toNat) = liftWord (w.toNat % prime)
    rw [scalar]
    simp only [liftWord,Native.fromRaw,cast_limb]

private theorem expand (e : Words) (c : Cell) :
    factor e c = liftWord c.space.val +
      (liftWord c.addressLo.val * Host.Tower.decode (Ext.get e 0) +
      (liftWord c.addressHi.val * Host.Tower.decode (Ext.get e 1) +
      (liftWord c.timeLo.val * Host.Tower.decode (Ext.get e 2) +
      (liftWord c.timeHi.val * Host.Tower.decode (Ext.get e 3) +
      (liftWord c.valueLo.val * Host.Tower.decode (Ext.get e 4) +
       liftWord c.valueHi.val * Host.Tower.decode (Ext.get e 5)))))) + Host.Tower.decode (Ext.get e 6) := by
  unfold factor NativeSampler.Memory.mix
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl
private theorem cast_raw (n : Nat) : liftWord (raw n).val = liftWord n := by
  change liftWord (n % prime) = liftWord n
  simp only [liftWord,Native.fromRaw,cast_limb]

private theorem cast_std (x : Scalar) : (MemoryCells.std x : L) = liftWord x.val := by
  rw [← MemoryCells.lift_num, MemoryCells.restore]

private theorem column (m : Flat) (c : Lookup.Col) :
    Host.Tower.decode (Lookup.evalCol c (rowClaims m)) = liftWord (project m c).val := by
  unfold Lookup.evalCol Lookup.linear project
  generalize e : Poly.raw c.constant = x
  generalize u : raw c.constant = y
  have eq : Host.Tower.decode x = liftWord y.val := by rw [← e,← u,scalar,cast_raw]
  clear e u
  induction c.terms generalizing x y with
  | nil => exact eq
  | cons t ts ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [model_add,model_mul,claim,scalar,eq,accumulate,MemoryCells.lift_add,
      Nat.cast_mul,cast_std,cast_std,cast_raw]

theorem at_row (e : Words) (m : Flat) (c : Permutation.Check) (v : Cell)
    (h : readCell m c = some v) :
    Host.Tower.decode (Permutation.expected e (rowClaims m) c) = factor e v := by
  obtain ⟨t,s,ps⟩ := c
  unfold readCell at h
  dsimp only at h
  split at h <;> cases h
  all_goals
    simp only [expand,Permutation.expected,List.foldl_cons,List.foldl_nil,
      model_add,model_mul,column,MemoryCells.lift_num,Nat.cast_zero]
    ring

end
end Interpretation

/-- Pairing of successive leaves shares two reads then two writes.
A virtual port in an odd width family is the only unpaired leaf. -/
def position (i : Slot) (j : Nat) (wr : Bool) :=
  4*(j/2) + j%2 + if wr then min 2 (width i - 2*(j/2)) else 0

def descriptor (i : Slot) (j : Nat) (wr : Bool) :=
  (checks i)[position i j wr]?.getD ⟨0,Permutation.literal 0,[]⟩

def bounded (n : Nat) (c : Permutation.Check) : Bool :=
  Lookup.fitsCol n c.space && c.parts.all (fun t => Lookup.fitsCol n t.2)

def form (c : Permutation.Check) : Bool :=
  match c.parts with
  | [(0,_),(1,_),(2,_),(3,_),(4,_),(5,_)] => true
  | [(0,_),(2,_),(3,_),(4,_),(5,_)] => true
  | [(0,_),(2,_),(3,_)] => true
  | [(0,_)] => true
  | _ => false

theorem legal : ∀ i : Slot, (checks i).all (fun c => bounded (Witness.width i) c && form c) = true := by
  decide +kernel

theorem coordinates : ∀ i : Slot, ∀ j : Fin (width i), ∀ wr : Bool,
    position i j.val wr < 2*width i := by
  decide +kernel

def addresses (i : Slot) :=
  (List.range (width i)).flatMap fun j => [position i j false,position i j true]

theorem inventory : ∀ i : Slot, (addresses i).insertionSort (· ≤ ·) = List.range (2*width i) := by
  decide +kernel

theorem unique (i : Slot) : (addresses i).Perm (List.range (2*width i)) := by
  rw [← inventory i]
  exact (List.perm_insertionSort _ _).symm

theorem lookup (i : Slot) (j : Fin (width i)) (wr : Bool) :
    let c := descriptor i j.val wr
    (checks i)[position i j.val wr]? = some c ∧
      bounded (Witness.width i) c = true ∧ form c = true := by
  have k := coordinates i j wr
  rw [← (targets i).1] at k
  simp only [descriptor,List.getElem?_eq_getElem k,Option.getD_some]
  exact ⟨trivial,Bool.and_eq_true_iff.mp (List.all_eq_true.mp (legal i) _ (List.getElem_mem k))⟩

def value (m : Flat) (c : Permutation.Check) :=
  (readCell m c).getD ⟨num 0,num 0,num 0,num 0,num 0,num 0,num 0⟩

def leaf : Masks.Values := fun i m j =>
  (value m (descriptor i j false),value m (descriptor i j true))

theorem valid_form (m : Flat) (c : Permutation.Check) (h : form c = true) :
    readCell m c = some (value m c) := by
  unfold form at h
  split at h <;> first | contradiction | simp [value,readCell, *]

theorem generated (e : Words) (m : Flat) (i : Slot) (j : Fin (width i)) (wr : Bool) :
    Host.Tower.decode (Permutation.expected e (rowClaims m) (descriptor i j.val wr)) =
      factor e (DelegationCells.pick wr (leaf i m j.val)) := by
  have eq := at_row e m _ _ (valid_form m _ (lookup i j wr).2.2)
  cases wr <;> exact eq

/-- The slot supplied by the independently checked 1991 packets gives
the same factor on both sides, for every choice of challenges. -/
theorem original_blake (e : Words) (m : Flat) (j : Fin 44) (wr : Bool) :
    factor e (DelegationCells.pick wr (leaf 7 m j.val)) =
      factor e (DelegationCells.pick wr (DelegationCells.leaf m j.val)) := by
  have old := DelegationCells.generated_factor e m j wr
  have pos : ∀ (k : Fin 44) (b : Bool), position 7 k.val b = DelegationCells.pos k.val b := by
    decide +kernel
  have get := (lookup 7 j wr).1
  rw [pos j wr] at get
  change Delegation.Gate.permutations[DelegationCells.pos j.val wr]? = _ at get
  rw [get,Option.map_some] at old
  exact (generated e m 7 j wr).symm.trans (Option.some.inj old)

noncomputable def table (d : Masks.Jobs) (tops : Words) :=
  Masks.table d tops leaf

/-- The masked read and write leaves in the same table now have no
free decoder input. The correspondence from generated verifier checks
to actual prover products and committed evaluations is separate. -/
theorem emitted (d : Masks.Jobs) (tops : Words) (e : Words) (i : Slot)
    (r : (table d tops).Active i) (j : Fin (width i)) (wr : Bool) :
    let m := Masks.physical d i r.val
    let pair := leaf i m j.val
    (table d tops).leaf (.inl (.inl ⟨i,r,j⟩)) = LayoutRead.decode pair ∧
    ((checks i)[position i j.val wr]?).map
      (fun c => Host.Tower.decode (Permutation.expected e (rowClaims m) c)) =
       some (factor e (DelegationCells.pick wr pair)) := by
  refine ⟨Masks.at_lane d leaf tops i r.val j,?_⟩
  rw [(lookup i j wr).1,Option.map_some,generated]

theorem captured {d : Masks.Jobs} {ws tops : Words} (ok : Masks.capture ws tops d = true) :
    let t := trace11 (table d tops)
    t.reads.card = 137198300 ∧ t.writes.card = 137198300 ∧ rows t = 137198300 ∧
      ∀ i (r : Fin (Cells.rows i)), ((table d tops).cycle i r).execute = true ↔
        r.val < Masks.lengths i := by
  obtain ⟨a,b,c,_,e⟩ := Masks.fixture d leaf ok
  exact ⟨a,b,c,e⟩

def encodeCol (c : Lookup.Col) :=
  [c.constant,c.terms.length] ++ c.terms.flatMap (fun t => [t.1,t.2])

def encode (i : Slot) (j : Nat) (wr : Bool) : List Nat :=
  let c := descriptor i j wr
  [(Witness.tag i).toNat,j,wr.toNat] ++ encodeCol c.space ++
    c.parts.flatMap (fun p => p.1 :: encodeCol p.2)

def projected : List (List Nat) :=
  (List.finRange 11).flatMap fun i =>
    (List.range (width i)).flatMap fun j => [encode i j false,encode i j true]

def sourceRows : String := include_str "app_layout.txt"

elab "physicalChecks" : term => do
  let mut rows : List (List Nat) := []
  for row in sourceRows.trimAscii.toString.splitOn "\n" do
    let some vals := (row.splitOn " ").mapM String.toNat? | throwError "layout column"
    rows := vals::rows
  unless rows.length == 226 do throwError "layout length"
  return Lean.toExpr rows.reverse

def compiled : List (List Nat) := physicalChecks

/-- Compare all address, time and value coefficients against the
independent physical layout extraction, in read/write pairs per lane. -/
theorem layout_match : projected = compiled ∧ projected.length = 226 := by
  decide +kernel

/-- A referenced coefficient is always present in the checked physical
matrix. The value lookup never falls back to an absent column. -/
theorem coefficient {d : Masks.Jobs} {ws tops : Words} (ok : Masks.capture ws tops d = true)
    (i : Slot) (j : Fin (width i)) (wr : Bool) (r : Fin (Cells.rows i))
    (c : Lookup.Col) (inCell : c = (descriptor i j.val wr).space ∨
      ∃ k, (k,c) ∈ (descriptor i j.val wr).parts)
    (t : Nat × Nat) (used : t ∈ c.terms) :
    (Masks.physical d i r)[t.2]? = some ((d i).read t.2 r.val) ∧
      ((d i).read t.2 r.val).toNat < 2013265921 := by
  have bound := (lookup i j wr).2.1
  rw [bounded,Bool.and_eq_true,List.all_eq_true] at bound
  have fits : Lookup.fitsCol (Witness.width i) c = true := by
    rcases inCell with rfl | ⟨k,h⟩
    · exact bound.1
    · exact bound.2 (k,c) h
  rw [Lookup.fitsCol,Bool.and_eq_true,List.all_eq_true] at fits
  have lt := (of_decide_eq_true (fits.2 t used)).2
  simp only [Masks.capture,Masks.checkSlot,Bool.and_eq_true,List.all_eq_true] at ok
  have good := (ok.2 i (List.mem_finRange _)).1
  obtain ⟨_,_,_,_,_,valid⟩ := Masks.source good ⟨t.2,lt⟩ r
  refine ⟨?_,valid⟩
  simp only [Masks.physical,Masks.columns,Array.getElem?_ofFn,lt,↓reduceDIte]

open CPU.Bridge.Sequence.Observed (Observation)
open CPU.Bridge.Worker.RecordedRun (scheduler)
open CPU.Bridge.Worker.Events (plan)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

/-- With the generated decoder fixed, the worker replay uses the table
of checked jobs, register triples and standalone words. This statement
keeps the external data correspondence and fixed-scheduler hypotheses. -/
theorem registered {K : Type} (b : Blocks.Concrete.Scenario Blocks.Request K)
    {owner out ws : Words} {v : View} {r : Run} {st ev : List NC4.Sparse.Byte}
    {obs : List Observation} {d : Masks.Jobs} (ok : Witness.check owner ws = true)
    (dec : App.decode owner = some v) (work : replay (seed v) r st ev out obs = true)
    (data : Masks.capture ws v.tops d = true) :
    let s := Blake.hashes.hash (Witness.fresh (Witness.flat ws) v.tops)
    let t := table d v.tops
    rows (trace11 t) = 137198300 ∧
    out = Statement.challenges (Statement.workSeed s r.lo r.hi) ∧
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      CPU.Bridge.Sequence.Observed.scan 0 0 1 [] os = some xs ∧
      history s r xs = Blocks.Concrete.fixed (application (forTable b t) s xs) ∧
      ∀ g, CPU.Bridge.Simulates (application (forTable b t) s xs)
        CPU.workers g (plan (config s) (scheduler xs)) :=
  Masks.registered d leaf b ok dec work data

#print axioms registered
#print axioms coefficient
#print axioms layout_match
#print axioms captured
#print axioms emitted
#print axioms original_blake
#print axioms generated
#print axioms valid_form
#print axioms lookup
#print axioms unique
#print axioms inventory
#print axioms coordinates
#print axioms legal
#print axioms at_row
#print axioms targets
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.Factors
