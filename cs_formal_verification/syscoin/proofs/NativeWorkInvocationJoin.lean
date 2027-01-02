import NativeWorkDelegationCells
import NativeWorkLaunchSequence

/-!
FF09 fc708b6c9b1cb32fa3ccbca0d7e9217042d484be. One real standard Unified
sequence and one BLAKE2s delegation sequence. The executable part reads
the R6 tapes. No caller/worker tags or purported permutation are inputs.
Run check (or isolated for register exclusivity) on the job. Run linked
on its frame and the observed memory launch. Apply binding and installed
for the constructed catalog, or catalog for a combined book. The same
physical data must have been fixed for that source before the draw.
No assumption about hash injectivity, nonce success or deployment is used.
The list and multiset denotations below need never be materialized.

In riscv_transpiler/src/replayer/delegations/blake2_round_function.rs
91–124,210–256 there is one virtual register transition per round.
The second access is rs2 with zero read time and value. Unified calls
AddSubLuiAuipcMopDecoder (cs/src/gkr_circuits/unified_reduced_machine/decoder.rs:
226–229). In add_sub_family/decoder.rs:151–161 the immediate becomes
rs2_index. In prover/src/gkr/witness_gen/oracles/unified.rs:53–63,220–224
this supplies the address at access 1 for NonMem. See also
prover/src/gkr/witness_gen/family_circuits/memory.rs:370–385 (RAM flag),
cs/src/gkr_compiler/memory_like_grand_product.rs:502–521 (reverse port)
and execution_prover/src/tracing/tracer.rs:296–332 (family queues).
We check the order directly on the two input tapes.
Opcode authenticity and provenance of the two tapes are separate obligations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.InvocationJoin

open DelegationCells
open MemoryCells (Flat num load std clock bit entry)
open LayoutRead (Cell Entry)
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6
open Blocks.Concrete
attribute [local instance] pPrime quadFact cubicFact

/-- Route by mask, address space and low CSR. A malformed high limb
must fail the subsequent full call check rather than silently disappear. -/
def selected (u : Flat) : Bool :=
  bit u 21 && load u 9 == num 0 && load u 10 == num Delegation.kind

/-- Consume n consecutive Unified rows from i. k is the next unconsumed
delegation row. The bound is tested before touching the worker tape. -/
def advance (u b : Nat → Flat) (limit : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, k => some k
  | n+1, i, k =>
    let m := u i
    if selected m then
      if k < limit && callOK m (b k) then advance u b limit n (i+1) (k+1)
      else none
    else advance u b limit n (i+1) k

def matchesRows (u b : Nat → Flat) (n limit : Nat) :=
  advance u b limit n 0 0 == some limit

def check (a : Job) :=
  a.check && matchesRows a.piece.row (a.blake.row false) a.main.used a.blake.used

def callers (u : Nat → Flat) (i n : Nat) :=
  (List.range' i n).filter (fun j => selected (u j))

def alignedRows (u b : Nat → Flat) (n limit i k : Nat) :=
  List.Forall₂ (fun j l => callOK (u j) (b l) = true)
    (callers u i n) (List.range' k (limit - k))

theorem advance_add (u b : Nat → Flat) (limit m n i k : Nat) :
    advance u b limit (m+n) i k =
      (advance u b limit m i k).bind (advance u b limit n (i+m)) := by
  induction m generalizing i k with
  | zero => simp [advance]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [advance]
    split
    · split
      · rw [ih,show i+1+m = i+(m+1) by omega]
      · rfl
    · rw [ih,show i+1+m = i+(m+1) by omega]

theorem exact_scan (u b : Nat → Flat) (limit n i k : Nat) (hk : k ≤ limit) :
    advance u b limit n i k = some limit ↔ alignedRows u b n limit i k := by
  unfold alignedRows callers
  induction n generalizing i k with
  | zero =>
    simp only [advance,Option.some.injEq,List.range'_zero,List.filter_nil,
      List.forall₂_nil_left_iff,← List.length_eq_zero_iff,List.length_range']
    omega
  | succ n ih =>
    rw [advance,List.range'_succ,List.filter_cons]
    by_cases s : selected (u i) = true
    · simp only [s,↓reduceIte]
      by_cases t : k < limit
      · rw [show limit-k = (limit-(k+1))+1 by omega,List.range'_succ,List.forall₂_cons]
        simp only [t,decide_true,Bool.true_and]
        split
        · rename_i h
          rw [ih _ _ t, and_iff_right h]
        · rename_i h
          simp [h]
      · have eq : limit-k = 0 := by omega
        simp [t,eq]
    · simp only [s]
      exact ih _ _ hk

variable {a : Job} {u b : Flat}

def indices (a : Job) := callers a.piece.row 0 a.main.used

def paired (a : Job) (i k : Nat) :=
  callOK (a.piece.row i) (a.blake.row false k) = true

theorem check_iff (a : Job) : check a = true ↔ a.check = true ∧
    List.Forall₂ (paired a) (indices a) (List.range a.blake.used) := by
  rw [check,Bool.and_eq_true,matchesRows,beq_iff_eq,exact_scan _ _ _ _ _ _ (Nat.zero_le _),
    List.range_eq_range']
  rfl

private theorem standard {n : Nat} (h : n < prime) : std (num n) = n := by
  change (n * Ext.R % prime * Ext.Rinv) % prime = n
  rw [Nat.mod_mul_mod,Nat.mul_assoc,← Nat.mul_mod_mod,Ext.radix.2,Nat.mul_one,
    Nat.mod_eq_of_lt h]

def issue (m : Flat) : Syscoin.DelegationCoverage.Request :=
  ⟨Delegation.kind, clock m % 524288 + 1, clock m / 524288⟩

def service (m : Flat) : Syscoin.DelegationCoverage.Request :=
  ⟨Delegation.kind, std (load m 223), std (load m 224)⟩

theorem times (ok : callOK u b = true) :
    issue u = service b ∧ inv b = clock u + 1 ∧
    (∀ j : Fin 43, (leaf b j.val).2.timeLo = num ((clock u + 3) % 524288) ∧
      (leaf b j.val).2.timeHi = num ((clock u + 3) / 524288)) := by
  simp only [callOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨v,_⟩,w⟩,_,_,_,_,_,_,_,z,k⟩ := ok
  have bound := ((MemoryCells.row_iff _).mp v).bound
  have lo : std (load b 223) = clock u % 524288 + 1 := by
    rw [z, standard (by change _ < 2013265921; omega)]
  have hi : std (load b 224) = clock u / 524288 := by
    rw [k, standard (by change _ < 2013265921; omega)]
  have eq : inv b = clock u + 1 := by rw [inv,lo,hi]; omega
  refine ⟨by rw [issue,service,lo,hi],eq,fun j => ?_⟩
  have h := write_time w j
  rw [eq] at h
  exact h

private theorem parallel {α : Type} {xs ys : List Nat} (h : List.Forall₂ (paired a) xs ys)
    (f g : Nat → α) (same : ∀ i k, paired a i k → f i = g k) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,same _ _ h,ih]

theorem coverage (ok : check a = true) :
    (indices a).Nodup ∧ (indices a).length = a.blake.used ∧
    (∀ i, i ∈ indices a ↔ i < a.main.used ∧ selected (a.piece.row i) = true) ∧
    (indices a).map (fun i => issue (a.piece.row i)) =
      (List.range a.blake.used).map (fun k => service (a.blake.row false k)) := by
  have h := ((check_iff _).mp ok).2
  refine ⟨(List.nodup_range' _).filter _, h.length_eq.trans List.length_range, ?_,
    parallel h _ _ (fun _ _ e => (times e).1)⟩
  intro i
  rw [indices,callers,← List.range_eq_range',List.mem_filter,List.mem_range]

/-- Characterization over the entire physical tapes, including padding.
A RAM address with the same low limb as the CSR is not a request. -/
theorem physical (ok : check a = true) :
    (∀ i : Fin (2^24), i.val ∈ indices a ↔
      bit (a.piece.row i.val) 21 = true ∧ load (a.piece.row i.val) 9 = num 0 ∧
      load (a.piece.row i.val) 10 = num 1991) ∧
    (∀ k : Fin (2^20), k.val ∈ List.range a.blake.used ↔
      bit (a.blake.row false k.val) 222 = true) := by
  have good := ((check_iff _).mp ok).1
  constructor
  · intro i
    simp only [Job.check,Bool.and_eq_true] at good
    have h := (row_at good.1.2 i).2
    simp only [accept,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at h
    have mask : bit (a.piece.row i.val) 21 = true ↔ i.val < a.main.used := by
      rw [show bit (a.piece.row i.val) 21 = _ from h.2,decide_eq_true_eq]
    rw [(coverage ok).2.2.1]
    simp only [selected,Bool.and_eq_true,beq_iff_eq,descriptors.2.2.1,mask,and_assoc,
      and_self_left]
  · intro k
    rw [List.mem_range]
    exact (blake_columns good k).1.symm

/-- k is the physical worker row, not a token identifier. -/
theorem kth (ok : check a = true) (k : Fin a.blake.used) :
    let i := (indices a)[k.val]'(by rw [(coverage ok).2.1]; exact k.isLt)
    let m := a.piece.row i
    let w := a.blake.row false k.val
    i < a.main.used ∧ selected m = true ∧ bit m 21 = true ∧ bit w 222 = true ∧
    inv w = clock m + 1 ∧ entry m 1 = (port w).swap := by
  have h := (coverage ok).2
  have l : k.val < (indices a).length := by rw [h.1]; exact k.isLt
  have r : k.val < (List.range a.blake.used).length := by simp
  have p := ((check_iff _).mp ok).2.get l r
  rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_range] at p
  have i := (h.2.1 _).mp (List.getElem_mem l)
  have rev := reversal p
  exact ⟨i.1,i.2,rev.1,rev.2.1,(times p).2.1,rev.2.2⟩

section Gates
open Gkr
open MemoryCells (rowClaims)
open Host.Tower (decode)
attribute [local irreducible] Generated.relations Delegation.Gate.permutations
  MemoryCells.factor Host.Tower.decode Permutation.expected

/-- Compare actual generated checks, including their different target
labels. Unified positions 1 and 3 (111 and 113) are reversed against
BLAKE2s positions 87 and 85 (857 and 855). -/
noncomputable def atCheck (e : Words) (m : Flat) (v : List Permutation.Check) (i : Nat) :=
  (v[i]?).map (fun d => decode (Permutation.expected e (rowClaims m) d))

private theorem unified_idx (wr : Bool) :
    Generated.relations.perm[if wr then 3 else 1]? =
      some (if wr then (MemoryCells.lane 1).2.check else (MemoryCells.lane 1).1.check) := by
  rw [MemoryCells.descriptors.1]
  cases wr <;> rfl

private theorem uval (u : Flat) (e : Words) (wr : Bool) :
    atCheck e u Generated.relations.perm (if wr then 3 else 1) =
      some (MemoryCells.factor e (pick wr (entry u 1))) := by
  rw [atCheck,unified_idx,Option.map_some]
  cases wr
  · exact congrArg some (MemoryCells.access_factor e u (MemoryCells.lane 1).1)
  · exact congrArg some (MemoryCells.access_factor e u (MemoryCells.lane 1).2)

private theorem bval (b : Flat) (e : Words) (wr : Bool) :
    atCheck e b Delegation.Gate.permutations (if wr then 85 else 87) =
      some (MemoryCells.factor e (pick (!wr) (port b))) := by
  have idx : (if wr then 85 else 87) = pos (43 : Fin 44).val (!wr) := by
    cases wr <;> rfl
  rw [idx,atCheck]
  exact generated_factor e b 43 (!wr)

private theorem gate_pair {x y : Option L} {j k : Entry} {e : Words} {wr : Bool}
    (lx : x = some (MemoryCells.factor e (pick wr j)))
    (ry : y = some (MemoryCells.factor e (pick (!wr) k))) (eq : j = k.swap) : x = y := by
  rw [lx,ry,eq]
  cases wr <;> rfl

theorem gates (ok : callOK u b = true) (e : Words) (wr : Bool) :
    atCheck e u Generated.relations.perm (if wr then 3 else 1) =
      atCheck e b Delegation.Gate.permutations (if wr then 85 else 87) :=
  gate_pair (uval u e wr) (bval b e wr) (reversal ok).2.2

end Gates

/-! Split the actual R6 serialization at exactly two lanes per invocation.
All window entries (including those on disabled cycles) and all 33
terminal entries stay in the remainder. -/
private def body (c : LayoutRead.Columns) (i n w : Nat) :=
  Rows.each fun r : Fin n =>
    if c.execute i r.val then List.ofFn (LayoutRead.lane (n := w) c i r.val) else []

private def sets (c : LayoutRead.Columns) (i w : Nat) :=
  Rows.each fun x : Fin (2^24) =>
    List.ofFn fun j : Fin w => c.word i j.val x.val

private def ends (c : LayoutRead.Columns) :=
  List.ofFn (fun j : Fin 32 => c.reg j.val) ++ [c.pc]

private theorem each_two (f : Fin 2 → List Entry) : Rows.each f = f 0 ++ f 1 := by
  simp [Rows.each,List.ofFn_succ]

private theorem segments (a : Job) :
    a.emitted =
      ((body a.columns 0 (2^24) 4 ++ sets a.columns 0 2) ++
       (body a.columns 1 (2^20) 44 ++ sets a.columns 1 0)) ++ ends a.columns := by
  unfold Job.emitted LayoutRead.serialization
  erw [each_two]
  rfl

private theorem prefix_body (c : LayoutRead.Columns) (i n w k : Nat)
    (size : k ≤ n) (h : ∀ r < n, c.execute i r = true ↔ r < k) :
    body c i n w = (List.range k).flatMap
      (fun r => List.ofFn (LayoutRead.lane (n := w) c i r)) := by
  let f (r : Nat) := List.ofFn (LayoutRead.lane (n := w) c i r)
  let g (r : Nat) := if c.execute i r then f r else []
  have eq : List.ofFn (fun r : Fin n => g r.val) = (List.range n).map g := by
    apply List.ext_getElem <;> simp
  change (List.ofFn (fun r : Fin n => g r.val)).flatten = (List.range k).flatMap f
  rw [eq,← List.flatMap_def,← Nat.add_sub_of_le size,List.range_add,List.flatMap_append]
  have tail : ((List.range (n-k)).map (fun x => k+x)).flatMap g = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have hx' := List.mem_range.mp hx
    exact ite_eq_right (mt (h _ (by omega)).mp (by omega))
  rw [tail,List.append_nil]
  refine List.flatMap_congr fun r hr => ?_
  have l := List.mem_range.mp hr
  exact ite_eq_left ((h r (by omega)).mpr l)

private def uRow (m : Flat) :=
  [entry m 0, entry m 1, entry m 2, entry m 3]

private def uRest (m : Flat) :=
  if selected m then [entry m 0, entry m 2, entry m 3] else uRow m

private def bRest (m : Flat) :=
  List.ofFn fun j : Fin 43 => leaf m j.val

private def bRow (m : Flat) := bRest m ++ [port m]

private theorem full_u (ok : a.check = true) :
    body a.columns 0 (2^24) 4 =
      (List.range a.main.used).flatMap (fun r => uRow (a.piece.row r)) := by
  simp only [Job.check,Bool.and_eq_true] at ok
  have size : a.main.used ≤ 2^24 := (row_at ok.1.2 ⟨0,by decide⟩).1
  have mask : ∀ r < 2^24, a.columns.execute 0 r = true ↔ r < a.main.used := by
    intro r hr
    have x := (row_at ok.1.2 ⟨r,hr⟩).2
    simp only [accept,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at x
    change bit (a.main.row true r) 21 = true ↔ _
    rw [x.2,decide_eq_true_eq]
  rw [prefix_body _ _ _ _ _ size mask]
  apply List.flatMap_congr
  intro r _
  rfl

private theorem full_b (ok : a.check = true) :
    body a.columns 1 (2^20) 44 =
      (List.range a.blake.used).flatMap (fun r => bRow (a.blake.row false r)) := by
  have h := ok
  simp only [Job.check,Bool.and_eq_true] at h
  have size : a.blake.used ≤ 2^20 := (row_at h.2 ⟨0,by decide⟩).1
  rw [prefix_body _ _ _ _ _ size (fun r hr => (blake_columns ok ⟨r,hr⟩).1)]
  apply List.flatMap_congr
  intro r hr
  have l := lt_of_lt_of_le (List.mem_range.mp hr) size
  rw [funext (blake_columns ok ⟨r,l⟩).2.1,List.ofFn_succ',List.concat_eq_append]
  rfl

private theorem split_u (f : Nat → Flat) (xs : List Nat) :
    (↑(xs.flatMap (fun i => uRow (f i))) : Multiset Entry) =
      ↑((xs.filter (fun i => selected (f i))).map (fun i => entry (f i) 1)) +
      ↑(xs.flatMap (fun i => uRest (f i))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,← Multiset.coe_add,ih,List.filter_cons,List.flatMap_cons,
      ← Multiset.coe_add,uRest]
    split
    · have eq : (↑(uRow (f x)) : Multiset Entry) =
          ↑[entry (f x) 1] + ↑[entry (f x) 0,entry (f x) 2,entry (f x) 3] :=
        Quot.sound (List.Perm.swap _ _ _)
      rw [eq,List.map_cons]
      conv_rhs =>
        lhs
        rw [show ∀ (y : Entry) (ys : List Entry), (↑(y :: ys) : Multiset Entry) = ↑[y] + ↑ys
          from fun _ _ => rfl]
      ac_rfl
    · ac_rfl

private theorem split_b (f : Nat → Flat) (xs : List Nat) :
    (↑(xs.flatMap (fun i => bRow (f i))) : Multiset Entry) =
      ↑(xs.map (fun i => port (f i))) +
      ↑(xs.flatMap (fun i => bRest (f i))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,← Multiset.coe_add,ih,bRow,← Multiset.coe_add,
      List.flatMap_cons,← Multiset.coe_add,List.map_cons]
    conv_rhs =>
      lhs
      rw [show ∀ (y : Entry) (ys : List Entry), (↑(y :: ys) : Multiset Entry) = ↑[y] + ↑ys
        from fun _ _ => rfl]
    ac_rfl

def ports (a : Job) : Multiset Entry :=
  ↑((List.range a.blake.used).map fun k => port (a.blake.row false k))

/-- Only the selected rs2 lanes and the last delegation lanes are removed. -/
def remainder (a : Job) : Multiset Entry :=
  ↑((List.range a.main.used).flatMap (fun i => uRest (a.piece.row i))) +
  ↑(sets a.columns 0 2) +
  ↑((List.range a.blake.used).flatMap (fun k => bRest (a.blake.row false k))) +
  ↑(sets a.columns 1 0) + ↑(ends a.columns)

private theorem regroup (u v x y z w e : Multiset Entry) :
    ((u+x)+y+((v+z)+w))+e = u+v+(x+y+z+w+e) := by ac_rfl

theorem decomposition (ok : check a = true) :
    (↑a.emitted : Multiset Entry) = (ports a).map Prod.swap + ports a + remainder a := by
  obtain ⟨good,rel⟩ := (check_iff _).mp ok
  have eq := parallel rel (fun i => entry (a.piece.row i) 1)
    (fun k => (port (a.blake.row false k)).swap) (fun _ _ h => (reversal h).2.2)
  rw [indices,callers,← List.range_eq_range'] at eq
  rw [segments,full_u good,full_b good]
  simp only [← Multiset.coe_add]
  rw [split_u,split_b,eq,ports,Multiset.map_coe,List.map_map,remainder]
  exact regroup _ _ _ _ _ _ _

/-! A separate, stronger check excludes any additional virtual register
traffic outside the joined slots. Only Unified can supply a variable
register number there. Worker register numbers are literal descriptors. -/
def ordinaryCell (c : Cell) : Bool :=
  if c.space = num 0 then decide (std c.addressLo < 32 ∧ c.addressHi = num 0) else true

def ordinaryEntry (x : Entry) := ordinaryCell x.1 && ordinaryCell x.2

def isolated (a : Job) : Bool :=
  check a && MemoryCells.every
    (fun i => (uRest (a.piece.row i)).all ordinaryEntry) a.main.used

private theorem checkedAll {f : Nat → Bool} {n : Nat}
    (h : MemoryCells.every f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [MemoryCells.every] at h
    split at h
    · rename_i eq
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | rfl
      · exact ih h _ k
      · exact eq
    · contradiction

private theorem worker_ordinary (m : Flat) (j : Fin 43) :
    ordinaryEntry (leaf m j.val) = true := by
  have x : j.val ≠ 43 := by omega
  rw [leaf,ite_eq_right x]
  have h : ∀ q : Query, q = query j.val →
      (q.space = .fixed 1 ∨ (q.space = .fixed 0 ∧ q.hi = none ∧
       (q.lo = .fixed 10 ∨ q.lo = .fixed 11 ∨ q.lo = .fixed 12))) := by
    rintro _ rfl
    unfold query
    split_ifs <;> simp
  rcases h _ rfl with ram | ⟨reg,hi,lo⟩
  · simp only [access,MemoryCells.Access.cell,ram,ordinaryEntry,ordinaryCell]
    rfl
  · rcases lo with lo|lo|lo <;>
      simp only [access,MemoryCells.Access.cell,reg,hi,lo,ordinaryEntry,ordinaryCell,
        MemoryCells.Ref.get,Option.map_none,Option.getD_none,↓reduceIte] <;> decide +kernel

private theorem member {n : Nat} {f : Fin n → List Entry} {x : Entry}
    (h : x ∈ Rows.each f) : ∃ i, x ∈ f i := by
  obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact ⟨i,hx⟩

private theorem sets_ordinary (a : Job) (i n : Nat) (x : Entry)
    (h : x ∈ sets a.columns i n) : ordinaryEntry x = true := by
  obtain ⟨r,hx⟩ := member h
  obtain ⟨w,rfl⟩ := List.mem_ofFn.mp hx
  rfl

private theorem ends_ordinary (a : Job) (x : Entry) (h : x ∈ ends a.columns) :
    ordinaryEntry x = true := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    have low := standard (show i.val < prime from lt_trans i.isLt (by decide))
    change (ordinaryCell (MemoryCells.reg a.frame.terminal i.val).1 &&
      ordinaryCell (MemoryCells.reg a.frame.terminal i.val).2) = true
    simp only [MemoryCells.reg,MemoryCells.finalCell,ordinaryCell,low,i.isLt,
      ↓reduceIte,and_self,decide_true,Bool.and_self]
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem isolation (ok : isolated a = true) :
    check a = true ∧ ∀ x ∈ remainder a, ordinaryEntry x = true := by
  rw [isolated,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  intro x h
  simp only [remainder,Multiset.mem_add,Multiset.mem_coe] at h
  rcases h with (((h|h)|h)|h)|h
  · obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
    exact List.all_eq_true.mp (checkedAll ok.2 i (List.mem_range.mp hi)) x hx
  · exact sets_ordinary _ _ _ _ h
  · obtain ⟨k,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact worker_ordinary _ _
  · exact sets_ordinary _ _ _ _ h
  · exact ends_ordinary _ _ h

/-- Filtering the serialized pairs by register range alone recovers
precisely the two orientations of every delegation port. -/
theorem channel (ok : isolated a = true) :
    (↑a.emitted : Multiset Entry).filter (fun x => ordinaryEntry x = false) =
      (ports a).map Prod.swap + ports a := by
  obtain ⟨good,free⟩ := isolation ok
  have only (x : Entry) (h : x ∈ ports a) :
      ordinaryEntry x = false ∧ ordinaryEntry x.swap = false := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp h)
    have tag := standard (show 1991 < prime by decide)
    simp only [port,ordinaryEntry,ordinaryCell,Prod.fst_swap,Prod.snd_swap,descriptors.2.2.1,
      tag,↓reduceIte]
    decide
  rw [decomposition good,Multiset.filter_add,
    (Multiset.filter_eq_nil (s := remainder a)).mpr (fun x hx => by simp [free x hx]),add_zero]
  apply Multiset.filter_eq_self.mpr
  intro x hx
  rcases Multiset.mem_add.mp hx with h|h
  · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
    exact (only y hy).2
  · exact (only x h).1

open NativeSampler.Memory (Trace accumulated value bad mem_bad)
open Native (encoding)
open NativeMemoryTrials (Draw)

noncomputable def reads (s : Multiset Entry) := s.map (fun e => e.1.row)
noncomputable def writes (s : Multiset Entry) := s.map (fun e => e.2.row)
noncomputable def common (a : Job) := writes (ports a) + reads (ports a)

theorem sides (ok : check a = true) :
    let t := a.trace ((check_iff _).mp ok).1
    t.reads = common a + reads (remainder a) ∧
    t.writes = common a + writes (remainder a) ∧
    (common a).card = 2 * a.blake.used := by
  have hr : (a.trace ((check_iff _).mp ok).1).reads = reads ↑a.emitted := by
    simp only [Job.trace,Job.sides,LayoutRead.Sides.trace,reads,Multiset.map_coe,List.map_map]
    rfl
  have hw : (a.trace ((check_iff _).mp ok).1).writes = writes ↑a.emitted := by
    simp only [Job.trace,Job.sides,LayoutRead.Sides.trace,writes,Multiset.map_coe,List.map_map]
    rfl
  dsimp only
  rw [hr,hw,decomposition ok]
  simp only [common,reads,writes,Multiset.map_add,Multiset.map_map,Function.comp_def,
    Prod.fst_swap,Prod.snd_swap]
  refine ⟨trivial,?_,?_⟩
  · rw [add_comm ((ports a).map (fun x => x.1.row))]
  · simp only [Multiset.card_add,Multiset.card_map,ports,Multiset.coe_card,
      List.length_map,List.length_range,two_mul]

theorem residual_count (ok : check a = true) :
    (remainder a).card + 2 * a.blake.used = a.count ∧ a.count ≤ 146800673 := by
  obtain ⟨hr,_,size⟩ := sides ok
  obtain ⟨h,_,cap⟩ := cardinalities ((check_iff _).mp ok).1
  rw [hr,Multiset.card_add,size,reads,Multiset.card_map,add_comm] at h
  exact ⟨h,cap⟩

/-- Exact residual event. A common zero makes both products zero even
when the remaining factors differ. No division or nonzero premise. -/
def residual (a : Job) (d : Draw) : Prop :=
  reads (remainder a) ≠ writes (remainder a) ∧
    (accumulated (value encoding) d (reads (remainder a)) =
       accumulated (value encoding) d (writes (remainder a)) ∨
     accumulated (value encoding) d (common a) = 0)

theorem bad_iff (ok : check a = true) (d : Draw) :
    d ∈ bad (a.trace ((check_iff _).mp ok).1) ↔ residual a d := by
  obtain ⟨hr,hw,_⟩ := sides ok
  rw [mem_bad,hr,hw]
  simp only [residual,accumulated,Multiset.map_add,Multiset.prod_add,
    ne_eq,add_right_inj,mul_eq_mul_left_iff]

attribute [local irreducible] Job.trace NativeMemoryTrials.action NativeMemoryTrials.space
  NativeSampler.limit bad NativeSampler.LookupWork.accepted Fintype.card

theorem hit_iff (ok : check a = true) (x : FreshTrials.Reply Draw)
    (live : x ∈ FreshTrials.draws NativeMemoryTrials.space) :
    x ∈ FreshTrials.hits (NativeMemoryTrials.action (a.trace ((check_iff _).mp ok).1)).choice ↔
      x.2.1 ≤ (NativeSampler.limit - 1) >>> 19 ∧ residual a x.2.2 := by
  exact (NativeMemoryTrials.hit_iff _ _ live).trans (and_congr_right fun _ =>
    (mem_bad _ _).symm.trans (bad_iff ok _))

/-- Geometry and price need the R6 check only. A rejected join does
not remove an attempt from the catalog or earn a lower price. -/
theorem geometry_two (ok : a.check = true) : Geometry (a.trace ok) 2 :=
  Emission.geometry a.frame.caps 0 _ (inventory_exact _).1 (decodes ok)

/-- Keep the full program charge, in units of 2^-209. The original
Memory.credited_twice applies directly to (a.trace ok). -/
theorem uniform (ok : a.check = true) :
    FreshTrials.price (NativeMemoryTrials.action (a.trace ok)).choice = program :=
  (NativeMemoryTrials.charge (a.trace ok)).2

section Catalog
open CPU.Bridge.Sequence
open CPU.Bridge.Worker (Key)

/-- The same table for every probe, including retries and discarded starts.
Only the R6 frame is needed to construct the component inventory. -/
noncomputable def work (a : Job) : Physical.Work Words :=
  .memory a.frame.caps 0
    (fun _ => LayoutRead.table (inventory a.frame.caps.bins 0) a.columns)
    (by rw [(inventory_exact _).1]; decide)

private theorem sameTrace {s t : Trace} (hr : s.reads = t.reads) (hw : s.writes = t.writes) :
    s = t := by
  cases s
  cases t
  congr

theorem work_rows (ok : a.check = true) (fallback : Trace) (i : Key) :
    (work a).rows fallback i = a.trace ok := by
  let d := LayoutRead.table (inventory a.frame.caps.bins 0) a.columns
  have small : (CPU.indices a.frame.caps.bins).length ≤ 2^13 + 8 := by
    rw [← CPU.cap_count,(inventory_exact _).1]
    decide
  change Rows.trace d small = a.trace ok
  have r := Rows.decodes d small
  have s := decodes ok
  exact sameTrace (r.1.trans s.1.symm) (r.2.trans s.2.symm)

/-- The complete memory message in the two-sequence shape. See
circuit_defs/trace_and_split/src/lib.rs:489–562 and
execution_prover/src/prover/baby_bear/proof_artifacts.rs:353–387. Terminal
triples here are ordinary words. Physical rows use raw Montgomery words. -/
def message (f : Frame) : Words :=
  (f.terminal ++ List.replicate 13 0) ++
  ([128,f.top0,f.top1] ++ List.replicate 13 0 ++ f.mainCap) ++
  Statement.blakeTag ++ f.blakeCap

def seed (f : Frame) : CPU.Bridge.Seed := Statement.digest (Blake.hashes.hash (message f))

theorem message_size {f : Frame} (ok : f.ok = true) : (message f).length = 400 := by
  simp only [Frame.ok,MemoryCells.tailOK,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  simp only [message,List.length_append,Statement.blakeTag,List.length_cons,List.length_nil,
    List.length_replicate,ok.1.1,ok.2.2.2.1,ok.2.2.2.2]

theorem archive_seed {w : Words} (h : Archive.shape w = true) :
    seed (Archive.frame w) = Statement.digest (Archive.memory w).seed := by
  have eq : Statement.header (Archive.header w) =
      (Archive.frame w).terminal ++ List.replicate 13 0 := by
    change _ = ((Archive.header w).drop 128).take (96+3) ++ _
    rw [Statement.header,List.take_add,List.drop_drop]
  rw [seed,HashRead.Source.seed,Archive.memory,HashRead.Source.message,
    (Archive.shape_exact h).2.2.2.1,eq]
  rfl

/-- Install the mixed job at its own seed. A caller using this catalog
must use one consistent work entry on *every* occurrence of the seed. -/
noncomputable def book (a : Job) (other : CPU.Bridge.Seed → Physical.Work Words)
    (s : CPU.Bridge.Seed) : Physical.Work Words :=
  if s = seed a.frame then work a else other s

variable {K : Type} (base : Scenario Blocks.Request K)
  (other : CPU.Bridge.Seed → Physical.Work Words)

theorem installed (ok : a.check = true) (i : Key) :
    let model := Physical.model base (book a other)
    let p : Blocks.Request := (seed a.frame,i)
    model.trace p = a.trace ok ∧ model.test p = NativeMemoryTrials.action (a.trace ok) ∧
    Geometry (model.trace p) 2 := by
  have same : book a other (seed a.frame) = work a := ite_eq_left rfl
  simp only [Physical.model,same,work_rows ok]
  exact ⟨trivial,rfl,geometry_two ok⟩

theorem header_bound (a : Job) (key : Nat → Key) (n : Nat) :
    let h := Physical.header (book a other) (seed a.frame) key
    h.slot = .memory ∧ h.components = 2 ∧ h.bound (Physical.model base (book a other)) n := by
  refine ⟨?_,?_,Physical.bound _ _ _ _ _⟩ <;>
    simp only [Physical.header,book,ite_true] <;> rfl

/-- Check the four concrete source slices and the recorded launch header,
before any nonce or outcome is needed. In the one-delegation shape a
nonzero count alone would not distinguish different sequence counts. -/
def linked (f : Frame) (l : ProbePacket.Launch) : Bool :=
  f.ok && ProbePacket.header l &&
    match l.src with
    | .lookup .. => false
    | .memory h n ms ds =>
      decide (n = 1 ∧ Statement.header h = f.terminal ++ List.replicate 13 0 ∧
        ms = [128,f.top0,f.top1] ++ List.replicate 13 0 ++ f.mainCap ∧ ds = f.blakeCap)

attribute [local irreducible] Blake.hashes

theorem source {f : Frame} {l : ProbePacket.Launch} (ok : linked f l = true) :
    l.Valid ∧ l.src.slot = .memory ∧ l.src.message = message f ∧
    Statement.digest l.src.seed = seed f ∧
    (fun i => Statement.encode (l.seed i)) = seed f := by
  rw [linked,Bool.and_eq_true,Bool.and_eq_true,ProbePacket.header_iff] at ok
  have v := ok.1.2
  suffices e : l.src.slot = .memory ∧ l.src.message = message f by
    have s : Statement.digest l.src.seed = seed f := by
      rw [HashRead.Source.seed,e.2,seed]
    exact ⟨v,e.1,e.2,s,by rw [v.seed]; exact s⟩
  obtain ⟨_,h⟩ := ok
  cases hx : l.src with
  | lookup => rw [hx] at h; contradiction
  | memory hdr n ms ds =>
    rw [hx] at h
    obtain ⟨rfl,hd,rfl,rfl⟩ := of_decide_eq_true h
    exact ⟨rfl,by rw [HashRead.Source.message,hd]; rfl⟩

/-- Discharge the binding, slot, seed and width premises of the recorded
CPU launch interface. The scheduler and actual event bytes remain external. -/
theorem binding {l : ProbePacket.Launch} (ok : linked a.frame l = true) (det : Bool) :
    ∃ w : Fin CPU.workers,
      let c := Physical.config (book a other) (seed a.frame) w det
      CPU.Bridge.Worker.Binding c (Physical.model base (book a other)) CPU.workers ∧
      c.header.slot = l.src.slot ∧ c.seed = Statement.digest l.src.seed ∧ c.cores = l.cores := by
  obtain ⟨v,slot,_,s,_⟩ := source ok
  have w := v.cores
  refine ⟨⟨l.cores-1,by omega⟩,Physical.binding _ _ _ _ _,?_,s.symm,?_⟩
  · exact ((header_bound base other a CPU.Bridge.Worker.encode 0).1).trans slot.symm
  · change l.cores-1+1 = l.cores
    omega

/-- Any catalog containing this entry at the recorded seed has the
physical trace at every key, independently of how other jobs are supplied. -/
theorem catalog {l : ProbePacket.Launch} (ok : a.check = true)
    (link : linked a.frame l = true) (has : other (seed a.frame) = work a) (i : Key) :
    let model := Physical.model base other
    let p : Blocks.Request := (Statement.digest l.src.seed,i)
    model.trace p = a.trace ok ∧ model.test p = NativeMemoryTrials.action (a.trace ok) ∧
    Geometry (model.trace p) 2 := by
  simp only [Physical.model,(source link).2.2.2.1,has,work_rows ok]
  exact ⟨trivial,rfl,geometry_two ok⟩

end Catalog

/-! Small executable physical vectors, independent of any production
capture. The first invocation is just before the 19-bit carry. The next
one has high limb 1. The third deliberately repeats the second token. -/
namespace Vectors
open MemoryCells.Example (word vector)
open DelegationCells.Example (caller padding)

def firstWorker := DelegationCells.Example.active

def nextCaller := caller |>.set! 24 0 |>.set! 25 (word 1) |>.set! 28 (word 4)
def nextWorker := firstWorker |>.set! 223 (word 1) |>.set! 224 (word 1)

def main : Nat → Flat
  | 0 => caller
  | 1 => vector
  | _ => nextCaller

def worker : Nat → Flat
  | 0 => firstWorker
  | _ => nextWorker

theorem positive :
    callers main 0 4 = [0,2,3] ∧
    matchesRows main worker 4 3 = true ∧
    advance main worker 3 2 0 0 = some 1 ∧ advance main worker 3 2 2 1 = some 3 ∧
    inv firstWorker = 524285 ∧ inv nextWorker = 524289 := by
  decide +kernel

theorem controls :
    matchesRows main worker 4 2 = false ∧
    matchesRows main worker 3 3 = false ∧
    matchesRows main (fun k => worker (1-k)) 3 2 = false ∧
    matchesRows main (fun _ => firstWorker.set! 224 (word 1)) 1 1 = false ∧
    matchesRows (fun _ => caller.set! 11 (word 1)) worker 1 1 = false ∧
    matchesRows (fun _ => caller.set! 7 (word 1)) worker 1 1 = false ∧
    matchesRows main (fun _ => padding) 1 1 = false := by
  decide +kernel

#guard matchesRows main worker 4 3 && !matchesRows main worker 4 2
#guard !matchesRows main (fun k => worker (1-k)) 3 2

#guard (uRest caller).all ordinaryEntry && (uRest vector).all ordinaryEntry
#guard !(uRest (caller.set! 4 (word 1991))).all ordinaryEntry

end Vectors

#print axioms advance_add
#print axioms exact_scan
#print axioms check_iff
#print axioms times
#print axioms coverage
#print axioms physical
#print axioms kth
#print axioms gates
#print axioms decomposition
#print axioms isolation
#print axioms channel
#print axioms sides
#print axioms residual_count
#print axioms bad_iff
#print axioms hit_iff
#print axioms geometry_two
#print axioms uniform
#print axioms work_rows
#print axioms message_size
#print axioms archive_seed
#print axioms installed
#print axioms header_bound
#print axioms source
#print axioms binding
#print axioms catalog
#print axioms Vectors.positive
#print axioms Vectors.controls

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.InvocationJoin
