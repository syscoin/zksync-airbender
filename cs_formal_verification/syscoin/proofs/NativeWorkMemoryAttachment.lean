import NativeWorkDeliveries
import NativeWorkProbePacket
import NativeWorkAppCompiled
import NativeWorkAcceptedClasses
import NativeWorkOuterDelivery
import NativeMemoryStream

/-!
FF09 at 17aecfec02138b27e7580dd58fc12b363930c124.

One standard two-component memory reservation. Read the generated Unified
cache, both inline windows, the BLAKE2s permutation tree and the host tail
independently of the semantic emission list. Relate every factor to the
scenario at the actual seed and nonce, including losing and discarded work.
No list of purported products, proof header or successful report is input.

The comparison on the Boolean cube is an ordered denotation. Execute the
existing chunk and packet checks on the raw inputs. The lists over the
full row domains need not be materialized. Matching the export to the
physical caller and authenticating openings remain external.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttachment

open Blocks.Concrete
open NC4.Sidecar (Word Words)
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Syscoin.BabyBear6.E39610A6
open DelegationCells (Job pick)
open MemoryCells (Flat factor)
open LayoutRead (Entry)
open CPU.Bridge.Sequence
open CommitmentBook.App
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space
  NativeSampler.limit Fintype.card

/-! The seven raw lanes have six limbs apiece. The first word of the
work digest is separate. This translation works for any table reply. -/

def column (d : NativeMemoryTrials.Draw) (j : Nat) : NativeSampler.Memory.Lane :=
  if h : j < 6 then d.1 ⟨j,h⟩ else d.2

def external (d : NativeMemoryTrials.Draw) : Words :=
  List.ofFn fun k : Fin 42 =>
    reduceRaw (Statement.asWord (column d (k.val / 6) ⟨k.val % 6,Nat.mod_lt _ (by decide)⟩))

theorem get_raw (d : NativeMemoryTrials.Draw) (j : Nat) (hj : j < 7) :
    (Ext.get (external d) j).raw =
      fun i : Fin 6 => reduceRaw (Statement.asWord (column d j i)) := by
  rw [Ext.get,Ext.packed_raw]
  funext i
  have hk : 6*j+i.val < 42 := by omega
  have q : (6*j+i.val)/6 = j := by omega
  have r : (⟨(6*j+i.val)%6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
    apply Fin.ext
    dsimp
    omega
  rw [RetainedEpilogue.atWord,external,List.getElem?_ofFn,dite_eq_left hk]
  simp only [Option.getD,q,r]

theorem safe (d : NativeMemoryTrials.Draw) : Host.safe (external d) := by
  intro j hj i
  change ((Ext.get (external d) j).raw i).toNat < prime
  rw [get_raw d j hj,(reduce_raw _).1]
  exact Nat.mod_lt _ (by decide)

theorem decoded (d : NativeMemoryTrials.Draw) (j : Nat) (hj : j < 7) :
    Host.Tower.decode (Ext.get (external d) j) =
      NativeSampler.Memory.value Native.encoding (column d j) := by
  have red (w : Word) : ((reduceRaw w).toNat : F) = (w.toNat : F) := by
    rw [(reduce_raw w).1,Host.Tower.cast_limb]
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2
  rw [get_raw d j hj]
  simp only [Host.Tower.norm,Host.Tower.interp,red]
  rfl

theorem coefficients (d : NativeMemoryTrials.Draw) :
    Products.challenge (external d) = NativeMemoryStream.decode d := by
  apply Prod.ext
  · funext j
    have h : column d j.val = d.1 j := by rw [column,dite_eq_left j.isLt]
    exact (decoded d j.val (by omega)).trans
      (congrArg (NativeSampler.Memory.value Native.encoding) h)
  · exact decoded d 6 (by decide)

noncomputable def draw (s : Seed) (lo hi : Word) : NativeMemoryTrials.Draw :=
  NativeSampler.Memory.lanes (NativeMemoryStream.batch s lo hi)

theorem sampled (s : Seed) (lo hi : Word) (j : Fin 7) :
    column (draw s lo hi) j.val =
      NativeSampler.DrawLayout.sample (Statement.result s lo hi) j.val := by
  rw [← NativeMemoryStream.sampled s lo hi j,column]
  split
  · rfl
  · have h : j.val = 6 := by omega
    rw [h]
    rfl

/-- Concrete specialization, including the case of a rejected work word.
This is a value identity. It does not log six full reads at a one-lane probe. -/
theorem native_words (s : Seed) (lo hi : Word) :
    external (draw s lo hi) = Statement.challenges (Statement.workSeed s lo hi) := by
  have limb (j : Nat) (i : Fin 6) :
      Statement.asWord (NativeSampler.DrawLayout.sample (Statement.result s lo hi) j i) =
        Statement.lane (Statement.workSeed s lo hi) (1+j*6+i.val) := by
    rw [NativeSampler.DrawLayout.sample,Statement.concrete]
    rfl
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 42
  · have eq : column (draw s lo hi) (k/6) =
        NativeSampler.DrawLayout.sample (Statement.result s lo hi) (k/6) :=
      sampled s lo hi ⟨k/6,by omega⟩
    rw [external,List.getElem?_ofFn,dite_eq_left hk,Statement.challenge_at _ hk,eq,limb]
    have idx : 1 + k / 6 * 6 + k % 6 = 1+k := by omega
    rw [idx]
  · rw [List.getElem?_eq_none (by rw [external,List.length_ofFn]; omega),
        List.getElem?_eq_none (by rw [(Statement.canonical_draw _).1]; omega)]

/-! Generated factor paths, with the same physical rows for both sides.
False selects reads and true selects writes. The inline generated code
takes the opposite flag. -/

noncomputable section

def values (e : Words) (wr : Bool) (xs : List Entry) : List L :=
  xs.map fun x => factor e (pick wr x)

/-- Two pairs of Unified accesses in cache target order 110 through 117.
The fourth access is the cycle PC. -/
def mainFactor (e : Words) (m : Flat) (wr : Bool) (j : Fin 4) : L :=
  ((Generated.relations.perm[DelegationCells.pos j.val wr]?).map
    (fun d => Host.Tower.decode (Permutation.expected e (MemoryCells.rowClaims m) d))).getD 0

theorem main_factor (e : Words) (m : Flat) (wr : Bool) (j : Fin 4) :
    mainFactor e m wr j = factor e (pick wr (MemoryCells.entry m j)) := by
  have ix : MemoryCells.ordered[DelegationCells.pos j.val wr]? =
      some (if wr then (MemoryCells.lane j).2 else (MemoryCells.lane j).1) := by
    fin_cases j <;> cases wr <;> rfl
  rw [mainFactor,MemoryCells.descriptors.1,List.getElem?_map,ix,
    Option.map_some,Option.map_some,Option.getD_some,MemoryCells.access_factor]
  cases wr <;> rfl

def mainPath (a : Job) (e : Words) (wr : Bool) (r : Fin (2^24)) : List L :=
  if r.val < a.main.used then List.ofFn (mainFactor e (a.piece.row r.val) wr) else []

def blakePath (a : Job) (e : Words) (wr : Bool) (r : Fin (2^20)) : List L :=
  if r.val < a.blake.used then
    (DelegationCells.tree 6 (if wr then 2 else 1)).map
      (DelegationCells.fromCache e (a.blake.row false r.val))
  else []

def windowPath (a : Job) (e : Words) (wr : Bool) (r : Fin (2^24)) : List L :=
  let q : Generated.Context := ⟨e,[a.piece.top0,a.piece.top1],[]⟩
  let m := MemoryCells.embed (MemoryCells.virtual (a.piece.row r.val) r.val)
  List.ofFn fun w : Fin 2 => Host.Tower.decode (Generated.ramRow q m w.val (!wr))

def tailPath (a : Job) (e : Words) (wr : Bool) : List L :=
  let t := a.frame.terminal
  (List.ofFn fun i : Fin 32 => Host.Tower.decode
    (if wr then Host.first e i.val else Host.last e i.val (MemoryCells.triple t i.val))) ++
  [Host.Tower.decode (Host.pc e (if wr then Statement.initialPC else MemoryCells.triple t 32))]

def compiled (a : Job) (e : Words) (wr : Bool) : List L :=
  ((Rows.each (mainPath a e wr) ++ Rows.each (windowPath a e wr)) ++
    Rows.each (blakePath a e wr)) ++ tailPath a e wr

variable {a : Job}

theorem main_row (ok : a.check = true) (e : Words) (wr : Bool) (r : Fin (2^24)) :
    mainPath a e wr r = values e wr (MemoryCells.ordinary (a.piece.row r.val)) := by
  have ck := ok
  simp only [Job.check,Bool.and_eq_true] at ck
  have row := (DelegationCells.row_at ck.1.2 r).2
  simp only [DelegationCells.accept,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at row
  have bit : MemoryCells.bit (a.piece.row r.val) 21 = decide (r.val < a.main.used) := row.2
  simp only [mainPath,values,MemoryCells.ordinary,bit,decide_eq_true_eq]
  split
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (main_factor e (a.piece.row r.val) wr))
  · rfl

theorem blake_row (ok : a.check = true) (e : Words) (wr : Bool) (r : Fin (2^20)) :
    blakePath a e wr r = values e wr (DelegationCells.ordinary (a.blake.row false r.val)) := by
  have tree : DelegationCells.tree 6 (if wr then 2 else 1) = DelegationCells.locations wr := by
    cases wr
    · exact DelegationCells.wiring.2.1
    · exact DelegationCells.wiring.2.2.1
  have key (j : Fin 44) :
      DelegationCells.fromCache e (a.blake.row false r.val) (338 + DelegationCells.pos j.val wr) =
        factor e (pick wr (DelegationCells.leaf (a.blake.row false r.val) j.val)) := by
    rw [DelegationCells.fromCache,Nat.add_sub_cancel_left,DelegationCells.generated_factor]
    rfl
  simp only [blakePath,tree,values,DelegationCells.execute ((DelegationCells.valid ok).2.2 r),
    decide_eq_true_eq]
  split
  · simp only [DelegationCells.locations,List.map_ofFn,Function.comp_def,key]
  · rfl

/-- The generated masked products reduce to the products of these lists.
An inactive ordinary row contributes the empty product. -/
theorem main_gate (ok : a.check = true) (e : Words) (r : Fin (2^24)) :
    (MemoryCells.masked e (a.piece.row r.val)).map Host.Tower.decode =
      [(mainPath a e false r).prod,(mainPath a e true r).prod] := by
  rw [main_row ok,main_row ok]
  exact MemoryCells.masked_products e
    (MemoryCells.piece_exact a.piece (DelegationCells.valid ok).2.1 r).1

theorem blake_gate (ok : a.check = true) (e : Words) (wr : Bool) (r : Fin (2^20)) :
    let m := a.blake.row false r.val
    let z := ((DelegationCells.tree 6 (if wr then 2 else 1)).map
      (DelegationCells.fromCache e m)).prod
    (z - 1) * Native.liftWord (MemoryCells.load m 222).val + 1 =
      (blakePath a e wr r).prod := by
  rw [blake_row ok]
  exact DelegationCells.products e ((DelegationCells.valid ok).2.2 r) wr

/-- The shared 1991 subgraph uses selector 222 and targets 770..857.
Use the actual slot 7 compiler graph on a single arbitrary checked row.
No application-specific active count or other application slot is needed.
The window branch is unreachable by Compiled.ordered for this slot. -/
def pins (e : Words) (m : Flat) : Products.Atom → L
  | .window _ _ => 0
  | .wire k =>
    if k < Factors.first 7 then Native.liftWord (MemoryCells.load m k).val
    else (((Factors.checks 7)[k - Factors.first 7]?).map (fun c =>
      Host.Tower.decode (Permutation.expected e (MemoryCells.rowClaims m) c))).getD 0

theorem pin_factor (e : Words) (m : Flat) (wr : Bool) (j : Fin (Factors.width 7)) :
    pins e m (.wire (Factors.first 7 + Factors.position 7 j.val wr)) =
      factor e (pick wr (DelegationCells.leaf m j.val)) := by
  rw [pins,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
    (Factors.lookup 7 j wr).1,Option.map_some,Option.getD_some]
  exact (Factors.generated e m 7 j wr).trans (Factors.original_blake e m j wr)

theorem compiler_port (ok : a.check = true) (e : Words) (wr : Bool) (r : Fin (2^20)) :
    Compiled.evaluate (pins e (a.blake.row false r.val)) 7 wr =
      some (blakePath a e wr r).prod := by
  have ck := (DelegationCells.valid ok).2.2 r
  have sel : pins e (a.blake.row false r.val) (.wire (Masks.selector 7)) =
      Native.liftWord (MemoryCells.load (a.blake.row false r.val) 222).val := by
    rw [pins,ite_eq_left (Products.before 7 (by decide))]
    rfl
  rw [Compiled.gate_values,Products.at_port,Products.expected,
    ite_eq_right (by decide : (7 : Cells.Slot) ≠ 6),Products.value,Products.wires,
    List.map_ofFn,sel,blake_row ok,values,DelegationCells.execute ck,
    (DelegationCells.checked ck).2.2.1,MemoryCells.lift_num]
  simp only [Function.comp_def,pin_factor]
  cases decide (r.val < a.blake.used) with
  | false => simp
  | true =>
    simp only [ite_true,List.map_ofFn,Bool.toNat_true,Nat.cast_one,mul_one,sub_add_cancel]
    rfl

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

private theorem values_each {n : Nat} (e : Words) (wr : Bool) (f : Fin n → List Entry) :
    values e wr (Rows.each f) = Rows.each (fun i => values e wr (f i)) := by
  rw [values,Rows.each,List.map_flatten,List.map_ofFn]
  rfl

private theorem values_append (e : Words) (wr : Bool) (xs ys : List Entry) :
    values e wr (xs ++ ys) = values e wr xs ++ values e wr ys :=
  by rw [values,List.map_append]; rfl

private theorem main_segment (ok : a.check = true) (e : Words) (wr : Bool) :
    Rows.each (mainPath a e wr) = values e wr (body a.columns 0 (2^24) 4) := by
  rw [body,values_each]
  apply congrArg Rows.each
  funext r
  have eq : LayoutRead.lane (n := 4) a.columns 0 r.val = MemoryCells.entry (a.piece.row r.val) := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  exact main_row ok e wr r

private theorem blake_segment (ok : a.check = true) (e : Words) (wr : Bool) :
    Rows.each (blakePath a e wr) = values e wr (body a.columns 1 (2^20) 44) := by
  rw [body,values_each]
  apply congrArg Rows.each
  funext r
  rw [(DelegationCells.blake_columns ok r).2.2]
  exact blake_row ok e wr r

private theorem window_segment (a : Job) (e : Words) (wr : Bool) :
    Rows.each (windowPath a e wr) = values e wr (sets a.columns 0 2) := by
  rw [sets,values_each]
  apply congrArg Rows.each
  funext r
  rw [windowPath,values,List.map_ofFn]
  apply congrArg List.ofFn
  funext w
  have h := MemoryCells.inline_factors a.piece e r w
  cases wr
  · exact h.1
  · exact h.2

private theorem tail_segment (a : Job) (e : Words) (h : Host.safe e) (wr : Bool) :
    tailPath a e wr = values e wr (ends a.columns) := by
  rw [tailPath,ends,values,List.map_append,List.map_ofFn]
  refine congrArg₂ (fun x y : List L => x ++ y) ?_ ?_
  · apply congrArg List.ofFn
    funext i
    have k := MemoryCells.terminal_factors e h a.frame.terminal i
    cases wr
    · exact k.1
    · exact k.2.1
  · have k := MemoryCells.terminal_factors e h a.frame.terminal 0
    cases wr
    · exact congrArg (fun x => [x]) k.2.2.1
    · exact congrArg (fun x => [x]) k.2.2.2

/-- Exact sequence equality, before projection to multisets. No masking of
the dense words on padding rows, and no windows on the delegate. -/
theorem ordered (ok : a.check = true) (e : Words) (h : Host.safe e) (wr : Bool) :
    compiled a e wr = values e wr a.emitted := by
  have empty : sets a.columns 1 0 = [] := by
    simp only [sets,Rows.each,List.ofFn_zero,List.ofFn_const,List.flatten_replicate_nil]
  rw [compiled,main_segment ok,window_segment,blake_segment ok,tail_segment a e h,
    segments,empty,List.append_nil,values_append,values_append,values_append]

def table (a : Job) := LayoutRead.table (inventory a.frame.caps.bins 0) a.columns

/-- The same list of physical occurrence tags works for either projection.
No condition on distinctness of their images is used. -/
theorem by_position (ok : a.check = true) (e : Words) (h : Host.safe e) (wr : Bool) :
    compiled a e wr =
      (Rows.tags (table a)).map (fun o => Products.contribution e wr ((table a).leaf o)) := by
  have walk : a.emitted.map LayoutRead.decode = Rows.walk (table a) :=
    LayoutRead.serialization_eq _ _
  have tags := walk.trans (Rows.walk_tags (table a))
  have mapped := congrArg (List.map (Products.contribution e wr)) tags
  rw [ordered ok e h]
  simpa only [List.map_map,Function.comp_def,Products.decoded,values] using mapped

theorem occurrence_bag (ok : a.check = true) (e : Words) (h : Host.safe e) (wr : Bool) :
    (↑(compiled a e wr) : Multiset L) = (table a).side (Products.contribution e wr) := by
  rw [by_position ok e h,← Multiset.map_coe,Rows.tags_exact]
  rfl

def side (t : NativeSampler.Memory.Trace) (wr : Bool) : NativeSampler.Memory.Rows L :=
  if wr then t.writes else t.reads

def contribution (d : NativeMemoryTrials.Draw) (x : NativeSampler.Memory.Row L) : L :=
  NativeSampler.Memory.mix (NativeSampler.Memory.value Native.encoding) d.1 x +
    NativeSampler.Memory.value Native.encoding d.2

theorem term_eq (d : NativeMemoryTrials.Draw) (wr : Bool) (x : Entry) :
    contribution d (pick wr x).row = factor (external d) (pick wr x) := by
  rw [← Products.decoded,Products.contribution,coefficients]
  cases wr <;> rfl

theorem projection (ok : a.check = true) (d : NativeMemoryTrials.Draw) (wr : Bool) :
    (↑(compiled a (external d) wr) : Multiset L) =
      (side (a.trace ok) wr).map (contribution d) := by
  have eq : side (a.trace ok) wr =
      ↑(a.emitted.map fun x => (pick wr x).row) := by
    cases wr <;>
      simp only [side,Job.trace,Job.sides,LayoutRead.Sides.trace,List.map_map,
        DelegationCells.pick,Function.comp_def,Bool.false_eq_true,↓reduceIte]
  rw [eq,Multiset.map_coe,List.map_map,ordered ok _ (safe d)]
  simp only [Function.comp_def,term_eq,values]

theorem product (ok : a.check = true) (d : NativeMemoryTrials.Draw) (wr : Bool) :
    NativeSampler.Memory.accumulated (NativeSampler.Memory.value Native.encoding)
      d (side (a.trace ok) wr) = (compiled a (external d) wr).prod := by
  rw [← Multiset.prod_coe,projection ok]
  rfl

theorem length (ok : a.check = true) (d : NativeMemoryTrials.Draw) (wr : Bool) :
    (compiled a (external d) wr).length =
      a.main.used * 4 + 2 * 2^24 + a.blake.used * 44 + 33 := by
  rw [← Multiset.coe_card,projection ok,Multiset.card_map]
  cases wr
  · exact (DelegationCells.cardinalities ok).1
  · exact (DelegationCells.cardinalities ok).2.1

end

/-! The same catalog for every reservation, indexed by absolute start.
Installing the table changes the semantic test. Reservation compatibility
preserves the caller and leaves equality of the old tests open. -/

abbrev Item := CommitmentBook.Entry
abbrev Record := Chronology.Record Blocks.Request

variable {W S Z D : Type}
  {scope : CommitmentBook.Scope} {t : Observed.Capture}
  {os : CommitmentBook.Roles} {es : List Item} {e : Item}

noncomputable def install (p : FixedInputs.Program S Z Words) (xs : List Item) :=
  {p with book := ChunkEvidence.extend p.book (xs.map CommitmentBook.Entry.job)}

noncomputable def model (sel : FixedInputs.Selection W)
    (p : FixedInputs.Program S Z Words) (xs : List Item) :=
  FixedInputs.stopped sel (install p xs)

def key (x : Item) (n : Nat) : Blocks.Request :=
  (CommitmentBook.worker x false).header.key n

theorem recovered (book : CommitmentBook.build scope t os = some es) (he : e ∈ es) :
    e.use.read t = some e.job ∧ e.job.check = true ∧
    e.use.launch.src.slot = .memory ∧ e.use.launch.bits = 19 ∧
    e.use.launch.src.message = InvocationJoin.message e.job.frame ∧
    e.use.launch.src.message.length = 400 := by
  have res := (CommitmentBook.scheduled book).2.2 e he
  have rd := (CommitmentBook.resolved (CommitmentBook.built book).1
    (CommitmentBook.built book).2.1 res).2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,ok,eq⟩ := CommitmentBook.ingredients res
  have width : e.use.launch.bits = 19 := by rw [eq]; rfl
  refine ⟨rd,ok,?_,width,?_⟩
  · exact (InvocationJoin.source (ChunkEvidence.bindLaunch_iff.mp
      (show ChunkEvidence.bindLaunch e.use.anchor t e.use.launch e.use.packets =
        some e.job from rd)).2.1).2.1
  · have msg := (ChunkEvidence.caps (show ChunkEvidence.bindLaunch e.use.anchor t
      e.use.launch e.use.packets = some e.job from rd)).2.2.2.1
    exact ⟨msg,by rw [msg]; exact InvocationJoin.message_size (DelegationCells.valid ok).1⟩

/-- An absolute observation refers to its own entry even if the caller
retries the identical commitment at another start. -/
theorem unique_start (book : CommitmentBook.build scope t os = some es)
    {i : Nat} {b : CommitmentBook.Boundary} (tag : os[i]? = some (some b)) :
    ∃! x : Item, x ∈ es ∧ x.use.anchor.start = i := by
  obtain ⟨x,hx,h,res⟩ := CommitmentBook.find_entry book tag
  refine ⟨x,⟨hx,h⟩,?_⟩
  rintro y ⟨hy,idEq⟩
  have other := (CommitmentBook.scheduled book).2.2 y hy
  rw [idEq] at other
  exact Option.some.inj (other.symm.trans res)

/-- An attached physical request. Both sides, the price and the worker
bound refer to this exact key. There is no result or publication field. -/
structure Attached (s : Scenario Blocks.Request Z) (x : Item)
    (j : Blocks.Request) (n : Nat) : Prop where
  checked : x.job.check = true
  request : j = key x n
  trace : s.trace j = x.job.trace checked
  action : s.test j = NativeMemoryTrials.action (s.trace j)
  bound : ∀ det : Bool, (CommitmentBook.worker x det).header.bound s n
  geometry : Geometry (s.trace j) 2
  charge : FreshTrials.price (s.test j).choice = Ledger.program
  projected : ∀ d : NativeMemoryTrials.Draw, ∀ wr : Bool,
    (↑(compiled x.job (external d) wr) : Multiset L) =
      (side (s.trace j) wr).map (contribution d)
  size : ∀ wr : Bool, (side (s.trace j) wr).card =
    x.job.main.used * 4 + 2 * 2^24 + x.job.blake.used * 44 + 33
  limit : x.job.count ≤ 146800673

theorem at_key (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es) (he : e ∈ es) (n : Nat) :
    Attached (model sel p es) e (key e n) n := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp he
  have nth : (es.map CommitmentBook.Entry.use)[i]? = some e.use := by
    rw [List.getElem?_map,atI]
    rfl
  obtain ⟨a,ok,atJ,_,facts⟩ := ChunkEvidence.catalog sel p (CommitmentBook.collected book)
    nth (CPU.Bridge.Worker.encode n)
  rw [List.getElem?_map,atI,Option.map_some] at atJ
  cases Option.some.inj atJ
  let s := model sel p es
  have tr : s.trace (key e n) = e.job.trace ok := facts.1
  have act : s.test (key e n) = NativeMemoryTrials.action (s.trace (key e n)) :=
    facts.2.1.trans (congrArg NativeMemoryTrials.action tr.symm)
  have counts := DelegationCells.cardinalities ok
  refine ⟨ok,rfl,tr,act,?_,facts.2.2,?_,?_,?_,counts.2.2⟩
  · intro det
    exact DelegationCells.memory_bound s (hdr := (CommitmentBook.worker e det).header)
      rfl n rfl ok tr act
  · exact (congrArg (fun v : NativeAttempts.Action NativeMemoryTrials.space =>
      FreshTrials.price v.choice) act).trans (NativeMemoryTrials.charge _).2
  · intro d wr
    rw [show (model sel p es).trace (key e n) = _ from tr]
    exact projection ok d wr
  · intro wr
    rw [show (model sel p es).trace (key e n) = _ from tr]
    cases wr
    · exact counts.1
    · exact counts.2.1

variable {s : Scenario Blocks.Request Z} {j : Blocks.Request} {n : Nat}

theorem accumulated (h : Attached s e j n) (d : NativeMemoryTrials.Draw) (wr : Bool) :
    NativeSampler.Memory.accumulated (NativeSampler.Memory.value Native.encoding)
      d (side (s.trace j) wr) = (compiled e.job (external d) wr).prod := by
  rw [← Multiset.prod_coe,h.projected]
  rfl

/-- The untouched exceptional event, expressed with generated factors.
The work gate remains present, even for a rejected attempt. -/
theorem hit_iff (h : Attached s e j n) (x : FreshTrials.Reply NativeMemoryTrials.Draw)
    (live : x ∈ FreshTrials.draws NativeMemoryTrials.space) :
    x ∈ FreshTrials.hits (s.test j).choice ↔
      x.2.1 ≤ (NativeSampler.limit - 1) >>> 19 ∧
      (s.trace j).reads ≠ (s.trace j).writes ∧
      (compiled e.job (external x.2.2) false).prod =
        (compiled e.job (external x.2.2) true).prod := by
  rw [h.action,NativeMemoryTrials.hit_iff _ _ live,
    ← accumulated h x.2.2 false,← accumulated h x.2.2 true]
  rfl

/-- No header assumption. This also describes the value of the six-digest
projection at a nonce for which only the first word was actually exposed. -/
theorem paid_iff {lo hi : Word}
    (h : Attached s e j (Statement.packedNonce lo hi)) :
    let seed := e.use.launch.src.seed
    let hdr := Statement.challenges (Statement.workSeed seed lo hi)
    NativeMemoryStream.batch seed lo hi ∈ NativeSampler.Memory.paid (s.trace j) ↔
      (Statement.workSeed seed lo hi 0).toNat ≤ (NativeSampler.limit - 1) >>> 19 ∧
      (s.trace j).reads ≠ (s.trace j).writes ∧
      (compiled e.job hdr false).prod = (compiled e.job hdr true).prod := by
  intro seed hdr
  have live := NativeSampler.DrawLayout.lookup_trial (Statement.result seed lo hi)
  let stream := Statement.result seed lo hi
  have hit := hit_iff h (NativeMemoryStream.reply
    (NativeSampler.DrawLayout.work stream,NativeSampler.DrawLayout.lookup stream)
    seed lo hi) (NativeMemoryStream.live live)
  rw [h.action] at hit
  refine (NativeMemoryTrials.projected_hit (s.trace j)
    (NativeMemoryStream.batch seed lo hi) live).symm.trans (hit.trans ?_)
  have first : (NativeMemoryStream.batch seed lo hi 0 0).val =
      (Statement.workSeed seed lo hi 0).toNat := by
    rw [NativeMemoryStream.digest_at]
    rfl
  change ((NativeMemoryStream.batch seed lo hi 0 0).val ≤ (NativeSampler.limit - 1) >>> 19 ∧
    (s.trace j).reads ≠ (s.trace j).writes ∧
    (compiled e.job (external (draw seed lo hi)) false).prod =
    (compiled e.job (external (draw seed lo hi)) true).prod) ↔ _
  rw [first,native_words]

/-! Work issue projection. This uses the absolute reservation number in
each operation. It does not group by seed, ticket of a completion, or
position in the winning proof. -/

def issued (i : Nat) (xs : List Observed.Observation) : List ProbePacket.Packet :=
  xs.filterMap fun
    | .work (.probe j p) => if j = i then some p else none
    | _ => none

theorem issued_at (i : Nat) (pre post : List Observed.Observation) (p : ProbePacket.Packet) :
    issued i (pre ++ .work (.probe i p) :: post) = issued i pre ++ p :: issued i post := by
  simp [issued,List.filterMap_append]

def counts (x : Item) (xs : List ProbePacket.Packet) :=
  (List.range x.use.launch.workers).map fun w => ProbePacket.ordinal w xs

/-- A finite prefix is allowed. No winner, report, join or tail digest is
required. The shape check rejects an issue before its own start. -/
def probes (cap : Observed.Capture) (x : Item) : Bool :=
  let i := x.use.anchor.start
  let ps := issued i cap.obs
  (issued i (cap.obs.take (x.use.anchor.ticket + 1))).isEmpty &&
    ProbePacket.audit x.use.launch (counts x ps) (ProbePacket.wire ps)

theorem probes_checked (ok : probes t e = true) :
    let ps := issued e.use.anchor.start t.obs
    issued e.use.anchor.start (t.obs.take (e.use.anchor.ticket + 1)) = [] ∧
      ProbePacket.Checked e.use.launch (counts e ps) ps := by
  unfold probes at ok
  dsimp only at ok
  exact ⟨List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1,
    (ProbePacket.audit_iff _ _ _).mp (Bool.and_eq_true_iff.mp ok).2⟩

/-- A permutation of occurrences, including every failed nonce. -/
theorem tested_keys (ok : probes t e = true) :
    let ps := issued e.use.anchor.start t.obs
    (ps.map (fun p => key e p.value)).Perm
      ((NativeWorkSchedule.candidates (counts e ps)).map (key e)) := by
  have perm := (probes_checked ok).2.order.map (key e)
  rw [List.map_map] at perm
  exact perm

theorem key_limbs (x : Item) (lo hi : Word) :
    key x (Statement.packedNonce lo hi) =
      (Statement.digest x.use.launch.src.seed,Statement.nonce lo hi) := by
  exact Prod.ext rfl (CommitmentBook.App.nonce_key lo hi)

def visit (x : Item) (p : ProbePacket.Packet) (discarded : Bool) : HashRead.Entry Blocks.Request :=
  ⟨key x p.value,p.args x.use.launch,.probe p.raw p.passed,discarded⟩

/-- The external discard bit is retained verbatim. In particular it
never enters the action or the price of an issued nonce. -/
theorem probe_at (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es) (he : e ∈ es)
    (checked : probes t e = true) {pre post : List Observed.Observation}
    {pkt : ProbePacket.Packet}
    (atObs : t.obs = pre ++ .work (.probe e.use.anchor.start pkt) :: post) :
    let i := e.use.anchor.start
    let s₀ := model sel p es
    let seed := e.use.launch.src.seed
    let k := key e pkt.value
    ProbePacket.Verified e.use.launch pkt.index (ProbePacket.ordinal pkt.index (issued i pre)) pkt ∧
    (∀ discarded, HashRead.Matches s₀ (visit e pkt discarded)) ∧
    Attached s₀ e k pkt.value ∧
    pkt.raw = Statement.workSeed seed pkt.lo pkt.hi 0 ∧
    (NativeMemoryStream.batch seed pkt.lo pkt.hi ∈ NativeSampler.Memory.paid (s₀.trace k) ↔
      pkt.passed = true ∧ (s₀.trace k).reads ≠ (s₀.trace k).writes ∧
      let hdr := Statement.challenges (Statement.workSeed seed pkt.lo pkt.hi)
      (compiled e.job hdr false).prod = (compiled e.job hdr true).prod) := by
  intro i s₀ seed k
  have splitAt : issued i t.obs = issued i pre ++ pkt :: issued i post := by
    rw [atObs]
    exact issued_at i pre post pkt
  have v := ((probes_checked checked).2.packets _ _ _ splitAt).1
  have a := at_key sel p book he pkt.value
  have recov := recovered book he
  have pass : pkt.raw = (pkt.args e.use.launch).root 0 ∧
      pkt.passed = HashRead.passes pkt.raw e.use.launch.bits := v.probe
  have raw : pkt.raw = Statement.workSeed seed pkt.lo pkt.hi 0 := by
    rw [pass.1,(HashRead.encoding v.args).2.2.2]
    rfl
  refine ⟨v,?_,a,raw,?_⟩
  · intro discarded
    exact v.toMatches s₀ k discarded (key_limbs e pkt.lo pkt.hi)
      (by
        change ((model sel p es).test (key e pkt.value)).slot = some e.use.launch.src.slot
        rw [a.action,recov.2.2.1]
        exact (NativeMemoryTrials.charge _).1)
  · have test : pkt.passed = true ↔ (Statement.workSeed seed pkt.lo pkt.hi 0).toNat ≤
        (NativeSampler.limit - 1) >>> 19 := by
      rw [pass.2,recov.2.2.2.1,raw,HashRead.passes,decide_eq_true_eq,NativeSampler.limit]
    rw [test]
    exact paid_iff (lo := pkt.lo) (hi := pkt.hi) a

/-- Feed the worker cursor with the checked physical candidate. The
remaining liveness premise is about the actual earlier table answers.
The current answer is unrestricted and may be a losing hit. -/
theorem worker_step (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es) (he : e ∈ es)
    (det : Bool) (f : Blocks.Request → QueryOracle.Answer NativeMemoryTrials.space)
    {left right again : List Nat} {pkt : ProbePacket.Packet}
    (seen : ProbePacket.Verified e.use.launch left.length n pkt)
    (width : (left ++ n :: right).length = e.use.launch.workers)
    (live : NativeWorkSchedule.lastPass (okAt (model sel p es).test f ∘ key e)
      (CPU.Bridge.lane (left ++ n :: right).length left.length n) = none) :
    let c := CommitmentBook.worker e det
    CPU.Bridge.Step (model sel p es) f
      ⟨c.header,some c.seed,left ++ n :: right,again⟩ (key e pkt.value)
      ⟨c.header,some c.seed,left ++ (n+1) :: right,again⟩ := by
  intro c
  have eq : pkt.value =
      NativeWorkSchedule.nonce (left ++ n :: right).length left.length n := by
    rw [width]
    exact seen.scheduled
  have att := at_key sel p book he pkt.value
  have phys : ((model sel p es).req (c.header.key pkt.value)).1 = c.seed ∧
      ((model sel p es).req (c.header.key pkt.value)).2.val = pkt.value :=
    ⟨rfl,Nat.mod_eq_of_lt (Statement.limbs pkt.lo pkt.hi).1⟩
  have bound := att.bound det
  rw [eq] at phys bound ⊢
  exact CPU.Bridge.Step.probe (d := c.header) (a := left) (b := right)
    (n := n) live bound phys

/-! Start-indexed raw producer and delivery evidence. The independent
390-word snapshot is compared at the message level, before the hash. -/


theorem from_owner (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    {upper owner i issuedCount : Nat} {batch binary : ChunkEvidence.Batch}
    {ps : List ChunkEvidence.Packet} {raw : List Words} {ws : Words}
    {x : CommitmentBook.Producer.View} {bs : List CommitmentBook.Boundary} {ids : List (Option Nat)}
    (done : CommitmentBook.Deliveries.checked upper issuedCount ps raw = some scope)
    (decodedView : CommitmentBook.Producer.decode owner batch binary ws = some x)
    (reg : CommitmentBook.Registration.attach upper t bs ids = some os)
    (book : CommitmentBook.build scope t os = some es) (member : x.boundary ∈ bs)
    (tag : ids[i]? = some (some owner)) (caps : CommitmentBook.Producer.link scope x = true) :
    ∃ y ∈ es, y.use.anchor.start = i ∧ y.use.anchor.ticket = CommitmentBook.ticket t i ∧
      y.use.read t = some y.job ∧ y.use.launch.src.message = CommitmentBook.Producer.payload x ∧
      (∃ r, t.starts[i]? = some r ∧ r.seed = CommitmentBook.Producer.digest x ∧ r.bits = 19 ∧
        t.obs[CommitmentBook.ticket t i]? = some (.start i) ∧ t.obs.count (.start i) = 1) ∧
      (∀ u : Bool, ∃ row : CommitmentBook.Deliveries.Row,
        raw[row.issue]? = some (CommitmentBook.Deliveries.encode row) ∧
        row.receipt.owner = owner ∧ row.receipt.plan.unified = u ∧
        row.receipt.cosets = (if u then x.main else x.delegation) ∧
        ∃ part, row.receipt.plan.read (ChunkEvidence.project row.receipt.id ps) = some part ∧
          part.tape.used = row.used ∧ row.receipt.flat = part.cap) ∧
      ∀ nonce, Attached (model sel p es) y (key y nonce) nonce := by
  obtain ⟨rows,r,hr,seed,bits,_,_,atTicket,once⟩ :=
    CommitmentBook.Deliveries.launch done decodedView reg book member tag caps
  obtain ⟨_,b,_,_,atB,unique⟩ := (CommitmentBook.Registration.bridge reg).2.2.2 i owner tag
  have eq := unique _ member (CommitmentBook.Producer.decoded decodedView).2.1
  subst b
  obtain ⟨y,hy,st,res⟩ := CommitmentBook.find_entry book atB
  obtain ⟨_,tk,rd⟩ := CommitmentBook.resolved (CommitmentBook.built book).1
    (CommitmentBook.built book).2.1 res
  obtain ⟨b,q,_,_,hb,hq,_,_,_,_,ident⟩ := CommitmentBook.ingredients res
  rw [atB,Option.join_some] at hb
  cases Option.some.inj hb
  rw [CommitmentBook.Producer.link,hq] at caps
  have pair := of_decide_eq_true caps
  refine ⟨y,hy,st,tk,rd,?_,⟨r,hr,seed,bits,atTicket,once⟩,?_,at_key sel p book hy⟩
  · rw [ident]
    exact (CommitmentBook.Producer.agrees decodedView hq pair.1 pair.2).1
  · intro u
    obtain ⟨row,atRow,_,own,kind,_,cosets,piece,read,used,flat⟩ := rows u
    exact ⟨row,atRow,own,kind,cosets,piece,read,used,flat⟩

/-! The check at a fixed command. The book is installed before replay.
The compatibility test looks at the old dimensions only. -/

open V33.NativeRoute.Finalized (Provider)

theorem caller (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (fit : CommitmentBook.reserved p.book (es.map CommitmentBook.Entry.job) = true) :
    let q := install p es
    FixedInputs.finish sel q = FixedInputs.finish sel p ∧
    FixedInputs.status sel q = FixedInputs.status sel p ∧
    (∀ rs, GuestPublication.auditAt sel q rs = GuestPublication.auditAt sel p rs) ∧
    ∀ g, CPU.Bridge.trace (FixedInputs.stopped sel q) g =
      CPU.Bridge.trace (FixedInputs.stopped sel p) g := by
  intro q
  have rep : FixedInputs.replay sel q = FixedInputs.replay sel p := by
    funext xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [FixedInputs.replay,FixedInputs.replay,ih]
      rfl
  have fin : FixedInputs.finish sel q = FixedInputs.finish sel p := by
    funext xs
    unfold FixedInputs.finish
    rw [rep]
    rfl
  have status : FixedInputs.status sel q = FixedInputs.status sel p := by
    funext xs
    unfold FixedInputs.status
    rw [rep]
    rfl
  refine ⟨fin,status,?_,CommitmentBook.unchanged_log sel p fit⟩
  intro rs
  have temp : FixedInputs.template sel q = FixedInputs.template sel p := by
    unfold FixedInputs.template
    rw [fin]
    rfl
  have pol : FixedInputs.policy q = FixedInputs.policy p :=
    CommitmentBook.keep_policy p fit
  have plan : FixedInputs.plan q = FixedInputs.plan p := by
    unfold FixedInputs.plan
    rw [pol]
    rfl
  have slots : (fun j : Blocks.Request => some (q.book j.1).slot) =
      fun j : Blocks.Request => some (p.book j.1).slot := by
    funext j
    exact congrArg (fun h : CPU.Bridge.Header Blocks.Request => some h.slot)
      (CommitmentBook.keep_header p.book fit j.1 CPU.Bridge.Worker.encode)
  unfold GuestPublication.auditAt
  rw [temp,pol,plan,slots]
  rfl

theorem same_return (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (fit : CommitmentBook.reserved p.book (es.map CommitmentBook.Entry.job) = true)
    (rs : BudgetProjection.Journal) (pr : Provider) (o : HistoryRead.Observation D) :
    GuestPublication.returnAt sel (install p es) rs pr o =
      GuestPublication.returnAt sel p rs pr o := by
  obtain ⟨fin,status,audit,_⟩ := caller sel p fit
  unfold GuestPublication.returnAt
  rw [fin,status,audit]

theorem same_core (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (fit : CommitmentBook.reserved p.book (es.map CommitmentBook.Entry.job) = true)
    (ev : BudgetProjection.Evidence D) :
    AcceptedClasses.checkedCore sel (install p es) ev = AcceptedClasses.checkedCore sel p ev := by
  simp only [AcceptedClasses.checkedCore,same_return sel p fit]

/-! A label is an independently retained absolute start handle, or none
for records outside this two-component export. Erasing labels gives the
original chronological journal. The comparison follows issue order.
The projection retains repeated occurrences and both pass flags. -/

abbrev Labelled := Option Nat × Record
abbrev Stamp := Nat × Word × Word × Word × Bool

def journal (xs : List Labelled) : BudgetProjection.Journal := xs.map Prod.snd

def rowOK (items : List Item) (x : Labelled) : Bool :=
  match x.1 with
  | none => true
  | some i =>
    x.2.read.args.src.isMemory && items.any fun y =>
      decide (y.use.anchor.start = i ∧ x.2.read.args.src.message = y.use.launch.src.message)

def recorded (items : List Item) (xs : List Observed.Observation) : List Stamp :=
  xs.filterMap fun
    | .work (.probe i p) =>
      if items.any (fun y => y.use.anchor.start == i) then
        some (i,p.lo,p.hi,p.raw,p.passed)
      else none
    | _ => none

def stamp (x : Labelled) : Option (Stamp × Record) :=
  match x.1,x.2.read.reading with
  | some i,.probe w pass => some ((i,x.2.read.args.lo,x.2.read.args.hi,w,pass),x.2)
  | _,_ => none

def submitted (xs : List Labelled) : List Stamp :=
  (xs.filterMap stamp).map Prod.fst

def check (cap : Observed.Capture) (items : List Item) (xs : List Labelled) : Bool :=
  items.all (probes cap) && xs.all (rowOK items) &&
    decide (submitted xs = recorded items cap.obs)

/-- The comparison is on the entire ordered projection. The length
and every ordinal are consequences. -/
theorem issue_order {xs : List Labelled} (pass : check t es xs = true) :
    (∀ x ∈ es, probes t x = true) ∧
    (submitted xs).length = (recorded es t.obs).length ∧
    ∀ k : Nat, (submitted xs)[k]? = (recorded es t.obs)[k]? := by
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp pass
  have eq : submitted xs = recorded es t.obs := of_decide_eq_true w
  exact ⟨List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).1,
    congrArg List.length eq,fun k => congrArg (fun l : List Stamp => l[k]?) eq⟩

/-- Expose every unassigned memory row at its original index. A caller
using an incomplete family export need not claim this list is empty. -/
def outside (xs : List Labelled) : List Nat :=
  (List.range xs.length).filter fun k =>
    match xs[k]? with
    | some (none,r) => r.read.args.src.isMemory
    | _ => false

theorem outside_iff {xs : List Labelled} {k : Nat} {x : Labelled}
    (atK : xs[k]? = some x) :
    k ∈ outside xs ↔ x.1 = none ∧ x.2.read.args.src.isMemory = true := by
  obtain ⟨id,r⟩ := x
  have lt := (List.getElem?_eq_some_iff.mp atK).choose
  cases id <;> rw [outside,List.mem_filter,List.mem_range,atK] <;> simp [lt]

/-- For a full recorded memory answer, bind the actual six digest blocks
to exactly the challenge words used by the decomposed paths. -/
structure Tested (s₀ : Scenario Blocks.Request Z) (y : Item) (r : Record) : Prop where
  source : r.read.args.src.message = InvocationJoin.message y.job.frame
  valid : HashRead.Matches s₀ r.read
  attached : Attached s₀ y r.read.key (Statement.packedNonce r.read.args.lo r.read.args.hi)
  full : ∀ blocks : Fin 6 → HashRead.Block, r.read.reading = .memory blocks →
    external (HashRead.memoryValue blocks).2 = Statement.challenges r.read.args.root ∧
    ∀ wr : Bool, (↑(compiled y.job (Statement.challenges r.read.args.root) wr) : Multiset L) =
      (side (s₀.trace r.read.key) wr).map (contribution (HashRead.memoryValue blocks).2)

theorem tested (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es) (he : e ∈ es) (r : Record)
    (valid : HashRead.Matches (model sel p es) r.read)
    (src : r.read.args.src.message = e.use.launch.src.message) :
    Tested (model sel p es) e r := by
  have same : r.read.args.src.seed = e.use.launch.src.seed :=
    congrArg Blake.hashes.hash src
  have request : r.read.key = key e (Statement.packedNonce r.read.args.lo r.read.args.hi) := by
    have eq : r.read.key = r.read.args.request := valid.request
    rw [eq,(HashRead.encoding valid.args).1,same,key_limbs]
  have att : Attached (model sel p es) e r.read.key
      (Statement.packedNonce r.read.args.lo r.read.args.hi) := by
    rw [request]
    exact at_key sel p book he _
  refine ⟨src.trans (recovered book he).2.2.2.2.1,valid,att,?_⟩
  intro blocks full
  have words := valid.words
  rw [full,HashRead.Reading.Checked] at words
  have hdr : external (HashRead.memoryValue blocks).2 =
      Statement.challenges r.read.args.root := by
    rw [(HashRead.memory_lanes valid.args words.2).1,(HashRead.encoding valid.args).2.2.2]
    exact native_words _ _ _
  refine ⟨hdr,?_⟩
  intro wr
  rw [← hdr]
  exact att.projected _ wr

/-- A statement on the entire original journal, without selecting by
success or deleting repeated keys. Unlabelled memory positions are the
only excluded positions. -/
def Covers (s₀ : Scenario Blocks.Request Z) (items : List Item) (xs : List Labelled) : Prop :=
  ∀ (k : Nat) (x : Labelled), xs[k]? = some x → x.2.read.args.src.isMemory = true →
    k ∉ outside xs → ∃ y ∈ items, x.1 = some y.use.anchor.start ∧ Tested s₀ y x.2

theorem journal_cover (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es) {xs : List Labelled}
    (pass : check t es xs = true)
    (reads : ∀ r ∈ journal xs, HashRead.Matches (model sel p es) r.read) :
    Covers (model sel p es) es xs := by
  intro k x atK memory inside
  have hx : x ∈ xs := List.mem_iff_getElem?.mpr ⟨k,atK⟩
  have row := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2 x hx
  have valid := reads x.2 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  cases tag : x.1 with
  | none => exact (inside ((outside_iff atK).mpr ⟨tag,memory⟩)).elim
  | some i =>
    rw [rowOK,tag] at row
    obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp row).2
    obtain ⟨start,msg⟩ := of_decide_eq_true eq
    exact ⟨y,hy,by rw [start],tested sel p book hy x.2 valid msg⟩

/-- At an unfinished or discarded cut only the individual read tests
are needed. There is no requirement that the policy has halted, the
journal ends in a join, or any output exists. -/
theorem prefix_cover (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es)
    (fit : CommitmentBook.reserved p.book (es.map CommitmentBook.Entry.job) = true)
    {xs : List Labelled} (pass : check t es xs = true)
    (reads : ReadCheck.recordsAt id (fun j => some (p.book j.1).slot) (journal xs) = true) :
    Covers (model sel p es) es xs := by
  let q := install p es
  have slot (j : Blocks.Request) :
      some (p.book j.1).slot = ((model sel p es).test j).slot := by
    have eq : (q.book j.1).slot = (p.book j.1).slot :=
      congrArg (fun d : CPU.Bridge.Header Blocks.Request => d.slot)
        (CommitmentBook.keep_header p.book fit j.1 CPU.Bridge.Worker.encode)
    rw [← eq]
    change some (q.book j.1).slot = ((q.book j.1).test
      ((q.book j.1).rows (q.rows j) j.2) j.2).slot
    cases q.book j.1 <;> rfl
  exact journal_cover sel p book pass
    ((ReadCheck.bindings_iff (model sel p es) (journal xs) id
      (fun j => some (p.book j.1).slot) (fun _ _ => rfl)
      (fun r _ => slot r.read.key)).mp reads)

/-- Lift a physical probe to the record at the very same ordinal in
the projection. The discard bit stays in that record. Equal stamps
elsewhere cannot substitute for this occurrence. -/
theorem at_issue {xs : List Labelled} (book : CommitmentBook.build scope t os = some es)
    (he : e ∈ es) (pass : check t es xs = true) (cover : Covers s es xs)
    {pre post : List Observed.Observation} {pkt : ProbePacket.Packet}
    (atObs : t.obs = pre ++ .work (.probe e.use.anchor.start pkt) :: post) :
    ∃ r : Record, (xs.filterMap stamp)[(recorded es pre).length]? =
      some ((e.use.anchor.start,pkt.lo,pkt.hi,pkt.raw,pkt.passed),r) ∧
      r.read.args.lo = pkt.lo ∧ r.read.args.hi = pkt.hi ∧
      r.read.reading = .probe pkt.raw pkt.passed ∧
      Tested s e r ∧ Attached s e r.read.key pkt.value := by
  have mem : es.any (fun y => y.use.anchor.start == e.use.anchor.start) = true :=
    List.any_eq_true.mpr ⟨e,he,by simp⟩
  let w : Stamp := (e.use.anchor.start,pkt.lo,pkt.hi,pkt.raw,pkt.passed)
  have splitAt : recorded es t.obs = recorded es pre ++ w :: recorded es post := by
    rw [atObs]
    simp only [recorded,List.filterMap_append,List.filterMap_cons,mem,↓reduceIte,w]
  have atStamp : (submitted xs)[(recorded es pre).length]? = some w := by
    rw [(issue_order pass).2.2,splitAt,List.getElem?_append_right (le_refl _),
      Nat.sub_self,List.getElem?_cons_zero]
  rw [submitted,List.getElem?_map] at atStamp
  obtain ⟨⟨u,r⟩,atR,eq⟩ := Option.map_eq_some_iff.mp atStamp
  change u = w at eq
  subst u
  have occurs : (w,r) ∈ xs.filterMap stamp := List.mem_iff_getElem?.mpr ⟨_,atR⟩
  obtain ⟨x,hx,got⟩ := List.mem_filterMap.mp occurs
  have spec : x.1 = some e.use.anchor.start ∧ x.2 = r ∧
      r.read.args.lo = pkt.lo ∧ r.read.args.hi = pkt.hi ∧
      r.read.reading = .probe pkt.raw pkt.passed := by
    cases idEq : x.1 with
    | none =>
      rw [stamp,idEq] at got
      contradiction
    | some i =>
      cases probeEq : x.2.read.reading with
      | probe raw flag =>
        rw [stamp,idEq,probeEq] at got
        simp only [w,Option.some.injEq,Prod.mk.injEq] at got
        obtain ⟨⟨start,lo,hi,rawEq,flagEq⟩,same⟩ := got
        rw [← same]
        exact ⟨congrArg some start,rfl,lo,hi,by rw [probeEq,rawEq,flagEq]⟩
      | verify _ _ => rw [stamp,idEq,probeEq] at got; contradiction
      | lookup _ => rw [stamp,idEq,probeEq] at got; contradiction
      | memory _ => rw [stamp,idEq,probeEq] at got; contradiction
  obtain ⟨idx,idxEq⟩ := List.mem_iff_getElem?.mp hx
  have memRow := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2 x hx
  rw [rowOK,spec.1] at memRow
  have assigned : idx ∉ outside xs := by
    intro out
    have no := ((outside_iff idxEq).mp out).1
    rw [spec.1] at no
    contradiction
  obtain ⟨y,hy,idEq,attached⟩ := cover idx x idxEq (Bool.and_eq_true_iff.mp memRow).1 assigned
  have sameStart := Option.some.inj (idEq.symm.trans spec.1)
  have pos := (CommitmentBook.scheduled book).2.2 y hy
  rw [sameStart] at pos
  have sameY := Option.some.inj (pos.symm.trans ((CommitmentBook.scheduled book).2.2 e he))
  rw [sameY,spec.2.1] at attached
  obtain ⟨lo,hi,rd⟩ := spec.2.2
  have binding := attached.attached
  rw [lo,hi] at binding
  exact ⟨r,atR,lo,hi,rd,attached,binding⟩

/-- Obtain the journal evidence from the existing registered check. The
original observation and complete journal are passed to the outer reader.
The comparison is per external occurrence. -/
theorem outer (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es)
    (fit : CommitmentBook.reserved p.book (es.map CommitmentBook.Entry.job) = true)
    {xs : List Labelled} (pass : check t es xs = true)
    {pr : Provider} {o : HistoryRead.Observation D} {ticket : CPU.Reservation.Output D}
    {h : ReleaseStream.History} {d : ReleaseStream.Report}
    (ok : BudgetProjection.verify sel p (journal xs) pr o = some (ticket,h,d)) :
    let q := install p es
    OuterDelivery.Front sel q (journal xs) pr o ticket h d ∧
      OuterDelivery.copied o ∧ ¬ OuterDelivery.clash (OuterDelivery.inputAt sel q (journal xs)) d ∧
      Covers (model sel p es) es xs := by
  intro q
  have run : BudgetProjection.verify sel q (journal xs) pr o = some (ticket,h,d) := by
    rw [BudgetProjection.verify_eq,← GuestPublication.return_exact]
    exact (same_return sel p fit (journal xs) pr o).trans
      ((GuestPublication.return_exact sel p _ _ _).trans
        ((BudgetProjection.verify_eq sel p _ _ _).symm.trans ok))
  obtain ⟨front,copy,noClash⟩ := OuterDelivery.front_of_verify run
  have audit := (OuterDelivery.front_of_verify ok).1.audit
  unfold BudgetProjection.audit at audit
  have reads := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp audit).1).2
  exact ⟨front,copy,noClash,prefix_cover sel p book fit pass reads⟩

/-- Registered command specialization. Absolute start tags, owner
snapshots, deliveries and physical rows come from the independent
capture. The command supplies the actual driver, selection and verifier
journal. There is no premise about factor values or the guest result. -/
theorem registered {C B : Type}
    {cmd : GuestPublication.Command C} {site : GuestPublication.Site}
    {engine : FixedExecution.Engine B Z Words} {pub : GuestPublication.Publication D}
    {pr : Provider} {run : GuestPublication.Run} {b : FixedExecution.Bound C}
    {ticket : CPU.Reservation.Output D} {h : ReleaseStream.History} {d : ReleaseStream.Report}
    {xs : List Labelled}
    (ok : GuestPublication.validate cmd site engine (journal xs) pr pub =
      some (run,b,ticket,h,d))
    (book : CommitmentBook.build scope t os = some es)
    (fit : CommitmentBook.reserved engine.book (es.map CommitmentBook.Entry.job) = true)
    (pass : check t es xs = true) :
    let sel := FixedExecution.selection b
    let p := FixedExecution.compile (FixedExecution.driver b.app engine)
    let q := install p es
    let o := GuestPublication.observe cmd site b pub
    Joined (FixedInputs.policy q) q.count [] ∧
      OuterDelivery.Front sel q (journal xs) pr o ticket h d ∧
      OuterDelivery.copied o ∧ ¬ OuterDelivery.clash (OuterDelivery.inputAt sel q (journal xs)) d ∧
      Covers (model sel p es) es xs ∧
      (∀ g, CPU.Bridge.trace (FixedInputs.stopped sel q) g =
        CPU.Bridge.trace (FixedInputs.stopped sel p) g) ∧
      ∀ y ∈ es, ∀ nonce, Attached (model sel p es) y (key y nonce) nonce := by
  intro sel p q o
  rw [GuestPublication.validate_exact] at ok
  have verified : BudgetProjection.verify sel p (journal xs) pr o = some (ticket,h,d) := by
    rw [BudgetProjection.verify_eq]
    exact (GuestPublication.checks ok).2.2.2
  have compat : CommitmentBook.reserved p.book (es.map CommitmentBook.Entry.job) = true := fit
  obtain ⟨front,copy,noClash,covered⟩ := outer sel p book compat pass verified
  exact ⟨CommitmentBook.checked_join (FixedExecution.driver b.app engine) fit,
    front,copy,noClash,covered,(caller sel p compat).2.2.2,
    fun _ hy => at_key sel p book hy⟩

#print axioms column
#print axioms external
#print axioms get_raw
#print axioms safe
#print axioms decoded
#print axioms coefficients
#print axioms draw
#print axioms sampled
#print axioms native_words
#print axioms values
#print axioms mainFactor
#print axioms main_factor
#print axioms mainPath
#print axioms blakePath
#print axioms windowPath
#print axioms tailPath
#print axioms compiled
#print axioms main_row
#print axioms blake_row
#print axioms main_gate
#print axioms blake_gate
#print axioms pins
#print axioms pin_factor
#print axioms compiler_port
#print axioms body
#print axioms sets
#print axioms ends
#print axioms each_two
#print axioms segments
#print axioms values_each
#print axioms values_append
#print axioms main_segment
#print axioms blake_segment
#print axioms window_segment
#print axioms tail_segment
#print axioms ordered
#print axioms table
#print axioms by_position
#print axioms occurrence_bag
#print axioms side
#print axioms contribution
#print axioms term_eq
#print axioms projection
#print axioms product
#print axioms length
#print axioms Item
#print axioms Record
#print axioms install
#print axioms model
#print axioms key
#print axioms recovered
#print axioms unique_start
#print axioms Attached
#print axioms at_key
#print axioms accumulated
#print axioms hit_iff
#print axioms paid_iff
#print axioms issued
#print axioms issued_at
#print axioms counts
#print axioms probes
#print axioms probes_checked
#print axioms tested_keys
#print axioms key_limbs
#print axioms visit
#print axioms probe_at
#print axioms worker_step
#print axioms from_owner
#print axioms caller
#print axioms same_return
#print axioms same_core
#print axioms Labelled
#print axioms Stamp
#print axioms journal
#print axioms rowOK
#print axioms recorded
#print axioms stamp
#print axioms submitted
#print axioms check
#print axioms issue_order
#print axioms outside
#print axioms outside_iff
#print axioms Tested
#print axioms tested
#print axioms Covers
#print axioms journal_cover
#print axioms prefix_cover
#print axioms at_issue
#print axioms outer
#print axioms registered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttachment
