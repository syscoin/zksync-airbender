import NativeWorkLocalPrices
import NativeEpilogueBoundary

/-!
FF09-SC-RESEARCH-267ec36
First failed openings on the fixed-input release experiment.

The usable occurrence is the one reached through the actual parent entries.
The extractor can disagree with those entries or fail to produce a row.
We charge the first such failure, including an invalid row, on each path.
At a faithful read this gives exactly the missing-opening event.

The counted samples are the original vector tables for each fixed external
coin. A history rate must apply to its actual eligible fiber. Only raw
integer counts are summed across fibers. The fixed endpoint and reported
delivery terms remain those of BudgetProjection.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable section

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass

open Finset NativeChain NativeReceiptBudget
open WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open scoped Classical

attribute [local irreducible] space NativeSampler.limit Fintype.card

variable {K J Ω H : Type}

/-! ### Decoded prefix accounting without a completed chain -/

section Path
variable {c : Checks} {p : Projection K} {root x : K} {d : Nat}

/-- The consumed prefix has one layer per traversed edge. This also holds
when its last child has no opening at all. -/
theorem cut (path : Below c p root d x) :
    (layers p d root).length = d ∧
      ∀ m, layers p (m + d) root = layers p d root ++ layers p m x := by
  induction path with
  | top =>
    simp [layers]
  | @step parent child s l i n total k prior read link inner ih =>
    obtain ⟨len, split⟩ := ih
    have add : layers p (k+1) root = layers p k root ++ [l] := by
      rw [Nat.add_comm k 1, split 1]
      simp [layers, read]
    constructor
    · simp only [add, List.length_append, len, List.length_cons, List.length_nil]
    · intro m
      rw [add, show m + (k+1) = (m+1) + k by omega, split (m+1)]
      simp [layers, read, List.append_assoc]

/-- Along any reached prefix the actual sum of expanded component bins
telescopes. Both the remaining program rank and the inherited component
count are positive. The layer at x need not have verified. -/
theorem balance {top : NC1.Regs} {N : Nat}
    (path : Below c p root d x)
    (start : NC1.decode (p.receipt root).wire = some (top,N)) :
    ∃ r k, NC1.decode (p.receipt x).wire = some (r,k) ∧
      NC1.depth top = NC1.depth r + d ∧
      N = k + (components (layers p d root)).length ∧
      0 < k ∧ d < NC1.depth top ∧ NC1.depth top ≤ 10 ∧ N ≤ 4095 := by
  obtain ⟨_,_,cap,_,high⟩ := (NC1.decode_spec ..).mp start
  have aux : ∀ {e y}, Below c p root e y →
      ∃ r k, NC1.decode (p.receipt y).wire = some (r,k) ∧
        NC1.depth top = NC1.depth r + e ∧
        N = k + (components (layers p e root)).length := by
    intro e y h
    induction h with
    | top => exact ⟨top,N,start,rfl,rfl⟩
    | @step parent child s l i n total j prior read link inner ih =>
      obtain ⟨r,m,decoded,depth,eq⟩ := ih
      obtain ⟨par,k,dec,_⟩ := link.descend
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (decoded.symm.trans par))
      obtain ⟨_,cost,_⟩ := NC1.inherit_spec link.meter dec link.inherited
      have edge := (advance_meter s).depth_step
      have add : layers p (j+1) root = layers p j root ++ [l] := by
        rw [Nat.add_comm j 1, (cut prior).2 1]
        simp [layers, read]
      have bins : (components (layers p (j+1) root)).length =
          (components (layers p j root)).length + (charges l).sum := by
        rw [add]
        simp only [components, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, expand_length, charges]
      exact ⟨s.state,k,dec,by omega,by omega⟩
  obtain ⟨r,k,dec,depth,eq⟩ := aux path
  have pos : 0 < NC1.depth r := by unfold NC1.depth; omega
  have lower := ((NC1.decode_spec ..).mp dec).2.2.2.1
  exact ⟨r,k,dec,depth,eq,by omega,by omega,cap,high⟩

/-- A repeated key cannot be revisited along valid parent links.
The argument uses strict counter descent, independently of program IDs. -/
theorem strict_inherited {y : K} {e : Nat} {r s : NC1.Regs} {n m : Nat}
    (a : Below c p root d x) (b : Below c p root e y)
    (left : NC1.decode (p.receipt x).wire = some (r,n))
    (right : NC1.decode (p.receipt y).wire = some (s,m))
    (lt : d < e) : m < n := by
  induction b generalizing s m with
  | top => omega
  | @step parent child stage l img localN total k prior read link inner ih =>
    obtain ⟨par,j,dec,smaller⟩ := link.descend
    have same := (Prod.mk.inj (Option.some.inj (right.symm.trans dec))).2
    by_cases earlier : d < k
    · have prev := ih par earlier
      omega
    · have eq : d = k := by omega
      subst k
      have node := Option.some.inj (a.current.symm.trans prior.current)
      rw [node] at left
      have count := (Prod.mk.inj (Option.some.inj (left.symm.trans par))).2
      omega

theorem no_return {e : Nat} {top : NC1.Regs} {N : Nat}
    (start : NC1.decode (p.receipt root).wire = some (top,N))
    (a : Below c p root d x) (b : Below c p root e x) (lt : d < e) : False := by
  obtain ⟨r,n,dec,_⟩ := balance a start
  exact (Nat.lt_irrefl n) (strict_inherited a b dec dec lt)

/-- The successfully traversed occurrence list can be priced even at a
failed child. Keep the full inherited envelope at x. This is an NC1
schedule fact only, with no extra credit in the CPU release calculation. -/
theorem prefix_budget {top : NC1.Regs} {N : Nat}
    (path : Below c p root d x)
    (start : NC1.decode (p.receipt root).wire = some (top,N)) :
    let ks := components (layers p d root)
    ∃ r k, NC1.decode (p.receipt x).wire = some (r,k) ∧
      (ks.map NativeAttempts.other).sum +
        NativeAttempts.feeTotal (NativeAttempts.slots ks d) +
        Ledger.envelope .ff09 k (NC1.depth r) ≤
          Ledger.envelope .ff09 N (NC1.depth top) ∧
      Ledger.envelope .ff09 N (NC1.depth top) ≤ Ledger.subtotal := by
  intro ks
  obtain ⟨r,k,dec,depth,eq,_,_,cap,high⟩ := balance path start
  have total : N = k + ks.length := eq
  refine ⟨r,k,dec,?_,?_⟩
  · rw [NativeAttempts.exact_split]
    have each : Ledger.charge .ff09 ks d ≤ Ledger.envelope .ff09 ks.length d :=
      Ledger.ledger_bound .ff09 ks le_rfl le_rfl
    refine (Nat.add_le_add_right each _).trans ?_
    apply le_of_eq
    unfold Ledger.envelope
    rw [total,depth,Nat.add_mul,Nat.add_mul]
    ac_rfl
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ high) (Nat.mul_le_mul_right _ cap)

end Path

/-! ### Local extractor fields

The component price comes from the entry's bins. The parent uses its own
decoded output and one decoded child. Neither constructor requires an
Accepted child, a recursively valid claim or a collision-free hash.
-/

inductive Fields (c : Checks) (p : Projection K) (x : K) : Entry K → Prop where
  | base {l : Layer} {n : Nat}
      (layout : shape .app l)
      (checked : c.verified .app l none (p.receipt x).statement)
      (localN : n = (charges l).sum)
      (decoded : NC1.decode (p.receipt x).wire = some (NC1.start,n))
      (sent : (p.receipt x).digest = c.hash (NativeChain.begin l.program)) :
      Fields c p x (.base l n)
  | parent {y : K} {s : Stage} {l : Layer} {img : Image} {n total k : Nat}
      (inner : p.admitted y)
      (layout : shape s.next l)
      (checked : c.verified s.next l (some (p.receipt y)) (p.receipt x).statement)
      (carried : (p.receipt x).statement = (p.receipt y).statement)
      (got : c.hash img = (p.receipt y).digest)
      (present : img.app ≠ blank)
      (same : repeatOK s img l.program)
      (localN : n = (charges l).sum)
      (prior : NC1.decode (p.receipt y).wire = some (s.state,k))
      (sum : total = k + n)
      (decoded : NC1.decode (p.receipt x).wire = some (s.next.state,total))
      (sent : (p.receipt x).digest = c.hash (NativeChain.record s img l.program)) :
      Fields c p x (.parent y s l img n total)

section Fields
variable {c : Checks} {p : Projection K} {x : K}

/-- Reconstruct scan, inherit and finish from decoded, occurrence-specific
fields. In particular, inherit does not come from an assumed child proof. -/
theorem opens_of_fields {row : Entry K} (read : p.entry x = row)
    (h : Fields c p x row) : Opens c p x := by
  cases h with
  | @base l n layout checked localN decoded sent =>
    have cap := ((NC1.decode_spec ..).mp decoded).2.2.2.2
    have scan : NC1.scan 4095 0 (charges l) = some n :=
      (NC1.scan_spec _ (by decide : 0 ≤ 4095)).mpr ⟨by omega,cap⟩
    exact .base read layout checked scan ((NC1.finish_spec cap).mpr decoded) sent
  | @parent y s l img n total k inner layout checked carried got present same
      localN prior sum decoded sent =>
    have cap := ((NC1.decode_spec ..).mp decoded).2.2.2.2
    have scan : NC1.scan 4095 0 (charges l) = some n :=
      (NC1.scan_spec _ (by decide : 0 ≤ 4095)).mpr ⟨by omega,by omega⟩
    have fits : k ≤ 4095 - n := by omega
    have inherited : NC1.inherit n (p.receipt y).wire = some (s.state,total) := by
      have eq : n + k = total := by omega
      simp [NC1.inherit, prior, NC1.charge, fits, eq]
    exact .parent read
      ⟨layout,checked,carried,got,present,same,scan,inherited,
       (NC1.finish_spec cap).mpr decoded,sent⟩ inner

theorem fields_of_link {y : K} {s : Stage} {l : Layer} {img : Image} {n total : Nat}
    (inner : p.admitted y)
    (link : Link c (p.receipt x) (p.receipt y) s l img n total) :
    Fields c p x (.parent y s l img n total) := by
  obtain ⟨out,k,prior,_⟩ := link.descend
  obtain ⟨_,sum,_⟩ := NC1.inherit_spec link.meter prior link.inherited
  have localN := ((NC1.scan_spec _ (by decide : 0 ≤ 4095)).mp link.meter).1
  exact .parent inner link.layout link.verified link.carried link.got link.present
    link.same (by omega) prior (by omega) out link.sent

theorem fields_iff :
    Fields c p x (p.entry x) ↔ Opens c p x := by
  refine ⟨opens_of_fields rfl,?_⟩
  intro h
  cases h with
  | base read layout checked meter finished sent =>
    obtain ⟨size,cap⟩ := (NC1.scan_spec _ (by decide : 0 ≤ 4095)).mp meter
    rw [read]
    exact .base layout checked (by omega) ((NC1.finish_spec cap).mp finished) sent
  | parent read link inner =>
    rw [read]
    exact fields_of_link inner link

end Fields

abbrev Extract (K : Type) := Fin 10 → Option (K × Entry K)

/-- Canonical readback of a supplied projection. An absent entry is still
a row to check and cannot pass Fields. -/
def readback (u : Trial K) : Extract K := fun i =>
  (atDepth u.projected i.val u.root).map fun x => (x,u.projected.entry x)

def Pass (v : Release) (u : Trial K) (get : Extract K) (i : Fin 10) : Prop :=
  ∃ x row, atDepth u.projected i.val u.root = some x ∧
    get i = some (x,row) ∧ u.projected.entry x = row ∧
    Fields (checks v u) u.projected x row

def Ground (v : Release) (u : Trial K) : Prop :=
  accepted v u ∧ ¬ boundaryFault v u

def Visit (v : Release) (u : Trial K) (i : Fin 10) : Prop :=
  ∃ x, Below (checks v u) u.projected u.root i.val x

/-- A reached occurrence whose earlier reached entries all passed.
No successful execution of the application is required. -/
def Ready (v : Release) (u : Trial K) (get : Extract K) (i : Fin 10) : Prop :=
  Ground v u ∧ Visit v u i ∧
    ∀ j : Fin 10, j.val < i.val → Visit v u j → Pass v u get j

def First (v : Release) (u : Trial K) (get : Extract K) (i : Fin 10) : Prop :=
  Ready v u get i ∧ ¬ Pass v u get i

def Miss (v : Release) (u : Trial K) : Prop :=
  Missing (checks v u) u.projected u.root

section FirstFailure
variable {v : Release} {u : Trial K} {get : Extract K} {i j : Fin 10} {x : K}

theorem root_eq (ok : Ground v u) :
    u.projected.receipt u.root = u.record.answer := by
  by_contra ne
  exact ok.2 (.inr (.inl ne))

/-- Actual receipt rank. A missing row still has an inherited meter.
There is no charge for the uninspected layers in the prefix equality. -/
theorem ready_rank (h : Ready v u get i) :
    ∃ x top N r k,
      atDepth u.projected i.val u.root = some x ∧
      NC1.decode u.record.answer.wire = some (top,N) ∧
      NC1.decode (u.projected.receipt x).wire = some (r,k) ∧
      N = k + (components (layers u.projected i.val u.root)).length ∧
      0 < k ∧ i.val < NC1.depth top ∧ NC1.depth top ≤ 10 ∧ N ≤ 4095 := by
  obtain ⟨x,path⟩ := h.2.1
  obtain ⟨rounds,N,_,dec⟩ := h.1.1.2.2.1
  have start := dec
  rw [← root_eq h.1] at start
  obtain ⟨r,k,current,_,sum,pos,lt,cap,high⟩ := balance path start
  exact ⟨x,⟨0,rounds,0,3⟩,N,r,k,path.current,dec,current,sum,pos,lt,cap,high⟩

theorem pass_opens (path : Below (checks v u) u.projected u.root i.val x)
    (good : Pass v u get i) : Opens (checks v u) u.projected x := by
  obtain ⟨y,row,atY,_,read,fields⟩ := good
  have eq : x = y := Option.some.inj (path.current.symm.trans atY)
  rw [eq]
  exact opens_of_fields read fields

theorem readback_pass (path : Below (checks v u) u.projected u.root i.val x)
    (good : Opens (checks v u) u.projected x) :
    Pass v u (readback u) i := by
  refine ⟨x,u.projected.entry x,path.current,?_,rfl,fields_iff.mpr good⟩
  simp only [readback, path.current, Option.map_some]

theorem first_unique (a : First v u get i) (b : First v u get j) : i = j := by
  apply Fin.ext
  exact le_antisymm
    (le_of_not_gt fun lt => b.2 (a.1.2.2 j lt b.1.2.1))
    (le_of_not_gt fun lt => a.2 (b.1.2.2 i lt a.1.2.1))

/-- The report may fail sooner than the true missing opening.
The least failed report is picked within this outcome, without any
resampling or choice of a different projection. -/
theorem first_of_missing (ok : Ground v u) (miss : Miss v u) (get : Extract K) :
    ∃ i, First v u get i := by
  obtain ⟨d,x,path,_,_,_,_,bad⟩ := miss
  obtain ⟨_,_,_,start⟩ := ok.1.2.2.1
  rw [← root_eq ok] at start
  obtain ⟨_,_,_,_,_,_,depth,limit,_⟩ := balance path start
  let i : Fin 10 := ⟨d,lt_of_lt_of_le depth limit⟩
  let P := fun j => Visit v u j ∧ ¬ Pass v u get j
  have initial : P i := ⟨⟨x,path⟩,fun good => bad (pass_opens path good)⟩
  have search : ∀ n : Nat, (∃ j : Fin 10, j.val < n ∧ P j) →
      ∃ j, First v u get j := by
    intro n
    induction n with
    | zero =>
      rintro ⟨j,h,_⟩
      omega
    | succ n ih =>
      rintro ⟨j,h,reached,fail⟩
      by_cases earlier : ∃ k : Fin 10, k.val < n ∧ P k
      · exact ih earlier
      · refine ⟨j,⟨ok,reached,?_⟩,fail⟩
        intro k lt' visit
        by_contra no
        exact earlier ⟨k,by omega,visit,no⟩
  exact search 10 ⟨i,i.isLt,initial⟩

/-- Projection readback loses nothing at the one-layer boundary.
An arbitrary external extractor only enjoys the forward inclusion above. -/
theorem readback_exact :
    (Ground v u ∧ Miss v u) ↔ ∃ i, First v u (readback u) i := by
  constructor
  · rintro ⟨ok,miss⟩
    exact first_of_missing ok miss _
  · rintro ⟨i,ready,no⟩
    obtain ⟨x,path⟩ := ready.2.1
    obtain ⟨y,_,_,r,k,atY,_,dec,_⟩ := ready_rank ready
    have eq : x = y := Option.some.inj (path.current.symm.trans atY)
    subst y
    obtain ⟨adm,same,_⟩ := path.progress dec
    exact ⟨ready.1,i.val,x,path,i.isLt,path.current,same,adm,
      fun good => no (readback_pass path good)⟩

end FirstFailure

/-! ### The terminal row from the checked NC4 source

The terminal layer is reconstructed from the two retained regions and
the inherited counter difference. The external source still has to name
the occurrence of the child and interpret the local verifier relation.
-/

section Terminal
open RetainedEpilogue (child unified layer prev coreProfile)
open RetainedEpilogue.Unified.Statement (iterations)
open NC4.Sidecar (Words)

def header (u : Trial K) : Words := u.record.retained.take 271
def tail64 (u : Trial K) : Words :=
  u.record.retained.drop (u.record.retained.length - 64)

/-- No supplied role, program digest, BLAKE count, total, or preimage.
Only the occurrence key y is an argument in addition to the trial. -/
def terminalRow (u : Trial K) (y : K) : Entry K :=
  match NC1.decode u.record.answer.wire, NC1.decode (child (header u)).wire with
  | some (r,n), some (_,k) =>
    .parent y (prev (r.unified - 1))
      (layer V33.Pinned.digest (header u)
        (BitVec.ofNat 32 (n - k - unified (header u))))
      (RetainedEpilogue.image (tail64 u)) (n - k) n
  | _, _ => .absent

def Interpreted (u : Trial K) : Entry K → Prop
  | .parent _ s l _ _ _ =>
    u.localCheck s.next l (some (child (header u))) u.record.answer.statement
  | _ => False

/-- This is the source boundary left after reconstruction. Entry equality
requires that the supplied projection really describes this invocation.
Admission of its selected child is distinct from opening the child. -/
structure TerminalBinding (u : Trial K) (y : K) : Prop where
  admitted : u.projected.admitted y
  output : u.projected.receipt y = child (header u)
  entry : u.projected.entry u.root = terminalRow u y
  interpretation : Interpreted u (terminalRow u y)

variable {u : Trial K} {valid : Digest → Prop} {y : K}

/-- The reconstructed difference really is the recorded component count,
including the explicitly read BLAKE word. All image and counter equations
come from the checked reader. This theorem has no local soundness premise. -/
theorem terminal_decode (yes : accepted (ReleaseReadback.model valid) u) (key : K) :
    ∃ (r n k : Nat) (b : NC4.Sidecar.Word),
      coreProfile u.record.answer r n ∧
      NC1.decode (child (header u)).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + unified (header u) + b.toNat ∧ k < n ∧ n ≤ 4095 ∧
      terminalRow u key = .parent key (prev (r-1))
        (layer V33.Pinned.digest (header u) b) (RetainedEpilogue.image (tail64 u))
        (unified (header u) + b.toNat) n ∧
      (u.localCheck (prev (r-1)).next (layer V33.Pinned.digest (header u) b)
          (some (child (header u))) u.record.answer.statement →
        Link (checks (ReleaseReadback.model valid) u) u.record.answer
          (child (header u)) (prev (r-1)) (layer V33.Pinned.digest (header u) b)
          (RetainedEpilogue.image (tail64 u)) (unified (header u) + b.toNat) n) := by
  obtain ⟨r,n,pos,dec⟩ := yes.2.2.1
  have core : coreProfile u.record.answer r n := ⟨pos,dec⟩
  have wire : NC4.Wire.verify V33.NativeRoute.Settlement.cache
      (RetainedEpilogue.terminal (RetainedEpilogue.Counted.components iterations)
        ReturnBridge.outer V33.Pinned.digest) u.wire = some u.record := yes.2.1
  obtain ⟨s,ok,events,_,head,_,_,tail,_,done⟩ := RetainedEpilogue.splitWire wire
  have he : header u = s.h := head
  have te : tail64 u = s.xs := tail
  let observed := RetainedEpilogue.observed V33.NativeRoute.Settlement.cache
    (RetainedEpilogue.Counted.components iterations) ReturnBridge.outer.hash
    V33.Pinned.digest u.record.events (r-1)
  have fact : observed.verified (.loop (r-1)) (layer V33.Pinned.digest s.h s.b)
      (some (child s.h)) (child s.h).statement :=
    ⟨s,ok,events,rfl,rfl,rfl,rfl⟩
  have link := RetainedEpilogue.endLink (c := observed) (digest := V33.Pinned.digest)
    ok.headOK ok.cap done core fact
  obtain ⟨k,kd,total,lt,cap⟩ := RetainedEpilogue.exactCount (s := s) (r := r) link
  refine ⟨r,n,k,s.b,core,?_,?_,lt,cap,?_,?_⟩
  · rw [he]
    exact kd
  · rw [he]
    exact total
  · have diff : n - k = unified s.h + s.b.toNat := by omega
    have word : n - k - unified s.h = s.b.toNat := by omega
    unfold terminalRow
    rw [he,te,dec,kd]
    simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [diff]
  · rw [he,te]
    intro localOK
    exact ⟨link.layout,localOK,link.carried,link.got,link.present,link.same,
      link.meter,link.inherited,link.finished,link.sent⟩

theorem terminal_pass {get : Extract K}
    (ok : Ground (ReleaseReadback.model valid) u)
    (bind : TerminalBinding u y)
    (reported : get 0 = some (u.root,terminalRow u y)) :
    Pass (ReleaseReadback.model valid) u get 0 := by
  obtain ⟨r,n,k,b,_,_,_,_,_,row,build⟩ := terminal_decode ok.1 y
  have localOK := bind.interpretation
  rw [row, Interpreted] at localOK
  have actual := build localOK
  rw [← root_eq ok, ← bind.output] at actual
  refine ⟨u.root,terminalRow u y,rfl,reported,bind.entry,?_⟩
  rw [row]
  exact fields_of_link bind.admitted actual

theorem terminal_readback (ok : Ground (ReleaseReadback.model valid) u)
    (bind : TerminalBinding u y) :
    Pass (ReleaseReadback.model valid) u (readback u) 0 := by
  apply terminal_pass ok bind
  change some (u.root,u.projected.entry u.root) = some (u.root,terminalRow u y)
  rw [bind.entry]

/-- The first actual child of the registered terminal call is now a
Below occurrence. Its own opening is left entirely unchecked here. -/
theorem terminal_next (ok : Ground (ReleaseReadback.model valid) u)
    (bind : TerminalBinding u y) :
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root 1 y ∧
    ∃ r n k, coreProfile u.record.answer r n ∧
      NC1.decode (u.projected.receipt y).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + (components (layers u.projected 1 u.root)).length ∧
      k < n ∧ n ≤ 4095 := by
  obtain ⟨r,n,k,b,core,kd,_,lt,cap,row,build⟩ := terminal_decode ok.1 y
  have localOK := bind.interpretation
  rw [row, Interpreted] at localOK
  have actual := build localOK
  rw [← root_eq ok, ← bind.output] at actual
  have start : u.projected.admitted u.root :=
    Classical.byContradiction fun no => ok.2 (.inl no)
  have read := bind.entry.trans row
  have path : Below (checks (ReleaseReadback.model valid) u) u.projected u.root 1 y :=
    .step (.top start) read actual bind.admitted
  refine ⟨path,r,n,k,core,?_,?_,lt,cap⟩
  · rw [bind.output]
    exact kd
  · have dec := core.2
    rw [← root_eq ok] at dec
    obtain ⟨st,m,current,_,cost,_⟩ := balance path dec
    rw [bind.output] at current
    have eq := (Prod.mk.inj (Option.some.inj (current.symm.trans kd))).2
    rw [eq] at cost
    exact cost

end Terminal

/-! ### First-failure mass over a common population

Every index gets a choice of one marginal certificate or a family of
conditional certificates. The latter denominators are the actual
numbers of eligible samples in the corresponding history fibers.
-/

structure Fraction where
  num : Nat
  den : Nat
  positive : 0 < den

def Fraction.cap (q : Fraction) (mass : Nat) : Nat := q.num * mass / q.den

theorem Fraction.cap_iff (q : Fraction) (mass failures : Nat) :
    failures ≤ q.cap mass ↔ failures * q.den ≤ q.num * mass := by
  exact Nat.le_div_iff_mul_le q.positive

inductive Price (H : Type) where
  | marginal (q : Fraction)
  | conditional (q : H → Fraction)

/-- The observation and extractor run on the same sample. The label is
used as a partition only. The proofs never infer a conditional law from
the mere fact that a label is public. -/
structure Census (Ω K H : Type) where
  trial : Ω → Trial K
  get : Ω → Extract K
  history : Fin 10 → Ω → H
  price : Fin 10 → Price H

namespace Census

variable (b : Census Ω K H) (v : Release) (pool : Finset Ω)

def reached (i : Fin 10) :=
  pool.filter fun w => Ready v (b.trial w) (b.get w) i

def failed (i : Fin 10) :=
  pool.filter fun w => First v (b.trial w) (b.get w) i

def histories (i : Fin 10) :=
  (b.reached v pool i).image (b.history i)

def fiber (i : Fin 10) (h : H) :=
  (b.reached v pool i).filter fun w => b.history i w = h

def losses (i : Fin 10) (h : H) :=
  (b.failed v pool i).filter fun w => b.history i w = h

def rejected :=
  pool.filter fun w => ∃ i, First v (b.trial w) (b.get w) i

def missing :=
  pool.filter fun w => Ground v (b.trial w) ∧ Miss v (b.trial w)

theorem failed_subset (i : Fin 10) : b.failed v pool i ⊆ b.reached v pool i := by
  intro w hw
  obtain ⟨mem,ready,_⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem,ready⟩

theorem missing_subset : b.missing v pool ⊆ b.rejected v pool := by
  intro w hw
  obtain ⟨mem,ok,miss⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem,first_of_missing ok miss (b.get w)⟩

theorem exact_of_readback
    (same : ∀ w ∈ pool, b.get w = readback (b.trial w)) :
    b.missing v pool = b.rejected v pool := by
  apply Subset.antisymm (b.missing_subset v pool)
  intro w hw
  obtain ⟨mem,first⟩ := mem_filter.mp hw
  rw [same w mem] at first
  exact mem_filter.mpr ⟨mem,readback_exact.mpr first⟩

/-- A sample pays for only its first failed invocation. -/
theorem exact_total :
    (b.rejected v pool).card = ∑ i : Fin 10, (b.failed v pool i).card := by
  have eq : b.rejected v pool = univ.biUnion (b.failed v pool) := by
    ext w
    constructor
    · intro hw
      obtain ⟨mem,i,fail⟩ := mem_filter.mp hw
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem,fail⟩⟩
    · intro hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      obtain ⟨mem,fail⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem,i,fail⟩
  rw [eq]
  apply card_biUnion
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro w left right
  exact ne (first_unique (mem_filter.mp left).2 (mem_filter.mp right).2)

/-- Equal public histories retain their multiplicity. -/
theorem exact_fibers (i : Fin 10) :
    (b.failed v pool i).card =
      ∑ h ∈ b.histories v pool i, (b.losses v pool i h).card := by
  have maps : Set.MapsTo (b.history i) ↑(b.failed v pool i)
      ↑(b.histories v pool i) :=
    fun _ hw => mem_image_of_mem _ (b.failed_subset v pool i hw)
  exact card_eq_sum_card_fiberwise maps

theorem exact_reached (i : Fin 10) :
    (b.reached v pool i).card =
      ∑ h ∈ b.histories v pool i, (b.fiber v pool i h).card := by
  have maps : Set.MapsTo (b.history i) ↑(b.reached v pool i)
      ↑(b.histories v pool i) := fun _ hw => mem_image_of_mem _ hw
  exact card_eq_sum_card_fiberwise maps

def Valid (i : Fin 10) : Price H → Prop
  | .marginal q =>
      (b.failed v pool i).card * q.den ≤ q.num * pool.card
  | .conditional q =>
      ∀ h ∈ b.histories v pool i,
        (b.losses v pool i h).card * (q h).den ≤
          (q h).num * (b.fiber v pool i h).card

def cap (i : Fin 10) : Price H → Nat
  | .marginal q => q.cap pool.card
  | .conditional q =>
      ∑ h ∈ b.histories v pool i, (q h).cap (b.fiber v pool i h).card

def Certified : Prop := ∀ i, b.Valid v pool i (b.price i)

def bill := ∑ i : Fin 10, b.cap v pool i (b.price i)

theorem slot (i : Fin 10) (price : Price H) (ok : b.Valid v pool i price) :
    (b.failed v pool i).card ≤ b.cap v pool i price := by
  cases price with
  | marginal q =>
    exact (q.cap_iff _ _).mpr ok
  | conditional q =>
    rw [b.exact_fibers v pool i]
    change _ ≤ ∑ h ∈ b.histories v pool i, (q h).cap (b.fiber v pool i h).card
    refine sum_le_sum fun h hh => ?_
    exact ((q h).cap_iff _ _).mpr (ok h hh)

theorem billed (ok : b.Certified v pool) :
    (b.rejected v pool).card ≤ b.bill v pool := by
  rw [b.exact_total v pool]
  exact sum_le_sum fun i _ => b.slot v pool i (b.price i) (ok i)

/-- The missing numerator is for the entire original population,
with no division by the number of receipts or successful paths. -/
theorem missing_count (ok : b.Certified v pool) :
    (b.missing v pool).card ≤ b.bill v pool :=
  (card_le_card (b.missing_subset v pool)).trans (b.billed v pool ok)

private theorem member {A : Type} {s : Finset A} {p : A → Prop}
    {dec : DecidablePred p} {a : A} :
    a ∈ @Finset.filter A p dec s ↔ a ∈ s ∧ p a := by
  let _ : DecidablePred p := dec
  exact mem_filter

theorem missing_units (ok : b.Certified v pool) {units : Nat}
    (size : b.bill v pool * 2^209 ≤ units * pool.card) :
    Composition.Bound pool (fun w => Ground v (b.trial w) ∧ Miss v (b.trial w)) units := by
  unfold Composition.Bound
  apply Nat.le_trans _ size
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (b.missing_count v pool ok)
  apply card_le_card
  intro w hw
  rw [member] at hw
  exact mem_filter.mpr hw

/-- A constant conditional price scales with the actually reached mass.
This is the direction in which conditioning can be removed. -/
theorem constant_rate (i : Fin 10) (q : Fraction)
    (ok : b.Valid v pool i (.conditional fun _ => q)) :
    (b.failed v pool i).card * q.den ≤ q.num * (b.reached v pool i).card := by
  rw [b.exact_fibers v pool i,b.exact_reached v pool i,sum_mul,mul_sum]
  exact sum_le_sum fun h hh => ok h hh

/-- A provider may certify a different local exceptional event in each
public fiber. Outside that event it produces a matching one-layer row.
This avoids requiring a direct count of the failed report itself. -/
theorem by_fiber (i : Fin 10) (q : H → Fraction) (exceptional : H → Ω → Prop)
    (row : ∀ h ∈ b.histories v pool i, ∀ w ∈ b.fiber v pool i h,
      ¬ exceptional h w → Pass v (b.trial w) (b.get w) i)
    (small : ∀ h ∈ b.histories v pool i,
      ((b.fiber v pool i h).filter (exceptional h)).card * (q h).den ≤
        (q h).num * (b.fiber v pool i h).card) :
    b.Valid v pool i (.conditional q) := by
  intro h hh
  have sub : b.losses v pool i h ⊆ (b.fiber v pool i h).filter (exceptional h) := by
    intro w hw
    obtain ⟨fail,same⟩ := mem_filter.mp hw
    have mem : w ∈ b.fiber v pool i h :=
      mem_filter.mpr ⟨b.failed_subset v pool i fail,same⟩
    refine mem_filter.mpr ⟨mem,?_⟩
    by_contra outside
    exact (mem_filter.mp fail).2.2 (row h hh w mem outside)
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (small h hh)

/-- A marginal estimate is used on the full sample set. It need not hold
on any particular history, and earns no reach-probability multiplier. -/
theorem by_marginal (i : Fin 10) (q : Fraction) (exceptional : Ω → Prop)
    (row : ∀ w ∈ b.reached v pool i, ¬ exceptional w → Pass v (b.trial w) (b.get w) i)
    (small : (pool.filter exceptional).card * q.den ≤ q.num * pool.card) :
    b.Valid v pool i (.marginal q) := by
  have sub : b.failed v pool i ⊆ pool.filter exceptional := by
    intro w hw
    refine mem_filter.mpr ⟨(mem_filter.mp hw).1,?_⟩
    by_contra outside
    exact (mem_filter.mp hw).2.2 (row w (b.failed_subset v pool i hw) outside)
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans small

/-- Supplying this zero rate requires a linked terminal source for EVERY
eligible sample. A single capture cannot provide the quantified premise. -/
theorem terminal_zero (valid : Digest → Prop)
    (linked : ∀ w ∈ pool, Ground (ReleaseReadback.model valid) (b.trial w) →
      ∃ y, TerminalBinding (b.trial w) y ∧
        b.get w 0 = some ((b.trial w).root,terminalRow (b.trial w) y)) :
    b.Valid (ReleaseReadback.model valid) pool 0 (.marginal ⟨0,1,by decide⟩) := by
  have empty : b.failed (ReleaseReadback.model valid) pool 0 = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro w mem bad
    obtain ⟨y,bind,report⟩ := linked w mem bad.1.1
    exact bad.2 (terminal_pass bad.1.1 bind report)
  change (b.failed (ReleaseReadback.model valid) pool 0).card * 1 ≤ 0 * pool.card
  simp only [empty,card_empty,Nat.zero_mul,le_refl]

end Census

/-! ### The stopped vector experiment

The same public view determines the extractor output and the history
label. A conditional estimate still has to be proved on this fiber.
The policy has no access here to unqueried table cells.
-/

attribute [local irreducible] ReleaseReadback.model V33.Pinned.digest

structure Guide (J K H : Type) where
  extract : Seen J → Extract K
  history : Fin 10 → Seen J → H
  price : Fin 10 → Price H

section Stopped

variable {s : Scenario J K} {plan : Plan J} {f : VectorTable J} {n : Nat}

def book (s : Scenario J K) (v : Release) (g : Guide J K H) :
    Census (VectorTable J) K H where
  trial w := LocalPrices.record s v (trace s w)
  get w := g.extract (visible s (trace s w))
  history i w := g.history i (visible s (trace s w))
  price := g.price

/-- No auxiliary report oracle is needed for a caller that already emits
a full projection. The canonical extractor sees only the stopped view. -/
def canonical (s : Scenario J K) (v : Release) (labels : Fin 10 → Seen J → H)
    (prices : Fin 10 → Price H) : Guide J K H where
  extract h := readback (Machine.trial v (s.finish h))
  history := labels
  price := prices

/-- On the canonical projection, each counted opening failure is genuine
in the model and the accounting is an equality before applying rates. -/
theorem canonical_count (s : Scenario J K) (v : Release)
    (labels : Fin 10 → Seen J → H) (prices : Fin 10 → Price H)
    (pool : Finset (VectorTable J)) :
    let b := book s v (canonical s v labels prices)
    (b.missing v pool).card = ∑ i : Fin 10, (b.failed v pool i).card := by
  intro b
  rw [b.exact_of_readback v pool (fun _ _ => rfl)]
  exact b.exact_total v pool

/-- Accepted and boundary-clean follow from the pending event carried by
the actual leaf. They are not independent hypotheses on the extractor. -/
theorem ground_of_gap {p : MeasuredBudget.Positions J n}
    {t : TreeReceipt.Full s plan f} {v : Release} {a : LocalPrices.Sheet J n}
    {h : Log J} (bad : LocalPrices.gap p t v a h) :
    Ground v (LocalPrices.record s v h) ∧ localFault v (LocalPrices.record s v h) := by
  obtain ⟨⟨r,_,eq,pending,_⟩,_⟩ := bad.1
  subst h
  exact ⟨⟨pending.2.2.1,fun b => pending.2.1 (.inr ⟨pending.2.2.1,b⟩)⟩,
    pending.2.2.2⟩

/-- Only uncovered application faults with a recovered complete chain
remain here. A report failure is charged by the first-failure book. -/
def baseGap (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H) (h : Log J) :=
  let u := LocalPrices.record s v h
  LocalPrices.gap p t v a h ∧
    (¬ ∃ i, First v u (g.extract (visible s h)) i) ∧
    LocalPrices.source v u none ∧
    ∃ artifact count, NativeChain.Complete (checks v u) v.image
      u.projected u.root artifact count

theorem gap_cases {p : MeasuredBudget.Positions J n}
    {t : TreeReceipt.Full s plan f} {v : Release} {a : LocalPrices.Sheet J n}
    (g : Guide J K H) {h : Log J} (bad : LocalPrices.gap p t v a h) :
    (∃ i, First v (LocalPrices.record s v h) (g.extract (visible s h)) i) ∨
      baseGap p t v a g h := by
  obtain ⟨ground,fault⟩ := ground_of_gap bad
  by_cases hit : ∃ i, First v (LocalPrices.record s v h) (g.extract (visible s h)) i
  · exact Or.inl hit
  · have no : ¬ Miss v (LocalPrices.record s v h) :=
      fun miss => hit (first_of_missing ground miss _)
    have good := recover v _ ground.1 ground.2 no
    exact Or.inr ⟨bad,hit,⟨no,fault.resolve_left no⟩,good.2.2.2⟩

variable [Fintype J]

def baseTags (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H) (pick : Log J → J) :=
  LocalPrices.tags s pick (baseGap p t v a g)

/-- The first term counts raw exceptional tables. The second is the
rounded tag price times the population. The existing sheet and automatic
reset debit have already been subtracted once. -/
def Fits (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H) (pick : Log J → J) :=
  let N := (tables J space).card
  (book s v g).bill v (tables J space) * 2^209 +
    LocalPrices.rounded (baseTags p t v a g pick) * N ≤
      (MeasuredBudget.remaining n - LocalPrices.debit a) * N

/-- Exact opening allowance after the other residual debits. -/
theorem fits_iff (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H) (pick : Log J → J) :
    Fits p t v a g pick ↔
      LocalPrices.rounded (baseTags p t v a g pick) ≤
        MeasuredBudget.remaining n - LocalPrices.debit a ∧
      (book s v g).bill v (tables J space) ≤
        ResidualPrices.ceiling (tables J space).card
          (MeasuredBudget.remaining n - LocalPrices.debit a)
          (LocalPrices.rounded (baseTags p t v a g pick)) := by
  have pos : 0 < (tables J space).card := card_pos.mpr ⟨f,mem_univ _⟩
  dsimp only [Fits]
  rw [Nat.add_comm]
  exact ResidualPrices.ceiling_iff _ _ _ _ pos

theorem gap_bound (p : MeasuredBudget.Positions J n) (t : TreeReceipt.Full s plan f)
    (v : Release) (a : LocalPrices.Sheet J n) (g : Guide J K H) (pick : Log J → J)
    (rates : (book s v g).Certified v (tables J space))
    (fits : Fits p t v a g pick) :
    Composition.Bound (tables J space)
      (fun w => LocalPrices.gap p t v a (trace s w))
      (MeasuredBudget.remaining n - LocalPrices.debit a) := by
  let D := tables J space
  let b := book s v g
  let z := baseTags p t v a g pick
  let base := fun w => baseGap p t v a g (trace s w)
  have bound : Composition.Bound D base (LocalPrices.rounded z) := by
    refine LocalPrices.tags_price z ?_ ((LocalPrices.rounded_iff z).mp le_rfl)
    intro w hw
    exact LocalPrices.tags_cover (s := s) (g := w)
      (E := baseGap p t v a g) pick hw
  have sub : (D.filter fun w => LocalPrices.gap p t v a (trace s w)) ⊆
      b.rejected v D ∪ D.filter base := by
    intro w hw
    obtain ⟨mem,bad⟩ := mem_filter.mp hw
    apply mem_union.mpr
    rcases gap_cases g bad with first | application
    · exact Or.inl (mem_filter.mpr ⟨mem,first⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem,application⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  unfold Composition.Bound at bound ⊢
  refine (Nat.mul_le_mul_right (2^209) count).trans ?_
  rw [Nat.add_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (b.billed v D rates)) bound).trans fits

/-- Derives the original MeasuredBudget rest field. The existing main,
first-shift, repeated-event, offer and reset accounting is unchanged. -/
theorem stopped_rest (p : MeasuredBudget.Positions J n) (slots : n ≤ 54)
    (t : TreeReceipt.Full s plan f) (v : Release) (bucket : Log J → MeasuredBudget.Bucket)
    (a : LocalPrices.Sheet J n) (g : Guide J K H) (pick : Log J → J)
    (rates : (book s v g).Certified v (tables J space))
    (fits : Fits p t v a g pick) :
    (MeasuredBudget.classify t (MeasuredBudget.residual p t v) bucket).fits
      (tables J space).card n := by
  have user := LocalPrices.slots_price t a
  have auto := LocalPrices.automatic_price t p
  rw [TreeReceipt.fits,← Tree.observed_count] at user auto
  have paid : Composition.Bound (tables J space)
      (fun w => a.paid (trace s w) ∨ LocalPrices.automatic p (trace s w))
      (LocalPrices.debit a) :=
    Composition.count_pair (fun _ _ yes => yes) user auto
  have extra := gap_bound p t v a g pick rates fits
  have bill := Composition.count_pair (samples := tables J space)
    (bad := fun w => MeasuredBudget.residual p t v (trace s w))
    (fun _ _ yes => or_iff_not_imp_left.mpr fun no => ⟨yes,no⟩) paid extra
  rw [MeasuredBudget.Counts.fits,MeasuredBudget.classified,
    Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),← Tree.observed_count]
  rwa [Nat.add_sub_of_le (LocalPrices.cost_fits a slots p)] at bill

end Stopped

/-! ### Release-candidate interface -/

section ReleaseCase

open FixedInputs (Program Selection)
open BudgetProjection (Result errors)
open ReleaseCertificate (observation)
open ReleaseReadback (model)

variable {W S α C T β : Type} {bits r₁ r₂ transport : Nat}
  {fallback : Adapter.Reader}

def Prices (i : Selection W) (b : Program S K α)
    (valid : Digest → Prop) (g : Guide Request K H) : Prop :=
  (book (FixedInputs.stopped i b) (model valid) g).Certified
    (model valid) (tables Request space)

def Room (i : Selection W) (b : Program S K α) (valid : Digest → Prop)
    (joined : Sequence.Joined (FixedInputs.policy b) b.count [])
    (a : LocalPrices.Assignment) (g : Guide Request K H) : Prop :=
  Fits a.position ((FixedInputs.invariant i b joined).tree a.initial)
    (model valid) a.sheet g (a.localPick none)

/-- No grouped opening-tag bound or aggregate missing bound is used.
The base application coverage is still billed in Room. -/
def evidence (i : Selection W) (b : Program S K α) (valid : Digest → Prop)
    (joined : Sequence.Joined (FixedInputs.policy b) b.count [])
    (a : LocalPrices.Assignment) (g : Guide Request K H)
    (width : 32 ≤ bits) (guest : LocalPrices.guestLink i valid)
    (rates : Prices i b valid g) (room : Room i b valid joined a g)
    (cx : LocalPrices.rounded (LocalPrices.extraTags i b a) ≤ r₁)
    (cy : LocalPrices.rounded (LocalPrices.boundaryTags i b valid a bits fallback) ≤ r₂)
    (cz : LocalPrices.rounded (LocalPrices.transferTags i b a bits fallback) ≤ transport) :
    MeasuredBudget.LocalEvidence
      ⟨FixedInputs.template i b,b.book,b.select,b.count,joined⟩
      i.guest valid bits fallback r₁ r₂ transport where
  n := a.n
  slots := a.slots
  position := a.position
  initial := a.initial
  bucket := a.bucket
  rest := stopped_rest a.position a.slots ((FixedInputs.invariant i b joined).tree a.initial)
    (model valid) a.bucket a.sheet g (a.localPick none) rates room
  estimates := LocalPrices.estimates i b valid width guest
    ((FixedInputs.invariant i b joined).tree a.initial)
    (LocalPrices.extraTags i b a) (LocalPrices.boundaryTags i b valid a bits fallback)
    (LocalPrices.transferTags i b a bits fallback)
    (fun _ yes => LocalPrices.tags_cover a.extraPick yes)
    (fun _ yes => LocalPrices.tags_cover a.boundaryPick yes)
    (fun _ yes => LocalPrices.tags_cover a.transferPick yes)
    ((LocalPrices.rounded_iff _).mp cx) ((LocalPrices.rounded_iff _).mp cy)
    ((LocalPrices.rounded_iff _).mp cz)

/-- Same wrong-return event and full-population public charge as the
original release theorem. An occurrence price is spent inside the existing
per-coin local allowance. No second public or per-program allowance. -/
theorem receipt_140 [DecidableEq T]
    (family : FixedInputs.Family C T W S K α) (obs : C → BudgetProjection.Evidence β)
    (join : ∀ c, Sequence.Joined (FixedInputs.policy (family.program c))
      (family.program c).count [])
    (valid : Digest → Prop) (cs : Finset C) (a : C → LocalPrices.Assignment)
    (g : C → Guide Request K H)
    (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (live : cs.Nonempty) (result : C → Result) (e : Nat)
    (guest : ∀ c ∈ cs, LocalPrices.guestLink (family.selected c) valid)
    (rates : ∀ c ∈ cs, Prices (family.selected c) (family.program c) valid (g c))
    (room : ∀ c ∈ cs, Room (family.selected c) (family.program c)
      valid (join c) (a c) (g c))
    (shared : LocalPrices.extraUnits family cs a +
      LocalPrices.boundaryUnits family valid cs a bits fallback +
      LocalPrices.transferUnits family cs a bits fallback +
      ReleaseCertificate.cost (errors family obs cs result) cs.card ≤
        MeasuredBudget.publicRoom) :
    0 < cs.card ∧ (cs.filter fun c => wrong (model valid)
      (observation (family.input (family.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  refine BudgetProjection.receipt_140 family obs join valid width cs live result e
    (fallback := fallback) (r₁ := LocalPrices.extraUnits family cs a)
    (r₂ := LocalPrices.boundaryUnits family valid cs a bits fallback)
    (transport := LocalPrices.transferUnits family cs a bits fallback) ?_ shared
  intro c hc
  exact evidence (family.selected c) (family.program c) valid (join c) (a c) (g c)
    width (guest c hc) (rates c hc) (room c hc)
    (le_sup (f := fun k => LocalPrices.rounded
      (LocalPrices.extraTags (family.selected k) (family.program k) (a k))) hc)
    (le_sup (f := fun k => LocalPrices.rounded
      (LocalPrices.boundaryTags (family.selected k) (family.program k)
        valid (a k) bits fallback)) hc)
    (le_sup (f := fun k => LocalPrices.rounded
      (LocalPrices.transferTags (family.selected k) (family.program k)
        (a k) bits fallback)) hc)

end ReleaseCase

#print axioms cut
#print axioms balance
#print axioms strict_inherited
#print axioms no_return
#print axioms prefix_budget
#print axioms Fields
#print axioms opens_of_fields
#print axioms fields_of_link
#print axioms fields_iff
#print axioms Extract
#print axioms readback
#print axioms Pass
#print axioms Ground
#print axioms Visit
#print axioms Ready
#print axioms First
#print axioms Miss
#print axioms root_eq
#print axioms ready_rank
#print axioms pass_opens
#print axioms readback_pass
#print axioms first_unique
#print axioms first_of_missing
#print axioms readback_exact
#print axioms header
#print axioms tail64
#print axioms terminalRow
#print axioms Interpreted
#print axioms TerminalBinding
#print axioms terminal_decode
#print axioms terminal_pass
#print axioms terminal_readback
#print axioms terminal_next
#print axioms Fraction
#print axioms Fraction.cap
#print axioms Fraction.cap_iff
#print axioms Price
#print axioms Census
#print axioms Census.reached
#print axioms Census.failed
#print axioms Census.histories
#print axioms Census.fiber
#print axioms Census.losses
#print axioms Census.rejected
#print axioms Census.missing
#print axioms Census.failed_subset
#print axioms Census.missing_subset
#print axioms Census.exact_of_readback
#print axioms Census.exact_total
#print axioms Census.exact_fibers
#print axioms Census.exact_reached
#print axioms Census.Valid
#print axioms Census.cap
#print axioms Census.Certified
#print axioms Census.bill
#print axioms Census.slot
#print axioms Census.billed
#print axioms Census.missing_count
#print axioms Census.missing_units
#print axioms Census.constant_rate
#print axioms Census.by_fiber
#print axioms Census.by_marginal
#print axioms Census.terminal_zero
#print axioms Guide
#print axioms book
#print axioms canonical
#print axioms canonical_count
#print axioms ground_of_gap
#print axioms baseGap
#print axioms gap_cases
#print axioms baseTags
#print axioms Fits
#print axioms fits_iff
#print axioms gap_bound
#print axioms stopped_rest
#print axioms Prices
#print axioms Room
#print axioms evidence
#print axioms receipt_140

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass
end
