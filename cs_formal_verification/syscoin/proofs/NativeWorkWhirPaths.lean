import NativeWorkVisibleRecording

/-!
First Unified WHIR shift, in retained-word coordinates. Replay the three
leaf readers with their distinct sharing stacks and the actual sorted draw.
Complete each multiproof in a sparse heap, then check every opening against
that heap. Each sibling is backed by a real request or another opened path.
The sparse heap is only a witness for this transcript. It cannot be used to
choose a pre-query oracle. No inverse property of a digest is required.

After CursorEvidence.validate and VisibleRecording.check, call check on
the retained words and returned request. The additional comparisons here
are diagnostics on an observed return. Verifier acceptance is unchanged.

Given recording x and request q from these two checks, run
  Merkle.check x.terminal.cert.report.tr.retained q
The report contains the original positions in sorted replay order and
three independent sparse heaps. The theorem accepted supplies Complete.
Complete.position and Complete.sibling_origin locate the source data.
Complete.cap_word selects the same limb in both streams. The local
Realizes obligations and the alternative binding residual in firstShift
concern the preselected oracles only at the queried subtrees.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

namespace Ledger.NativeAdaptiveOracle.WhirLocal.Merkle
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Digest Receipt Walk run run_complete stream)
open NC4.Sidecar.Setup (sibling Nodes widthAt cap WIDTH)
open NC4.Sidecar.Path (queryAt addressAt node_bounds combine)
open V33.NativeRoute.Settlement (cache)
open V33.Pinned.Anchors (fastTables)
open V33.Pinned
open Blocks Blocks.Concrete NativeSampler
open V33.Guest (Buf)

attribute [local irreducible] Blake.hashes Whir.parent Whir.leafHash Whir.treeIndex
  Anchors.fastTables Anchors.heap Openings.frontPlan Visible.projected

inductive Role | memory | witness | setup deriving DecidableEq, Repr

def columns : Role → Nat
  | .memory => cfg.memory
  | .witness => cfg.witness
  | .setup => cfg.setup

def caps (p : Initial) : Role → Words
  | .memory => p.memory
  | .witness => p.witness
  | .setup => p.setup

def field (t : Triple) : Role → Leaf
  | .memory => t.mem
  | .witness => t.wit
  | .setup => t.setup

def saved (s : Whir.Paths) : Role → Saved
  | .memory => s.memory
  | .witness => s.witness
  | .setup => s.setup

structure Ask where
  key : NC4.Sidecar.Setup.Query
  hit : Option Digest
  words : Words

def supply (u : NC4.Sidecar.Setup.Query) (v : Option Digest) (es : List Event) : Ask :=
  ⟨u,v,match v with
       | some d => List.ofFn d
       | none => stream false (es.take 8)⟩

def requests : List Event → List Ask
  | [] => []
  | .cached u v :: es => supply u v es :: requests es
  | _ :: es => requests es

structure Packet where
  data : Words
  events : List Event
  asks : List Ask

def packet (a : Leaf) (es : List Event) : Packet := ⟨a.data,es,requests es⟩

structure Row where
  query : Whir.Query
  mem : Packet
  wit : Packet
  setup : Packet

def part (r : Row) : Role → Packet
  | .memory => r.mem
  | .witness => r.wit
  | .setup => r.setup

def scanRows (p : Initial) :
    List Whir.Query → Option Nat → Whir.Paths → Words → Option (List Row)
  | [], _, _, _ => some []
  | q :: qs, prev, ps, ws => do
    let i := q.tree
    let j := successor qs
    let m ← run fastTables false (leaf cfg.memory p.memory i j prev ps.memory) ws
    let w ← run fastTables false (leaf cfg.witness p.witness i j prev ps.witness) m.rest
    let z ← run fastTables false (leaf cfg.setup p.setup i j prev ps.setup) w.rest
    let rows ← scanRows p qs (some i) ⟨m.answer.saved,w.answer.saved,z.answer.saved⟩ z.rest
    return ⟨q,packet m.answer m.events,packet w.answer w.events,packet z.answer z.events⟩ :: rows

def tape (src : Words) : Option Words := do
  let g ← run fastTables false (Openings.frontPlan (src.take 271)) (src.drop 271)
  return g.rest.drop 152

def unpack (src : Words) (q : Request) : Option (List Row) := do
  let ws ← tape src
  scanRows (Visible.heads src) (Visible.projected q).schedule none {} ws

/-- Whole heap addresses include the width of the row, so levels cannot
alias. The constructor is untrusted. Each entry used is checked below. -/
abbrev Table := Std.HashMap Nat Digest

def value (t : Table) : Nodes := fun a => t[a]?.getD (fun _ => 0)
def mate (i l : Nat) := widthAt l + ((i >>> l) ^^^ 1)

private def seed (role : Role) (t : Table) (r : Row) : Table :=
  let p := part r role
  let base := t.insert (addressAt r.query.tree 0) (leafHash p.data)
  p.asks.foldl (fun s a =>
    s.insert (NC4.Sidecar.Setup.address a.key) (NC4.Sidecar.Stack.decode a.words)) base

private def grow (l : Nat) (t : Table) (r : Row) : Table :=
  let i := r.query.tree
  let a := addressAt i (l+1)
  if t.contains a then t else
    match t[2*a]?,t[2*a+1]? with
    | some left,some right => t.insert a (joinHash left right).get
    | _,_ => t

def build (rows : List Row) (role : Role) : Table :=
  (List.range 21).foldl (fun s l => rows.foldl (grow l) s) (rows.foldl (seed role) {})

def same (d e : Digest) : Bool := decide (List.ofFn d = List.ofFn e)

def askOK (ws : Words) (t : Table) (i : Nat) (a : Ask) : Bool :=
  let l := a.key.level
  decide (l < 21 ∧ a.key.depth = 21 ∧ a.key.capWords = ws ∧
    a.key.index = ((i >>> l) ^^^ 1) ∧
    a.hit.map List.ofFn = (sibling fastTables a.key).map List.ofFn ∧
    a.words = List.ofFn (value t (mate i l)))

/-- At a shared level the request may be made from another row of
the same subtree. A fully opened sibling needs no such request. -/
def covers (rows : List Row) (role : Role) (i l : Nat) : Bool :=
  rows.any fun r =>
    let k := r.query.tree >>> l
    decide (k = ((i >>> l) ^^^ 1)) ||
      (decide (k = i >>> l) && (part r role).asks.any fun a => decide (a.key.level = l))

def link (rows : List Row) (role : Role) (t : Table) (i l : Nat) : Bool :=
  let u := value t
  let a := addressAt i l
  let b := mate i l
  let c := addressAt i (l+1)
  t.contains a && t.contains b && t.contains c &&
    same (combine parent i l (u a) (u b)) (u c) &&
    covers rows role i l &&
    (if role = .setup ∧ 9 ≤ l then same (u b) (Anchors.heap .machine b) else true)

def verify (rows : List Row) (p : Initial) (role : Role) (t : Table) (r : Row) : Bool :=
  let i := r.query.tree
  let w := caps p role
  let pkg := part r role
  decide (i < 2^25 ∧ w.length = 128) &&
    same (leafHash pkg.data) (value t (addressAt i 0)) &&
    pkg.asks.all (askOK w t i) &&
    (List.range 21).all (link rows role t i) &&
    same (value t (addressAt i 21)) (nodes w (16+(i >>> 21))) &&
    (if role = .setup then
      same (value t (addressAt i 9)) (NC4.Sidecar.Setup.leaf (Anchors.raw .machine) (addressAt i 9))
    else true)

structure Report where
  rows : List Row
  memory : Table
  witness : Table
  setup : Table

def Report.table (z : Report) : Role → Table
  | .memory => z.memory
  | .witness => z.witness
  | .setup => z.setup

def evaluate (rows : List Row) : Report :=
  ⟨rows,build rows .memory,build rows .witness,build rows .setup⟩

def audit (p : Initial) (z : Report) : Bool :=
  [Role.memory,.witness,.setup].all fun role =>
    z.rows.all (verify z.rows p role (z.table role))

def check (src : Words) (q : Request) : Option Report := do
  let rows ← unpack src q
  let z := evaluate rows
  if audit (Visible.heads src) z then some z else none

variable {src : Words} {q : Request} {x : TerminalChecks.Result} {a : Openings.Segment}
  {c : Draws.Surround} {l b : VerifierReads.Entry} {rs : ByteArray}
  {p : Initial} {role : Role} {r : Row} {y : Opening} {z : Report}
  {rows : List Row} {i n : Nat} {t : Table}

structure Fits (p : Initial) (y : Opening) (r : Row) : Prop where
  query : r.query = y.query
  split : y.events = r.mem.events ++ (r.wit.events ++ r.setup.events)
  layout : ∀ k, (part r k).data = (field y.proof k).data ∧
    (part r k).asks = requests (part r k).events ∧
    Walk cache (leaf (columns k) (caps p k) y.query.tree y.next y.state.prev
      (saved y.state.paths k)) (part r k).events (field y.proof k)

theorem scan_exact {s : Starting} {qs : List Whir.Query} {u v : Pending}
    {xs : List Opening} (h : History cache p s qs u xs v) (tail : Words) :
    ∃ out, scanRows p qs u.prev u.paths (stream false (xs.flatMap Opening.events) ++ tail)
        = some out ∧ List.Forall₂ (Fits p) xs out := by
  induction h with
  | done => exact ⟨[],rfl,.nil⟩
  | @step q qs u v trip es xs w _ ih =>
    obtain ⟨e,f,g,split,wm,ww,wz⟩ := (interleaved w).split
    obtain ⟨rest,next,after⟩ := ih
    let r : Row := ⟨q,packet trip.mem e,packet trip.wit f,packet trip.setup g⟩
    refine ⟨r :: rest,?_,.cons ⟨rfl,split,?_⟩ after⟩
    · simp only [scanRows,List.flatMap_cons,split,stream_cat,List.append_assoc,
        Anchors.fast_eq,run_complete wm,run_complete ww,run_complete wz,
        Bind.bind,Option.bind,Whir.step,Triple.paths] at next ⊢
      rw [next]; rfl
    · intro k
      cases k
      · exact ⟨rfl,rfl,wm⟩
      · exact ⟨rfl,rfl,ww⟩
      · exact ⟨rfl,rfl,wz⟩

theorem tape_exact (h : Openings.Located src 271 a) :
    ∃ tail, tape src = some (stream false (a.xs.flatMap Opening.events) ++ tail) ∧
      src.drop (271+a.width+152) = stream false (a.xs.flatMap Opening.events) ++ tail := by
  obtain ⟨rem,split⟩ := h.split
  refine ⟨stream false a.later ++ rem,?_,?_⟩
  · rw [tape,Anchors.fast_eq,split,run_complete h.front]
    simp only [Bind.bind,Option.bind,h.evidence.trace,stream_cat,List.append_assoc,
      List.drop_left' (span h.evidence.input a.o).2]
    rfl
  · rw [← List.drop_drop,← List.drop_drop,split,Openings.Segment.width,List.drop_left,
      h.evidence.trace,stream_cat,List.append_assoc,List.drop_left' (span h.evidence.input a.o).2]

theorem unpack_exact (m : Visible.Matched x q a c l b rs) :
    ∃ out, unpack x.cert.report.tr.retained q = some out ∧
      List.Forall₂ (Fits a.batch.init) a.xs out := by
  have h := m.aligned.source.1
  obtain ⟨tail,tapeOk,_⟩ := tape_exact h
  obtain ⟨out,scan,align⟩ := scan_exact h.evidence.openings tail
  refine ⟨out,?_,align⟩
  rw [unpack,tapeOk,m.retained,← m.positions.schedule,h.evidence.openings.order.1]
  exact scan

def prior (r : Row) : Role → List Event
  | .memory => []
  | .witness => r.mem.events
  | .setup => r.mem.events ++ r.wit.events

def point (a : Openings.Segment) (left : List Opening) (r : Row) (k : Role) :=
  271 + a.width + 152 + (stream false (left.flatMap Opening.events)).length +
    (stream false (prior r k)).length

theorem Fits.words (h : Fits p y r) (k : Role) :
    (part r k).data.length = 2 * columns k ∧ (part r k).data.all canonical = true ∧
    ∃ es, (part r k).events = (part r k).data.map Event.explicit ++ es ∧
      Walk cache (Whir.path (caps p k) y.query.tree y.next y.state.prev
        (saved y.state.paths k) (part r k).data) es (field y.proof k) := by
  rw [(h.layout k).1]
  exact leaf_shape (h.layout k).2.2

theorem retained (loc : Openings.Located src 271 a) {left right : List Opening}
    (pos : a.xs = left ++ y :: right) (h : Fits a.batch.init y r) (k : Role) :
    ∃ more, src.drop (point a left r k) = stream false (part r k).events ++ more ∧
      run cache false (leaf (columns k) (caps a.batch.init k) y.query.tree y.next
        y.state.prev (saved y.state.paths k)) (src.drop (point a left r k)) =
        some ⟨field y.proof k,(part r k).events,more⟩ ∧
      (src.drop (point a left r k)).take (2*columns k) = (part r k).data := by
  obtain ⟨tail,found⟩ := loc.opening pos
  have cut := (NC4.Sidecar.run_sound found).2
  rw [← NC4.Sidecar.stream_eq] at cut
  dsimp only at cut
  have offset : ∃ more, src.drop (point a left r k) = stream false (part r k).events ++ more := by
    rw [point,← List.drop_drop,cut,h.split,stream_cat,stream_cat]
    cases k
    · exact ⟨_,by rw [List.append_assoc]; rfl⟩
    · simp only [prior,part,List.append_assoc,List.drop_left]
      exact ⟨_,rfl⟩
    · simp only [prior,part,stream_cat,List.length_append,List.append_assoc,
        ← List.drop_drop,List.drop_left]
      exact ⟨_,rfl⟩
  obtain ⟨more,eq⟩ := offset
  refine ⟨more,eq,?_,?_⟩
  · rw [eq]; exact run_complete (h.layout k).2.2 false _
  · obtain ⟨len,_,es,split,_⟩ := h.words k
    rw [eq,split,stream_cat,Counted.explicit_stream,List.append_assoc,List.take_left' len]

theorem requested {es : List Event} {d : Ask} :
    d ∈ requests es ↔ ∃ left u v right,
      es = left ++ .cached u v :: right ∧ d = supply u v right := by
  constructor
  · induction es with
    | nil => simp [requests]
    | cons e es ih =>
      intro mem
      by_cases tail : d ∈ requests es
      · obtain ⟨ls,u,v,rs,rfl,eq⟩ := ih tail
        exact ⟨e::ls,u,v,rs,rfl,eq⟩
      cases e with
      | cached u v =>
        rw [requests,List.mem_cons] at mem
        exact ⟨[],u,v,es,rfl,mem.resolve_right tail⟩
      | explicit => exact (tail mem).elim
      | inferred => exact (tail mem).elim
  · rintro ⟨left,u,v,right,rfl,rfl⟩
    induction left with
    | nil => exact List.mem_cons_self
    | cons e _ ih =>
      cases e with
      | cached => exact List.mem_cons_of_mem _ ih
      | explicit => exact ih
      | inferred => exact ih

private theorem same_iff {d e : Digest} : same d e = true ↔ d = e :=
  ⟨fun h => List.ofFn_injective (of_decide_eq_true h),fun h => decide_eq_true (congrArg _ h)⟩

theorem checked_ask {w : Words} {d : Ask} (len : w.length = 128)
    (h : askOK w t i d = true) :
    d.key.level < 21 ∧ d.key = queryAt (nodes w) i d.key.level ∧
    d.hit = sibling cache d.key ∧ d.words = List.ofFn (value t (mate i d.key.level)) := by
  unfold askOK at h
  obtain ⟨hi,dep,capEq,idx,hit,eq⟩ := of_decide_eq_true h
  rw [Anchors.fast_eq] at hit
  refine ⟨hi,?_,Option.map_injective List.ofFn_injective hit,eq⟩
  rw [queryAt,cap_exact len]
  have eta : d.key = ⟨d.key.capWords,d.key.depth,d.key.level,d.key.index⟩ := rfl
  exact eta.trans (by rw [capEq,dep,idx])

def Source (rows : List Row) (k : Role) (t : Table) (i l : Nat) : Prop :=
  ∃ s ∈ rows, (s.query.tree >>> l = ((i >>> l) ^^^ 1) ∧
    value t (mate i l) = value t (addressAt s.query.tree l)) ∨
    (s.query.tree >>> l = i >>> l ∧ ∃ d ∈ (part s k).asks,
      d.key.level = l ∧ d.words = List.ofFn (value t (mate i l)))

structure PathProof (rows : List Row) (p : Initial) (k : Role) (t : Table) (r : Row) : Prop where
  inside : r.query.tree < 2^25
  size : (caps p k).length = 128
  start : leafHash (part r k).data = value t (addressAt r.query.tree 0)
  asks : ∀ d ∈ (part r k).asks, d.key.level < 21 ∧
    d.key = queryAt (nodes (caps p k)) r.query.tree d.key.level ∧
    d.hit = sibling cache d.key ∧ d.words = List.ofFn (value t (mate r.query.tree d.key.level))
  present : ∀ l < 21, t.contains (addressAt r.query.tree l) = true ∧
    t.contains (mate r.query.tree l) = true ∧ t.contains (addressAt r.query.tree (l+1)) = true
  step : ∀ l < 21, combine parent r.query.tree l (value t (addressAt r.query.tree l))
      (value t (mate r.query.tree l)) = value t (addressAt r.query.tree (l+1))
  backed : ∀ l < 21, Source rows k t r.query.tree l
  upper : k = .setup → ∀ l, 9 ≤ l → l < 21 →
    value t (mate r.query.tree l) = Anchors.heap .machine (mate r.query.tree l)
  top : value t (addressAt r.query.tree 21) =
    nodes (caps p k) (16+(r.query.tree >>> 21))
  anchor : k = .setup → value t (addressAt r.query.tree 9) =
    NC4.Sidecar.Setup.leaf (Anchors.raw .machine) (addressAt r.query.tree 9)

theorem audit_sound (h : audit p z = true) (k : Role) {s : Row} (mem : s ∈ z.rows) :
    PathProof z.rows p k (z.table k) s := by
  have all := List.all_eq_true.mp h k (by cases k <;> simp)
  have row := List.all_eq_true.mp all s mem
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,same_iff,List.all_eq_true] at row
  obtain ⟨⟨⟨⟨⟨⟨inside,len⟩,start⟩,asks⟩,links⟩,top⟩,base⟩ := row
  simp only [link,List.mem_range,Bool.and_eq_true,same_iff] at links
  refine ⟨inside,len,start,fun d hd => checked_ask len (asks d hd),
    fun j hj => ⟨(links j hj).1.1.1.1.1,(links j hj).1.1.1.1.2,(links j hj).1.1.1.2⟩,
    fun j hj => (links j hj).1.1.2,?_,?_,top,?_⟩
  · intro j hj
    obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp (links j hj).1.2
    refine ⟨u,hu,?_⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hit
    rcases hit with eq | ⟨eq,d,hd,lv⟩
    · exact .inl ⟨eq,by rw [mate,addressAt,eq]⟩
    · have valid := List.all_eq_true.mp all u hu
      simp only [verify,Bool.and_eq_true,List.all_eq_true] at valid
      have same := (checked_ask len (valid.1.1.1.2 d hd)).2.2.2
      rw [lv,mate,eq] at same
      exact .inr ⟨eq,d,hd,lv,same⟩
  · intro eq j lo hi
    have anchor := (links j hi).2
    rw [ite_eq_left (And.intro eq lo)] at anchor
    exact same_iff.mp anchor
  · intro eq
    rw [ite_eq_left eq] at base
    exact same_iff.mp base

variable {k : Role}

theorem PathProof.direction (h : PathProof rows p k t r) (l : Nat) (hi : l < 21) :
    let i := r.query.tree
    let a := addressAt i l
    let b := mate i l
    let up := addressAt i (l+1)
    let u := value t
    if (i >>> l) &&& 1 = 1 then
      b = 2*up ∧ a = 2*up+1 ∧ parent (u b) (u a) = u up
    else a = 2*up ∧ b = 2*up+1 ∧ parent (u a) (u b) = u up := by
  have sides := NC4.Sidecar.Path.parent_order (value t) r.query.tree l hi
  have result := h.step l hi
  dsimp only at sides ⊢
  rw [combine] at result
  split
  · next yes =>
    rw [ite_eq_left yes] at result sides
    exact ⟨sides.1,sides.2,result⟩
  · next no =>
    rw [ite_eq_right no] at result sides
    exact ⟨sides.1,sides.2,result⟩

theorem PathProof.cap_slot (h : PathProof rows p k t r) :
    let i := r.query.tree
    i >>> 21 < 16 ∧ ∀ j : Fin 8, (i >>> 21)*8+j.val < 128 ∧
      (caps p k)[(i >>> 21)*8+j.val]? = some (value t (addressAt i 21) j) := by
  intro i
  have bound : i >>> 21 < 16 := node_bounds h.inside (show 21 ≤ 21 by decide)
  refine ⟨bound,fun j => ⟨by omega,?_⟩⟩
  have eq := NC4.Sidecar.Path.flat_index (nodes (caps p k)) 16 _ bound j
  change (cap (nodes (caps p k)))[(i >>> 21)*8+j.val]? = _ at eq
  rw [cap_exact h.size] at eq
  rw [eq]
  exact congrArg (fun d : Digest => some (d j)) h.top.symm

theorem PathProof.pinned (h : PathProof rows p .setup t r) (n : Nat) (hn : n ≤ 12) :
    value t (addressAt r.query.tree (9+n)) =
      Anchors.heap .machine (addressAt r.query.tree (9+n)) := by
  induction n with
  | zero =>
    have bound : r.query.tree >>> 9 < WIDTH := node_bounds h.inside (show 9 ≤ 21 by decide)
    have eq : addressAt r.query.tree 9 = WIDTH + (r.query.tree >>> 9) := rfl
    exact (h.anchor rfl).trans ((Anchors.complete .machine).base _
      (by rw [eq]; omega) (by rw [eq]; omega)).symm
  | succ n ih =>
    have hi : 9+n < 21 := by omega
    rw [← Nat.add_assoc,← h.step _ hi,ih (by omega),h.upper rfl _ (by omega) hi]
    exact NC4.Sidecar.Path.combine_matches (Anchors.complete .machine) h.inside (by omega) hi

theorem PathProof.anchor_byte (h : PathProof rows p .setup t r) (j : Fin 8) (b : Fin 4) :
    ∃ idx : Fin WIDTH, idx.val = r.query.tree >>> 9 ∧
      (value t (addressAt r.query.tree 9) j).extractLsb' (8*b.val) 8 =
        Anchors.raw .machine (Anchors.position idx j b) := by
  let idx : Fin WIDTH := ⟨_,node_bounds h.inside (show 9 ≤ 21 by decide)⟩
  refine ⟨idx,rfl,?_⟩
  exact (congrArg (fun d : Digest => (d j).extractLsb' (8*b.val) 8)
    (h.pinned 0 (by decide))).trans (Anchors.byte_at .machine idx j b)

/-- Resolve an actual request in the verifier walk, including the exact
retained words after a miss. A hit occupies no retained words. -/
theorem PathProof.consumed (h : PathProof rows p k t r) (f : Fits p y r)
    {d : Ask} (hd : d ∈ (part r k).asks) :
    let i := r.query.tree
    let l := d.key.level
    let u := queryAt (nodes (caps p k)) i l
    ∃ left right, (part r k).events = left ++ .cached u (sibling cache u) :: right ∧
      d.key = u ∧ d.words = List.ofFn (value t (mate i l)) ∧
      ((sibling cache u = none ∧ stream false (right.take 8) = d.words ∧
        stream false (part r k).events =
          stream false left ++ (d.words ++ stream false (right.drop 8))) ∨
       (sibling cache u = some (value t (mate i l)) ∧
        stream false (part r k).events = stream false left ++ stream false right)) := by
  obtain ⟨_,key,hit,data⟩ := h.asks d hd
  rw [(f.layout k).2.1] at hd
  obtain ⟨left,u,v,right,es,rfl⟩ := requested.mp hd
  change v = sibling cache u at hit
  change u = queryAt (nodes (caps p k)) r.query.tree u.level at key
  intro i l actual
  have eq : u = actual := key
  refine ⟨left,right,by rw [← eq,es,← hit],eq,data,?_⟩
  rw [← eq,← hit,es,stream_cat]
  cases v with
  | none =>
    left
    refine ⟨rfl,rfl,?_⟩
    have cat := stream_cat false (right.take 8) (right.drop 8)
    rw [List.take_append_drop] at cat
    exact congrArg (stream false left ++ ·) cat
  | some digest =>
    right
    exact ⟨congrArg some (List.ofFn_injective data),rfl⟩

/-- Evidence at the receipt boundary. Check only certifies this first
Unified segment. The remaining words are left to the rest of replay. -/
structure Complete (x : TerminalChecks.Result) (q : Request) (a : Openings.Segment)
    (rs : ByteArray) (z : Report) : Prop where
  current : ∃ c l b, Visible.Matched x q a c l b rs
  rows : List.Forall₂ (Fits a.batch.init) a.xs z.rows
  proofs : ∀ k, ∀ r ∈ z.rows, PathProof z.rows a.batch.init k (z.table k) r

variable {wire : Buf} {files : ReleaseStream.Files} {ss starts suffix : ByteArray}
  {release : Bool} {recorder : CursorEvidence.Recording}

theorem accepted
    (v : CursorEvidence.validate release wire files rs ss starts suffix = some recorder)
    (vis : VisibleRecording.check recorder rs ss suffix = some q)
    (ok : check recorder.terminal.cert.report.tr.retained q = some z) :
    let tr := recorder.terminal.cert.report.tr
    wire = NC4.Wire.frame tr.retained ∧
    NC4.Sparse.ManyPilot.decode (wire.drop 4) = some tr.retained ∧
    z.rows.length = 201 ∧ ∃ a, Complete recorder.terminal q a rs z := by
  have term := (CursorEvidence.accepted v).1
  have file := (TranscriptCertificate.return_and_actions (TerminalChecks.accepted term).1).1
  have nc := (ReleaseStream.verified file).source.1
  obtain ⟨a,c,l,b,m⟩ := Visible.accepted term (VisibleRecording.parts v vis).2.2
  obtain ⟨out,found,rel⟩ := unpack_exact m
  simp only [check,found,Option.bind_eq_bind,Option.bind_some,m.retained] at ok
  split at ok
  · next h =>
    cases Option.some.inj ok
    exact ⟨(NC4.Wire.verify_iff.mp nc).1,(NC4.Sparse.ManyPilot.retained nc).1,
      rel.length_eq.symm.trans (measured m.aligned.source.1.evidence).1,
      a,⟨c,l,b,m⟩,rel,fun k _ hr => audit_sound h k hr⟩
  contradiction

private theorem at_row {left right : List Opening}
    (h : List.Forall₂ (Fits p) (left ++ y :: right) rows) :
    ∃ r, rows[left.length]? = some r ∧ Fits p y r := by
  induction left generalizing rows with
  | nil =>
    cases h with
    | cons f => exact ⟨_,rfl,f⟩
  | cons e es ih =>
    cases h with
    | cons _ tail => exact ih tail

private theorem original {xs : List Opening} (h : List.Forall₂ (Fits p) xs rows)
    (mem : r ∈ rows) : ∃ y ∈ xs, Fits p y r := by
  induction h with
  | nil => contradiction
  | cons f _ ih =>
    rcases List.mem_cons.mp mem with rfl | hr
    · exact ⟨_,List.mem_cons_self,f⟩
    obtain ⟨y,hy,g⟩ := ih hr
    exact ⟨y,List.mem_cons_of_mem _ hy,g⟩

theorem Complete.position (h : Complete x q a rs z) (idx : Fin 201) :
    ∃ left y right r, a.xs = left ++ y :: right ∧ z.rows[left.length]? = some r ∧
      Fits a.batch.init y r ∧ r.query.q = idx.val ∧
      r.query.raw = (Visible.projected q).index idx.val ∧
      r.query.tree = treeIndex r.query.raw ∧ recover r.query.tree = r.query.raw ∧
      ∀ k, PathProof z.rows a.batch.init k (z.table k) r ∧
        (x.cert.report.tr.retained.drop (point a left r k)).take (2*columns k) =
          (field y.proof k).data := by
  obtain ⟨_,_,_,m⟩ := h.current
  obtain ⟨left,y,right,pos,qid,raw,tree,inv,_⟩ := m.positions.actual idx
  obtain ⟨r,atR,f⟩ := at_row (pos ▸ h.rows : List.Forall₂ _ (left ++ y :: right) _)
  refine ⟨left,y,right,r,pos,atR,f,by rw [f.query,qid],?_,?_,?_,fun k => ?_⟩
  · rw [f.query,raw]
  · rw [f.query,raw,tree]
  · rw [f.query,inv,raw]
  · obtain ⟨_,_,_,cut⟩ := retained m.aligned.source.1 pos f k
    exact ⟨h.proofs k _ (List.mem_of_getElem? atR),cut.trans (f.layout k).1⟩

def columnBase : Role → Nat
  | .memory => 0
  | .witness => 38
  | .setup => 96

theorem Fits.column (h : Fits p y r) (k : Role) (j : Fin (columns k)) (side : Fin 2) :
    let atLeaf := 2*j.val+side.val
    let atTriple := 2*(columnBase k+j.val)+side.val
    ∃ w, (part r k).data[atLeaf]? = some w ∧ w.toNat < prime ∧
      y.proof.words[atTriple]? = some w := by
  intro idx pos
  obtain ⟨size,ok,_⟩ := h.words k
  have inside : idx < (part r k).data.length := by unfold idx; omega
  have mem := List.getElem_mem inside
  have canonicalWord := List.all_eq_true.mp ok _ mem
  refine ⟨_,List.getElem?_eq_getElem inside,of_decide_eq_true canonicalWord,?_⟩
  rw [← List.getElem?_eq_getElem inside,(h.layout k).1]
  have m : y.proof.mem.data.length = 76 := by
    have eq := (h.words .memory).1
    rw [(h.layout .memory).1] at eq
    exact eq
  have w : y.proof.wit.data.length = 116 := by
    have eq := (h.words .witness).1
    rw [(h.layout .witness).1] at eq
    exact eq
  rw [Triple.words]
  cases k with
  | memory =>
    rw [(h.words .memory).1] at inside
    change 2*j.val+side.val < 76 at inside
    change (y.proof.mem.data ++ y.proof.wit.data ++ y.proof.setup.data)[2*(0+j.val)+side.val]? = _
    rw [Nat.zero_add,List.getElem?_append_left (by rw [List.length_append,m]; omega),
      List.getElem?_append_left (by omega)]
    rfl
  | witness =>
    rw [(h.words .witness).1] at inside
    change 2*j.val+side.val < 116 at inside
    change (y.proof.mem.data ++ y.proof.wit.data ++ y.proof.setup.data)[2*(38+j.val)+side.val]? = _
    rw [List.getElem?_append_left (by rw [List.length_append,m,w]; omega),
      List.getElem?_append_right (by omega),m,
      show 2*(38+j.val)+side.val-76 = idx by unfold idx; omega]
    rfl
  | setup =>
    change (y.proof.mem.data ++ y.proof.wit.data ++ y.proof.setup.data)[2*(96+j.val)+side.val]? = _
    rw [List.getElem?_append_right (by rw [List.length_append,m,w]; omega),
      List.length_append,m,w,show 2*(96+j.val)+side.val-(76+116) = idx by unfold idx; omega]
    rfl

theorem Complete.source (h : Complete x q a rs z) {r : Row} (hr : r ∈ z.rows)
    (k : Role) (l : Nat) (hi : l < 21) :
    let i := r.query.tree
    let other := value (z.table k) (mate i l)
    ∃ y ∈ a.xs, ∃ s ∈ z.rows, Fits a.batch.init y s ∧
      ((y.query.tree >>> l = ((i >>> l) ^^^ 1) ∧
        other = value (z.table k) (addressAt y.query.tree l)) ∨
      (y.query.tree >>> l = i >>> l ∧
        ∃ d ∈ (part s k).asks, d.key.level = l ∧
          d.key = queryAt (nodes (caps a.batch.init k)) i l ∧
          d.words = List.ofFn other)) := by
  intro i other
  obtain ⟨s,hs,either⟩ := (h.proofs k _ hr).backed l hi
  obtain ⟨y,hy,f⟩ := original h.rows hs
  refine ⟨y,hy,s,hs,f,?_⟩
  rw [← f.query]
  rcases either with yes | ⟨eq,d,hd,level,data⟩
  · exact .inl yes
  · have key := ((h.proofs k _ hs).asks d hd).2.1
    rw [level,queryAt,eq] at key
    exact .inr ⟨eq,d,hd,level,key,data⟩

def capStart : Role → Nat
  | .memory => 401
  | .witness => 529
  | .setup => 273

theorem Complete.cap_word (h : Complete x q a rs z) (hr : r ∈ z.rows)
    (k : Role) (j : Fin 8) :
    let slot := (r.query.tree >>> 21)*8+j.val
    let d := value (z.table k) (addressAt r.query.tree 21)
    slot < 128 ∧
    x.cert.report.tr.retained[capStart k + slot]? = some (d j) ∧
    x.cert.report.a.stream[capStart k + slot]? = some (d j) := by
  intro slot d
  obtain ⟨_,_,_,m⟩ := h.current
  obtain ⟨lim,eq⟩ := (h.proofs k _ hr).cap_slot.2 j
  have atWord (ws : Words) (hdr : Visible.heads ws = a.batch.init) :
      ws[capStart k + slot]? = some (d j) := by
    have seg : caps a.batch.init k = (ws.drop (capStart k)).take 128 := by
      rw [← hdr]; cases k <;> rfl
    rw [seg,List.getElem?_take,ite_eq_left lim,List.getElem?_drop] at eq
    exact eq
  exact ⟨lim,atWord _ m.retained,atWord _ m.expanded⟩

theorem PathProof.setup_ask (h : PathProof rows p .setup t r)
    (fixed : p.setup = cap (Anchors.heap .machine))
    {d : Ask} (hd : d ∈ r.setup.asks) :
    let l := d.key.level
    let i := r.query.tree
    if l < 9 then d.hit = none
    else d.hit = some (Anchors.heap .machine (mate i l)) := by
  intro l i
  obtain ⟨hi,key,hit,_⟩ := h.asks d hd
  have eq : d.key = queryAt (Anchors.heap .machine) i l := by
    refine key.trans ?_
    have len := h.size
    rw [queryAt,cap_exact len]
    change NC4.Sidecar.Setup.Query.mk p.setup 21 d.key.level ((r.query.tree >>> d.key.level) ^^^ 1) = _
    rw [fixed]; rfl
  rw [hit,eq]
  split
  · next low => exact NC4.Sidecar.Path.ordinary _ _ _ low
  · next high =>
    have chosen : NC4.Sidecar.Path.Chosen cache (Anchors.heap .machine) := by
      left
      rw [Anchors.heap,Anchors.fast_eq]
    exact NC4.Sidecar.Path.cached chosen h.inside (Nat.le_of_not_lt high) hi

/-- When an address was actually requested and missed the cache,
the eight sibling words can be cut at a retained offset. This offset
belongs to the supplying row, which need not be the row using it. -/
theorem sibling_slice {left right : List Opening}
    (loc : Openings.Located src 271 a) (pos : a.xs = left ++ y :: right)
    (fit : Fits a.batch.init y r) (h : PathProof rows a.batch.init k t r)
    {d : Ask} (hd : d ∈ (part r k).asks) (miss : d.hit = none) :
    ∃ pre post, (part r k).events = pre ++ .cached d.key none :: post ∧
      (src.drop (point a left r k + (stream false pre).length)).take 8 =
        List.ofFn (value t (mate r.query.tree d.key.level)) := by
  obtain ⟨more,cut,_⟩ := retained loc pos fit k
  obtain ⟨pre,post,ev,key,data,choice⟩ := h.consumed fit hd
  have no := (h.asks d hd).2.2.1.symm.trans miss
  rw [← key,no] at ev choice
  refine ⟨pre,post,ev,?_⟩
  rcases choice with ⟨_,_,actual⟩ | ⟨bad,_⟩
  · rw [← List.drop_drop,cut,actual,List.append_assoc,List.drop_left,List.append_assoc,
      data,List.take_left' (show (List.ofFn (value t (mate r.query.tree d.key.level))).length = 8
        from List.length_ofFn)]
  · contradiction

/-- A receipt supplies every occurrence in its original multiplicity,
even if multiple slots address one and the same leaf. -/
theorem Complete.order (h : Complete x q a rs z) :
    z.rows.map Row.query = (Visible.projected q).schedule ∧
      ((z.rows.map Row.query).map Whir.Query.q).Perm (List.range 201) := by
  have same {xs : List Opening} {ys : List Row}
      (rel : List.Forall₂ (Fits a.batch.init) xs ys) :
      ys.map Row.query = xs.map Opening.query := by
    induction rel with
    | nil => rfl
    | cons f _ ih => rw [List.map_cons,List.map_cons,f.query,ih]
  obtain ⟨_,_,_,m⟩ := h.current
  rw [same h.rows]
  exact ⟨m.positions.schedule,m.positions.perm⟩

def fullPoint (a : Openings.Segment) (left : List Opening) (r : Row) (k : Role) :=
  271 + (stream true a.leading).length + 158 +
    (stream true (left.flatMap Opening.events)).length + (stream true (prior r k)).length

/-- The very same leaf and verifier events on the full LE32 input. A
cache hit contributes eight words here, unlike the retained cursor. -/
theorem expanded (v : TerminalChecks.validate release wire files rs ss = some x)
    (h : Complete x q a rs z) {left right : List Opening}
    (pos : a.xs = left ++ y :: right) (fit : Fits a.batch.init y r) (k : Role) :
    ∃ more, x.cert.report.a.stream.drop (fullPoint a left r k) =
        stream true (part r k).events ++ more ∧
      run cache true (leaf (columns k) (caps a.batch.init k) y.query.tree y.next
        y.state.prev (saved y.state.paths k))
        (x.cert.report.a.stream.drop (fullPoint a left r k)) =
        some ⟨field y.proof k,(part r k).events,more⟩ ∧
      (x.cert.report.a.stream.drop (fullPoint a left r k)).take (2*columns k) =
        (part r k).data := by
  obtain ⟨_,_,_,m⟩ := h.current
  obtain ⟨loc,_,_,sl,u,b,m0,n,j,rp,ev,_⟩ := m.aligned.source
  have file := (TranscriptCertificate.return_and_actions (TerminalChecks.accepted v).1).1
  have cut : ∃ rest, x.cert.report.a.stream.drop 271 =
      stream true a.leading ++ (stream true a.events ++ rest) := by
    rw [(ReleaseStream.verified file).full]
    change ∃ rest, (x.cert.report.tr.source true).drop 271 = _
    rw [rp.calls.source rp.events,Counted.words_cons,ev]
    simp only [stream_cat,List.append_assoc,List.drop_left' rp.calls.matched.headlen]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq⟩ := cut
  rw [loc.evidence.trace,pos,List.flatMap_append,List.flatMap_cons,stream_cat,stream_cat,
    stream_cat,fit.split,stream_cat,stream_cat] at eq
  have slice : ∃ more, x.cert.report.a.stream.drop (fullPoint a left r k) =
      stream true (part r k).events ++ more := by
    rw [fullPoint,← List.drop_drop,← List.drop_drop,← List.drop_drop,← List.drop_drop,
      eq,List.drop_left]
    simp only [List.append_assoc,List.drop_left' (span loc.evidence.input a.o).1,List.drop_left]
    cases k with
    | memory => exact ⟨_,rfl⟩
    | witness =>
      simp only [prior,part,List.drop_left]
      exact ⟨_,rfl⟩
    | setup =>
      simp only [prior,part,stream_cat,List.length_append,← List.drop_drop,List.drop_left]
      exact ⟨_,rfl⟩
  obtain ⟨more,atPos⟩ := slice
  refine ⟨more,atPos,?_,?_⟩
  · rw [atPos]; exact run_complete (fit.layout k).2.2 true _
  · obtain ⟨len,_,es,split,_⟩ := fit.words k
    rw [atPos,split,stream_cat,Counted.explicit_stream,List.append_assoc,List.take_left' len]

/-- End-to-end provenance of each of the 21 siblings. A deferred
branch may be authenticated by another occurrence. A fresh request
either selects a pinned heap by the verifier's cap rule, or occupies a
concrete eight-word slice of the decoded retained stream. -/
theorem Complete.sibling_origin (h : Complete x q a rs z) (hr : r ∈ z.rows)
    (k : Role) (l : Nat) (hl : l < 21) :
    let i := r.query.tree
    let other := value (z.table k) (mate i l)
    let u := queryAt (nodes (caps a.batch.init k)) i l
    (∃ s ∈ z.rows, s.query.tree >>> l = ((i >>> l) ^^^ 1) ∧
      other = value (z.table k) (addressAt s.query.tree l)) ∨
    (sibling cache u = some other ∧ 9 ≤ l ∧
      ((caps a.batch.init k = cap cache.unified ∧ cache.unified (mate i l) = other) ∨
       (caps a.batch.init k ≠ cap cache.unified ∧ caps a.batch.init k = cap cache.blake ∧
         cache.blake (mate i l) = other))) ∨
    (sibling cache u = none ∧
      ∃ left y right s pre post, a.xs = left ++ y :: right ∧ s ∈ z.rows ∧
        Fits a.batch.init y s ∧ (part s k).events = pre ++ .cached u none :: post ∧
        (x.cert.report.tr.retained.drop
          (point a left s k + (stream false pre).length)).take 8 = List.ofFn other) := by
  intro i other u
  obtain ⟨y,hy,s,hs,fit,src⟩ := h.source hr k l hl
  rcases src with ⟨side,eq⟩ | ⟨side,d,hd,lev,key,data⟩
  · rw [← fit.query] at side eq
    exact .inl ⟨s,hs,side,eq⟩
  right
  have path := h.proofs k s hs
  have sameKey : d.key = u := key
  have hit := (path.asks d hd).2.2.1
  rw [sameKey] at hit
  cases ans : sibling cache u with
  | some digest =>
    have given : d.words = List.ofFn digest := by
      have mem := hd
      rw [(fit.layout k).2.1] at mem
      obtain ⟨pre,req,v,post,_,eq⟩ := requested.mp mem
      have reply : d.hit = some digest := hit.trans ans
      rw [eq] at reply ⊢
      change v = some digest at reply
      rw [reply]; rfl
    have e : digest = other := List.ofFn_injective (given.symm.trans data)
    subst digest
    have info := (NC4.Sidecar.Setup.hit_iff ..).mp ans
    left
    refine ⟨rfl,info.1.2.1,?_⟩
    have hdr : u.capWords = caps a.batch.init k := cap_exact path.size
    have alternatives := info.2
    rw [hdr] at alternatives
    exact alternatives
  | none =>
    obtain ⟨left,right,pos⟩ := List.mem_iff_append.mp hy
    obtain ⟨_,_,_,m⟩ := h.current
    obtain ⟨pre,post,split,words⟩ :=
      sibling_slice m.aligned.source.1 pos fit path hd (hit.trans ans)
    rw [sameKey] at split
    rw [← fit.query] at side
    rw [lev,mate,side] at words
    exact .inr ⟨rfl,left,y,right,s,pre,post,pos,hs,fit,split,words⟩

/- Compare with independently selected oracle data only at the touched
subtrees. In the setup case stop at the checked level-nine digest, before
the first pinned compression. No full lower tree is extracted from a path. -/
open Openings (Oracles node)
attribute [local irreducible] Openings.node

def tree (C : Oracles) : Role → Nat → Words
  | .memory => C.memory
  | .witness => C.witness
  | .setup => C.setup

def stop : Role → Nat
  | .setup => 9
  | _ => 21

def target (p : Initial) (k : Role) (i : Nat) :=
  if k = .setup then NC4.Sidecar.Setup.leaf (Anchors.raw .machine) (addressAt i 9)
  else nodes (caps p k) (16+(i >>> 21))

def Realizes (p : Initial) (z : Report) (C : Oracles) : Prop :=
  ∀ r ∈ z.rows, ∀ k, target p k r.query.tree =
    node (tree C k) (stop k) (r.query.tree >>> stop k)

theorem realized (m : Visible.Matched x q a c l b rs) (h : Complete x q a rs z)
    {C : Oracles} (ref : Visible.Reference x.cert.report.a.stream C) :
    Realizes a.batch.init z C := by
  intro r hr k
  have idx := (h.proofs k _ hr).inside
  have high : r.query.tree >>> 21 < 16 := node_bounds idx (show 21 ≤ 21 by decide)
  cases k with
  | memory =>
    rw [← m.expanded]
    exact ref.memory _ high
  | witness =>
    rw [← m.expanded]
    exact ref.witness _ high
  | setup => exact ref.setup _ (node_bounds idx (show 9 ≤ 21 by decide))

/-- A distinct full leaf input or a distinct ordered pair at an actual
level of this completed path with equal full parent. -/
def Clash (z : Report) (C : Oracles) (r : Row) (k : Role) : Prop :=
  let i := r.query.tree
  let F := tree C k
  let u := value (z.table k)
  let w := (part r k).data
  (w ≠ F i ∧ leafHash w = leafHash (F i)) ∨
    ∃ l < stop k, Openings.Conflict F i ⟨l,u (addressAt i l),u (mate i l)⟩

def Residual (a : Openings.Segment) (z : Report) (C : Oracles) : Prop :=
  ∃ left y right r k, a.xs = left ++ y :: right ∧ z.rows[left.length]? = some r ∧
    Fits a.batch.init y r ∧ Clash z C r k

private theorem reference_step (F : Nat → Words) (i l : Nat) :
    combine parent i l (node F l (i >>> l)) (node F l ((i >>> l) ^^^ 1)) =
      node F (l+1) (i >>> (l+1)) := by
  rw [node,combine,Nat.shiftRight_succ,(NC4.Sidecar.Path.sibling_side _).2]
  generalize i >>> l = j
  rw [show j &&& 1 = j % 2 from Nat.and_two_pow_sub_one_eq_mod j 1]
  split <;> congr 2 <;> omega

theorem leaf_or_clash {C : Oracles} (h : PathProof z.rows p k (z.table k) r)
    (root : target p k r.query.tree = node (tree C k) (stop k) (r.query.tree >>> stop k)) :
    (part r k).data = tree C k r.query.tree ∨ Clash z C r k := by
  let i := r.query.tree
  let F := tree C k
  let u := value (z.table k)
  by_cases bad : Clash z C r k
  · exact .inr bad
  have recover (n : Nat) (lim : n ≤ stop k)
      (top : u (addressAt i n) = node F n (i >>> n)) :
      u (addressAt i 0) = leafHash (F i) := by
    induction n with
    | zero => simpa only [node,Nat.shiftRight_zero] using top
    | succ n ih =>
      have depth : stop k ≤ 21 := by cases k <;> decide
      apply ih (by omega)
      by_contra neq
      apply bad
      refine .inr ⟨n,lim,Or.inl neq,?_⟩
      exact (h.step n (by omega)).trans (top.trans (reference_step F i n).symm)
  have top : u (addressAt i (stop k)) = target p k i := by
    cases k with
    | memory => exact h.top
    | witness => exact h.top
    | setup => exact h.anchor rfl
  exact .inl (Classical.byContradiction fun diff =>
    bad (.inl ⟨diff,h.start.trans (recover _ (Nat.le_refl _) (top.trans root))⟩))

private theorem different {a b c d : Digest} (diff : a ≠ c ∨ b ≠ d)
    (eq : parent a b = parent c d) :
    ∃ v w : Words, v ≠ w ∧ leafHash v = leafHash w := by
  refine ⟨List.ofFn a ++ List.ofFn b,List.ofFn c ++ List.ofFn d,?_,?_⟩
  · intro same
    obtain ⟨left,right⟩ := List.append_inj same (by simp)
    exact diff.elim (fun ne => ne (List.ofFn_injective left))
      (fun ne => ne (List.ofFn_injective right))
  · rw [parent,parent] at eq
    exact eq

theorem Residual.full {C : Oracles} (bad : Residual a z C) :
    ∃ v w : Words, v ≠ w ∧ leafHash v = leafHash w := by
  obtain ⟨_,_,_,_,_,_,_,_,clash⟩ := bad
  rcases clash with h | ⟨_,_,diff,eq⟩
  · exact ⟨_,_,h⟩
  unfold combine at eq
  split at eq
  · exact different diff.symm eq
  · exact different diff eq

theorem Complete.bind (h : Complete x q a rs z) {C : Oracles}
    (ref : Realizes a.batch.init z C) :
    (∀ y ∈ a.xs, y.proof.words = C.leaf y.query.raw) ∨ Residual a z C := by
  by_cases bad : Residual a z C
  · exact .inr bad
  left
  intro y hy
  obtain ⟨left,right,pos⟩ := List.mem_iff_append.mp hy
  obtain ⟨r,atR,f⟩ := at_row (pos ▸ h.rows : List.Forall₂ _ (left ++ y :: right) _)
  have mem := List.mem_of_getElem? atR
  have eq (k : Role) : (field y.proof k).data = tree C k y.query.tree := by
    rw [← (f.layout k).1,← f.query]
    exact (leaf_or_clash (h.proofs k _ mem) (ref r mem k)).resolve_right
      (fun conflict => bad ⟨left,y,right,r,k,pos,atR,f,conflict⟩)
  obtain ⟨_,_,_,m⟩ := h.current
  have index := (m.positions.each y hy).2.2
  rw [Triple.words,Oracles.leaf,← index]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (eq .memory) (eq .witness)) (eq .setup)

open Syscoin.BabyBear6.E39610A6 Polynomial
open WorkStops.CPU
open Blocks.WorkView (Seen)
open Blocks.Concrete.Composition (VectorTable)

/-- Use a checked path per occurrence. Unobserved level-nine setup
subtrees and untouched cap slots are not realization premises here.
The selection, prefix, journal and algebraic hypotheses are unchanged. -/
theorem firstShift {J K ι : Type} [DecidableEq J] {n : Nat}
    {s : Scenario J K} {f : VectorTable J} {journal : Seen J}
    {sched : TraceEvents.Schedule J ι n} {id : ι}
    {origin : Blocks.Log J → Option (Buf × ReleaseStream.Files)}
    (v : TerminalChecks.validate release wire files rs ss = some x)
    (h : Complete x q a rs z)
    (history : visible s (Bridge.trace s f) = journal)
    (good : Visible.associate (mode s) s.next journal (sched.slots id) (Visible.projected q) = true)
    (file : origin (Bridge.trace s f) = some (wire,files))
    (D : Openings.Selection) (R : Openings.Projection (sched.slots id))
    (layout : sched.lists id = ShiftLists.lists (R.support D).before)
    (got : Openings.Captured R s f (Openings.window x.cert.report.tr.retained 271 a.width))
    (ref : Realizes a.batch.init z (D.trees a.batch.init))
    (P : L[X]) (sep : (D.frame a).Separated)
    (close : (D.source a.batch.init a.o a.x).oracle.Close P)
    (sel : (D.source a.batch.init a.o a.x).scope P)
    (acc : Host.Tower.decode a.r.claim = ShiftLists.accumulator a.o a.r P) :
    RoundCases.FirstShift s sched id (Openings.readbackLink origin) f ∨
      Residual a z (D.trees a.batch.init) := by
  rcases h.bind ref with bound | bad
  · obtain ⟨_,_,_,m⟩ := h.current
    have loc := m.aligned.source.1
    have checked := (TranscriptCertificate.return_and_actions (TerminalChecks.accepted v).1).1
    obtain ⟨rem,split⟩ := loc.split
    left
    refine ShiftLists.firstShift (S := D.source a.batch.init a.o a.x)
      (R.support D) layout (loc.observed got D) ?_ loc.evidence (m.recorded history good)
      bound sep close sel acc
    refine ⟨rfl,wire,files,x.cert.report,a.width,_,stream false a.later ++ rem,
      file,checked,loc.window_read,?_⟩
    rw [← List.drop_drop,split,Openings.Segment.width,List.drop_left]
    exact (Whir.measured loc.evidence).2.2.2.2.2 false _
  · exact .inr bad

#print axioms scan_exact
#print axioms tape_exact
#print axioms unpack_exact
#print axioms Fits.words
#print axioms retained
#print axioms requested
#print axioms checked_ask
#print axioms audit_sound
#print axioms PathProof.direction
#print axioms PathProof.cap_slot
#print axioms PathProof.pinned
#print axioms PathProof.anchor_byte
#print axioms PathProof.consumed
#print axioms accepted
#print axioms Complete.position
#print axioms Fits.column
#print axioms Complete.source
#print axioms Complete.cap_word
#print axioms PathProof.setup_ask
#print axioms sibling_slice
#print axioms Complete.order
#print axioms expanded
#print axioms Complete.sibling_origin
#print axioms realized
#print axioms leaf_or_clash
#print axioms Residual.full
#print axioms Complete.bind
#print axioms firstShift
end Ledger.NativeAdaptiveOracle.WhirLocal.Merkle
