import NativeWorkWhirPaths

/-!
Join the original Unified WHIR query positions to the CPU verification
event, the two recorded words used by the verifier, and all three paths.
Use the original draw ordinal throughout, even if indices repeat. There
is no Merkle binding or proximity assumption in these equalities. The
tables here describe the openings in a checked recording only.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Ledger.NativeAdaptiveOracle.WhirLocal.Merkle
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event)
open NC4.Sidecar.Path (addressAt)
open Blocks Blocks.Concrete NativeSampler
open V33.Guest (Buf)
open ArchiveReader (bytes)

attribute [local irreducible] Blake.hashes Whir.parent Whir.leafHash Whir.treeIndex
  Openings.frontPlan Visible.projected TerminalChecks.validate

variable {wire : Buf} {files : ReleaseStream.Files} {rs ss starts suffix : ByteArray}
  {release : Bool} {recorder : CursorEvidence.Recording}
  {q : Request} {z : Report} {a : Openings.Segment} {x : TerminalChecks.Result}

/-- Each index reads two words after the initial skipped word. Both
source positions are in the 160-word capture, before the delta block. -/
theorem backing (h : Complete x q a rs z) (k : Fin 201) :
    let j := 1 + 25*k.val/32
    1 ≤ j ∧ j+1 < 160 ∧
    ∃ lo hi : Word, x.cert.draws.raw[j]? = some lo ∧
      x.cert.draws.raw[j+1]? = some hi ∧
      lo = Visible.emit (Visible.cell q j) ∧
      hi = Visible.emit (Visible.cell q (j+1)) ∧
      (Visible.projected q).index k.val = Draws.rustIndex lo hi k.val := by
  intro j
  have bounds : 1 ≤ j ∧ j+1 < 160 := by unfold j; omega
  obtain ⟨c,l,b,m⟩ := h.current
  obtain ⟨_,lo,hi,low,high,idx⟩ := m.current.index k.val k.isLt
  rw [← m.observed] at low high idx
  rw [m.payload] at idx
  rw [← Nat.add_assoc] at high
  have cells := m.coordinates.1
  exact ⟨bounds.1,bounds.2,lo,hi,low,high,
    Option.some.inj (low.symm.trans (cells j (by omega)).2.2.2),
    Option.some.inj (high.symm.trans (cells (j+1) bounds.2).2.2.2),idx⟩

/-- The sorted opening row can move. Its ordinal, its two source words,
its three leaf cuts and every cap limb stay tied to the same recording. -/
theorem Complete.original_query (h : Complete x q a rs z) (k : Fin 201) :
    let j := 1 + 25*k.val/32
    ∃ lo hi left y right r, x.cert.draws.raw[j]? = some lo ∧
      x.cert.draws.raw[j+1]? = some hi ∧
      a.xs = left ++ y :: right ∧ z.rows[left.length]? = some r ∧
      Fits a.batch.init y r ∧ r.query.q = k.val ∧
      r.query.raw = Draws.rustIndex lo hi k.val ∧
      r.query.tree = treeIndex r.query.raw ∧ recover r.query.tree = r.query.raw ∧
      ∀ role, PathProof z.rows a.batch.init role (z.table role) r ∧
        (x.cert.report.tr.retained.drop (point a left r role)).take (2*columns role) =
          (field y.proof role).data ∧
        ∀ limb : Fin 8,
          let atCap := capStart role + ((r.query.tree >>> 21)*8+limb.val)
          let d := value (z.table role) (addressAt r.query.tree 21)
          x.cert.report.tr.retained[atCap]? = some (d limb) ∧
          x.cert.report.a.stream[atCap]? = some (d limb) := by
  obtain ⟨_,_,lo,hi,low,high,_,_,idx⟩ := backing h k
  obtain ⟨left,y,right,r,split,atRow,fit,id,raw,tree,inv,paths⟩ := h.position k
  exact ⟨lo,hi,left,y,right,r,low,high,split,atRow,fit,id,raw.trans idx,tree,inv,
    fun role => ⟨(paths role).1,(paths role).2,
      fun limb => (h.cap_word (List.mem_of_getElem? atRow) role limb).2⟩⟩

/-- The same matched witness gives the absolute CPU digest position and
the initial raw block backing all 201 queries. Identifying a prior search
which issued this nonce requires separate provenance evidence. -/
theorem issued_position
    (v : CursorEvidence.validate release wire files rs ss starts suffix = some recorder)
    (vis : VisibleRecording.check recorder rs ss suffix = some q)
    (ok : check recorder.terminal.cert.report.tr.retained q = some z) :
    let w := recorder.window
    let id := w.total-68+4
    let x := recorder.terminal
    z.rows.length = 201 ∧ ∃ a, Complete x q a rs z ∧
      let row := (Draws.queries a.o a.x).row
      w.events[4]?.bind Visible.eventKey = some q ∧
      w.observations[8]? = some (.event id) ∧
      w.observations[9]? = some (.digest id row.output) ∧
      row.bits.toNat = 19 ∧ row.passed = true ∧
      (∀ i : Fin 8, x.cert.draws.raw[i.val]? = some (row.output i)) ∧
      ∀ k : Fin 201, ∃ r ∈ z.rows, r.query.q = k.val ∧
        ∃ lo hi, x.cert.draws.raw[1+25*k.val/32]? = some lo ∧
          x.cert.draws.raw[1+25*k.val/32+1]? = some hi ∧
          r.query.raw = Draws.rustIndex lo hi k.val ∧ r.query.tree = treeIndex r.query.raw ∧
          ∀ role, PathProof z.rows a.batch.init role (z.table role) r := by
  obtain ⟨_,_,size,a,h⟩ := accepted v vis ok
  obtain ⟨c,l,b,m⟩ := h.current
  obtain ⟨_,key,ev,obs,first,bits,pass⟩ :=
    Visible.cpu_request (CursorEvidence.accepted v).1 m (VisibleRecording.parts v vis).2.1
  refine ⟨size,a,h,key,ev,obs,bits,pass,?_,?_⟩
  · intro i
    rw [m.observed]
    have raw := m.current.blocks.1 0 (by decide) i
    rw [Nat.mul_zero,Nat.zero_add] at raw
    rw [raw]
    exact congrArg some (congrFun (List.ofFn_inj.mp first).symm i)
  · intro k
    obtain ⟨lo,hi,_,_,_,r,low,high,_,atRow,_,id,idx,tree,_,path⟩ := h.original_query k
    exact ⟨r,List.mem_of_getElem? atRow,id,lo,hi,low,high,idx,tree,fun role => (path role).1⟩

section
open WorkStops.CPU
open Blocks.Concrete.Composition (VectorTable)
open Openings (Located Segment window earlier available Projection Selection unreserved)
open scoped Classical

/-- The endpoint is exclusive. It is just before the two query nonce
words, so changing the nonce and the opening suffix cannot affect this
window. The width is fixed here. -/
theorem prequery_prefix {xs ys : Words} {width : Nat}
    (same : xs.take (271 + (width+150)) = ys.take (271 + (width+150))) :
    window xs 271 width = window ys 271 width := by
  have head := congrArg (List.take 271) same
  rw [List.take_take,List.take_take,Nat.min_eq_left (by omega)] at head
  have body := congrArg (List.drop 271) same
  rw [List.drop_take,List.drop_take,Nat.add_sub_cancel_left] at body
  rw [window,window,head,body]

theorem prequery_source {xs ys : Words} (h : Located xs 271 a)
    (same : xs.take (271 + (a.width+150)) = ys.take (271 + (a.width+150))) (D : Selection) :
    D.build (window ys 271 a.width) = D.frame a ∧
      ((window ys 271 a.width).read.map (fun u => Draws.querySource u.2.1 u.2.2)) =
        some (Draws.querySource a.o a.x) := by
  rw [← prequery_prefix same]
  refine ⟨h.frame D,?_⟩
  rw [h.window_read]
  rfl

/-- A decoded frame suffices. Separately require that every projected
key was observed before the first reserved request. -/
theorem prequery_observed {J K : Type} {slt : Packing.Slots J}
    {game : Scenario J K} {f : VectorTable J} {R : Projection slt}
    (h : Complete x q a rs z)
    (keys : ∀ j ∈ available slt R.pool,
      j ∈ (earlier slt (Bridge.trace game f)).map Prod.fst)
    (decoded : (R.extract (fun j => f j.val)).read =
      (window x.cert.report.tr.retained 271 a.width).read)
    (D : Selection) :
    (R.support D).Observed (Bridge.trace game f) (D.frame a) := by
  obtain ⟨_,_,_,m⟩ := h.current
  let log := Bridge.trace game f
  let later := (log.reverse.dropWhile (fun e => decide (unreserved slt e.1))).reverse
  have eq : log = later ++ earlier slt log := by
    rw [earlier,← List.reverse_append,List.takeWhile_append_dropWhile,List.reverse_reverse]
  refine ⟨earlier slt log,later,fun j => f j.val,eq,?_,?_,?_⟩
  · intro j
    obtain ⟨⟨k,v⟩,mem,same⟩ := List.mem_map.mp (keys j.val j.property)
    change k = j.val at same
    subst k
    have valid : QueryOracle.Procedure.records (fun j => (f j).val) log :=
      QueryOracle.Procedure.recorded (ask game) (fun j => (f j).val) game.fuel []
        (by simp [QueryOracle.Procedure.records])
    have found : (j.val,v) ∈ log := eq.symm ▸ List.mem_append_right later mem
    have answer : (f j.val).val = v := valid _ found
    rw [answer]
    exact mem
  · intro e mem
    rw [earlier,List.mem_reverse] at mem
    generalize log.reverse = l at mem
    induction l with
    | nil => simp at mem
    | cons a rest ih =>
      rw [List.takeWhile_cons] at mem
      split at mem
      · rename_i pass
        have allowed : unreserved slt a.1 := of_decide_eq_true pass
        rcases List.mem_cons.mp mem with rfl | h
        · exact allowed
        · exact ih h
      · contradiction
  · change D.build (R.extract (fun j => f j.val)) = _
    rw [Selection.build,decoded,m.aligned.source.1.window_read]
    rfl

end

#print axioms backing
#print axioms Complete.original_query
#print axioms issued_position
#print axioms prequery_prefix
#print axioms prequery_source
#print axioms prequery_observed
end Ledger.NativeAdaptiveOracle.WhirLocal.Merkle
