import NativeWorkGkrChallenges

/-!
Main Unified GKR. Reconcile the four windows of physical commits with
the frames in the generated execution. The port journal is newest first.
Only keys and the six visible limbs are compared. A frame does not get
to supply the challenge used by the observer.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
noncomputable section
namespace RetainedEpilogue.Unified.Gkr.Local
open NC4.Sidecar (Words)
open Syscoin.BabyBear6.E39610A6

/-- At round i the only fresh input is its message. All calls to step
are for earlier rounds using the supplied transcript prefix. -/
def preFrame (h : Hashes) (ts : Terms) :
    Nat → List Ext.Elem → Seed → Request → List L →
    Words → Words → Option Frame
  | _, [], _, _, _, _, _ => none
  | 0, p :: ps, d, q, prior, _, msg =>
      some ⟨ts, prior, q, d, p, ps, msg⟩
  | i+1, p :: ps, d, _, prior, older, msg =>
      let u := step h d p (older.take 24)
      preFrame h ts i ps u.1 u.2.2
        (prior ++ [Host.Tower.decode u.2.1])
        (older.drop 24) msg

theorem preFrame_spec
    (h : Hashes) (ts : Terms) (i : Nat)
    (ps : List Ext.Elem) (d : Seed) (q : Request)
    (prior : List L) (w : Words) :
    preFrame h ts i ps d q prior
      (w.take (24*i)) ((w.drop (24*i)).take 24) =
    ((scan h ts ps d q prior w).map Prod.fst)[i]? := by
  induction i generalizing ps d q prior w with
  | zero =>
    cases ps <;> rfl
  | succ i ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have first :
          (w.take (24*(i+1))).take 24 =
            w.take 24 := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have older :
          (w.take (24*(i+1))).drop 24 =
            (w.drop 24).take (24*i) := by
        rw [List.drop_take]
        congr 1
      have current :
          (w.drop (24*(i+1))).take 24 =
            ((w.drop 24).drop (24*i)).take 24 := by
        rw [List.drop_drop]
        congr 2
        omega
      simp only [preFrame, scan, List.map_cons,
        List.getElem?_cons_succ, first, older, current]
      exact ih ..

private theorem collect_indices {α : Type}
    (xs : List α) (n : Nat) :
    (List.range n).filterMap (fun i => xs[i]?) =
      xs.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append,
      ih, List.take_add_one]
    cases h : xs[n]? <;> simp [h]

def prefixFrames (h : Hashes) (ts : Terms)
    (ps : List Ext.Elem) (d : Seed) (q : Request)
    (prior : List L) (w : Words) :=
  (List.range ps.length).filterMap fun i =>
    preFrame h ts i ps d q prior
      (w.take (24*i)) ((w.drop (24*i)).take 24)

theorem prefixFrames_eq
    (h : Hashes) (ts : Terms)
    (ps : List Ext.Elem) (d : Seed) (q : Request)
    (prior : List L) (w : Words) :
    prefixFrames h ts ps d q prior w =
      (scan h ts ps d q prior w).map Prod.fst := by
  unfold prefixFrames
  simp only [preFrame_spec]
  rw [collect_indices]
  apply List.take_of_length_le
  simp only [List.length_map,scan_length,Nat.le_refl]

/-- A suffix after the current message cannot affect the reconstructed
frame. This is a fixed-stream property. It supplies no oracle freshness. -/
theorem same_prefix (h : Hashes) (ts : Terms) (i : Nat) (ps : List Ext.Elem)
    (d : Seed) (q : Request) (prior : List L) {xs ys : Words}
    (eq : xs.take (24*i+24) = ys.take (24*i+24)) :
    ((scan h ts ps d q prior xs).map Prod.fst)[i]? =
      ((scan h ts ps d q prior ys).map Prod.fst)[i]? := by
  have before := congrArg (List.take (24*i)) eq
  rw [List.take_take,List.take_take,Nat.min_eq_left (by omega)] at before
  have msg := congrArg (List.drop (24*i)) eq
  rw [List.drop_take,List.drop_take,Nat.add_sub_cancel_left] at msg
  rw [← preFrame_spec,← preFrame_spec,before,msg]


#print axioms preFrame_spec
#print axioms prefixFrames_eq
#print axioms same_prefix
end RetainedEpilogue.Unified.Gkr.Local

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrChallenges
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Event)
open NC4.Sparse (bytesOf)
open V33.NativeRoute.Settlement (cache)
open V33.Guest (Buf)
open ReleaseStream (Report Files)
open ArchiveReader (bytes)
open GkrOrigin (Site)
open StageBinding (config)
open TranscriptSteps (Action)
open Gkr.Local (Frame Terms Sample)
open GkrVisible (Port window narrow)
attribute [local irreducible] Blake.hashes TranscriptSteps.check GkrVisible.replay

variable {wire : Buf} {files : Files} {r : Report}
  {as : List Action} {rs ss starts suffix : ByteArray} {release : Bool}
  {ctx : Gkr.Generated.Context} {fin : Gkr.Segment}
  {x : Site r.tr.events 0} {body stop : List Event}

def observeAt (frames : List Frame) (ps : List Port) (i : Fin 24) : Option Sample := do
  let a ← frames[i.val]?
  let p ← ps.reverse[i.val]?
  let lane ← p.2
  return (a,lane)

theorem Main.port_at (h : Main r as x body stop fin) (j : Fin 4)
    {z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j)}
    {terms : Terms} {i : Fin 24} {f : Frame} (e : Executed z terms i f) :
    (visible as j).reverse[i.val]? = some (narrow (roundCall f)) := by
  rw [h.projection j z,List.map_reverse,List.reverse_reverse,List.getElem?_map,e.key]
  rfl

theorem Main.sample_at (h : Main r as x body stop fin) (j : Fin 4)
    {z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j)}
    {terms : Terms} {i : Fin 24} {f : Frame} (e : Executed z terms i f) :
    observeAt ((z.scan terms).map Prod.fst) (visible as j) i =
      some (f,GkrReads.rawLane (roundCall f).2) := by
  unfold observeAt
  rw [List.getElem?_map,e.frame,h.port_at j e]
  rfl

/-- The observer obtains the retained frame and the actual port list
from separate functions of the same table. It needs no per-round
equality hypothesis. Frame provenance and the journal comparison are
required only on the table being classified here. -/
def observe {n : Nat} {J : Type}
    (frames : Fin n × Fin 4 → Gkr.Local.Tables J → List Frame)
    (ports : Fin n × Fin 4 → Gkr.Local.Tables J → List Port) :
    Gkr.Local.MainIndex n → Gkr.Local.View J :=
  fun idx table => observeAt (frames idx.1 table) (ports idx.1 table) idx.2

theorem Main.journal_case {n : Nat} {J : Type} (h : Main r as x body stop fin)
    (slot : Fin n) (j : Fin 4)
    (z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j))
    (part : ∃ a b, r.tr.events = a ++ (z.front ++ ((z.regular ++ z.extra).map Event.explicit ++ b)))
    (terms : Terms) (wrong : ¬ Gkr.Local.correct terms [] z.input.point
      (Gkr.select (config j) z.input).request)
    (opened : Host.Tower.decode
      (Gkr.Generated.accumulator ctx (config j).idx z.input.base z.regular) =
        NativeSampler.Layer.relation terms (z.last.point.map Host.Tower.decode))
    (frames : Fin n × Fin 4 → Gkr.Local.Tables J → List Frame)
    (ports : Fin n × Fin 4 → Gkr.Local.Tables J → List Port) (table : Gkr.Local.Tables J)
    (frame : frames (slot,j) table = Gkr.Local.prefixFrames Blake.hashes terms
      z.input.point z.input.seed (Gkr.select (config j) z.input).request []
      (NC4.Sidecar.stream true z.front))
    (matchPorts : GkrVisible.comparePorts (ports (slot,j) table) (visible as j) = true) :
    Gkr.Local.MainCase (observe frames ports) table cache r.tr.events := by
  apply main_case slot j z part terms wrong opened
  intro i f e
  change observeAt (frames (slot,j) table) (ports (slot,j) table) i = _
  rw [frame,Gkr.Local.prefixFrames_eq,(GkrVisible.comparePorts_iff ..).mp matchPorts]
  exact h.sample_at j e

/-- Starting at the checked byte streams, each of the 96 chronological
positions has the same message in the expanded proof and the step log.
The digest comes from that occurrence, even when two keys coincide. -/
theorem recorded_ports {capture : CursorEvidence.Recording} {q : Request}
    (ok : CursorEvidence.validate release wire files rs ss starts suffix = some capture)
    (matched : VisibleRecording.check capture rs ss suffix = some q)
    (ext : check capture.terminal.cert.report.a.stream capture.terminal.cert.actions = true) :
    let r := capture.terminal.cert.report
    let as := capture.terminal.cert.actions
    ∃ (x : Site r.tr.events 0), ∀ j : Fin 4,
      ∃ z : Slice r.a.stream r.tr.retained as (Gkr.Generated.derive x.header x.batch)
        (config j) (offset j) (cursor j),
        ∀ (terms : Terms) (i : Fin 24), ∃ f, Executed z terms i f ∧
          (files.full.drop (4*(offset j+24*i.val))).take 96 = bytesOf f.msg ∧
          ((bytes ss).drop (byteOffset as (cursor j+2*i.val))).take 96 = bytesOf f.msg ∧
          (visible as j).reverse[i.val]? = some (narrow (roundCall f)) ∧
          observeAt ((z.scan terms).map Prod.fst) (visible as j) i = (z.scan terms)[i.val]? ∧
          ((as.take (cursor j+2*i.val)).filterMap GkrVisible.ticket).reverse.length =
            291+25*j.val+i.val := by
  obtain ⟨_,_,_,site,_,_,_,main,_,_,_,all⟩ := recording ok matched ext
  refine ⟨site,fun j => ?_⟩
  obtain ⟨z,_,_,steps⟩ := all j
  refine ⟨z,fun terms i => ?_⟩
  obtain ⟨f,e,a,b⟩ := steps terms i
  refine ⟨f,e,a,b,main.port_at j e,?_,(main.selected j e).2.2.1⟩
  rw [main.sample_at j e,e.frame,e.lane]

#print axioms Main.port_at
#print axioms Main.sample_at
#print axioms Main.journal_case
#print axioms recorded_ports
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrChallenges
end
