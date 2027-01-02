import GuestABI
import NativeReceipt
import NativeRouteIndex
import NativeRouteHistoryCounts
import NativeRouteHistoryTrace
import NativeRouteHistory
import NativeRouteHistoryRetention
import NativeFinalizedRead
import NativeFinalizedPayload
import NativeFinalizedBatch
import NativeFinalizedLink
import NativeWorkFixedInputs
import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkBudgetProjection
import NativeWorkHistoryRead
import NativeWorkReleaseStream
import NativeWorkOuterSource
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex
import NativeWorkSourceReads
import NativeWorkSourceDecision
import NativeWorkSourceWire
import NativeWorkAdapterSource
import NativeWorkAdapterCommit
import NativeWorkLocalPrices
import NativeWorkReleaseDebits
import NativeWorkReleaseFailureSource
import NativeWorkCoreResult
import NativeWorkCoreOmission
import NativeWorkCoreConnect
import NativeWorkCorePersist
import NativeWorkTerminalReturn

/-!
FF09 v33, Lean 4.35.0. All imports at
0c189d12d43c9d8d3cfb9b9271b44e71c23b0427.

A conditional source audit for the direct first batch. Use exactly
the provider, addresses, batch, selected view and parent in the
checked execution. The provider must have its own storage observations.
The parent capture ends one block too early for that selected view.

The successor path below replays count maintenance from the parent
and compares actual decoded storage. It uses the successor header
and journal, without requiring new native sidecars there. A provider
at some other time or height needs its own evidence. These checks
cannot establish when an RPC occurred relative to transaction sending.

The shared Core inventory is keyed by SYS block hash in one epoch.
No archive supplies its own final replay result. Physical transaction
positions, native list ranks and mixed wire and journal positions
are deliberately separate. Missing material does not remove a trial.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SettlementLink

open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf receiptId)
open V33.NativeRoute (Index Block View Context start selected prior)
open V33.NativeRoute.Finalized (Deployment Provider Configured wide intoStored proveCall)
open V33.NativeRoute.History (Policy State Carrier Trace total)
open FixedExecution (Bound Engine selection)
open GuestPublication (Command)
open BudgetProjection (Evidence)
open SubmissionBinding (atHistory)
open SourceLiveIndex (Capture)
open SourceReads (Calls Observations)
open AdapterCommit (Attempt Packet committed commitState setVerified finalProof)
open CorePersist (Archive Visit AtSlot Earlier Account Epoch)
open CoreResult (Claim)
open ReleaseFailureSource (Turn RequestMode requestMode)

attribute [local irreducible] V33.Guest.keccak V33.Pinned.digest
  V33.NativeRoute.Release.output V33.NativeRoute.Finalized.runtime
  ReleaseStream.check ReleaseStream.readWire CoreResult.check
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model

/-! ## Recover the parent observation from the recorded transition -/

variable {U B K A D : Type} {bits : Nat} {env : Policy}
  {book : SourceHistory.Book} {a : SourceHistory.Record} {fork : Option Nat}
  {r : SourceWire.Request} {v : SourceWire.Decoded} {log : SourceReadback.Log}
  {qs : List (Command U)} {b : Bound U} {m : Engine B K A}
  {ev : Evidence D} {c : Capture} {db : Index} {row : SubmissionBinding.Row U D}
  {attempt : Attempt} {pkt : Packet} {obs : Observations} {xs : Calls}

def action (b : Bound U) (m : Engine B K A) (ev : Evidence D) (c : Capture)
    (xs : Calls) (t : HistoryRead.Runtime) (s : AdapterCommit.Store) :=
  let x := atHistory b m ev
  AdapterSource.evaluate (ev.provider.code (selected x.ctx))
    (AdapterSource.observed c x.ctx xs) (AdapterSource.site s.view t)

/-- A commit is already durable in this projection when proof begins.
An outer proof revert preserves those cells, even after a true reply. -/
theorem rolled_proof {t : HistoryRead.Runtime} (link : AdapterCommit.linked attempt t = some pkt)
    (result : AdapterSource.Result) :
    let s := committed attempt.setup pkt
    commitState attempt = some s ∧ s.view.committed = 1 ∧ s.view.verified = 0 ∧
    finalProof s result false = some s := by
  intro s
  obtain ⟨state, count, initial, _⟩ := AdapterCommit.linked_writes link
  exact ⟨state,count,initial,AdapterCommit.proof_rollback s result⟩

private theorem changed (z : AdapterCommit.Setup) (p : Packet) :
    committed z p ≠ setVerified (committed z p) 1 := by
  intro eq
  have bad := congrArg (fun s : AdapterCommit.Store => s.view.verified) eq
  exact (by decide : (0 : V33.NativeRoute.Finalized.Scalar) ≠ 1) bad

section Execution
variable [DecidableEq U]

theorem transition (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt)
    (xs : Calls) (kept : Bool) :
    let s := committed attempt.setup pkt
    let result := action b m ev c xs row.observed.call s
    finalProof s result kept =
      if kept then (SourceReads.parentQuery c b m ev xs).map
        (fun hit => if hit then setVerified s 1 else s)
      else some s := by
  intro s result
  cases kept with
  | false => rfl
  | true => exact (AdapterCommit.commit_to_prove width parsed live link xs).2.2.2.2

/-- A success in the observed post-state forces callback completion.
Conversely completion alone suffices in this independently checked live
history. The full point query is evaluated, with no success-bit input. -/
theorem advanced_iff (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt)
    (raw : SourceReads.collect obs = some c) (xs : Calls) (kept : Bool) :
    let s := committed attempt.setup pkt
    finalProof s (action b m ev c xs row.observed.call s) kept = some (setVerified s 1) ↔
      kept = true ∧ SourceWire.check fork r bits env book a obs xs log qs b m ev =
        some (v,c,db,row) := by
  intro s
  constructor
  · intro success
    rw [transition width parsed live link xs kept] at success
    cases kept with
    | false => exact (changed attempt.setup pkt (Option.some.inj success)).elim
    | true =>
      change (SourceReads.parentQuery c b m ev xs).map
        (fun hit => if hit then setVerified s 1 else s) = some (setVerified s 1) at success
      have done : (SourceReads.parentQuery c b m ev xs).isSome = true := by
        cases val : SourceReads.parentQuery c b m ev xs with
        | some answer => rfl
        | none => rw [val,Option.map_none] at success; contradiction
      refine ⟨rfl, SourceWire.check_iff.mpr ⟨parsed, ?_⟩⟩
      rw [SourceDecision.check_eq]
      exact SourceReads.check_iff.mpr ⟨raw,live,done⟩
  · rintro ⟨rfl,wire⟩
    have read := (SourceWire.check_iff.mp wire).2
    rw [SourceDecision.check_eq] at read
    exact AdapterCommit.complete_read width parsed live link raw xs (SourceReads.check_iff.mp read).2.2

theorem wrong_snapshot (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev =
    some (v,c,db,row)) :
    let x := atHistory b m ev
    V33.NativeRoute.readAt db (selected x.ctx) (typed (receiptId x.batch)) = none ∧
    V33.NativeRoute.Finalized.checkAt ev.provider row.observed.call.addresses db
      x.ctx (V33.Guest.outputStatement x.batch) = none :=
  SourceDecision.wrong_view (SourceWire.check_iff.mp wire).2 ev.provider row.observed.call.addresses

/-- Transport the full decision to the registered input. Equality
of the two old states does not identify the other fields of the
previous tuple. Keep the exact condition on the original calldata. -/
theorem registration (width : 32 ≤ bits)
    (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev =
      some (v,c,db,row)) :
    let t := row.observed.call
    let d := t.addresses.diamond
    Configured ev.provider t.addresses (selected (selection b).ctx) ∧
    d ≠ 0 ∧ ReleaseDebits.registered (selection b) = true ∧
    (t.calldata = proveCall d b.site.old (intoStored b.site.pending) ↔ t.old = b.site.old) := by
  intro t d
  have ok := (SourceWire.check_iff.mp wire).2
  obtain ⟨ctx, _, _, _, _, _, exactCall, run⟩ := SourceDecision.settlement ok
  have config := (SourceDecision.transport width ok).1
  rw [ctx] at config
  have yes := (ReleaseFailureSource.executed b d).mp
    (run.trans (SourceDecision.at_parent ok).2.2.1)
  exact ⟨config,yes.1,yes.2,exactCall⟩

end Execution

/-- Facts about the actual CPU database. The decoded database need
only agree on the retained cells. No extensional equality of the
index, its seek function or off-window rows is used. -/
structure Parent (bits : Nat) (env : Policy) (book : SourceHistory.Book)
    (a : SourceHistory.Record) (db : Index) (ctx : Context) (q : Hash) : Prop where
  trace : Trace (V33.NativeRoute.Release.policy bits (SourceHistory.recordedPolicy env book))
    (SourceHistory.after book a) (a.current.block :: SourceHistory.archive a.past)
  header : SourceHistory.HeaderRead env.first book (SourceHistory.previous book a) a.current
  chosen : SourceHistory.chosen book a q = true
  head : (SourceHistory.after book a).head = a.current.block.height
  level : ctx.number = a.current.block.height + 1
  parent : ctx.parent = a.current.block.nevm
  canonical : db.canonical a.current.block.height = a.current.block.nevm
  journal : db.journal a.current.block.height = a.current.block.row
  key : typed q ∈ a.current.block.row
  counts : db.live (typed q) = total db.journal db.head (typed q)
  read : V33.NativeRoute.readAt db (prior ctx) (typed q) = some true
  stored : SourceHistory.stored (SourceHistory.after book a) db = true

theorem recover_parent [DecidableEq U]
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row)) :
    Parent bits env book a (selection b).db (selection b).ctx (receiptId (selection b).batch) := by
  have join := (SourceLiveIndex.check_iff.mp live).2.1
  have gate := (SourceLiveIndex.joined_reads join).2.2
  have recorded := (SourceHistory.gate_recorded bits env book a (atHistory b m ev)).trans gate
  have facts := SourceHistory.recorded_interprets env book
  obtain ⟨hist,pick,storage,_,level,parent⟩ := SourceHistory.gate_parts recorded
  obtain ⟨cells,_,counts,hit⟩ := SourceHistory.source_cells facts recorded
  have hdr := (SourceHistory.parts (Bool.and_eq_true_iff.mp hist).2).1
  have mem := (SourceHistory.published facts hist pick).1
  rw [hdr.row] at mem
  unfold SubmissionBinding.cells at cells
  dsimp only at cells
  obtain ⟨_,_,_,_,_,canon,journal,_⟩ := of_decide_eq_true cells
  have retained := FixedInputs.finish_eq (selection b) (OuterSource.program b m)
    (Chronology.seen ev.journal)
  unfold atHistory at pick storage level parent counts hit mem canon journal
  rw [retained] at pick storage level parent counts hit mem canon journal
  exact ⟨SourceLiveIndex.folded join, hdr, pick, (SourceHistory.header_cells hdr).1,
    level,parent,canon,journal,mem,counts,hit,storage⟩

/-! ## One selected header beyond the proof read

A second raw point transcript and a second decoded storage scan are
independent observations. The next record is used only for the staged
wire and header, position, widths and row. No next inputsOK, assumed
live total, assumed V33.NativeRoute.readAt success or new release verdict is required.
-/

variable {ctx : Context} {q : Hash} {pc : Capture} {pdb : Index}
  {next : SourceHistory.Record} {other : SourceWire.Request}
  {ys : Calls} {pobs : Observations}

def successor (fork : Option Nat) (env : Policy) (book : SourceHistory.Book)
    (a next : SourceHistory.Record) (other : SourceWire.Request)
    (ctx : Context) (pc : Capture) : Bool :=
  let s := SourceHistory.after book a
  (SourceWire.inspect fork book next other).isSome &&
    SourceHistory.headerOK env.first book s next.current &&
    SourceHistory.widths s next.current &&
    decide (next.current.block.nevm = ctx.block) &&
    SourceHistory.stored (V33.NativeRoute.History.advance s next.current.block) pc.index

theorem successor_fields (ok : successor fork env book a next other ctx pc = true) :
    let s := SourceHistory.after book a
    (∃ frame, SourceWire.inspect fork book next other = some frame) ∧
    SourceHistory.HeaderRead env.first book s next.current ∧
    SourceHistory.widths s next.current = true ∧ next.current.block.nevm = ctx.block ∧
    SourceHistory.stored (V33.NativeRoute.History.advance s next.current.block) pc.index = true := by
  intro s
  unfold successor at ok
  dsimp only at ok
  obtain ⟨front,saved⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨more,id⟩ := Bool.and_eq_true_iff.mp front
  obtain ⟨first,sizes⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨parsed,header⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨Option.isSome_iff_exists.mp parsed, SourceHistory.header_read header, sizes,
    of_decide_eq_true id, saved⟩

theorem successive (p : Parent bits env book a db ctx q)
    (ok : successor fork env book a next other ctx pc = true) :
    next.current.block.height = ctx.number ∧
    next.current.block.predecessor = ctx.parent ∧ next.current.block.nevm = ctx.block ∧
    ∃ frame, SourceWire.inspect fork book next other = some frame ∧
      SourceWire.journal (SourceWire.entries frame.frame) = pc.index.journal ctx.number := by
  obtain ⟨⟨frame,parsed⟩,hdr,_,id,saved⟩ := successor_fields ok
  obtain ⟨head,_,canon,_,atHead⟩ := SourceHistory.header_cells p.header
  have height : next.current.block.height = ctx.number := by
    rw [hdr.level,hdr.index,p.head,p.level]
  have prev := hdr.parent
  rw [hdr.index] at prev
  have before := Option.some.inj (prev.symm.trans atHead)
  rw [head,canon,p.header.canonical] at before
  refine ⟨height,before.trans p.parent.symm,id,frame,parsed,?_⟩
  obtain ⟨_,_,cells⟩ := SourceHistory.stored_cells saved
  obtain ⟨top,_,_,rowEq,_⟩ := SourceHistory.header_cells hdr
  have floor := V33.NativeRoute.History.retained_window p.trace
  have kept := (V33.NativeRoute.History.floor_step _ _ floor.1 floor.2).1
  have low : (V33.NativeRoute.History.advance (SourceHistory.after book a)
      next.current.block).floor ≤ next.current.block.height := by
    rw [← top]
    change V33.NativeRoute.History.nextFloor (SourceHistory.after book a).floor
      ((SourceHistory.after book a).head + 1) ≤ (SourceHistory.after book a).head + 1
    exact Nat.le_trans kept (by unfold start; split <;> omega)
  have actual := (cells _ low top.symm.le).2.1
  rw [← height]
  exact (SourceWire.split_exact parsed).2.2.trans ((actual.trans rowEq).trans hdr.row).symm

private theorem increment {s : State} {policy : Policy} {older : List Carrier}
    (run : Trace policy s older) (block : Carrier) (e : Buf) :
    let t := V33.NativeRoute.History.advance s block
    t.live e = total t.journal t.head e := by
  intro t
  have sound := V33.NativeRoute.History.sound run
  change s.live e - V33.NativeRoute.History.edge s.journal (s.head+1) e + block.row.count e =
    total (V33.NativeRoute.History.write s.journal (s.head+1) block.row) (s.head+1) e
  rw [sound.counts]
  exact (V33.NativeRoute.History.add_count _ _ _ _ sound.empty).2

/-- A single old occurrence supplies a live count at the new head,
even if the new row contains no entry of this type. -/
theorem carry {s : State} {policy : Policy} {older : List Carrier} {block : Carrier}
    (run : Trace policy s older) (old : typed q ∈ s.journal s.head)
    (saved : SourceHistory.stored (V33.NativeRoute.History.advance s block) pdb = true)
    (nz : block.nevm ≠ 0) :
    let t := V33.NativeRoute.History.advance s block
    pdb.head = s.head + 1 ∧ pdb.canonical s.head = s.canonical s.head ∧
    pdb.journal s.head = s.journal s.head ∧
    pdb.live (typed q) = total pdb.journal pdb.head (typed q) ∧
    V33.NativeRoute.readAt pdb ⟨s.head+1,block.nevm⟩ (typed q) = some true ∧
    (∀ h, start (s.head+1) ≤ h → h < s.head+1 →
      pdb.canonical h = s.canonical h ∧ pdb.journal h = s.journal h) ∧
    pdb.journal (s.head+1) = t.journal (s.head+1) := by
  intro t
  obtain ⟨top,floor,rows⟩ := SourceHistory.stored_cells saved
  have wd := V33.NativeRoute.History.retained_window run
  have lower : t.floor ≤ start (s.head+1) :=
    (V33.NativeRoute.History.floor_step s.head s.floor wd.1 wd.2).1
  have lo : start (s.head+1) ≤ s.head := by unfold start; split <;> omega
  have upper : s.head ≤ t.head := Nat.le_succ _
  have stays (h : Nat) (l : start (s.head+1) ≤ h) (u : h < s.head+1) :
      pdb.canonical h = s.canonical h ∧ pdb.journal h = s.journal h := by
    obtain ⟨hc,hj,_⟩ := rows h (lower.trans l) (Nat.le_of_lt u)
    have keep : t.canonical h = s.canonical h := ite_eq_right (Nat.ne_of_lt u)
    exact ⟨hc.trans keep,hj.trans (V33.NativeRoute.History.retained _ _ _ _ l u)⟩
  have oldRow : t.journal s.head = s.journal s.head :=
    V33.NativeRoute.History.retained _ _ _ _ lo (Nat.lt_succ_self _)
  have held : typed q ∈ t.journal s.head := by rw [oldRow]; exact old
  have value : pdb.live (typed q) = t.live (typed q) :=
    (rows s.head (lower.trans lo) upper).2.2 _ held
  have tally : t.live (typed q) = total t.journal t.head (typed q) := increment run block _
  have count : pdb.live (typed q) = total pdb.journal pdb.head (typed q) := by
    rw [value,top]
    refine tally.trans ?_
    unfold total
    apply V33.NativeRoute.History.tally_eq
    intro h low high
    exact (rows h (lower.trans low) (Nat.le_of_lt_succ high)).2.1.symm
  have positive : 0 < pdb.live (typed q) := by
    rw [value,tally]
    exact V33.NativeRoute.History.tally_pos.mpr ⟨s.head,lo,Nat.lt_succ_of_le upper,held⟩
  have last := rows (s.head+1) ((lower.trans lo).trans upper) (Nat.le_refl _)
  have canon : pdb.canonical (s.head+1) = block.nevm :=
    last.1.trans (show t.canonical (s.head+1) = block.nevm from ite_eq_left rfl)
  have view : V33.NativeRoute.Available pdb ⟨s.head+1,block.nevm⟩ :=
    ⟨nz,canon,top.symm.le,floor.le.trans lower⟩
  have atTip : (View.mk (s.head+1) block.nevm).height = pdb.head := top.symm
  obtain ⟨id,rowEq⟩ := stays s.head lo (Nat.lt_succ_self _)
  refine ⟨top,id,rowEq,count,?_,stays,last.2.1⟩
  rw [V33.NativeRoute.readAt,ite_eq_right (not_not.mpr view),ite_eq_left atTip,decide_eq_true positive]

/-- The two snapshots share the retained overlap of their windows.
Rows outside that overlap can differ. -/
structure Both (parentDb providerDb : Index) (ctx : Context) (q : Hash) : Prop where
  parentCount : parentDb.live (typed q) = total parentDb.journal parentDb.head (typed q)
  providerCount : providerDb.live (typed q) = total providerDb.journal providerDb.head (typed q)
  parentHit : V33.NativeRoute.readAt parentDb (prior ctx) (typed q) = some true
  providerHit : V33.NativeRoute.readAt providerDb (selected ctx) (typed q) = some true
  shared : ∀ h, start ctx.number ≤ h → h < ctx.number →
    providerDb.canonical h = parentDb.canonical h ∧ providerDb.journal h = parentDb.journal h

theorem both_reads (p : Parent bits env book a db ctx q)
    (ok : successor fork env book a next other ctx pc = true) :
    Both db pc.index ctx q := by
  let s := SourceHistory.after book a
  obtain ⟨_,hdr,_,id,saved⟩ := successor_fields ok
  have rowEq : s.journal a.current.block.height = a.current.block.row :=
    (SourceHistory.header_cells p.header).2.2.2.1.trans p.header.row
  have holds : typed q ∈ s.journal s.head := by
    have head : s.head = a.current.block.height := p.head
    rw [head,rowEq]
    exact p.key
  obtain ⟨_,_,_,count,hit,overlap,_⟩ := carry p.trace holds saved hdr.nonzero
  have n : ctx.number = s.head+1 := p.level.trans (congrArg Nat.succ p.head.symm)
  refine ⟨p.counts,count,p.read,?_,?_⟩
  · unfold selected
    rw [n,← id]
    exact hit
  · intro h lo hi
    rw [n] at lo hi
    have first : start s.head ≤ start (s.head+1) := by unfold start; split <;> split <;> omega
    have floor := (V33.NativeRoute.History.retained_window p.trace).1
    have upper : h ≤ s.head := Nat.le_of_lt_succ hi
    obtain ⟨canon,rowOld,_⟩ := (SourceHistory.stored_cells p.stored).2.2 h
      (floor.trans (first.trans lo)) upper
    obtain ⟨idNew,rowNew⟩ := overlap h lo hi
    exact ⟨idNew.trans canon.symm,rowNew.trans rowOld.symm⟩

theorem provider_answer (reads : Both db pc.index ctx q)
    (raw : SourceReads.collect pobs = some pc)
    (done : (SourceReads.query pc (selected ctx) (typed q) ys).isSome = true) :
    SourceReads.query pc (selected ctx) (typed q) ys = some true := by
  obtain ⟨ans,logged⟩ := Option.isSome_iff_exists.mp done
  have actual := SourceReads.query_result (SourceReads.adapter raw).2.2.1
    (SourceReads.collect_iff.mp raw).2.2 logged
  exact logged.trans (actual.symm.trans reads.providerHit)

/-! ## Physical occurrences

Slots include non-native transactions. A source attachment ordinal is
a rank among native claims. Mixed wire and journal positions have
their own orders. Never search for just the first matching digest.
-/

def nativeOrder (v : Visit) : List (Block × Buf) := v.key.slots.filterMap id
def tags (v : Visit) : List Buf := (nativeOrder v).map Prod.snd
def rank (v : Visit) (i : Nat) : Nat := ((v.key.slots.take i).filterMap id).length

private theorem locate {α : Type} (slots : List (Option α)) (j : Nat) (p : α)
    (ok : (slots.filterMap id)[j]? = some p) :
    ∃ i, slots[i]? = some (some p) ∧ ((slots.take i).filterMap id).length = j := by
  induction slots generalizing j with
  | nil => simp at ok
  | cons head rest ih =>
    cases head with
    | none =>
      obtain ⟨i,get,len⟩ := ih j ok
      exact ⟨i+1,get,len⟩
    | some value =>
      cases j with
      | zero =>
        have eq : value = p := Option.some.inj ok
        subst value
        exact ⟨0,rfl,rfl⟩
      | succ j =>
        obtain ⟨i,get,len⟩ := ih j ok
        exact ⟨i+1,get,congrArg Nat.succ len⟩

theorem ranked {visit : Visit} {j : Nat} {tag : Buf}
    (seen : (tags visit)[j]? = some tag) :
    ∃ i x, AtSlot visit i x ∧ rank visit i = j ∧ x.tag = tag := by
  unfold tags at seen
  rw [List.getElem?_map] at seen
  obtain ⟨⟨txid,bytes⟩,pos,eq⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨i,place,len⟩ := locate visit.key.slots j (txid,bytes) pos
  obtain ⟨x,here,_,same⟩ := CorePersist.key_at (v := visit) (id := txid) (tag := bytes) place
  exact ⟨i,x,here,len,same.trans eq⟩

theorem seen_of_mem {visit : Visit} {tag : Buf} (mem : tag ∈ tags visit) :
    CorePersist.seenTag visit tag = true := by
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨i,x,occ,_,same⟩ := ranked read
  unfold CorePersist.seenTag
  apply List.any_eq_true.mpr
  exact ⟨some (x.txid,x.tag),List.mem_of_getElem? (CorePersist.at_key occ),decide_eq_true same⟩

theorem same_slot {visit : Visit} {i : Nat} {x y : Claim}
    (hx : AtSlot visit i x) (hy : AtSlot visit i y) : x = y := by
  obtain ⟨t,left,xs⟩ := hx
  obtain ⟨s,right,ys⟩ := hy
  have eq := Option.some.inj (left.symm.trans right)
  subst s
  exact congrArg CoreOmission.Payload.row (Option.some.inj (xs.symm.trans ys))

/-- The log preserves the entire key, transaction ID, tag and both
ordinals. Its verified witness may have different sidecar bytes. -/
theorem earlier_rank {visit : Visit} {events : List CorePersist.IndexEvent} {i j : Nat}
    {x : Claim} (rnk : rank visit i = j) (history : Earlier visit events i x) :
    ∃ old m tailOK st y, CorePersist.IndexEvent.call old m tailOK ∈ events ∧
      old.key = visit.key ∧ CorePersist.put old tailOK (CorePersist.route old m) = some st ∧
      CoreOmission.prior st = true ∧ AtSlot old i y ∧ rank old i = j ∧
      y.txid = x.txid ∧ y.tag = x.tag ∧ CorePersist.Verified y := by
  obtain ⟨old,m,t,st,mem,key,write,mark,y,occ,idEq,tag,verified⟩ := history
  have oldRank : rank old i = j := by
    unfold rank at rnk ⊢
    rw [key]
    exact rnk
  exact ⟨old,m,t,st,y,mem,key,write,mark,occ,oldRank,idEq,tag,verified⟩

/-! ## From recorded index events to a Core book

Resolve the SYS hash in the selected header at h. Use the recorded
projection and starting words, then reconstruct the final words.
No target archive supplies a computed result as an input.
-/

abbrev Inventory := Block → Option (Visit × CorePersist.Store × List CorePersist.IndexEvent)

def restore (inventory : Inventory) (source : Block) : Option Archive := do
  let (visit,initial,events) ← inventory source
  let current ← CorePersist.replay visit.key initial events
  some ⟨visit,initial,events,current⟩

def archives (book : SourceHistory.Book) (inventory : Inventory) : CorePersist.Book :=
  fun h => (book.headers[h-1]?).bind (fun header => restore inventory header.source)

variable {inventory : Inventory} {u : Epoch} {h : Nat} {arc : Archive}

theorem recovered {source : Block} (ok : restore inventory source = some arc) :
    inventory source = some (arc.v,arc.initial,arc.events) ∧
    CorePersist.replay arc.v.key arc.initial arc.events = some arc.current := by
  unfold restore at ok
  obtain ⟨⟨visit,initial,events⟩,found,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨current,replayed,out⟩ := Option.bind_eq_some_iff.mp rest
  have eq : (⟨visit,initial,events,current⟩ : Archive) = arc := Option.some.inj out
  subst arc
  exact ⟨found,replayed⟩

def epochOK (u : Epoch) : Bool :=
  u.postIBD && (CorePersist.finalityCommand u.notice).isSome &&
    decide (u.received = some (u.notice.target.height - u.notice.first + 1,u.notice.hash) ∧
      u.notice.target.ancestors =
        u.notice.tip.ancestors.take (u.notice.target.height+1))

def sameEpoch (env : Policy) (u : Epoch) : Bool :=
  decide (u.notice.first = env.first) && epochOK u

theorem epoch_sound (ok : epochOK u = true) : CorePersist.confirmed u := by
  unfold epochOK at ok
  obtain ⟨both,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ibd,sent⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨ibd,?_,of_decide_eq_true seen⟩
  unfold CorePersist.finalityCommand at sent ⊢
  split
  · rfl
  · rename_i off
    rw [ite_eq_right off] at sent
    contradiction

/-- Compare raw bits of the observed active word. Checked records need
a clean seed, including the restart image. Pending records retain the
weaker branch alternative. -/
def wordOK (u : Epoch) (arc : Archive) : Bool :=
  let n := u.notice.word arc.v.e.index
  decide (n = arc.current.mem ∧ n.testBit 5 = false ∧ n.testBit 6 = false ∧
    n.testBit 9 = false ∧ n.testBit 13 = true ∧ n.testBit 14 = true ∧
    arc.v.e.status = CoreOmission.statusBits n ∧
    (n.testBit 15 = true ∨ CorePersist.clean arc.initial = true))

theorem word_fields (ok : wordOK u arc = true) :
    u.notice.word arc.v.e.index = arc.current.mem ∧
    CorePersist.usableIndex arc.current.mem = true ∧
    arc.v.e.status = CoreOmission.statusBits arc.current.mem ∧
    arc.v.e.status.indexed = true ∧ arc.v.e.status.carrier = true ∧
    (arc.v.e.status.unchecked = false → CorePersist.clean arc.initial = true) := by
  unfold wordOK at ok
  dsimp only at ok
  obtain ⟨n,b5,b6,b9,b13,b14,status,seed⟩ := of_decide_eq_true ok
  rw [n] at b5 b6 b9 b13 b14 status seed
  refine ⟨n,?_,status,?_,?_,?_⟩
  · rewrite [CorePersist.usableIndex,CorePersist.failed,b5,b6,b9]
    rfl
  · rewrite [status]; exact b13
  · rewrite [status]; exact b14
  · intro checked
    rw [status] at checked
    change arc.current.mem.testBit 15 = false at checked
    rcases seed with pending | clean
    · exact (Bool.false_ne_true (checked.symm.trans pending)).elim
    · exact clean

def matchesRow (u : Epoch) (h : Nat) (header : SourceHistory.Header) (arc : Archive)
    (canon : Block) (es : List Buf) : Bool :=
  decide (0 < h ∧ arc.v.hash = header.source ∧ header.nevm = canon ∧
    es = header.ordinary ++ header.native ∧
    u.pairs h = some (header.source,header.nevm) ∧
    u.notice.first + (h-1) = arc.v.e.index.height ∧
    arc.v.e.index.height ≤ u.notice.target.height ∧
    u.notice.lookup header.source = some arc.v.e.index.id ∧
    u.notice.tip.ancestors[arc.v.e.index.height]? = some arc.v.e.index.id) &&
  wordOK u arc &&
  header.ordinary.all (fun x => decide (x.length = 32)) &&
  header.native.all (fun x => decide (x ∈ tags arc.v)) &&
  (tags arc.v).all (fun x => decide (x ∈ header.native))

def inspectAt (u : Epoch) (book : SourceHistory.Book) (inventory : Inventory)
    (h : Nat) (canon : Block) (es : List Buf) : Bool :=
  match book.headers[h-1]? with
  | none => false
  | some header =>
    match restore inventory header.source with
    | none => false
    | some z => matchesRow u h header z canon es

theorem inspected {canon : Block} {es : List Buf}
    (ok : inspectAt u book inventory h canon es = true) :
    ∃ hdr z, book.headers[h-1]? = some hdr ∧ restore inventory hdr.source = some z ∧
      archives book inventory h = some z ∧ matchesRow u h hdr z canon es = true := by
  unfold inspectAt at ok
  cases head : book.headers[h-1]? with
  | none => rw [head] at ok; contradiction
  | some hdr =>
    rw [head] at ok
    change (match restore inventory hdr.source with
      | none => false
      | some z => matchesRow u h hdr z canon es) = true at ok
    cases found : restore inventory hdr.source with
    | none => rw [found] at ok; contradiction
    | some z =>
      rw [found] at ok
      refine ⟨hdr,z,rfl,found,?_,ok⟩
      rw [archives,head,Option.bind_some,found]

theorem cell_sound {hdr : SourceHistory.Header}
    (found : restore inventory hdr.source = some arc)
    (ok : matchesRow u h hdr arc (db.canonical h) (db.journal h) = true)
    (mem : typed q ∈ db.journal h) :
    arc.v.hash = hdr.source ∧ CorePersist.aligned u db h arc ∧
    CorePersist.seenTag arc.v (typed q) = true := by
  unfold matchesRow at ok
  obtain ⟨left,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨more,native⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨first,regular⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨values,word⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨positive,source,canon,journal,pair,offset,within,lookup,branch⟩ :=
    of_decide_eq_true values
  obtain ⟨n,good,status,idx,carrier,seed⟩ := word_fields word
  rw [← source,canon] at pair
  rw [← source] at lookup
  have height : u.notice.first + h = arc.v.e.index.height + 1 := by omega
  have low : h ≤ (CorePersist.payload u.notice).1 := by
    change h ≤ u.notice.target.height - u.notice.first + 1
    omega
  have active : CoreOmission.onBranch u.notice.tip arc.v.e.index = true := decide_eq_true branch
  refine ⟨source,⟨positive,height,low,pair,lookup,active,n,good,status,idx,carrier,
    (recovered found).2,seed⟩,?_⟩
  rw [journal] at mem
  rcases List.mem_append.mp mem with other | key
  · have len := of_decide_eq_true (List.all_eq_true.mp regular _ other)
    have size : (typed q).length = 33 := by rw [typed,List.length_cons,List.length_ofFn]
    exact ((by decide : (33 : Nat) ≠ 32) (size.symm.trans len)).elim
  · exact seen_of_mem (of_decide_eq_true (List.all_eq_true.mp native _ key))

/-! ## One scan of the union

Compare all parent-window publications including a retiring row.
The successor has just one potentially additional height. Validate
that height when it includes this key. A missing additional archive
cannot be bypassed by pointing to a better documented duplicate.
-/

def examine (u : Epoch) (book : SourceHistory.Book) (inventory : Inventory)
    (db : Index) (q : Hash) (h : Nat) : Bool :=
  if typed q ∈ db.journal h then
    inspectAt u book inventory h (db.canonical h) (db.journal h)
  else true

def sweep (u : Epoch) (book : SourceHistory.Book) (inventory : Inventory)
    (db pdb : Index) (ctx : Context) (q : Hash) : Bool :=
  (List.range (min ((prior ctx).height+1) 50001)).all
    (fun d => examine u book inventory db q ((prior ctx).height-d)) &&
  examine u book inventory pdb q ctx.number

def Covered (u : Epoch) (book : SourceHistory.Book) (inventory : Inventory)
    (db : Index) (v : View) (q : Hash) : Prop :=
  ∀ h, h ≤ v.height → v.height-h < 50001 → typed q ∈ db.journal h →
    inspectAt u book inventory h (db.canonical h) (db.journal h) = true

theorem cover_both (reads : Both db pdb ctx q)
    (scan : sweep u book inventory db pdb ctx q = true) :
    Covered u book inventory db (prior ctx) q ∧ Covered u book inventory pdb (selected ctx) q := by
  unfold sweep at scan
  obtain ⟨all,last⟩ := Bool.and_eq_true_iff.mp scan
  have parent : Covered u book inventory db (prior ctx) q := by
    intro i hi age mem
    have off : (prior ctx).height - i ∈ List.range (min ((prior ctx).height+1) 50001) :=
      List.mem_range.mpr (by omega)
    have one : examine u book inventory db q ((prior ctx).height - ((prior ctx).height-i)) =
        true := List.all_eq_true.mp all _ off
    rw [show (prior ctx).height - ((prior ctx).height - i) = i by omega,
      examine,ite_eq_left mem] at one
    exact one
  refine ⟨parent,?_⟩
  intro i hi age mem
  change i ≤ ctx.number at hi
  change ctx.number - i < 50001 at age
  by_cases equal : i = ctx.number
  · subst i
    rw [examine,ite_eq_left mem] at last
    exact last
  · obtain ⟨canon,same⟩ := reads.shared i ((V33.NativeRoute.window _ _).mpr ⟨hi,age⟩).1
      (by omega : i < ctx.number)
    rw [same] at mem
    rw [canon,same]
    refine parent i ?_ ?_ mem
    · change i ≤ ctx.number-1
      omega
    · change ctx.number-1-i < 50001
      omega

theorem audits {view : View}
    (count : db.live (typed q) = total db.journal db.head (typed q))
    (complete : Covered u book inventory db view q) :
    CorePersist.audit u db view (archives book inventory) q = true := by
  unfold CorePersist.audit
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · unfold CorePersist.reconcile
    split
    · exact decide_eq_true count
    · rfl
  · intro d md
    have off := List.mem_range.mp md
    let i := view.height-d
    change CorePersist.rowTest u db (archives book inventory) q i = true
    unfold CorePersist.rowTest
    split
    · rename_i mem
      have rowOK := complete i (Nat.sub_le _ _) (by unfold i; omega) mem
      obtain ⟨hdr,z,_,found,get,checked⟩ := inspected rowOK
      obtain ⟨_,aligned,seen⟩ := cell_sound (db := db) found checked mem
      rw [get]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true aligned,seen⟩
    · rfl

/-! ## The shared publication

Compare the whole raw tag vector with the native transaction projection
before deduplication. Payloads can be absent on the current visit.
-/

def ordered (book : SourceHistory.Book) (a : SourceHistory.Record)
    (inventory : Inventory) : Bool :=
  match restore inventory a.current.block.source with
  | none => false
  | some z => decide ((book.raw a.current.block.source).map (List.map Prod.snd) = some (tags z.v))

theorem locate_source (p : Parent bits env book a db ctx q)
    (found : restore inventory a.current.block.source = some arc)
    (order : ordered book a inventory = true) :
    ∃ i x, AtSlot arc.v i x ∧ rank arc.v i = a.ordinal ∧ x.tag = typed q := by
  have choice := p.chosen
  unfold SourceHistory.chosen at choice
  have picked := of_decide_eq_true choice
  obtain ⟨packets,raw,slot⟩ := Option.bind_eq_some_iff.mp picked
  rw [ordered,found] at order
  change decide ((book.raw a.current.block.source).map (List.map Prod.snd) =
    some (tags arc.v)) = true at order
  have agree := of_decide_eq_true order
  rw [raw,Option.map_some] at agree
  apply ranked (visit := arc.v) (j := a.ordinal) (tag := typed q)
  rewrite [← Option.some.inj agree,List.getElem?_map,slot]
  rfl

/-- PrefixAt at an actual visit needs separate contemporary handler,
record and lookup evidence in addition to coverage by the final tip. -/
def prefixReads (u : Epoch) (arc : Archive) : Prop :=
  arc.v.e.handler = true ∧ arc.v.e.store = true ∧
    arc.v.e.record = some ⟨u.notice.target.height,u.notice.hash⟩ ∧
    arc.v.e.lookup u.notice.hash = some u.notice.target

theorem prefix_at (account : Account u db h arc) (snap : prefixReads u arc) :
    CorePersist.PrefixAt arc.v.e := by
  obtain ⟨_,_,_,_,le,ancestor,_⟩ := account
  obtain ⟨handler,storage,recd,lookup⟩ := snap
  exact ⟨handler,storage,⟨u.notice.target.height,u.notice.hash⟩,recd,le,
    u.notice.target,lookup,rfl,ancestor⟩

def EvidenceAt (u : Epoch) (arc : Archive) (i : Nat) (x : Claim) : Prop :=
  (arc.v.e.status.unchecked = false ∧ Earlier arc.v arc.events i x) ∨
  (arc.v.e.status.unchecked = true ∧ arc.v.e.status.indexed = true ∧
    arc.v.e.status.carrier = true ∧
    u.notice.target.ancestors[arc.v.e.index.height]? = some arc.v.e.index.id ∧
    (prefixReads u arc → CorePersist.PrefixAt arc.v.e))

theorem classify {i : Nat} {x : Claim}
    (account : Account u db h arc) (occ : AtSlot arc.v i x) : EvidenceAt u arc i x := by
  have contemporary := prefix_at account
  obtain ⟨_,_,_,_,_,ancestor,_,all⟩ := account
  rcases all i x occ with earlier | ⟨pending,idx,carrier⟩
  · exact .inl earlier
  · exact .inr ⟨pending,idx,carrier,ancestor,contemporary⟩

def Exact (u : Epoch) (book : SourceHistory.Book) (a : SourceHistory.Record)
    (inventory : Inventory) (db pdb : Index) (q : Hash) : Prop :=
  let n := a.current.block.height
  ∃ z i x, archives book inventory n = some z ∧
    z.v.hash = a.current.block.source ∧ z.v.e.index.height = a.current.block.coreHeight ∧
    inventory z.v.hash = some (z.v,z.initial,z.events) ∧
    AtSlot z.v i x ∧ rank z.v i = a.ordinal ∧ x.tag = typed q ∧
    SourceDecision.packet book a = some (a.wire,x.tag) ∧
    db.journal n = a.current.block.row ∧ pdb.journal n = db.journal n ∧
    typed q ∈ db.journal n ∧ typed q ∈ pdb.journal n ∧
    Account u db n z ∧ Account u pdb n z ∧ EvidenceAt u z i x

theorem shared_row (p : Parent bits env book a db ctx q)
    (reads : Both db pdb ctx q) :
    pdb.canonical a.current.block.height = db.canonical a.current.block.height ∧
    pdb.journal a.current.block.height = db.journal a.current.block.height := by
  apply reads.shared
  · rw [p.level]
    unfold start
    split <;> omega
  · rw [p.level]
    exact Nat.lt_succ_self _

theorem exact_source (p : Parent bits env book a db ctx q)
    (reads : Both db pdb ctx q) (ack : CorePersist.confirmed u) (base : u.notice.first = env.first)
    (windows : sweep u book inventory db pdb ctx q = true)
    (order : ordered book a inventory = true) :
    Exact u book a inventory db pdb q := by
  let n := a.current.block.height
  have head : (prior ctx).height = n := by
    change ctx.number - 1 = a.current.block.height
    rw [p.level,Nat.add_sub_cancel]
  have mem : typed q ∈ db.journal n := by
    change typed q ∈ db.journal a.current.block.height
    rw [p.journal]
    exact p.key
  have tests := (cover_both reads windows).1 n head.symm.le (by rw [head]; omega) mem
  obtain ⟨hdr,z,header,found,archive,checked⟩ := inspected tests
  have index : n-1 = a.current.parentIndex := by
    change a.current.block.height - 1 = _
    rw [p.header.level,Nat.add_sub_cancel]
  rw [index] at header
  have eq := Option.some.inj (header.symm.trans p.header.found)
  have src : hdr.source = a.current.block.source := congrArg SourceHistory.Header.source eq
  obtain ⟨hash,ok,_⟩ := cell_sound (db := db) found checked mem
  have parentAccount := CorePersist.account ack ok
  have pair : pdb.canonical n = db.canonical n ∧ pdb.journal n = db.journal n := shared_row p reads
  have mem' : typed q ∈ pdb.journal n := by rw [pair.2]; exact mem
  have provider : CorePersist.aligned u pdb n z := by
    have also : matchesRow u n hdr z (pdb.canonical n) (pdb.journal n) = true := by
      rw [pair.1,pair.2]
      exact checked
    exact (cell_sound (db := pdb) found also mem').2.1
  have lookup : restore inventory a.current.block.source = some z := by rw [← src]; exact found
  obtain ⟨i,x,occ,rnk,tag⟩ := locate_source p lookup order
  have coreHeight : z.v.e.index.height = a.current.block.coreHeight := by
    have offset : u.notice.first + a.current.block.height = z.v.e.index.height + 1 :=
      parentAccount.2.2.1
    rw [base,p.header.level,← Nat.add_assoc] at offset
    rw [p.header.core]
    omega
  refine ⟨z,i,x,archive,hash.trans src,coreHeight,?_,occ,rnk,tag,?_,p.journal,pair.2,
    mem,mem',parentAccount,CorePersist.account ack provider,classify parentAccount occ⟩
  · rw [hash]
    exact (recovered found).1
  · rw [tag]
    have choice := p.chosen
    unfold SourceHistory.chosen at choice
    exact of_decide_eq_true choice

/-- A current verification requires the actual successful process and
a nonempty claim at the same position. An old mark cannot supply it. -/
theorem current_visit {i : Nat} {x : Claim} {disk : Bool}
    (occ : AtSlot arc.v i x)
    (run : CoreOmission.process (CoreOmission.runtime arc.v.e disk) arc.v.ts = none) :
    (x.wire = [] ∧ ¬ CorePersist.Verified x) ∨ CorePersist.Verified x := by
  obtain ⟨t,get,extracted⟩ := occ
  by_cases empty : x.wire = []
  · exact .inl ⟨empty,fun verified => verified.1 empty⟩
  · exact .inr ⟨empty,(CoreOmission.present_checked run (List.mem_of_getElem? get)
      extracted empty).2⟩

/-! ## Forwarding and exact sender

The registered job fixes the two state commitments and output. To
identify the old tuple as well, compare its nine words to the pinned
genesis fields. A hash comparison would not suffice.
-/

open V33.NativeRoute.Finalized (Stored Address fields tuple proofPayload)

def oldOK (b : Bound U) : Bool :=
  decide (AdapterSource.ofStored b.site.old =
    AdapterSource.genesisInfo AdapterSource.releaseRoot)

theorem old_injective (d : Address) (o t n : Stored)
    (eq : AdapterSource.ofStored o = AdapterSource.ofStored t) : o = t := by
  have words : fields o = fields t :=
    (AdapterSource.stored_encodings o).1.symm.trans
      ((congrArg AdapterSource.Info.words eq).trans (AdapterSource.stored_encodings t).1)
  have frame : proveCall d o n = proveCall d t n := by
    simp only [proveCall,proofPayload,tuple,words]
  have read := GuestPublication.read_old d o n
  rw [frame] at read
  exact Option.some.inj (read.symm.trans (GuestPublication.read_old d t n))

theorem exact_old {t : HistoryRead.Runtime} (link : AdapterCommit.linked attempt t = some pkt)
    (b : Bound U) : oldOK b = true ↔ t.old = b.site.old := by
  have old := (AdapterCommit.agree_parts (AdapterCommit.linked_iff.mp link).2.2.2).2.2.2.1
  rw [oldOK,decide_eq_true_eq]
  constructor
  · intro eq
    exact old_injective t.addresses.diamond t.old b.site.old (intoStored t.pending)
      (old.trans eq.symm)
  · intro eq
    rw [← eq]
    exact old

/-- The server's last-proved observation is independent of the fresh
diamond's pre-proof counter. Replay does not consume a marker. -/
structure Forward where
  worker : Bool
  lastProved : Nat
  marker : Option String
  published : Bool
  turn : Turn
  removed : Bool
  sent : Bool

def Forward.mode (f : Forward) (b : Bound U) :=
  requestMode f.worker b.app.id.toNat f.lastProved f.marker

def Forward.permit (f : Forward) (b : Bound U) : Bool :=
  f.worker && (decide (b.app.id.toNat ≤ f.lastProved) || (f.marker.isSome && f.removed)) && f.sent

def queryFor (f : Forward) (b : Bound U) (ev : Evidence D)
    (d : Deployment) (pdb : Index) : CorePersist.Query :=
  ⟨ev.provider,d,pdb,(selection b).ctx,f.mode b,f.published,f.turn,f.removed,f.sent⟩

theorem permit_iff (f : Forward) (b : Bound U) :
    f.permit b = true ↔ f.mode b ≠ .stop ∧
      (f.mode b = .replay ∨ f.removed = true) ∧ f.sent = true := by
  unfold Forward.permit Forward.mode requestMode
  cases f.worker with
  | false => simp
  | true =>
    by_cases behind : f.lastProved < b.app.id.toNat
    · have no := Nat.not_le.mpr behind
      cases f.marker <;> simp [behind,no]
    · have le := Nat.le_of_not_gt behind
      simp [behind,le]

def forwarded (f : Forward) (b : Bound U) (ev : Evidence D)
    (d : Deployment) (pdb : Index) : Bool :=
  ReleaseFailureSource.settles b ev.provider d pdb (selection b).ctx (f.mode b)
    f.published f.turn f.removed f.sent

theorem forwarding (f : Forward) (b : Bound U) (ev : Evidence D) (d : Deployment)
    (pdb : Index) (cfg : Configured ev.provider d (selected (selection b).ctx))
    (nz : d.diamond ≠ 0) (reg : ReleaseDebits.registered (selection b) = true)
    (reads : Both (selection b).db pdb (selection b).ctx (receiptId (selection b).batch)) :
    forwarded f b ev d pdb = true ↔ f.permit b = true := by
  obtain ⟨nonzero,active,_⟩ := (ReleaseDebits.registered_iff (selection b)).mp reg
  rw [forwarded,ReleaseFailureSource.settles_iff,permit_iff]
  constructor
  · rintro ⟨⟨⟨mode,_⟩,removed⟩,sent,_⟩
    exact ⟨mode,removed,sent⟩
  · rintro ⟨mode,removed,sent⟩
    exact ⟨⟨⟨mode,cfg,nonzero,active,reads.providerHit⟩,removed⟩,sent,nz,reg⟩

/-- The query and both books are computed. There is no settles,
certificate, aligned, OnRecord or audit hypothesis. -/
theorem certify {f : Forward} {d : Deployment}
    (cfg : Configured ev.provider d (selected (selection b).ctx))
    (nz : d.diamond ≠ 0) (reg : ReleaseDebits.registered (selection b) = true)
    (reads : Both (selection b).db pdb (selection b).ctx (receiptId (selection b).batch))
    (permit : f.permit b = true) (epoch : epochOK u = true)
    (scan : sweep u book inventory (selection b).db pdb (selection b).ctx
      (receiptId (selection b).batch) = true) :
    CorePersist.certificate b (queryFor f b ev d pdb) u
      (archives book inventory) (archives book inventory) = true := by
  have pass := (forwarding f b ev d pdb cfg nz reg reads).mpr permit
  obtain ⟨parent,provider⟩ := cover_both reads scan
  unfold CorePersist.certificate
  exact Bool.and_eq_true_iff.mpr ⟨pass,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (epoch_sound epoch),Bool.and_eq_true_iff.mpr
      ⟨audits reads.providerCount provider,audits reads.parentCount parent⟩⟩⟩

/-- SourceWire.occurrence determines the mixed position and the journal
offset. The latter includes all ordinary keys, followed by only the
preceding receipts. No identification with a Core ordinal is made. -/
def Positions (frame : SourceWire.Frame) (es : List Buf) (q : Hash) : Prop :=
  ∃ left right, SourceWire.entries frame = left ++ typed q :: right ∧
    (SourceWire.entries frame)[left.length]? = some (typed q) ∧
    es = SourceWire.ordinary (SourceWire.entries frame) ++
      (SourceWire.receipts left ++ typed q :: SourceWire.receipts right) ∧
    es[(SourceWire.ordinary (SourceWire.entries frame)).length +
      (SourceWire.receipts left).length]? = some (typed q)

theorem position {frame : SourceWire.Frame} {es left right : List Buf}
    (split : SourceWire.entries frame = left ++ typed q :: right)
    (mixed : (SourceWire.entries frame)[left.length]? = some (typed q))
    (order : es = SourceWire.ordinary (SourceWire.entries frame) ++
      (SourceWire.receipts left ++ typed q :: SourceWire.receipts right)) :
    Positions frame es q := by
  refine ⟨left,right,split,mixed,order,?_⟩
  let before := SourceWire.ordinary (SourceWire.entries frame) ++ SourceWire.receipts left
  have len : before.length = (SourceWire.ordinary (SourceWire.entries frame)).length +
      (SourceWire.receipts left).length := List.length_append
  have row : es = before ++ typed q :: SourceWire.receipts right := by
    exact order.trans (List.append_assoc _ _ _).symm
  rewrite [← len,row,List.getElem?_append_right (Nat.le_refl before.length),Nat.sub_self]
  rfl

/-! ## The selected read and the settlement result -/

variable {f : Forward}

/-- A persisted record may supply two reads without a new verified
transaction at the selected height. This statement names the same
witness at h on both sides, in addition to the two general conclusions
of settlement_sources, which by themselves need not pick that witness. -/
def Sources (u : Epoch) (book : SourceHistory.Book) (a : SourceHistory.Record)
    (inventory : Inventory) (db pdb : Index) (ctx : Context) (q : Hash) : Prop :=
  CorePersist.publishable u.notice ∧ u.postIBD = true ∧
  u.received = some (CorePersist.payload u.notice) ∧ q ≠ V33.NativeRoute.zero ∧
  CorePersist.OnRecord u pdb (selected ctx) (archives book inventory) q ∧
  CorePersist.OnRecord u db (prior ctx) (archives book inventory) q ∧
  Exact u book a inventory db pdb q

theorem sources {d : Deployment}
    (p : Parent bits env book a (selection b).db (selection b).ctx (receiptId (selection b).batch))
    (cfg : Configured ev.provider d (selected (selection b).ctx))
    (nz : d.diamond ≠ 0) (reg : ReleaseDebits.registered (selection b) = true)
    (reads : Both (selection b).db pdb (selection b).ctx (receiptId (selection b).batch))
    (permit : f.permit b = true) (epoch : sameEpoch env u = true)
    (scan : sweep u book inventory (selection b).db pdb (selection b).ctx
      (receiptId (selection b).batch) = true)
    (order : ordered book a inventory = true) :
    Sources u book a inventory (selection b).db pdb (selection b).ctx
      (receiptId (selection b).batch) := by
  unfold sameEpoch at epoch
  obtain ⟨base,seen⟩ := Bool.and_eq_true_iff.mp epoch
  have cert := certify (ev := ev) (b := b) cfg nz reg reads permit seen scan
  obtain ⟨published,done,got,id,provider,parent⟩ :=
    CorePersist.settlement_sources b (queryFor f b ev d pdb) u
      (archives book inventory) (archives book inventory) cert
  exact ⟨published,done,got,id,provider,parent,
    exact_source p reads (epoch_sound seen) (of_decide_eq_true base) scan order⟩

section Settlement
variable [DecidableEq U]

theorem positions_both
    (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev = some (v,c,db,row))
    (reads : Both (selection b).db pdb (selection b).ctx (receiptId (selection b).batch)) :
    let n := a.current.block.height
    let id := receiptId (selection b).batch
    Positions v.frame ((selection b).db.journal n) id ∧
    Positions v.frame (pdb.journal n) id := by
  intro n id
  obtain ⟨parsed,old⟩ := SourceWire.check_iff.mp wire
  have live := (SourceDecision.check_iff.mp old).2.1
  have p := recover_parent live
  have same : (atHistory b m ev).batch = (selection b).batch :=
    OuterSource.batch_at (selection b) (OuterSource.program b m) ev.journal
  have frame := SourceWire.occurrence wire
  dsimp only at frame
  rw [same] at frame
  obtain ⟨_,left,right,split,mixed,_,order,_⟩ := frame
  have shape : db.journal n = a.current.block.row :=
    (SourceWire.receipt parsed live).2.2.2.2.1.symm.trans (SourceWire.split_exact parsed).2.2
  have cpu : (selection b).db.journal n = db.journal n := p.journal.trans shape.symm
  have ext : pdb.journal n = db.journal n := (shared_row p reads).2.trans cpu
  rw [cpu,ext]
  have atRow := position (frame := v.frame) (q := id) split mixed order
  exact ⟨atRow,atRow⟩

/-- Main direction. Inputs are the checked commit and the recorded
positive proof transition, the independent provider observations plus
completion, forwarding facts, finality receipt and raw history tests.
There is no external interpretation of a callback as a hit. -/
theorem from_transition (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt)
    (raw : SourceReads.collect obs = some c) (xs : Calls) (kept : Bool)
    (advanced : let s := committed attempt.setup pkt
      finalProof s (action b m ev c xs row.observed.call s) kept = some (setVerified s 1))
    (old : oldOK b = true)
    (provider : SourceReads.collect pobs = some pc)
    (follow : successor fork env book a next other (selection b).ctx pc = true)
    (ys : Calls) (completed : (SourceReads.query pc (selected (selection b).ctx)
      (typed (receiptId (selection b).batch)) ys).isSome = true)
    (permit : f.permit b = true) (epoch : sameEpoch env u = true)
    (scan : sweep u book inventory (selection b).db pc.index (selection b).ctx
      (receiptId (selection b).batch) = true)
    (order : ordered book a inventory = true) :
    let i := selection b
    let t := row.observed.call
    let id := receiptId i.batch
    let n := a.current.block.height
    let s := committed attempt.setup pkt
    kept = true ∧ commitState attempt = some s ∧ s.view.committed = 1 ∧
    s.view.verified = 0 ∧ wide t.pending.number = 1 ∧
    t.calldata = proveCall t.addresses.diamond b.site.old (intoStored b.site.pending) ∧
    SourceReads.parentQuery c b m ev xs = some true ∧
    SourceReads.query pc (selected i.ctx) (typed id) ys = some true ∧
    next.current.block.height = i.ctx.number ∧ next.current.block.predecessor = i.ctx.parent ∧
    next.current.block.nevm = i.ctx.block ∧
    forwarded f b ev t.addresses pc.index = true ∧
    Positions v.frame (i.db.journal n) id ∧ Positions v.frame (pc.index.journal n) id ∧
    Sources u book a inventory i.db pc.index i.ctx id := by
  intro i t id n s
  obtain ⟨survived,wire⟩ := (advanced_iff width parsed live link raw xs kept).mp advanced
  have check := (SourceWire.check_iff.mp wire).2
  rw [SourceDecision.check_eq] at check
  obtain ⟨state,count,initial,one,_⟩ := AdapterCommit.commit_to_prove width parsed live link xs
  have p := recover_parent live
  have reads := both_reads p follow
  obtain ⟨height,parent,block,_⟩ := successive p follow
  obtain ⟨config,nz,reg,calldata⟩ := registration width wire
  obtain ⟨left,right⟩ := positions_both wire reads
  have sent := (forwarding f b ev t.addresses pc.index config nz reg reads).mpr permit
  exact ⟨survived,state,count,initial,one,calldata.mpr ((exact_old link b).mp old),
    (SourceReads.witnessed check).2.2,provider_answer reads provider completed,
    height,parent,block,sent,left,right,sources (ev := ev) (b := b) p config nz reg reads permit epoch scan order⟩

/-- Forward construction of the positive transition used above.
Only callback completion is checked by SourceWire.check. -/
theorem from_call (width : 32 ≤ bits)
    (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev = some (v,c,db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt) (kept : Bool) :
    let s := committed attempt.setup pkt
    finalProof s (action b m ev c xs row.observed.call s) kept =
      some (if kept then setVerified s 1 else s) := by
  intro s
  obtain ⟨parsed,read⟩ := SourceWire.check_iff.mp wire
  rw [SourceDecision.check_eq] at read
  obtain ⟨raw,live,_⟩ := SourceReads.check_iff.mp read
  cases kept with
  | false => rfl
  | true => exact (advanced_iff width parsed live link raw xs true).mpr ⟨rfl,wire⟩

/-- A surviving proof can later lose its batch. The same request bytes
reach the upper-counter guard despite the cached digest still matching. -/
theorem later_rollback (width : 32 ≤ bits)
    (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev = some (v,c,db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt)
    (op : Address) (role : attempt.setup.roles attempt.setup.diamond .revertBatch op = true) :
    let t := row.observed.call
    let s := committed attempt.setup pkt
    let afterProof := setVerified s 1
    let rolled := AdapterCommit.reduceTo afterProof 0
    finalProof s (action b m ev c xs t s) true = some afterProof ∧
    AdapterCommit.revertThrough attempt.setup op afterProof 0 = (true,rolled) ∧
    rolled.view.verified = 0 ∧ rolled.view.committed = 0 ∧
    rolled.view.cached 1 = (AdapterSource.ofStored (intoStored t.pending)).digest ∧
    AdapterSource.site rolled.view t = .stopped .aboveCommitted := by
  intro t s afterProof rolled
  obtain ⟨reverted,stale,blocked⟩ := AdapterCommit.stale_replay link true op role
  obtain ⟨zero,count,_⟩ := AdapterCommit.reduce_zero afterProof
  have live := (SourceDecision.check_iff.mp (SourceWire.check_iff.mp wire).2).2.1
  have payload : t.calldata = proveCall t.addresses.diamond t.old (intoStored t.pending) :=
    (HistoryRead.batch (SourceDecision.binding live).2.2.1).2.2.2.2.2.2.2.1
  refine ⟨from_call width wire link true,reverted,zero,count,stale,?_⟩
  rewrite [AdapterSource.site,payload]
  exact blocked

/-! ## The existing diagnostic cannot witness this batch

The request number is read from the batch check. The proof number
is also read directly from the last launch header. Even allowing
different proof files or different terminal outputs, the entire
checked diagnostic frame list cannot be used for the direct first
batch at this pin.
-/

theorem diagnostic_id (width : 32 ≤ bits)
    (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev = some (v,c,db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt) :
    row.observed.call.requestId ≠ TerminalReturn.testBatch ∧
    row.observed.call.proofId ≠ TerminalReturn.testBatch := by
  obtain ⟨parsed,check⟩ := SourceWire.check_iff.mp wire
  have live := (SourceDecision.check_iff.mp check).2.1
  obtain ⟨_,proof,req,_⟩ := HistoryRead.batch (SourceDecision.binding live).2.2.1
  have one := (AdapterCommit.commit_to_prove width parsed live link xs).2.2.2.1
  have diff : row.observed.call.requestId ≠ TerminalReturn.testBatch := by
    intro h
    have bound := (congrArg wide (h.symm.trans req)).trans one
    exact (by decide : wide TerminalReturn.testBatch ≠ 1) bound
  exact ⟨diff,fun h => diff (proof.symm.trans h)⟩

open WorkStops.CPU in
private theorem frame_head {α : Type} {n : BitVec 64} {bs : Buf} {fs : List Buf}
    {ls : List NativeChain.Layer} {cs : List (Matches.Capture α)}
    (chk : HistoryRead.framesOK n (bs :: fs) ls cs = true) :
    SourceReadback.frameId bs = some n := by
  cases ls <;> cases cs <;> try contradiction
  exact SourceReadback.launch_id (Bool.and_eq_true_iff.mp chk).1

theorem diagnostic_frames {α : Type} {bundle : TerminalReturn.Bundle}
    {scope : TerminalReturn.Scope α} {y : TerminalReturn.Success α}
    {w : Buf} {batch : V33.Guest.Batch} (width : 32 ≤ bits)
    (wire : SourceWire.check fork r bits env book a obs xs log qs b m ev = some (v,c,db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt)
    (ran : TerminalReturn.evaluate w batch bundle scope = some y) :
    row.observed.frames ≠ bundle.history.frames := by
  intro same
  have seen := (SourceDecision.instance_id (SourceWire.check_iff.mp wire).2).1
  rw [same] at seen
  have check := TerminalReturn.checked ran
  have fs := check.frames
  have batchEq := (TerminalReturn.paired check.input).1.join.1
  apply (diagnostic_id width wire link).2
  cases pos : bundle.history.frames.reverse with
  | nil => rw [pos] at seen; contradiction
  | cons bs tail =>
    rw [pos] at fs seen
    have first : SourceReadback.frameId bs = some row.observed.call.proofId := seen
    exact (Option.some.inj (first.symm.trans (frame_head fs))).trans batchEq

end Settlement

/-! ## Comparing actual sidecars

A historical status can be backed by a verified transaction whose
auxiliary bytes differ from the release bytes. Re-read the selected
output of the transaction at the physical ordinal in that visit.
This does not synthesize a sidecar from the tag or the index.
-/

def sidecar (v : Visit) (i : Nat) : Option Buf := do
  let t ← v.ts[i]?
  let out ← CoreOmission.pick t.outputs
  some out.1.aux

theorem sidecar_at {visit : Visit} {i : Nat} {x : Claim} (occ : AtSlot visit i x) :
    sidecar visit i = some x.wire := by
  obtain ⟨t,get,ext⟩ := occ
  unfold CoreOmission.extracted at ext
  split at ext
  · obtain ⟨pair,ok,eq⟩ := Option.map_eq_some_iff.mp ext
    unfold CoreOmission.decodeTx at ok
    obtain ⟨⟨out,stray⟩,picked,body⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_data,_,pkt⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨⟨kind,hash⟩,_,finish⟩ := Option.bind_eq_some_iff.mp pkt
    have result : ((⟨kind,CoreOmission.asClaim t.txid hash out.aux t.path⟩ :
        CoreOmission.Payload),stray) = pair := Option.some.inj finish
    have raw : CoreOmission.asClaim t.txid hash out.aux t.path = x :=
      congrArg CoreOmission.Payload.row ((congrArg Prod.fst result).trans eq)
    rw [← raw,CoreOmission.wire_eq]
    simp only [sidecar,get,picked,Option.bind_eq_bind,Option.bind_some]
  · contradiction

/-- The third case is a byte comparison failure even if the
transaction ID and the entire key match. An old Verified witness
rules out the first case only. -/
def CompareBody (v : Visit) (i : Nat) (x : Claim) (w carrier result : Buf) : Prop :=
  (sidecar v i = some [] ∧ ¬ CorePersist.Verified x) ∨
  (sidecar v i = some w ∧ CorePersist.Verified x ∧
    CoreResult.check x.path w carrier = true ∧
    CoreResult.sysnat true true x.path w = some result) ∨
  (∃ actual, sidecar v i = some actual ∧ actual ≠ [] ∧ actual ≠ w ∧
    CoreResult.check x.path actual carrier = true)

theorem compare_body [DecidableEq U] {visit : Visit} {i : Nat} {x : Claim}
    (width : 32 ≤ bits)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (occ : AtSlot visit i x) (tag : x.tag = typed (receiptId (selection b).batch))
    (evidence : (x.wire = [] ∧ ¬ CorePersist.Verified x) ∨ CorePersist.Verified x) :
    CompareBody visit i x a.wire (typed (receiptId (selection b).batch)) row.observed.call.core := by
  have seen := sidecar_at occ
  rcases evidence with empty | verified
  · exact .inl ⟨seen.trans (congrArg some empty.1),empty.2⟩
  have pass := (CoreResult.checked_iff x.path x.wire x.tag).mpr verified.2
  rw [tag] at pass
  by_cases same : x.wire = a.wire
  · rw [same] at pass
    refine .inr (.inl ⟨seen.trans (congrArg some same),verified,pass,?_⟩)
    obtain ⟨bytes,returned,_⟩ := SourceDecision.binding live
    have copied := (ReleaseStream.returned_bytes width env.bad bytes.reader).1
    rw [verified.2.1,CoreResult.returned width env.bad,copied,bytes.value,returned]
  · exact .inr (.inr ⟨x.wire,seen,verified.1,same,pass⟩)

/-- Specialize the common occurrence, retaining the actual older
event and reading its bytes. Even on a pending row the physical
position is fixed. No new transaction is inferred on either branch. -/
theorem source_bodies [DecidableEq U]
    (width : 32 ≤ bits)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (src : Sources u book a inventory (selection b).db pdb (selection b).ctx
      (receiptId (selection b).batch)) :
    let tag := typed (receiptId (selection b).batch)
    let result := row.observed.call.core
    ∃ z i x, archives book inventory a.current.block.height = some z ∧
      AtSlot z.v i x ∧ rank z.v i = a.ordinal ∧ x.tag = tag ∧
      (∀ disk, CoreOmission.process (CoreOmission.runtime z.v.e disk) z.v.ts = none →
        CompareBody z.v i x a.wire tag result) ∧
      ((z.v.e.status.unchecked = false ∧
        ∃ old method tailOK st y, CorePersist.IndexEvent.call old method tailOK ∈ z.events ∧
          old.key = z.v.key ∧ CorePersist.put old tailOK (CorePersist.route old method) = some st ∧
          CoreOmission.prior st = true ∧ AtSlot old i y ∧ rank old i = a.ordinal ∧
          y.txid = x.txid ∧ y.tag = tag ∧ CorePersist.Verified y ∧
          CompareBody old i y a.wire tag result) ∨
       (z.v.e.status.unchecked = true ∧ z.v.e.status.indexed = true ∧
        z.v.e.status.carrier = true ∧
        u.notice.target.ancestors[z.v.e.index.height]? = some z.v.e.index.id ∧
        (prefixReads u z → CorePersist.PrefixAt z.v.e))) := by
  intro tag result
  obtain ⟨_,_,_,_,_,_,z,i,x,lookup,_,_,_,slot,ordinal,same,_,_,_,_,_,_,_,checked⟩ := src
  refine ⟨z,i,x,lookup,slot,ordinal,same,?_,?_⟩
  · intro disk run
    exact compare_body width live slot same (current_visit slot run)
  · rcases checked with ⟨clear,history⟩ | pending
    · obtain ⟨old,method,t,st,y,event,key,write,priorOK,atOld,ord,tx,oldTag,ok⟩ :=
        earlier_rank ordinal history
      exact .inl ⟨clear,old,method,t,st,y,event,key,write,priorOK,atOld,ord,tx,
        oldTag.trans same,ok,compare_body width live atOld (oldTag.trans same) (.inr ok)⟩
    · exact .inr pending

/-! ## Refusal, missing evidence and retention -/

/-- A failure to bind a proven first commit cannot undo its writes.
Distinguish role refusal from disagreement with the call. -/
theorem commit_cases (a : Attempt) (t : HistoryRead.Runtime) :
    (AdapterCommit.setupOK a.setup = false ∧ commitState a = none ∧
      AdapterCommit.linked a t = none) ∨
    (AdapterCommit.outcomeOf a = .unknown ∧ commitState a = none ∧
      AdapterCommit.linked a t = none) ∨
    (∃ why, AdapterCommit.outcomeOf a = .failed why ∧
      commitState a = some (AdapterCommit.freshStore a.setup) ∧
      AdapterCommit.linked a t = none) ∨
    (∃ p, AdapterCommit.outcomeOf a = .applied p ∧
      commitState a = some (committed a.setup p) ∧
      ((AdapterCommit.proverOK a = false ∧ AdapterCommit.linked a t = none) ∨
       (AdapterCommit.proverOK a = true ∧ AdapterCommit.agree a.setup t p = false ∧
         AdapterCommit.linked a t = none) ∨ AdapterCommit.linked a t = some p)) := by
  by_cases init : AdapterCommit.setupOK a.setup = true
  · right
    cases outcome : AdapterCommit.outcomeOf a with
    | unknown =>
      left
      refine ⟨rfl,?_,?_⟩
      · rewrite [commitState,AdapterCommit.initStore,ite_eq_left init,Option.bind_some,outcome]
        rfl
      · rewrite [AdapterCommit.linked,ite_eq_left init,outcome]
        rfl
    | failed why =>
      right
      left
      refine ⟨why,rfl,(AdapterCommit.state_retained init outcome).1,?_⟩
      rewrite [AdapterCommit.linked,ite_eq_left init,outcome]
      rfl
    | applied p =>
      right
      right
      refine ⟨p,rfl,AdapterCommit.state_written init outcome,?_⟩
      cases role : AdapterCommit.proverOK a with
      | false => exact .inl ⟨rfl,(AdapterCommit.role_denied init outcome role t).2⟩
      | true =>
        right
        cases same : AdapterCommit.agree a.setup t p with
        | true => exact .inr (AdapterCommit.linked_iff.mpr ⟨init,outcome,role,same⟩)
        | false =>
          refine .inl ⟨rfl,rfl,?_⟩
          rewrite [AdapterCommit.linked,ite_eq_left init,outcome]
          change (if AdapterCommit.proverOK a && AdapterCommit.agree a.setup t p then
            some p else none) = none
          rewrite [role,same]
          rfl
  · left
    refine ⟨Bool.eq_false_iff.mpr init,?_,?_⟩
    · rewrite [commitState,AdapterCommit.initStore,ite_eq_right init]
      rfl
    · rw [AdapterCommit.linked,ite_eq_right init]

/-- No requirement to generate a second transaction at the selected
height. A row without this key leaves the earlier occurrence live. -/
theorem carried_only (p : Parent bits env book a db ctx q)
    (ok : successor fork env book a next other ctx pc = true)
    (absent : typed q ∉ next.current.block.row) :
    V33.NativeRoute.readAt pc.index (selected ctx) (typed q) = some true ∧
    typed q ∉ pc.index.journal ctx.number ∧
    typed q ∈ pc.index.journal (ctx.number-1) ∧
    ∀ k, k ≤ ctx.number → typed q ∈ pc.index.journal k → k < ctx.number := by
  obtain ⟨_,_,_,frame,parsed,rowEq⟩ := successive p ok
  have reads := both_reads p ok
  have missing : typed q ∉ pc.index.journal ctx.number := by
    rw [← rowEq,(SourceWire.split_exact parsed).2.2]
    exact absent
  refine ⟨reads.providerHit,missing,?_,?_⟩
  · rw [p.level,Nat.add_sub_cancel,(shared_row p reads).2,p.journal]
    exact p.key
  · intro k le seen
    by_cases eq : k = ctx.number
    · subst k
      exact (missing seen).elim
    · omega

theorem lost_archive (p : Parent bits env book a db ctx q)
    (lost : restore inventory a.current.block.source = none) :
    ordered book a inventory = false ∧ ¬ Exact u book a inventory db pdb q := by
  constructor
  · rewrite [ordered,lost]
    rfl
  · rintro ⟨z,_,_,archive,_⟩
    have head := p.header.found
    have index : a.current.block.height-1 = a.current.parentIndex := by
      rw [p.header.level,Nat.add_sub_cancel]
    rw [archives,index,head,Option.bind_some] at archive
    change restore inventory a.current.block.source = some z at archive
    rw [lost] at archive
    contradiction

theorem negative_proof [DecidableEq U] (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt) (xs : Calls) :
    let s := committed attempt.setup pkt
    let result := action b m ev c xs row.observed.call s
    (SourceReads.parentQuery c b m ev xs = none → finalProof s result true = none) ∧
    (SourceReads.parentQuery c b m ev xs = some false → finalProof s result true = some s) ∧
    finalProof s result false = some s := by
  intro s result
  have eq := transition width parsed live link xs true
  refine ⟨?_,?_,rfl⟩
  · intro missing
    rewrite [eq,missing]
    rfl
  · intro refused
    rewrite [eq,refused]
    rfl

/-- A complete split *after* the recorded positive proof transition.
An absent or adverse provider transcript stays visible. None of the
unlinked branches changes the observed transition or erases the trial.
The final alternative additionally identifies the earlier source body
or retains a pending carrier via source_bodies. -/
theorem alternatives [DecidableEq U] (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db,row))
    (link : AdapterCommit.linked attempt row.observed.call = some pkt)
    (raw : SourceReads.collect obs = some c) (xs : Calls) (kept : Bool)
    (advanced : let s := committed attempt.setup pkt
      finalProof s (action b m ev c xs row.observed.call s) kept = some (setVerified s 1))
    (pobs : Observations) (ys : Calls) (next : SourceHistory.Record)
    (other : SourceWire.Request) (f : Forward) (u : Epoch) (inventory : Inventory) :
    let i := selection b
    let t := row.observed.call
    let id := receiptId i.batch
    kept = true ∧ SourceReads.parentQuery c b m ev xs = some true ∧
    ((t.calldata ≠ proveCall t.addresses.diamond b.site.old (intoStored b.site.pending)) ∨
     SourceReads.collect pobs = none ∨
     ∃ pc, SourceReads.collect pobs = some pc ∧
       (successor fork env book a next other i.ctx pc = false ∨
        SourceReads.query pc (selected i.ctx) (typed id) ys = none ∨
        SourceReads.query pc (selected i.ctx) (typed id) ys = some false ∨
        (f.permit b = false ∧ forwarded f b ev t.addresses pc.index = false) ∨
        sameEpoch env u = false ∨
        restore inventory a.current.block.source = none ∨
        sweep u book inventory i.db pc.index i.ctx id = false ∨
        ordered book a inventory = false ∨
        (SourceReads.query pc (selected i.ctx) (typed id) ys = some true ∧
         forwarded f b ev t.addresses pc.index = true ∧
         Sources u book a inventory i.db pc.index i.ctx id))) := by
  intro i t id
  obtain ⟨survived,wire⟩ := (advanced_iff width parsed live link raw xs kept).mp advanced
  have check := (SourceWire.check_iff.mp wire).2
  rw [SourceDecision.check_eq] at check
  refine ⟨survived,(SourceReads.witnessed check).2.2,?_⟩
  obtain ⟨config,nz,reg,call⟩ := registration width wire
  by_cases old : oldOK b = true
  · right
    cases provider : SourceReads.collect pobs with
    | none => exact .inl rfl
    | some pc =>
      refine .inr ⟨pc,rfl,?_⟩
      cases follow : successor fork env book a next other i.ctx pc with
      | false => exact .inl rfl
      | true =>
        right
        cases response : SourceReads.query pc (selected i.ctx) (typed id) ys with
        | none => exact .inl rfl
        | some ans =>
          right
          cases ans with
          | false => exact .inl rfl
          | true =>
            right
            have p := recover_parent live
            have reads := both_reads p follow
            have sent := forwarding f b ev t.addresses pc.index config nz reg reads
            cases permit : f.permit b with
            | false =>
              left
              exact ⟨rfl,Bool.eq_false_iff.mpr (fun h =>
                Bool.false_ne_true (permit.symm.trans (sent.mp h)))⟩
            | true =>
              right
              cases epoch : sameEpoch env u with
              | false => exact .inl rfl
              | true =>
                right
                cases found : restore inventory a.current.block.source with
                | none => exact .inl rfl
                | some arc =>
                  right
                  cases scan : sweep u book inventory i.db pc.index i.ctx id with
                  | false => exact .inl rfl
                  | true =>
                    right
                    cases order : ordered book a inventory with
                    | false => exact .inl rfl
                    | true =>
                      exact .inr ⟨rfl,sent.mpr permit,sources (b := b) (ev := ev)
                        p config nz reg reads permit epoch scan order⟩
  · exact .inl (fun eq => old ((exact_old link b).mpr (call.mp eq)))

/-! ## Specialization to a real post-download connect visit

Apply to the AtSlot and EvidenceAt of Exact, only if this snapshot
is the observation at the call. Compute the outcome with judge.
A pending admission supplies its own authenticated prefix here. It
need not have used the later publication's signed record. No clean
seed is required for this alternative. A persisted stamp below is
the projected write when the tail is reached.
-/

open CoreOmission (connect judge persist clock)

theorem post_ibd {site : CoreOmission.Site} {i : Nat} {x : Claim}
    (occ : AtSlot arc.v i x) (info : EvidenceAt u arc i x)
    (done : arc.v.e.completed = true)
    (atCall : connect arc.v.e true false false = .run site) :
    site = .connect false false ∧
    ((∃ fault, judge arc.v.e site arc.v.ts = .failed fault) ∨
     judge arc.v.e site arc.v.ts = .contextFailed ∨
     judge arc.v.e site arc.v.ts = .incompleteRepair ∨
     judge arc.v.e site arc.v.ts = .uncovered ∨
     ∃ mode, judge arc.v.e site arc.v.ts = .proceed mode ∧
       (CorePersist.Verified x ∨
        (sidecar arc.v i = some [] ∧ ¬ CorePersist.Verified x ∧
         arc.v.e.index.mtp < clock arc.v.e - 7200 ∧
         ((mode = .priorCheck ∧ Earlier arc.v arc.events i x) ∨
          (mode = .pending ∧ CorePersist.PrefixAt arc.v.e ∧
           persist arc.v.e site arc.v.ts (.proceed mode) true = ⟨true,true,true⟩))))) := by
  refine ⟨CoreConnect.live_site done atCall,?_⟩
  cases exit : judge arc.v.e site arc.v.ts with
  | failed why => exact .inl ⟨why,rfl⟩
  | contextFailed => exact .inr (.inl rfl)
  | incompleteRepair => exact .inr (.inr (.inl rfl))
  | uncovered => exact .inr (.inr (.inr (.inl rfl)))
  | proceed mode =>
    refine .inr (.inr (.inr (.inr ⟨mode,rfl,?_⟩)))
    have run := ((CoreOmission.proceed_iff _ _ _ _).mp exit).1
    rcases current_visit occ run with ⟨empty,no⟩ | verified
    · have bytes := (sidecar_at occ).trans (congrArg some empty)
      obtain ⟨t,get,native⟩ := occ
      obtain ⟨age,reason⟩ := CoreConnect.omitted done atCall exit
        (List.mem_of_getElem? get) native empty
      refine .inr ⟨bytes,no,age,?_⟩
      rcases reason with ⟨how,_,_,clear⟩ | ⟨how,_,auth,stamp⟩
      · rcases info with earlier | pending
        · exact .inl ⟨how,earlier.2⟩
        · exact (Bool.false_ne_true (clear.symm.trans pending.1)).elim
      · rw [exit] at stamp
        exact .inr ⟨how,(CoreOmission.authenticated_iff _).mp auth,stamp⟩
    · exact .inl verified

/-! ## Unique physical position, even for duplicate tags -/

private theorem rank_injective {α : Type} (slots : List (Option α)) {i j : Nat} {x y : α}
    (left : slots[i]? = some (some x)) (right : slots[j]? = some (some y))
    (eq : ((slots.take i).filterMap id).length = ((slots.take j).filterMap id).length) :
    i = j := by
  induction slots generalizing i j with
  | nil => simp at left
  | cons head tail ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have value : head = some x := Option.some.inj left
        subst head
        change 0 = ((tail.take j).filterMap id).length + 1 at eq
        omega
    | succ i =>
      cases j with
      | zero =>
        have value : head = some y := Option.some.inj right
        subst head
        change ((tail.take i).filterMap id).length + 1 = 0 at eq
        omega
      | succ j =>
        apply congrArg Nat.succ
        apply ih (i := i) (j := j) left right
        cases head with
        | none => exact eq
        | some a =>
          change ((tail.take i).filterMap id).length + 1 =
            ((tail.take j).filterMap id).length + 1 at eq
          exact Nat.succ.inj eq

theorem unique_rank {visit : Visit} {i j : Nat} {x y : Claim}
    (left : AtSlot visit i x) (right : AtSlot visit j y)
    (same : rank visit i = rank visit j) : i = j ∧ x = y := by
  have eq := rank_injective visit.key.slots (CorePersist.at_key left)
    (CorePersist.at_key right) same
  subst j
  exact ⟨rfl,same_slot left right⟩

/-- Regression checks. A missing transcript is unresolved on
both sides. A fresh request needs a marker. Replay does not. Positions
1 and 3 in the example have equal values and different native ranks. -/
theorem no_calls (c pc : Capture) (b : Bound U) (m : Engine B K A) (ev : Evidence D) :
    SourceReads.parentQuery c b m ev [] = none ∧
    SourceReads.query pc (selected (selection b).ctx)
      (typed (receiptId (selection b).batch)) [] = none := ⟨rfl,rfl⟩

theorem controls :
    let slots : List (Option Nat) := [none,some 7,none,some 7]
    slots[1]? = slots[3]? ∧ ((slots.take 1).filterMap id).length = 0 ∧
    ((slots.take 3).filterMap id).length = 1 ∧
    requestMode true 1 0 none = .stop ∧ requestMode true 1 1 none = .replay ∧
    requestMode false 1 1 none = .stop ∧ wide TerminalReturn.testBatch ≠ 1 := by
  decide

/-!
Source boundary for 0c189d12d43c9d8d3cfb9b9271b44e71c23b0427

* Entry points are from_call, from_transition and alternatives.
  AdapterCommit.linked checks the first direct commit, survival, roles
  and field agreement. The additional oldOK comparison is only for
  equality to the registered sender's full previous tuple. A different
  sender tuple does not change the observed transition. An authorized
  subsequent reduction to zero is handled by later_rollback.
* SourceWire.inspect supplies the staged canonical requests at h and
  h+1. SourceHistory and SourceLiveIndex supply the chronological parent
  and its decoded storage. successor compares one advance with a separate
  selected-head observation. Only its header, widths and retained cells
  are used. The proof for this read concerns the requested key. No
  successor sidecar acceptance or universal provider scan completeness
  follows. The provider observation must actually have this view as head.
  SourceReads.collect and query require the original ordered iterator,
  marker, canonical/freezer, journal and point results at their own times.
  Physical database identity, completeness and stability through each read,
  the activation schedule, authentic fork choice and attachment semantics
  still require evidence. Using an external policy requires the appropriate
  SourceHistory.Interprets bridge. Neither a synthetic book nor an incomplete
  scan establishes those facts.
* For Core (6d0deb02a6d31c14c78779d4f00be7480ecb1747), use honest
  transaction projections after any fills, the unfiltered packet order,
  and a faithful common snapshot for the active visit, its block hash,
  height, lookup identity, pair mapping, ancestor array and status word.
  Supply the actual initial image, all ordered branch, call, write,
  restart, repair and invalidation events of that key and real outcomes.
  The inventory is a lookup into such observations. Hash names alone do
  not establish binding to transaction lists, scripts or sidecar bytes.
  System time, queue and worker observations, the post-IBD latch and
  signed prefix validation are external. The publication and receiver
  observations must be authenticated separately. A prior mark at a
  position can survive a later visit lacking the body. Use post_ibd only
  at a genuine ConnectBlock call with its own snapshot.
* Live deployment, compiler and binary correspondence, storage layout,
  initialization, real role grants, calls and rollback outcomes, FFI,
  the independent sender and actual forwarding, ordering and inclusion
  need external evidence. In particular a read at the selected execution
  block may be later than the act of sending. The checked common context
  alone establishes no causal order, continued canonicality or settlement
  transaction finality. A provider query at another view needs a separate
  history relation. The pinned TerminalReturn diagnostic cannot substitute
  for same-run batch-one execution records.
* These are pointwise statements over existing observations. No trial,
  repeated or stopped attempt, reservation, population, exposure, cost,
  protocol parameter or runtime rule changes. No production execution,
  hash hardness or distributional consequence follows.
-/

#print axioms action
#print axioms rolled_proof
#print axioms changed
#print axioms transition
#print axioms advanced_iff
#print axioms wrong_snapshot
#print axioms registration
#print axioms Parent
#print axioms recover_parent
#print axioms successor
#print axioms successor_fields
#print axioms successive
#print axioms increment
#print axioms carry
#print axioms Both
#print axioms both_reads
#print axioms provider_answer
#print axioms nativeOrder
#print axioms tags
#print axioms rank
#print axioms locate
#print axioms ranked
#print axioms seen_of_mem
#print axioms same_slot
#print axioms earlier_rank
#print axioms Inventory
#print axioms restore
#print axioms archives
#print axioms recovered
#print axioms epochOK
#print axioms sameEpoch
#print axioms epoch_sound
#print axioms wordOK
#print axioms word_fields
#print axioms matchesRow
#print axioms inspectAt
#print axioms inspected
#print axioms cell_sound
#print axioms examine
#print axioms sweep
#print axioms Covered
#print axioms cover_both
#print axioms audits
#print axioms ordered
#print axioms locate_source
#print axioms prefixReads
#print axioms prefix_at
#print axioms EvidenceAt
#print axioms classify
#print axioms Exact
#print axioms shared_row
#print axioms exact_source
#print axioms current_visit
#print axioms oldOK
#print axioms old_injective
#print axioms exact_old
#print axioms Forward
#print axioms Forward.mode
#print axioms Forward.permit
#print axioms queryFor
#print axioms permit_iff
#print axioms forwarded
#print axioms forwarding
#print axioms certify
#print axioms Positions
#print axioms position
#print axioms Sources
#print axioms sources
#print axioms positions_both
#print axioms from_transition
#print axioms from_call
#print axioms later_rollback
#print axioms diagnostic_id
#print axioms frame_head
#print axioms diagnostic_frames
#print axioms sidecar
#print axioms sidecar_at
#print axioms CompareBody
#print axioms compare_body
#print axioms source_bodies
#print axioms commit_cases
#print axioms carried_only
#print axioms lost_archive
#print axioms negative_proof
#print axioms alternatives
#print axioms post_ibd
#print axioms rank_injective
#print axioms unique_rank
#print axioms no_calls
#print axioms controls

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SettlementLink
