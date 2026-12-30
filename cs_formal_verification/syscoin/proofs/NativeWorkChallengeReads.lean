import NativeWorkSuffixProjection

/-!
Preserve the complete reader subsequence of a checked interleaving, including
equal blocks at different positions. Bind the first draw after each Verify
and the terminal memory iterator to the concrete work stream. Later draws
after resets use their recorded seeds and do not extend these runs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ChallengeReads
open RetainedEpilogue.Unified
open VerifierReads (Entry)
open VerifierSuffix (terminal entryReads rawReads rows)
open WorkStops.CPU.Bridge.Sequence.Observed (Capture)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

variable {reader suffix steps : ByteArray} {es : List Entry} {mem : Entry}

open SuffixWire (retain step_reads)

def block (e : Entry) (k : Nat) : HashRead.Block := fun j =>
  Statement.asWord (Statement.result (VerifierReads.seedOf e.row.seed) e.row.lo e.row.hi k j)

/-- Evaluate a block once before reading its eight lanes. -/
def recompute (e : Entry) (k : Nat) := (Statement.advance e.root k).get

theorem recomputes (e : Entry) (k : Nat) : recompute e k = block e k := by
  funext j
  rw [block,Statement.concrete]
  rfl

theorem concrete (e : Entry) (out : e.row.output = e.root.get) (k : Nat) :
    (Statement.advance e.row.post k).get = block e k := by
  have same : (Statement.advance e.row.post k).get =
      (Statement.advance e.root k).get := by
    cases k with
    | zero => exact (FinalizeRead.post_words e.row).trans out
    | succ k => rw [Statement.advance,Statement.advance,FinalizeRead.post_words,out]
  exact same.trans (recomputes e k)

theorem raw (e : Entry) (out : e.row.output = e.root.get) (k : Nat) (hk : k < e.first) :
    (entryReads e)[1+k]? = some
      (.raw (BitVec.ofNat 32 k) (BitVec.ofNat 32 e.first) (block e k)) := by
  have len : k < (rawReads e.first e.padded).length := by simpa [rawReads] using hk
  rw [entryReads,Nat.add_comm 1,List.getElem?_cons_succ,List.getElem?_append_left len,
    VerifierSuffix.raw_at e k hk,concrete e out]

theorem memory (ok : ArchiveReader.decode reader = some (es,mem)) (i : Nat) (hi : i < 43) :
    (terminal es mem)[(es.flatMap entryReads).length + 1 + i]? = some
      (.next (BitVec.ofNat 32 (i%8)) (block mem (i/8))) := by
  obtain ⟨_,_,six,_,_,all⟩ := VerifierReads.accounted (ArchiveReader.decoded ok)
  have output := (all mem (by simp)).2.2.1
  have small : i/8 < mem.first := by omega
  rw [terminal,List.getElem?_append_right (by omega),
    show (es.flatMap entryReads).length + 1 + i - (es.flatMap entryReads).length = i+1 by omega,
    List.getElem?_cons_succ,VerifierSuffix.nextReads,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi),List.getElem_range,VerifierReads.Entry.padded]
  simp only [Option.map_some,VerifierSuffix.blockAt_draw _ _ _ small,concrete mem output]

def atEntry (left : List Entry) := (left.flatMap entryReads).length

/-- The absolute reader offset counts every extra block in preceding
entries. This includes draws with seeds supplied after a reset. -/
theorem position (ok : ArchiveReader.decode reader = some (es,mem))
    (left right : List Entry) (e : Entry) (split : es = left ++ e :: right)
    (k : Nat) (lt : k < e.first) :
    (terminal es mem)[atEntry left + (1+k)]? = some
      (.raw (BitVec.ofNat 32 k) (BitVec.ofNat 32 e.first) (block e k)) := by
  have inside : e ∈ es ++ [mem] := by simp [split]
  have out := ((VerifierReads.accounted (ArchiveReader.decoded ok)).2.2.2.2.2 e inside).2.2.1
  have h := raw e out k lt
  have len := (List.getElem?_eq_some_iff.mp h).choose
  rw [terminal,split,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.append_assoc,
    atEntry,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left len,h]

open VerifierReads (Extra)
open VerifierSuffix (extraReads)

/-- A later draw uses the new recorded starting block. The
stream restarts at index zero. The origin of that seed is a separate
property of the transcript transitions. -/
theorem after_reset (e : Entry) (front back : List Extra) (x : Extra)
    (rest : e.rest = front ++ x :: back) (k : Nat) (lt : k < x.count) :
    (entryReads e)[1 + (e.first + ((front.flatMap extraReads).length + k))]? = some
      (.raw (BitVec.ofNat 32 k) (BitVec.ofNat 32 x.count)
        (Statement.advance (VerifierReads.seedOf x.start) k).get) := by
  have a : (rawReads e.first e.padded).length = e.first := by simp [rawReads]
  have b : (extraReads x).length = x.count := by simp [extraReads,rawReads]
  rw [entryReads,rest,List.flatMap_append,List.flatMap_cons,Nat.add_comm 1,
    List.getElem?_cons_succ,List.getElem?_append_right (by omega),a,
    Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega),extraReads,rawReads,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using lt),List.getElem_range]
  simp only [Option.map_some,VerifierSuffix.blockAt_draw _ _ _ lt]

theorem recorded_reset {w : VerifierSuffix.Window} {as : List TranscriptSteps.Action}
    {input final : NC4.Sidecar.Words}
    (ok : SuffixWire.check reader suffix = some (w,es,mem))
    (replay : TranscriptSteps.check input reader steps = some (as,final))
    (left right : List Entry) (e : Entry) (split : es = left ++ e :: right)
    (front back : List Extra) (x : Extra) (rest : e.rest = front ++ x :: back)
    (k : Nat) (lt : k < x.count) :
    (as.filterMap retain)[atEntry left + (1 + (e.first + ((front.flatMap extraReads).length + k)))]? =
      some (.raw (BitVec.ofNat 32 k) (BitVec.ofNat 32 x.count)
        (List.ofFn (Statement.advance (VerifierReads.seedOf x.start) k).get)) := by
  have h := after_reset e front back x rest k lt
  have len := (List.getElem?_eq_some_iff.mp h).choose
  rw [step_reads ok replay,List.getElem?_map,terminal,split,List.flatMap_append,
    List.flatMap_cons,List.append_assoc,List.append_assoc,atEntry,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left len,h]
  rfl

variable {release : Bool} {buf : V33.Guest.Buf} {files : ReleaseStream.Files}
  {z : CursorEvidence.Recording} {starts : ByteArray} {t : Capture}

/-- The same occurrence supplies the physical verification, the checked
seed and nonce, and every lane of each first-draw block in the interleaving.
The capture and transcript must originate from the same execution for
this equality about files to describe a deployed run. -/
theorem recorded (cert : CursorEvidence.validate release buf files reader steps starts suffix = some z)
    (joined : SuffixProjection.attach t z = true) :
    let observed := z.terminal.cert.actions.filterMap retain
    (∀ left right e, z.entries = left ++ e :: right →
      SuffixProjection.Located t left.length e.row ∧
      ∀ k, k < e.first →
        observed[atEntry left + (1+k)]? = some
          (.raw (BitVec.ofNat 32 k) (BitVec.ofNat 32 e.first) (List.ofFn (block e k)))) ∧
    SuffixProjection.Located t 67 z.memory.row ∧
    ∀ i, i < 43 → observed[atEntry z.entries + 1 + i]? = some
      (.iter (BitVec.ofNat 32 (i%8)) (List.ofFn (block z.memory (i/8)))) := by
  intro observed
  have paired := ((SuffixProjection.attach_iff cert).mp joined).1
  obtain ⟨v,wire,_⟩ := CursorEvidence.accepted cert
  have replay := (TranscriptCertificate.accepted (TerminalChecks.accepted v).1).2
  have data := (SuffixWire.checked wire).2.2.1
  have len := (VerifierReads.accounted (ArchiveReader.decoded data)).1
  unfold observed
  rw [step_reads wire replay]
  refine ⟨?_,?_,?_⟩
  · intro left right e split
    constructor
    · apply SuffixProjection.located paired
      rw [rows,split,List.getElem?_map,List.append_assoc,
        List.getElem?_append_right (le_refl _),Nat.sub_self]
      rfl
    · intro k lt
      rw [List.getElem?_map,position data left right e split k lt]
      rfl
  · apply SuffixProjection.located paired
    rw [rows,List.getElem?_map,List.getElem?_append_right (le_of_eq len),len,Nat.sub_self]
    rfl
  · intro i lt
    rw [atEntry,List.getElem?_map,memory data i lt]
    rfl

#print axioms recomputes
#print axioms concrete
#print axioms raw
#print axioms memory
#print axioms position
#print axioms after_reset
#print axioms recorded_reset
#print axioms recorded
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ChallengeReads
