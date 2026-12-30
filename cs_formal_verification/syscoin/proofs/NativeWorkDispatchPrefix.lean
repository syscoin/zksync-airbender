import NativeWorkArchiveReader
import NativeWorkDispatchRecord
import NativeWorkGuestPublication

/-!
The initial App request before a backend result is available. Compare
the observed unpadded input buffers at dispatch and at the consumer.
The caller supplies the actual decoded input, observations and execution
prefix. A completed dispatch row or successful guest return is unnecessary.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.DispatchPrefix
open FixedExecution WorkView WorkStops.CPU
open V33.Guest (Buf)
open NC4.Sparse (wordsOf bytesOf)
open NC4.Sidecar (Words Word)
attribute [local irreducible] V33.Group4.Guest.accepts GuestCycles.execute
  V33.Guest.keccak ReleaseReadback.model

variable {C B K A : Type}

/-- A pending work_dispatch::Input has no returned proof shape or exit.
Tag zero encodes the unrolled, full unsigned machine pair. The profile
check is separate in Session::begin. -/
structure Input where
  batch : BitVec 64
  standard : Bool
  tag : Word
  bin : Words
  text : Words
  nd : Words
  deriving DecidableEq

def corresponds (x : Input) (u : Call) : Bool :=
  decide (x.batch = u.id ∧ x.standard = true ∧ x.tag = DispatchRecord.tag u.machine ∧
    bytesOf x.bin = ArchiveReader.bytes u.program.bin ∧ bytesOf x.text = ArchiveReader.bytes u.program.text ∧
    x.nd = u.nd)

/-- Compare both copies without using dummy values for the returned
machine and delegation counts. The machine image is checked by load. -/
def check (app : App C) (limit : Nat) (raw : Buf) (fsv : Fsv B) (first last : Input) :
    Option GuestInput.Data := do
  let g ← ReleaseChecks.load app.loaded.bin app.loaded.text limit raw
  if app.config.ok = true ∧ app.nd = g.val.tape ∧
      corresponds first (request app fsv .app) = true ∧ last = first then
    some g.val
  else none

variable {app : App C} {limit : Nat} {raw : Buf} {fsv : Fsv B} {first last : Input}
  {g : GuestInput.Data} {m : Engine B K A}

theorem exact_input (ok : check app limit raw fsv first last = some g) :
    let u := request app fsv .app
    app.config.ok = true ∧ last = first ∧ first.batch = app.id ∧ first.standard = true ∧
    first.tag = 0 ∧ u.machine = .unrolledFullUnsigned ∧
    g.image = u.program.bin ∧ g.text = u.program.text ∧
    bytesOf first.bin = ArchiveReader.bytes g.image ∧ bytesOf first.text = ArchiveReader.bytes g.text ∧
    g.budget = limit ∧ g.raw = raw ∧ g.tape = u.nd ∧ last.nd = u.nd ∧
    (Tape.json raw).words = some last.nd ∧ bytesOf last.nd = raw := by
  obtain ⟨z,load,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bin,text,budget,tape,le⟩ := ReleaseChecks.load_binding load
  split at rest
  · rename_i yes
    obtain ⟨cfg,nd,cmp,same⟩ := yes
    cases Option.some.inj rest
    obtain ⟨batch,mode,tag,rawBin,rawText,words⟩ := of_decide_eq_true cmp
    have equal : last.nd = z.val.tape := by rw [same,words]; exact nd
    exact ⟨cfg,same,batch,mode,tag,rfl,bin,text,rawBin.trans (congrArg ArchiveReader.bytes bin.symm),
      rawText.trans (congrArg ArchiveReader.bytes text.symm),budget,tape,nd.symm,by rw [same,words],
      (json_exact ..).mpr (by rw [equal,le]),by rw [equal,le]⟩
  · contradiction

/-- The state entering the current block, excluding all of its operations. -/
def prior (app : App C) (m : Engine B K A) : FixedExecution.Past → State B
  | [] => initial
  | _ :: p => pipeline app m p

theorem split_block (app : App C) (m : Engine B K A) (p : FixedExecution.Past)
    (before after : List Op) (atOp : m.code p = before ++ .prove :: after) :
    let s := interpret app m p (prior app m p) before
    journal (driver app m) p =
      interpret app m p (drive s (FixedExecution.emit app m p s.phase .prove)) after := by
  rw [pipeline_eq]
  have whole : pipeline app m p = interpret app m p (prior app m p) (m.code p) := by
    cases p <;> rfl
  rw [whole,atOp]
  generalize prior app m p = z
  clear atOp whole
  induction before generalizing z with
  | nil => rfl
  | cons op ops ih => exact ih _

/-- Model the precise .prove occurrence, including abort and rejection.
The equality uses the execution prefix ending just before this operation.
No product, exit, completed history or publication is assumed. -/
theorem dispatch_prefix (p : FixedExecution.Past) (before after : List Op)
    (atOp : m.code p = before ++ .prove :: after)
    (appPhase : (interpret app m p (prior app m p) before).phase = .proving .app)
    (ok : check app limit raw m.fsv first last = some g) :
    let s := interpret app m p (prior app m p) before
    let call := request app m.fsv .app
    last.batch = call.id ∧ last.nd = g.tape ∧ call.nd = last.nd ∧
    bytesOf last.nd = raw ∧ call.program.bin = g.image ∧ call.program.text = g.text ∧
    journal (driver app m) p = interpret app m p
      (drive s (match m.prove p call with
        | none => [.fail .abort]
        | some (out,none) => [.dispatch out,.fail .rejected]
        | some (out,some endpoint) => [.dispatch out,.finish endpoint])) after := by
  obtain ⟨_,same,batch,_,_,_,bin,text,_,_,_,_,nd,words,_,le⟩ := exact_input ok
  refine ⟨by rw [same]; exact batch,words.trans nd.symm,words.symm,le,bin.symm,text.symm,?_⟩
  have split := split_block app m p before after atOp
  dsimp only at split
  rw [appPhase,FixedExecution.emit] at split
  exact split

/-- A stop while App work is active uses the same request as the
backend. This covers a cut before any corresponding .finish event. -/
theorem active_request (p : FixedExecution.Past)
    (phase : (pipeline app m p).phase = .proving .app) :
    choose (driver app m) p = m.work (.issue (request app m.fsv .app)) p := by
  rw [choose,pipeline_eq,phase]
  rfl

/-- A stop may precede any terminal record. Use the request chosen at
the reached state, not the result of running the next backend block. -/
theorem active_cut (fuel : Nat) (h : Seen Request)
    (profile : check app limit raw m.fsv first last = some g)
    (phase : (FixedExecution.inspect (driver app m) fuel [] h).state.phase = .proving .app) :
    ∃ p, Reached (driver app m) p ∧
      (FixedExecution.inspect (driver app m) fuel [] h).state = pipeline app m p ∧
      choose (driver app m) p = m.work (.issue
        ⟨last.batch,⟨g.image,g.text⟩,.unrolledFullUnsigned,last.nd⟩) p ∧
      bytesOf last.nd = raw ∧ g.tape = last.nd := by
  obtain ⟨p,reachable,atP⟩ := reached (driver app m) fuel [] h .start
  rw [pipeline_eq] at atP
  rw [atP] at phase
  obtain ⟨_,eq,id,_,_,_,bin,text,_,_,_,_,nd,words,_,le⟩ := exact_input profile
  have call : (⟨last.batch,⟨g.image,g.text⟩,.unrolledFullUnsigned,last.nd⟩ : Call) =
      request app m.fsv .app := by
    have batch : last.batch = app.id := by rw [eq]; exact id
    rw [batch,bin,text,words]
    rfl
  exact ⟨p,reachable,atP,by rw [call]; exact active_request p phase,le,nd.trans words.symm⟩

/-- A checked load accepts every selected guest, for exactly its original
decoded bytes. The equality does not execute the guest a second time. -/
theorem load_self (g : GuestInput.Data) :
    ∃ z, ReleaseChecks.load g.image g.text g.budget g.raw = some z ∧ z.val = g := by
  have ok := (ReleaseChecks.load_iff g.image g.text g.budget g.raw).mpr
    ⟨g.inventory,by rw [g.decoded]; rfl⟩
  obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨bin,text,cap,raw,_⟩ := ReleaseChecks.load_binding h
  have nd : z.val.tape = g.tape := by
    have decoded := z.val.decoded
    rw [raw,g.decoded] at decoded
    exact (Option.some.inj decoded).symm
  refine ⟨z,h,?_⟩
  generalize z.val = a at *
  cases a
  cases g
  simp only [GuestInput.Data.mk.injEq]
  exact ⟨bin,text,cap,raw,nd⟩

theorem selected (b : Bound C) (fsv : Fsv B)
    (same : corresponds first (request b.app fsv .app) = true) :
    check b.app b.site.budget b.guest.raw fsv first first = some b.guest := by
  obtain ⟨z,h,back⟩ := load_self b.guest
  rw [b.binary,b.text,b.limit] at h
  simp only [check,h,Option.bind_eq_bind,Option.bind_some,b.profile,same,back,b.tape,
    and_self,ite_true]

#print axioms exact_input
#print axioms split_block
#print axioms dispatch_prefix
#print axioms active_request
#print axioms active_cut
#print axioms load_self
#print axioms selected
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.DispatchPrefix
