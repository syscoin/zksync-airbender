import NativeAnchorPath
import NativeRelease

/-! SYSCOIN. An outer unified program observes the setup in its header.
Equality to a registered end-parameter digest alone does not entail
equality of the preimages. Keep both possible BLAKE2s disagreements and
the typed-carrier Keccak disagreement on their exact inputs. -/
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2100000
namespace V33.Pinned.Anchors
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words)
open RetainedEpilogue (atWord program prev image)
open RetainedEpilogue.Counted (Call Partition components partition)
open RetainedEpilogue.Unified.Statement (CompleteSlice fixed iterations Main Totals)
open V33.Guest (Buf regs key receiptId outputStatement keccak)
open V33.NativeRoute

def candidate (r : Nat) (h xs : Words) :=
  record (prev r) (image xs) (program digest h)

def parameters (h : Words) := endWords (atWord h 224) (h.take 128)

def ImageDisagreement (r : Nat) (h xs : Words) : Prop :=
  imageHash (candidate r h xs) = imageHash approved ∧ candidate r h xs ≠ approved

def SetupDisagreement (h : Words) : Prop :=
  digest (parameters h) = digest Unified.words ∧ parameters h ≠ Unified.words

theorem exact_or_clash {r : Nat} {h xs : Words}
    (same : repeatOK (prev r) (image xs) (program digest h))
    (commit : imageHash (candidate r h xs) = imageHash approved) :
    ImageDisagreement r h xs ∨ SetupDisagreement h ∨
      (atWord h 224 = 1382396 ∧ h.take 128 = registeredCap .machine) := by
  classical
  by_cases ih : candidate r h xs = approved
  · have id : program digest h = unified := by
      have use := congrArg Image.unified ih
      cases r with
      | zero => exact use
      | succ n => exact (same n rfl).trans use
    have eq : digest (parameters h) = digest Unified.words := id.trans Unified.endpoint.symm
    by_cases ph : parameters h = Unified.words
    · rw [← material] at ph
      unfold parameters endWords at ph
      have pair := List.append_inj ph (by simp)
      exact .inr (.inr ⟨(List.cons.inj pair.1).1,pair.2⟩)
    · exact .inr (.inl ⟨eq,ph⟩)
  · exact .inl ⟨commit,ih⟩

def Consumed (us : List (Call Main)) (bs : List (Call Totals)) : Prop :=
  ∀ enc, (∀ x ∈ us, setupSlice 2 enc x.events = registeredCap .machine) ∧
    (∀ y ∈ bs, setupSlice 0 enc y.events = registeredCap .delegation)

def Anchored (us : List (Call Main)) (bs : List (Call Totals)) : Prop :=
  ∀ enc, (∀ x ∈ us, SetupEvidence .machine (setupSlice 2 enc x.events)) ∧
    (∀ y ∈ bs, SetupEvidence .delegation (setupSlice 0 enc y.events))

theorem from_consumed {us : List (Call Main)} {bs : List (Call Totals)}
    (passed : checkedCaps = true) (exactCaps : Consumed us bs) : Anchored us bs := by
  intro enc
  exact ⟨fun x hx => reader passed ((exactCaps enc).1 x hx),
    fun y hy => reader passed ((exactCaps enc).2 y hy)⟩


def SetupRead (sl : CompleteSlice) (us : List (Call Main)) (bs : List (Call Totals)) : Prop :=
  atWord sl.h 224 = 1382396 ∧ sl.h.take 128 = registeredCap .machine ∧
    Consumed us bs ∧ (checkedCaps = true → Anchored us bs)

theorem measured {wire carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (source : checked Settlement.cache Release.plan keccak wire carrier tr) :
    ∃ sl us bs r n k, Partition Settlement.cache iterations sl us bs ∧ tr.events = sl.events ∧
      tr.retained = sl.h ++ sl.middle ++ sl.last ∧ RetainedEpilogue.coreProfile tr.answer r n ∧
      NC1.decode (RetainedEpilogue.child sl.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      (tr.answer.digest = regs key →
        ImageDisagreement (r-1) sl.h sl.xs ∨ SetupDisagreement sl.h ∨ SetupRead sl us bs) := by
  have normalized := RetainedEpilogue.FinalImage.to_checked
    (g:=components iterations) (c:=Settlement.release fun _ _ _ _ => False)
    (digest:=digest) source
  obtain ⟨sl,r,n,k,matched,ev,ret,core,prior,_,_,_,link⟩ :=
    RetainedEpilogue.Root.observedLink normalized
  obtain ⟨us,bs,part⟩ := partition (v:=iterations) matched
  refine ⟨sl,us,bs,r,n,k,part,ev,ret,core,prior,?_⟩
  intro id
  have sent : imageHash (candidate (r-1) sl.h sl.xs) = imageHash approved :=
    link.sent.symm.trans (id.trans registered)
  rcases exact_or_clash (r:=r-1) (h:=sl.h) (xs:=sl.xs) link.same sent with
    imageDiff | setupDiff | ⟨pc,cap⟩
  · exact .inl imageDiff
  · exact .inr (.inl setupDiff)
  have seen : Consumed us bs := by
    intro enc
    obtain ⟨u,b⟩ := for_each (v:=fixed) part enc
    exact ⟨fun x hx => (u x hx).trans cap,b⟩
  exact .inr (.inr ⟨pc,cap,seen,fun pass => from_consumed pass seen⟩)

theorem accepted {bits : Nat} {wire : Buf} {bad : Word → Word} {batch : Guest.Batch}
    (platform : 32 ≤ bits)
    (ok : Release.accepts bits bad wire (typed (receiptId batch)) = true) :
    ∃ tr sl us bs r,
      checked Settlement.cache Release.plan keccak wire (typed (receiptId batch)) tr ∧
      Partition Settlement.cache iterations sl us bs ∧ tr.events = sl.events ∧
      tr.retained = sl.h ++ sl.middle ++ sl.last ∧
      (Different keccak tr.answer (regs key) (regs (outputStatement batch)) ∨
       ImageDisagreement r sl.h sl.xs ∨ SetupDisagreement sl.h ∨
       (atWord sl.h 224 = 1382396 ∧ sl.h.take 128 = registeredCap .machine ∧
         Consumed us bs ∧ (checkedCaps = true → Anchored us bs))) := by
  obtain ⟨tr,source⟩ := (Release.accepts_iff platform bad wire _).mp ok
  obtain ⟨sl,us,bs,r,_,_,part,ev,ret,_,_,setup⟩ := measured source
  refine ⟨tr,sl,us,bs,r-1,source,part,ev,ret,?_⟩
  have eq : payload (regs key) (regs (outputStatement batch)) = Guest.queryBytes batch :=
    Guest.abi_input _ _
  by_cases rawEq : payload tr.answer.digest tr.answer.statement =
      payload (regs key) (regs (outputStatement batch))
  · exact .inr (setup (payload_eq rawEq).1)
  · refine .inl ⟨rawEq,?_⟩
    rw [eq]
    exact (ofFn_eq (List.cons.inj source.2.2).2).symm

#print axioms exact_or_clash
#print axioms from_consumed
#print axioms accepted
#print axioms measured
end V33.Pinned.Anchors
