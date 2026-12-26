import NativeFinalABI
import NativeProgram

/-! SYSCOIN. Pinned image serialization and post-memory receipt at the
machine-width ABI boundary. No equation assumes hash injectivity. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace V33.Pinned.FinalImage
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Words Word)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue RetainedEpilogue.FinalImage
attribute [local irreducible] V33.Pinned.digest

private theorem cut {xs : Words} (size : xs.length = 64) (j : Nat) (bound : j < 8) :
    List.ofFn (slot xs j) ++ xs.drop (8*(j+1)) = xs.drop (8*j) := by
  have atSlot : List.ofFn (slot xs j) = (xs.drop (8*j)).take 8 := by
    apply List.ext_getElem
    · rw [List.length_ofFn,List.length_take,List.length_drop]; omega
    intro i a h
    rw [List.getElem_ofFn a, List.getElem_take, List.getElem_drop]
    rw [List.length_ofFn] at a
    exact congrArg (fun q => q.getD 0)
      (List.getElem?_eq_getElem (l := xs) (i := 8*j+i) (by omega))
  rw [atSlot, show 8*(j+1) = 8*j+8 by omega, ← List.drop_drop, List.take_append_drop]

/-- All 64 words return to their original order. No default word from
the totalized Lean indexing operation reaches the pinned hash. -/
theorem unpack_image {xs : Words} (size : xs.length = 64) :
    flatten (image xs) = xs := by
  simp only [flatten,image,List.flatMap_cons,List.flatMap_nil]
  have last : xs.drop (8*(7+1)) = [] := List.drop_eq_nil_of_le (by omega)
  rw [← last,cut size 7 (by decide),cut size 6 (by decide),cut size 5 (by decide),
    cut size 4 (by decide),cut size 3 (by decide),cut size 2 (by decide),
    cut size 1 (by decide),cut size 0 (by decide)]
  rfl

variable {A B : Type} {t : Cache} {v : Counted.Iterations A B} {c : Checks}
  {wire carrier : NC4.Wire.Bytes} {hash : Keccak} {bad : Word → Word} {bits : Nat}

def guarded (g : ComponentChecks A B) (c : Checks) :=
  exactTerminal g {c with hash := imageHash} V33.Pinned.digest

/-- The full reader and the established normalized root lemmas can use
this very same occurrence. The recorded incoming digest is evaluated on
the original last 64 retained words, before the selected slot is updated. -/
theorem receipt (platform : 32 ≤ bits) (limit : ABI.LocalBounds t v)
    (ok : ABI.accepts (· % (2^bits)) hash bad t (guarded (Counted.components v) c)
      wire carrier = true) :
    let g := Counted.components v
    let d := V33.Pinned.digest
    let a : Checks := {c with hash := imageHash}
    ∃ tr s r n k, checked t (exactTerminal g a d) hash wire carrier tr ∧
      checked t (terminal g a d) hash wire carrier tr ∧
      Matched t g s ∧ tr.events = s.events ∧
      coreProfile tr.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + RetainedEpilogue.unified s.h + s.b.toNat ∧ k < n ∧ n ≤ 4095 ∧
      tr.retained.drop (tr.retained.length - 64) = s.xs ∧
      clean r (image s.xs) ∧ full a d s.h s.b s.xs = some tr.answer ∧
      finish a d s.h s.b s.xs = some tr.answer ∧
      d s.xs = (child s.h).digest ∧
      tr.answer.statement = (child s.h).statement ∧
      tr.answer.digest = imageHash (record (prev (r-1)) (image s.xs) (program d s.h)) := by
  intro g d a
  obtain ⟨tr,src⟩ := (machine_checked platform limit).mp ok
  have old := to_checked src
  obtain ⟨r,n,profile⟩ := src.2.1
  have core : coreProfile tr.answer r n := profile
  obtain ⟨_,_,_,run⟩ := NC4.Wire.verify_iff.mp src.1
  obtain ⟨walk,_,_,_⟩ := (NC4.Sidecar.accepted ..).mp run
  obtain ⟨s,matched,events,done⟩ := plan_iff.mp walk
  obtain ⟨pass,extra⟩ := (full_iff core).mp done
  let trace := observed t g a.hash d tr.events (r-1)
  have localCheck : trace.verified (.loop (r-1)) (layer d s.h s.b)
      (some (child s.h)) (child s.h).statement := ⟨s,matched,events,rfl,rfl,rfl,rfl⟩
  have link := endLink (c := trace) matched.headOK matched.cap pass core localCheck
  obtain ⟨k,kd,total,lt,cap⟩ := exactCount (s := s) (r := r) link
  refine ⟨tr,s,r,n,k,src,old,matched,events,core,kd,total,lt,cap,?_,extra,done,
    pass,?_,link.carried,link.sent⟩
  · rw [NC4.Sidecar.Receipt.retained,events,retained,Slice.last,← List.append_assoc,
      List.length_append,matched.tailLen,Nat.add_sub_cancel,List.drop_left]
  · have incoming : imageHash (image s.xs) = (child s.h).digest := link.got
    rw [imageHash,unpack_image matched.tailLen] at incoming
    exact incoming

#print axioms unpack_image
#print axioms receipt
end V33.Pinned.FinalImage
