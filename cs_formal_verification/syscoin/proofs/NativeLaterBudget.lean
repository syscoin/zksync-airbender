import NativeWhirBudget
import NativeLaterMeasure

/-! SYSCOIN. All subsequent WHIR stages supply exactly 120 implied
words, independent of the witness values and of the setup tables. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted ABI

namespace Later

theorem verify_exact {t : Cache} {scheme : Scheme} {point : List Ext.Elem} {r : Result}
    {es : List Event} (w : Walk t (verify scheme point r) es ()) :
    implicitWords es = 120 := by
  obtain ⟨_,_,_,k,f⟩ := verify_shape w
  have h := Counted.widths es
  unfold implicitWords
  omega

theorem verify_limit (t : Cache) (s : Scheme) (point : List Ext.Elem) (r : Result) :
    Limit t 120 (verify s point r) := by
  intro es u w
  cases u
  exact Nat.le_of_eq (verify_exact w)

#print axioms verify_exact
#print axioms verify_limit
end Later

namespace Complete

/-- The only remaining stream-reading callback is the delegation. -/
structure Callbacks (A B : Type) where
  init : Words → A
  gates : Words → Initial → Words → Gkr.Checks
  update : Nat → Bool → A → Initial → Gkr.Output → A
  initBlake : Words → A → Word → B
  blake : Words → A → Word → Step B
  memory : Words → A → Word → B → Word → Word → Bool

variable {t : Cache} {A B : Type} {v : Callbacks A B}

def inject (v : Callbacks A B) : Remaining A B where
  init := v.init
  gates := v.gates
  internal _ o r := Later.verify Later.unified o.point r
  update := v.update
  initBlake := v.initBlake
  blake := v.blake
  memory := v.memory

def model (v : Callbacks A B) := verified (inject v)

theorem callback_limit {hdr : Words} {s z : State A} {j : Nat} {es : List Event}
    (w : Walk t (machineStep (model v) hdr j s) es z) :
    implicitWords es ≤ 60210 := by
  obtain ⟨_,_,_,_,next,bound⟩ := before_internal (v:=inject v) w
  simp only [inject] at next
  have exactTail := Later.verify_exact next
  omega

theorem refinement {c : NativeChain.Checks} {digest : Words → Digest}
    (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (blake : ∀ hdr a b, Within t (v.blake hdr a b))
    (hash : Keccak) (bs carrier : Bytes) :
    ABI.accepts (· % (2^bits)) hash bad t (terminal (components (model v)) c digest) bs carrier =
      Entry.accept hash t (terminal (components (model v)) c digest) bs carrier := by
  apply Whir.refinement (v:=inject v) bits platform bad _ blake
  intro _ o r
  exact Limit.grow (by decide +kernel : 120 ≤ 988486)
    (Later.verify_limit t Later.unified o.point r)

#print axioms callback_limit
#print axioms refinement
end Complete
end RetainedEpilogue.Unified.Whir
