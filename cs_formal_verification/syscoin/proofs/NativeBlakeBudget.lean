import NativeBlakeBound
import NativeBlakeScan
import NativeLaterBudget

/-! SYSCOIN. A complete Blake reader. The external gate predicates, setup
identity and accumulator update only consume values. They have no reader
or continuation through which to request additional instructions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace RetainedEpilogue.Unified.Delegation
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open Counted (Step Call Series words words_cons)
open ABI (Within Limit implicitWords charge_append)
open Whir.Later (blake verify verify_exact blake_extent)

structure Callback (B : Type) where
  gates : Gates
  setup : Words
  update : Nat → B → Initial → Gkr.Output → B

variable {B : Type} {t : Cache} {v : Callback B} {hdr : Words}
    {s z : B} {j : Nat} {es : List Event}

def reader (gate : Gates) (header : Words) : Plan (Initial × Gkr.Output) :=
  gkr Blake.hashes gate header fun p o => .done (p,o)

def callback (v : Callback B) (hdr : Words) : Step B := fun j s =>
  bind (reader v.gates hdr) fun (p,o) =>
  bind (initial p o) fun r =>
  bind (verify blake o.point r) fun _ =>
  requireOK (p.setup == v.setup) (.done (v.update j s p o))

theorem decompose (w : Walk t (callback v hdr j s) es z) :
    ∃ front first later b o r,
      es = front ++ (first ++ later) ∧
      Preamble Blake.hashes hdr b ∧ Readout front o ∧
      Walk t (reader v.gates hdr) front (b.init,o) ∧
      Walk t (initial b.init o) first r ∧
      Walk t (verify blake o.point r) later () ∧
      b.init.setup = v.setup ∧ z = v.update j s b.init o := by
  obtain ⟨pair,_,_,rfl,read,next⟩ := splitBind w
  obtain ⟨f,_,b,o,rfl,pre,shape,done⟩ := gkr_size read
  cases done
  rw [List.append_nil] at read ⊢
  obtain ⟨r,_,_,rfl,first,more⟩ := splitBind next
  obtain ⟨u,_,_,rfl,later,last⟩ := splitBind more
  cases u
  obtain ⟨ok,fin⟩ := splitGuard last
  cases fin
  rw [List.append_nil]
  exact ⟨f,_,_,b,o,r,rfl,pre,shape,read,first,later,beq_iff_eq.mp ok,rfl⟩

theorem every_call (w : Walk t (callback v hdr j s) es z) :
    77132 ≤ (stream true es).length ∧ 74948 ≤ (stream false es).length := by
  obtain ⟨_,_,_,_,_,_,rfl,_,g,_,ini,last,_⟩ := decompose w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,lo,_⟩ := initial_read ini
  obtain ⟨_,_,_,kept,full⟩ := blake_extent last
  have low := g.lower
  have hi := lo true
  have lk := lo false
  simp only [stream_cat,List.length_append,g.full,full,kept]
  omega

theorem all_calls {xs : List (Call B)} (seq : Series t (callback v hdr) j s xs z) :
    77132 * xs.length ≤ (words true xs).length ∧
    74948 * xs.length ≤ (words false xs).length := by
  induction seq with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step w _ ih =>
    have lo := every_call w
    rw [words_cons,words_cons,List.length_append,List.length_append,List.length_cons]
    dsimp only
    omega

theorem callback_cost (w : Walk t (callback v hdr j s) es z) :
    264 ≤ implicitWords es ∧ implicitWords es ≤ 49416 := by
  obtain ⟨_,_,_,_,_,_,rfl,_,g,_,ini,last,_⟩ := decompose w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hi⟩ := initial_read ini
  have front := charge g
  rw [charge_append,charge_append,verify_exact last]
  omega

theorem callback_within (t : Cache) (v : Callback B) (hdr : Words) :
    Within t (callback v hdr) :=
  fun _ _ _ _ walk => Nat.le_trans (callback_cost walk).2 (by decide +kernel)

#print axioms decompose
#print axioms every_call
#print axioms all_calls
#print axioms callback_cost
#print axioms callback_within
end RetainedEpilogue.Unified.Delegation
