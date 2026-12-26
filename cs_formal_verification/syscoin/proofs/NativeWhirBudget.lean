import NativeWhirBound
import NativeUnifiedBudget

/-! SYSCOIN. Upper bound on implicit words up to internal WHIR round
one. The upper bound allows any matching cap in any of the three
roles. It assumes neither that all queries are distinct nor that setup
is the only role with possible cache hits. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted ABI

variable {t : Cache} {A B : Type} {v : Remaining A B}

theorem leaf_limit (n : Nat) (ws : Words) (i j : Nat) (prev : Option Nat) (s : Saved) :
    Limit t 96 (leaf n ws i j prev s) := by
  intro es x read
  obtain ⟨_,_,tail,rfl,w⟩ := leaf_shape read
  rw [charge_append,charge_reads,Nat.zero_add]
  unfold path at w
  obtain ⟨_,next⟩ := splitGuard w
  split at next
  · exact Limit.done _ next
  · rw [rise_eq] at next
    exact Limit.path (m:=0) _ _ _ _ (fun _ => Limit.done _) _ _ _ _ next

theorem group_limit (p : Initial) (i j : Nat) (prev : Option Nat) (s : Paths) :
    Limit t 288 (openThree p i j prev s) := by
  intro es x read
  obtain ⟨a,b,c,rfl,wa,wb,wc⟩ := (interleaved read).split
  have la := leaf_limit _ _ _ _ _ _ wa
  have lb := leaf_limit _ _ _ _ _ _ wb
  have lc := leaf_limit _ _ _ _ _ _ wc
  rw [charge_append,charge_append]
  omega

theorem scan_limit (p : Initial) (s : Starting) (qs : List Query) (a : Pending) :
    Limit t (288 * qs.length) (scan p s qs a) := by
  induction qs generalizing a with
  | nil => rw [scan]; exact Limit.done _
  | cons q qs ih =>
    rw [scan,List.length_cons,show 288*(qs.length+1) = 288 + 288*qs.length by omega]
    exact Limit.thenBind (group_limit _ _ _ _ _) (fun _ => ih _)

theorem preamble_cost {x : Input} (o : Gkr.Output) :
    x.shape → implicitWords (x.events o) = 6 := by
  intro sh
  have h := widths (x.events o)
  rw [(span sh o).1,(span sh o).2] at h
  unfold implicitWords
  omega

theorem round_cost (p : Initial) (o : Gkr.Output) :
    Limit t 57894 (round p o) := by
  intro es r w
  obtain ⟨x,xs,b,hist⟩ := round_iff.mp w
  have len : (setupRound o x).queries.length = 201 := length _
  have sc := scan_limit (t:=t) p (setupRound o x) _ _
    (scan_iff.mpr ⟨xs,hist.openings,rfl⟩)
  rw [len] at sc
  rw [hist.trace,charge_append,preamble_cost o hist.input]
  omega

theorem before_internal {hdr : Words} {s z : State A} {j : Nat} {es : List Event}
    (w : Walk t (machineStep (verified v) hdr j s) es z) :
    ∃ p o r tail, Walk t (v.internal p o r) tail () ∧
      implicitWords es ≤ 60090 + implicitWords tail := by
  obtain ⟨b,m,_,_,_,_,whir,_,bound⟩ := Gkr.Full.prefix_cost (v:=remaining v) w
  obtain ⟨r,f,tail,rfl,walk,next⟩ := splitBind whir
  have hi := round_cost _ _ walk
  rw [charge_append] at bound
  exact ⟨b.init,m,r,tail,next,by omega⟩

theorem refinement {c : NativeChain.Checks} {digest : Words → Digest}
    (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (internal : ∀ p o r, Limit t 988486 (v.internal p o r))
    (blake : ∀ hdr a b, Within t (v.blake hdr a b)) (hash : Keccak) (bs carrier : Bytes) :
    ABI.accepts (· % (2^bits)) hash bad t (terminal (components (verified v)) c digest) bs carrier =
      Entry.accept hash t (terminal (components (verified v)) c digest) bs carrier := by
  apply Gkr.Full.prefix_refinement (v:=remaining v) bits platform bad _ blake
  intro p o
  exact Limit.thenBind (round_cost p o) (internal p o)

#print axioms round_cost
#print axioms before_internal
#print axioms refinement
end RetainedEpilogue.Unified.Whir
