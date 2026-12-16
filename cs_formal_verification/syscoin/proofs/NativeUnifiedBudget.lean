import NativePacing
import NativeUnifiedBound

/-! SYSCOIN. Derive the machine prefix contribution directly from the
executed reads. No event-count or coefficient-count premise is supplied by
the caller. Only the later WHIR plan and the delegation still need budgets.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Gkr.Full
open NC4.Sidecar (Word Words Event Walk Plan stream)
open NC4.Sidecar.Setup (Cache)
open NativeChain NativeChain.Boundary Counted ABI
variable {A B : Type} {t : Cache} {v : Remaining A B}

theorem inferred_range {out : Output} {front : List Event} (f : Readout front out) :
    144 ≤ implicitWords front ∧ implicitWords front ≤ 2196 := by
  have w := widths front
  have lo := f.lower
  have hi := f.upper
  rw [f.full] at w
  unfold implicitWords
  omega

/-- Includes preamble, both work checks and all 366 GKR rounds. -/
theorem prefix_cost {hdr : Words} {s z : State A} {j : Nat} {es : List Event}
    (walk : Walk t (machineStep (verified v) hdr j s) es z) :
    ∃ (b : Batch) (m : Output) (front suffix : List Event),
      es = b.reads.map Event.explicit ++ (front ++ suffix) ∧
      Readout front m ∧ Walk t (v.whir b.init m) suffix () ∧
      144 + implicitWords suffix ≤ implicitWords es ∧
      implicitWords es ≤ 2196 + implicitWords suffix := by
  obtain ⟨b,_,p⟩ := observe (hashes:=Blake.hashes) (v:=callback v) walk
  obtain ⟨m,f,suffix,split,read,rest⟩ := splitBind p.rest
  obtain ⟨front,_,_,split',shape,_,last⟩ := gkr_width read
  cases last
  rw [List.append_nil] at split'
  subst f
  have suffixWalk := (end_after (b := b) rest).1
  have ranges := inferred_range shape
  rw [p.reads, split, charge_append, charge_reads, zero_add, charge_append]
  exact ⟨b,m,front,suffix,rfl,shape,suffixWalk,by omega,by omega⟩

theorem limits
    (whir : ∀ p m, Limit t 1046380 (v.whir p m))
    (blake : ∀ hdr a b, Within t (v.blake hdr a b)) :
    LocalBounds t (verified v) := by
  constructor
  · intro h j s es z walk
    obtain ⟨b,m,_,_,_,_,w,_,cost⟩ := prefix_cost walk
    have bound := whir b.init m w
    omega
  · intro hdr s b
    exact blake hdr s.data b

/-- The word-level check on the entire wire has identical results to the
unbounded entry for every wire and carrier, including rejected ones. -/
theorem prefix_refinement {c : NativeChain.Checks} {digest : Words → Digest}
    (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (whir : ∀ p m, Limit t 1046380 (v.whir p m))
    (blake : ∀ hdr a b, Within t (v.blake hdr a b)) (hash : Keccak)
    (bs carrier : NC4.Wire.Bytes) :
    ABI.accepts (· % (2^bits)) hash bad t (terminal (components (verified v)) c digest) bs carrier =
      Entry.accept hash t (terminal (components (verified v)) c digest) bs carrier :=
  machine_accepts bits platform bad (limits whir blake) hash bs carrier

#print axioms inferred_range
#print axioms prefix_cost
#print axioms limits
#print axioms prefix_refinement
end RetainedEpilogue.Unified.Gkr.Full
