import NativeStreamBlake
import NativeNonceRequests

/-!
SYSCOIN. A strategy that sees only failures and the active challenges on
success is a projection of the full query experiment. This projection
retains the identities of all failed attempts. It does not require the
prover to stop at the first success or to evaluate a failed chain's tail.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Probe
open NativeSampler.DrawLayout
open NativeMemoryTrials (Draw space)
open QueryOracle QueryOracle.History FreshTrials NativeAttempts
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit

abbrev Result := Option (Sum NativeSampler.LookupWork.Pair Draw)

def reveal (a : Action space) (x : Reply Draw) : Result :=
  match a with
  | .idle => none
  | .lookup k _ _ =>
    if x.1.1 ≤ (NativeSampler.limit - 1) >>> (table .ff09 k).work then some (.inl x.1.2) else none
  | .memory _ _ =>
    if x.2.1 ≤ (NativeSampler.limit - 1) >>> 19 then some (.inr x.2.2) else none

def probe (a : Action space) (d : Stream) : Result :=
  match a with
  | .idle => none
  | .lookup k _ _ =>
    if work d ≤ (NativeSampler.limit - 1) >>> (table .ff09 k).work then some (.inl (lookup d)) else none
  | .memory _ _ =>
    if work d ≤ (NativeSampler.limit - 1) >>> 19 then
      some (.inr (NativeSampler.Memory.lanes fun i => d i.val)) else none

/-- The branch depends only on the first word of the seed-and-nonce hash. -/
theorem probe_work (H : Hash) (r : Request) :
    work (stream H r.1 r.2) = (H (input r.1 r.2) 0).val := rfl

theorem reveal_eq {e : Nat} (a : Action space) (r : Request) (f : Table e) (z : Raw) :
    reveal a (reply (modeOf a) (observe (modeOf a) r f z)).val =
      probe a (stream (Paired.tableHash f) r.1 r.2) := by
  cases a with
  | idle => rfl
  | lookup k _ _ =>
    exact congrArg (fun p : Nat × NativeSampler.LookupWork.Pair =>
      if p.1 ≤ (NativeSampler.limit - 1) >>> (table .ff09 k).work then
        some (Sum.inl (β := Draw) p.2) else none) (observed_lookup r f z)
  | memory =>
    exact congrArg (fun p : Nat × Draw =>
      if p.1 ≤ (NativeSampler.limit - 1) >>> 19 then
        some (Sum.inr (α := NativeSampler.LookupWork.Pair) p.2) else none)
      (observed_memory r f z)

variable {J : Type} (req : J → Request) (test : J → Action space)
    (choose : Strategy J Result)

def visible (h : Log J) := h.map fun p => (p.1,reveal (test p.1) p.2)

def liftSearch : Strategy J (Reply Draw) := choose ∘ visible test

theorem projected (f : J → Reply Draw) (q : Nat) (h : Log J) :
    visible test (Procedure.terminal (liftSearch test choose) f q h) =
      Procedure.terminal choose (fun j => reveal (test j) (f j)) q (visible test h) := by
  induction q generalizing h with
  | zero => rfl
  | succ n ih =>
    cases step : choose (visible test h) with
    | none => simp only [Procedure.terminal,liftSearch,Function.comp_apply,step]
    | some j =>
      simp only [Procedure.terminal,liftSearch,Function.comp_apply,step]
      exact ih _

theorem projected_run (q e : Nat) (f : Table e) (z : J → Raw) :
    visible test (run req (modeOf ∘ test) (liftSearch test choose) q f z) =
      Procedure.terminal choose (fun j =>
        probe (test j) (stream (Paired.tableHash f) (req j).1 (req j).2)) q [] := by
  unfold run log
  rw [projected]
  have eq : (fun j => reveal (test j)
      (answers (modeOf ∘ test) (fun i =>
        observe (modeOf (test i)) (req i) f (z i)) j).val) =
      (fun j => probe (test j) (stream (Paired.tableHash f) (req j).1 (req j).2)) :=
    funext fun j => reveal_eq (test j) (req j) f (z j)
  exact congrArg (fun a => Procedure.terminal choose a q []) eq

theorem fixed_hash (q e : Nat) (H : Hash) (z : J → Raw) :
    visible test (run req (modeOf ∘ test) (liftSearch test choose) q (pin e H) z) =
      Procedure.terminal choose (fun j =>
        probe (test j) (stream H (req j).1 (req j).2)) q [] := by
  rw [projected_run]
  simp only [pinned]

/-- Any successful memory probe may be selected after inspecting the entire
record. A wrong multiset with a matching product is an already priced hit
at the selected query, even if earlier passing candidates were discarded. -/
theorem selected_memory {h : Log J} {j : J} {d : Draw} {t : NativeSampler.Memory.Trace}
    (selected : (j,some (.inr d)) ∈ visible test h)
    (tag : test j = NativeMemoryTrials.action t)
    (live : ∀ p ∈ h, p.2 ∈ draws space)
    (ne : t.reads ≠ t.writes) (eq : NativeMemoryTrials.agrees t d) :
    ∃ x, (j,x) ∈ h ∧ x ∈ hits (test j).choice := by
  obtain ⟨⟨i,x⟩,mem,id⟩ := List.mem_map.mp selected
  obtain ⟨rfl,pass⟩ := Prod.mk.inj id
  refine ⟨x,mem,?_⟩
  rw [tag,NativeMemoryTrials.hit_iff _ _ (live _ mem)]
  rw [tag,NativeMemoryTrials.action,reveal] at pass
  split at pass
  · next paid =>
    cases pass
    exact ⟨paid,ne,eq⟩
  · contradiction

open NativeNonceSchedule in
/-- Under a complete schedule log, projecting away failed suffixes preserves
every request and its multiplicity, independent of the completion order. -/
theorem logged (s : Schedule) (valid : s.Valid) (seed : Digest) (h : Log J)
    (complete : (h.map (fun p => req p.1)).Perm (requests s valid seed)) :
    (visible test h).length = s.count ∧
    ((visible test h).map (fun p => (req p.1).2.val)).Perm s.candidates := by
  obtain ⟨len,perm⟩ := requests_reordered s valid seed complete
  simp only [visible,List.length_map,List.map_map,Function.comp_def] at len perm ⊢
  exact ⟨len,perm⟩

#print axioms probe_work
#print axioms reveal_eq
#print axioms projected
#print axioms projected_run
#print axioms fixed_hash
#print axioms selected_memory
#print axioms logged
end Ledger.NativeAdaptiveOracle.Blocks.Probe
end
