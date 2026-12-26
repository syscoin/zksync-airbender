import DigestTable
import InitialDigest
import OracleBudget

/-!
SYSCOIN. The lookup trial on the first two chained digests. The oracle
experiment samples one random function on all bounded word inputs.
The bad pairs and circuit kind must be chosen before the first reply
to each ten-word input. The schedule need not be known in advance.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 768

noncomputable section
namespace NativeSampler.DrawLayout.Paired
open Finset Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical

variable {extra : Nat}
abbrev Plan (extra : Nat) := Rule (Key extra) Digest Ledger.Kind
abbrev Events (extra : Nat) := Rule (Key extra) Digest (Finset LookupWork.Pair)

def badPairs (plan : Plan extra) (events : Events extra) :
    Rule (Key extra) Digest (Finset (Digest × Digest)) :=
  fun h k => covered (table .ff09 (plan h k)).work (events h k)

def loss (plan : Plan extra) : Rule (Key extra) Digest Nat :=
  fun h k => LookupWork.charge (plan h k) * 2^47

theorem project_exact (f : Key extra → Digest) (s : Digest) (n : Nonce) :
    let d := stream (tableHash f) s n
    let k := root extra s n
    project (f k,f (link extra (f k))) = (work d,lookup d) := by
  obtain ⟨first,next⟩ := lookup_prefix f s n
  simp only [project,lookup_words,work,sampled,first,next]

attribute [local irreducible] limit LookupWork.trials

theorem event (plan : Plan extra) (events : Events extra)
    (ask : Strategy (Key extra) Digest) (f : Key extra → Digest) (q : Nat)
    (s : Digest) (n : Nonce) :
    let k := root extra s n
    let h := before ask f k q []
    let d := stream (tableHash f) s n
    f ∈ Chain.triggered ask q k (badPairs plan events) (link extra) ↔
      k ∈ seen ask f q [] ∧
      work d ≤ (limit - 1) >>> (table .ff09 (plan h k)).work ∧ lookup d ∈ events h k := by
  simp only [Chain.triggered,asked,badPairs,covered,mem_filter,mem_univ,true_and,
    project_exact,lookup_gate]

theorem charge (plan : Plan extra) (events : Events extra)
    (small : ∀ h k, (events h k).card ≤ (table .ff09 (plan h k)).lookup * 729 * 2^192)
    (h : Past (Key extra) Digest) (k : Key extra) :
    (badPairs plan events h k).card ≤ loss plan h k * Fintype.card Digest :=
  covered_price (LookupWork.work_limit (plan h k)) _ (small h k)

theorem paid (plan : Plan extra) (events : Events extra)
    (ask : Strategy (Key extra) Digest) (q b : Nat)
    (small : ∀ h k, (events h k).card ≤ (table .ff09 (plan h k)).lookup * 729 * 2^192)
    (budget : ∀ f, (∑ k ∈ roots extra ∩ seen ask f q [], loss plan (before ask f k q []) k) +
      (roots extra ∩ seen ask f q []).card * (seen ask f q [] \ roots extra).card ≤ b) :
    (Chain.exposure ask q (roots extra) (badPairs plan events) (link extra)).card *
      2^256 ≤ b * Fintype.card (Key extra → Digest) := by
  have pos : 0 < Fintype.card Digest := by rw [digest_size]; exact Nat.two_pow_pos _
  rw [← digest_size]
  exact Chain.resources ask q (roots extra) (badPairs plan events) (link extra)
    (loss plan) pos (separate extra) (link_injective extra)
    (fun f k _ _ => charge plan events small (before ask f k q []) k) b budget

theorem calls (plan : Plan extra) (events : Events extra)
    (ask : Strategy (Key extra) Digest) (q : Nat)
    (small : ∀ h k, (events h k).card ≤ (table .ff09 (plan h k)).lookup * 729 * 2^192) :
    (Chain.exposure ask q (roots extra) (badPairs plan events) (link extra)).card *
      2^256 ≤ (q * (25433366102802432 * 2^47) + (q - 25433366102802432 * 2^47)^2 / 4) * Fintype.card (Key extra → Digest) := by
  apply paid plan events ask q _ small
  apply Chain.crude ask q (roots extra) (loss plan)
  intro h k
  apply Nat.mul_le_mul_right
  generalize plan h k = kind
  cases kind <;> decide +kernel

#print axioms project_exact
#print axioms event
#print axioms charge
#print axioms paid
#print axioms calls
end NativeSampler.DrawLayout.Paired
end
