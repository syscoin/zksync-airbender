import NativeNonceSchedule
import NativeSharedStream

/-!
SYSCOIN. Encode the logged search attempts at one seed as shared-stream
requests. Retain every occurrence. A racing execution may reorder these
requests. Its correspondence to a complete log remains a hypothesis.
-/
set_option autoImplicit false
namespace Ledger.NativeNonceSchedule
open NativeSampler.DrawLayout NativeAdaptiveOracle.Blocks

variable (s : Schedule) (valid : s.Valid) (seed : Digest)

def requests : List Request :=
  s.candidates.attach.map fun n => (seed, ⟨n.val, candidate_lt s valid n.property⟩)

theorem requests_length : (requests s valid seed).length = s.count := by
  rw [requests, List.length_map, List.length_attach, length_candidates]

theorem requests_le : (requests s valid seed).length ≤ s.bound := by
  rw [requests, List.length_map, List.length_attach]
  exact length_le s

theorem requests_values : (requests s valid seed).map (fun r => r.2.val) = s.candidates := by
  rw [requests, List.map_map]
  exact List.attach_map_subtype_val _

theorem mem_requests (r : Request) :
    r ∈ requests s valid seed ↔ r.1 = seed ∧ r.2.val ∈ s.candidates := by
  constructor
  · intro h
    obtain ⟨⟨n, hn⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, hn⟩
  · rintro ⟨eq, hn⟩
    exact List.mem_map.mpr ⟨⟨r.2.val, hn⟩, List.mem_attach _ _, Prod.ext eq.symm rfl⟩

theorem requests_prefix (k : Nat) :
    ((requests s valid seed).take k).map (fun r => r.2.val) = s.candidates.take k := by
  rw [List.map_take, requests_values]

theorem requests_reordered {calls : List Request} (order : calls.Perm (requests s valid seed)) :
    calls.length = s.count ∧ (calls.map (fun r => r.2.val)).Perm s.candidates := by
  refine ⟨order.length_eq.trans (requests_length s valid seed), ?_⟩
  rw [← requests_values s valid seed]
  exact order.map _

#print axioms requests_length
#print axioms requests_le
#print axioms requests_values
#print axioms mem_requests
#print axioms requests_prefix
#print axioms requests_reordered
end Ledger.NativeNonceSchedule
