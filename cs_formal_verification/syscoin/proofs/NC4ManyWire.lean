import NC4Many
import NC4Wire

set_option autoImplicit false
namespace NC4.Sparse.ManyPilot
open NC4.Sidecar (Plan Receipt replay recover)
open NC4.Sidecar.Setup (Cache)

variable {R : Type} {t : Cache} {p : Plan R} {bs : Wire.Bytes} {r : Receipt R}

/-- Replace just the sparse decoder in the existing NC4 model. -/
def verify (t : Cache) (p : Plan R) (bs : Wire.Bytes) : Option (Receipt R) :=
  if bs.length < 9 ∨ Wire.limit < bs.length then none else
  if bs.take 4 ≠ Wire.header then none else
  (decode (bs.drop 4)).bind (replay t false p)

theorem verify_exact (t : Cache) (p : Plan R) (bs : Wire.Bytes) :
    verify t p bs = Wire.verify t p bs := by
  rw [verify,Wire.verify,decode_exact]

/-- The packed group output is exactly the explicit input of this modeled
verifier walk. Only the full input stores inferred tails and cached siblings. -/
theorem retained (ok : Wire.verify t p bs = some r) :
    decode (bs.drop 4) = some r.retained ∧
    replay t false p r.retained = some r ∧ replay t true p r.full = some r ∧ r.rest = [] := by
  rw [← verify_exact,verify] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  obtain ⟨ws,decoded,seen⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨full,rfl,done,_⟩ := recover seen
  exact ⟨decoded,seen,full,done⟩

/-- For the same successful wire, identify the tag and payload slices,
all loop indices and the exact residual. Neither a list of tags nor a list
of calls has to be supplied by the caller. -/
theorem provenance (ok : Wire.verify t p bs = some r) :
    ∃ size after ms payloadBytes data front rest,
      readLe (bs.drop 4) = some (size,after) ∧ size.toNat = 4 * r.retained.length ∧
      readTags (r.retained.length / 32) after = some (ms,payloadBytes) ∧
      ms.length = r.retained.length / 32 ∧ ms.length ≤ 16384 ∧
      chunk payloadBytes = (data,[]) ∧
      run (tags ms) 0 ms.length [] data = some (front,rest) ∧
      readMany ms data = some (front,rest) ∧
      front.length = 32 * ms.length ∧ rest.length = r.retained.length % 32 ∧
      r.retained = front ++ rest ∧
      (∀ i, i < ms.length → i / 4 < (tags ms).length ∧ 32*i+32 ≤ r.retained.length) := by
  obtain ⟨size,after,ts,payloadBytes,data,front,rest,h,length,cap,split,raw,_,looped,n,k,got⟩ :=
    witness (retained ok).1
  obtain ⟨ms,rTags,m,rfl,equivalent⟩ := split_loop split
  have small : ms.length ≤ 16384 := by unfold maxWords at cap; omega
  refine ⟨size,after,ms,payloadBytes,data,front,rest,h,length,rTags,m,small,raw,
    by rwa [m],by rw [← equivalent]; exact looped,by rwa [m],k,got,?_⟩
  intro i hi
  obtain ⟨_,_,tag,_,append⟩ := bounds cap split (show i < r.retained.length/32 by omega)
  exact ⟨tag,append⟩

#print axioms verify_exact
#print axioms retained
#print axioms provenance
end NC4.Sparse.ManyPilot
