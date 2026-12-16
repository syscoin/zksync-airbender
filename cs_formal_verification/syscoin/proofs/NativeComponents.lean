import NativePublication
import NativeStatementSampler

/-! SYSCOIN. Every exact publication gives the recorded callbacks, the
two forms of the memory transcript and all seven field columns. All
these objects are reached from the same accepted wire. No distribution
on Blake outputs or bound on the number of possible trials is used. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words)
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Statement
open V33.Guest (Buf keccak)
open NativeSampler.Residue (lifts)
open Syscoin.BabyBear6.E39610A6.Native (point)
open RetainedEpilogue.Unified.Delegation.Complete (join Meter meter Replays inspect_all)

variable {bs carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
  {s : CompleteSlice} {us : List (Call Main)} {bl : List (Call Totals)}

/-- The list of possible representations is exact even in the columns
straddling two successive eight-word digests. -/
def sampled (s : CompleteSlice) (seed : Seed) : Prop :=
  let p := workSeed seed s.lo s.hi
  (p 0).toNat ≤ 8191 ∧ externalWords s.h = challenges p ∧
  (externalWords s.h).length = 42 ∧ (externalWords s.h).all canonical = true ∧
  (∀ i, Ext.mul s.d.read (initialProducts s.h).1 i = Ext.mul s.d.write (initialProducts s.h).2 i) ∧
  ∀ j : Fin 7, let ys := stored s.h j
    sample seed s.lo s.hi j ∈ lifts ys ∧ (lifts ys).Nodup ∧
    (lifts ys).length = 3 ^ ys.countP NativeSampler.Residue.small *
      2 ^ ys.countP (fun w => !NativeSampler.Residue.small w) ∧
    ∀ xs : List Nat, xs ∈ lifts ys ↔ xs.length = 6 ∧
      (∀ x ∈ xs, x < 2^32) ∧ point xs = point ys

theorem sampled_at (q : Partition Settlement.cache iterations s us bl) (enc : Bool) :
    sampled s (Blake.hashes.hash (preimage s.h s.b enc us bl)) := by
  let seed := Blake.hashes.hash (preimage s.h s.b enc us bl)
  obtain ⟨work,eq,product⟩ := agreement enc q
  have h : challengeOK s.h seed s.lo s.hi = true := challengeOK_iff.mpr ⟨work,eq⟩
  obtain ⟨len,canonical⟩ := canonical_header h
  refine ⟨work,eq,len,canonical,product,?_⟩
  intro j
  obtain ⟨mem,distinct,card⟩ := possible h j
  exact ⟨mem,distinct,card,exact_preimage h j⟩

theorem components_of_wire (src : checked Settlement.cache plan keccak bs carrier tr) :
    ∃ s us bl, Partition Settlement.cache iterations s us bl ∧ tr.events = s.events ∧
      Whir.Complete.Replays Settlement.cache (join fixed) s us bl tr ∧
      Replays Settlement.cache fixed s us bl tr ∧
      Meter s.h us.length bl.length tr.retained.length tr.full.length ∧
      Blake.hashes.hash (preimage s.h s.b false us bl) =
        Blake.hashes.hash (preimage s.h s.b true us bl) ∧
      ∀ enc, s.d.message = preimage s.h s.b enc us bl ∧
        s.d.message.length = 112 + 144 * us.length + (if bl.length = 0 then 0 else 16) +
          128 * bl.length ∧ sampled s (Blake.hashes.hash (preimage s.h s.b enc us bl)) := by
  obtain ⟨_,_,_,run⟩ := NC4.Wire.verify_iff.mp src.1
  obtain ⟨walk,_,_,_⟩ := (NC4.Sidecar.accepted ..).mp run
  obtain ⟨sl,matched,events,_⟩ := FinalImage.plan_iff.mp walk
  obtain ⟨u,b,part⟩ := partition (v:=iterations) matched
  have old := FinalImage.to_checked src
  refine ⟨sl,u,b,part,events,Whir.Complete.inspect_all (v:=join fixed) part events,
    inspect_all (v:=fixed) part events,meter (v:=fixed) old.1 part events,
    same_seed part,?_⟩
  intro enc
  obtain ⟨msg,len⟩ := exact_message enc part
  exact ⟨msg,len,sampled_at part enc⟩

#print axioms sampled_at
#print axioms components_of_wire
end V33.NativeRoute.Release
