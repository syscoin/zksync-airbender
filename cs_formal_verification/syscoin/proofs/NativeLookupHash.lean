import NativeLookupStream
import NativeStatementSampler

/-!
SYSCOIN. Instantiate the lookup trial at the ten-round BLAKE2s value
model for the standard unified callback. The same nonce, work digest,
chained digest and reduced challenge words feed the modeled reader and
the trial. This is deterministic. The strategy, work coverage, circuit
relation and distributional reduction stay external.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeLookupHash
open NativeLookupStream NativeAttempts FreshTrials Finset
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words Walk Plan Event)
open NativeSampler (limit)
open NativeSampler.DrawLayout (work lookup lookup_words)
open NativeSampler.DrawLayout.Paired (project)
open NativeSampler.LookupWork NativeSampler.LookupWork.Component
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes all draws hits

abbrev kind := Kind.unified_reduced_machine

theorem parameters : dims.lookupBits = (table .ff09 kind).work ∧
    (table .ff09 kind).work = 5 ∧ dims.degree = 6 := by decide +kernel

def seed (b : Batch) (hdr : Words) := Blake.hashes.hash (b.init.message hdr)

variable {M : Type} {space : Finset M} {b : Batch} {hdr : Words} {lo hi : Word}

def reply (b : Batch) (hdr : Words) (pad : Nat × M) : Reply M :=
  (project (Statement.digest (b.powSeed Blake.hashes hdr),
    Statement.digest (b.afterPow Blake.hashes hdr)),pad)

theorem digests (hdr : Words) (nonce : b.nonce = [lo,hi]) :
    let d := Statement.result (seed b hdr) lo hi
    d 0 = Statement.digest (b.powSeed Blake.hashes hdr) ∧
    d 1 = Statement.digest (b.afterPow Blake.hashes hdr) := by
  dsimp only
  rw [Statement.concrete,Statement.concrete,Batch.afterPow,Batch.powSeed,nonce]
  exact ⟨rfl,rfl⟩

theorem same (hdr : Words) (nonce : b.nonce = [lo,hi]) (pad : Nat × M) :
    Matches Statement.hash (Statement.digest (seed b hdr)) (Statement.nonce lo hi)
      (reply b hdr pad) := by
  rw [matches_iff]
  let d := Statement.result (seed b hdr) lo hi
  change (reply b hdr pad).1 = (work d,lookup d)
  have first : d 0 = _ := (digests hdr nonce).1
  have second : d 1 = _ := (digests hdr nonce).2
  simp only [reply,project,lookup_words,work,NativeSampler.DrawLayout.Paired.sampled,first,second]

theorem paid (b : Batch) (hdr : Words) (pad : Nat × M) :
    b.powOK Blake.hashes hdr = true ↔ Lookup.work kind (reply b hdr pad) := by
  rw [Batch.powOK,decide_eq_true_eq,parameters.1,Nat.shiftRight_eq_div_pow]
  rfl

private theorem reduced (us : Words) :
    (us.map reduceRaw).map BitVec.toNat = (us.map BitVec.toNat).map NativeSampler.reduce := by
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun w _ =>
    (reduce_raw w).1.trans (NativeSampler.reduction w.toNat w.isLt).1.symm

def stored (b : Batch) (hdr : Words) (i : Fin 2) :=
  (((b.challenges Blake.hashes hdr).map BitVec.toNat).drop (i.val * 6)).take 6

/-- The second Ext6 starts at the last word of the work digest. -/
theorem slot (hdr : Words) (nonce : b.nonce = [lo,hi]) (i : Fin 2) :
    stored b hdr i = lanes (Statement.result (seed b hdr) lo hi) i := by
  have blocks (d : NativeSampler.DrawLayout.Stream) :
      NativeSampler.DrawLayout.buffer d 2 =
        (List.ofFn fun j => (d 0 j).val) ++ (List.ofFn fun j => (d 1 j).val) := rfl
  rw [stored,Batch.challenges,reduced,List.map_take,List.map_drop,List.map_append,
    lanes,blocks,(digests hdr nonce).1,(digests hdr nonce).2]
  fin_cases i <;> rfl

theorem points (hdr : Words) (nonce : b.nonce = [lo,hi]) (pad : Nat × M) :
    let x := reply b hdr pad
    coeffs (point x.1.2.1) = stored b hdr 0 ∧ coeffs (point x.1.2.2) = stored b hdr 1 := by
  rw [slot hdr nonce,slot hdr nonce]
  exact NativeLookupStream.points (same hdr nonce pad)

attribute [local irreducible] limit

theorem counts {pad : Nat × M} (nonce : b.nonce = [lo,hi]) (gate : b.powOK Blake.hashes hdr)
    (inSpace : pad ∈ range limit ×ˢ space)
    {rows : List (List (Tuple kind))} {ms : List (Nat × Tuple kind)}
    {xs : List (L × Tuple kind)} {u : L} (c : Component rows (tableTerms ms u) xs u)
    (miss : reply b hdr pad ∉ hits (Action.lookup (space := space) kind xs c.size).choice)
    (check : identityAt xs (point (stored b hdr 0)) (point (stored b hdr 1)))
    (v : Tuple kind) (below : tableCount ms v < Syscoin.BabyBear6.E39610A6.p) :
    occurrences rows v = tableCount ms v := by
  rw [slot hdr nonce,slot hdr nonce] at check
  have agree := same hdr nonce pad
  have workOK := (work_iff agree kind).mp ((paid b hdr pad).mp gate)
  exact Lookup.exact_counts c (balanced (space := space) (size := c.size) (xs := xs)
    agree inSpace miss workOK check) v below

/-- Extract a matching paid trial from a successful modeled callback prefix.
The reader supplies both nonce limbs and the subsequent continuation. -/
theorem accepted {A : Type} {t : NC4.Sidecar.Setup.Cache} {next : Batch → Plan A}
    {es : List Event} {out : A} (ok : Walk t (start Blake.hashes hdr next) es out)
    (pad : Nat × M) :
    ∃ (b : Batch), ∃ tail lo hi, b.shape ∧ b.nonce = [lo,hi] ∧
      es = b.reads.map Event.explicit ++ tail ∧ Walk t (next b) tail out ∧
      Matches Statement.hash (Statement.digest (seed b hdr)) (Statement.nonce lo hi)
        (reply b hdr pad) ∧ Lookup.work kind (reply b hdr pad) := by
  obtain ⟨b,tail,shape,gate,events,rest⟩ := start_iff.mp ok
  obtain ⟨lo,hi,nonce⟩ := List.length_eq_two.mp shape.2.1
  exact ⟨b,tail,lo,hi,shape,nonce,events,rest,same hdr nonce pad,(paid b hdr pad).mp gate⟩

#print axioms parameters
#print axioms digests
#print axioms same
#print axioms paid
#print axioms slot
#print axioms points
#print axioms counts
#print axioms accepted
end Ledger.NativeLookupHash
end
