import NativeWorkAppDenseSerialScan
import NativeWorkObservationWire

/-!
Separate the abstract counter used by the all-table controller from
machine-sized fields in the audit codec. The issue ticket is the
absolute position of the probe, even in a single-search segment.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Wire
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle Input key low high)
open DenseDriver (Spec Cursor Choice Signal Controller Node Exposure Result Reason run prepend)
open DenseSerial.Run
attribute [local irreducible] limit

variable {c : Spec} {H : Oracle} {start sid n i : Nat}

theorem pair (H : Oracle) (c : Spec) (sid i t : Nat) (z : Result) :
    (addPair H c sid i t z).records.all ObservationWire.fits = true ↔
    sid < 2^32 ∧ t < 2^64 ∧ z.records.all ObservationWire.fits = true := by
  simp [addPair,ObservationWire.fits]

theorem prior (H : Oracle) (c : Spec) (start sid i r : Nat) (z : Result)
    (small : sid < 2^32) :
    (prefixOf H c start sid z i r).records.all ObservationWire.fits = true ↔
      (∀ k, i ≤ k → k < i+r → ticket start k < 2^64) ∧ z.records.all ObservationWire.fits = true := by
  induction r generalizing i with
  | zero =>
    simp only [prefixOf,Nat.add_zero]
    exact ⟨fun h => ⟨fun _ le lt => False.elim (by omega),h⟩,And.right⟩
  | succ r ih =>
    rw [prefixOf,pair,ih (i+1)]
    refine ⟨fun ⟨_,head,tail,endOk⟩ => ⟨?_,endOk⟩,
      fun ⟨allOk,endOk⟩ => ⟨small,allOk i le_rfl (by omega),
        fun k le lt => allOk k (by omega) (by omega),endOk⟩⟩
    intro k le lt
    by_cases eq : k = i
    · exact eq.symm ▸ head
    · exact tail k (by omega) (by omega)

theorem final (H : Oracle) (c : Spec) (start sid n : Nat) :
    (ending H c start sid n).records.all ObservationWire.fits = true ↔
      (n < limit → ticket start n < 2^64 ∧ 2*sid+1 < 2^32) := by
  by_cases room : n < limit
  · simp [ending,room,addPair,success,ObservationWire.fits]
    omega
  · simp [ending,room]

theorem fits_iff (H : Oracle) (c : Spec) (start sid n : Nat) :
    (Run.expected H c start sid n).records.all ObservationWire.fits = true ↔
      sid < 2^32 ∧ (∀ k < Mass.count n, ticket start k < 2^64) ∧
        (n < limit → 2*sid+1 < 2^32) := by
  simp only [Run.expected,List.all_cons,Bool.and_eq_true,ObservationWire.fits,decide_eq_true_eq]
  by_cases h : sid < 2^32
  · rw [prior H c start sid 0 n _ h,final]
    unfold Mass.count
    constructor
    · rintro ⟨_,p,q⟩
      refine ⟨h,?_,fun room => (q room).2⟩
      intro k lt
      by_cases m : k < n
      · exact p k (by omega) (by omega)
      · split at lt
        · have eq : k = n := by omega
          exact eq.symm ▸ (q (by assumption)).1
        · omega
    · rintro ⟨_,p,q⟩
      exact ⟨h,fun k _ lt => p k (by split <;> omega),
        fun room => ⟨p n (by rw [ite_eq_left room]; omega),q room⟩⟩
  · simp only [h,false_and]


theorem fields (H : Oracle) (c : Spec) (start sid n : Nat) :
    (Run.expected H c start sid n).records.all ObservationWire.fits = true ↔
      n < limit ∧ 2*sid+1 < 2^32 ∧ start+2*n+1 < 2^64 := by
  rw [fits_iff]
  unfold Mass.count ticket
  constructor
  · rintro ⟨_,tickets,events⟩
    split at tickets
    · rename_i lt
      exact ⟨lt,events lt,tickets n (by omega)⟩
    · have bad := tickets (2^63) (by unfold limit at *; omega)
      omega
  · rintro ⟨room,small,ok⟩
    rw [ite_eq_left room]
    exact ⟨by omega,fun k hk => by omega,fun _ => small⟩

theorem round_trip (bits : c.bits ≤ 16) (endAt : EndAt H c n) (start sid : Nat) :
    let os := (run H (pick c start) Run.fuelBound ⟨start,sid,.idle⟩ []).records
    (∃ bs, ObservationWire.encode os = some bs ∧ ObservationWire.decode bs = some os) ↔
      n < limit ∧ 2*sid+1 < 2^32 ∧ start+2*n+1 < 2^64 := by
  simp only [Run.search bits endAt (Run.sufficient endAt.bounded),
    ObservationWire.decode_iff,ObservationWire.encode_iff,and_self,fields]
  exact ⟨fun ⟨_,ok,_⟩ => ok,fun ok => ⟨_,ok,rfl⟩⟩

theorem no_narrowing (bits : c.bits ≤ 16) (endAt : EndAt H c n) (start sid : Nat)
    (out : limit ≤ n ∨ 2^32 ≤ 2*sid+1 ∨ 2^64 ≤ start+2*n+1) :
    ObservationWire.encode
      (run H (pick c start) Run.fuelBound ⟨start,sid,.idle⟩ []).records = none := by
  by_contra h
  obtain ⟨bs,enc⟩ := Option.ne_none_iff_exists'.mp h
  have ok := (round_trip bits endAt start sid).mp ⟨bs,enc,ObservationWire.decode_iff.mpr enc⟩
  omega

theorem zero_offset (H : Oracle) (c : Spec) (n : Nat) :
    (Run.expected H c 0 0 n).records.all ObservationWire.fits = true ↔ n < 2^63 := by
  rw [fields]
  unfold limit
  omega

theorem byte_count (xs : Words) : (NC4.Sparse.bytesOf xs).length = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ NC4.Sparse.bytesOf xs).length = _
    rw [List.length_append,ih,List.length_cons,show (NC4.Sparse.le x).length = 4 from rfl]
    omega

theorem pair_size (H : Oracle) (c : Spec) (sid i t : Nat) (z : Result) :
    (ObservationWire.wire (addPair H c sid i t z).records).length =
      40 + (ObservationWire.wire z.records).length := by
  simp only [addPair,ObservationWire.wire,List.flatMap_cons,ObservationWire.frame,
    ObservationWire.words,Packet.words,List.length_append,byte_count,List.length_cons,List.length_nil]
  omega

theorem prior_size (H : Oracle) (c : Spec) (start sid i r : Nat) (z : Result) :
    (ObservationWire.wire (prefixOf H c start sid z i r).records).length =
      40*r + (ObservationWire.wire z.records).length := by
  induction r generalizing i with
  | zero => simp [prefixOf]
  | succ r ih =>
    rw [prefixOf,pair_size,ih]
    omega

theorem exact_size (bits : c.bits ≤ 16) (endAt : EndAt H c n)
    {bs : List NC4.Sparse.Byte}
    (decoded : ObservationWire.decode bs = some
      (run H (pick c start) Run.fuelBound ⟨start,sid,.idle⟩ []).records) :
    bs.length = 64 + 40*(n+1) := by
  rw [Run.search bits endAt (Run.sufficient endAt.bounded)] at decoded
  obtain ⟨ok,rfl⟩ := ObservationWire.encode_iff.mp (ObservationWire.decode_iff.mp decoded)
  have room := ((fields H c start sid n).mp ok).1
  change (ObservationWire.frame (.start sid) ++ ObservationWire.wire
    (prefixOf H c start sid (ending H c start sid n) 0 n).records).length = _
  rw [List.length_append,prior_size,ending,ite_eq_left room,pair_size]
  simp only [success,ObservationWire.wire,List.flatMap_cons,List.flatMap_nil,ObservationWire.frame,
    ObservationWire.words,List.length_append,byte_count,List.length_cons,List.length_nil,
    List.length_ofFn]
  omega

theorem ticket_boundary :
    ticket 0 (2^63-1) = 2^64-1 ∧ ticket 1 (2^63-1) = 2^64 ∧
      ticket 0 (2^63) = 2^64+1 ∧ 2^63 < limit := by
  unfold ticket
  rw [show limit = 2^64-2 by unfold limit; rfl]
  decide +kernel

#print axioms pair
#print axioms prior
#print axioms final
#print axioms fits_iff
#print axioms fields
#print axioms round_trip
#print axioms no_narrowing
#print axioms zero_offset
#print axioms byte_count
#print axioms pair_size
#print axioms prior_size
#print axioms exact_size
#print axioms ticket_boundary

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Wire
