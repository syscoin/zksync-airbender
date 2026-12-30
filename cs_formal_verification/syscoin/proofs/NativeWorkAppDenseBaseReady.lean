import NativeWorkAppDenseHeightPlan
import NativeWorkAppDenseBaseTransfer

/-!
Show that the pruning plan clears for every ordered draw. The proof
uses the reference tree only to establish an address-only fact. It
then transfers to every ordinary table, without comparing any of
the digests to a fixed hash.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseReady
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DensePaths (Leaves node)
open DenseWhir (Query)
open DenseSqueeze (Packet)
open DenseDispatch (Oracle concrete)
open DenseHeightPlan (plan)
open DenseTotal (Valid)
open DenseDepot (Image)
open DenseContest (Policy)
attribute [local irreducible] DenseWhir.ordered DenseWhir.digest DenseBranches.node
attribute [local irreducible] DenseBranches.forest node DenseQueryCall.run
local notation "dec6" => Host.Tower.decode
def siblings (p : Packet) := (plan p.order []).1
def size (p : Packet) := 64*328 + 8*siblings p

variable {f : Leaves} {q : Query} {p : Packet} {cap data : Words}

theorem limit (p : Packet) : siblings p ≤ 6560 ∧ size p ≤ 73472 := by
  have h := DenseHeightPlan.max_count p.order []
  rw [Packet.order,DenseShuffle.slot_count] at h
  have small : siblings p ≤ 6560 := h
  exact ⟨small,by unfold size; omega⟩

theorem canonical_width (valid : Valid f) (i : Nat) (small : i < 2^24) :
    (f i).length = 64 := by
  have h := valid i small
  simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1

theorem reference (valid : Valid f) (mem : q ∈ p.order) :
    DenseHeightPlan.Format (DenseSupply.branch f q) :=
  ⟨canonical_width valid _ (DenseShuffle.indexed mem).2.2.2.1,
    DenseSupply.dimensions f 20 0 q.tree⟩

theorem cleared (valid : Valid f)
    (ok : DenseShipment.assemble cap p.order (p.order.map (DenseSupply.branch f)) {} = some data) :
    (plan p.order []).2 = [] ∧ data.length = size p := by
  have h := DenseHeightPlan.count (get := DenseSupply.branch f) (qs := p.order)
    (st := []) (fun _ mem => reference (p := p) valid mem) (DensePruning.match_wire ok)
  have n : p.order.length = 328 := DenseShuffle.slot_count p.raw
  rw [n] at h
  exact h

theorem balanced (p : Packet) : (plan p.order []).2 = [] := by
  let f : Leaves := fun _ => List.replicate 64 0
  have valid : Valid f := fun _ _ => by decide +kernel
  obtain ⟨data,hit⟩ := DenseTotal.generated (DenseCanopy.bound f 20) valid p
  exact (cleared (p := p) valid hit).1

theorem fetched (f : Leaves) (H : Oracle) (n l i : Nat) (height : l+n=20) (lt : i < 16*2^n) :
    let levels := DenseRetrieval.read (DenseDepot.build f H).value n l i
    levels.length = n ∧ levels.all (fun v => v.length == 8) = true := by
  induction n generalizing l i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have small : i/2 < 16*2^n := by
      rw [pow_succ,← Nat.mul_assoc] at lt
      omega
    obtain ⟨length,all⟩ := ih (l+1) (i/2) (by omega) small
    have len : ((DenseDepot.build f H).value.atNode l (DensePaths.sibling i)).length = 8 := by
      simp only [DenseDepot.build,DenseRetrieval.inside height lt,↓reduceIte,
        (DenseBranches.visits f H l (DensePaths.sibling i)).1]
    simp only [DenseRetrieval.read,List.length_cons,List.all_cons,length,all,len,
      beq_self_eq_true,Bool.and_self,and_self]

theorem send (width : ∀ i, (f i).length = 64) (p : Packet) (H : Oracle) :
    let get := DenseRetrieval.get f (DenseDepot.build f H).value
    ∃ data, DensePruning.emit p.order (p.order.map get) [] = some data ∧ data.length = size p := by
  let get := DenseRetrieval.get f (DenseDepot.build f H).value
  have valid : ∀ q ∈ p.order, DenseHeightPlan.Format (get q) := by
    intro q mem
    have lt : q.tree < 2^24 := (DenseShuffle.indexed mem).2.2.2.1
    exact ⟨width _,fetched f H 20 0 _ rfl lt⟩
  obtain ⟨xs,len,hit⟩ := DenseHeightPlan.generated get p.order valid []
  rw [balanced,List.isEmpty_nil,ite_eq_left rfl] at hit
  rw [show p.order.length = 328 from DenseShuffle.slot_count p.raw] at len
  exact ⟨xs,hit,len⟩

theorem emits (width : ∀ i, (f i).length = 64) (H : Oracle) (r : DenseQueryCall.Output)
    (sent : r.response.bind DenseSqueeze.Response.output = some p) :
    let issued := DenseBaseCall.append f (DenseDepot.build f H).value r
    ∃ xs, issued.payload = some xs ∧ xs.length = size p ∧
      DenseBaseCall.transmitted issued = r.words ++ xs := by
  obtain ⟨xs,hit,len⟩ := send width p H
  refine ⟨xs,?_,len,?_⟩ <;>
    simp only [DenseBaseCall.append,DenseBaseCall.transmitted,Bind.bind,← Option.bind_assoc,
      sent,Option.bind_some,hit,Option.getD_some]

theorem caller (width : ∀ i, (f i).length = 64) (H : Oracle)
    (a : Policy) (j : Masks.Job) (v : View) (e : Words) :
    let r := (DenseBaseCall.run f a j v e H).value
    match r.prior.response.bind DenseSqueeze.Response.output with
    | none => r.payload = none ∧ DenseBaseCall.transmitted r = r.prior.words
    | some pkt => ∃ xs, r.payload = some xs ∧ xs.length = size pkt ∧
        DenseBaseCall.transmitted r = r.prior.words ++ xs := by
  let img := (DenseDepot.build f H).value
  let q := (DenseQueryCall.run a j (DenseBaseCall.input v img) e H).value
  let r := DenseBaseCall.append f img q
  change (match q.response.bind DenseSqueeze.Response.output with
    | none => r.payload = none ∧ DenseBaseCall.transmitted r = q.words
    | some pkt => ∃ xs, r.payload = some xs ∧ xs.length = size pkt ∧
        DenseBaseCall.transmitted r = q.words ++ xs)
  cases ret : q.response.bind DenseSqueeze.Response.output with
  | none =>
    exact ⟨by simp only [r,DenseBaseCall.append,Bind.bind,← Option.bind_assoc,ret,Option.bind_none],
      DenseBaseCall.missing f img q ret⟩
  | some pkt => exact emits width H q ret

#print axioms limit
#print axioms canonical_width
#print axioms reference
#print axioms cleared
#print axioms balanced
#print axioms fetched
#print axioms send
#print axioms emits
#print axioms caller

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseReady
