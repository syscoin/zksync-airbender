import NativeWorkTraceEvents
import NativeWorkChronology
import NativeWorkGuestInput
import NativeWorkPublicTest

/-!
Conditional FF09 receipt bound using complete representative traces,
chronological reservation records and a fixed application input per
public class. The concrete hash comparison is a separate, quantitative
input, as are the exceptional returns and the production correspondences.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.Certificates
open Finset WorkView WorkStops.CPU
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open GuestInput
open Integrated (quota)
open scoped Classical
attribute [local irreducible] NativeMemoryTrials.space Fintype.card NativeSampler.limit

variable {J K C L U B : Type} [Fintype J] {it : Counted.Iterations U B}
  {v : Release} {key : Boundary.Hash} {bits r₁ r₂ d pub : Nat}
  {fallback : Adapter.Reader}

def Audited (it : Counted.Iterations U B) (s : Scenario J K) (plan : Plan J) (v : Release)
    (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader) (r₁ r₂ d : Nat) : Prop :=
  ∃ (rs : Finset (VectorTable J)) (ι : Type) (n : Nat)
    (p : TraceEvents.Schedule J ι n) (cap : VectorTable J → Nat),
    Bridge.Cover s rs workers plan ∧ TraceEvents.Rows s v rs p cap ∧
    TraceEvents.Charges it s v key bits fallback rs r₁ r₂ d

theorem audit {s : Scenario J K} {plan : Plan J}
    (ok : Audited it s plan v key bits fallback r₁ r₂ d) :
    (∀ f, Bridge.Simulates s workers f plan) ∧ Integrated.Ideal it s v key bits fallback r₁ r₂ d := by
  obtain ⟨rs,_,_,_,_,cover,rows,prices⟩ := ok
  exact ⟨Bridge.all_tables s rs cover,TraceEvents.ideal cover rows prices⟩

def Switch (coins : Finset C) (e : Nat) (v : Release) (key : Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L) (pub : Nat) :=
  let classified := DecisionTransfer.classOf coins e tag
  let g := fun c => gated quota (plans c) (game c)
  PublicTest.Chain
    (DecisionTransfer.ticket classified (DecisionTransfer.left coins e v key g))
    (DecisionTransfer.ticket classified (DecisionTransfer.right coins e v key g))
    (2^256) (pub * (coins.card * Fintype.card (Table e)))

omit [Fintype J] in
theorem compare (coins : Finset C) (e : Nat) (v : Release) (key : Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L) (input : L → Data)
    (switch : Switch coins e v key game plans tag pub) :
    DecisionTransfer.Comparison coins e v key (gatedGame game tag input quota plans)
      tag (runs ∘ input) pub 0 :=
  GuestInput.comparison coins e v key game tag input quota plans (PublicTest.telescope _ _ switch)

/-- In the shared budget even a single exceptional return is too large
on any nonempty ensemble of at most 2^144 equiprobable rows. This is a
necessary condition on the chosen ensemble, not an estimate from testing. -/
theorem small_ensemble (N E spent : Nat) (live : 0 < N) (small : N ≤ 2^144) :
    E * 2^209 + spent * N ≤ 30084127145704030207 * N ↔
      E = 0 ∧ spent ≤ 30084127145704030207 := by
  constructor
  · intro fit
    have h : E * 2^209 < 2^209 := by
      calc
        _ ≤ _ := (Nat.le_add_right _ _).trans fit
        _ ≤ 30084127145704030207 * 2^144 := Nat.mul_le_mul_left _ small
        _ < _ := by decide +kernel
    have zero : E = 0 := by
      by_contra ne
      exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne))) h
    exact ⟨zero,Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans fit) live⟩
  · rintro ⟨rfl,le⟩
    rw [zero_mul,zero_add]
    exact Nat.mul_le_mul_right _ le

variable [DecidableEq J]

/-- Records are required on each non-exceptional return. The witness for
the application uses the identical bytes fixed for this public class. -/
def Returned (it : Counted.Iterations U B) (s : Scenario J K) (plan : Plan J) (v : Release)
    (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader) (p : Data)
    (rs : List (Chronology.Record J)) (out : Outcome) (id claim : Digest) : Prop :=
  let t := fixedInput s p
  let x := t.finish (Chronology.seen rs)
  Chronology.scan t plan [] rs = true ∧ (∀ r ∈ rs, HashRead.Matches t r.read) ∧
  rs.length ≤ t.fuel ∧
  (∃ (α : Type) (used : Bool) (xs : List (Reservation.Attempt α)) (ticket : Reservation.Output α),
    Chronology.events rs = Reservation.observed xs ∧ Reservation.replay quota used xs = true ∧
    ticket ∈ Reservation.returned xs) ∧
  (∃ a, ReturnBridge.Readback it v key bits fallback x a ∧
    List.ofFn a.output = List.ofFn claim ++ List.ofFn id) ∧
  ¬ Boundary.Different v.carrierHash (trial v x).record.answer v.id (trial v x).claim ∧
  (runs p claim → out.executes claim)

omit [Fintype J] in
theorem records {s : Scenario J K} {plan : Plan J} {p : Data}
    {rs : List (Chronology.Record J)} {out : Outcome} {id claim : Digest}
    (ok : Returned it s plan v key bits fallback p rs out id claim) :
    let t := fixedInput s p
    let h := Chronology.seen rs
    HashRead.Evidence t h ∧ h.length ≤ t.fuel ∧ t.next h = none ∧
    ∃ a lookups sizes,
      ReturnBridge.OutputLink it v key bits fallback t h out a (app p) id claim ∧
      (issued plan h).Perm (grouped lookups sizes) ∧ outputCheck quota lookups sizes = true := by
  obtain ⟨scan,valid,le,⟨_,_,_,_,events,paid,hit⟩,⟨a,read,words⟩,bind,real⟩ := ok
  obtain ⟨ev,fuel,halt,⟨l,ns,perm,pass⟩,_⟩ :=
    Chronology.checked (fixedInput s p) plan scan valid le events paid hit
  exact ⟨ev,fuel,halt,a,l,ns,⟨read,words,bind,execution_link s p _ out claim real⟩,perm,pass⟩

theorem receipt_140 (dep : ReturnBridge.Deployment v key bits it)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J)) (impl : C → Outcome)
    (exception : C → Prop) (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Audited it (gatedGame game tag input quota plans c)
      (plans c) v key bits fallback r₁ r₂ d)
    (switch : Switch coins e v key game plans tag pub)
    (returns : ∀ c ∈ coins, ¬ exception c → ∀ id claim, (impl c).result = some (id,claim) →
      Returned it (game c) (plans c) v key bits fallback (input (tag c)) (logs c) (impl c) id claim)
    (joint : (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card * 2^209 +
      (r₁ + r₂ + d + units pub) * coins.card ≤ 30084127145704030207 * coins.card) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  @IntegrationChecks.integrated_client U B J K C L RV.State _ it v key bits fallback r₁ r₂ d pub 0
    dep coins live (classified game tag input) plans (fun c => Chronology.seen (logs c)) impl
    (fun c => app (input (tag c))) exception e tag (runs ∘ input) unique
    (fun c hc => (audit (ideal c hc)).1) (fun c hc => (audit (ideal c hc)).2)
    (compare coins e v key game plans tag input switch)
    (fun c hc good id claim pair => records (returns c hc good id claim pair)) joint

#print axioms audit
#print axioms compare
#print axioms small_ensemble
#print axioms records
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.Certificates
end
