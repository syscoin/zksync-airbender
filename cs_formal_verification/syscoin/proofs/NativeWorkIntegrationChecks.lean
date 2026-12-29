import NativeWorkGate
import NativeWorkReservation
import NativeWorkWidths
import NativeWorkCounters
import NativeWorkIntegrated

/-!
Independent FF09 integration checks. These compare the registered
definitions with literal schedule operands, exercise both sides of the
rounding boundary, and combine the reservation and receipt interfaces.
The archive supplies two terminal slots. Its four-program prefix is
synthetic. Actual Rust emissions, complete event coverage and the
fixed-hash comparison still require evidence.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.IntegrationChecks
open WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open WorkView Adapter Finset
open scoped Classical

/- Literal lookup width and ordered WHIR operands from
   prover_pipeline/src/work_schedule.rs at a754664. These lists retain
   repeated operands. The standalone zero-width lookup is a real start. -/
theorem all_operands (k : Kind) :
    ((table .ff09 k).work, Widths.ff09 k) =
      let l20_2x : List Nat :=
        [2, 8, 18, 17, 17, 17, 17, 5, 15, 16, 16, 16, 16, 2, 15, 14, 14,
         14, 14, 15, 13, 13, 13, 13, 15]
      let l22_2x : List Nat :=
        [10, 9, 20, 17, 17, 17, 17, 17, 17, 8, 18, 17, 17, 17, 17, 17, 6,
         17, 17, 17, 17, 17, 17, 5, 17, 17, 17, 17, 17, 17, 17]
      let l22_8x : List Nat :=
        [10, 9, 19, 17, 17, 17, 17, 7, 17, 15, 15, 15, 15, 6, 18, 15, 15,
         15, 15, 4, 17, 14, 14, 14, 14, 3, 17, 13, 13, 13, 13, 18]
      let l23_2x : List Nat :=
        [9, 5, 9, 20, 17, 17, 17, 17, 17, 8, 18, 18, 18, 18, 18, 18, 7,
         17, 18, 18, 18, 18, 18, 5, 17, 18, 18, 18, 18, 17]
      let l24_2x : List Nat :=
        [11, 7, 11, 21, 19, 19, 19, 19, 19, 10, 18, 19, 19, 19, 19, 19, 8,
         17, 19, 19, 19, 19, 19, 7, 17, 19, 19, 19, 19, 5, 17, 19, 19, 19, 17]
      let l24_4x : List Nat :=
        [10, 6, 10, 19, 18, 18, 18, 18, 9, 18, 18, 18, 18, 18, 7, 17, 17,
         17, 17, 17, 6, 17, 16, 16, 16, 16, 4, 18, 15, 15, 15, 15, 17]
      match k with
      | .add_sub_lui_auipc_mop => (3, l24_2x)
      | .bigint_with_extended_control => (3, l22_2x)
      | .blake2_g_function => (3, l22_2x)
      | .blake2_with_extended_control => (3, l22_8x)
      | .inits_and_teardowns => (0, l24_2x)
      | .jump_branch_slt => (4, l24_2x)
      | .keccak_chi5 => (2, l22_2x)
      | .keccak_column_parity => (3, l22_2x)
      | .keccak_special5 => (4, l22_2x)
      | .keccak_theta_rho => (3, l22_2x)
      | .mem_subword_only => (4, l24_2x)
      | .mem_word_only => (3, l24_2x)
      | .sha256_group4 => (3, l20_2x)
      | .shift_binop => (4, l24_2x)
      | .unified_reduced_machine => (5, l24_4x)
      | .unsigned_mul_div => (3, l23_2x)
    := by
  cases k <;> decide +kernel

/-- Two terminal slots contribute 65 WHIR starts. The other inputs are
two lookups and one memory check. No prefix is inferred from this sum. -/
theorem terminal_inputs :
    (Widths.ff09 .unified_reduced_machine).length +
    (Widths.ff09 .blake2_with_extended_control).length + 2 + 1 = 68 := by
  rw [Widths.terminal.1, Widths.terminal.2.1]

/-- Pair the forward logs by occurrence. Reversing the program lists
does not reverse the work order within a program. -/
private theorem reverse_pairs {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.reverse ys.reverse := by
  have append_one {as : List α} {bs : List β} {x : α} {y : β}
      (pairs : List.Forall₂ R as bs) (one : R x y) :
      List.Forall₂ R (as ++ [x]) (bs ++ [y]) := by
    induction pairs with
    | nil => exact .cons one .nil
    | cons p _ ih => exact .cons p ih
  induction h with
  | nil => exact .nil
  | cons p _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact append_one ih p

/-- A checked return excludes other CPU entries in this replay. Only
the returned branch receives the WHIR start bound. -/
theorem returned_scope {α : Type} {used : Bool} {xs : List (Reservation.Attempt α)}
    {out : Reservation.Output α} {logs : List (List Widths.Entry)}
    (ok : Reservation.replay ⟨54,54,5⟩ used xs = true)
    (hit : out ∈ Reservation.returned xs)
    (logged : List.Forall₂ (fun r es => Widths.captureOK Widths.ff09 r es = true) out.runs logs) :
    Reservation.returned xs = [out] ∧
    check ⟨54,54,5⟩ (Reservation.launches xs) = true ∧
    ((Reservation.observed xs).filterMap Widths.whir).length ≤ 1890 ∧
    ∃ pre a post, xs = pre ++ a :: post ∧ a.entered = true ∧ a.output = some out ∧
      ∀ t ∈ pre ++ post, t.claimed = false ∧ t.entered = false ∧ t.jobs = 0 ∧
        t.events = [] ∧ t.output = none := by
  obtain ⟨_,_,one,_,_,_,paid⟩ := Reservation.sole_output ok hit
  exact ⟨one, paid, Widths.ff09_scope ok hit (reverse_pairs logged),
    Reservation.no_other_entry ok hit⟩

/-- An interruption consumes the scope and preserves the entire observed
prefix. There is no numerical bound on that prefix here. -/
theorem stopped_scope {α : Type} {b : Quota} {used : Bool}
    {xs : List (Reservation.Attempt α)} {a : Reservation.Attempt α}
    (ok : Reservation.replay b used xs = true) (mem : a ∈ xs)
    (owns : a.claimed = true) (no : a.output = none) :
    Reservation.claims xs = [a] ∧ Reservation.returned xs = [] ∧
    Reservation.observed xs = a.events ∧ Reservation.jobs xs = a.jobs := by
  obtain ⟨claims,empty⟩ := Reservation.interrupted ok mem owns no
  obtain ⟨_,_,events,jobs,_⟩ := Reservation.exclusive ok mem owns
  exact ⟨claims,empty,events,jobs⟩

section
open NativeWorkSchedule NativeWorkSchedule.Counters

/-- One completed search, potentially many tested candidates and several
passes. Discard exactly the selected occurrence when counting other passes. -/
theorem one_search {wins : Predicate} {r : Report}
    (faithful : Recorded (wins r.seed r.bits) r.prefixes r.passes)
    (won : r.winner ∈ r.passes.filterMap id) :
    (candidates r.prefixes).length = r.prefixes.sum ∧
    (otherPasses wins r).length = (r.passes.filterMap id).length - 1 ∧
    (otherPasses wins r).length < r.prefixes.length := by
  obtain ⟨tested,passed,_,cap⟩ := selected faithful won
  exact ⟨tested, by omega, by omega⟩

/-- Each extra verification increments checks without another search. -/
theorem checks_by_width {wins : Predicate} {es : List Event} {extras : List Width}
    {before after : Width → Counts} (linked : Linked wins es extras)
    (ok : reconcile before after es = true) (w : Width) :
    (after w).checks = (before w).checks +
      ((tally (work wins w) es).checks + extras.count w) :=
  congrArg Counts.checks ((checked_counts linked).mp ok w)
end

/-- Independent component maxima, both sides priced by their maximum,
and a single upward rounding for the overlap. All costs use 2⁻²⁰⁹. -/
theorem cpu_ledger :
    workers = 192 ∧ 54 * lookupPrice = 23565788502365306880 ∧
    memoryPrice workers (54 * 2^27 + 5 * 33) = 531866120901485395968 ∧
    54 * localPrice = 4676993523770720256 ∧
    meanLimit workers 54 5 = 531628032 ∧ distinctLimit 54 5 = 1088357900348863545344 ∧
    cpuOverlap workers 54 5 = 102780285380198401 ∧
    price workers 54 54 5 (54 * localPrice) 0 0 = 560211683213001621505 ∧
    target = 2^69 ∧ 560211683213001621505 + 30084127145704030207 = target := by
  decide +kernel

/-- A typed client of the public gate, preserving arbitrary quotas and
the original external sample, including rejections. -/
theorem gate_client {J K : Type} (b : Quota) [Fintype J] {C : Type}
    (coins : Finset C) (live : coins.Nonempty) (plans : C → Plan J)
    (game : C → Scenario J K) (book : C → Seen J) (impl : C → Outcome)
    {v : Release} {key : Boundary.Hash} {bits width a r d e delta m : Nat}
    {fallback : Adapter.Reader} (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Paid (gated b (plans c) (game c)) v key bits fallback
      width b.lookups b.components b.programs a r d)
    (adv : excess v key coins (fun c => gated b (plans c) (game c)) e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)))
    (corr : (coins.filter fun c =>
      ¬ certified b (plans c) (game c) v key (book c) (impl c)).card *
        2^209 ≤ m * coins.card)
    (room : price width b.lookups b.components b.programs a r d + units delta + m ≤ target) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  @gated_140 J K b _ C coins live plans game book impl v key bits width a r d e delta m
    fallback p paid adv corr room

#print axioms all_operands
#print axioms terminal_inputs
#print axioms returned_scope
#print axioms stopped_scope
#print axioms one_search
#print axioms checks_by_width
#print axioms cpu_ledger
#print axioms gate_client
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.IntegrationChecks

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.IntegrationChecks
open QueryOracle FreshTrials Finset WorkView WorkStops.CPU
open NativeMemoryTrials (space)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine Adapter
open RetainedEpilogue RetainedEpilogue.Unified
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

private theorem group_starts (xs : List Start) :
    ∃ l ns, xs.Perm (grouped l ns) := by
  induction xs with
  | nil => exact ⟨0,[],.nil⟩
  | cons a xs ih =>
    obtain ⟨l,ns,p⟩ := ih
    cases a with
    | lookup =>
      refine ⟨l+1,ns,?_⟩
      rw [grouped,List.replicate_succ,List.cons_append]
      exact p.cons _
    | memory n =>
      refine ⟨l,n :: ns,?_⟩
      rw [grouped,List.map_cons]
      exact (p.cons _).trans List.perm_middle.symm

/-- Supply the inventory conjunct of receipt_140.records and replay the
same visible history. The alignment covers the whole chronological scope,
including abandoned starts. There is no unaccounted trailing batch.
This only concerns a checked return. It does not construct Simulates. -/
theorem reserved_replay {J K α : Type} {b : Quota} {used : Bool}
    {xs : List (Reservation.Attempt α)} {ticket : Reservation.Output α}
    {s : Scenario J K} {h : Seen J} {plan : Plan J}
    (ok : Reservation.replay b used xs = true)
    (hit : ticket ∈ Reservation.returned xs)
    (align : Bridge.Aligned plan h (Reservation.observed xs))
    (ev : HashRead.Evidence s h) (fuel : h.length ≤ s.fuel) (halt : s.next h = none) :
    (∃ lookups sizes, (issued plan h).Perm (grouped lookups sizes) ∧
      outputCheck b lookups sizes = true) ∧ fixed (gated b plan s) = fixed s := by
  have starts : (issued plan h).Perm (Reservation.launches xs) := Bridge.aligned_starts plan align
  obtain ⟨_,_,_,_,_,_,paid⟩ := Reservation.sole_output ok hit
  obtain ⟨l,ns,p⟩ := group_starts (Reservation.launches xs)
  have matched := starts.trans p
  have passed := (output_spec b _ _ _ matched).mpr ((check_perm b starts).mpr paid)
  exact ⟨⟨l,ns,matched,passed⟩,
    checked_replay b plan s h (HashRead.complete_log ev fuel halt) l ns matched passed⟩

/-- Construct the local field of Ideal with at most one allocated first
shift per Unified slot. The residual still requires coverage and counts.
No term for the first shift is charged again in otherUnified. -/
theorem local_from_rows {J K ι : Type} [Fintype J] (t : Scenario J K) (v : Release)
    {n : Nat} (view : Gkr.Local.MainIndex n → Gkr.Local.View J)
    (ids : Finset ι) (tr : ι → Composition.VectorTable J → WhirLocal.Trial)
    (fresh : ∀ i, Gkr.Local.Fresh (view i))
    (laws : ∀ i ∈ ids, WhirLocal.Laws (tables J space) (tr i))
    (F : Composition.Family J)
    (cover : ∀ f, LocalComposition.residual t v view ids tr f → F.occurs f)
    (counted : F.Counted) (slots : n ≤ 54) (paired : ids.card ≤ n)
    (cost : F.total ≤ n * LocalComposition.otherUnified +
      (n - ids.card) * 2^54 + (54 - n) * localPrice) :
    Integrated.LocalEvidence t v :=
  ⟨n,view,ι,ids,tr,⟨fresh⟩,laws,F,cover,counted,LocalComposition.row_room slots paired cost⟩

/-- Exact elimination of the allocation m. Count just the returned
exceptions, but multiply the available units by the full sample count.
Positivity prevents a vacuous test on the empty sample. -/
theorem shared_room (N E r d pub sem : Nat) (live : 0 < N) :
    E * 2^209 + (r + d + units (pub + sem)) * N ≤ 30084127145704030207 * N ↔
      ∃ m : Nat, E * 2^209 ≤ m * N ∧
        (r + d + m) * 2^47 + pub + sem ≤ 30084127145704030207 * 2^47 := by
  let spent := r + d + units (pub + sem)
  let cap := 30084127145704030207
  constructor
  · intro h
    have fits : spent ≤ cap := Nat.le_of_mul_le_mul_right
      ((Nat.le_add_left _ _).trans h) live
    refine ⟨cap - spent, ?_, (Integrated.room_iff ..).mp ((fixture_room ..).mpr ?_)⟩
    · change E * 2^209 + spent * N ≤ cap * N at h
      rw [Nat.sub_mul]
      exact Nat.le_sub_of_add_le h
    · exact (Nat.add_sub_of_le fits).le
  · rintro ⟨m,exception,room⟩
    have used : spent + m ≤ cap :=
      (fixture_room ..).mp ((Integrated.room_iff ..).mpr room)
    have total := Nat.mul_le_mul_right N used
    rw [Nat.add_mul] at total
    change E * 2^209 + spent * N ≤ cap * N
    exact (Nat.add_le_add_right exception _).trans ((Nat.add_comm _ _).le.trans total)

/-- Arithmetic boundary tests only. These synthetic values are not rates
for any primitive. Combining the two hash costs saves one ceiling here. -/
theorem room_edges :
    units (1 + (2^47 - 1)) = 1 ∧ units 1 + units (2^47 - 1) = 2 ∧
    units (1 + 2^47) = 2 ∧
    (price workers 54 54 5 (54 * localPrice) 30084127145704030203 1 +
      units (1 + (2^47 - 1)) + 2 = target) ∧
    (price workers 54 54 5 (54 * localPrice) 30084127145704030203 1 +
      units (1 + 2^47) + 2 = target + 1) := by
  decide +kernel

/-- Consume the integrated root with one exact numerical check. Only
the exception numerator is restricted to returns. Simulation and ideal
evidence are still required for every external sample. -/
theorem integrated_client {U B J K C L σ : Type} [Fintype J]
    {it : Counted.Iterations U B} {v : Release} {key : Boundary.Hash}
    {bits : Nat} {fallback : Adapter.Reader} {r₁ r₂ d pub sem : Nat}
    (dep : ReturnBridge.Deployment v key bits it)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (book : C → Seen J) (impl : C → Outcome)
    (apps : C → ReturnBridge.Application σ) (exception : C → Prop)
    (e : Nat) (tag : C → L) (policy : L → Digest → Prop)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (sim : ∀ c ∈ coins, ∀ f,
      Bridge.Simulates (gated Integrated.quota (plans c) (game c)) workers f (plans c))
    (ideal : ∀ c ∈ coins,
      Integrated.Ideal it (gated Integrated.quota (plans c) (game c)) v key bits fallback r₁ r₂ d)
    (dist : DecisionTransfer.Comparison coins e v key
      (fun c => gated Integrated.quota (plans c) (game c)) tag policy pub sem)
    (records : ∀ c ∈ coins, ¬ exception c → ∀ id claim,
      (impl c).result = some (id,claim) →
      HashRead.Evidence (game c) (book c) ∧
      (book c).length ≤ (game c).fuel ∧ (game c).next (book c) = none ∧
      ∃ a lookups sizes,
        ReturnBridge.OutputLink it v key bits fallback (game c) (book c) (impl c) a (apps c) id claim ∧
        (issued (plans c) (book c)).Perm (grouped lookups sizes) ∧
        outputCheck Integrated.quota lookups sizes = true)
    (joint : (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card * 2^209 +
      (r₁ + r₂ + d + units (pub + sem)) * coins.card ≤ 30084127145704030207 * coins.card) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card := by
  obtain ⟨m,exceptions,room⟩ :=
    (shared_room coins.card _ (r₁ + r₂) d pub sem (card_pos.mpr live)).mp joint
  exact @Integrated.receipt_140 U B J K C L σ _ it v key bits fallback r₁ r₂ d m pub sem
    dep coins live game plans book impl apps exception e tag policy unique sim ideal dist
    records exceptions room

#print axioms reserved_replay
#print axioms local_from_rows
#print axioms shared_room
#print axioms room_edges
#print axioms integrated_client
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.IntegrationChecks
