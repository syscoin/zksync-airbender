import NativeWorkBound
import NativeWorkView

/-!
SYSCOIN. Compare the receipt decision on an ensemble of fixed BLAKE2s
runs with that decision on fresh uniform word-list tables. The only
randomness on the concrete side is the external sample. The one-sided
decision advantage is an input. No distributional property of BLAKE2s
or independent sampling of Fiat–Shamir challenges is inferred here.

A second input covers trace and output correspondence. Check each visit
in order against the lookup or memory value model. Supplying the actual
trace, including discarded attempts, and establishing the provenance of
the seeds and headers remain external obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle FreshTrials Finset Adapter Audit WorkView
open NativeMemoryTrials (Draw space)
open NativeSampler.DrawLayout.Paired (tableHash)
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open scoped Classical
attribute [local irreducible] draws hits space Fintype.card NativeSampler.limit Statement.hash

def lookupRead (k : Read) (x : Nat × NativeSampler.LookupWork.Pair) : Visible :=
  match k with
  | .probe => .word x.1
  | .full => .lookup x

def memoryRead (k : Read) (x : Nat × Draw) : Visible :=
  match k with
  | .probe => .word x.1
  | .full => .memory x

/-- The work word and challenge response use the *same* pair of nonce limbs.
The header and nonce at a lookup determine the native work seed. -/
inductive NativeRead : Request → Bool → Read → Visible → Prop
  | lookup (k : Read) (b : Batch) (hdr : Words) (lo hi : Word) (nonce : b.nonce = [lo,hi]) :
    NativeRead (Statement.digest (NativeLookupHash.seed b hdr),Statement.nonce lo hi)
      false k (lookupRead k (NativeLookupHash.reply b hdr (0,())).1)
  | memory (k : Read) (s : Seed) (lo hi : Word) :
    NativeRead (Statement.digest s,Statement.nonce lo hi) true k
      (memoryRead k (NativeSampler.Memory.view (NativeMemoryStream.batch s lo hi)).1)

theorem native_read {r : Request} {m : Bool} {k : Read} {x : Visible}
    (h : NativeRead r m k x) :
    x = active m k (NativeSampler.DrawLayout.stream Statement.hash r.1 r.2) := by
  cases h with
  | lookup k b hdr lo hi nonce =>
    rw [(NativeLookupStream.matches_iff _ _ _ _).mp (NativeLookupHash.same hdr nonce (0,()))]
    cases k <;> rfl
  | memory k s lo hi =>
    rw [NativeMemoryStream.batch_eq]
    cases k <;> rfl

/-- Fix all external coins, including the choice of caller, before reading a table. -/
structure Scenario (J K : Type) where
  req : J → Request
  test : J → Action space
  trace : J → NativeSampler.Memory.Trace
  next : Caller J
  fuel : Nat
  finish : Seen J → Input K
  executes : Seen J → NativeChain.Digest → Prop
  extra : Log J → Bool

variable {J K : Type} (s : Scenario J K)

def mode := modeOf ∘ s.test
def ask := WorkView.lift (mode s) s.next
def visible := project (mode s) s.next

def authentic : Seen J → Prop
  | [] => True
  | (j,x) :: h => authentic h ∧
    ∃ k, s.next h = some (j,k) ∧ NativeRead (s.req j) (mode s j) k x

def complete (h : Seen J) : Prop :=
  authentic s h ∧ h.length ≤ s.fuel ∧ s.next h = none

def fixed := play s.next (atHash s.req (mode s) Statement.hash) s.fuel []

theorem prefix_play (h : Seen J) (ok : authentic s h) (len : h.length ≤ s.fuel) :
    fixed s = play s.next (atHash s.req (mode s) Statement.hash) (s.fuel - h.length) h := by
  induction h with
  | nil => rw [List.length_nil,Nat.sub_zero]; rfl
  | cons p h ih =>
    obtain ⟨j,x⟩ := p
    obtain ⟨valid,k,step,read⟩ := ok
    rw [List.length_cons] at len
    rw [ih valid (by omega),
        show s.fuel - h.length = (s.fuel - (h.length + 1)) + 1 by omega,
        play,step,native_read read]
    rfl

theorem full_play (h : Seen J) (ok : complete s h) : h = fixed s := by
  rw [prefix_play s h ok.1 ok.2.1]
  cases s.fuel - h.length with
  | zero => rfl
  | succ n => rw [play,ok.2.2]

/-- All padding choices and table encodings give this same visible log. -/
theorem recorded_blake (h : Seen J) (ok : complete s h) (e : Nat) (z : J → Raw) :
    h = visible s (blakeLog s.req s.test (ask s) s.fuel e z) :=
  (full_play s h ok).trans (WorkView.blake s.next s.req s.fuel s.test z).symm

variable (v : Release) (key : Boundary.Hash)

def decision (h : Seen J) : Prop :=
  hit v key (s.finish h) ∧ ¬ s.executes h (trial v (s.finish h)).claim

def idealCount (e : Nat) :=
  (univ.filter fun f : Table e => decision s v key
    (play s.next (atHash s.req (mode s) (tableHash f)) s.fuel [])).card

/-- Each fixed caller satisfies the same table obligations as cpu_units.
History bounds include rejected runs. -/
structure Paid [Fintype J] (bits : Nat) (fallback : Adapter.Reader)
    (width lookups components programs a r d : Nat) : Prop where
  unique : Function.Injective s.req
  hist : WorkStops.CPU.Histories s.test s.trace s.req (ask s) s.fuel
    width lookups components programs
  localBound : ((tables J space).filter
    (pending (ask s) s.fuel s.test (s.finish ∘ visible s) v s.extra)).card * 2^209 ≤
      a * (tables J space).card
  outside : ((tables J space).filter
    (rest (ask s) s.fuel (s.finish ∘ visible s) v s.extra)).card * 2^209 ≤
      r * (tables J space).card
  transport : ((tables J space).filter fun f =>
    discrepancy v key bits fallback (actual (ask s) s.fuel (s.finish ∘ visible s) f)
      (s.executes (visible s (calls (ask s) s.fuel f)))).card * 2^209 ≤
      d * (tables J space).card

def price (width lookups components programs a r d : Nat) :=
  WorkStops.CPU.allowance width lookups components programs + a + r + d +
    cpuOverlap width lookups programs

variable {bits width lookups components programs a r d : Nat} {fallback : Adapter.Reader}

/-- The visible decision does not depend on any dummy vector coordinates.
Cancel that positive factor before averaging over external samples. -/
theorem ideal_units [Fintype J] (p : Profile v key bits) (e : Nat)
    (paid : Paid s v key bits fallback width lookups components programs a r d) :
    idealCount s v key e * 2^209 ≤
      price width lookups components programs a r d * Fintype.card (Table e) := by
  have charge := (cpu_units s.req (ask s) s.fuel s.test s.trace paid.hist
    (s.finish ∘ visible s) (s.executes ∘ visible s) v s.extra fallback p
    paid.localBound paid.outside paid.transport e paid.unique).2
  change (sharedBad s.req (mode s) (WorkView.lift (mode s) s.next) s.fuel e
    (fun h => decision s v key (project (mode s) s.next h))).card * 2^209 ≤
      price width lookups components programs a r d * Fintype.card (Table e × (J → Raw)) at charge
  rw [WorkView.events (mode s) s.next s.req s.fuel (decision s v key),
    card_product,card_univ,Fintype.card_prod,Nat.mul_right_comm,← Nat.mul_assoc] at charge
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  exact Nat.le_of_mul_le_mul_right charge Fintype.card_pos

/-- Real successes must return the modeled identity and claim and preserve
execution of that claim. Rejections require no output comparison. -/
def conforms (h : Seen J) (out : Outcome) : Prop :=
  complete s h ∧ ∀ id claim, out.result = some (id,claim) →
    (outcome v key (s.finish h) (s.executes h)).result = some (id,claim) ∧
      (s.executes h claim → out.executes claim)

theorem transfer (p : Profile v key bits) (h : Seen J) (out : Outcome)
    (ok : conforms s v key h out) (bad : wrong v out) :
    decision s v key (fixed s) := by
  obtain ⟨id,claim,returned,fail⟩ := bad
  obtain ⟨same,runs⟩ := ok.2 id claim returned
  rw [← full_play s h ok.1]
  apply (wrong_iff p (s.finish h) (s.executes h)).mp
  exact ⟨id,claim,same,fail.imp_right (fun no yes => no (runs yes))⟩

variable {C : Type} (coins : Finset C) (game : C → Scenario J K) (e : Nat)

def fixedLoss :=
  coins.filter fun c => decision (game c) v key (fixed (game c))

/-- Scale both counts to the product space of external samples and tables.
Only positive excess in this protocol's wrong-receipt decision is charged.
The table on the fixed side serves solely to equalize denominators. -/
def excess :=
  (fixedLoss v key coins game).card * Fintype.card (Table e) -
    ∑ c ∈ coins, idealCount (game c) v key e

/-- Round an advantage in 2^-256 units upward to the ledger scale. -/
def units (delta : Nat) := (delta + (2^47 - 1)) / 2^47

theorem round_up {x n delta : Nat} (bound : x * 2^256 ≤ delta * n) :
    x * 2^209 ≤ units delta * n := by
  have up : delta ≤ units delta * 2^47 := by
    unfold units
    omega
  have paid := bound.trans (Nat.mul_le_mul_right n up)
  rw [show 256 = 209 + 47 by rfl,Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm (units delta)]
    at paid
  exact Nat.le_of_mul_le_mul_right paid (by decide)

/-- The advantage premise is about the single adaptive decision over
the supplied ensemble. No bound is assumed for the entire transcript. -/
theorem blake_units [Fintype J] (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Paid (game c) v key bits fallback width lookups components programs a r d)
    {delta : Nat}
    (advantage : excess v key coins game e * 2^256 ≤ delta * (coins.card * Fintype.card (Table e))) :
    (fixedLoss v key coins game).card * 2^209 ≤
      (price width lookups components programs a r d + units delta) * coins.card := by
  let b := price width lookups components programs a r d
  let t := Fintype.card (Table e)
  let n := ∑ c ∈ coins, idealCount (game c) v key e
  have cost : n * 2^209 ≤ b * (coins.card * t) := by
    unfold n
    rw [sum_mul]
    refine (sum_le_sum fun c hc => ideal_units (game c) v key p e (paid c hc)).trans_eq ?_
    rw [sum_const,smul_eq_mul,Nat.mul_left_comm]
  have add : (fixedLoss v key coins game).card * t ≤ n + excess v key coins game e := by
    unfold n t excess
    omega
  have all := (Nat.mul_le_mul_right (2^209) add)
  rw [Nat.add_mul,Nat.mul_right_comm] at all
  have h := all.trans (Nat.add_le_add cost (round_up advantage))
  rw [← Nat.add_mul,← Nat.mul_assoc] at h
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  exact Nat.le_of_mul_le_mul_right h Fintype.card_pos

variable (logbook : C → Seen J) (impl : C → Outcome)

def mismatches :=
  coins.filter fun c => ¬ conforms (game c) v key (logbook c) (impl c)

theorem split_loss (p : Profile v key bits) :
    (coins.filter fun c => wrong v (impl c)).card ≤
      (fixedLoss v key coins game).card + (mismatches v key coins game logbook impl).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro c hc
  obtain ⟨mem,w⟩ := mem_filter.mp hc
  apply mem_union.mpr
  by_cases ok : conforms (game c) v key (logbook c) (impl c)
  · exact .inl (mem_filter.mpr ⟨mem,transfer (game c) v key p _ _ ok w⟩)
  · exact .inr (mem_filter.mpr ⟨mem,ok⟩)

/-- The two new charges must fit *inside* the same budget as the CPU
histories and receipt errors. All probabilities use unconditional runs. -/
theorem concrete_140 [Fintype J] (live : coins.Nonempty) (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Paid (game c) v key bits fallback width lookups components programs a r d)
    {delta m : Nat}
    (advantage : excess v key coins game e * 2^256 ≤ delta * (coins.card * Fintype.card (Table e)))
    (correspondence : (mismatches v key coins game logbook impl).card * 2^209 ≤ m * coins.card)
    (room : price width lookups components programs a r d + units delta + m ≤ target) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card := by
  refine ⟨card_pos.mpr live,to_140 ?_ room⟩
  refine (Nat.mul_le_mul_right _ (split_loss v key coins game logbook impl p)).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (blake_units v key coins game e p paid advantage) correspondence

open WorkStops.CPU (workers localPrice)

/-- The 54-component example has one shared allowance for residual
errors, adapter loss, decision advantage and implementation mismatch. -/
theorem fixture_room (r d delta m : Nat) :
    price workers 54 54 5 (54 * localPrice) r d + units delta + m ≤ target ↔
      r + d + units delta + m ≤ 30084127145704030207 := by
  have bound := cpu_example.2.2.2.1
  unfold price
  omega

theorem rounding_edges :
    units 0 = 0 ∧ units 1 = 1 ∧ units (2^47) = 1 ∧ units (2^47 + 1) = 2 := by decide +kernel

#print axioms native_read
#print axioms prefix_play
#print axioms full_play
#print axioms recorded_blake
#print axioms ideal_units
#print axioms transfer
#print axioms round_up
#print axioms blake_units
#print axioms split_loss
#print axioms concrete_140
#print axioms fixture_room
#print axioms rounding_edges
end Ledger.NativeAdaptiveOracle.Blocks.Concrete
end
