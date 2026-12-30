import MemorySlice
import NativeWorkFiniteReturns

/-!
Count potentially uncovered returns on a uniform *external* bit tape.
A leaf represents all completions of a consumed prefix. A rejected
branch still contributes to the denominator. A branch without evidence
costs its full cardinality, including any unexamined suffix.

The tree is a certificate for a chosen experiment. A successful sample
does not justify a constant leaf or the distribution of a deployed caller.
No leaf discharges the ideal audit or fixed-hash comparison.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReturnClasses
open Finset WorkView WorkStops.CPU NativeChain NativeReceiptBudget
open ReleaseReadback (model)
open ReleaseCertificate (observation Prepared Capture)
open V33.Guest (key)
open Integrated (quota)
open GuestInput
open scoped Classical
attribute [local irreducible] Fintype.card NativeMemoryTrials.space NativeSampler.limit model

abbrev Tape (n : Nat) := Fin n → Bool

/-- The caller may stop at any prefix. The type index counts remaining
bits and prevents reading past the end of the population's tape. -/
inductive Tree (X : Type) : Nat → Type where
  | closed {n : Nat} (x : X) : Tree X n
  | unknown {n : Nat} : Tree X n
  | split {n : Nat} (no yes : Tree X n) : Tree X (n+1)

variable {X : Type} {n : Nat}

def read : {n : Nat} → Tree X n → Tape n → Option X
  | _,.closed x,_ => some x
  | _,.unknown,_ => none
  | _,.split no yes,c => read (if c 0 then yes else no) (fun i => c i.succ)

def mass : {n : Nat} → Tree X n → Nat
  | _,.closed _ => 0
  | n,.unknown => 2^n
  | _,.split no yes => mass no + mass yes

theorem population (n : Nat) : (univ : Finset (Tape n)).card = 2^n := by
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem count (t : Tree X n) :
    (univ.filter fun c => read t c = none).card = mass t := by
  induction t with
  | closed => simp [read,mass]
  | unknown => simp only [read,filter_true,mass,population]
  | @split n no yes l r =>
    rw [← QueryOracle.Block.sum_restrict,Fintype.sum_bool]
    have part (b : Bool) :
        QueryOracle.Block.restrict (univ.filter fun c => read (.split no yes) c = none) b =
          univ.filter fun c => read (if b then yes else no) c = none := by
      ext c
      rw [QueryOracle.Block.restrict,mem_filter,mem_filter,mem_filter]
      simp only [mem_univ,true_and,QueryOracle.Block.front,read,Fin.cons_zero,Fin.cons_succ]
    rw [part,part]
    simp only [Bool.false_eq_true,ite_false,ite_true,l,r,mass,Nat.add_comm]

/-- Altering any unexamined suffix leaves the decision unchanged.
For a split the chosen child alone determines how many bits matter. -/
def used : {n : Nat} → Tree X n → Tape n → Nat
  | _,.closed _,_ | _,.unknown,_ => 0
  | _,.split no yes,c => used (if c 0 then yes else no) (fun i => c i.succ) + 1

theorem stable (t : Tree X n) (a b : Tape n)
    (same : ∀ i : Fin n, i.val < used t a → a i = b i) :
    read t a = read t b := by
  induction t with
  | closed | unknown => simp only [read]
  | @split n no yes l r =>
    have first := same 0 (by rw [used]; exact Nat.zero_lt_succ _)
    rw [read,read,← first]
    cases h : a 0
    · apply l
      intro i hi
      apply same i.succ
      simpa only [used,h,Bool.false_eq_true,ite_false,Fin.val_succ,Nat.succ_lt_succ_iff] using hi
    · apply r
      intro i hi
      apply same i.succ
      simpa only [used,h,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff] using hi

/-- A representative with a returned result must carry the original
capture, including reservation replay and release readback, exactly once.
A rejected class only needs the universal no-return correspondence. -/
structure Row (J K : Type) where
  game : Scenario J K
  plan : Plan J
  logs : List (Chronology.Record J)
  result : Option (Digest × Digest)

variable {J K L : Type} [DecidableEq J] {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}

def clean (bits : Nat) (fallback : Adapter.Reader) (x : Row J K) : Prop :=
  x.result ≠ none → Capture x.game x.plan bits fallback x.logs x.result

def certified (P : X → Prop) : {n : Nat} → Tree X n → Prop
  | _,.closed x => P x
  | _,.unknown => True
  | _,.split no yes => certified P no ∧ certified P yes

theorem covered {t : Tree X n} {P : X → Prop} (proof : certified P t)
    (c : Tape n) {x : X} (hit : read t c = some x) : P x := by
  induction t with
  | closed y =>
    rw [read] at hit
    cases Option.some.inj hit
    exact proof
  | unknown => simp [read] at hit
  | split no yes l r =>
    rw [read] at hit
    split at hit
    · exact r proof.2 _ hit
    · exact l proof.1 _ hit

/-- Equality is required for all completions of each certified return.
For an unknown subtree the actual execution need not be constant. -/
def faithful (t : Tree (Row J K) n) (run : Tape n → Row J K) : Prop :=
  ∀ c x, read t c = some x →
    (run c).result = x.result ∧ (x.result ≠ none → run c = x)

def uncovered (bits : Nat) (fallback : Adapter.Reader) (x : Row J K) : Prop :=
  ¬ clean bits fallback x

theorem exception_count (t : Tree (Row J K) n) (run : Tape n → Row J K)
    (proof : certified (clean bits fallback) t) (same : faithful t run) :
    (univ.filter fun c => (run c).result ≠ none ∧ uncovered bits fallback (run c)).card ≤ mass t := by
  rw [← count]
  apply card_le_card
  intro c h
  obtain ⟨inSet,ret,bad⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨inSet,?_⟩
  cases hit : read t c with
  | none => rfl
  | some x =>
    obtain ⟨out,link⟩ := same c x hit
    have eq := link (out ▸ ret)
    exact (bad (eq.symm ▸ covered proof c hit)).elim

/-- One unresolved prefix of length k in a tape of length n+k
contributes all 2^n suffixes. This is a count, not a production rate. -/
def path (x : X) (n : Nat) : (k : Nat) → Tree X (n+k)
  | 0 => .unknown
  | k+1 => .split (.closed x) (path x n k)

theorem path_mass (x : X) (n k : Nat) : mass (path x n k) = 2^n := by
  induction k with
  | zero => rw [path,mass,Nat.add_zero]
  | succ k ih => rw [path,mass,mass,ih,Nat.zero_add]

/-- The same unresolved rate can have different integer thresholds.
One prefix and its eight completions are charged before rounding. -/
theorem boundaries (x : X) :
    FiniteReturns.fits (2^144) (mass (path x 0 144)) 0 ∧
    ¬ FiniteReturns.fits (2^147) (mass (path x 3 144)) 0 := by
  rw [path_mass,path_mass]
  simp only [FiniteReturns.fits,FiniteReturns.limit,FiniteReturns.base]
  decide +kernel

variable [Fintype J]


/-- Use the exact whole-count test on the original tape population.
The code tree controls the exception count only. In particular, the
walk and ideal obligations still range over the original experiment. -/
theorem receipt_140 (valid : Digest → Prop) (width : 32 ≤ bits)
    (t : Tree (Row J K) n) (run : Tape n → Row J K)
    (proof : certified (clean bits fallback) t) (same : faithful t run)
    (e : Nat) (tag : Tape n → L) (input : L → Data)
    (unique : ∀ c, Function.Injective (run c).game.req)
    (ideal : ∀ c, Prepared (gatedGame (fun i => (run i).game) tag input quota
      (fun i => (run i).plan) c) (run c).plan valid bits fallback r₁ r₂ d)
    (walk : SwitchCoupling.Walk
      (SwitchCoupling.fixedTicket univ e (model valid) key
        (fun i => (run i).game) (fun i => (run i).plan) tag)
      (SwitchCoupling.tableTicket univ e (model valid) key
        (fun i => (run i).game) (fun i => (run i).plan) tag))
    (room : FiniteReturns.fits (2^n) (mass t)
      (r₁+r₂+d+ReleaseCertificate.cost walk.total (2^n * Fintype.card (Table e) * walk.common))) :
    (univ.filter fun c => wrong (model valid)
      (observation (input (tag c)) (run c).result)).card * 2^140 ≤ 2^n := by
  have bound := exception_count t run proof same
  rw [← population n] at room ⊢
  have fit : FiniteReturns.fits (univ : Finset (Tape n)).card
      (univ.filter fun c => (run c).result ≠ none ∧ uncovered bits fallback (run c)).card
      (r₁+r₂+d+ReleaseCertificate.cost walk.total
        ((univ : Finset (Tape n)).card * Fintype.card (Table e) * walk.common)) := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left bound _)) room
  have justified (c : Tape n) (_ : c ∈ (univ : Finset (Tape n)))
      (double : ¬ uncovered bits fallback (run c)) (ret : (run c).result ≠ none) :
      Capture (run c).game (run c).plan bits fallback (run c).logs (run c).result :=
    (Classical.byContradiction (show ¬ ¬ clean bits fallback (run c) from double)) ret
  exact (FiniteReturns.receipt_140 (C := Tape n) (J := J) (K := K) (L := L)
    (fallback := fallback) (r₁ := r₁) (r₂ := r₂) (d := d) valid width univ univ_nonempty
    (fun i => (run i).game) (fun i => (run i).plan) (fun i => (run i).logs)
    (fun i => (run i).result) (fun i => uncovered bits fallback (run i))
    e tag input (fun i _ => unique i) (fun i _ => ideal i) walk
    justified fit).2

#print axioms population
#print axioms count
#print axioms stable
#print axioms covered
#print axioms exception_count
#print axioms path_mass
#print axioms boundaries
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReturnClasses
end
