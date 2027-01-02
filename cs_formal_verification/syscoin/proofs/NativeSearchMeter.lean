import NativeAdaptiveOracle

/-!
SYSCOIN. Account for fresh candidate requests before the work predicate is known.
An exact reread of the same fixed request and test reuses its original answer.
Histories have the newest pair first. The guarded strategy is a proof device.
No production prover limit or bound on an outside party's work follows from it.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Search
open NativeAttempts FreshTrials QueryOracle QueryOracle.History
open scoped Classical

structure Bank where
  ss : List Slot
  l : Nat
  m : Nat

def retry (s : Slot) (b : Bank) : Option Bank :=
  match s, b.l, b.m with
  | .lookup _, l+1, m => some ⟨b.ss,l,m⟩
  | .memory, l, m+1 => some ⟨b.ss,l,m⟩
  | _, _, _ => none

def spend (tag : Option Slot) (b : Bank) : Option Bank :=
  match tag with
  | none => some b
  | some s => if s ∈ b.ss then some { b with ss := b.ss.erase s } else retry s b

theorem debit {tag : Option Slot} {b t : Bank} (paid : spend tag b = some t) :
    Debit tag b.ss b.l b.m t.ss t.l t.m := by
  cases tag with
  | none =>
    obtain rfl := Option.some.inj paid
    exact .idle ..
  | some s =>
    simp only [spend] at paid
    split at paid
    · next h =>
      obtain rfl := Option.some.inj paid
      obtain ⟨a,c,_,eq,out⟩ := List.exists_erase_eq h
      change Debit _ b.ss _ _ (b.ss.erase s) _ _
      rw [out,eq]
      exact .use a c s b.l b.m
    · obtain ⟨ss,l,m⟩ := b
      cases s <;> cases l <;> cases m <;> simp only [retry] at paid <;>
        cases paid <;> first | exact .retryLookup .. | exact .retryMemory ..

variable {J M : Type} {space : Finset M} [DecidableEq J]
    (test : J → Action space) (start : Bank)

def tag (h : Past J (Reply M)) (j : J) : Option Slot :=
  if answerAt j h = none then (test j).slot else none

def balance : Past J (Reply M) → Option Bank
  | [] => some start
  | (j,_) :: h => (balance h).bind (spend (tag test h j))

theorem reread (h : Past J (Reply M)) (j : J) (x a : Reply M)
    (seen : answerAt j h = some a) :
    balance test start ((j,x)::h) = balance test start h := by
  simp only [balance,tag,seen,reduceCtorEq,↓reduceIte]
  cases balance test start h <;> rfl

variable (ask : Strategy J (Reply M))

def guarded (h : Past J (Reply M)) : Option J :=
  match ask h with
  | none => none
  | some j =>
    if ((balance test start h).bind (spend (tag test h j))).isSome then some j else none

theorem funded {past : List (Reply M)} {b : Bank}
    (eq : balance test start (transcript (guarded test start ask) past) = some b) :
    ∃ t : Bank, Debit (billed (guarded test start ask) test past).slot b.ss b.l b.m t.ss t.l t.m ∧
      ∀ x, balance test start (transcript (guarded test start ask) (x :: past)) = some t := by
  let g := guarded test start ask
  change balance test start (transcript g past) = some b at eq
  change ∃ t : Bank, Debit (billed g test past).slot b.ss b.l b.m t.ss t.l t.m ∧
      ∀ x, balance test start (transcript g (x :: past)) = some t
  cases step : g (transcript g past) with
  | none =>
    refine ⟨b,?_,?_⟩
    · simp only [billed,route,step,Action.slot]
      exact .idle ..
    · intro x
      simp only [transcript,step,eq]
  | some j =>
    have pay : ∃ t, spend (tag test (transcript g past) j) b = some t := by
      change guarded test start ask (transcript g past) = some j at step
      unfold guarded at step
      split at step
      · contradiction
      split at step
      · next paid =>
        cases step
        rw [eq,Option.bind_some] at paid
        exact Option.isSome_iff_exists.mp paid
      · contradiction
    obtain ⟨t,paid⟩ := pay
    refine ⟨t,?_,?_⟩
    · have id : (billed g test past).slot = tag test (transcript g past) j := by
        by_cases e : answerAt j (transcript g past) = none <;>
          simp only [billed,route,step,e,tag,↓reduceIte,Action.slot]
      rw [id]
      exact debit paid
    · intro x
      simp only [transcript,step,balance,eq,Option.bind_some,paid]

theorem coverage (q : Nat) :
    Covered (billed (guarded test start ask) test) q [] start.ss start.l start.m := by
  suffices ∀ (past : List (Reply M)) (b : Bank),
      balance test start (transcript (guarded test start ask) past) = some b →
      Covered (billed (guarded test start ask) test) q past b.ss b.l b.m from
    this [] start rfl
  induction q with
  | zero => intro past b _; trivial
  | succ n ih =>
    intro past b eq
    obtain ⟨t,pay,step⟩ := funded test start ask eq
    exact ⟨_,_,_,pay,fun x _ _ => ih _ t (step x)⟩

variable (f : J → Reply M)

theorem prefix_paid (q : Nat) (h : Past J (Reply M))
    (paid : (balance test start (Procedure.terminal ask f q h)).isSome) :
    (balance test start h).isSome := by
  induction q generalizing h with
  | zero => exact paid
  | succ n ih =>
    rw [Procedure.terminal] at paid
    split at paid
    · exact paid
    · have step := ih _ paid
      rw [balance] at step
      cases eq : balance test start h
      · simp [eq] at step
      · rfl

theorem same (q : Nat) (h : Past J (Reply M))
    (paid : (balance test start (Procedure.terminal ask f q h)).isSome) :
    Procedure.terminal (guarded test start ask) f q h = Procedure.terminal ask f q h := by
  induction q generalizing h with
  | zero => rfl
  | succ n ih =>
    cases step : ask h with
    | none => simp only [Procedure.terminal,guarded,step]
    | some j =>
      simp only [Procedure.terminal,step] at paid
      have ok := prefix_paid test start ask f n _ paid
      rw [balance] at ok
      have go : guarded test start ask h = some j := by simp [guarded,step,ok]
      simp only [Procedure.terminal,go,step]
      exact ih _ paid

#print axioms debit
#print axioms reread
#print axioms funded
#print axioms coverage
#print axioms prefix_paid
#print axioms same
end Ledger.NativeAdaptiveOracle.Search
end
