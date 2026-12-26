import NativeRound

/-!
Airbender 06ce4450, native140 quadratic WHIR only. Projected coefficient
streams start after canonical field decoding. Other transcript operations,
work verification and all checks inducing the true polynomials are external.
-/
set_option autoImplicit false
namespace NC4.Whir
noncomputable section

open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact
open Polynomial NativeSampler
open scoped Classical

def horner (a b c x : L) := (c * x + b) * x + a

def rowPoly (a b c : L) : L[X] := (C c * X + C b) * X + C a

theorem row_eval (a b c x : L) : (rowPoly a b c).eval x = horner a b c x := by
  simp [rowPoly,horner]

theorem row_degree (a b c : L) : (rowPoly a b c).natDegree ≤ 2 := by
  have h : (C c * X + C b).natDegree ≤ 1 := natDegree_add_le_of_degree_le
    (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (by simp)
  exact natDegree_add_le_of_degree_le
    (le_trans natDegree_mul_le (Nat.add_le_add h natDegree_X_le)) (by simp)

theorem row_endpoints (q a b : L) :
    (rowPoly a b (tail₂ q a b)).eval 0 + (rowPoly a b (tail₂ q a b)).eval 1 = q := by
  rw [row_eval, row_eval]
  unfold horner
  exact Eq.trans (by ring) ((quadratic q a b _).mp rfl)

/-- Only the coefficient projection is consumed. Other reads, including
the PoW witness, are outside this input. Corrections consume no such rows. -/
inductive Event where
  | fold (powBits : Nat) (alpha : L)
  | adjust (delta : L)

inductive Op where
  | fold (powBits : Nat)
  | adjust
  deriving DecidableEq

def Event.op : Event → Op
  | .fold bits _ => .fold bits
  | .adjust _ => .adjust

def draws : List Op → Nat
  | [] => 0
  | .fold _ :: rest => draws rest + 1
  | .adjust :: rest => draws rest

/-- The actual order of operations in verify_whir_sumcheck_step. The three
coefficients returned in the middle are the full commitment projection. -/
def replay : List Event → L → List L → Option (L × List L × List L)
  | [], q, wire => some (q,[],wire)
  | .adjust delta :: es, q, wire => replay es (q + delta) wire
  | .fold _ alpha :: es, q, wire => do
    let ((a,b,c),after) ← readWhir q wire
    if a + (a + b + c) ≠ q then none else
    let (claim,rows,rest) ← replay es (horner a b c alpha) after
    return (claim,a :: b :: c :: rows,rest)

/-- The full uncompressed progression. The input and output claims of
successive rows are the same value except at explicit correction events. -/
inductive Progress : List Event → L → List L → List L → L → Prop where
  | done (q : L) : Progress [] q [] [] q
  | adjust {es q kept full final} (delta : L)
      (child : Progress es (q+delta) kept full final) :
      Progress (.adjust delta :: es) q kept full final
  | fold {es q kept full final a b c} (powBits : Nat) (alpha : L)
      (consistent : a + (a+b+c) = q)
      (child : Progress es (horner a b c alpha) kept full final) :
      Progress (.fold powBits alpha :: es) q (a :: b :: kept) (a :: b :: c :: full) final

variable {es : List Event} {q final : L} {kept full wire rest : List L}

theorem Progress.lengths (h : Progress es q kept full final) :
    kept.length = 2 * draws (es.map Event.op) ∧
    full.length = 3 * draws (es.map Event.op) := by
  induction h with
  | done => simp [draws]
  | adjust _ _ ih => exact ih
  | fold _ _ _ _ ih =>
    simp only [List.map_cons, Event.op, List.length_cons, draws]
    omega

theorem Progress.read (h : Progress es q kept full final) (suffix : List L) :
    replay es q (kept ++ suffix) = some (final, full, suffix) := by
  induction h with
  | done => rfl
  | adjust _ _ ih => exact ih
  | @fold es q kept full final a b c powBits alpha consistent _ ih =>
    rw [List.cons_append, List.cons_append, replay,
      (whir_exact q a b c (kept ++ suffix)).mpr consistent]
    simp [consistent,ih]

theorem replay_iff : replay es q wire = some (final,full,rest) ↔
    ∃ prefixRows, wire = prefixRows ++ rest ∧ Progress es q prefixRows full final := by
  constructor
  · intro h
    induction es generalizing q wire full with
    | nil =>
      simp [replay] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨[],rfl,.done _⟩
    | cons op es ih =>
      cases op with
      | adjust d =>
        obtain ⟨xs,eq,child⟩ := ih h
        exact ⟨xs,eq,.adjust d child⟩
      | fold bits alpha =>
        rw [replay] at h
        obtain ⟨⟨⟨a,b,c⟩,after⟩,got,afterRead⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rfl,consistency⟩ := whir_stream got
        dsimp only at afterRead
        rw [ite_eq_right (not_not.mpr consistency)] at afterRead
        obtain ⟨⟨last,rows,tail⟩,sub,returned⟩ := Option.bind_eq_some_iff.mp afterRead
        change some (last,a :: b :: c :: rows,tail) = some (final,full,rest) at returned
        obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj returned)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨xs,rfl,child⟩ := ih sub
        exact ⟨a :: b :: xs,rfl,.fold bits alpha consistency child⟩
  · rintro ⟨xs,rfl,h⟩
    exact h.read rest

/-- Fixed before the next draw. The actual polynomial and its folded endpoint
sum must be supplied by the surrounding WHIR argument. -/
structure Message (truth : L) where
  a : L
  b : L
  actual : L[X]
  degree : actual.natDegree ≤ 2
  endpoints : actual.eval 0 + actual.eval 1 = truth

abbrev Block := List Nat
attribute [local irreducible] NativeSampler.support
def point (x : Block) : L := encoding.point x

namespace Message
variable {truth : L}
def c (m : Message truth) (q : L) := tail₂ q m.a m.b
def update (m : Message truth) (q : L) (x : Block) := horner m.a m.b (m.c q) (point x)
def trueUpdate (m : Message truth) (x : Block) := m.actual.eval (point x)

theorem consistent (m : Message truth) (q : L) :
    m.a + (m.a + m.b + m.c q) = q := (quadratic ..).mp rfl

theorem hit_bound (m : Message truth) (mismatch : q ≠ truth) :
    ((support limit).filter (fun x => m.update q x = m.trueUpdate x)).card ≤ 729 * 2 := by
  let hit := ((support limit).filter (fun x => m.update q x = m.trueUpdate x))
  have member : ∀ x ∈ hit.toList, x ∈ support limit ∧ m.update q x = m.trueUpdate x :=
    by
      simp only [hit, Finset.mem_toList, Finset.mem_filter]
      exact fun _ hx => hx
  have diff : (rowPoly m.a m.b (m.c q)).eval 0 + (rowPoly m.a m.b (m.c q)).eval 1 ≠
      m.actual.eval 0 + m.actual.eval 1 := by
    rw [c, row_endpoints, m.endpoints]
    exact mismatch
  have h := one_round encoding (rowPoly m.a m.b (m.c q)) m.actual 2
    (row_degree ..) m.degree diff hit.toList hit.nodup_toList
    (fun x hx => (valid (member x hx).1).1)
    (fun x hx => (valid (member x hx).1).2)
    (fun x hx => by rw [row_eval]; exact (member x hx).2)
  rw [Finset.length_toList] at h
  exact h

end Message

/-- A path may choose its next message using every earlier draw. A correction
may also depend on the past but must affect both claims identically. -/
inductive Tree : List Op → L → L → Type where
  | done (claim truth : L) : Tree [] claim truth
  | adjust {ops q t} (d : L)
      (child : Tree ops (q+d) (t+d)) : Tree (.adjust :: ops) q t
  | fold {ops q t} (powBits : Nat) (msg : Message t)
      (child : (x : Block) → Tree ops (msg.update q x) (msg.trueUpdate x)) :
      Tree (.fold powBits :: ops) q t

structure Trace where
  events : List Event
  kept : List L
  full : List L
  claim : L
  truth : L

variable {ops : List Op} {truth : L}

def trace : {os : List Op} → {initial t : L} → Tree os initial t → (Nat → Block) → Trace
  | _, _, _, .done initial t, _ => ⟨[],[],[],initial,t⟩
  | _, _, _, .adjust d child, src =>
    let a := trace child src
    {a with events := Event.adjust d :: a.events}
  | _, initial, _, .fold bits msg child, src =>
    let a := trace (child (src 0)) (fun i => src (i+1))
    ⟨.fold bits (point (src 0)) :: a.events, msg.a :: msg.b :: a.kept,
      msg.a :: msg.b :: msg.c initial :: a.full, a.claim, a.truth⟩

theorem progress (tree : Tree ops q truth) (src : Nat → Block) :
    let t := trace tree src
    t.events.map Event.op = ops ∧ Progress t.events q t.kept t.full t.claim := by
  induction tree generalizing src with
  | done initial t => exact ⟨rfl,.done initial⟩
  | @adjust os initial t d child ih =>
    obtain ⟨order,checked⟩ := ih src
    exact ⟨congrArg (Op.adjust :: ·) order, .adjust d checked⟩
  | @fold os initial t bits msg child ih =>
    obtain ⟨order,checked⟩ := ih (src 0) (fun i => src (i+1))
    exact ⟨congrArg (Op.fold bits :: ·) order,
      .fold bits (point (src 0)) (msg.consistent initial) checked⟩

theorem trace_replay (tree : Tree ops q truth) (src : Nat → Block) (suffix : List L) :
    let t := trace tree src
    replay t.events q (t.kept ++ suffix) = some (t.claim, t.full, suffix) ∧
    t.kept.length = 2 * draws ops ∧ t.full.length = 3 * draws ops := by
  obtain ⟨order,h⟩ := progress tree src
  exact ⟨h.read suffix, by simpa only [order] using h.lengths⟩

/-- Count assignments of independent raw six-word blocks ending with equal
claims. Collisions are counted only when the terminal claims actually agree. -/
def terminalCount (domain : Finset Block) : {os : List Op} → {v t : L} → Tree os v t → Nat
  | _, _, _, .done v t => if v = t then 1 else 0
  | _, _, _, .adjust _ child => terminalCount domain child
  | _, _, _, .fold _ _ child => ∑ x ∈ domain, terminalCount domain (child x)

theorem count_le_all (domain : Finset Block) (tree : Tree ops q truth) :
    terminalCount domain tree ≤ domain.card ^ draws ops := by
  induction tree with
  | done v t => rw [terminalCount,draws,pow_zero];split <;> decide
  | adjust _ _ ih => exact ih
  | @fold os v t bits msg child ih =>
    rw [terminalCount, draws]
    calc
      _ ≤ ∑ _x ∈ domain, domain.card ^ draws os :=
        Finset.sum_le_sum fun x _ => ih x
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,pow_succ,Nat.mul_comm]

theorem mismatch_count (domain : Finset Block)
    (bound : ∀ {v t : L}, (msg : Message t) → v ≠ t →
      (domain.filter (fun x => msg.update v x = msg.trueUpdate x)).card ≤ 729*2)
    (tree : Tree ops q truth) (start : q ≠ truth) :
    terminalCount domain tree * domain.card ≤
      draws ops * (729 * 2) * domain.card ^ draws ops := by
  induction tree with
  | done v t => simp [terminalCount, start]
  | adjust d child ih =>
    exact ih (fun same => start (add_right_cancel same))
  | @fold os v t bits msg child ih =>
    let n := draws os
    let hit := fun x => msg.update v x = msg.trueUpdate x
    have one : (domain.filter hit).card ≤ 729*2 := bound msg start
    rw [terminalCount,draws,Finset.sum_mul]
    calc
      _ ≤ ∑ x ∈ domain, ((if hit x then domain.card ^ n * domain.card else 0) +
          n * (729*2) * domain.card ^ n) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases collision : hit x
        · rw [ite_eq_left collision]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (count_le_all domain (child x))) (Nat.le_add_right _ _)
        · rw [ite_eq_right collision,zero_add]
          exact ih x collision
      _ = (domain.filter hit).card * (domain.card ^ n * domain.card) +
          domain.card * (n * (729*2) * domain.card ^ n) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
            Finset.sum_const,smul_eq_mul,smul_eq_mul]
      _ ≤ (729*2) * (domain.card ^ n * domain.card) +
          domain.card * (n * (729*2) * domain.card ^ n) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ one) (Nat.le_refl _)
      _ = _ := by
        change _ = (n+1) * (729*2) * domain.card ^ (n+1)
        rw [pow_succ]
        ring

theorem fresh_draws (tree : Tree ops q truth) (start : q ≠ truth) :
    terminalCount (support limit) tree * 2^192 ≤ draws ops * 1458 * (2^192) ^ draws ops := by
  have h := mismatch_count (support limit) (fun msg h => msg.hit_bound h) tree start
  rw [NativeSampler.size,ext6_scale] at h
  exact h

/-- Enumerate every ordered assignment of n fresh blocks, including suffix
choices after a matching row. This definition is independent of the tree. -/
def assignments (domain : Finset Block) : Nat → (List Block → Nat) → Nat
  | 0, f => f []
  | n+1, f => ∑ x ∈ domain, assignments domain n (fun xs => f (x :: xs))

theorem assignments_size (domain : Finset Block) (n : Nat) :
    assignments domain n (fun _ => 1) = domain.card ^ n := by
  induction n with
  | zero => simp [assignments]
  | succ n ih =>
    rw [assignments]
    simp only [ih, Finset.sum_const, smul_eq_mul, pow_succ, Nat.mul_comm]

def feed (xs : List Block) (i : Nat) := xs[i]?.getD []

/-- Terminal equality after replaying the retained coefficients. -/
def accepted (tree : Tree ops q truth) (xs : List Block) : Nat :=
  let t := trace tree (feed xs)
  if replay t.events q t.kept = some (t.truth, t.full, []) then 1 else 0

theorem accepted_eq (tree : Tree ops q truth) (xs : List Block) :
    let t := trace tree (feed xs)
    accepted tree xs = if t.claim = t.truth then 1 else 0 := by
  have h := (trace_replay tree (feed xs) []).1
  rw [List.append_nil] at h
  simp only [accepted, h, Option.some.injEq, Prod.mk.injEq, and_true]

theorem terminal_exact (domain : Finset Block) (tree : Tree ops q truth) :
    assignments domain (draws ops) (accepted tree) = terminalCount domain tree := by
  induction tree with
  | done v t =>
    rw [draws, assignments, terminalCount]
    exact accepted_eq _ _
  | @adjust os v t d child ih =>
    have eq : accepted (Tree.adjust (q := v) (t := t) d child) = accepted child := by
      funext xs
      simp only [accepted_eq, trace]
      rfl
    rw [eq, draws, terminalCount, ih]
  | @fold os v t bits msg child ih =>
    rw [draws, assignments, terminalCount]
    apply Finset.sum_congr rfl
    intro x _
    have eq : (fun xs => accepted (Tree.fold (q := v) bits msg child) (x :: xs)) =
        accepted (child x) := by
      funext xs
      simp only [accepted_eq, trace]
      rfl
    rw [eq]
    exact ih x

theorem accepted_count (tree : Tree ops q truth) (start : q ≠ truth) :
    assignments (support limit) (draws ops) (accepted tree) * 2^192 ≤
    draws ops * 1458 * assignments (support limit) (draws ops) (fun _ => 1) := by
  rw [terminal_exact, assignments_size, NativeSampler.size, ext6_scale]
  exact fresh_draws tree start

/-- Positions 0..5 of a normal digest or 1..6 after a successful folding
work check. No distribution is inferred from a concrete digest. -/
abbrev Digest8 := Fin 8 → Fin NativeSampler.limit

def sample (powBits : Nat) (d : Digest8) : Draw limit :=
  fun i => d ⟨i.val + (if powBits = 0 then 0 else 1), by split <;> omega⟩

theorem plain_words (d : Digest8) : words (sample 0 d) =
    [(d 0).val,(d 1).val,(d 2).val,(d 3).val,(d 4).val,(d 5).val] := rfl

theorem gated_words (d : Digest8) {gate : Nat} (positive : 0 < gate) :
    words (sample gate d) =
    [(d 1).val,(d 2).val,(d 3).val,(d 4).val,(d 5).val,(d 6).val] := by
  have eq : sample gate d = sample 1 d := by
    funext i
    simp only [sample, ite_eq_right (Nat.ne_of_gt positive)]
    rfl
  rw [eq]
  rfl

/-- (quadratic steps, folding work bits). One update of the claim by a
shared additive correction between consecutive blocks, including after
virtual packing. No correction follows the final block. -/
def blocks : Ledger.Kind → List (Nat × Nat)
  | .add_sub_lui_auipc_mop | .inits_and_teardowns | .jump_branch_slt |
    .mem_subword_only | .mem_word_only | .shift_binop =>
      [(1,7),(5,19),(5,19),(5,19),(4,19),(3,19)]
  | .bigint_with_extended_control | .blake2_g_function | .keccak_chi5 |
    .keccak_column_parity | .keccak_special5 | .keccak_theta_rho =>
      [(0,0),(6,17),(5,17),(5,17),(5,17)]
  | .blake2_with_extended_control => [(0,0),(4,17),(4,15),(4,15),(4,14),(4,13)]
  | .sha256_group4 => [(1,0),(4,17),(4,16),(4,14),(4,13)]
  | .unified_reduced_machine => [(1,6),(4,18),(4,18),(4,17),(4,16),(4,15)]
  | .unsigned_mul_div => [(1,5),(5,17),(5,18),(5,18),(4,18)]

def compileBlocks : List (Nat × Nat) → List Op
  | [] => []
  | [(n,bits)] => List.replicate n (.fold bits)
  | (n,bits) :: more => List.replicate n (.fold bits) ++ .adjust :: compileBlocks more

def plan (k : Ledger.Kind) := compileBlocks (blocks k)

def ungated : Ledger.Kind → Nat
  | .sha256_group4 => 1
  | _ => 0

theorem planned (k : Ledger.Kind) :
    draws (plan k) = ((blocks k).map Prod.fst).sum ∧
    (plan k).length + 1 = draws (plan k) + (blocks k).length ∧
    ((plan k).count (.fold 0)) = ungated k ∧
    draws (plan k) ∈ [17,20,21,23] ∧ draws (plan k) ≤ 23 := by
  cases k <;> decide +kernel

theorem family_count (k : Ledger.Kind) (tree : Tree (plan k) q truth) (start : q ≠ truth) :
    assignments (support limit) (draws (plan k)) (accepted tree) * 2^192 ≤
    33534 * assignments (support limit) (draws (plan k)) (fun _ => 1) := by
  refine Nat.le_trans (accepted_count tree start) (Nat.mul_le_mul_right _ ?_)
  exact Nat.mul_le_mul_right 1458 (planned k).2.2.2.2

/-- A faithful row supplies the actual polynomial's low two coefficients.
Its last coefficient is forced by the endpoint relation when the claims agree. -/
def faithful : {os : List Op} → {v t : L} → Tree os v t → Prop
  | _, _, _, .done _ _ => True
  | _, _, _, .adjust _ child => faithful child
  | _, _, _, .fold _ msg child =>
    (∃ z, msg.actual = rowPoly msg.a msg.b z) ∧ ∀ x, faithful (child x)

theorem Message.faithful_step (msg : Message truth) (right : q = truth)
    (honest : ∃ z, msg.actual = rowPoly msg.a msg.b z) (x : Block) :
    msg.update q x = msg.trueUpdate x := by
  obtain ⟨z,hz⟩ := honest
  have ht := msg.endpoints
  rw [hz, row_eval, row_eval] at ht
  have missing : msg.c q = z := by
    apply (quadratic ..).mpr
    exact Eq.trans (by unfold horner; ring) (ht.trans right.symm)
  rw [Message.trueUpdate, hz, row_eval, Message.update, missing]

theorem faithful_path (tree : Tree ops q truth) (start : q = truth)
    (honest : faithful tree) (src : Nat → Block) :
    (trace tree src).claim = (trace tree src).truth := by
  induction tree generalizing src with
  | done => exact start
  | adjust d _ ih => exact ih (congrArg (· + d) start) honest src
  | fold bits msg child ih =>
    exact ih (src 0) (msg.faithful_step start honest.1 (src 0))
      (honest.2 (src 0)) (fun i => src (i+1))

theorem faithful_replay (tree : Tree ops q truth) (start : q = truth)
    (honest : faithful tree) (src : Nat → Block) (suffix : List L) :
    let t := trace tree src
    replay t.events q (t.kept ++ suffix) = some (t.truth,t.full,suffix) := by
  have h := (trace_replay tree src suffix).1
  rw [faithful_path tree start honest src] at h
  exact h

#print axioms row_endpoints
#print axioms replay_iff
#print axioms Progress.lengths
#print axioms Message.hit_bound
#print axioms trace_replay
#print axioms mismatch_count
#print axioms terminal_exact
#print axioms accepted_count
#print axioms plain_words
#print axioms gated_words
#print axioms planned
#print axioms family_count
#print axioms Message.faithful_step
#print axioms faithful_replay

end
end NC4.Whir
