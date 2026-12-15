import NativeChain

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

/-!
Integer units of 2⁻²⁰⁹. The inputs are the FF09 rows of BudgetInputs and the
positive, already linked proof history of NativeChain. We assume the projection
from the implementation is faithful, each charged occurrence is covered by
its stated component guarantee, and extra error sources are supplied separately.
No theorem below proves the underlying cryptographic or probabilistic estimates.
-/

namespace NativeWeights
open NativeChain Ledger

def weight := cost .ff09
def ceiling := peak .ff09

/-- Each occurrence is charged even if it repeats a program or a family. -/
def bill (l : Layer) : Nat :=
  program + (l.bins.map (fun b => b.2 * weight b.1)).sum

def budget (ls : List Layer) : Nat := (ls.map bill).sum

theorem repeat_weight (n : Nat) (k : Kind) (f : Kind → Nat) :
    ((List.replicate n k).map f).sum = n * f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem bin_sum (bs : List (Kind × Nat)) (f : Kind → Nat) :
    ((expand bs).map f).sum = (bs.map (fun b => b.2 * f b.1)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((List.replicate b.2 b.1 ++ expand bs).map f).sum = _
    rw [List.map_append, List.sum_append, repeat_weight, ih, List.map_cons, List.sum_cons]

theorem bill_expand (l : Layer) : bill l = program + ((expand l.bins).map weight).sum := by
  rw [bin_sum]
  rfl

theorem budget_exact (ls : List Layer) :
    budget ls = charge .ff09 (components ls) ls.length := by
  induction ls with
  | nil => simp [budget, components, charge]
  | cons l ls ih =>
    change bill l + budget ls =
      ((expand l.bins ++ components ls).map weight).sum + (ls.length + 1) * program
    rw [bill_expand, ih, List.map_append, List.sum_append, Nat.succ_mul]
    unfold charge weight
    omega

/-- Explicit prices and per-program overhead, in the same units as the ledger. -/
theorem prices :
    ceiling = 108979786442604544 ∧
    weight .inits_and_teardowns = 84776884053213184 ∧
    weight .unified_reduced_machine = 98915925671256064 ∧
    weight .blake2_with_extended_control = 107807680747012096 ∧
    weight .sha256_group4 = 101959688040480768 ∧
    program = 802326734462457 := by decide +kernel

inductive Role where
  | it | machine | blake | sha

def mark : Role → Kind → Nat
  | .it, .inits_and_teardowns => 1
  | .machine, .unified_reduced_machine => 1
  | .blake, .blake2_with_extended_control => 1
  | .sha, .sha256_group4 => 1
  | _, _ => 0

def occurrences (r : Role) (ls : List Layer) : Nat := ((components ls).map (mark r)).sum

def inLayer (r : Role) (l : Layer) : Nat := ((expand l.bins).map (mark r)).sum

theorem occurrences_cons (r : Role) (l : Layer) (ls : List Layer) :
    occurrences r (l :: ls) = inLayer r l + occurrences r ls := by
  change ((expand l.bins ++ components ls).map (mark r)).sum = _
  rw [List.map_append, List.sum_append]
  rfl

private theorem occurs {xs : List Kind} {k : Kind} {r : Role}
    (hk : k ∈ xs) (hm : mark r k = 1) : 1 ≤ (xs.map (mark r)).sum := by
  induction xs with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hk with rfl | h
    · omega
    · have := ih h
      omega

theorem required_kind {s : Stage} {l : Layer} (h : shape s l)
    {k : Kind} (present : k ∈ families s)
    (required : k = .inits_and_teardowns ∨ k = .unified_reduced_machine)
    {r : Role} (hm : mark r k = 1) : 1 ≤ inLayer r l := by
  rw [← h.1] at present
  obtain ⟨⟨kind,n⟩, hb, rfl⟩ := List.mem_map.mp present
  have pos := (h.2 kind n hb).1 required
  exact occurs (List.mem_flatMap.mpr ⟨_, hb,
    List.mem_replicate.mpr ⟨Nat.ne_of_gt pos,rfl⟩⟩) hm

theorem app_role {l : Layer} (h : shape .app l) : 1 ≤ inLayer .it l :=
  required_kind h (k := .inits_and_teardowns) (by simp [families]) (.inl rfl) rfl

theorem unrolled_role {l : Layer} (h : shape .unrolled l) : 1 ≤ inLayer .it l :=
  required_kind h (k := .inits_and_teardowns) (by simp [families]) (.inl rfl) rfl

theorem machine_role {s : Stage} {l : Layer} (h : shape s l)
    (main : .unified_reduced_machine ∈ families s) : 1 ≤ inLayer .machine l :=
  required_kind h main (.inr rfl) rfl

private theorem actual_kind {s : Stage} {l : Layer} (h : shape s l)
    {k : Kind} (hk : k ∈ expand l.bins) :
    k ∈ families s ∧ (s ≠ .app → k ∈ delegates → k = .blake2_with_extended_control) := by
  obtain ⟨⟨x,n⟩, hb, inRep⟩ := List.mem_flatMap.mp hk
  obtain ⟨hn, rfl⟩ := List.mem_replicate.mp inRep
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    exact List.mem_map.mpr ⟨_, hb, rfl⟩
  · intro notApp delegation
    exact Classical.byContradiction (fun ne => hn ((h.2 _ _ hb).2 notApp delegation ne))

private theorem sha_absent {xs : List Kind} (h : .sha256_group4 ∉ xs) :
    (xs.map (mark .sha)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    have notSha : k ≠ .sha256_group4 := fun eq => h (List.mem_cons.mpr (.inl eq.symm))
    have zero : mark .sha k = 0 := by cases k <;> first | rfl | contradiction
    have tail := ih (fun m => h (List.mem_cons_of_mem k m))
    rw [List.map_cons, List.sum_cons, tail, zero]

theorem no_recursive_sha {s : Stage} {l : Layer} (h : shape s.next l) :
    inLayer .sha l = 0 := by
  apply sha_absent
  intro mem
  have bad := (actual_kind h mem).1
  cases s <;> simp [Stage.next, families, delegates] at bad

private theorem machine_sum {xs : List Kind}
    (ok : ∀ k ∈ xs, k = .unified_reduced_machine ∨ k = .blake2_with_extended_control) :
    (xs.map weight).sum =
      (xs.map (mark .machine)).sum * weight .unified_reduced_machine +
      (xs.map (mark .blake)).sum * weight .blake2_with_extended_control := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun k mem => ok k (List.mem_cons_of_mem x mem))
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, tail]
    rcases ok x (List.mem_cons_self ..) with rfl | rfl <;>
      simp only [mark, Nat.one_mul, Nat.zero_mul] <;> omega

/-- Each bridge or later unified program can charge only its unified machine
and BLAKE delegations, plus one program overhead. -/
theorem machine_bill {s : Stage} {l : Layer} (h : shape s l)
    (machine : families s = .unified_reduced_machine :: delegates) :
    bill l = program + (inLayer .machine l * weight .unified_reduced_machine +
      inLayer .blake l * weight .blake2_with_extended_control) := by
  have notApp : s ≠ .app := by
    intro eq
    subst s
    cases machine
  rw [bill_expand]
  apply congrArg (program + ·)
  apply machine_sum
  intro k hk
  obtain ⟨order, reduce⟩ := actual_kind h hk
  rw [machine, List.mem_cons] at order
  exact order.imp_right (reduce notApp)

theorem terminal_bill {l : Layer} (hp : l.bins = pairBins) :
    bill l = 207525933152730617 := by
  unfold bill
  rw [hp]
  decide +kernel

variable {c : Checks} {s : Stage} {ls : List Layer} {out : Receipt} {seen : List Image}

theorem sha_from_app (a : Accepted c s ls out seen) :
    ∃ inner app, ls = inner ++ [app] ∧ shape .app app ∧
      occurrences .sha ls = inLayer .sha app := by
  induction a with
  | @app l _ _ h _ _ _ _ =>
    exact ⟨[], l, rfl, h, by rw [occurrences_cons]; exact Nat.add_zero _⟩
  | @step t layers _ _ _ l _ _ _ _ h _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨inner, app, eq, ha, sha⟩ := ih
    refine ⟨l :: inner, app, by rw [eq]; rfl, ha, ?_⟩
    rw [occurrences_cons, no_recursive_sha h, Nat.zero_add, sha]

def minima : Stage → Nat × Nat
  | .app => (1,0)
  | .unrolled => (2,0)
  | .bridge => (2,1)
  | .loop n => (2,n+2)

theorem role_minima (a : Accepted c s ls out seen) :
    (minima s).1 ≤ occurrences .it ls ∧ (minima s).2 ≤ occurrences .machine ls := by
  induction a with
  | app h _ _ _ _ =>
    rw [occurrences_cons, occurrences_cons]
    have hi := app_role h
    simp only [minima]
    omega
  | @step t _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ ih =>
    rw [occurrences_cons, occurrences_cons]
    cases t with
    | app =>
      have hi := unrolled_role h
      simp only [minima, Stage.next] at ih ⊢
      omega
    | unrolled | bridge | loop =>
      have hm := machine_role h (List.mem_cons_self ..)
      simp only [minima, Stage.next] at ih ⊢
      omega

theorem pair_blake {last : Layer} (pair : last.bins = pairBins) :
    1 ≤ occurrences .blake (last :: ls) := by
  rw [occurrences_cons]
  have one : inLayer .blake last = 1 := by unfold inLayer; rw [pair]; rfl
  omega

def delta (k : Kind) := ceiling - weight k
def stepSaving := delta .unified_reduced_machine - program

/-- The relaxation retains two standalone I/T, the bridge and at least one
unified program, plus the terminal BLAKE proof. The other slots may all
cost the global maximum. Repeats displace another slot for a mandatory machine. -/
def profileCap :=
  4090 * ceiling + 2 * weight .inits_and_teardowns +
    2 * weight .unified_reduced_machine + weight .blake2_with_extended_control + 4 * program

theorem cap_values :
    profileCap = 446205729157386385380 ∧
    profileCap + 74519592423846870 = subtotal ∧
    target - profileCap = 144090081201319266332 ∧
    profileCap < target ∧ stepSaving = 9261534036886023 := by decide +kernel

theorem deltas :
    delta .inits_and_teardowns = 24202902389391360 ∧
    delta .unified_reduced_machine = 10063860771348480 ∧
    delta .blake2_with_extended_control = 1172105695592448 ∧
    delta .sha256_group4 = 7020098402123776 := by decide +kernel

private theorem one_bound (k : Kind) :
    weight k + mark .it k * delta .inits_and_teardowns +
      mark .machine k * delta .unified_reduced_machine +
      mark .blake k * delta .blake2_with_extended_control +
      mark .sha k * delta .sha256_group4 ≤ ceiling := by
  cases k <;> decide +kernel

private theorem many_bound (ks : List Kind) :
    (ks.map weight).sum + (ks.map (mark .it)).sum * delta .inits_and_teardowns +
      (ks.map (mark .machine)).sum * delta .unified_reduced_machine +
      (ks.map (mark .blake)).sum * delta .blake2_with_extended_control +
      (ks.map (mark .sha)).sum * delta .sha256_group4 ≤ ks.length * ceiling := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hx := one_bound k
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

def slack (extraUnified : Nat) (ls : List Layer) :=
  extraUnified * stepSaving +
    (occurrences .blake ls - 1) * delta .blake2_with_extended_control +
    occurrences .sha ls * delta .sha256_group4 +
    (4095 - (components ls).length) * ceiling

theorem profile_bound {last : Layer} {k : Nat}
    (a : Accepted c (.loop k) (last :: ls) out seen) (pair : last.bins = pairBins) :
    budget (last :: ls) + slack k (last :: ls) ≤ profileCap := by
  have total := many_bound (components (last :: ls))
  change ((components (last :: ls)).map weight).sum +
      occurrences .it (last :: ls) * delta .inits_and_teardowns +
      occurrences .machine (last :: ls) * delta .unified_reduced_machine +
      occurrences .blake (last :: ls) * delta .blake2_with_extended_control +
      occurrences .sha (last :: ls) * delta .sha256_group4 ≤ _ at total
  have roles := role_minima a
  simp only [minima] at roles
  have hB := pair_blake (ls := ls) pair
  have count := a.run.limits.2.1
  rw [← coverage] at count
  have depth : (last :: ls).length = 3 + (k+1) := by
    rw [← a.depth]
    simp [NC1.depth, Stage.state, NC1.bits]
  obtain ⟨hi,hm,hb,hs⟩ := deltas
  obtain ⟨hp,_,_,_,_,ho⟩ := prices
  obtain ⟨hc,_,_,_,hr⟩ := cap_values
  rw [budget_exact]
  change ((components (last :: ls)).map weight).sum + (last :: ls).length * program +
    slack k (last :: ls) ≤ profileCap
  simp only [slack, hi, hm, hb, hs, hp, ho, hc, hr] at total ⊢
  omega

theorem global_bound (a : Accepted c s ls out seen) : budget ls ≤ subtotal := by
  rw [budget_exact]
  simpa only [counts, List.length_map] using metered_run a.run (coverage ls)

/-- A certificate produced by NativeChain.accepted_outer identifies the
number of additional unified programs, even with a repeated program ID. -/
theorem record_bound {approved : Image} {artifact : NC1.Regs} {n : Nat} {last : Layer}
    (a : Accepted c s (last :: ls) out seen)
    (recorded : Accounted approved artifact n (last :: ls) out)
    (pair : last.bins = pairBins) :
    budget (last :: ls) + slack (artifact.unified - 1) (last :: ls) ≤ profileCap := by
  have hd := a.depth.trans recorded.layers
  have pos := recorded.positive
  have eq : s = .loop (artifact.unified - 1) := by
    cases s <;> simp [NC1.depth, Stage.state, NC1.start, NC1.bits] at hd ⊢ <;> omega
  subst s
  exact profile_bound a pair

/-- Each component occurrence receives a separate externally justified
integer upper bound, in its actual order. A repeated family need not
have equal realized bounds on its different occurrences. -/
inductive ComponentBounds : List Kind → List Nat → Prop where
  | nil : ComponentBounds [] []
  | cons {k : Kind} {ks : List Kind} {x : Nat} {xs : List Nat}
      (component : x ≤ weight k) (rest : ComponentBounds ks xs) :
      ComponentBounds (k :: ks) (x :: xs)

structure Estimate where
  shared : Nat
  proofs : List Nat

def Estimate.sum (e : Estimate) := e.shared + e.proofs.sum

inductive Covered : List Layer → List Estimate → Prop where
  | nil : Covered [] []
  | cons {l : Layer} {tail : List Layer} {e : Estimate} {es : List Estimate}
      (overhead : e.shared ≤ program)
      (proofs : ComponentBounds (expand l.bins) e.proofs)
      (rest : Covered tail es) :
      Covered (l :: tail) (e :: es)

def supplied (es : List Estimate) : Nat := (es.map Estimate.sum).sum

theorem ComponentBounds.le {ks : List Kind} {xs : List Nat} (h : ComponentBounds ks xs) :
    xs.sum ≤ (ks.map weight).sum := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons component _ ih => exact Nat.add_le_add component ih

theorem Covered.le {es : List Estimate} (h : Covered ls es) : supplied es ≤ budget ls := by
  induction h with
  | nil => exact Nat.le_refl 0
  | @cons l tail e es overhead proofs _ ih =>
    change e.sum + supplied es ≤ bill l + budget tail
    rw [bill_expand]
    exact Nat.add_le_add (Nat.add_le_add overhead proofs.le) ih

/-- No terminal shape required. The supplied estimates must already cover
the relevant experiment, including adaptive selection if applicable.
The reduction to this sum and the bound for other errors are external. -/
theorem global_conditional {es : List Estimate} {total extra : Nat}
    (a : Accepted c s ls out seen) (h : Covered ls es)
    (reduction : total ≤ supplied es + extra) (other : extra ≤ remaining) :
    total ≤ target := by
  have hcost := h.le
  rw [budget_exact] at hcost
  have hb := Nat.le_trans reduction (Nat.add_le_add_right hcost extra)
  apply Ledger.conditional_bound a.run (coverage ls) _ other
  simpa only [counts, List.length_map] using hb

/-- The extra allowance here is conditional on the actual accepted shape.
The shared cost is paid once per program including the application and terminal. -/
theorem profile_conditional {approved : Image} {artifact : NC1.Regs} {n : Nat}
    {last : Layer} {es : List Estimate} {total extra : Nat}
    (a : Accepted c s (last :: ls) out seen)
    (recorded : Accounted approved artifact n (last :: ls) out)
    (pair : last.bins = pairBins) (h : Covered (last :: ls) es)
    (reduction : total ≤ supplied es + extra)
    (other : extra ≤ target - profileCap + slack (artifact.unified - 1) (last :: ls)) :
    total ≤ target := by
  have le := h.le
  have weightLimit := record_bound a recorded pair
  have below := cap_values.2.2.2.1
  omega

/-- Outer to inner, pay one shared term before this program's components.
A ledger entry is a separate step even if its numeric bound is zero. -/
def timeline (es : List Estimate) := es.flatMap (fun e => e.shared :: e.proofs)

theorem ComponentBounds.length {ks : List Kind} {xs : List Nat} (h : ComponentBounds ks xs) :
    xs.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem Covered.length {es : List Estimate} (h : Covered ls es) :
    (timeline es).length = ls.length + (components ls).length := by
  induction h with
  | nil => rfl
  | @cons l tail e es _ proofs _ ih =>
    change (e.shared :: (e.proofs ++ timeline es)).length =
      (tail.length + 1) + (expand l.bins ++ components tail).length
    rw [List.length_cons, List.length_append, proofs.length, ih, List.length_append]
    omega

theorem timeline_sum (es : List Estimate) : (timeline es).sum = supplied es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.shared :: (e.proofs ++ timeline es)).sum = (e.shared + e.proofs.sum) + supplied es
    rw [List.sum_cons, List.sum_append, ih, Nat.add_assoc]

/-- Each external reduction must justify its own change of error against
the *same* intermediate value used by the next step. The final residual
covers all error outside these changes. No independence is used. -/
inductive Steps : List Nat → Nat → Nat → Prop where
  | done {residual : Nat} : Steps [] residual residual
  | step {x current next residual : Nat} {xs : List Nat}
      (localBound : current ≤ x + next) (tail : Steps xs next residual) :
      Steps (x :: xs) current residual

theorem Steps.telescope {xs : List Nat} {total extra : Nat} (h : Steps xs total extra) :
    total ≤ xs.sum + extra := by
  induction h with
  | done => simp
  | step localBound _ ih =>
    rw [List.sum_cons, Nat.add_assoc]
    exact Nat.le_trans localBound (Nat.add_le_add_left ih _)

theorem global_steps {es : List Estimate} {total extra : Nat}
    (a : Accepted c s ls out seen) (h : Covered ls es)
    (chain : Steps (timeline es) total extra) (other : extra ≤ remaining) :
    total ≤ target := by
  apply global_conditional a h _ other
  rw [← timeline_sum]
  exact chain.telescope

theorem profile_steps {approved : Image} {artifact : NC1.Regs} {n : Nat}
    {last : Layer} {es : List Estimate} {total extra : Nat}
    (a : Accepted c s (last :: ls) out seen)
    (recorded : Accounted approved artifact n (last :: ls) out)
    (pair : last.bins = pairBins) (h : Covered (last :: ls) es)
    (chain : Steps (timeline es) total extra)
    (other : extra ≤ target - profileCap + slack (artifact.unified - 1) (last :: ls)) :
    (timeline es).length = 3 + artifact.unified + n ∧ total ≤ target := by
  refine ⟨?_, profile_conditional a recorded pair h ?_ other⟩
  · rw [h.length, recorded.layers, recorded.count]
  · rw [← timeline_sum]
    exact chain.telescope

#print axioms budget_exact
#print axioms prices
#print axioms machine_bill
#print axioms terminal_bill
#print axioms sha_from_app
#print axioms role_minima
#print axioms cap_values
#print axioms global_bound
#print axioms profile_bound
#print axioms record_bound
#print axioms Covered.le
#print axioms global_conditional
#print axioms profile_conditional
#print axioms Covered.length
#print axioms Steps.telescope
#print axioms global_steps
#print axioms profile_steps

end NativeWeights
