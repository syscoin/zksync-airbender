import NativeWorkConcrete

/-!
FF09. Prefix comparisons on the general coin and table ensemble.
The cut counts raw digest requests, including repetitions. It changes
the answering table, never the final receipt predicate or its fuel.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.HashComparison
open Ledger.NativeAdaptiveOracle.Blocks.WorkView
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified NativeSampler.DrawLayout Finset
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Statement.hash

abbrev Block := NativeSampler.DrawLayout.Digest

/-- Each node names the input before receiving its answer. -/
inductive Calls (e : Nat) (A : Type) where
  | stop (x : A)
  | read (q : Paired.Key e) (next : Block → Calls e A)

section Cuts
variable {e : Nat} {A : Type}

def resultOf (f : Table e) : Calls e A → A
  | .stop x => x
  | .read q k => resultOf f (k (f q))

/-- Oldest first, including every repeated input. -/
def requests (f : Table e) : Calls e A → List (Paired.Key e)
  | .stop _ => []
  | .read q k => q :: requests f (k (f q))

/-- Answers through the cut fix even the next request, if one exists. -/
theorem frontier (f g : Table e) (t : Calls e A) (i : Nat)
    (agree : ∀ q ∈ (requests f t).take i, g q = f q) :
    (requests g t).take i = (requests f t).take i ∧
    (requests g t).take (i+1) = (requests f t).take (i+1) := by
  induction t generalizing i with
  | stop x => simp [requests]
  | read q k ih =>
    cases i with
    | zero => simp [requests]
    | succ n =>
      simp only [requests,List.take_succ_cons] at agree ⊢
      have eq := agree q (by simp)
      rw [eq]
      have h := ih (f q) n (fun x hx => agree x (List.mem_cons_of_mem _ hx))
      exact ⟨congrArg (List.cons q) h.1,congrArg (List.cons q) h.2⟩

theorem tree_replay (f g : Table e) (t : Calls e A)
    (agree : ∀ q ∈ requests f t, g q = f q) :
    resultOf g t = resultOf f t := by
  induction t with
  | stop x => rfl
  | read q k ih =>
    rw [requests] at agree
    rw [resultOf,resultOf,agree q (by simp)]
    exact ih (f q) (fun x hx => agree x (List.mem_cons_of_mem _ hx))

/-- One table for the entire play. Retain all eight lanes internally even
when the visible caller has only probed lane zero. -/
def switched (f : Table e) (t : Calls e A) (i : Nat) : Table e :=
  fun q => if q ∈ (requests f t).take i then f q else pin e Statement.hash q

theorem cut_prefix (f : Table e) (t : Calls e A) (i : Nat) :
    (requests (switched f t i) t).take (i+1) = (requests f t).take (i+1) :=
  (frontier f (switched f t i) t i (fun q h => by simp only [switched,ite_eq_left h])).2

/-- Computing the cut from the full path does not inspect future answers. -/
theorem cut_local (f g : Table e) (t : Calls e A) (i : Nat)
    (agree : ∀ q ∈ (requests f t).take i, g q = f q) :
    switched g t i = switched f t i := by
  funext q
  unfold switched
  rw [(frontier f g t i agree).1]
  by_cases h : q ∈ (requests f t).take i
  · rw [ite_eq_left h,ite_eq_left h,agree q h]
  · rw [ite_eq_right h,ite_eq_right h]

theorem split_take {X : Type} (xs : List X) (x : X) (ys : List X) :
    (xs ++ x :: ys).take xs.length = xs ∧
    (xs ++ x :: ys).take (xs.length+1) = xs ++ [x] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    simp only [List.cons_append,List.length_cons,List.take_succ_cons]
    exact ⟨congrArg (List.cons a) ih.1,congrArg (List.cons a) ih.2⟩

/-- Only the next address can change. A repeated address changes nothing. -/
theorem cache_step (f : Table e) (t : Calls e A)
    (xs : List (Paired.Key e)) (q : Paired.Key e) (ys : List (Paired.Key e))
    (atCut : requests f t = xs ++ q :: ys) :
    (∀ x, switched f t (xs.length+1) x =
      if x = q then f x else switched f t xs.length x) ∧
    (q ∈ xs → switched f t (xs.length+1) = switched f t xs.length) := by
  obtain ⟨a,b⟩ := split_take xs q ys
  constructor
  · intro x
    unfold switched
    rw [atCut,a,b]
    by_cases h : x = q <;> simp [h]
  · intro mem
    funext x
    unfold switched
    rw [atCut,a,b]
    by_cases h : x = q
    · subst x
      simp [mem]
    · simp [h]

theorem saturated (f : Table e) (t : Calls e A) (i : Nat)
    (len : (requests f t).length ≤ i) :
    resultOf (switched f t i) t = resultOf f t := by
  apply tree_replay
  intro q h
  unfold switched
  rw [List.take_of_length_le len,ite_eq_left h]

/-- A change requires a first visit at exactly this position, with a
different digest. A probe can have cached this key on an earlier visit. -/
theorem fresh_change (f : Table e) (t : Calls e A) (i : Nat)
    (diff : resultOf (switched f t i) t ≠ resultOf (switched f t (i+1)) t) :
    ∃ (xs : List (Paired.Key e)) (q : Paired.Key e) (ys : List (Paired.Key e)),
      requests f t = xs ++ q :: ys ∧ xs.length = i ∧ q ∉ xs ∧ f q ≠ pin e Statement.hash q := by
  have lt : i < (requests f t).length := by
    by_contra old
    have le := Nat.le_of_not_gt old
    exact diff ((saturated f t i le).trans
      (saturated f t (i+1) (Nat.le_succ_of_le le)).symm)
  let xs := (requests f t).take i
  let q := (requests f t)[i]
  let ys := (requests f t).drop (i+1)
  have atCut : requests f t = xs ++ q :: ys := by
    unfold xs q ys
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have len : xs.length = i := by
    change ((requests f t).take i).length = i
    rw [List.length_take,Nat.min_eq_left lt.le]
  have step := cache_step f t xs q ys atCut
  have ne : switched f t (xs.length+1) ≠ switched f t xs.length := by
    rw [len]
    exact fun eq => diff (congrArg (fun g => resultOf g t) eq.symm)
  have fresh : q ∉ xs := fun h => ne (step.2 h)
  refine ⟨xs,q,ys,atCut,len,fresh,?_⟩
  intro same
  apply ne
  funext x
  rw [step.1 x]
  by_cases h : x = q
  · subst x
    rw [ite_eq_left rfl]
    unfold switched
    rw [atCut,(split_take xs q ys).1,ite_eq_right fresh,same]
  · rw [ite_eq_right h]

end Cuts

section Model
variable {e : Nat} {A J K : Type}

def six (a b c d u w : Block) (i : Fin 6) : Block :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => u
  | _ => w

theorem six_stream (d : NativeSampler.DrawLayout.Stream) :
    six (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) = fun i => d i.val := by
  funext i
  fin_cases i <;> rfl

/-- Probe, lookup and memory use one, two and six calls respectively.
Only the active projection is available to the continuation. -/
def visitTree (r : Request) (m : Bool) (k : Read) (cont : Visible → Calls e A) :
    Calls e A :=
  .read (Paired.root e r.1 r.2) fun a =>
    match k with
    | .probe => cont (.word (a 0).val)
    | .full => .read (Paired.link e a) fun b =>
      match m with
      | false => cont (.lookup ((a 0).val,
          NativeSampler.DrawLayout.lookup (fun i => if i = 0 then a else b)))
      | true => .read (Paired.link e b) fun c =>
        .read (Paired.link e c) fun d =>
        .read (Paired.link e d) fun u =>
        .read (Paired.link e u) fun w =>
        cont (.memory (NativeSampler.Memory.view (six a b c d u w)).1)

theorem chain_link (f : Table e) (r : Request) (i : Nat) :
    let d := stream (Paired.tableHash f) r.1 r.2
    f (Paired.link e (d i)) = d (i+1) := by
  have eq (x : Block) : Paired.tableHash f (List.ofFn x) = f (Paired.link e x) := by
    rw [Paired.tableHash,dite_eq_left (by simp)]
    rfl
  exact (eq _).symm.trans (recurrence (Paired.tableHash f) r.1 r.2 i).2.symm

theorem visit_result (f : Table e) (r : Request) (m : Bool) (k : Read)
    (cont : Visible → Calls e A) :
    resultOf f (visitTree r m k cont) =
      resultOf f (cont (active m k (stream (Paired.tableHash f) r.1 r.2))) := by
  let d := stream (Paired.tableHash f) r.1 r.2
  have h0 : f (Paired.root e r.1 r.2) = d 0 := (Paired.lookup_prefix f r.1 r.2).1.symm
  have h1 : f (Paired.link e (d 0)) = d 1 := chain_link f r 0
  have h2 : f (Paired.link e (d 1)) = d 2 := chain_link f r 1
  have h3 : f (Paired.link e (d 2)) = d 3 := chain_link f r 2
  have h4 : f (Paired.link e (d 3)) = d 4 := chain_link f r 3
  have h5 : f (Paired.link e (d 4)) = d 5 := chain_link f r 4
  cases k with
  | probe => simp only [visitTree,resultOf,h0]; rfl
  | full =>
    cases m with
    | false => simp only [visitTree,resultOf,h0,h1]; rfl
    | true => simp only [visitTree,resultOf,h0,h1,h2,h3,h4,h5,six_stream d]; rfl

theorem visit_size (f : Table e) (r : Request) (m : Bool) (k : Read)
    (cont : Visible → Calls e A) (n : Nat)
    (bound : ∀ x, (requests f (cont x)).length ≤ n) :
    (requests f (visitTree r m k cont)).length ≤ n + 6 := by
  have add (x : Visible) (i : Nat) (le : i ≤ 6) :
      (requests f (cont x)).length + i ≤ n + 6 := Nat.add_le_add (bound x) le
  cases k with
  | probe =>
    simp only [visitTree,requests,List.length_cons]
    exact add _ 1 (by decide)
  | full =>
    cases m with
    | false =>
      simp only [visitTree,requests,List.length_cons]
      exact add _ 2 (by decide)
    | true =>
      simp only [visitTree,requests,List.length_cons]
      exact add _ 6 le_rfl

/-- Visible history is newest first as in WorkView.play. -/
def callerTree (e : Nat) (s : Concrete.Scenario J K) : Nat → Seen J → Calls e (Seen J)
  | 0, h => .stop h
  | n+1, h =>
    match s.next h with
    | none => .stop h
    | some (j,k) => visitTree (s.req j) (Concrete.mode s j) k
        (fun x => callerTree e s n ((j,x) :: h))

theorem caller_result (f : Table e) (s : Concrete.Scenario J K) (n : Nat) (h : Seen J) :
    resultOf f (callerTree e s n h) =
      play s.next (atHash s.req (Concrete.mode s) (Paired.tableHash f)) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    cases step : s.next h with
    | none => simp only [callerTree,play,step,resultOf]
    | some p =>
      obtain ⟨j,k⟩ := p
      rw [callerTree,play,step]
      exact (visit_result f (s.req j) (Concrete.mode s j) k
        (fun x => callerTree e s n ((j,x) :: h))).trans (ih _)

theorem caller_size (f : Table e) (s : Concrete.Scenario J K) (n : Nat) (h : Seen J) :
    (requests f (callerTree e s n h)).length ≤ 6 * n := by
  induction n generalizing h with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases step : s.next h with
    | none =>
      rw [callerTree,step]
      exact Nat.zero_le _
    | some p =>
      obtain ⟨j,k⟩ := p
      rw [callerTree,step,Nat.mul_succ]
      exact visit_size f (s.req j) (Concrete.mode s j) k
        (fun x => callerTree e s n ((j,x) :: h)) (6*n) (fun _ => ih _)

def stage (s : Concrete.Scenario J K) (f : Table e) (i : Nat) : Seen J :=
  let t := callerTree e s s.fuel []
  resultOf (switched f t i) t

theorem stage_zero (s : Concrete.Scenario J K) (f : Table e) :
    stage s f 0 = Concrete.fixed s := by
  have eq : switched f (callerTree e s s.fuel []) 0 = pin e Statement.hash := by
    funext q
    simp [switched]
  have read : atHash s.req (Concrete.mode s) (Paired.tableHash (pin e Statement.hash)) =
      atHash s.req (Concrete.mode s) Statement.hash := by
    funext j k
    rw [atHash,atHash,pinned]
  simp only [stage,eq,caller_result,read,Concrete.fixed]

theorem stage_end (s : Concrete.Scenario J K) (f : Table e) (i : Nat)
    (long : 6 * s.fuel ≤ i) :
    stage s f i =
      play s.next (atHash s.req (Concrete.mode s) (Paired.tableHash f)) s.fuel [] :=
  (saturated f (callerTree e s s.fuel []) i
    ((caller_size f s s.fuel []).trans long)).trans (caller_result f s s.fuel [])

end Model

variable {C J K : Type} (v : Release) (key : Boundary.Hash)
  (coins : Finset C) (game : C → Concrete.Scenario J K) (e : Nat)

/-- Fixed before choosing a table. Shorter plays remain at their terminal value. -/
def horizon := coins.sup fun c => 6 * (game c).fuel

abbrev Row := ↥coins × Table e

theorem marginal (P : C → Table e → Prop) :
    (univ.filter fun w : Row coins e => P w.1.val w.2).card =
      ∑ c ∈ coins, (univ.filter (P c)).card := by
  rw [card_filter,Fintype.sum_prod_type,univ_eq_attach]
  simpa only [card_filter] using sum_attach coins (fun c => (univ.filter (P c)).card)

theorem dummy (P : C → Prop) :
    (univ.filter fun w : Row coins e => P w.1.val).card =
      (coins.filter P).card * Fintype.card (Table e) := by
  refine (marginal coins e (fun c _ => P c)).trans ?_
  rw [card_filter P,sum_mul]
  apply sum_congr rfl
  intro c _
  by_cases h : P c <;> simp [h]

/-- Every cut tests the same final decision on the entire product space. -/
def losses (i : Nat) :=
  univ.filter fun w : Row coins e =>
    Concrete.decision (game w.1.val) v key (stage (game w.1.val) w.2 i)

theorem population :
    Fintype.card (Row coins e) = coins.card * Fintype.card (Table e) := by
  change Fintype.card (↥coins × Table e) = _
  rw [Fintype.card_prod,Fintype.card_coe]

/-- No-return rows stay in the population. A fuel stop alone says
nothing about the result of the scenario's finish function. -/
theorem no_return (i : Nat) (w : Row coins e)
    (noneAt : (outcome v key
      ((game w.1.val).finish (stage (game w.1.val) w.2 i))
      ((game w.1.val).executes (stage (game w.1.val) w.2 i))).result = none) :
    w ∉ losses v key coins game e i := by
  intro hw
  have yes := (mem_filter.mp hw).2.1
  simp [outcome,yes] at noneAt

theorem same_decision (i : Nat) (w : Row coins e)
    (eq : stage (game w.1.val) w.2 i = stage (game w.1.val) w.2 (i+1)) :
    w ∈ losses v key coins game e i ↔ w ∈ losses v key coins game e (i+1) := by
  simp only [losses,mem_filter,eq]

theorem crossing (i : Nat) (w : Row coins e)
    (flip : ¬ (w ∈ losses v key coins game e i ↔ w ∈ losses v key coins game e (i+1))) :
    let s := game w.1.val
    let t := callerTree e s s.fuel []
    ∃ (xs : List (Paired.Key e)) (q : Paired.Key e) (ys : List (Paired.Key e)),
      requests w.2 t = xs ++ q :: ys ∧ xs.length = i ∧ q ∉ xs ∧ w.2 q ≠ pin e Statement.hash q := by
  intro s t
  apply fresh_change w.2 t i
  exact fun eq => flip (same_decision v key coins game e i w eq)

theorem left_count :
    (losses v key coins game e 0).card =
      (Concrete.fixedLoss v key coins game).card * Fintype.card (Table e) := by
  simp only [losses,stage_zero]
  exact dummy coins e (fun c => Concrete.decision (game c) v key (Concrete.fixed (game c)))

theorem right_count :
    (losses v key coins game e (horizon coins game)).card =
      ∑ c ∈ coins, Concrete.idealCount (game c) v key e := by
  refine (marginal coins e (fun c f =>
    Concrete.decision (game c) v key (stage (game c) f (horizon coins game)))).trans ?_
  apply sum_congr rfl
  intro c hc
  have len : 6 * (game c).fuel ≤ horizon coins game :=
    Finset.le_sup (f := fun x => 6 * (game x).fuel) hc
  have last (f : Table e) := stage_end (game c) f (horizon coins game) len
  simp only [last,Concrete.idealCount]

def removed (i : Nat) :=
  (losses v key coins game e i \ losses v key coins game e (i+1)).card

def added (i : Nat) :=
  (losses v key coins game e (i+1) \ losses v key coins game e i).card

theorem balance (i : Nat) :
    (losses v key coins game e i).card + added v key coins game e i =
      (losses v key coins game e (i+1)).card + removed v key coins game e i := by
  have h := card_sdiff_add_card (losses v key coins game e i) (losses v key coins game e (i+1))
  have k := card_sdiff_add_card (losses v key coins game e (i+1)) (losses v key coins game e i)
  rw [union_comm] at k
  unfold added removed
  omega

theorem telescope (x down up : Nat → Nat)
    (step : ∀ i, x i + up i = x (i+1) + down i) (n : Nat) :
    x 0 + (∑ i ∈ range n, up i) = x n + (∑ i ∈ range n, down i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have h := step n
    omega

/-- Truncate once, after cancelling all changes in both directions. -/
theorem excess_eq :
    Concrete.excess v key coins game e =
      (∑ i ∈ range (horizon coins game), removed v key coins game e i) -
      (∑ i ∈ range (horizon coins game), added v key coins game e i) := by
  have h := telescope (fun i => (losses v key coins game e i).card)
    (removed v key coins game e) (added v key coins game e)
    (balance v key coins game e) (horizon coins game)
  rw [left_count,right_count] at h
  unfold Concrete.excess
  omega

/-- External, one-sided bounds in 2^-256 units on the changes of this
particular decision. No conditioning on reachability or on return. -/
def StepBounds (charge : Nat → Nat) : Prop :=
  ∀ i < horizon coins game,
    removed v key coins game e i * 2^256 ≤ added v key coins game e i * 2^256 +
      charge i * (coins.card * Fintype.card (Table e))

theorem advantage (charge : Nat → Nat) (delta : Nat)
    (steps : StepBounds v key coins game e charge)
    (total : (∑ i ∈ range (horizon coins game), charge i) ≤ delta) :
    Concrete.excess v key coins game e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)) := by
  have h := sum_le_sum (s := range (horizon coins game))
    (fun i hi => steps i (mem_range.mp hi))
  simp only [sum_add_distrib,← sum_mul] at h
  rw [excess_eq,Nat.sub_mul]
  have pay := Nat.mul_le_mul_right (coins.card * Fintype.card (Table e)) total
  omega

/-- Concrete.blake_units performs the single upward rounding after addition. -/
theorem blake_of_steps [Fintype J]
    {bits width lookups components programs a r d : Nat} {fallback : Adapter.Reader}
    (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Concrete.Paid (game c) v key bits fallback
      width lookups components programs a r d)
    (charge : Nat → Nat) (delta : Nat)
    (steps : StepBounds v key coins game e charge)
    (total : (∑ i ∈ range (horizon coins game), charge i) ≤ delta) :
    (Concrete.fixedLoss v key coins game).card * 2^209 ≤
      (Concrete.price width lookups components programs a r d + Concrete.units delta) *
        coins.card :=
  Concrete.blake_units v key coins game e p paid
    (advantage v key coins game e charge delta steps total)

#print axioms frontier
#print axioms tree_replay
#print axioms cut_prefix
#print axioms cut_local
#print axioms split_take
#print axioms cache_step
#print axioms saturated
#print axioms fresh_change
#print axioms six_stream
#print axioms chain_link
#print axioms visit_result
#print axioms visit_size
#print axioms caller_result
#print axioms caller_size
#print axioms stage_zero
#print axioms stage_end
#print axioms marginal
#print axioms dummy
#print axioms population
#print axioms no_return
#print axioms same_decision
#print axioms crossing
#print axioms left_count
#print axioms right_count
#print axioms balance
#print axioms telescope
#print axioms excess_eq
#print axioms advantage
#print axioms blake_of_steps
end Ledger.NativeAdaptiveOracle.Blocks.HashComparison
end
