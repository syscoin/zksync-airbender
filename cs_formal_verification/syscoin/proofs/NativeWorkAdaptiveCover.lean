import NativeWorkTraceEvents

/-!
SYSCOIN. Adaptive CPU trace certificates. A node carries one completion of
the replies already read. Its next batch is fixed before the reply. Only
a fresh key fans out, and all of its children reuse the same batch. The
leaf set is computed from the tree. No sum or table coverage is supplied.

The log is newest first. A halt includes rejected play and requires an
actual stop, even at the fuel limit. Additional starts after the last
reply are accounted for outside Concrete.issued.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Adaptive
open QueryOracle FreshTrials Finset
open NativeMemoryTrials (space)
open Blocks (Log)
open Blocks.Concrete (Scenario Plan visible ask)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type} {s : Scenario J K} {width : Nat} {plan : Plan J}
    {tail : Log J → List Start} {f g : J → Answer space} {h : Log J}
    {xs ys : List (Cursor J)} {j : J}

def keys (h : Log J) := (h.map Prod.fst).toFinset

private theorem keys_cons (a : Answer space) :
    keys ((j,a.val) :: h) = insert j (keys h) := by
  rw [keys,List.map_cons,List.toFinset_cons]
  rfl

/-- Change a fresh coordinate without changing any earlier worker's
liveness or any reservation. The new probe need not pass. -/
theorem fresh_prefix (run : Prefix s width f plan h xs)
    (read : ask s h = some j) (new : j ∉ keys h)
    (step : Batch s width f xs (plan (visible s h)) [j] ys) (a : Answer space) :
    Prefix s width (Function.update f j a) plan ((j,a.val) :: h) ys := by
  have same : ∀ i ∈ h.map Prod.fst, Function.update f j a i = f i := by
    intro i hi
    have ne : i ≠ j := by
      rintro rfl
      exact new (List.mem_toFinset.mpr hi)
    exact Function.update_of_ne ne _ _
  have prior := prefix_agreement run same
  have perm := (prefix_exact s width f plan run).2.1
  have advance := batch_agreement (g := Function.update f j a) step
    (fun i hi => same i (perm.mem_iff.mpr hi))
  simpa only [Function.update_self] using Prefix.reply prior read advance

/-- The children are indexed by full oracle answers, including coordinates
hidden by a probe. A reread uses exactly the saved answer. Both kinds of
call consume fuel and advance the particular cursor occurrence. -/
inductive Tree (s : Scenario J K) (width : Nat) (plan : Plan J)
    (tail : Log J → List Start) : (J → Answer space) → Log J → List (Cursor J) → Type where
  | halt {f : J → Answer space} {h : Log J} {xs ys : List (Cursor J)} (stop : ask s h = none)
      (last : Batch s width f xs (tail h) [] ys) :
      Tree s width plan tail f h xs
  | reread {f : J → Answer space} {h : Log J} {xs ys : List (Cursor J)} {j : J}
      (read : ask s h = some j) (fuel : h.length < s.fuel)
      (old : j ∈ keys h) (step : Batch s width f xs (plan (visible s h)) [j] ys)
      (next : Tree s width plan tail f ((j,(f j).val) :: h) ys) :
      Tree s width plan tail f h xs
  | fresh {f : J → Answer space} {h : Log J} {xs ys : List (Cursor J)} {j : J}
      (read : ask s h = some j) (fuel : h.length < s.fuel)
      (new : j ∉ keys h) (step : Batch s width f xs (plan (visible s h)) [j] ys)
      (next : ∀ a : Answer space,
        Tree s width plan tail (Function.update f j a) ((j,a.val) :: h) ys) :
      Tree s width plan tail f h xs

def Tree.leaves {f : J → Answer space} {h : Log J} {xs : List (Cursor J)}
    (t : Tree s width plan tail f h xs) : Finset (J → Answer space) :=
  match t with
  | .halt .. => {f}
  | .reread _ _ _ _ next => next.leaves
  | .fresh _ _ _ _ next => univ.biUnion fun a => (next a).leaves

/-- Each leaf remembers the prefix, including its actual answers, and
has a stopped run with its own separately accounted trailing batch. -/
structure Leaf (s : Scenario J K) (width : Nat) (plan : Plan J)
    (tail : Log J → List Start) (f : J → Answer space) (h : Log J)
    (r : J → Answer space) : Prop where
  prior : ∀ i ∈ keys h, i ∈ used s r ∧ r i = f i
  halt : ask s (trace s r) = none
  run : ∃ cs ds, Prefix s width r plan (trace s r) cs ∧
    Batch s width r cs (tail (trace s r)) [] ds

private theorem Leaf.shorten {r : J → Answer space} {a : Answer space}
    (ok : Leaf s width plan tail g ((j,a.val) :: h) r)
    (agree : ∀ i ∈ keys h, g i = f i) : Leaf s width plan tail f h r := by
  refine ⟨?_,ok.halt,ok.run⟩
  intro i hi
  obtain ⟨mem,eq⟩ := ok.prior i (by rw [keys_cons]; exact mem_insert_of_mem hi)
  exact ⟨mem,eq.trans (agree i hi)⟩

theorem Tree.leaf (t : Tree s width plan tail f h xs)
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel) :
    ∀ r ∈ t.leaves, Leaf s width plan tail f h r := by
  induction t with
  | @halt f h xs ys stop last =>
    intro r hr
    have eq : r = f := mem_singleton.mp hr
    subst r
    have done : trace s f = h := replay_stop s width f plan run short stop
    refine ⟨?_,by rwa [done],?_⟩
    · rw [used,done]
      exact fun i hi => ⟨hi,rfl⟩
    · rw [done]
      exact ⟨xs,ys,run,last⟩
  | reread read fuel _ step _ ih =>
    intro r hr
    exact (ih (.reply run read step) fuel r hr).shorten (fun _ _ => rfl)
  | @fresh f h xs ys j read fuel new step next ih =>
    intro r hr
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hr
    apply (ih a (fresh_prefix run read new step a) fuel r ha).shorten
    intro i hi
    have ne : i ≠ j := fun eq => new (eq ▸ hi)
    exact Function.update_of_ne ne _ _

section Split
variable (read : ask s h = some j) (fuel : h.length < s.fuel) (new : j ∉ keys h)
    (step : Batch s width f xs (plan (visible s h)) [j] ys)
    (next : ∀ a : Answer space,
      Tree s width plan tail (Function.update f j a) ((j,a.val) :: h) ys)

include read fuel new step in
private theorem branch_key (run : Prefix s width f plan h xs)
    (a : Answer space) {r : J → Answer space} (hr : r ∈ (next a).leaves) :
    j ∈ used s r ∧ r j = a := by
  have l := (next a).leaf (fresh_prefix run read new step a) fuel r hr
  obtain ⟨mem,eq⟩ := l.prior j (by rw [keys_cons]; exact mem_insert_self ..)
  exact ⟨mem,eq.trans (Function.update_self ..)⟩

include read fuel new step in
/-- Different fresh answers lead to disjoint sets of transcripts, even
if the caller never asks for the full value of a probed key. -/
theorem separate (run : Prefix s width f plan h xs)
    {a b : Answer space} {r u : J → Answer space}
    (hr : r ∈ (next a).leaves) (hu : u ∈ (next b).leaves)
    (eq : trace s r = trace s u) : a = b := by
  obtain ⟨_,ra⟩ := branch_key read fuel new step next run a hr
  obtain ⟨mem,ub⟩ := branch_key read fuel new step next run b hu
  exact ra.symm.trans (((trace_iff s u r).mp eq j mem).trans ub)

/-- No overlap correction is needed between fresh children. The cost
may depend on all the coordinates of the representative. -/
theorem split_sum (run : Prefix s width f plan h xs) (cost : (J → Answer space) → Nat) :
    (∑ r ∈ (Tree.fresh read fuel new step next).leaves, cost r) =
      ∑ a, ∑ r ∈ (next a).leaves, cost r := by
  rw [Tree.leaves]
  apply sum_biUnion
  intro a _ b _ ne
  apply disjoint_left.mpr
  intro r hr hu
  exact ne (separate read fuel new step next run hr hu rfl)

end Split

theorem Tree.distinct (t : Tree s width plan tail f h xs)
    (run : Prefix s width f plan h xs) :
    Set.InjOn (trace s) ↑t.leaves := by
  induction t with
  | halt =>
    rw [Tree.leaves,Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  | reread read _ _ step _ ih => exact ih (.reply run read step)
  | fresh read fuel new step next ih =>
    intro r hr u hu eq
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hr
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
    have same := separate read fuel new step next run ha hb eq
    subst b
    exact ih a (fresh_prefix run read new step a) ha hb eq

/-- Follow one completion without searching the set of leaves. Only the
fresh case consults a new coordinate of the requested table. -/
theorem Tree.follow (t : Tree s width plan tail f h xs)
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel)
    (g : J → Answer space) (agree : ∀ i ∈ keys h, g i = f i) :
    ∃ r ∈ t.leaves, trace s g = trace s r := by
  induction t with
  | @halt f h xs ys stop last =>
    have done : trace s f = h := replay_stop s width f plan run short stop
    refine ⟨f,mem_singleton_self _,(trace_iff s f g).mpr ?_⟩
    rw [used,done]
    exact agree
  | @reread f h xs ys j read fuel old step next ih =>
    apply ih (.reply run read step) fuel
    rw [keys_cons,insert_eq_of_mem old]
    exact agree
  | @fresh f h xs ys j read fuel new step next ih =>
    have matchChild : ∀ i ∈ keys ((j,(g j).val) :: h), g i = Function.update f j (g j) i := by
      rw [keys_cons]
      intro i hi
      rcases mem_insert.mp hi with rfl | old
      · rw [Function.update_self]
      have ne : i ≠ j := fun eq => new (eq ▸ old)
      rw [Function.update_of_ne ne,agree i old]
    obtain ⟨r,mem,eq⟩ := ih (g j) (fresh_prefix run read new step (g j)) fuel matchChild
    exact ⟨r,mem_biUnion.mpr ⟨g j,mem_univ _,mem⟩,eq⟩

/-- Both the reached prefix and the final zero-call batch transfer to the
requested table. Neither proof needs a condition on unseen replies. -/
theorem Tree.stopped (t : Tree s width plan tail f [] []) (g : J → Answer space) :
    ask s (trace s g) = none ∧ ∃ cs ds, Prefix s width g plan (trace s g) cs ∧
      Batch s width g cs (tail (trace s g)) [] ds := by
  obtain ⟨r,hr,eq⟩ := t.follow .nil (Nat.zero_le _) g (by simp [keys])
  have ok := t.leaf .nil (Nat.zero_le _) r hr
  obtain ⟨cs,ds,pref,last⟩ := ok.run
  have same := (trace_iff s r g).mp eq
  have perm := (prefix_exact s width r plan pref).2.1
  rw [eq]
  exact ⟨ok.halt,cs,ds,prefix_agreement pref (fun i hi => same i (List.mem_toFinset.mpr hi)),
    batch_agreement last (fun i hi => same i (List.mem_toFinset.mpr (perm.mem_iff.mpr hi)))⟩

/-- Keep the terminal batch in the charged inventory. The prefix gate
alone only covers issued, so it gives no free quota for this tail. -/
theorem Tree.execution (t : Tree s width plan tail f [] []) (g : J → Answer space) :
    Execution s.test s.trace s.req (ask s) g s.fuel width
      (tail (trace s g) ++ Blocks.Concrete.issued plan (visible s (trace s g))) := by
  obtain ⟨stop,_,_,pref,last⟩ := t.stopped g
  apply Bridge.execution s width g plan pref _ stop last
  simpa only [trace,Audit.calls,List.length_nil,Nat.add_zero] using
    Procedure.length_bound (ask s) (fun i => (g i).val) s.fuel []

/-- A full quota check on the leaves suffices even with trailing starts. -/
theorem Tree.histories (t : Tree s width plan tail f [] []) (b : Quota)
    (paid : ∀ r ∈ t.leaves, check b (tail (trace s r) ++
      Blocks.Concrete.issued plan (visible s (trace s r))) = true) :
    Histories s.test s.trace s.req (ask s) s.fuel width b.lookups b.components b.programs := by
  intro g
  obtain ⟨r,hr,eq⟩ := t.follow .nil (Nat.zero_le _) g (by simp [keys])
  apply checked_history _ _ _ _ (t.execution g)
  rw [eq]
  exact paid r hr

/-- At the ideal gate there is no additional charged tail. This direct
proof does not even require a finite key type. -/
theorem Tree.simulates (t : Tree s width plan (fun _ => []) f [] [])
    (g : J → Answer space) : Simulates s width g plan := by
  obtain ⟨stop,cs,_,pref,_⟩ := t.stopped g
  exact stopped_iff.mpr ⟨stop,cs,pref⟩

variable [Fintype J]

/-- Number of unconstrained completions at a reachable prefix. -/
def ways (h : Log J) := Fintype.card (Answer space) ^ (Fintype.card J - (keys h).card)

theorem reread_mass (old : j ∈ keys h) (a : Answer space) :
    ways ((j,a.val) :: h) = ways h := by
  rw [ways,keys_cons,insert_eq_of_mem old]
  rfl

theorem fresh_mass (new : j ∉ keys h) :
    (∑ a : Answer space, ways ((j,a.val) :: h)) = ways h := by
  have lt := card_lt_univ_of_notMem new
  simp only [ways,keys_cons,card_insert_of_notMem new,sum_const,card_univ,smul_eq_mul]
  rw [show Fintype.card J - (keys h).card =
    (Fintype.card J - ((keys h).card + 1)) + 1 by omega,Nat.pow_succ']

/-- The exact completion sum holds at every reachable node. A stopped
leaf retains its entire multiplicity independently of its outcome. -/
theorem Tree.mass (t : Tree s width plan tail f h xs)
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel) :
    (∑ r ∈ t.leaves, weight s r) = ways h := by
  induction t with
  | @halt f h xs ys stop last =>
    have done : trace s f = h := replay_stop s width f plan run short stop
    rw [Tree.leaves,sum_singleton,weight,used,done]
    rfl
  | @reread f h xs ys j read fuel old step _ ih =>
    rw [Tree.leaves,ih (.reply run read step) fuel,
      reread_mass old (f j)]
  | fresh read fuel new step next ih =>
    rw [split_sum read fuel new step next run,← fresh_mass new]
    exact sum_congr rfl fun a _ => ih a (fresh_prefix run read new step a) fuel

theorem Tree.full (t : Tree s width plan tail f [] []) :
    (∑ r ∈ t.leaves, weight s r) = (tables J space).card := by
  rw [t.mass .nil (Nat.zero_le _),ways,keys,List.map_nil,List.toFinset_nil,card_empty,
    Nat.sub_zero,tables,card_univ,Fintype.card_fun]

/-- Supply TraceEvents with a cover of the stopped caller. The initial
completion can be arbitrary. Every newly read coordinate is replaced. -/
theorem Tree.cover (t : Tree s width plan (fun _ => []) f [] []) :
    Cover s t.leaves width plan := by
  refine ⟨t.distinct .nil,t.full,?_⟩
  intro r hr
  have ok := t.leaf .nil (Nat.zero_le _) r hr
  obtain ⟨cs,_,pref,_⟩ := ok.run
  exact ⟨ok.halt,cs,pref⟩

/-- Count a transcript event by recursion. No table sum is needed. -/
def Tree.tally {f : J → Answer space} {h : Log J} {xs : List (Cursor J)}
    (t : Tree s width plan tail f h xs) (P : Log J → Prop) : Nat :=
  match t with
  | .halt .. => if P h then ways h else 0
  | .reread _ _ _ _ next => next.tally P
  | .fresh _ _ _ _ next => ∑ a, (next a).tally P

theorem Tree.tally_eq (t : Tree s width plan tail f h xs)
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel) (P : Log J → Prop) :
    t.tally P = Blocks.Concrete.TraceEvents.tally s t.leaves P := by
  unfold Blocks.Concrete.TraceEvents.tally
  induction t with
  | @halt f h xs ys stop last =>
    have done : trace s f = h := replay_stop s width f plan run short stop
    rw [Tree.tally,Tree.leaves,sum_singleton,weight,used,done]
    rfl
  | reread read fuel _ step _ ih =>
    exact ih (.reply run read step) fuel
  | fresh read fuel new step next ih =>
    rw [Tree.tally,split_sum read fuel new step next run]
    exact sum_congr rfl fun a _ => ih a (fresh_prefix run read new step a) fuel

/-- Transcript events only. A residual depending on unseen coordinates
still requires the per-fiber bound of TraceEvents.Rows. -/
theorem Tree.observed_count (t : Tree s width plan (fun _ => []) f [] [])
    (P : Log J → Prop) :
    ((tables J space).filter fun g => P (trace s g)).card = t.tally P :=
  (Blocks.Concrete.TraceEvents.observed_count t.cover P).trans
    (t.tally_eq .nil (Nat.zero_le _) P).symm

theorem Tree.priced_iff (t : Tree s width plan (fun _ => []) f [] [])
    (P : Log J → Prop) (cost : Nat) :
    Blocks.Concrete.TraceEvents.Priced s t.leaves P cost ↔
      t.tally P * 2^209 ≤ cost * (tables J space).card := by
  rw [Blocks.Concrete.TraceEvents.Priced,t.tally_eq .nil (Nat.zero_le _) P]

#print axioms fresh_prefix
#print axioms Tree.leaf
#print axioms separate
#print axioms split_sum
#print axioms Tree.distinct
#print axioms Tree.follow
#print axioms Tree.stopped
#print axioms Tree.execution
#print axioms Tree.histories
#print axioms Tree.simulates
#print axioms reread_mass
#print axioms fresh_mass
#print axioms Tree.mass
#print axioms Tree.full
#print axioms Tree.cover
#print axioms Tree.tally_eq
#print axioms Tree.observed_count
#print axioms Tree.priced_iff
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Adaptive
end
