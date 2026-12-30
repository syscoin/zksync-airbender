import NativeWorkAppDenseDrawTree
import NativeWorkAppDenseDrawPolicy

/-!
Zero-based ordinary inputs. A cut is an exclusive word offset in the
proof tape. The lookup digest is already public at input zero. A seeded
absorption supplies block zero itself, including for the standard layers.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPrefix

open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open Blocks.Concrete
open DenseAbsorbs (Op)
open DenseDispatch (Oracle)
open DenseDrawTree (Tree block compile beginDraws offer evalTree answers)
open DenseDrawPolicy (signals replies trigger policy)
attribute [local irreducible] Blake.hashes DenseCascade.program DenseCascade.draw

def asks (ks : List Op) := (ks.map fun k => k.blocks - 1).sum
def span (ks : List Op) := (ks.map Op.size).sum

/-- Relative words through the operation issuing input i. At exhaustion
this gives the entire extent, including any trailing seeded operations. -/
def need : List Op → Nat → Nat
  | [], _ => 0
  | k :: ks, i =>
    k.size + if i < k.blocks - 1 then 0 else need ks (i - (k.blocks - 1))

theorem asks_cons (k : Op) (ks : List Op) :
    asks (k :: ks) = k.blocks - 1 + asks ks := by
  simp only [asks, List.map_cons, List.sum_cons]

theorem span_cons (k : Op) (ks : List Op) :
    span (k :: ks) = k.size + span ks := by
  simp only [span, List.map_cons, List.sum_cons]

theorem need_append (xs ys : List Op) (i : Nat) :
    need (xs ++ ys) i =
      if i < asks xs then need xs i else span xs + need ys (i - asks xs) := by
  induction xs generalizing i with
  | nil => simp [asks, span]
  | cons k ks ih =>
    simp only [List.cons_append, need, asks_cons, span_cons]
    by_cases h : i < k.blocks - 1
    · have t : i < k.blocks - 1 + asks ks := by omega
      simp only [ite_eq_left h, ite_eq_left t]
    · simp only [ite_eq_right h, ih]
      by_cases t : i - (k.blocks - 1) < asks ks
      · have u : i < k.blocks - 1 + asks ks := by omega
        rw [ite_eq_left t, ite_eq_left u]
      · have u : ¬ i < k.blocks - 1 + asks ks := by omega
        rw [ite_eq_right t, ite_eq_right u, Nat.sub_sub, Nat.add_assoc]

def products : List Op :=
  ⟨192,4⟩ :: (DenseGkr.plan.take 20).flatMap DenseAbsorbs.layer

def standards : List Op := (DenseGkr.plan.drop 20).flatMap DenseAbsorbs.layer

theorem plan_parts : DenseAbsorbs.plan = products ++ standards := by
  rw [DenseAbsorbs.plan, products, standards, List.cons_append,
    ← List.flatMap_append, List.take_append_drop]

theorem part_sizes :
    asks products = 23 ∧ span products = 7152 ∧ asks standards = 0 ∧ span standards = 2004 := by
  decide +kernel

theorem need_full (ks : List Op) (i : Nat) (h : asks ks ≤ i) :
    need ks i = span ks := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    rw [asks_cons] at h
    have late : ¬ i < k.blocks - 1 := by omega
    rw [need, span_cons, ite_eq_right late, ih (i - (k.blocks - 1)) (by omega)]

theorem plan_need (i : Nat) :
    need DenseAbsorbs.plan i = if i < 23 then need products i else 9156 := by
  have h : asks standards ≤ i - 23 := by rw [part_sizes.2.2.1]; omega
  rw [plan_parts, need_append, part_sizes.1, part_sizes.2.1,
    need_full standards (i - 23) h, part_sizes.2.2.2]

/-- The public controller needs no tape after the final ordinary reply. -/
def bound : Nat → Nat
  | 0 => 0
  | i + 1 => if i < asks DenseAbsorbs.plan then 138 + need DenseAbsorbs.plan i else 0

theorem schedule : (List.range 24).map bound =
    [0,330,330,330,450,594,762,954,1170,1410,1674,1962,
     2274,2610,2970,3354,3762,4194,4650,5130,5634,6162,6714,7290] := by
  decide +kernel

theorem last_bound : bound 23 = 7290 := by decide +kernel

theorem end_bound : bound 24 = 0 ∧ 138 + span DenseAbsorbs.plan = 9294 := by
  decide +kernel

attribute [local irreducible] DenseAbsorbs.plan

theorem split_take {a b : Words} {n m : Nat}
    (same : a.take (n + m) = b.take (n + m)) :
    a.take n = b.take n ∧ (a.drop n).take m = (b.drop n).take m := by
  constructor
  · simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
      using congrArg (List.take n) same
  · simpa only [List.drop_take, Nat.add_sub_cancel_left]
      using congrArg (List.drop n) same

theorem ask_nil (k : Words) (h : k.length = 8) (f : Seed → Tree) :
    offer (.ask k h f) [] = some k := rfl

theorem ask_cons (k : Words) (h : k.length = 8) (f : Seed → Tree)
    (d : Seed) (ds : List Seed) :
    offer (.ask k h f) (d :: ds) = offer (f d) ds := rfl

/-- Either still inside this draw, independently of its continuation,
or past it with the same residual replies and seed for every continuation. -/
theorem block_cases (s : Seed) (n : Nat) (ds : List Seed) :
    (ds.length < n - 1 ∧ ∃ k : Words, ∀ f : Seed → Tree,
      offer (block f s n) ds = some k) ∨
    (∃ (z : Seed) (rest : List Seed), ds.length = n - 1 + rest.length ∧
      ∀ f : Seed → Tree, offer (block f s n) ds = offer (f z) rest) := by
  induction n using Nat.twoStepInduction generalizing s ds with
  | zero => exact Or.inr ⟨s, ds, by omega, fun f => by rw [block]⟩
  | one => exact Or.inr ⟨s, ds, by omega, fun f => by rw [block]⟩
  | more n _ ih =>
    cases ds with
    | nil =>
      refine Or.inl ⟨by rw [List.length_nil]; omega, List.ofFn s, ?_⟩
      intro f
      rw [block, ask_nil]
    | cons d ds =>
      rcases ih d ds with ⟨lt, k, key⟩ | ⟨z, rest, len, step⟩
      · refine Or.inl ⟨by rw [List.length_cons]; omega, k, ?_⟩
        intro f
        rw [block, ask_cons, key]
      · refine Or.inr ⟨z, rest, by rw [List.length_cons]; omega, ?_⟩
        intro f
        rw [block, ask_cons, step]

theorem compile_prefix (ks : List Op) (s : Seed) (p : Nat) (ds : List Seed)
    {a b : Words} (same : a.take (need ks ds.length) = b.take (need ks ds.length)) :
    offer (compile ⟨s,a,p⟩ ks) ds = offer (compile ⟨s,b,p⟩ ks) ds := by
  induction ks generalizing s p ds a b with
  | nil => simp only [compile]
  | cons k ks ih =>
    rw [need] at same
    obtain ⟨head, tail⟩ := split_take same
    simp only [compile, head]
    rcases block_cases (Blake.hashes.chain s (b.take k.size)) k.blocks ds with
      ⟨_, key, eq⟩ | ⟨z, rest, len, step⟩
    · rw [eq, eq]
    · rw [step, step]
      rw [ite_eq_right (show ¬ ds.length < k.blocks - 1 by omega),
        show ds.length - (k.blocks - 1) = rest.length by omega] at tail
      exact ih z (p + k.blocks) rest tail

theorem compile_done (ks : List Op) (s : Seed) (a : Words) (p : Nat)
    (ds : List Seed) (h : asks ks ≤ ds.length) :
    offer (compile ⟨s,a,p⟩ ks) ds = none := by
  induction ks generalizing s a p ds with
  | nil => cases ds <;> rfl
  | cons k ks ih =>
    rw [asks_cons] at h
    simp only [compile]
    rcases block_cases (Blake.hashes.chain s (a.take k.size)) k.blocks ds with
      ⟨lt, _⟩ | ⟨z, rest, len, step⟩
    · omega
    · rw [step]
      exact ih z (a.drop k.size) (p + k.blocks) rest (by omega)

theorem offer_prefix (first : Words) (ds : List Seed) {a b : Words}
    (same : a.take (bound ds.length) = b.take (bound ds.length)) :
    offer (beginDraws a first) ds = offer (beginDraws b first) ds := by
  by_cases ok : first.length = 8
  · simp only [beginDraws, dite_eq_left ok]
    cases ds with
    | nil => rfl
    | cons d ds =>
      rw [ask_cons, ask_cons]
      by_cases h : ds.length < asks DenseAbsorbs.plan
      · rw [List.length_cons, bound, ite_eq_left h] at same
        exact compile_prefix _ d 3 ds (split_take same).2
      · have enough : asks DenseAbsorbs.plan ≤ ds.length := by omega
        rw [compile_done _ d (a.drop 138) 3 ds enough, compile_done _ d (b.drop 138) 3 ds enough]
  · simp only [beginDraws, dite_eq_right ok]

theorem last_input (first : Words) (ds : List Seed) (n : ds.length = 23)
    {a b : Words} (same : a.take 7290 = b.take 7290) :
    offer (beginDraws a first) ds = offer (beginDraws b first) ds := by
  apply offer_prefix
  rwa [n, last_bound]

theorem stage_input (H G : Oracle) (w v : DenseWhir.Work) (a b : Words)
    (i : Nat) (hi : i < 24)
    (first : H (DenseDrawPlan.root w) = G (DenseDrawPlan.root v))
    (same : a.take (bound i) = b.take (bound i))
    (past : answers H ((DenseDrawPlan.stage w a H).take i) =
            answers G ((DenseDrawPlan.stage v b G).take i)) :
    (DenseDrawPlan.stage w a H)[i]? = (DenseDrawPlan.stage v b G)[i]? := by
  have x := DenseDrawTree.replay H a w i
  have y := DenseDrawTree.replay G b v i
  dsimp only at x y
  rw [← x, ← y, past, first]
  apply offer_prefix
  rw [answers, List.length_map, List.length_take, (DenseDrawPlan.start v b G).1,
    Nat.min_eq_left (Nat.le_of_lt hi)]
  exact same

/-- The actual mixed policy at one public history, including its worker fallback. -/
theorem policy_prefix (m : Nat) (ctl : DenseDriver.Controller) (hs : List DenseMix.Notice)
    {a b : Words}
    (same : a.take (bound (replies hs).length) = b.take (bound (replies hs).length)) :
    policy m a ctl hs = policy m b ctl hs := by
  cases active : trigger (signals hs) with
  | none => rw [DenseDrawPolicy.outside m active, DenseDrawPolicy.outside m active]
  | some first =>
    have eq := offer_prefix first (replies hs) same
    cases hit : offer (beginDraws a first) (replies hs) with
    | none =>
      rw [DenseDrawPolicy.release m active hit,
        DenseDrawPolicy.release m active (eq.symm.trans hit)]
    | some k =>
      obtain ⟨_, left⟩ := DenseDrawPolicy.answer m (ctl := ctl) active hit
      obtain ⟨_, right⟩ := DenseDrawPolicy.answer m (ctl := ctl) active (eq.symm.trans hit)
      rw [left, right]

/-- The provider sees only reverse public notices and the requested word count. -/
def adaptive (m : Nat) (ctl : DenseDriver.Controller)
    (provide : List DenseMix.Notice → Nat → Words) : DenseMix.Policy m := fun hs =>
  let n := bound (replies hs).length
  policy m ((provide hs n).take n) ctl hs

theorem adaptive_step (m : Nat) (ctl : DenseDriver.Controller)
    (provide : List DenseMix.Notice → Nat → Words) (hs : List DenseMix.Notice)
    (tape : Words)
    (localWords : (provide hs (bound (replies hs).length)).take (bound (replies hs).length) =
      tape.take (bound (replies hs).length)) :
    adaptive m ctl provide hs = policy m tape ctl hs := by
  dsimp only [adaptive]
  apply policy_prefix
  rw [List.take_take, Nat.min_self]
  exact localWords

/-! Carry the last ordinary reply through the remaining seeded transitions. -/

def delivered (H : Oracle) (q : Tree) : List Seed := answers H (evalTree H q)

theorem delivered_ask (H : Oracle) (k : Words) (len : k.length = 8) (f : Seed → Tree) :
    delivered H (.ask k len f) =
      (DenseJournal.read k H).value :: delivered H (f (DenseJournal.read k H).value) := by
  simp only [delivered, evalTree, answers, List.map_cons]

theorem block_seed (H G : Oracle) (f g : Seed → Tree) (s : Seed) (n : Nat)
    (same : delivered H (block f s n) = delivered G (block g s n)) :
    (DenseCascade.draw s n H).value.2 = (DenseCascade.draw s n G).value.2 ∧
    delivered H (f (DenseCascade.draw s n H).value.2) =
      delivered G (g (DenseCascade.draw s n G).value.2) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero =>
    rw [block, block] at same
    rw [DenseCascade.draw]
    exact ⟨rfl, same⟩
  | one =>
    rw [block, block] at same
    rw [DenseCascade.draw]
    exact ⟨rfl, same⟩
  | more n _ ih =>
    simp only [block, delivered_ask, List.cons.injEq] at same
    obtain ⟨d, tail⟩ := same
    rw [d] at tail
    simp only [DenseCascade.draw, DenseJournal.nextCall, DenseJournal.fixed, d]
    exact ih _ tail

theorem program_seed (H G : Oracle) (ks : List Op) (s : Seed) (p : Nat)
    {a b : Words} (same : a.take (span ks) = b.take (span ks))
    (past : delivered H (compile ⟨s,a,p⟩ ks) = delivered G (compile ⟨s,b,p⟩ ks)) :
    (DenseCascade.program ⟨s,a,p⟩ ks H).value.result.seed =
      (DenseCascade.program ⟨s,b,p⟩ ks G).value.result.seed := by
  induction ks generalizing s p a b with
  | nil => simp only [DenseCascade.program, DenseJournal.fixed]
  | cons k ks ih =>
    rw [span_cons] at same
    obtain ⟨head, tail⟩ := split_take same
    simp only [compile, head] at past
    obtain ⟨d, more⟩ := block_seed H G _ _ _ _ past
    rw [d] at more
    simp only [DenseCascade.program, DenseCascade.absorb, DenseJournal.nextCall,
      DenseJournal.fixed, head, d]
    exact ih _ (p + k.blocks) tail more

theorem batch_seed (H G : Oracle) (w v : DenseWhir.Work) (a b : Words)
    (first : H (DenseDrawPlan.root w) = G (DenseDrawPlan.root v))
    (same : a.take 9294 = b.take 9294)
    (past : answers H (DenseDrawPlan.stage w a H) =
            answers G (DenseDrawPlan.stage v b G)) :
    (DenseDrawPlan.gkr w a H).value.result.seed =
      (DenseDrawPlan.gkr v b G).value.result.seed := by
  rw [← DenseDrawTree.stage a w H, ← DenseDrawTree.stage b v G, first] at past
  let key := List.ofFn (G (DenseDrawPlan.root v))
  change delivered H (beginDraws a key) = delivered G (beginDraws b key) at past
  have len : key.length = 8 := List.length_ofFn
  simp only [beginDraws, dite_eq_left len, delivered_ask, List.cons.injEq] at past
  obtain ⟨d, more⟩ := past
  rw [d] at more
  rw [← end_bound.2] at same
  simp only [DenseDrawPlan.gkr, DenseDrawPlan.afterLookup, first]
  change (DenseCascade.program ⟨(DenseJournal.read key H).value,a.drop 138,3⟩
    DenseAbsorbs.plan H).value.result.seed = _
  rw [d]
  exact program_seed H G _ _ 3 (split_take same).2 more

theorem batch_fixed (H : Oracle) (w : DenseWhir.Work) {a b : Words}
    (same : a.take 9294 = b.take 9294) :
    (DenseDrawPlan.gkr w a H).value.result.seed =
      (DenseDrawPlan.gkr w b H).value.result.seed := by
  rw [← end_bound.2] at same
  have eq := DenseAbsorbs.local_run (DenseCascade.hashes H) DenseAbsorbs.plan
    (DenseJournal.read (List.ofFn (H (DenseDrawPlan.root w))) H).value 3 (split_take same).2
  rw [DenseDrawPlan.gkr, DenseDrawPlan.gkr, (DenseCascade.link ..).1, (DenseCascade.link ..).1]
  exact congrArg Prod.fst eq

#print axioms asks_cons
#print axioms span_cons
#print axioms need_append
#print axioms plan_parts
#print axioms part_sizes
#print axioms need_full
#print axioms plan_need
#print axioms schedule
#print axioms last_bound
#print axioms end_bound
#print axioms split_take
#print axioms ask_nil
#print axioms ask_cons
#print axioms block_cases
#print axioms compile_prefix
#print axioms compile_done
#print axioms offer_prefix
#print axioms last_input
#print axioms stage_input
#print axioms policy_prefix
#print axioms adaptive_step
#print axioms delivered_ask
#print axioms block_seed
#print axioms program_seed
#print axioms batch_seed
#print axioms batch_fixed

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPrefix
