import Budget
set_option autoImplicit false

/-!
Airbender 06ce4450f4c9da9235d79107400a27a09f9b3e7b.
Positive composition for the counted plain native path: one unsigned application,
one unrolled verifier, one bridge, then one or more unified recursion programs.
The final CPU verification charges the last program's proofs, not a new program.

This is a conditional model. Validity of each program execution and its component
proofs, faithful projection of the loops and registers, and trusted setup/PC
identities are inputs. The hash assumption is restricted to images in this
execution and the trusted target. No global hash injectivity is assumed.
-/

namespace NativeChain
open Ledger

abbrev Digest := Fin 8 → BitVec 32
def blank : Digest := fun _ => 0

/-- In order, the eight 8-word slots of recursion_chain.rs:19–60. -/
structure Image where
  app : Digest
  unrolled : Digest
  moreUnrolled : Digest
  bridge : Digest
  unified : Digest
  firstCompression : Digest
  moreCompression : Digest
  finalCompression : Digest

def begin (app : Digest) : Image :=
  ⟨app, blank, blank, blank, blank, blank, blank, blank⟩

def trusted (app unrolled bridge unified : Digest) : Image :=
  ⟨app, unrolled, blank, bridge, unified, blank, blank, blank⟩

/-- 'loop 0' is the first unified verifier, after the bridge. -/
inductive Stage where
  | app | unrolled | bridge | loop (extra : Nat)

def Stage.next : Stage → Stage
  | .app => .unrolled
  | .unrolled => .bridge
  | .bridge => .loop 0
  | .loop n => .loop (n+1)

def Stage.state : Stage → NC1.Regs
  | .app => NC1.start
  | .unrolled => ⟨0,0,0,1⟩
  | .bridge => ⟨0,0,0,3⟩
  | .loop n => ⟨0,n+1,0,3⟩

theorem advance_meter (s : Stage) : NC1.Move s.state s.next.state := by
  cases s with
  | app => exact NC1.Move.milestone NC1.start 1 (.inl ⟨rfl,rfl⟩)
  | unrolled => exact NC1.Move.milestone (Stage.unrolled.state) 3 (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  | bridge => exact NC1.Move.unified Stage.bridge.state
  | loop n => exact NC1.Move.unified (Stage.loop n).state

/-- A repeated unified proof compares the existing identifier and leaves its slot intact. -/
def record (s : Stage) (old : Image) (id : Digest) : Image :=
  match s with
  | .app => {old with unrolled := id}
  | .unrolled => {old with bridge := id}
  | .bridge => {old with unified := id}
  | .loop _ => old

def repeatOK (s : Stage) (old : Image) (id : Digest) :=
  ∀ n, s = .loop n → id = old.unified

/-- Program identities in NC1.Run order, from outermost to innermost. -/
def ids (s : Stage) (i : Image) : List Digest :=
  match s with
  | .app => [i.app]
  | .unrolled => [i.unrolled, i.app]
  | .bridge => [i.bridge, i.unrolled, i.app]
  | .loop n => List.replicate (n+1) i.unified ++ [i.bridge, i.unrolled, i.app]

theorem record_ids (s : Stage) (old : Image) (id : Digest) (ok : repeatOK s old id) :
    ids s.next (record s old id) = id :: ids s old ∧ (record s old id).app = old.app := by
  cases s with
  | app | unrolled | bridge => exact ⟨rfl,rfl⟩
  | loop n =>
    rw [ok n rfl]
    exact ⟨rfl,rfl⟩

structure Layer where
  program : Digest
  bins : List (Kind × Nat)

def delegates : List Kind :=
  [.blake2_with_extended_control, .bigint_with_extended_control, .keccak_special5,
   .keccak_theta_rho, .keccak_column_parity, .keccak_chi5]

/-- Counts for the standalone I/T loop occur only on the two unrolled machines. -/
def families : Stage → List Kind
  | .app => [.add_sub_lui_auipc_mop, .jump_branch_slt, .shift_binop, .unsigned_mul_div,
      .mem_word_only, .mem_subword_only, .inits_and_teardowns] ++ delegates ++ [.sha256_group4]
  | .unrolled => [.add_sub_lui_auipc_mop, .jump_branch_slt, .shift_binop,
      .mem_word_only, .inits_and_teardowns] ++ delegates
  | .bridge | .loop _ => .unified_reduced_machine :: delegates

def shape (s : Stage) (l : Layer) : Prop :=
  l.bins.map Prod.fst = families s ∧
  (∀ k n, (k,n) ∈ l.bins →
    (k = .inits_and_teardowns ∨ k = .unified_reduced_machine → 0 < n) ∧
    (s ≠ .app → k ∈ delegates → k ≠ .blake2_with_extended_control → n = 0))

def charges (l : Layer) : List Nat := l.bins.map Prod.snd
def counts (ls : List Layer) := ls.map charges
def expand (bins : List (Kind × Nat)) : List Kind :=
  bins.flatMap (fun b => List.replicate b.2 b.1)
def components (ls : List Layer) := ls.flatMap (fun l => expand l.bins)

theorem expand_length (bins : List (Kind × Nat)) :
    (expand bins).length = (bins.map Prod.snd).sum := by
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    change (List.replicate b.2 b.1 ++ expand bs).length = _
    rw [List.length_append, List.length_replicate, ih, List.map_cons, List.sum_cons]

theorem coverage (ls : List Layer) :
    (components ls).length = (counts ls).flatten.sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (expand l.bins ++ components ls).length = (charges l :: counts ls).flatten.sum
    rw [List.length_append, expand_length, ih, List.flatten_cons, List.sum_append]
    rfl

/-- x10–x17, x18–x25 and x26–x29, respectively. -/
structure Receipt where
  statement : Digest
  digest : Digest
  wire : NC1.Regs

/-- The local proof relation must concern this actual layer, child and output.
Its cryptographic justification, including end-parameter identity, is external. -/
structure Checks where
  hash : Image → Digest
  verified : Stage → Layer → Option Receipt → Digest → Prop

/-- A successful, projected execution, including each preimage read or recorded.
The child receipt is shared by the local check, the carry, the digest and the meter.
The local counters are taken from the very same family bins as the proof checks. -/
inductive Accepted (c : Checks) : Stage → List Layer → Receipt → List Image → Prop where
  | app {l : Layer} {out : Receipt} {n : Nat}
      (layout : shape .app l)
      (verified : c.verified .app l none out.statement)
      (meter : NC1.scan 4095 0 (charges l) = some n)
      (finished : NC1.finish NC1.start n = some out.wire)
      (sent : out.digest = c.hash (begin l.program)) :
      Accepted c .app [l] out [begin l.program]
  | step {s : Stage} {ls : List Layer} {child out : Receipt} {seen : List Image}
      {l : Layer} {recovered : Image} {n total : Nat}
      (prior : Accepted c s ls child seen)
      (layout : shape s.next l)
      (verified : c.verified s.next l (some child) out.statement)
      (carried : out.statement = child.statement)
      (got : c.hash recovered = child.digest)
      (basePresent : recovered.app ≠ blank)
      (same : repeatOK s recovered l.program)
      (meter : NC1.scan 4095 0 (charges l) = some n)
      (inherited : NC1.inherit n child.wire = some (s.state,total))
      (finished : NC1.finish s.next.state total = some out.wire)
      (sent : out.digest = c.hash (record s recovered l.program)) :
      Accepted c s.next (l :: ls) out (record s recovered l.program :: recovered :: seen)

variable {c : Checks} {s : Stage} {ls : List Layer} {out : Receipt} {seen : List Image}

theorem Accepted.run (a : Accepted c s ls out seen) : NC1.Run (counts ls) out.wire := by
  induction a with
  | app _ _ meter done _ => exact NC1.Run.base meter done
  | step _ _ _ _ _ _ _ meter hInherit done _ ih =>
    exact NC1.Run.step ih meter hInherit (advance_meter _) done

theorem Accepted.decoded (a : Accepted c s ls out seen) :
    NC1.decode out.wire = some (s.state, (components ls).length) := by
  rw [coverage]
  cases a with
  | app _ _ meter done _ =>
    obtain ⟨eq, limit⟩ := (NC1.scan_spec _ (by decide : 0 ≤ 4095)).mp meter
    simpa [counts, Stage.state, eq] using (NC1.finish_spec limit).mp done
  | step prior _ _ _ _ _ _ meter hInherit done _ =>
    obtain ⟨_, decoded, _⟩ := prior.run.exact
    obtain ⟨_, eq, limit⟩ := NC1.inherit_spec meter decoded hInherit
    simpa [counts, eq, Nat.add_comm] using (NC1.finish_spec limit).mp done

/-- Only statements along this particular path and its expected profile are compared. -/
def Binds (c : Checks) (seen : List Image) : Prop :=
  ∀ i ∈ seen, ∀ j ∈ seen, c.hash i = c.hash j → i = j

theorem Binds.tail {i : Image} (h : Binds c (i :: seen)) : Binds c seen := by
  intro x hx y hy
  exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

def BaseChecked (c : Checks) (id result : Digest) : Prop :=
  ∃ l, l.program = id ∧ shape .app l ∧ c.verified .app l none result

theorem Accepted.identity (a : Accepted c s ls out seen) (bind : Binds c seen) :
    ∃ i ∈ seen, out.digest = c.hash i ∧ ls.map Layer.program = ids s i := by
  induction a with
  | app _ _ _ _ sent =>
    exact ⟨_, List.mem_cons_self .., sent, rfl⟩
  | @step s ls child out seen l recovered n total prior _ _ _ got _ same _ _ _ sent ih =>
    obtain ⟨i, hi, hg, order⟩ := ih bind.tail.tail
    have h : recovered = i :=
      bind.tail _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ hi) (got.trans hg)
    subst i
    refine ⟨_, List.mem_cons_self .., sent, ?_⟩
    rw [List.map_cons, order, (record_ids s recovered l.program same).1]

def programAt (s : Stage) (i : Image) : Digest :=
  match s with
  | .app => i.app
  | .unrolled => i.unrolled
  | .bridge => i.bridge
  | .loop _ => i.unified

theorem next_ids (s : Stage) (i : Image) :
    ids s.next i = programAt s.next i :: ids s i := by
  cases s <;> rfl

/-- Each induction hypothesis concerns the actual child's statement and the
approved identity for its role. A statement invariant independent of stage
needs only the identity function as the local preservation proof. -/
theorem Accepted.compose {approved : Image} {valid : Stage → Digest → Prop}
    (a : Accepted c s ls out seen) (order : ls.map Layer.program = ids s approved)
    (base : ∀ x, BaseChecked c approved.app x → valid .app x)
    (localProof : ∀ (t : Stage) (l : Layer) (child : Receipt),
      l.program = programAt t.next approved → shape t.next l →
      c.verified t.next l (some child) child.statement →
      valid t child.statement → valid t.next child.statement) :
    valid s out.statement := by
  induction a with
  | @app l out n layout verified _ _ _ =>
    have id : l.program = approved.app := (List.cons.inj order).1
    exact base _ ⟨l,id,layout,verified⟩
  | @step t ls child parent _ l _ _ _ _ layout verified carry _ _ _ _ _ _ _ ih =>
    rw [List.map_cons, next_ids] at order
    obtain ⟨head, tail⟩ := List.cons.inj order
    rw [carry] at verified ⊢
    exact localProof t l child head layout verified (ih tail)

private theorem member_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem shape.positive {l : Layer} (h : shape s l) : 0 < (charges l).sum := by
  have required : ∃ k ∈ l.bins.map Prod.fst,
      k = .inits_and_teardowns ∨ k = .unified_reduced_machine := by
    rw [h.1]
    cases s with
    | app | unrolled => exact ⟨.inits_and_teardowns, by simp [families], Or.inl rfl⟩
    | bridge | loop => exact ⟨.unified_reduced_machine, List.mem_cons_self .., Or.inr rfl⟩
  obtain ⟨k, hk, required⟩ := required
  obtain ⟨⟨kind,n⟩, hb, rfl⟩ := List.mem_map.mp hk
  have pos := (h.2 kind n hb).1 required
  exact Nat.lt_of_lt_of_le pos (member_le_sum (List.mem_map.mpr ⟨_, hb, rfl⟩))

theorem Accepted.depth (a : Accepted c s ls out seen) : NC1.depth s.state = ls.length := by
  obtain ⟨_, recorded, hd⟩ := a.run.exact
  obtain ⟨h, _⟩ := Prod.mk.inj (Option.some.inj (recorded.symm.trans a.decoded))
  rw [← h]
  simpa only [counts, List.length_map] using hd

/-- The constructive induction step. Given a verified child and successful
local non-meter checks, a parent with this same statement can be recorded
exactly when its additional components and its one program fit the two limits. -/
theorem extend_iff {l : Layer} {recovered : Image}
    (a : Accepted c s ls out seen) (layout : shape s.next l)
    (verified : c.verified s.next l (some out) out.statement)
    (got : c.hash recovered = out.digest) (basePresent : recovered.app ≠ blank)
    (same : repeatOK s recovered l.program) :
    (∃ parent : Receipt, parent.statement = out.statement ∧
      Accepted c s.next (l :: ls) parent (record s recovered l.program :: recovered :: seen)) ↔
    (components ls).length + (expand l.bins).length ≤ 4095 ∧ ls.length + 1 ≤ 10 := by
  constructor
  · rintro ⟨_, _, parent⟩
    obtain ⟨_, limit, depth⟩ := parent.run.limits
    rw [← coverage] at limit
    change (expand l.bins ++ components ls).length ≤ 4095 at limit
    rw [List.length_append, Nat.add_comm] at limit
    exact ⟨limit, by simpa only [counts, List.length_map, List.length_cons] using depth⟩
  · rw [expand_length]
    change (components ls).length + (charges l).sum ≤ 4095 ∧ _ → _
    rintro ⟨limit, depth⟩
    let n := (charges l).sum
    let total := n + (components ls).length
    have pos : 0 < n := layout.positive
    have localOK : NC1.scan 4095 0 (charges l) = some n :=
      (NC1.scan_spec _ (by decide : 0 ≤ 4095)).mpr ⟨(Nat.zero_add n).symm, by omega⟩
    have inherited : NC1.inherit n out.wire = some (s.state,total) := by
      have fits : (components ls).length ≤ 4095 - n := by omega
      simp [NC1.inherit, a.decoded, NC1.charge, fits, total]
    have allowed : NC1.allowed s.next.state.word := by
      cases s <;> simp [Stage.next, Stage.state, NC1.allowed]
    have edge := (advance_meter s).depth_step
    have childDepth := a.depth
    have lower := ((NC1.decode_spec ..).mp a.decoded).2.2.2.1
    have adm := (NC1.admissible_iff s.next.state total).mpr
      ⟨allowed, by omega, by unfold total; omega⟩
    let parent : Receipt :=
      ⟨out.statement, c.hash (record s recovered l.program), NC1.encoded s.next.state total⟩
    exact ⟨parent, rfl, .step a layout verified rfl got basePresent same localOK inherited
       (by simp [NC1.finish, adm, parent]) rfl⟩

/-- The two unrolled layouts each have one standalone I/T *bin*. Unified
programs include that work inside the unified machine instead. -/
def layouts : Stage → List (List Kind)
  | .app => [families .app]
  | .unrolled => [families .unrolled, families .app]
  | .bridge => [families .bridge, families .unrolled, families .app]
  | .loop n =>
    List.replicate (n+1) (families (.loop 0)) ++
    [families .bridge, families .unrolled, families .app]

theorem Accepted.layouts (a : Accepted c s ls out seen) :
    ls.map (fun l => l.bins.map Prod.fst) = NativeChain.layouts s := by
  induction a with
  | app layout _ _ _ _ => exact congrArg (fun x => [x]) layout.1
  | @step s _ _ _ _ _ _ _ _ _ layout _ _ _ _ _ _ _ _ _ ih =>
    rw [List.map_cons, layout.1, ih]
    cases s <;> rfl

/-- CPU profile check after NC1 decode. The artifact must match the proven
state. The template allows extra unified rounds by taking the maximum with 1. -/
def matchesProfile (artifact proven : NC1.Regs) : Prop :=
  artifact = proven ∧ proven = ⟨0, max proven.unified 1, 0, 3⟩

theorem stage_of_profile {artifact : NC1.Regs} (h : matchesProfile artifact s.state) :
    ∃ k, s = .loop k := by
  cases s with
  | loop n => exact ⟨n,rfl⟩
  | app | unrolled | bridge =>
    have eq := congrArg NC1.Regs.unified h.2
    simp [Stage.state, NC1.start] at eq

/-- All lengths include the final proof's own machine and delegations.
The model's FF09 cost bound is an imported arithmetic subtotal only. -/
structure Accounted (approved : Image) (artifact : NC1.Regs) (n : Nat)
    (ls : List Layer) (out : Receipt) : Prop where
  positive : 0 < artifact.unified
  programs : ls.map Layer.program = List.replicate artifact.unified approved.unified ++
    [approved.bridge, approved.unrolled, approved.app]
  familyOrder : ls.map (fun l => l.bins.map Prod.fst) =
    List.replicate artifact.unified (families (.loop 0)) ++
      [families .bridge, families .unrolled, families .app]
  encoded : out.wire = NC1.encoded artifact n
  count : n = (components ls).length
  depth : NC1.programs artifact = some ls.length
  layers : ls.length = 3 + artifact.unified
  lower : ls.length ≤ n
  componentLimit : n ≤ 4095
  programLimit : ls.length ≤ 10
  unifiedLimit : artifact.unified ≤ 7
  cost : Ledger.charge .ff09 (components ls) ls.length ≤ Ledger.subtotal

theorem accepted_outer {app unrolled bridge unified claim : Digest}
    {artifact proven : NC1.Regs} {n : Nat} {valid : Stage → Digest → Prop}
    (a : Accepted c s ls out seen)
    (bind : Binds c (trusted app unrolled bridge unified :: seen))
    (expected : out.digest = c.hash (trusted app unrolled bridge unified))
    (statement : out.statement = claim)
    (counter : NC1.decode out.wire = some (proven,n))
    (profile : matchesProfile artifact proven)
    (base : ∀ x, BaseChecked c app x → valid .app x)
    (localProof : ∀ (t : Stage) (l : Layer) (child : Receipt),
      l.program = programAt t.next (trusted app unrolled bridge unified) → shape t.next l →
      c.verified t.next l (some child) child.statement →
      valid t child.statement → valid t.next child.statement) :
    valid s claim ∧ Accounted (trusted app unrolled bridge unified) artifact n ls out := by
  obtain ⟨i, hi, hg, order⟩ := a.identity bind.tail
  have he : i = trusted app unrolled bridge unified :=
    bind _ (List.mem_cons_of_mem _ hi) _ (List.mem_cons_self ..) (hg.symm.trans expected)
  subst i
  refine ⟨statement ▸ a.compose (valid := valid) order base localProof, ?_⟩
  obtain ⟨hs, hn⟩ := Prod.mk.inj (Option.some.inj (a.decoded.symm.trans counter))
  subst proven
  obtain ⟨k,rfl⟩ := stage_of_profile profile
  obtain ⟨rfl,_⟩ := profile
  obtain ⟨encoded, mask, limit, lower, cap⟩ := (NC1.decode_spec ..).mp counter
  have lengthEq := congrArg List.length order
  simp only [ids, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil] at lengthEq
  have size : ls.length = 3 + (Stage.loop k).state.unified := by
    simp only [Stage.state]
    omega
  have depth := a.depth
  rw [depth] at limit lower
  have budget := Ledger.metered_run a.run (coverage ls)
  simp only [counts, List.length_map] at budget
  exact ⟨Nat.zero_lt_succ _, order, a.layouts, encoded, hn.symm,
    (NC1.programs_spec ..).mpr ⟨mask, depth.symm, limit⟩,
    size, lower, cap, limit, by omega, budget⟩

/-- Explicit final shape from the plain proving pipeline. This is an extra
premise for the two-component statements, not a consequence of NC1 decoding. -/
def pairBins : List (Kind × Nat) :=
  [(.unified_reduced_machine,1), (.blake2_with_extended_control,1),
   (.bigint_with_extended_control,0), (.keccak_special5,0), (.keccak_theta_rho,0),
   (.keccak_column_parity,0), (.keccak_chi5,0)]

theorem pair_layout {k : Nat} {l : Layer} (pair : l.bins = pairBins) :
    shape (.loop k) l := by
  unfold shape
  rw [pair]
  refine ⟨rfl, ?_⟩
  intro i n mem
  simp only [pairBins, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [delegates]

theorem last_components {terminal : Layer} (pair : terminal.bins = pairBins)
    (a : Accepted c s (terminal :: ls) out seen) :
    components (terminal :: ls) =
      .unified_reduced_machine :: .blake2_with_extended_control :: components ls ∧
    NC1.decode out.wire = some (s.state, (components ls).length + 2) ∧
    (components ls).length ≤ 4093 ∧ ls.length ≤ 9 := by
  have eq : components (terminal :: ls) =
      .unified_reduced_machine :: .blake2_with_extended_control :: components ls := by
    change expand terminal.bins ++ components ls = _
    rw [pair]
    rfl
  have hp : (charges terminal).sum = 2 := by
    unfold charges
    rw [pair]
    rfl
  obtain ⟨_, comp, dep⟩ := NC1.last_pair (layers := counts ls) hp a.run
  refine ⟨eq, ?_, by rwa [coverage], by simpa only [counts, List.length_map] using dep⟩
  rw [a.decoded, eq]
  rfl

/-- After the bridge, the first unified program and all later repeats follow
this same rule. Local non-meter checks are still premises of this equivalence. -/
theorem extend_final_pair_iff {k : Nat} {l : Layer} {recovered : Image}
    (a : Accepted c s ls out seen)
    (pair : l.bins = pairBins) (phase : s.next = .loop k)
    (verified : c.verified s.next l (some out) out.statement)
    (got : c.hash recovered = out.digest) (basePresent : recovered.app ≠ blank)
    (same : repeatOK s recovered l.program) :
    (∃ parent : Receipt, parent.statement = out.statement ∧
      Accepted c s.next (l :: ls) parent (record s recovered l.program :: recovered :: seen)) ↔
    (components ls).length ≤ 4093 ∧ ls.length ≤ 9 := by
  have layout : shape s.next l := by rw [phase]; exact pair_layout pair
  rw [extend_iff a layout verified got basePresent same, pair]
  have hp : (expand pairBins).length = 2 := rfl
  rw [hp]
  omega

#print axioms Accepted.compose
#print axioms accepted_outer
#print axioms extend_iff
#print axioms last_components
#print axioms extend_final_pair_iff

end NativeChain
