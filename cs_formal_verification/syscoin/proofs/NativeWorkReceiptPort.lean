import NativeWorkHashComparison
import NativeWorkPublicTest

/-!
FF09 at 267ec36. A single external construction port for all work calls
in a stopped receipt game. All guest code, the reader, the chain hash,
seeded absorptions and semantic relations remain parameters of the SAME
scenario. There is no primitive or inverse port in this experiment.

The intermediate finite law is the two-counter marginal of the weakly
ideal cipher model (Luykx, Mennink and Neves, 2016/827, Sections 3 and 5).
We count this marginal directly. No estimate for the deployed permutation
is inferred from that model.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.ReceiptPort
open Finset NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified NativeSampler.DrawLayout
open Concrete.DecisionTransfer
open scoped Classical

abbrev D := NativeSampler.DrawLayout.Digest
abbrev W := NativeSampler.DrawLayout.Word
abbrev Cell := D × D
abbrev Four := Fin 4 → W
abbrev Tape (e : Nat) := Table e × Table e

def zword : W := ⟨0,by decide⟩
def znonce : Nonce := ⟨0,by decide⟩
def zd : D := fun _ => zword

/-- Message keys seen by the internal cipher. The final byte counters
are 32 and 40 respectively, even when the padded messages coincide. -/
def key32 (a : D) := List.ofFn a ++ List.replicate 8 zword
def key40 (a : D) (n : Nonce) := input a n ++ List.replicate 6 zword

theorem key40_eq (a b : D) (n m : Nonce) :
    key40 a n = key40 b m ↔ a = b ∧ n = m := by
  constructor
  · intro h
    unfold key40 at h
    exact input_injective (List.append_cancel_right h)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem key_alias (a b : D) (n : Nonce) :
    key32 a = key40 b n ↔ a = b ∧ n = znonce := by
  have same : key32 a = key40 a znonce := by
    rw [key32,key40,input,List.append_assoc]
    rfl
  rw [same,key40_eq]
  exact and_congr Iff.rfl eq_comm

theorem key32_eq (a b : D) : key32 a = key32 b ↔ a = b := by
  constructor
  · intro h
    unfold key32 at h
    exact List.ofFn_injective (List.append_cancel_right h)
  · rintro rfl
    rfl

theorem zero_messages :
    key32 zd = List.replicate 16 zword ∧
    key40 zd znonce = List.replicate 16 zword := by
  have l : key32 zd = List.replicate 16 zword := by rfl
  exact ⟨l,((key_alias zd zd znonce).mpr ⟨rfl,rfl⟩).symm.trans l⟩

theorem constant40 (a : D) (n : Nonce) (x : W)
    (eq : key40 a n = List.replicate 16 x) :
    a = zd ∧ n = znonce ∧ x = zword := by
  have split : input a n ++ List.replicate 6 zword =
      List.replicate 10 x ++ List.replicate 6 x := eq
  have tail : zword :: List.replicate 5 zword = x :: List.replicate 5 x :=
    (List.append_inj split (by simp [input])).2
  have hx := (List.cons.inj tail).1.symm
  rw [hx,← zero_messages.2] at eq
  have h := (key40_eq a zd n znonce).mp eq
  exact ⟨h.1,h.2,hx⟩

theorem constant32 (a : D) (x : W)
    (eq : key32 a = List.replicate 16 x) : a = zd ∧ x = zword := by
  rw [(key_alias a a znonce).mpr ⟨rfl,rfl⟩] at eq
  have h := constant40 a znonce x eq
  exact ⟨h.1,h.2.2⟩

/-- Configured initial chaining value, distinct from the ordinary IV
in the other half of the compression input. -/
def initial : D := fun i => Statement.encode
  (((Blake.iv.setIfInBounds 0 (0x6A09E667 ^^^ 0x01010000 ^^^ 32))[i.val]?.getD 0).toBitVec)

theorem initial_rows : initial 0 ≠ initial 1 := by decide +kernel

/-- The right half is retained as auxiliary randomness. At a common IV
the output change of coordinates is its own inverse. -/
def feed (x : Cell) : Cell :=
  (fun i => Statement.encode ((Statement.asWord (initial i) ^^^
    Statement.asWord (x.2 i)) ^^^ Statement.asWord (x.1 i)),x.2)

theorem feed_twice (x : Cell) : feed (feed x) = x := by
  apply Prod.ext
  · funext i
    let m := Statement.asWord (initial i) ^^^ Statement.asWord (x.2 i)
    change Statement.encode (m ^^^ (m ^^^ Statement.asWord (x.1 i))) = x.1 i
    rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
    rfl
  · rfl

theorem feed_inj : Function.Injective feed := by
  intro x y h
  exact (feed_twice x).symm.trans ((congrArg feed h).trans (feed_twice y))

/-- The four constant rows in Section 3, equation (3). -/
def rows (a : Four) : Cell :=
  (fun i => if i.val < 4 then a 0 else a 1,
   fun i => if i.val < 4 then a 2 else a 3)

/-- The right input half of the one-block final compression. -/
def lastHalf (bytes : UInt32) : D := fun i =>
  let v := Blake.iv[i.val]?.getD 0
  Statement.encode ((if i.val = 4 then v ^^^ bytes
    else if i.val = 6 then ~~~v else v).toBitVec)

theorem counter_separation : (initial,lastHalf 32) ≠ (initial,lastHalf 40) := by
  intro eq
  have same : lastHalf 32 4 = lastHalf 40 4 := congrFun (Prod.mk.inj eq).2 4
  exact (by decide +kernel : lastHalf 32 4 ≠ lastHalf 40 4) same

theorem strong_input (b : D) (a : Four) : (initial,b) ≠ rows a := by
  intro eq
  have h := (Prod.mk.inj eq).1
  have h0 : initial 0 = a 0 := congrFun h 0
  have h1 : initial 1 = a 0 := congrFun h 1
  exact initial_rows (h0.trans h1.symm)

attribute [local irreducible] Fintype.card NativeSampler.limit Statement.hash

section Fiber
variable {e : Nat}

def cell (w : Tape e) (q : Paired.Key e) : Cell := (w.1 q,w.2 q)
def raw (w : Tape e) (q : Paired.Key e) : Cell := feed (cell w q)

theorem output (w : Tape e) (q : Paired.Key e) :
    (feed (raw w q)).1 = w.1 q := by
  rw [raw,feed_twice]
  rfl

theorem tape_ext {u v : Tape e} (h : ∀ q, cell u q = cell v q) : u = v :=
  Prod.ext (funext fun q => congrArg Prod.fst (h q))
    (funext fun q => congrArg Prod.snd (h q))

def write (w : Tape e) (q : Paired.Key e) (x : Cell) : Tape e :=
  (fun k => if k = q then x.1 else w.1 k,
   fun k => if k = q then x.2 else w.2 k)

theorem here (w : Tape e) (q : Paired.Key e) (x : Cell) :
    cell (write w q x) q = x := by simp [cell,write]

theorem away (w : Tape e) (q k : Paired.Key e) (x : Cell) (ne : k ≠ q) :
    cell (write w q x) k = cell w k := by simp [cell,write,ne]

/-- A constraint fixes one full cell from the other cells. -/
structure Rule (e : Nat) where
  dst : Paired.Key e
  value : Tape e → Cell
  stable : ∀ u v, (∀ k, k ≠ dst → cell u k = cell v k) → value u = value v

def fiber (r : Rule e) : Finset (Tape e) :=
  univ.filter fun w => cell w r.dst = r.value w

theorem fiber_size (r : Rule e) :
    (fiber r).card * Fintype.card Cell ≤ Fintype.card (Tape e) := by
  let enc : (↥(fiber r) × Cell) → Tape e :=
    fun p => write p.1.val r.dst p.2
  have inj : Function.Injective enc := by
    rintro ⟨⟨u,hu⟩,a⟩ ⟨⟨v,hv⟩,b⟩ h
    change write u r.dst a = write v r.dst b at h
    have off (k : Paired.Key e) (ne : k ≠ r.dst) : cell u k = cell v k :=
      (away u r.dst k a ne).symm.trans
        ((congrArg (fun w => cell w k) h).trans (away v r.dst k b ne))
    have same : u = v := by
      apply tape_ext
      intro k
      by_cases atKey : k = r.dst
      · subst k
        exact (mem_filter.mp hu).2.trans
          ((r.stable u v off).trans (mem_filter.mp hv).2.symm)
      · exact off k atKey
    have val : a = b := (here u r.dst a).symm.trans
      ((congrArg (fun w => cell w r.dst) h).trans (here v r.dst b))
    exact Prod.ext (Subtype.ext same) val
  have size := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_coe] at size
  exact size

def pairRule (e : Nat) (x : D) : Rule e where
  dst := Paired.link e x
  value w := cell w (Paired.root e x znonce)
  stable _ _ off := off (Paired.root e x znonce) (by
    intro h
    apply Paired.separate e x
    rw [← h]
    exact Paired.in_roots e x znonce)

def zeroKey (e : Nat) (b : Bool) : Paired.Key e :=
  if b then Paired.root e zd znonce else Paired.link e zd

def rowRule (e : Nat) (a : Four) (b : Bool) : Rule e where
  dst := zeroKey e b
  value _ := feed (rows a)
  stable _ _ _ := rfl

/-- Equality is tested on the 512-bit reply before feed-forward.
Equal 256-bit hash replies are allowed. -/
theorem pair_iff (w : Tape e) (x : D) :
    w ∈ fiber (pairRule e x) ↔
      raw w (Paired.link e x) = raw w (Paired.root e x znonce) := by
  constructor
  · intro h
    exact congrArg feed (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,feed_inj h⟩

theorem row_iff (w : Tape e) (a : Four) (b : Bool) :
    w ∈ fiber (rowRule e a b) ↔ raw w (zeroKey e b) = rows a := by
  constructor
  · intro h
    exact (congrArg feed (mem_filter.mp h).2).trans (feed_twice (rows a))
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(feed_twice _).symm.trans (congrArg feed h)⟩

end Fiber

abbrev FaultId := D ⊕ (Four × Bool)

def rule (e : Nat) : FaultId → Rule e
  | .inl x => pairRule e x
  | .inr p => rowRule e p.1 p.2

def excluded (e : Nat) := univ.biUnion fun i : FaultId => fiber (rule e i)
def allowed (e : Nat) := (univ : Finset (Tape e)) \ excluded e

/-- Uniform on this finite set is the restricted construction game.
The first table is the digest table. The second stores auxiliary halves. -/
theorem allowed_iff {e : Nat} (w : Tape e) :
    w ∈ allowed e ↔
      (∀ x, raw w (Paired.link e x) ≠ raw w (Paired.root e x znonce)) ∧
      (∀ a b, raw w (zeroKey e b) ≠ rows a) := by
  constructor
  · intro h
    have no := (mem_sdiff.mp h).2
    constructor
    · intro x eq
      exact no (mem_biUnion.mpr ⟨Sum.inl x,mem_univ _,(pair_iff w x).mpr eq⟩)
    · intro a b eq
      exact no (mem_biUnion.mpr ⟨Sum.inr (a,b),mem_univ _,(row_iff w a b).mpr eq⟩)
  · rintro ⟨pairs,weak⟩
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨i,_,bad⟩ := mem_biUnion.mp h
    cases i with
    | inl x => exact pairs x ((pair_iff w x).mp bad)
    | inr p => exact weak p.1 p.2 ((row_iff w p.1 p.2).mp bad)

private theorem cell_generic (n : Nat) :
    Fintype.card ((Fin 8 → Fin n) × (Fin 8 → Fin n)) = n^8 * n^8 := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

theorem cell_size : Fintype.card Cell = 2^256 * 2^256 := by
  rw [cell_generic]
  decide +kernel

private theorem index_generic (n : Nat) :
    Fintype.card ((Fin 8 → Fin n) ⊕ ((Fin 4 → Fin n) × Bool)) = n^8 + n^4 * 2 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem index_size : Fintype.card FaultId = 2^256 + 2^128 * 2 := by
  rw [index_generic]
  decide +kernel

/-- This union is over all possible work inputs, independently of the
number of adaptive visits and the number of programs in the receipt. -/
theorem excluded_exact_scale (e : Nat) :
    (excluded e).card * (2^256 * 2^256) ≤
      (2^256 + 2^128 * 2) * Fintype.card (Tape e) := by
  rw [← cell_size,← index_size]
  unfold excluded
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  apply (sum_le_sum (fun i _ => fiber_size (rule e i))).trans
  rw [sum_const,smul_eq_mul,card_univ]

theorem excluded_units (e : Nat) :
    (excluded e).card * 2^256 ≤ 2 * Fintype.card (Tape e) := by
  have small : (2:Nat)^256 + 2^128 * 2 ≤ 2 * 2^256 := by decide +kernel
  have h := (excluded_exact_scale e).trans
    (Nat.mul_le_mul_right (Fintype.card (Tape e)) small)
  rw [← Nat.mul_assoc,Nat.mul_right_comm 2] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

theorem partition_size (e : Nat) :
    (allowed e).card + (excluded e).card = Fintype.card (Tape e) := by
  rw [allowed,card_sdiff_of_subset (subset_univ _),card_univ]
  exact Nat.sub_add_cancel (card_le_univ _)

theorem tape_pos (e : Nat) : 0 < Fintype.card (Tape e) := by
  let _ : Nonempty (Tape e) := ⟨(fun _ => zd,fun _ => zd)⟩
  exact Fintype.card_pos

theorem allowed_pos (e : Nat) : 0 < (allowed e).card := by
  have h := excluded_units e
  have size := partition_size e
  have pos := tape_pos e
  have lo := (Nat.mul_le_mul_left (excluded e).card
    (show 3 ≤ (2:Nat)^256 by decide)).trans h
  omega

section Port
variable {e : Nat} {J K : Type}

/-- There are no hidden reads of other coordinates of the table. -/
def Agrees (f g : Table e) : Prop :=
  (∀ x n, f (Paired.root e x n) = g (Paired.root e x n)) ∧
  (∀ x, f (Paired.link e x) = g (Paired.link e x))

theorem stream_congr {f g : Table e} (same : Agrees f g) (r : Request) :
    stream (Paired.tableHash f) r.1 r.2 = stream (Paired.tableHash g) r.1 r.2 := by
  funext i
  induction i with
  | zero =>
    rw [(Paired.lookup_prefix f r.1 r.2).1,(Paired.lookup_prefix g r.1 r.2).1,
      same.1]
  | succ i ih =>
    have a := HashComparison.chain_link f r i
    have b := HashComparison.chain_link g r i
    dsimp only at a b
    rw [← a,← b,ih,same.2]

theorem port_congr (s : Concrete.Scenario J K) {f g : Table e} (same : Agrees f g) :
    tablePlay e s f = tablePlay e s g := by
  have h : WorkView.atHash s.req (Concrete.mode s) (Paired.tableHash f) =
      WorkView.atHash s.req (Concrete.mode s) (Paired.tableHash g) := by
    funext j k
    rw [WorkView.atHash,WorkView.atHash,stream_congr same (s.req j)]
  rw [tablePlay,tablePlay,h]

theorem port_fixed (s : Concrete.Scenario J K) (e : Nat) :
    tablePlay e s (pin e Statement.hash) = Concrete.fixed s := by
  have h : WorkView.atHash s.req (Concrete.mode s) (Paired.tableHash (pin e Statement.hash)) =
      WorkView.atHash s.req (Concrete.mode s) Statement.hash := by
    funext j k
    rw [WorkView.atHash,WorkView.atHash,pinned]
  rw [tablePlay,h,Concrete.fixed]

theorem port_tree (s : Concrete.Scenario J K) (f : Table e) :
    let t := HashComparison.callerTree e s s.fuel []
    HashComparison.resultOf f t = tablePlay e s f ∧
    (HashComparison.requests f t).length ≤ 6 * s.fuel :=
  ⟨HashComparison.caller_result f s s.fuel [],HashComparison.caller_size f s s.fuel []⟩

/-- Inspect the final receipt of either experiment. The reader and
release stay fixed. A missing carrier on an index hit remains chargeable. -/
theorem final_cases {v : Release} {key : Boundary.Hash} {bits : Nat}
    (p : Profile v key bits) (fallback : Adapter.Reader)
    (s : Concrete.Scenario J K) (h : WorkView.Seen J)
    (bad : Concrete.decision s v key h) :
    let x := s.finish h
    let t := trial v x
    Adapter.discrepancy v key bits fallback x (s.executes h) ∨
    (accepted v t ∧ (boundaryFault v t ∨
      Missing (checks v t) t.projected t.root ∨
      (BaseChecked (checks v t) v.app t.claim ∧ ¬ v.valid t.claim ∧
        (layers t.projected 10 t.root).length ≤ 10 ∧
        (NativeChain.components (layers t.projected 10 t.root)).length ≤ 4095 ∧
        ∃ a n, Complete (checks v t) v.image t.projected t.root a n))) := by
  intro x t
  by_cases disc : Adapter.discrepancy v key bits fallback x (s.executes h)
  · exact .inl disc
  have ok : accepted v t := (selected fallback p x).mpr
    ⟨bad.1,Classical.byContradiction fun no => disc ⟨bad.1,Or.inl no⟩⟩
  refine .inr ⟨ok,?_⟩
  by_cases b : boundaryFault v t
  · exact .inl b
  by_cases m : Missing (checks v t) t.projected t.root
  · exact .inr (.inl m)
  obtain ⟨_,_,base,a,n,complete⟩ := NativeReceiptBudget.recover v t ok b m
  obtain ⟨st,acc,binding,account⟩ := complete
  have count := account.count
  have limit := account.componentLimit
  rw [count] at limit
  exact .inr (.inr ⟨base,fun good => disc ⟨bad.1,Or.inr ⟨good,bad.2⟩⟩,
    account.programLimit,limit,a,n,st,acc,binding,account⟩)

end Port

/-- A counting lemma for restricting a uniform tape of size m to g
allowed elements. No assumption about the tested event occurs in the
cost of the restriction. -/
theorem restrict_bound {x y z t n m g b fee scale k : Nat}
    (pos : 0 < m) (sq : t * t = m) (part : g + b = m)
    (small : b * scale ≤ k * m) (cap : x ≤ n) (sub : z ≤ y * t)
    (comp : x * scale * g ≤ z * t * scale + fee * n * g) :
    x * scale ≤ y * scale + (fee + k) * n := by
  have a : z * t * scale ≤ y * scale * m := by
    refine (Nat.mul_le_mul_right scale (Nat.mul_le_mul_right t sub)).trans_eq ?_
    rw [Nat.mul_assoc y t t,sq,Nat.mul_right_comm]
  have c : fee * n * g ≤ fee * n * m :=
    Nat.mul_le_mul_left _ (by omega)
  have d : x * scale * b ≤ n * (k * m) := by
    rw [Nat.mul_assoc,Nat.mul_comm scale]
    exact Nat.mul_le_mul cap small
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    x * scale * m = x * scale * g + x * scale * b := by rw [← Nat.mul_add,part]
    _ ≤ y * scale * m + fee * n * m + n * (k * m) :=
      Nat.add_le_add (comp.trans (Nat.add_le_add a c)) d
    _ = (y * scale + (fee + k) * n) * m := by ring

section Tests
variable {C A : Type} (coins : Finset C) (e : Nat)
  (X Y : Concrete.DecisionTransfer.Row coins e → Option A)

/-- Counts in the restricted law. The denominator is the ORIGINAL coin
count times the number of allowed tapes. This filter only implements
the primitive sampling law. It never conditions on receipt success. -/
def restricted (s : Finset (Option A)) :=
  (((univ.filter fun r : Concrete.DecisionTransfer.Row coins e => Y r ∈ s) ×ˢ
    (univ : Finset (Table e))).filter fun w => (w.1.2,w.2) ∈ allowed e).card

theorem restricted_le (s : Finset (Option A)) :
    restricted coins e Y s ≤ Concrete.PublicTest.mass Y s * Fintype.card (Table e) := by
  unfold restricted
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_univ,Concrete.PublicTest.mass]

/-- One directed public output test against the restricted cipher law.
X ignores its dummy table at the fixed endpoint. Clearing denominators
keeps all discrete multiplicities, even for an empty finite ensemble. -/
def Against (fee : Nat) (s : Finset (Option A)) : Prop :=
  Concrete.PublicTest.mass X s * 2^256 * (allowed e).card ≤
    restricted coins e Y s * Fintype.card (Table e) * 2^256 +
      fee * (coins.card * Fintype.card (Table e)) * (allowed e).card

theorem to_uniform (fee : Nat) (s : Finset (Option A))
    (bridge : Against coins e X Y fee s) :
    Concrete.PublicTest.mass X s * 2^256 ≤
      Concrete.PublicTest.mass Y s * 2^256 +
        (fee + 2) * (coins.card * Fintype.card (Table e)) := by
  have cap : Concrete.PublicTest.mass X s ≤ coins.card * Fintype.card (Table e) := by
    unfold Concrete.PublicTest.mass
    exact (card_le_univ _).trans_eq (HashComparison.population coins e)
  have sq : Fintype.card (Table e) * Fintype.card (Table e) = Fintype.card (Tape e) := by
    change _ = Fintype.card (Table e × Table e)
    rw [Fintype.card_prod]
  exact restrict_bound (tape_pos e) sq (partition_size e) (excluded_units e)
    cap (restricted_le coins e Y s) bridge

/-- The single maximizing event is chosen from PUBLIC frequencies
against the uniform table. Neither execution nor validity enters it. -/
theorem one_test (fee : Nat)
    (bridge : Against coins e X Y fee (Concrete.PublicTest.excessBins X Y)) :
    shortfall X Y * 2^256 ≤ (fee + 2) * (coins.card * Fintype.card (Table e)) := by
  have h := to_uniform coins e X Y fee _ bridge
  rw [Concrete.PublicTest.attained,Nat.add_mul] at h
  exact Nat.le_of_add_le_add_left h

/-- A sufficient assumption independent of the choice of decision test.
The test sees only a final public ticket, never the oracle or its trace. -/
def PublicBridge (fee : Nat) : Prop :=
  ∀ s : Finset (Option A), none ∉ s → Against coins e X Y fee s

theorem public_transfer (fee : Nat) (h : PublicBridge coins e X Y fee) :
    shortfall X Y * 2^256 ≤ (fee + 2) * (coins.card * Fintype.card (Table e)) :=
  one_test coins e X Y fee (h _ (Concrete.PublicTest.rejects X Y))

end Tests

section Receipt
variable {C J K L : Type} (coins : Finset C) (e : Nat)
  (v : Release) (key : Boundary.Hash) (game : C → Concrete.Scenario J K)
  (tag : C → L) (policy : L → NativeChain.Digest → Prop)

def fixedTicket := ticket (classOf coins e tag) (left coins e v key game)
def oracleTicket := ticket (classOf coins e tag) (right coins e v key game)

/-- The labels are fixed by the external input. In particular the
fixed endpoint has no access to the table used for normalization. -/
theorem fixed_ticket (w : Concrete.DecisionTransfer.Row coins e) :
    fixedTicket coins e v key game tag w =
      (model v key (game w.1.val)
        (tablePlay e (game w.1.val) (pin e Statement.hash))).result.map
          (fun r => (tag w.1.val,r)) := by
  rw [port_fixed]
  rfl

theorem oracle_ticket (w : Concrete.DecisionTransfer.Row coins e) :
    oracleTicket coins e v key game tag w =
      (model v key (game w.1.val)
        (HashComparison.resultOf w.2 (HashComparison.callerTree e (game w.1.val)
          (game w.1.val).fuel []))).result.map (fun r => (tag w.1.val,r)) := by
  rw [HashComparison.caller_result]
  rfl

/-- Check execution independently for all claims in the supplied class.
These implications suffice to eliminate the erosion charge altogether. -/
theorem no_erosion
    (actual : ∀ w : Concrete.DecisionTransfer.Row coins e, supports (classOf coins e tag) policy
      (left coins e v key game) w)
    (ideal : ∀ w : Concrete.DecisionTransfer.Row coins e, reflects (classOf coins e tag) policy
      (right coins e v key game) w) :
    executionLoss coins e v key game tag policy = 0 := by
  let label := classOf coins e tag
  let X := left coins e v key game
  let Y := right coins e v key game
  have hx : Concrete.DecisionTransfer.keep (ticket label X) (supports label policy X) = ticket label X := by
    funext w
    exact ite_eq_left (actual w)
  have hy : Concrete.DecisionTransfer.keep (ticket label Y) (reflects label policy Y) = ticket label Y := by
    funext w
    exact ite_eq_left (ideal w)
  change erosion (ticket label X) (ticket label Y)
    (supports label policy X) (reflects label policy Y) = 0
  unfold erosion
  rw [hx,hy]
  simp

/-- External input for the deployed computation. The one public test
has no access to semantic truth. It can be inefficient. -/
def FixedInput (fee : Nat) : Prop :=
  let X := fixedTicket coins e v key game tag
  let Y := oracleTicket coins e v key game tag
  Against coins e X Y fee (Concrete.PublicTest.excessBins X Y)

theorem from_public (fee : Nat)
    (bridge : PublicBridge coins e (fixedTicket coins e v key game tag)
      (oracleTicket coins e v key game tag) fee) :
    FixedInput coins e v key game tag fee :=
  bridge _ (Concrete.PublicTest.rejects _ _)

theorem comparison {fee sem : Nat}
    (fixed : FixedInput coins e v key game tag fee)
    (semantics : executionLoss coins e v key game tag policy * 2^256 ≤
      sem * (coins.card * Fintype.card (Table e))) :
    Comparison coins e v key game tag policy (fee + 2) sem :=
  ⟨one_test coins e (fixedTicket coins e v key game tag)
    (oracleTicket coins e v key game tag) fee fixed,semantics⟩

variable {bits : Nat}

/-- Independent positive result in the restricted permutation game.
No fixed-code comparison, classifier, or public comparison is used.
Both halves of the auxiliary tape are sampled once for the entire play. -/
def weakWrong :=
  (((univ.filter fun w : Concrete.DecisionTransfer.Row coins e =>
      Concrete.decision (game w.1.val) v key
        (tablePlay e (game w.1.val) w.2)) ×ˢ
    (univ : Finset (Table e))).filter fun w => (w.1.2,w.2) ∈ allowed e).card

theorem weak_units [Fintype J]
    {width lookups components programs a r d : Nat} {fallback : Adapter.Reader}
    (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Concrete.Paid (game c) v key bits fallback
      width lookups components programs a r d) :
    weakWrong coins e v key game * 2^209 * (2^256 - 2) ≤
      Concrete.price width lookups components programs a r d *
        (coins.card * (allowed e).card) * 2^256 := by
  let cost := Concrete.price width lookups components programs a r d
  let T := Fintype.card (Table e)
  let M := Fintype.card (Tape e)
  let n := ∑ c ∈ coins, Concrete.idealCount (game c) v key e
  have sub : weakWrong coins e v key game ≤ n * T := by
    unfold weakWrong
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_product,card_univ]
    exact congrArg (fun k => k * T) (HashComparison.marginal coins e (fun c f =>
      Concrete.decision (game c) v key (tablePlay e (game c) f)))
  have uniform : n * 2^209 ≤ cost * (coins.card * T) := by
    unfold n
    rw [sum_mul]
    refine (sum_le_sum fun c hc => Concrete.ideal_units (game c) v key p e (paid c hc)).trans_eq ?_
    rw [sum_const,smul_eq_mul,Nat.mul_left_comm]
  have sq : T * T = M := by
    change Fintype.card (Table e) * Fintype.card (Table e) = Fintype.card (Table e × Table e)
    rw [Fintype.card_prod]
  have amount : weakWrong coins e v key game * 2^209 ≤ cost * coins.card * M := by
    refine (Nat.mul_le_mul_right _ sub).trans ?_
    rw [Nat.mul_right_comm n]
    refine (Nat.mul_le_mul_right T uniform).trans_eq ?_
    rw [← Nat.mul_assoc cost coins.card T,Nat.mul_assoc (cost * coins.card),sq]
  have ratio : M * (2^256 - 2) ≤ (allowed e).card * 2^256 := by
    have h := excluded_units e
    have sizes : (allowed e).card * 2^256 + (excluded e).card * 2^256 =
        Fintype.card (Tape e) * 2^256 := by rw [← Nat.add_mul,partition_size]
    unfold M
    rw [Nat.mul_sub,Nat.mul_comm _ 2]
    omega
  refine (Nat.mul_le_mul_right _ amount).trans ?_
  rw [Nat.mul_assoc (cost * coins.card)]
  refine (Nat.mul_le_mul_left _ ratio).trans_eq ?_
  change _ = cost * (coins.card * (allowed e).card) * 2^256
  ac_rfl

theorem advantage {fee sem delta : Nat} (p : Profile v key bits)
    (fixed : FixedInput coins e v key game tag fee)
    (semantics : executionLoss coins e v key game tag policy * 2^256 ≤
      sem * (coins.card * Fintype.card (Table e)))
    (budget : fee + 2 + sem ≤ delta) :
    Concrete.excess v key coins game e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)) := by
  have h := comparison coins e v key game tag policy fixed semantics
  have le := Nat.mul_le_mul_right (2^256) (excess_le coins e v key game tag policy p)
  rw [Nat.add_mul] at le
  refine (le.trans (Nat.add_le_add h.publicBound h.executionBound)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ budget

/-- The cost is charged once on the original coin space. All the existing
history, overlap, local, outside and adapter obligations are unchanged. -/
theorem fixed_units [Fintype J]
    {width lookups components programs a r d fee sem delta : Nat} {fallback : Adapter.Reader}
    (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Concrete.Paid (game c) v key bits fallback
      width lookups components programs a r d)
    (fixed : FixedInput coins e v key game tag fee)
    (semantics : executionLoss coins e v key game tag policy * 2^256 ≤
      sem * (coins.card * Fintype.card (Table e)))
    (budget : fee + 2 + sem ≤ delta) :
    (Concrete.fixedLoss v key coins game).card * 2^209 ≤
      (Concrete.price width lookups components programs a r d + Concrete.units delta) *
        coins.card :=
  Concrete.blake_units v key coins game e p paid
    (advantage coins e v key game tag policy p fixed semantics budget)

/-- Final dispatch to the unchanged implementation theorem. -/
theorem receipt [Fintype J]
    {width lookups components programs a r d fee sem delta m : Nat} {fallback : Adapter.Reader}
    (live : coins.Nonempty) (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Concrete.Paid (game c) v key bits fallback
      width lookups components programs a r d)
    (fixed : FixedInput coins e v key game tag fee)
    (semantics : executionLoss coins e v key game tag policy * 2^256 ≤
      sem * (coins.card * Fintype.card (Table e)))
    (budget : fee + 2 + sem ≤ delta)
    (logbook : C → WorkView.Seen J) (impl : C → Outcome)
    (correspondence : (Concrete.mismatches v key coins game logbook impl).card *
      2^209 ≤ m * coins.card)
    (room : Concrete.price width lookups components programs a r d +
      Concrete.units delta + m ≤ target) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  Concrete.concrete_140 v key coins game e logbook impl live p paid
    (advantage coins e v key game tag policy p fixed semantics budget) correspondence room

end Receipt

private theorem member {A : Type} {s : Finset A} {p : A → Prop}
    {dec : DecidablePred p} {a : A} :
    a ∈ @Finset.filter A p dec s ↔ a ∈ s ∧ p a := by
  let _ : DecidablePred p := dec
  exact mem_filter

section Classifier
variable {C J K L : Type} (coins : Finset C) (e : Nat)
  (v : Release) (key : Boundary.Hash) (game : C → Concrete.Scenario J K)
  (tag : C → L) (accepts : L → NativeChain.Digest → Bool)

abbrev Ticket (L : Type) := Option (L × NativeChain.Digest × NativeChain.Digest)

/-- Alternative to the maximizing test. The finite support is for
counting only. Evaluation of the predicate never enumerates it. -/
def flag : Ticket L → Prop
  | none => False
  | some (l,_,d) => accepts l d = false

def flagged :=
  ((univ.image (fixedTicket coins e v key game tag)) ∪
    (univ.image (oracleTicket coins e v key game tag))).filter (flag accepts)

theorem flagged_none : none ∉ flagged coins e v key game tag accepts :=
  fun h => (mem_filter.mp h).2

theorem flag_model (l : L) (s : Concrete.Scenario J K) (h : WorkView.Seen J) :
    flag accepts ((model v key s h).result.map (fun r => (l,r))) ↔
      hit v key (s.finish h) ∧ accepts l (trial v (s.finish h)).claim = false := by
  by_cases yes : hit v key (s.finish h) <;> simp [model,outcome,yes,flag]

/-- The two semantic implications are on all claims, independently
of the receipt result. The classifier may be specified before play. -/
theorem classifier_advantage {fee : Nat}
    (actual : ∀ (c : ↥coins) d, accepts (tag c.val) d = true →
      (game c.val).executes (Concrete.fixed (game c.val)) d)
    (ideal : ∀ (w : Concrete.DecisionTransfer.Row coins e) d,
      (game w.1.val).executes (tablePlay e (game w.1.val) w.2) d →
        accepts (tag w.1.val) d = true)
    (test : Against coins e (fixedTicket coins e v key game tag)
      (oracleTicket coins e v key game tag) fee (flagged coins e v key game tag accepts)) :
    Concrete.excess v key coins game e * 2^256 ≤
      (fee + 2) * (coins.card * Fintype.card (Table e)) := by
  let X := fixedTicket coins e v key game tag
  let Y := oracleTicket coins e v key game tag
  let S := flagged coins e v key game tag accepts
  have l : (Concrete.fixedLoss v key coins game).card * Fintype.card (Table e) ≤
      Concrete.PublicTest.mass X S := by
    refine (HashComparison.dummy coins e
      (fun c => Concrete.decision (game c) v key (Concrete.fixed (game c)))).symm.le.trans ?_
    apply card_le_card
    intro w hw
    obtain ⟨ok,no⟩ := (mem_filter.mp hw).2
    rw [member]
    refine ⟨mem_univ _,mem_filter.mpr
      ⟨mem_union.mpr (.inl (mem_image.mpr ⟨w,mem_univ _,rfl⟩)),?_⟩⟩
    apply (flag_model v key accepts (tag w.1.val) (game w.1.val) (Concrete.fixed (game w.1.val))).mpr
    refine ⟨ok,?_⟩
    cases check : accepts (tag w.1.val)
        (trial v ((game w.1.val).finish (Concrete.fixed (game w.1.val)))).claim with
    | false => rfl
    | true => exact (no (actual w.1 _ check)).elim
  have r : Concrete.PublicTest.mass Y S ≤ ∑ c ∈ coins, Concrete.idealCount (game c) v key e := by
    refine le_trans ?_ (le_of_eq (HashComparison.marginal coins e (fun c f =>
      Concrete.decision (game c) v key (tablePlay e (game c) f))))
    apply card_le_card
    intro w hw
    rw [member] at hw
    have h := (flag_model v key accepts (tag w.1.val) (game w.1.val)
      (tablePlay e (game w.1.val) w.2)).mp (mem_filter.mp hw.2).2
    refine mem_filter.mpr ⟨mem_univ _,h.1,?_⟩
    intro ran
    have clash : false = true := h.2.symm.trans (ideal w _ ran)
    contradiction
  have via := to_uniform coins e X Y fee S test
  have h := (Nat.mul_le_mul_right (2^256) l).trans
    (via.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (2^256) r) _))
  unfold Concrete.excess
  rw [Nat.sub_mul]
  omega

end Classifier

#print axioms key40_eq
#print axioms key_alias
#print axioms key32_eq
#print axioms zero_messages
#print axioms constant40
#print axioms constant32
#print axioms initial_rows
#print axioms feed_twice
#print axioms feed_inj
#print axioms counter_separation
#print axioms strong_input
#print axioms output
#print axioms tape_ext
#print axioms here
#print axioms away
#print axioms fiber_size
#print axioms pair_iff
#print axioms row_iff
#print axioms allowed_iff
#print axioms cell_size
#print axioms index_size
#print axioms excluded_exact_scale
#print axioms excluded_units
#print axioms partition_size
#print axioms tape_pos
#print axioms allowed_pos
#print axioms stream_congr
#print axioms port_congr
#print axioms port_fixed
#print axioms port_tree
#print axioms final_cases
#print axioms restrict_bound
#print axioms restricted_le
#print axioms to_uniform
#print axioms one_test
#print axioms public_transfer
#print axioms fixed_ticket
#print axioms oracle_ticket
#print axioms no_erosion
#print axioms from_public
#print axioms comparison
#print axioms weak_units
#print axioms advantage
#print axioms fixed_units
#print axioms receipt
#print axioms flagged_none
#print axioms flag_model
#print axioms classifier_advantage
end Ledger.NativeAdaptiveOracle.Blocks.ReceiptPort
end
