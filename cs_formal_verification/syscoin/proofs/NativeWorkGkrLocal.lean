import NativeGateAccepted
import NativeTowerField
import NativeCircuit
import NativeTableAudit

/-!
FF09, a754664. Local sumcheck loss on the Unified verifier path.
See verifier_generator/src/gkr/mod.rs, verify_sumcheck_rounds and
verify_final_step_check. The expanded coefficient buffer (including a
possible inferred tail) is fixed before the draw. The next claim is
unweighted and the next weight replaces the previous one.

The reference tables and their weights must be the ones appropriate to
the layer, fixed before the challenge. The transport at the end is for
the ideal table experiment only. Nothing here gives a fixed hash a
uniform distribution or conditions the draw on a successful return.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
noncomputable section

namespace RetainedEpilogue.Unified.Gkr.Local
open NC4.Sidecar (Word Words Event Walk Plan stream)
open NC4.Sidecar.Setup (Cache)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (decode model_mul norm interp cast_limb pair_add pair_sub)
open NativeSampler (cubic cubic_eval cubic_degree Discrepancy limit words)
open NativeSampler.Memory (Lane)
open NativeSampler.Layer (ProductTerm relation relation_degree Along weighted factor honest_cubic)
open Polynomial Finset
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

/- Decoding is total, including for a noncanonical input. Only the
forward direction of the verifier's raw equality is needed. -/
private theorem triple_add (a b c d e f : K) :
    Native.triple (a+d) (b+e) (c+f) = Native.triple a b c + Native.triple d e f := by
  simp only [Native.triple_eq,map_add]
  ring

private theorem triple_sub (a b c d e f : K) :
    Native.triple (a-d) (b-e) (c-f) = Native.triple a b c - Native.triple d e f := by
  simp only [Native.triple_eq,map_sub]
  ring

private theorem model_add (x y : Elem) : decode (Ext.add x y) = decode x + decode y := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.add
  rw [Ext.packed_raw]
  simp only [norm,interp,Ext.limb_val,cast_limb,Nat.cast_add,add_mul,pair_add,triple_add]

private theorem cast_diff (a b : Nat) : ((a + prime - b % prime : Nat) : F) = (a : F) - b := by
  have hb : b % prime ≤ a + prime :=
    le_trans (Nat.mod_lt b (by decide +kernel : 0 < prime)).le (Nat.le_add_left _ _)
  rw [Nat.cast_sub hb,Nat.cast_add,cast_limb,show (prime : F) = 0 from ZMod.natCast_self _,add_zero]

private theorem model_sub (x y : Elem) : decode (Ext.sub x y) = decode x - decode y := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.sub
  rw [Ext.packed_raw]
  simp only [norm,interp,Ext.limb_val,cast_limb,cast_diff,sub_mul,pair_sub,triple_sub]

private theorem model_zero : decode Ext.zero = 0 := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.zero
  rw [Ext.packed_raw]
  simp [norm,interp,Native.triple_eq,Native.pair_eq]

private theorem model_one : decode Ext.one = 1 := by
  have h : (Ext.R : F) = Native.R := (cast_limb (2^32)).trans (by rfl)
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.one
  rw [Ext.packed_raw]
  simp [norm,interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,cast_limb,h,Native.radix_ne_zero]

private theorem raw_eq {x y : Elem} (e : x.raw = y.raw) : decode x = decode y :=
  congrArg (fun z => Native.point ((List.ofFn z).map BitVec.toNat)) e

private theorem guard_eq {x y : Elem} (ok : Ext.equal x y = true) : decode x = decode y := by
  have e : Ext.toList x = Ext.toList y := beq_iff_eq.mp ok
  exact congrArg (fun xs => Native.point (xs.map BitVec.toNat)) e

/-- Raw digest positions 0 through 5. No work word is skipped here. -/
def firstSix (s : Seed) : Lane := fun i => (s ⟨i.val,by omega⟩).toFin

theorem decode_draw (s : Seed) :
    decode (Ext.get ((List.ofFn s).map reduceRaw) 0) = NativeSampler.Memory.value Native.encoding (firstSix s) := by
  have red (w : Word) : ((reduceRaw w).toNat : F) = (w.toNat : F) := by
    rw [(reduce_raw w).1,cast_limb]
  change Native.triple
    (norm ((reduceRaw (s 0)).toNat,(reduceRaw (s 1)).toNat))
    (norm ((reduceRaw (s 2)).toNat,(reduceRaw (s 3)).toNat))
    (norm ((reduceRaw (s 4)).toNat,(reduceRaw (s 5)).toNat)) = _
  simp only [norm,interp,red]
  rfl

/-- Four consecutive six-word coefficients, constant first. -/
def proposal (ws : Words) : L[X] :=
  cubic (decode (Ext.get ws 0)) (decode (Ext.get ws 1))
    (decode (Ext.get ws 2)) (decode (Ext.get ws 3))

theorem endpoints {q : Request} {ws : Words} (ok : roundOK q ws = true) :
    ((proposal ws).eval 0 + (proposal ws).eval 1) * decode q.weight = decode q.claim := by
  unfold roundOK at ok
  have checked := guard_eq ok
  simp only [model_mul,model_add] at checked
  rw [← checked,proposal,cubic_eval,cubic_eval]
  ring

/-- The same committed buffer feeds both the draw and Horner evaluation. -/
theorem transition (h : Hashes) (seed : Seed) (p : Elem) (ws : Words) :
    let u := step h seed p ws
    let r := NativeSampler.Memory.value Native.encoding (firstSix (h.chain seed ws))
    u.1 = h.chain seed ws ∧ decode u.2.1 = r ∧
      decode u.2.2.claim = (proposal ws).eval r ∧
      decode u.2.2.weight = factor (decode p) r := by
  refine ⟨rfl,decode_draw _,?_,?_⟩
  · let z := Ext.get ((List.ofFn (h.chain seed ws)).map reduceRaw) 0
    change decode (Ext.horner [Ext.get ws 0,Ext.get ws 1,Ext.get ws 2,Ext.get ws 3] z) = _
    simp only [Ext.horner,List.foldr_cons,List.foldr_nil,model_add,model_mul,model_zero,
      zero_mul,add_zero,z,decode_draw,proposal,cubic_eval]
  · simp only [step,equalityFactor,model_add,model_sub,model_mul,model_one,decode_draw,factor]

abbrev Terms := List (ProductTerm L)

/-- Preserve the order of already folded coordinates and all repeated summands. -/
def remainingFn (ts : Terms) (prior xs : List L) := relation ts (prior ++ xs)

private theorem quadratic (ts : Terms) (prior : List L) : Along 2 (remainingFn ts prior) := by
  intro pre post
  simpa only [remainingFn,List.append_assoc] using relation_degree ts (prior ++ pre) post

def correct (ts : Terms) (prior : List L) (coords : List Elem) (q : Request) : Prop :=
  decode q.claim = weighted (coords.map decode) (remainingFn ts prior) * decode q.weight

/-- Data available at the commit, before reading the next digest. -/
structure Frame where
  terms : Terms
  prior : List L
  req : Request
  seed : Seed
  p : Elem
  tail : List Elem
  msg : Words

def Frame.draw (b : Frame) (h : Hashes) := firstSix (h.chain b.seed b.msg)

def Frame.ready (b : Frame) : Prop :=
  b.msg.length = 24 ∧ roundOK b.req b.msg = true ∧
    ¬ correct b.terms b.prior (b.p :: b.tail) b.req

/-- Include a zero reset even if the updated claim is still false. This
costs the one reserved equality-line degree, once for this occurrence. -/
def loss (b : Frame) (x : Lane) : Prop :=
  let r := NativeSampler.Memory.value Native.encoding x
  b.ready ∧
    ((proposal b.msg).eval r =
       weighted (b.tail.map decode) (remainingFn b.terms (b.prior ++ [r])) * factor (decode b.p) r ∨
     factor (decode b.p) r = 0)

theorem step_loss (b : Frame) (h : Hashes) :
    let u := step h b.seed b.p b.msg
    loss b (b.draw h) ↔ b.ready ∧
      (correct b.terms (b.prior ++ [decode u.2.1]) b.tail u.2.2 ∨ decode u.2.2.weight = 0) := by
  obtain ⟨_,r,c,w⟩ := transition h b.seed b.p b.msg
  simp only [correct,r,c,w,loss,Frame.draw]

/-- Only the entry mismatch is assumed. The reference polynomial comes
from the product terms by restriction, tail summation and the equality
line. No nonzero-weight premise is needed, even on the full read branch. -/
theorem discrepancy (b : Frame) (ok : b.ready) :
    decode b.req.weight ≠ 0 ∧
    ∃ d : Discrepancy L, d.proposed = proposal b.msg ∧ d.coordinate = decode b.p ∧
      d.weight = decode b.req.weight ∧
      (d.proposed - d.actual) * NativeSampler.eqLine d.coordinate ≠ 0 ∧
      ((d.proposed - d.actual) * NativeSampler.eqLine d.coordinate).natDegree ≤ 4 ∧
      ∀ x, loss b x ↔ d.zeroAt (NativeSampler.Memory.value Native.encoding x) := by
  obtain ⟨u,du,ends,evals⟩ := honest_cubic (quadratic b.terms b.prior)
    (decode b.p) (b.tail.map decode)
  have different : ((proposal b.msg).eval 0 + (proposal b.msg).eval 1) * decode b.req.weight ≠
      (u.eval 0 + u.eval 1) * decode b.req.weight := by
    rw [endpoints ok.2.1,ends]
    exact ok.2.2
  have nonzero : proposal b.msg - u ≠ 0 := sub_ne_zero.mpr fun e => different (by rw [e])
  have short : (proposal b.msg).natDegree ≤ 3 := cubic_degree _ _ _ _
  refine ⟨fun z => different (by rw [z,mul_zero,mul_zero]),
    ⟨proposal b.msg,u,decode b.req.weight,decode b.p,short,du,different⟩,rfl,rfl,rfl,
    mul_ne_zero nonzero (NativeSampler.eq_ne_zero _),
    le_trans natDegree_mul_le (Nat.add_le_add
      (le_trans (natDegree_sub_le _ _) (max_le short du)) (NativeSampler.eq_degree _)),?_⟩
  intro x
  have shift (r : L) : remainingFn b.terms (b.prior ++ [r]) =
      NativeSampler.Layer.fixHead (remainingFn b.terms b.prior) r := by
    funext ys
    simp only [remainingFn,NativeSampler.Layer.fixHead,List.append_assoc,List.cons_append,
      List.nil_append]
  simp only [loss,ok,true_and,Discrepancy.zeroAt,evals,shift,factor]

attribute [local irreducible] NativeSampler.support limit

/-- One fixed prefix, counting raw words, including distinct encodings
of the same tower element. An inactive or already true prefix costs zero. -/
theorem round_count (b : Frame) :
    (univ.filter (loss b)).card ≤ 729 * 4 := by
  by_cases ok : b.ready
  · obtain ⟨_,d,_,_,_,_,_,eq⟩ := discrepancy b ok
    apply le_trans _ (NativeSampler.small_exceptional Native.encoding (some d))
    apply card_le_card_of_injOn words _ (NativeSampler.words_injective limit).injOn
    intro x hx
    have inside : words x ∈ NativeSampler.support limit := by
      rw [NativeSampler.support]
      exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
    exact mem_filter.mpr ⟨inside,(eq x).mp (mem_filter.mp hx).2⟩
  · have empty : univ.filter (loss b) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ hx => ok hx.1
    rw [empty,card_empty]; exact Nat.zero_le _

#print axioms decode_draw
#print axioms endpoints
#print axioms transition
#print axioms step_loss
#print axioms discrepancy
#print axioms round_count


/- Reconstruct the ordered occurrences from the *expanded* event stream.
The recursion drops exactly one 24-word buffer at a time, including on
the compact 18+6 path. An occurrence is a position, not a message value. -/
abbrev Sample := Frame × Lane

def scan (h : Hashes) (ts : Terms) :
    List Elem → Seed → Request → List L → Words → List Sample
  | [],_,_,_,_ => []
  | p::ps,d,q,z,xs =>
    let ws := xs.take 24
    let b : Frame := ⟨ts,z,q,d,p,ps,ws⟩
    let u := step h d p ws
    (b,b.draw h) :: scan h ts ps u.1 u.2.2 (z ++ [decode u.2.1]) (xs.drop 24)

theorem scan_length (h : Hashes) (ts : Terms) (ps : List Elem) (d : Seed)
    (q : Request) (z : List L) (xs : Words) :
    (scan h ts ps d q z xs).length = ps.length := by
  induction ps generalizing d q z xs with
  | nil => rfl
  | cons p ps ih => rw [scan,List.length_cons,ih,List.length_cons]

variable {t : Cache} {h : Hashes} {es : List Event} {m : EndRounds}

/-- A wrong weighted claim that becomes true during a successful walk
has a counted round. The base case is the true final-step equation.
Neither a post hoc choice of the message nor a random-oracle assertion
is used in this deterministic implication. -/
theorem walk_loss (ts : Terms) (z : List L) {ps : List Elem} {d : Seed} {q : Request}
    (walk : Walk t (rounds h ps d q Plan.done) es m)
    (wrong : ¬ correct ts z ps q)
    (done : decode m.req.claim = relation ts (z ++ m.point.map decode) * decode m.req.weight) :
    ∃ a ∈ scan h ts ps d q z (stream true es), loss a.1 a.2 := by
  induction ps generalizing z d q es m with
  | nil =>
    rw [rounds] at walk
    cases walk
    exact (wrong done).elim
  | cons p ps ih =>
    rw [rounds] at walk
    obtain ⟨front,_,ws,rfl,raw,len,_,next⟩ := coeff_width walk
    obtain ⟨ok,after⟩ := splitGuard next
    obtain ⟨last,part,_,rfl,more,finish⟩ := Generated.isolate _ _ _ _ after
    cases finish
    rw [List.append_nil,stream_cat,raw,scan,List.take_left' len,List.drop_left' len]
    let b : Frame := ⟨ts,z,q,d,p,ps,ws⟩
    let u := step h d p ws
    by_cases agrees : correct ts (z ++ [decode u.2.1]) ps u.2.2
    · exact ⟨(b,b.draw h),List.mem_cons_self,
        (step_loss b h).mpr ⟨⟨len,ok,wrong⟩,.inl agrees⟩⟩
    · have finalEq : decode last.req.claim =
          relation ts ((z ++ [decode u.2.1]) ++ last.point.map decode) * decode last.req.weight := by
        rw [List.append_assoc]
        exact done
      obtain ⟨a,mem,bad⟩ := ih _ more agrees finalEq
      exact ⟨a,List.mem_cons_of_mem _ mem,bad⟩

/-- The equation checked on the generated single-lane main accumulator.
This identifies the terminal field value without equating it to the
true polynomial on the underlying columns. -/
theorem main_endpoint {ctx : Generated.Context} {c : Config} {s post : Layer} {xs ys : Words}
    (gate : Generated.Checked t h ctx c s es m xs ys post) :
    decode m.req.claim = decode (Generated.accumulator ctx c.idx s.base xs) * decode m.req.weight := by
  rw [← model_mul]
  exact (raw_eq gate.equation).symm

def lost : Option Sample → Prop
  | none => False
  | some a => loss a.1 a.2

/-- The reference relation is a list of products of interpolated
tables. If there was no loss, a wrong entry forces a discrepancy in
the actual at-point opening. Placement and the cached extra words
remain those of the generated check. -/
theorem main_loss {ctx : Generated.Context} {c : Config} {s post : Layer} {xs ys : Words}
    (gate : Generated.Checked t h ctx c s es m xs ys post)
    (ts : Terms) (wrong : ¬ correct ts [] s.point (select c s).request)
    (opened : decode (Generated.accumulator ctx c.idx s.base xs) =
      relation ts (m.point.map decode)) :
    ∃ i : Fin 24, lost (scan h ts s.point s.seed (select c s).request [] (stream true es))[i.val]? := by
  have eq := main_endpoint gate
  rw [opened] at eq
  obtain ⟨a,mem,bad⟩ := walk_loss ts [] gate.transcript wrong eq
  obtain ⟨i,atPos⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp atPos).choose
  rw [scan_length,gate.inputPoint] at bound
  refine ⟨⟨i,bound⟩,?_⟩
  dsimp only
  rw [atPos]
  exact bad

#print axioms scan_length
#print axioms walk_loss
#print axioms main_endpoint
#print axioms main_loss


/- The retained entry uses exactly this GKR output, including the batch
after the nonce, for the initial WHIR round and the later point checks. -/
open Whir Whir.Complete in
theorem whir_input {A B : Type} {v : Callbacks A B} {hdr : Words}
    {j : Nat} {s z : State A} (ok : Generated.Verified t v hdr j s z es) :
    ∃ b front w tail o result x groups last,
      Generated.MainResult t Blake.hashes (Generated.derive hdr b)
        (b.nextSeed Blake.hashes hdr) b.evals front o ∧
      o.point.length = 24 ∧ o.claims.length = 126 ∧
      firstClaim o = Ext.dot (powers o.batch 106) (o.claims.take 106) ∧
      Evidence t b.init o w result x groups last ∧
      Walk t (Later.verify Later.unified o.point result) tail () := by
  obtain ⟨b,front,w,tail,o,r,x,gs,last,_,_,_,_,_,_,_,_,read,main,ev,_,later,_⟩ := ok
  obtain ⟨pt,cs⟩ := output_dims read
  exact ⟨b,front,w,tail,o,r,x,gs,last,main,pt,cs,rfl,ev,later⟩

#print axioms whir_input

/- Full-table accounting. An occurrence can be absent. A visible
prefix is fixed before sampling, even on tables eventually rejected.
Resampling may change the entire suffix, including acceptance. -/
open Ledger Ledger.NativeAdaptiveOracle Ledger.QueryOracle Ledger.QueryOracle.History
open Ledger.NativeReceiptBudget Ledger.NativeReceiptBudget.Machine Ledger.FreshTrials
open Ledger.NativeMemoryTrials (space Draw)
attribute [local irreducible] space draws Fintype.card

abbrev Tables (J : Type) := J → Answer space
abbrev View (J : Type) := Tables J → Option Sample
variable {J I : Type}

/-- Exact ideal transport, expressed without an event size hypothesis.
Exchange an independent raw lane with the indicated draw, preserving
the complete pre-draw frame and whether the round was reached. The
permutation may differ by occurrence. It need not preserve later frames.
This is not implied by a nonce-table lookup or by replaying Blake. -/
structure Fresh (view : View J) where
  swap : (Tables J × Lane) ≃ (Tables J × Lane)
  reveal : ∀ f x, view (swap (f,x)).1 = (view f).map fun a => (a.1,x)

def units : Nat := 729 * 4 * 2^17

variable [Fintype J]

theorem table_round (view : View J) (fresh : Fresh view) :
    ((tables J space).filter fun f => lost (view f)).card * 2^209 ≤
      units * (tables J space).card := by
  let e := fun f => lost (view f)
  let pool := (tables J space) ×ˢ (univ : Finset Lane)
  let shifted := pool.filter fun w => e (fresh.swap w).1
  have perm : shifted.card = ((tables J space).filter e).card * 2^192 := by
    rw [← NativeSampler.Memory.lane_size,← card_univ,← card_product,← filter_product_left]
    apply card_equiv fresh.swap
    intro w
    simp only [shifted,pool,tables,mem_filter,mem_product,mem_univ,true_and]
  have single (f : Tables J) :
      (univ.filter fun x : Lane => e (fresh.swap (f,x)).1).card ≤ 729*4 := by
    simp only [e,fresh.reveal]
    cases view f with
    | none =>
      apply le_trans (b := 0) _ (Nat.zero_le _)
      apply Nat.le_of_eq
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ hx => hx)
    | some a => exact round_count a.1
  have small : shifted.card ≤ (tables J space).card * (729*4) := by
    unfold shifted pool
    rw [card_filter,sum_product]
    apply le_trans (b := ∑ _f ∈ tables J space, 729*4)
    · apply sum_le_sum
      intro f _
      rw [← card_filter]
      exact single f
    · rw [sum_const,smul_eq_mul]
  change ((tables J space).filter e).card * (2^192 * 2^17) ≤ _
  rw [← Nat.mul_assoc,← perm,units,Nat.mul_comm _ (tables J space).card,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ small

/-- Union over occurrence indices, with the same denominator even if
the index events overlap. No independence between positions is needed. -/
theorem indexed_count [Fintype I] (view : I → View J) (fresh : ∀ i, Fresh (view i))
    (event : Tables J → Prop) (cover : ∀ f, event f → ∃ i, lost (view i f)) :
    ((tables J space).filter event).card * 2^209 ≤
      Fintype.card I * units * (tables J space).card := by
  let E := fun i => (tables J space).filter fun f => lost (view i f)
  have sub : (tables J space).filter event ⊆ univ.biUnion E := by
    intro f hf
    obtain ⟨live,bad⟩ := mem_filter.mp hf
    obtain ⟨i,hit⟩ := cover f bad
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨live,hit⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum (s := univ) (fun i _ => table_round (view i) (fresh i))).trans
  rw [sum_const,smul_eq_mul,card_univ,Nat.mul_assoc]

#print axioms table_round
#print axioms indexed_count


/- Index the 4×24 main occurrences of each scheduled Unified component
by position. Compression, batching, the other families and WHIR do not
spend these same units. The slot allocation itself is external. -/
abbrev MainIndex (n : Nat) := (Fin n × Fin 4) × Fin 24

variable {n : Nat} {R : Type}

/-- The segment must occur on the same record. Identification of its
component and authenticated reference tables is a task for the caller.
The equality of views is required only for this segment, while freshness
is required on the entire table space, including all stopped prefixes. -/
def MainCase (view : MainIndex n → View J) (f : Tables J)
    (cache : Cache) (events : List Event) : Prop :=
  ∃ (i : Fin n × Fin 4) (g : Hashes), ∃ ctx c s front last xs ys post ts before after,
    stages[i.2.val]? = some c ∧
    events = before ++ (front ++ ((xs ++ ys).map Event.explicit ++ after)) ∧
    Generated.Checked cache g ctx c s front last xs ys post ∧
    ¬ correct ts [] s.point (select c s).request ∧
    decode (Generated.accumulator ctx c.idx s.base xs) = relation ts (last.point.map decode) ∧
    ∀ j : Fin 24, view (i,j) f =
      (scan g ts s.point s.seed (select c s).request [] (stream true front))[j.val]?

omit [Fintype J] in
theorem cover_main {view : MainIndex n → View J} {f : Tables J}
    (hit : MainCase view f t es) : ∃ i, lost (view i f) := by
  obtain ⟨i,_,_,_,_,_,_,_,_,_,ts,_,_,_,_,gate,wrong,opened,matchAt⟩ := hit
  obtain ⟨j,bad⟩ := main_loss gate ts wrong opened
  exact ⟨(i,j),by rw [matchAt]; exact bad⟩

variable (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → NativeAttempts.Action space)
    (finish : Past J (Reply Draw) → Input R) (v : Release)
    (extra : Past J (Reply Draw) → Bool) (view : MainIndex n → View J)

/-- This is a subevent of the existing local fault on the original tables. -/
def piece (f : Tables J) : Prop :=
  Audit.pending ask q test finish v extra f ∧
  MainCase view f v.setup (trial v (Adapter.actual ask q finish f)).record.events

def remainder (f : Tables J) : Prop :=
  Audit.pending ask q test finish v extra f ∧
  ¬ MainCase view f v.setup (trial v (Adapter.actual ask q finish f)).record.events

omit [Fintype J] in
theorem coverage (f : Tables J) (p : Audit.pending ask q test finish v extra f) :
    (piece ask q test finish v extra view f ∧ ∃ i, lost (view i f)) ∨
      remainder ask q test finish v extra view f := by
  by_cases hit : MainCase view f v.setup (trial v (Adapter.actual ask q finish f)).record.events
  · exact .inl ⟨⟨p,hit⟩,cover_main hit⟩
  · exact .inr ⟨p,hit⟩

theorem pending_main (fresh : ∀ i, Fresh (view i)) :
    ((tables J space).filter (piece ask q test finish v extra view)).card * 2^209 ≤
      n * 96 * units * (tables J space).card := by
  have count : Fintype.card (MainIndex n) = n * 96 := by
    simp only [MainIndex,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc]
  rw [← count]
  exact indexed_count view fresh _ fun _ hx => cover_main hx.2

/-- Exactly the remaining subevent must still be paid. The second
summand includes WHIR. It is not a second full layer allowance. -/
theorem compose (fresh : ∀ i, Fresh (view i)) {b : Nat}
    (rest : ((tables J space).filter (remainder ask q test finish v extra view)).card *
      2^209 ≤ b * (tables J space).card) :
    ((tables J space).filter (Audit.pending ask q test finish v extra)).card * 2^209 ≤
      (n * 96 * units + b) * (tables J space).card := by
  have sub : (tables J space).filter (Audit.pending ask q test finish v extra) ⊆
      (tables J space).filter (piece ask q test finish v extra view) ∪
      (tables J space).filter (remainder ask q test finish v extra view) := by
    intro f hf
    obtain ⟨live,p⟩ := mem_filter.mp hf
    rcases coverage ask q test finish v extra view f p with ⟨hit,_⟩ | other
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨live,hit⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨live,other⟩))
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (pending_main ask q test finish v extra view fresh) rest

theorem unified_split :
    units = 382205952 ∧ NativeSampler.Layer.reserves .unified_reduced_machine =
      (270 + 96,148,0) ∧
    NativeAttempts.other .unified_reduced_machine =
      Ledger.whir (Ledger.table .ff09 .unified_reduced_machine).floors +
        (96 * units + 729 * (270 * 4 + 574) * 2^17) := by decide +kernel

#print axioms cover_main
#print axioms coverage
#print axioms pending_main
#print axioms compose
#print axioms unified_split
end RetainedEpilogue.Unified.Gkr.Local
end
