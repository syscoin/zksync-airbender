import NativeWorkWhirTable
import NativeWorkTraceEvents

/-!
Unified native140 first shift. The transcript supplies twenty eight-word
digests starting at the query PoW seed, then one fresh hash. A fixed
Packing.Slots assignment relates the individual emitted limbs to the
ideal vector table. Only the first six limbs of the extra hash are used.

This is a pointwise correspondence on a covered occurrence. Obtaining
that correspondence from production, the list semantics, and coverage
of the other occurrences are separate obligations. No distribution of
the concrete hash is inferred.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal.Transcript
open RetainedEpilogue.Unified (Seed Hashes Initial reduceRaw)
open RetainedEpilogue.Unified.Blake (hashes)
open RetainedEpilogue.Unified.Gkr (draw Output)
open RetainedEpilogue.Unified.Gkr.Local (Tables)
open RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Words Event)
open NC4.Sidecar.Setup (Cache)
open Syscoin.BabyBear6.E39610A6.Native (point)
open RetainedEpilogue.Unified.Host.Tower (decode)
open Packing (Slots Lists Context sample productTable)
open Finset
open scoped Classical
attribute [local irreducible] NativeMemoryTrials.space FreshTrials.draws NativeSampler.limit

variable {J : Type}

/-- The last lane can share a key with a word. The projections of the
answer are different, even in that case. -/
inductive Port (J : Type) where
  | word (key : J)
  | limb (key : J) (index : Fin 6)

def Port.key : Port J → J
  | .word j | .limb j _ => j

def Port.select (d : Port J) (a : FreshTrials.Reply NativeMemoryTrials.Draw) : Nat :=
  match d with
  | .word _ => a.2.1
  | .limb _ i => (a.2.2.2 i).val

def read (f : Tables J) (d : Port J) : Nat := d.select (f d.key).val

/-- Linear emission order. The last two words of digest 20 are unused. -/
def route (s : Slots J) (k : Nat) : Option (Port J) :=
  if k = 0 then some (.word (s.key none))
  else if h : k < 160 then some (.word (s.key (some ⟨k-1,by omega⟩)))
  else if h : k < 166 then some (.limb s.delta ⟨k-160,by omega⟩)
  else none

/-- Record digest b at z b. The first digest is emitted as it stands.
The step from 19 to 20 is the extra hash after drawWords. The binding
refers only to individual table coordinates and raw emitted limbs. -/
structure Emission (s : Slots J) (f : Tables J) (o : Output) (x : Input)
    (z : Nat → Seed) : Prop where
  start : z 0 = x.querySeed hashes o
  step : ∀ b < 20, z (b+1) = hashes.hash (List.ofFn (z b))
  bind : ∀ b < 21, ∀ j : Fin 8, ∀ d, route s (8*b + j.val) = some d →
    read f d = (z b j).toNat

private theorem limb_at (s : Seed) (j : Fin 8) :
    (List.ofFn s)[j.val]? = some (s j) := by
  rw [List.getElem?_ofFn,dite_eq_left j.isLt]

/-- The recursive draw retains its last emitted digest. It does not
hash past that digest until a separate fresh draw is requested. -/
theorem draw_blocks (h : Hashes) (z : Nat → Seed) (n : Nat)
    (step : ∀ b < n, z (b+1) = h.hash (List.ofFn (z b))) :
    (draw h (z 0) (n+1)).2 = z n ∧
    ∀ b ≤ n, ∀ j : Fin 8, (draw h (z 0) (n+1)).1[8*b+j.val]? = some (z b j) := by
  induction n generalizing z with
  | zero =>
    rw [draw]
    simp only [ite_true,List.append_nil,Nat.le_zero,forall_eq,Nat.mul_zero,Nat.zero_add]
    exact ⟨trivial,limb_at _⟩
  | succ n ih =>
    have recLaw : ∀ b < n, z (b+1+1) = h.hash (List.ofFn (z (b+1))) :=
      fun b hb => step (b+1) (Nat.succ_lt_succ hb)
    obtain ⟨last,atPos⟩ := ih (fun i => z (i+1)) recLaw
    rw [draw]
    simp only [Nat.succ_ne_zero,↓reduceIte,← step 0 (Nat.zero_lt_succ n)]
    refine ⟨last,?_⟩
    intro b hb j
    cases b with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add]
      rw [List.getElem?_append_left]
      · exact limb_at _ _
      · rw [List.length_ofFn]; exact j.isLt
    | succ b =>
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),
          List.length_ofFn,show 8*(b+1)+j.val-8 = 8*b+j.val by omega]
      exact atPos b (Nat.le_of_succ_le_succ hb) j

attribute [local irreducible] draw hashes

variable {s : Slots J} {f : Tables J} {o : Output} {x : Input} {z : Nat → Seed}

private theorem fresh_eq (h : Hashes) (o : Output) (x : Input) :
    (beginRound h o x).seed = h.hash (List.ofFn (drawWords h (x.querySeed h o)).2) := by
  unfold beginRound
  generalize drawWords h (x.querySeed h o) = pair
  cases pair
  rfl

private theorem ordered_eq (h : Hashes) (o : Output) (x : Input) :
    (beginRound h o x).queries = ordered (queryWords h o x) := by
  unfold beginRound queryWords
  generalize drawWords h (x.querySeed h o) = pair
  cases pair
  rfl

private theorem begin_delta (h : Hashes) (o : Output) (x : Input) :
    decode (beginRound h o x).delta = point (deltaWords (beginRound h o x).seed) := by
  have six (d : Seed) :
      decode (RetainedEpilogue.Unified.Ext.get ((List.ofFn d).map reduceRaw) 0) =
        point (deltaWords d) :=
    RetainedEpilogue.Unified.Gkr.Local.decode_draw d
  unfold beginRound
  generalize drawWords h (x.querySeed h o) = pair
  cases pair with
  | mk ws last => exact six (h.hash (List.ofFn last))

private theorem howMany (h : Hashes) (d : Seed) : drawWords h d = draw h d (19+1) := rfl

attribute [local irreducible] drawWords Input.querySeed beginRound

theorem Emission.schedule (e : Emission s f o x z) :
    (drawWords hashes (x.querySeed hashes o)).2 = z 19 ∧
    (setupRound o x).seed = z 20 ∧
    ∀ b < 20, ∀ j : Fin 8,
      (drawWords hashes (x.querySeed hashes o)).1[8*b+j.val]? = some (z b j) := by
  have hd := draw_blocks hashes z 19 (fun b hb => e.step b (by omega))
  rw [← howMany,e.start] at hd
  have same := congrArg (fun d : Seed => hashes.hash (List.ofFn d)) hd.1
  exact ⟨hd.1,(fresh_eq hashes o x).trans (same.trans (e.step 19 (by decide)).symm),
    fun b hb => hd.2 b (Nat.le_of_lt_succ hb)⟩

/-- Reconstitute the input to the packed field permutation, including
the unused high bits. The length proof below eliminates the default. -/
def inputWords (ws : Words) : Packing.Input := fun i => (ws[i.val]?.getD 0).toFin

private theorem pack_input (ws : Words) (h : ws.length = 159) :
    Packing.words (inputWords ws) = ws := by
  apply List.ext_getElem ((Packing.length _).trans h.symm)
  intro i hl hr
  simp only [Packing.words,List.getElem_ofFn,inputWords,List.getElem?_eq_getElem hr,
    Option.getD_some,BitVec.ofFin_toFin]

private theorem tail_route (s : Slots J) (i : Fin 159) :
    route s (i.val+1) = some (.word (s.key (some i))) := by
  rw [route,ite_eq_right (Nat.succ_ne_zero _),
      dite_eq_left (show i.val+1 < 160 from Nat.succ_lt_succ i.isLt)]
  rfl

private theorem delta_route (s : Slots J) (i : Fin 6) :
    route s (8*20+i.val) = some (.limb s.delta i) := by
  rw [route,ite_eq_right (by omega),dite_eq_right (by omega),dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by simp)

private theorem Emission.work (e : Emission s f o x z) :
    (productTable s f).2.1 = (x.querySeed hashes o 0).toFin := by
  apply Fin.ext
  rw [← e.start]
  exact e.bind 0 (by decide) 0 (.word (s.key none)) rfl

/-- Dropping word zero advances the address by one *before* computing
the digest number and the within-digest offset. -/
theorem Emission.tail (e : Emission s f o x z) :
    (productTable s f).2.2.1 = inputWords (queryWords hashes o x) := by
  funext i
  apply Fin.ext
  rw [Packing.tail_coordinate]
  let b := (i.val+1)/8
  let j : Fin 8 := ⟨(i.val+1)%8,by omega⟩
  have hb : b < 20 := by unfold b; omega
  have lin : 8*b+j.val = i.val+1 := Nat.div_add_mod _ _
  have obs := e.bind b (by omega) j (.word (s.key (some i))) (by rw [lin,tail_route])
  have word := e.schedule.2.2 b hb j
  rw [lin] at word
  rw [inputWords,queryWords,List.getElem?_drop,Nat.add_comm 1 i.val,word]
  exact obs

private theorem Emission.delta (e : Emission s f o x z) :
    NativeSampler.words (productTable s f).2.2.2 = deltaWords (setupRound o x).seed := by
  rw [deltaWords,e.schedule.2.1]
  apply congrArg NativeSampler.words
  funext i
  apply Fin.ext
  exact e.bind 20 (by decide) ⟨i.val,by omega⟩ (.limb s.delta i) (delta_route s i)

/-- The verifier supplies all three draws. Only the context comes from
the complementary table coordinates. The agreement set cannot see the
query tail, and the vector list cannot see the delta lane. -/
def actual {R : Type} (a : Lists R) (c : R) (o : Output) (x : Input) : Trial :=
  let w := (x.querySeed hashes o 0).toFin
  let ws := queryWords hashes o x
  ⟨w.val,bitsAt ws,deltaWords (setupRound o x).seed,
    a.agree c w,a.vectors c w (inputWords ws)⟩

private theorem packed (e : Emission s f o x z) :
    Packing.words (productTable s f).2.2.1 = queryWords hashes o x := by
  rw [e.tail]
  exact pack_input _ (words_available hashes (x.querySeed hashes o))

theorem Emission.sample_eq (e : Emission s f o x z) (a : Lists (Context s)) :
    sample s a f = actual a (productTable s f).1 o x := by
  unfold sample Packing.trial actual
  dsimp only
  rw [packed e,e.work,e.delta,e.tail]

theorem Emission.projections (e : Emission s f o x z) (a : Lists (Context s)) :
    (sample s a f).workWord = (x.querySeed hashes o 0).toNat ∧
    (∀ i < cfg.count, (sample s a f).raw i = bitsAt (queryWords hashes o x) i) ∧
    (sample s a f).block = deltaWords (setupRound o x).seed := by
  rw [e.sample_eq a]
  exact ⟨rfl,fun _ _ => rfl,rfl⟩

/-- Identify each output of the ideal packing permutation before sorting. -/
theorem Emission.field (e : Emission s f o x z) (i : Fin 201) :
    (Packing.field (productTable s) i f).val = bitsAt (queryWords hashes o x) i.val :=
  (Packing.address (productTable s f).2.2.1 i).symm.trans
    (congrArg (fun ws => bitsAt ws i.val) (packed e))

theorem Emission.decoded (e : Emission s f o x z) (a : Lists (Context s)) :
    point (sample s a f).block = decode (setupRound o x).delta :=
  (congrArg point (e.projections a).2.2).trans (begin_delta hashes o x).symm

variable {t : Cache} {p : Initial} {es : List Event} {r : Result}
  {xs : List Opening} {b : Pending}

private theorem order_of (ev : Evidence t p o es r x xs b) :
    xs.map Opening.query = ordered (queryWords hashes o x) :=
  ev.openings.order.1.trans (ordered_eq hashes o x)

/-- Sorting keeps original positions. This identifies every sorted
opening with the packed field at its original index, including ties. -/
theorem Emission.openings (e : Emission s f o x z) (ev : Evidence t p o es r x xs b) :
    xs.map Opening.query = ordered (Packing.words (productTable s f).2.2.1) ∧
    ((xs.map Opening.query).map Query.q).Perm (List.range 201) ∧
    ∀ y ∈ xs, ∃ i : Fin 201, y.query.q = i.val ∧
      y.query.raw = (Packing.field (productTable s) i f).val ∧
      y.query.tree = treeIndex y.query.raw := by
  have ord := order_of ev
  refine ⟨ord.trans (congrArg ordered (packed e).symm),ord.symm ▸ indices _,?_⟩
  intro y hy
  have mem : y.query ∈ ordered (queryWords hashes o x) := ord ▸ List.mem_map_of_mem hy
  obtain ⟨hi,raw,tree,_⟩ := within _ _ mem
  exact ⟨⟨_,hi⟩,rfl,raw.trans (e.field ⟨_,hi⟩).symm,tree⟩

/-- The list semantics still needed from the next-oracle argument.
At a position outside the pre-query agreement set a pre-delta candidate
has nonzero discrepancy at that position and zero corrected claim at
the verifier's decoded challenge. Positions are never deduplicated. -/
def Discrepancy {R : Type} (a : Lists R) (c : R) (o : Output) (x : Input) : Prop :=
  let u := actual a c o x
  ∀ i < cfg.count, bitsAt (queryWords hashes o x) i ∉ u.agree →
    ∃ v ∈ u.vectors, v (i+2) ≠ 0 ∧ correction v (decode (setupRound o x).delta) = 0

/-- No projection equality or fresh-draw law is assumed here. -/
theorem checked (a : Lists (Context s)) (ev : Evidence t p o es r x xs b)
    (e : Emission s f o x z) (d : Discrepancy a (productTable s f).1 o x) :
    checkedShift (sample s a f) := by
  rw [e.sample_eq a]
  refine ⟨t,p,o,es,r,x,xs,b,ev,rfl,fun _ _ => rfl,rfl,?_⟩
  intro y hy miss
  have mem : y.query ∈ ordered (queryWords hashes o x) :=
    order_of ev ▸ List.mem_map_of_mem hy
  obtain ⟨hi,raw,_⟩ := within _ _ mem
  rw [raw] at miss
  obtain ⟨v,hv,ne,eq⟩ := d _ hi miss
  rw [begin_delta hashes o x] at eq
  exact ⟨v,hv,ne,eq⟩

/-- The caller supplies a relation selecting the actual occurrence,
including the incoming GKR output and the verifier events. -/
abbrev Link := Cache → Initial → Output → List Event → Result → Prop

def Witness (s : Slots J) (a : Lists (Context s)) (link : Link) (f : Tables J) : Prop :=
  ∃ t p o es r x xs b z, link t p o es r ∧ Evidence t p o es r x xs b ∧
    Emission s f o x z ∧ Discrepancy a (productTable s f).1 o x

theorem Witness.checked {a : Lists (Context s)} {link : Link} (w : Witness s a link f) :
    checkedShift (sample s a f) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ev,e,d⟩ := w
  exact Transcript.checked a ev e d

open NativeMemoryTrials (space)
open Blocks.Concrete
open WorkStops.CPU.Bridge (trace fiber)
open NativeReceiptBudget (Release)
attribute [local irreducible] Fintype.card

variable {K ι : Type} {n : Nat} {u : Scenario J K} {g : Tables J}

/-- The canonical block sequence makes the start and chain equations
automatic when the frame is supplied by the stopped caller. -/
def digest (d : Seed) : Nat → Seed
  | 0 => d
  | b+1 => hashes.hash (List.ofFn (digest d b))

/-- Optional stronger input. The log contains the referenced key and
its reply for every routed word. Log order need not be emission order.
This requires actual membership, even for a slot used only by delta. -/
def Recorded (s : Slots J) (h : Blocks.Log J) (o : Output) (x : Input) : Prop :=
  ∀ b < 21, ∀ j : Fin 8, ∀ d, route s (8*b+j.val) = some d →
    ∃ a, (d.key,a) ∈ h ∧ d.select a = (digest (x.querySeed hashes o) b j).toNat

theorem Recorded.emission (seen : Recorded s (trace u f) o x) :
    Emission s f o x (digest (x.querySeed hashes o)) := by
  have valid : QueryOracle.Procedure.records (fun j => (f j).val) (trace u f) :=
    QueryOracle.Procedure.recorded (ask u) (fun j => (f j).val) u.fuel []
      (by simp [QueryOracle.Procedure.records])
  refine ⟨rfl,fun _ _ => rfl,?_⟩
  intro k hk j d hd
  obtain ⟨a,mem,eq⟩ := seen k hk j d hd
  exact (congrArg d.select (valid (d.key,a) mem)).trans eq

variable [Fintype J]

/-- The observed replies transfer to every completion of this log.
Unseen coordinates can still affect the context and hence the lists. -/
theorem Recorded.witness (seen : Recorded s (trace u f) o x)
    (hg : g ∈ fiber u f) {link : Blocks.Log J → Link}
    (atLog : link (trace u f) t p o es r) (ev : Evidence t p o es r x xs b)
    (a : Lists (Context s)) (d : Discrepancy a (productTable s g).1 o x) :
    Witness s a (link (trace u g)) g := by
  have same : trace u g = trace u f := (mem_filter.mp hg).2
  have other : Recorded s (trace u g) o x := same.symm ▸ seen
  exact ⟨t,p,o,es,r,x,xs,b,_,same.symm ▸ atLog,ev,other.emission,d⟩

/-- A single fixed slot assignment. The linkage can restrict the
numerator arbitrarily. The size bounds still apply to every paid table. -/
theorem count (s : Slots J) (a : Lists (Context s)) (link : Tables J → Link)
    (sz : Packing.Sizes s a) :
    ((tables J space).filter fun g => Witness s a (link g) g).card * 2^209 ≤
      2^54 * (tables J space).card := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (Packing.table_shift s a sz)
  intro g hg
  obtain ⟨mem,w⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨mem,w.checked⟩

/-- The existing schedule and budget can be reused unchanged. Coverage
is on the GKR remainder in each fiber, including every completion. The
caller must justify the choice of link for the stopped transcript and
price everything outside the witnessed shifts in the common gap. -/
theorem rows {v : Release} {rs : Finset (Tables J)} {q : TraceEvents.Schedule J ι n}
    {cap : Tables J → Nat} (link : ι → Blocks.Log J → Link) (gap : Tables J → Prop)
    (slots : n ≤ 54) (paired : q.ids.card ≤ n)
    (sizes : ∀ i ∈ q.ids, Packing.Sizes (q.slots i) (q.lists i))
    (cover : ∀ f ∈ rs, ∀ g ∈ fiber u f,
      LocalComposition.afterMain u v (TraceEvents.frames u q) g →
        gap g ∨ ∃ i ∈ q.ids, Witness (q.slots i) (q.lists i) (link i (trace u g)) g)
    (bounded : ∀ f ∈ rs, ((fiber u f).filter gap).card ≤ cap f)
    (fits : (∑ f ∈ rs, cap f) * 2^209 ≤ TraceEvents.room q * (tables J space).card) :
    TraceEvents.Rows u v rs q cap := by
  refine ⟨slots,paired,sizes,?_,fits⟩
  intro h hh
  refine (card_le_card ?_).trans (bounded h hh)
  intro w hw
  obtain ⟨mem,afterGkr,rest⟩ := mem_filter.mp hw
  rcases cover h hh w mem afterGkr with missed | ⟨i,hi,hit⟩
  · exact mem_filter.mpr ⟨mem,missed⟩
  · exact (rest i hi hit.checked).elim

#print axioms draw_blocks
#print axioms Emission.schedule
#print axioms Emission.tail
#print axioms Emission.sample_eq
#print axioms Emission.projections
#print axioms Emission.field
#print axioms Emission.decoded
#print axioms Emission.openings
#print axioms checked
#print axioms Witness.checked
#print axioms Recorded.emission
#print axioms Recorded.witness
#print axioms count
#print axioms rows

end Ledger.NativeAdaptiveOracle.WhirLocal.Transcript
end
