import NativeWorkBudgetProjection
import NativeWorkGkrDigestSteps

/-!
FF09 at 1510d19 plus the checked R7 modules. Direct digest observations
from transcript/src/pow/audit/reader.rs and the full WorkView memory
journal have different types. Compare through just the common data.
No successful PoW probe, memory request or unused column is manufactured.

The selector counts previously classified chain requests. Classification
is fixed on keys before reading the journal. The last two words are
determined by the native commitment transition at the selected key.
A direct replay proves the GKR part of the comparison on its six raw
limbs. Relating an external source's requests and visible limbs to these
positions is a separate, explicit, executable obligation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrVisible
open WorkView
open NC4.Sidecar (Word Words)
open RetainedEpilogue RetainedEpilogue.Unified
open GkrReads (Key Past Call rawLane)
open HashRead (Block)
open NativeSampler.Memory (Lane)
open BudgetProjection (Routing collect compareSeen whirCheck dataOf)
open WhirLocal.Draws (WordsRead)
open GkrDigestSteps (Bound keyAt outAt older)
open GkrOrigin (Site)
open TranscriptSteps (Action)
open ReleaseStream (Report Files)
open V33.Guest (Buf)
open ArchiveReader (bytes)
open scoped Classical
attribute [local irreducible] Blake.hashes GkrDigestSteps.run TranscriptSteps.check
  GkrReads.recover ReleaseStream.check

variable {J K : Type} {release : Bool} {wire reads steps : Buf} {files : Files}
  {r : Report} {d : WordsRead} {rows : Past} {x : Site r.tr.events 0}

/-- Input to the native hash chain, with no ordinal or mode attached. -/
def response (k : Key) : Block :=
  (Blake.hashes.chain (VerifierReads.seedOf k.1) k.2).get

def tailWord (k : Key) (i : Fin 2) : Word :=
  response k ⟨i.val+6,by omega⟩

def restore (k : Key) (v : Lane) : Block :=
  fun i => if h : i.val < 6 then BitVec.ofFin (v ⟨i.val,h⟩)
    else tailWord k ⟨i.val-6,by omega⟩

theorem first_six (k : Key) (v : Lane) : rawLane (restore k v) = v := by
  funext i
  simp only [rawLane,restore,dite_eq_left i.isLt]

theorem restore_eq (k : Key) :
    restore k (rawLane (response k)) = response k := by
  funext i
  unfold restore tailWord rawLane
  split
  · rfl
  · apply congrArg (response k)
    apply Fin.ext
    simp only
    omega

private theorem response_seed (s : Seed) (msg : Words) :
    response (s.get,msg) = (Blake.hashes.chain s msg).get := by
  simp only [response,Blake.hashes,GkrReads.seed_get]

private theorem responds (n : Nat) (s : Seed) (ws : Words) :
    ∀ c ∈ GkrReads.calls n s ws, response c.1 = c.2 := by
  induction n generalizing s ws with
  | zero => simp [GkrReads.calls]
  | succ n ih =>
    rw [GkrReads.calls]
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact response_seed ..
    · exact ih _ _ _ rest

theorem authenticated (b : Bound r reads steps rows x) :
    ∀ c ∈ rows, response c.1 = c.2 := by
  rw [b.agrees]
  exact responds 24 x.cut.s.seed (GkrReads.window x)

/-- Fixed source classification, independent of visible values. A
miss does not consume a chain position. Any classified occurrence
counts, including probes, failed reads and repeated keys. -/
abbrev Source (J : Type) := J → Option Key

def count (src : Source J) (keys : List J) := (keys.filterMap src).length

def choose (src : Source J) (offset : Nat) (keys : List J) (j : J) : Option Key :=
  let n := count src keys
  if offset ≤ n ∧ n < offset+24 then src j else none

def routing (src : Source J) (offset : Nat) : Routing J where
  select h j := choose src offset (h.map Prod.fst) j
  suffix j _ i := match src j with
    | some k => tailWord k i
    | none => 0

theorem pre_reply (src : Source J) (off : Nat) (h h' : Seen J) (j : J)
    (same : h.map Prod.fst = h'.map Prod.fst) :
    (routing src off).select h j = (routing src off).select h' j := by
  simp only [routing,same]

theorem physical_select (src : Source J) (off : Nat) (s : Scenario J K) (h : Log J) (j : J) :
    ((routing src off).route s).select h j = choose src off (h.map Prod.fst) j := by
  change choose src off ((WorkView.project (mode s) s.next h).map Prod.fst) j = _
  rw [(WorkView.shape ..).1]

theorem selected_block (src : Source J) (off : Nat) (j : J) (k : Key)
    (tag : src j = some k) (value : Nat × NativeMemoryTrials.Draw) :
    (routing src off).block j value = restore k value.2.2 := by
  funext i
  simp only [Routing.block,routing,tag,restore]

/-- Visible evidence needed for one occurrence. A missing lane
stays present at its ordinal and fails if selected. -/
abbrev Port := Key × Option Lane

def lane : Visible → Option Lane
  | .memory v => some v.2.2
  | _ => none

def ports (src : Source J) (h : Seen J) : List Port :=
  h.filterMap fun p => (src p.1).map fun k => (k,lane p.2)

theorem ports_count (src : Source J) (h : Seen J) :
    (ports src h).length = count src (h.map Prod.fst) := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨j,v⟩ := p
    unfold ports count at *
    cases e : src j <;> simp only [List.filterMap_cons,List.map_cons,e,Option.map_none,
      Option.map_some,List.length_cons,ih]

/-- Both input and output are newest first, as in WorkView. -/
def window {α : Type} (off : Nat) (ps : List α) : List α :=
  ((ps.reverse.drop off).take 24).reverse

private theorem window_cons {α : Type} (off : Nat) (p : α) (ps : List α) :
    window off (p :: ps) =
      if off ≤ ps.length ∧ ps.length < off+24 then p :: window off ps else window off ps := by
  unfold window
  rw [List.reverse_cons]
  by_cases lo : off ≤ ps.length
  · rw [List.drop_append_of_le_length (by simpa using lo)]
    have n : (ps.reverse.drop off).length = ps.length - off := by
      rw [List.length_drop,List.length_reverse]
    split
    · rw [List.take_append,n,List.take_of_length_le (l:=[p]) (by simp; omega),
        List.reverse_append,List.reverse_singleton,List.singleton_append]
    · rw [List.take_append_of_le_length (by omega)]
  · rw [List.drop_of_length_le (by simp; omega),List.drop_of_length_le (by simp; omega)]
    simp [lo]

def decode : List Port → Option Past
  | [] => some []
  | (_,none)::_ => none
  | (k,some v)::ps => (decode ps).map (List.cons (k,restore k v))

/-- Exact factorization of the existing visible comparator. This holds
even on malformed journals, without a success or return premise. -/
theorem collect_eq (src : Source J) (off : Nat) (h : Seen J) :
    collect (routing src off) h = decode (window off (ports src h)) := by
  induction h with
  | nil => simp [ports,window,decode,collect]
  | cons p h ih =>
    obtain ⟨j,v⟩ := p
    rw [collect]
    cases e : src j with
    | none =>
      have skip : (routing src off).select h j = none := by simp [routing,choose,e]
      have drop : ports src ((j,v)::h) = ports src h := by simp [ports,e]
      rw [drop,skip]
      exact ih
    | some k =>
      have keep : ports src ((j,v)::h) = (k,lane v) :: ports src h := by simp [ports,e]
      have pick : (routing src off).select h j =
          if off ≤ (ports src h).length ∧ (ports src h).length < off+24 then some k else none := by
        rw [ports_count]
        simp only [routing,choose,e]
      rw [keep,window_cons,pick]
      by_cases live : off ≤ (ports src h).length ∧ (ports src h).length < off+24
      · rw [ite_eq_left live,ite_eq_left live]
        cases v <;> simp only [lane,decode,selected_block src off j k e,ih]
      · rw [ite_eq_right live,ite_eq_right live]
        exact ih

def narrow (c : Call) : Port := (c.1,some (rawLane c.2))

private theorem recovered {ps : List Port} {cs : Past} (ok : decode ps = some cs) :
    ps = cs.map narrow := by
  induction ps generalizing cs with
  | nil =>
    have h : [] = cs := Option.some.inj ok
    rw [← h,List.map_nil]
  | cons p ps ih =>
    obtain ⟨k,_ | v⟩ := p
    · contradiction
    rw [decode,Option.map_eq_some_iff] at ok
    obtain ⟨tail,part,rfl⟩ := ok
    simp only [List.map_cons,narrow,first_six]
    exact congrArg (_ :: ·) (ih part)

private theorem restore_all (cs : Past) (good : ∀ c ∈ cs, response c.1 = c.2) :
    decode (cs.map narrow) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨k,b⟩ := c
    have hb : response k = b := good _ List.mem_cons_self
    have tail := ih (fun d hd => good _ (List.mem_cons_of_mem _ hd))
    rw [List.map_cons]
    change (decode (cs.map narrow)).map (List.cons (k,restore k (rawLane b))) = _
    rw [tail,← hb,restore_eq,Option.map_some]

/-- No CPU padding, lookup, nonce or work word is read here. -/
def recorded (ss : Buf) := ((older ss 24).map narrow).reverse

theorem recorded_eq (b : Bound r reads steps rows x) :
    recorded steps = rows.reverse.map narrow ∧ decode (recorded steps) = some rows.reverse := by
  rw [recorded,b.direct,← List.map_reverse]
  exact ⟨rfl,restore_all _ (fun c hc => authenticated b c (List.mem_reverse.mp hc))⟩

theorem collect_iff (b : Bound r reads steps rows x) (src : Source J) (off : Nat) (h : Seen J) :
    collect (routing src off) h = some rows.reverse ↔
      window off (ports src h) = recorded steps := by
  rw [collect_eq]
  constructor
  · exact fun ok => (recovered ok).trans (recorded_eq b).1.symm
  · intro eq
    rw [eq]
    exact (recorded_eq b).2

/-- Computable equality by raw limbs, without a function equality oracle. -/
def portWords (p : Port) :=
  (List.ofFn p.1.1,p.1.2,p.2.map fun v => List.ofFn v)

def comparePorts (ps qs : List Port) : Bool :=
  decide (ps.map portWords = qs.map portWords)

private theorem injective : Function.Injective portWords := by
  rintro ⟨⟨a,b⟩,l⟩ ⟨⟨c,d⟩,t⟩ eq
  cases l <;> cases t <;>
    simp only [portWords,Prod.mk.injEq,List.ofFn_inj,Option.map_none,Option.map_some,
      Option.some.injEq,reduceCtorEq] at eq ⊢ <;> grind

theorem comparePorts_iff (ps qs : List Port) : comparePorts ps qs = true ↔ ps = qs := by
  rw [comparePorts,decide_eq_true_eq]
  exact (List.map_injective_iff.mpr injective).eq_iff

def aligned (src : Source J) (off : Nat) (h : Seen J) (ss : Buf) : Bool :=
  comparePorts (window off (ports src h)) (recorded ss)

/-- Exactly the GKR half of compareSeen at the smaller interface. -/
def compareGkr (ps : List Port) (ws : Words) (rs : Buf) : Bool :=
  match GkrReads.recover rs ws,decode ps with
  | some cs,some got => decide (got.map dataOf = cs.reverse.map dataOf)
  | _,_ => false

theorem direct_comparison (b : Bound r reads steps rows x) :
    compareGkr (recorded steps) r.a.stream reads = true := by
  rw [compareGkr,b.matchesRead,(recorded_eq b).2]
  simp

theorem factor [DecidableEq J] (m : J → Bool) (src : Source J) (off : Nat)
    (h : Seen J) (sl : WhirLocal.Packing.Slots J) (w : WordsRead) (ws : Words) (rs : Buf) :
    compareSeen m h (routing src off) sl w ws rs =
      (whirCheck m h sl w && compareGkr (window off (ports src h)) ws rs) := by
  rw [compareSeen,collect_eq,compareGkr]
  cases GkrReads.recover rs ws <;> cases decode (window off (ports src h)) <;> rfl

private theorem data_inj : Function.Injective dataOf := by
  rintro ⟨⟨a,b⟩,l⟩ ⟨⟨c,d⟩,t⟩ eq
  simp only [dataOf,Prod.mk.injEq,List.ofFn_inj] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

theorem compare_iff [DecidableEq J] (b : Bound r reads steps rows x)
    (m : J → Bool) (src : Source J) (off : Nat) (h : Seen J) (sl : WhirLocal.Packing.Slots J) :
    compareSeen m h (routing src off) sl d r.a.stream reads = true ↔
      whirCheck m h sl d = true ∧ aligned src off h steps = true := by
  rw [compareSeen,b.matchesRead,Bool.and_eq_true,aligned,comparePorts_iff,← collect_iff b]
  apply and_congr_right'
  cases collect (routing src off) h with
  | none => simp
  | some got =>
    simp only [decide_eq_true_eq,Option.some.injEq]
    exact (List.map_injective_iff.mpr data_inj).eq_iff

/-! Physical chronology. At step 561 there are already 47 reads and
291 chain requests. The merged commitment action is 608. A request
consumes a position even if the next action is not a digest view. -/

def ticket : Action → Option Key
  | .commit seed msg => some (GkrDigestSteps.readBlock seed,msg)
  | _ => none

def nextLane : List Action → Option Lane
  | .digest out :: _ => some (rawLane (GkrDigestSteps.readBlock out))
  | _ => none

/-- Chronological. Each genuine commit contributes one entry.
No other operation constitutes a chain request. -/
def emitted : List Action → List Port
  | [] => []
  | a :: tail =>
    match ticket a with
    | none => emitted tail
    | some k => (k,nextLane tail) :: emitted tail

theorem emitted_keys (as : List Action) :
    (emitted as).map Prod.fst = as.filterMap ticket := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases e : ticket a <;> simp only [emitted,e,List.filterMap_cons,List.map_cons,ih]

private theorem after_prefix (pre tail : List Action) :
    (emitted (pre ++ tail)).drop (pre.filterMap ticket).length = emitted tail := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    cases e : ticket a <;>
      simp only [List.cons_append,List.filterMap_cons,e,emitted,List.length_cons,
        List.drop_succ_cons,ih]

def direct : Source Key := some

private theorem site_count (ks : List Key) : count direct ks = ks.length := by
  simp [count,direct]

/-- Read no digest or other current reply. The comparison uses
the incoming 8 words and 24 payload words at this exact offset.
The tag of the following action identifies the frame shape. -/
def commitAt (as : List Action) (k : Key) : Bool :=
  match as with
  | .commit seed msg :: .digest _ :: _ => decide (seed = List.ofFn k.1 ∧ msg = k.2)
  | _ => false

def place (as : List Action) (ss : Buf) (i : Fin 24) : Bool :=
  let n := 608 + 2*i.val
  let pre := as.take n
  decide (pre.length = n ∧ TranscriptSteps.reads pre = 47 ∧
    (pre.filterMap ticket).length = 291+i.val) &&
    commitAt (as.drop n) (keyAt ss i.val)

def schedule (as : List Action) (ss : Buf) : Bool :=
  (List.finRange 24).all (place as ss)

variable {as : List Action} {rs ss : ByteArray} {last : Words}

private theorem shape_at {tail : List Action} {k : Key} (hit : commitAt tail k = true) :
    ∃ out rest, tail = .commit (List.ofFn k.1) k.2 :: .digest out :: rest := by
  unfold commitAt at hit
  split at hit
  · rename_i s m out rest
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    exact ⟨out,rest,rfl⟩
  contradiction

theorem placed (pos : schedule as steps = true) (i : Fin 24) :
    let n := 608 + 2*i.val
    let pre := as.take n
    let k := keyAt steps i.val
    pre.length = n ∧ TranscriptSteps.reads pre = 47 ∧
    (pre.filterMap ticket).length = 291+i.val ∧
    (∃ out rest, as = pre ++ .commit (List.ofFn k.1) k.2 :: .digest out :: rest) ∧
    choose direct 291 (pre.filterMap ticket).reverse k = some k := by
  have ok := List.all_eq_true.mp pos i (List.mem_finRange i)
  simp only [place,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨len,readsAt,seen⟩,hit⟩ := ok
  obtain ⟨out,rest,eq⟩ := shape_at hit
  refine ⟨len,readsAt,seen,⟨out,rest,?_⟩,?_⟩
  · rw [← eq,List.take_append_drop]
  · simp only [choose,site_count,List.length_reverse,seen]
    rw [ite_eq_left (by omega)]
    rfl

private theorem read_block (b : Block) :
    GkrDigestSteps.readBlock (List.ofFn b) = b := by
  funext i
  rw [GkrDigestSteps.readBlock,atWord,List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

theorem action_at (check : TranscriptSteps.check r.a.stream rs ss = some (as,last))
    (pos : schedule as (bytes ss) = true) (i : Fin 24) :
    let pre := as.take (608+2*i.val)
    let k := keyAt (bytes ss) i.val
    let z := response k
    TranscriptSteps.run r.a.stream 0 [] pre = some (List.ofFn k.1) ∧
    (∃ rest, as = pre ++ .commit (List.ofFn k.1) k.2 :: .digest (List.ofFn z) :: rest) ∧
    (emitted as)[291+i.val]? = some (k,some (rawLane z)) := by
  obtain ⟨_,_,n,⟨out,rest,eq⟩,_⟩ := placed pos i
  rw [eq] at check
  have same := TranscriptSteps.consecutive check
  let k := keyAt (bytes ss) i.val
  change out = List.ofFn (response k) at same
  subst out
  refine ⟨(TranscriptSteps.commitment check).1,⟨rest,eq⟩,?_⟩
  let pre := as.take (608+2*i.val)
  have p := after_prefix pre (.commit (List.ofFn k.1) k.2 :: .digest (List.ofFn (response k)) :: rest)
  rw [← eq,n] at p
  have fst := congrArg (fun ps => ps[0]?) p
  simp only [List.getElem?_drop,Nat.add_zero,emitted,ticket,nextLane,read_block,
    List.getElem?_cons_zero] at fst
  exact fst

attribute [local irreducible] keyAt outAt response GkrDigestSteps.older

theorem direct_at (b : Bound r reads steps rows x) (i : Fin 24) :
    let k := keyAt steps i.val
    let z := outAt steps i.val
    rows[i.val]? = some (k,z) ∧ response k = z := by
  have eq : rows[i.val]? = some (keyAt steps i.val,outAt steps i.val) := by
    rw [← b.direct,older,List.getElem?_ofFn,dite_eq_left i.isLt]
  exact ⟨eq,authenticated b _ (List.mem_of_getElem? eq)⟩

/-- Any continuation starting at the tag-1 record gives the same
request, selection and suffix function. Visible history affects the
choice only through its older keys. There is no test on a reply. -/
theorem before_digest (b : Bound r reads steps rows x) (pos : schedule as steps = true)
    (i : Fin 24) (other : Buf)
    (same : other.take (64184+184*i.val) = steps.take (64184+184*i.val)) :
    let pre := as.take (608+2*i.val)
    let ks := (pre.filterMap ticket).reverse
    let k := keyAt other i.val
    let z := outAt steps i.val
    older other i.val = rows.take i.val ∧ k = keyAt steps i.val ∧
    choose direct 291 ks k = some k ∧
    (∀ h : Seen Key, h.map Prod.fst = ks → (routing direct 291).select h k = some k) ∧
    ∀ j : Fin 2, tailWord k j = z ⟨j.val+6,by omega⟩ := by
  obtain ⟨atI,resp⟩ := direct_at b i
  obtain ⟨past,key⟩ := b.before_reply i atI other same
  have pick := (placed pos i).2.2.2.2
  dsimp only at key ⊢
  rw [key]
  refine ⟨past,rfl,pick,fun h eq => ?_,fun j => ?_⟩
  · simp only [routing,eq]
    exact pick
  · rw [tailWord,resp]

theorem source_words (b : Bound r reads steps rows x) (src : Source J) (off : Nat)
    (i : Fin 24) {j : J} (tag : src j = some (keyAt steps i.val))
    (v : Nat × NativeMemoryTrials.Draw) (p : Fin 2) :
    (routing src off).suffix j v p = outAt steps i.val ⟨p.val+6,by omega⟩ := by
  simp only [routing,tag,tailWord,(direct_at b i).2]

private theorem take_slice {α : Type} (xs ys : List α) (n : Nat) (size : ys.length = 24)
    (agree : ∀ i : Fin 24, xs[n+i.val]? = ys[i.val]?) :
    (xs.drop n).take 24 = ys := by
  have endAt := agree ⟨23,by decide⟩
  have len : 23 < ys.length := by omega
  change xs[n+23]? = ys[23]? at endAt
  rw [List.getElem?_eq_getElem len] at endAt
  have big := (List.getElem?_eq_some_iff.mp endAt).choose
  have eq : ((xs.drop n).take 24).length = ys.length := by
    rw [List.length_take,List.length_drop]
    omega
  apply List.ext_getElem eq
  intro j hj hk
  have a := agree ⟨j,by omega⟩
  change xs[n+j]? = ys[j]? at a
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hk] at a
  rw [List.getElem_take,List.getElem_drop]
  exact Option.some.inj a

/-- Physical projection of the merged action trace. All commitments
outside the selected interval remain in emitted, regardless of shape. -/
def selected (as : List Action) := window 291 (emitted as).reverse

theorem action_window (b : Bound r (bytes rs) (bytes ss) rows x)
    (check : TranscriptSteps.check r.a.stream rs ss = some (as,last))
    (pos : schedule as (bytes ss) = true) :
    selected as = recorded (bytes ss) := by
  rw [selected,window,List.reverse_reverse,recorded,b.direct]
  apply congrArg List.reverse
  apply take_slice _ _ _ (by rw [List.length_map,(GkrDigestSteps.extracted b.captured).1])
  intro i
  obtain ⟨atI,resp⟩ := direct_at b i
  rw [List.getElem?_map,atI,Option.map_some,(action_at check pos i).2.2,resp]
  rfl

/-- The GKR comparison on actual verifier evidence. The positional
schedule never reads a digest value. All 192 output words follow
from the checked transitions and the R7 commitment inputs. -/
theorem physical (ok : GkrDigestSteps.run release wire files (bytes rs) (bytes ss) =
      some (r,d,rows))
    (check : TranscriptSteps.check r.a.stream rs ss = some (as,last))
    (pos : schedule as (bytes ss) = true) :
    ∃ x : Site r.tr.events 0, Bound r (bytes rs) (bytes ss) rows x ∧
      selected as = recorded (bytes ss) ∧
      decode (selected as) = some rows.reverse ∧
      compareGkr (selected as) r.a.stream (bytes rs) = true ∧
      ∀ i : Fin 24,
        let k := keyAt (bytes ss) i.val
        let z := outAt (bytes ss) i.val
        let pre := as.take (608+2*i.val)
        TranscriptSteps.run r.a.stream 0 [] pre = some (List.ofFn k.1) ∧
        (∃ rest, as = pre ++ .commit (List.ofFn k.1) k.2 :: .digest (List.ofFn z) :: rest) ∧
        (emitted as)[291+i.val]? = some (k,some (rawLane z)) := by
  obtain ⟨x,b,_⟩ := GkrDigestSteps.associated ok
  have eq := action_window b check pos
  refine ⟨x,b,eq,eq.symm ▸ (recorded_eq b).2,eq.symm ▸ direct_comparison b,fun i => ?_⟩
  have atI := action_at check pos i
  dsimp only at atI
  rw [(direct_at b i).2] at atI
  exact atI

/-! Relationship to the external log. These implications consume
independently supplied evidence. In particular a CPU memory challenge
is not constructed from a verifier digest. -/

theorem journal [DecidableEq J] (ok : GkrDigestSteps.run release wire files reads steps =
      some (r,d,rows)) (src : Source J) (off : Nat)
    (s : Scenario J K) (log : Log J) (h : Seen J)
    (seen : visible s log = h) (matchPorts : aligned src off h steps = true) :
    (∀ sl : WhirLocal.Packing.Slots J,
      compareSeen (mode s) h (routing src off) sl d r.a.stream reads = whirCheck (mode s) h sl d) ∧
    ∃ x : Site r.tr.events 0, Bound r reads steps rows x ∧
      let route := (routing src off).route s
      let u := GkrReads.feed route x.pre x.cut.s
      GkrReads.project route log = rows.reverse ∧
      GkrReads.prepare route x.pre = some u ∧
      GkrOrigin.checkFeed u log 0 wire = true ∧
      ∀ cols : GkrOrigin.Columns,
        StageBinding.Origin (GkrOrigin.reader 0 cols u) log x.cut.s (GkrOrigin.terms x.cut.s cols) ∧
        StageBinding.checkWire (StageBinding.config 0) x.cut.s (GkrOrigin.reader 0 cols u) log
          wire x.pre.length = true := by
  obtain ⟨common,t,b⟩ := GkrDigestSteps.bind ok
  have eq := (comparePorts_iff ..).mp matchPorts
  have got := (collect_iff b src off h).mpr eq
  have actual := BudgetProjection.gkr_log _ s log h rows seen got
  have yes := GkrReads.feed_from_calls t common _ _ (actual.trans (congrArg List.reverse b.agrees))
  refine ⟨fun sl => ?_,t,b,actual,GkrReads.prepare_eq t _,yes,fun cols => ?_⟩
  · rw [factor,eq,direct_comparison b,Bool.and_true]
  · rw [GkrOrigin.feed_eq t common] at yes
    exact GkrOrigin.bind_wire t cols common yes

/-- Apply the original composition theorem on the *same* physical
trace. The WHIR obligation remains a separate input. -/
theorem linked [DecidableEq J]
    (ok : GkrDigestSteps.run release wire files (bytes rs) (bytes ss) = some (r,d,rows))
    (check : TranscriptSteps.check r.a.stream rs ss = some (as,last))
    (pos : schedule as (bytes ss) = true)
    (src : Source J) (off : Nat) (s : Scenario J K) (f : Composition.VectorTable J)
    (h : Seen J) (sl : WhirLocal.Packing.Slots J)
    (seen : visible s (WorkStops.CPU.Bridge.trace s f) = h)
    (source : comparePorts (window off (ports src h)) (selected as) = true)
    (whir : whirCheck (mode s) h sl d = true) :
    BudgetProjection.Linked s f (routing src off) sl wire r d as last rs ss := by
  obtain ⟨_,b,eq,_⟩ := physical ok check pos
  rw [eq] at source
  exact BudgetProjection.transcript s f h _ sl seen (GkrDigestSteps.accepted ok).1 check
    ((compare_iff b _ _ _ _ _).mpr ⟨whir,source⟩)

open NativeMemoryTrials (Draw)
open FreshTrials (Reply)

private theorem ports_direct (h : Seen Key) :
    ports direct h = h.map (fun p => (p.1,lane p.2)) := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    unfold ports at *
    simp only [direct,List.filterMap_cons,Option.map_some,List.map_cons] at *
    exact congrArg (_ :: ·) ih

/-- Read depth and actual mode only. No values or output tests. -/
def Full (s : Scenario Key K) (prior : Log Key) : Log Key → Prop
  | [] => True
  | (j,_)::tail => mode s j = true ∧ s.next (visible s (tail ++ prior)) = some (j,.full) ∧
      Full s prior tail

private def view (s : Scenario Key K) (h : Log Key) := ports direct (visible s h)

private theorem view_len (s : Scenario Key K) (h : Log Key) :
    (view s h).length = h.length := by
  rw [view,ports_direct,List.length_map]
  exact (WorkView.shape ..).2

private theorem view_after (s : Scenario Key K) (z h : Log Key) :
    ∃ front, view s (z ++ h) = front ++ view s h := by
  induction z with
  | nil => exact ⟨[],rfl⟩
  | cons p z ih =>
    obtain ⟨j,v⟩ := p
    obtain ⟨front,eq⟩ := ih
    let depth := ((s.next (visible s (z ++ h))).map Prod.snd).getD .probe
    refine ⟨(j,lane (WorkView.reveal (mode s j) depth v)) :: front,?_⟩
    rw [List.cons_append,List.cons_append,← eq]
    rw [view,view,ports_direct,ports_direct]
    rfl

private def fromReply (p : Key × Reply Draw) : Port := (p.1,some p.2.2.2.2)

private theorem full_view {s : Scenario Key K} {a h : Log Key} (full : Full s a h) :
    view s (h ++ a) = h.map fromReply ++ view s a := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨j,v⟩ := p
    obtain ⟨mem,next,rest⟩ := full
    rw [List.cons_append,List.map_cons,List.cons_append,← ih rest]
    have eq : visible s ((j,v)::(h ++ a)) = (j,Visible.memory v.2)::visible s (h ++ a) := by
      change (j,WorkView.reveal (mode s j) (((s.next (visible s (h ++ a))).map Prod.snd).getD .probe) v)
        :: visible s (h ++ a) = _
      rw [mem,next]
      rfl
    rw [view,view,eq,ports_direct,ports_direct]
    rfl

private theorem reply_ports (h : Log Key) :
    h.map fromReply = (GkrReads.project GkrReads.localRoute h).map narrow := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨j,v⟩ := p
    have fst : rawLane (GkrReads.block GkrReads.localRoute j v) = v.2.2.2 := by
      funext i
      simp only [rawLane,GkrReads.block,dite_eq_left i.isLt]
    rw [List.map_cons,ih]
    change _ :: _ = narrow (j,GkrReads.block GkrReads.localRoute j v) :: _
    rw [narrow,fst]
    rfl

private theorem middle {α : Type} (a h z : List α) (len : h.length = 24) :
    window a.length (z ++ (h ++ a)) = h := by
  rw [window,List.reverse_append,List.reverse_append,List.append_assoc,
    List.drop_left' List.length_reverse,List.take_left' (by rw [List.length_reverse,len]),
    List.reverse_reverse]

/-- R7's independent eight-limb observation plus genuine full memory
access suffices. The unused parts of the reply need no check. -/
theorem observed_aligned (s : Scenario Key K) (a h z : Log Key)
    (obs : GkrDigestSteps.Observed steps h) (full : Full s a h) :
    aligned direct a.length (visible s (z ++ (h ++ a))) steps = true := by
  rw [aligned,comparePorts_iff]
  change window _ (view s _) = _
  obtain ⟨front,eq⟩ := view_after s z (h ++ a)
  rw [eq,full_view full,← view_len s a,middle _ _ _ (by rw [List.length_map,obs.1]),reply_ports]
  have only := obs.projected [] []
  rw [GkrDigestSteps.projection [] [] h obs.1] at only
  rw [only,List.map_reverse]
  rfl

/-- The old full block representation and the new visible comparator
give the same R6 projection, retaining arbitrary earlier and later
calls. The new comparator does not read auxiliary reply coordinates. -/
theorem observed_feed (ok : GkrDigestSteps.run release wire files reads steps = some (r,d,rows))
    (s : Scenario Key K) (a h z : Log Key) (obs : GkrDigestSteps.Observed steps h)
    (full : Full s a h) :
    let log := z ++ (h ++ a)
    let route := (routing direct a.length).route s
    let old := GkrDigestSteps.selectAt a.length
    ∃ t : Site r.tr.events 0, Bound r reads steps rows t ∧
      collect (routing direct a.length) (visible s log) = some rows.reverse ∧
      GkrReads.project route log = GkrReads.project old log ∧
      GkrOrigin.checkFeed (GkrReads.feed old t.pre t.cut.s) log 0 wire = true ∧
      GkrOrigin.checkFeed (GkrReads.feed route t.pre t.cut.s) log 0 wire = true := by
  obtain ⟨t,b,orig,feed⟩ := GkrDigestSteps.observed_feed ok a z h obs
  have align := observed_aligned s a h z obs full
  have hits := (collect_iff b _ _ _).mpr ((comparePorts_iff ..).mp align)
  have eq := BudgetProjection.gkr_log _ s _ _ rows rfl hits
  have yes := GkrReads.feed_from_calls t (GkrDigestSteps.bind ok).1 _ _
    (eq.trans (congrArg List.reverse b.agrees))
  exact ⟨t,b,hits,eq.trans orig.symm,feed,yes⟩

/-! What remains for an external source, in chronological order. -/

def classified (src : Source J) (h : Seen J) := (h.map Prod.fst).filterMap src

theorem ports_keys (src : Source J) (h : Seen J) :
    (ports src h).map Prod.fst = classified src h := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨j,v⟩ := p
    unfold ports classified at *
    cases e : src j <;> simp only [List.filterMap_cons,List.map_cons,e,Option.map_none,
      Option.map_some,ih]

/-- The two independent obligations at ordinal off+i. The key
projection contains no visible values. The lane is absent on a probe
or lookup, including when another visit to that same key succeeds. -/
theorem aligned_iff (src : Source J) (off : Nat) (h : Seen J) (ss : Buf) :
    aligned src off h ss = true ↔ ∀ i : Fin 24,
      (classified src h).reverse[off+i.val]? = some (keyAt ss i.val) ∧
      ((ports src h).reverse[off+i.val]?).bind Prod.snd =
        some (rawLane (outAt ss i.val)) := by
  let ps := (ports src h).reverse
  let xs := (older ss 24).map narrow
  have len : xs.length = 24 := by simp only [xs,List.length_map,older,List.length_ofFn]
  have atI (i : Fin 24) :
      xs[i.val]? = some (keyAt ss i.val,some (rawLane (outAt ss i.val))) := by
    rw [show xs = (older ss 24).map narrow from rfl,List.getElem?_map,older,List.getElem?_ofFn,
      dite_eq_left i.isLt]
    rfl
  rw [aligned,comparePorts_iff,window,recorded,List.reverse_inj,← ports_keys,← List.map_reverse]
  change (ps.drop off).take 24 = xs ↔ ∀ i : Fin 24,
    (ps.map Prod.fst)[off+i.val]? = _ ∧ (ps[off+i.val]?).bind Prod.snd = _
  constructor
  · intro eq i
    have pair := atI i
    rw [← eq,List.getElem?_take_of_lt i.isLt,List.getElem?_drop] at pair
    rw [List.getElem?_map,pair]
    exact ⟨rfl,rfl⟩
  · intro ok
    apply take_slice ps xs off len
    intro i
    obtain ⟨k,v⟩ := ok i
    rw [List.getElem?_map] at k
    rw [atI]
    cases p : ps[off+i.val]? with
    | none => rw [p] at k; contradiction
    | some q =>
      rw [p,Option.map_some,Option.some.injEq] at k
      rw [p] at v
      exact congrArg some (Prod.ext k v)

/-- Explicit missing input for the journal handoff. In particular
there is no need to provide the other six memory columns, any
unobserved table row or either residual digest word. -/
theorem handoff [DecidableEq J] (b : Bound r reads steps rows x)
    (m : J → Bool) (src : Source J) (off : Nat) (h : Seen J) (sl : WhirLocal.Packing.Slots J) :
    compareSeen m h (routing src off) sl d r.a.stream reads = true ↔
      whirCheck m h sl d = true ∧ ∀ i : Fin 24,
        (classified src h).reverse[off+i.val]? = some (keyAt steps i.val) ∧
        ((ports src h).reverse[off+i.val]?).bind Prod.snd =
          some (rawLane (outAt steps i.val)) := by
  rw [compare_iff b,aligned_iff]

/-- Even wholesale replacement of digest replies leaves the
positional schedule test unchanged. Only replay authenticates them. -/
def replaceDigest (f : Words → Words) : Action → Action
  | .digest value => .digest (f value)
  | a => a

private theorem replaced_commit (f : Words → Words) (k : Key) (xs : List Action) :
    commitAt (xs.map (replaceDigest f)) k = commitAt xs k := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases a <;> try rfl
    cases xs with
    | nil => rfl
    | cons b xs => cases b <;> rfl

theorem replace_schedule (f : Words → Words) (xs : List Action) (ss : Buf) :
    schedule (xs.map (replaceDigest f)) ss = schedule xs ss := by
  have val : TranscriptSteps.Action.inc ∘ replaceDigest f = TranscriptSteps.Action.inc := by
    funext a
    cases a <;> rfl
  have tag : ticket ∘ replaceDigest f = ticket := by
    funext a
    cases a <;> rfl
  have atI : place (xs.map (replaceDigest f)) ss = place xs ss := by
    funext i
    simp only [place,← List.map_take,← List.map_drop,List.length_map,TranscriptSteps.reads,
      List.map_map,val,List.filterMap_map,tag,replaced_commit]
    rfl
  rw [schedule,schedule,atI]

/-- Standalone client. Only the two existing replays and the
reply-independent schedule are checked. The comparison is derived. -/
def replay (release : Bool) (wire : Buf) (f : Files) (rs ss : ByteArray) :
    Option (Report × WordsRead × Past × List Action × Words) := do
  let (report,w,cs) ← GkrDigestSteps.run release wire f (bytes rs) (bytes ss)
  let (actions,t) ← TranscriptSteps.check report.a.stream rs ss
  if schedule actions (bytes ss) then some (report,w,cs,actions,t) else none

theorem replay_iff :
    replay release wire files rs ss = some (r,d,rows,as,last) ↔
      GkrDigestSteps.run release wire files (bytes rs) (bytes ss) = some (r,d,rows) ∧
      TranscriptSteps.check r.a.stream rs ss = some (as,last) ∧
      schedule as (bytes ss) = true := by
  constructor
  · intro ok
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.ite_none_right_eq_some,Option.some.injEq] at ok
    obtain ⟨a,b,c,g,u,v,t,m,e⟩ := ok
    cases e
    exact ⟨g,t,m⟩
  · rintro ⟨g,t,m⟩
    simp only [replay,g,Option.bind_eq_bind,Option.bind_some,t,m,↓reduceIte]

theorem checked (ok : replay release wire files rs ss = some (r,d,rows,as,last)) :
    (release = true → ReleaseStream.release wire files = some r) ∧
    decode (selected as) = some rows.reverse ∧
    compareGkr (selected as) r.a.stream (bytes rs) = true ∧
    ∀ (src : Source J) (off : Nat) (h : Seen J),
      collect (routing src off) h = some rows.reverse ↔
        comparePorts (window off (ports src h)) (selected as) = true := by
  obtain ⟨g,t,m⟩ := replay_iff.mp ok
  obtain ⟨_,b,eq,dec,hit,_⟩ := physical g t m
  refine ⟨fun rel => ?_,dec,hit,fun src off h => ?_⟩
  · subst release
    exact GkrDigestSteps.registered g
  · rw [collect_iff b,comparePorts_iff,eq]

#print axioms response
#print axioms tailWord
#print axioms restore
#print axioms first_six
#print axioms restore_eq
#print axioms authenticated
#print axioms Source
#print axioms count
#print axioms choose
#print axioms routing
#print axioms pre_reply
#print axioms physical_select
#print axioms selected_block
#print axioms Port
#print axioms lane
#print axioms ports
#print axioms ports_count
#print axioms window
#print axioms decode
#print axioms collect_eq
#print axioms narrow
#print axioms recorded
#print axioms recorded_eq
#print axioms collect_iff
#print axioms portWords
#print axioms comparePorts
#print axioms comparePorts_iff
#print axioms aligned
#print axioms compareGkr
#print axioms direct_comparison
#print axioms factor
#print axioms compare_iff
#print axioms ticket
#print axioms nextLane
#print axioms emitted
#print axioms emitted_keys
#print axioms direct
#print axioms commitAt
#print axioms place
#print axioms schedule
#print axioms placed
#print axioms action_at
#print axioms direct_at
#print axioms before_digest
#print axioms source_words
#print axioms selected
#print axioms action_window
#print axioms physical
#print axioms journal
#print axioms linked
#print axioms Full
#print axioms observed_aligned
#print axioms observed_feed
#print axioms classified
#print axioms ports_keys
#print axioms aligned_iff
#print axioms handoff
#print axioms replaceDigest
#print axioms replace_schedule
#print axioms replay
#print axioms replay_iff
#print axioms checked

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrVisible
end
