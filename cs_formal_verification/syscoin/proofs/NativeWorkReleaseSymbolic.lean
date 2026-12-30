import NativeWorkReleaseCensus
import NativeWorkReleaseCoverageCount
import NativeWorkReleaseDebits
import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkLocalPrices
import NativeWorkReceiptCoverage
import NativeWorkReleaseReadback
import NativeWorkView

/-!
FF09 v33, symbolic stopped-worker pricing. The outer index always stays
the original coin. A probe simulation is a query to the registered
transition function in the ideal product. It is never evidence of a
physical attempt. In particular it is independent of the reported return.

The negative tests allow unrestricted extra flags. Positive certificates
bind that callback to explicit code and use the active register selection.
Only the finite projection at an exported root needs admission evidence.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseSymbolic

open Finset QueryOracle FreshTrials WorkView WorkStops.CPU WorkStops.CPU.Bridge
open NativeMemoryTrials (space Draw)
open NativeChain (Digest)
open FixedExecution (App Bound Engine driver selection)
open FixedInputs (Selection Program)
open LocalPrices (Tag Assignment tagAt lookupCell)
open WhirLocal.Packing (cell)
open ReleaseDebits (Code code registered)
open ReleaseCensus (Inputs Study TableRow History Target)
open ReleaseCoverageCount (Pick Event atKey bodyAt)
open Ledger.NativeReceiptBudget.Machine (Input)
open scoped Classical

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak V33.NativeRoute.Release.output ReleaseReadback.model
  RetainedEpilogue.Unified.Statement.hash GuestPublication.replay
  GuestPublication.publication ReleaseStream.check

variable {U B K A W S C T D : Type}

/-! ## Probe paths in the original product -/

abbrev WordsAt := Request → Fin NativeSampler.limit

/-- A bounded executable evaluation. A repeated key gets the
same word. Exceeding the search bound or reaching a full read yields
no certificate. In particular a cut in the middle is not a stop. -/
def scan (next : Caller Request) (w : WordsAt) : Nat → Seen Request → Option (Seen Request)
  | 0,h => if (next h).isNone then some h else none
  | n+1,h =>
    match next h with
    | none => some h
    | some (_, .full) => none
    | some (j, .probe) => scan next w n ((j,.word (w j).val) :: h)

theorem scan_sound (next : Caller Request) (w : WordsAt)
    (read : Request → Read → Visible)
    (word : ∀ j, read j .probe = .word (w j).val)
    (n q : Nat) (h v : Seen Request) (enough : n ≤ q)
    (ok : scan next w n h = some v) :
    play next read q h = v ∧ v.filterMap ReleaseDebits.readCode = h.filterMap ReleaseDebits.readCode := by
  induction n generalizing q h with
  | zero =>
    rw [scan] at ok
    cases step : next h with
    | some p => rw [step] at ok; cases ok
    | none =>
      rw [step] at ok
      have eq : h = v := Option.some.inj ok
      subst v
      cases q with
      | zero => exact ⟨rfl,rfl⟩
      | succ q => rw [play,step]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [scan] at ok
      rw [play]
      cases step : next h with
      | none =>
        rw [step] at ok
        have eq : h = v := Option.some.inj ok
        subst v
        exact ⟨rfl,rfl⟩
      | some p =>
        obtain ⟨j,r⟩ := p
        rw [step] at ok
        cases r with
        | full => cases ok
        | probe =>
          have recStep := ih q ((j,.word (w j).val) :: h) (Nat.le_of_succ_le_succ enough) ok
          change play next read q ((j,read j .probe) :: h) = v ∧ _
          rw [word]
          exact recStep

/-- Change only the work coordinate in the active factor. The rest
of each answer is arbitrary, including all inactive raw coordinates. -/
noncomputable def withWord (s : Scenario Request K) (g : TableRow) (w : WordsAt) : TableRow :=
  fun j =>
    if mode s j then
      cell.symm ((cell (g j)).1,⟨(w j).val,by
        have range := (w j).isLt
        unfold NativeSampler.limit at range
        exact range⟩,(cell (g j)).2.2)
    else lookupCell.symm ((lookupCell (g j)).1,w j,(lookupCell (g j)).2.2)

theorem word_at (s : Scenario Request K) (g : TableRow) (w : WordsAt) (j : Request) :
    ReleaseCoverageCount.answer s (withWord s g w) j .probe = .word (w j).val := by
  cases e : mode s j <;>
    simp only [ReleaseCoverageCount.answer,withWord,e,WorkView.reveal] <;> rfl

structure Search where
  words : WordsAt
  depth : Nat

section Probes
variable (b : Bound U) (m : Engine B K A)
local notation "prog" => OuterSource.program b m
local notation "sel" => selection b
local notation "sc" => FixedInputs.stopped sel prog
local notation "drv" => driver b.app m

def explore (r : Search) : Option (Seen Request) :=
  if r.depth ≤ m.count * 2^64 then scan (FixedExecution.askNext drv) r.words r.depth []
  else none

theorem explore_stop (r : Search) (v : Seen Request) (ok : explore b m r = some v)
    (g : TableRow) :
    visible sc (trace sc (withWord sc g r.words)) = v ∧
    v.filterMap ReleaseDebits.readCode = [] := by
  unfold explore at ok
  split at ok
  · rename_i lim
    rw [ReleaseCensus.next_eq b m] at ok
    rw [ReleaseCoverageCount.played]
    exact scan_sound (sc).next r.words _ (word_at sc g r.words)
      r.depth (sc).fuel [] v lim ok
  · cases ok

/-- A first request really occurs in every terminal log, on either
read depth. It cannot disappear after a retry, rejection or quota stop. -/
theorem first_read (j : Request) (r : Read)
    (first : FixedExecution.askNext drv [] = some (j,r)) (g : TableRow) :
    ReleaseCensus.readHere (fun _ => j) (trace sc g) = true := by
  have live : 0 < m.count := by
    by_contra no
    have z : m.count = 0 := by omega
    have idle : (FixedExecution.atView drv []).read = none := by
      change (FixedExecution.inspect drv m.count [] []).read = none
      rw [z]
      rfl
    unfold FixedExecution.askNext at first
    split at first
    · rw [idle] at first; cases first
    · cases first
  have fuel : 0 < (sc).fuel := Nat.mul_pos live (by decide : 0 < (2 : Nat)^64)
  have start : (sc).next [] = some (j,r) := (congrFun (ReleaseCensus.next_eq b m).symm []).trans first
  rw [ReleaseCensus.readHere,decide_eq_true_eq,ReleaseCensus.address_seen]
  rw [← (WorkView.shape (mode sc) (sc).next (trace sc g)).1]
  change j ∈ (visible sc (trace sc g)).map Prod.fst
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt fuel)
  rw [ReleaseCoverageCount.played,hn,WorkView.play,start]
  let a := ReleaseCoverageCount.answer sc g
  exact List.mem_map.mpr ⟨(j,a j r),
    ReleaseCoverageCount.retained (sc).next a n [(j,a j r)] _ (List.mem_cons_self ..),rfl⟩

end Probes

/-! ## Only visible exports matter for transfer and the anchored check -/

section Exports
variable (b : Bound U) (m : Engine B K A) (valid : Digest → Prop)
  (bits : Nat) (fallback : Adapter.Reader)
local notation "sel" => selection b
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped sel prog

def output (x : Option B) : Input K :=
  FixedInputs.install sel (m.exportProof (x.map (FixedExecution.finalize b.app)))

theorem output_eq (h : History) :
    LocalPrices.chosenOutput sel prog h = output b m (bodyAt b m (visible sc h)) :=
  (FixedExecution.handoff b (driver b.app m) (visible sc h)).2.2

/-- Check the returned pair and all four meter registers as
structured values. The two digest lists preserve register order. -/
def sameReceipt (x y : NativeChain.Receipt) : Bool :=
  decide (List.ofFn x.statement = List.ofFn y.statement ∧
    List.ofFn x.digest = List.ofFn y.digest ∧ x.wire = y.wire)

theorem sameReceipt_iff (x y : NativeChain.Receipt) : sameReceipt x y = true ↔ x = y := by
  cases x
  cases y
  simp only [sameReceipt,decide_eq_true_eq,List.ofFn_inj,NativeChain.Receipt.mk.injEq]

def lanes (x : NativeChain.Image) :=
  [List.ofFn x.app,List.ofFn x.unrolled,List.ofFn x.moreUnrolled,List.ofFn x.bridge,
   List.ofFn x.unified,List.ofFn x.firstCompression,List.ofFn x.moreCompression,
   List.ofFn x.finalCompression]

theorem lanes_iff (x y : NativeChain.Image) : lanes x = lanes y ↔ x = y := by
  cases x
  cases y
  simp only [lanes,List.cons.injEq,List.ofFn_inj,eq_self,and_true,NativeChain.Image.mk.injEq]

/-- Finite pairwise image comparison, including the pinned image.
No statement about the hash away from this particular list. -/
def binds (c : NativeChain.Checks) (xs : List NativeChain.Image) : Bool :=
  xs.all fun i => xs.all fun j =>
    decide (List.ofFn (c.hash i) = List.ofFn (c.hash j) → lanes i = lanes j)

theorem binds_iff (c : NativeChain.Checks) (xs : List NativeChain.Image) :
    binds c xs = true ↔ NativeChain.Binds c xs := by
  simp only [binds,List.all_eq_true,decide_eq_true_eq,List.ofFn_inj,lanes_iff,NativeChain.Binds]

open Ledger.NativeReceiptBudget (checks)
open Ledger.NativeReceiptBudget.Machine (trial)

def fields (x : Input K) : Bool :=
  let v := ReleaseReadback.model valid
  let t := trial v x
  let xs := v.image :: NativeChain.images t.projected 10 t.root
  sameReceipt (t.projected.receipt t.root) t.record.answer &&
    (decide (20 < xs.length) || binds (checks v t) xs)

def admission (x : Input K) : Prop := x.projected.admitted x.root

def accepted (x : Option B) : Prop :=
  ReleaseCoverageCount.acceptsBody b m bits fallback x = true ∧
    admission (output b m x) ∧ fields valid (output b m x) = true

theorem fields_iff (x : Input K) :
    fields valid x = true ↔
      let v := ReleaseReadback.model valid
      let t := trial v x
      let xs := v.image :: NativeChain.images t.projected 10 t.root
      t.projected.receipt t.root = t.record.answer ∧
      (xs.length ≤ 20 → NativeChain.Binds (checks v t) xs) := by
  simp only [fields,Bool.and_eq_true,sameReceipt_iff,Bool.or_eq_true,
    decide_eq_true_eq,binds_iff]
  exact and_congr_right fun _ => by
    constructor
    · rintro (long | good) short
      · exact (Nat.not_le_of_gt long short).elim
      · exact good
    · intro yes
      by_cases le : ((ReleaseReadback.model valid).image ::
          NativeChain.images x.projected 10 x.root).length ≤ 20
      · exact Or.inr (yes le)
      · exact Or.inl (Nat.lt_of_not_ge le)

theorem accepted_iff (h : History) :
    accepted b m valid bits fallback (bodyAt b m (visible sc h)) ↔
      LocalPrices.wireOK sel prog bits fallback h ∧
        LocalPrices.anchored sel prog valid bits fallback h := by
  have wire : LocalPrices.wireOK sel prog bits fallback h ↔
      ReleaseCoverageCount.acceptsBody b m bits fallback (bodyAt b m (visible sc h)) = true :=
    ReleaseCoverageCount.wire_at b m bits fallback h
  rw [accepted,← wire,fields_iff]
  have out := output_eq b m h
  rw [← out]
  constructor
  · rintro ⟨pass,adm,link,bind⟩
    exact ⟨pass,adm,link,Or.inl pass,bind⟩
  · rintro ⟨pass,adm,link,_,bind⟩
    exact ⟨pass,adm,link,bind⟩


/-- A failure of any tested field on an indexed export forces a tag
on every lift. Even a raw extra callback that inspects unused fields
can only redirect the charge, never erase all three alternatives. -/
theorem mandatory (a : Assignment) (width : 32 ≤ bits) (reg : registered sel = true)
    (f : TableRow)
    (bad : ¬ accepted b m valid bits fallback (bodyAt b m (visible sc (trace sc f)))) :
    ∃ j, tagAt sc f j ∈ ReleaseCensus.unionTags b m valid a bits fallback := by
  let h := trace sc f
  have idx := (ReleaseDebits.registered_iff sel).mp reg
  by_cases pass : LocalPrices.wireOK sel prog bits fallback h
  · cases flag : (prog).extra h with
    | true =>
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _
        (ReleaseCoverageCount.chosen sc a.extraPick (fun t => (prog).extra t = true) f flag))⟩
    | false =>
      let x := LocalPrices.chosenOutput sel prog h
      have wire : V33.NativeRoute.Release.output bits fallback x.wire =
          some (V33.Guest.queryBytes x.batch) := by
        rw [show x.batch = (sel).batch from (LocalPrices.fixed_public sel prog valid h).2.1]
        exact pass
      have good := ReleaseReadback.checked_output valid (x := x) (fallback := fallback) width wire
      have need : LocalPrices.boundaryCheck sel prog valid bits fallback h :=
        ⟨flag,idx,ReturnBridge.carrier_of_pass (ReleaseReadback.deployment valid width) good.1,
          fun link => bad ((accepted_iff b m valid bits fallback h).mpr ⟨pass,link⟩)⟩
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _
        (ReleaseCoverageCount.chosen sc a.boundaryPick
          (LocalPrices.boundaryCheck sel prog valid bits fallback) f need))⟩
  · exact ⟨_,Finset.mem_union_right _ (ReleaseCoverageCount.chosen sc a.transferPick
      (LocalPrices.transportCheck sel prog bits fallback) f ⟨idx,pass⟩)⟩

theorem probe_floor (a : Assignment) (width : 32 ≤ bits) (reg : registered sel = true)
    (r : Search) (v : Seen Request) (ok : explore b m r = some v)
    (bad : ¬ accepted b m valid bits fallback (bodyAt b m v)) :
    2^192 ≤ (ReleaseCensus.unionTags b m valid a bits fallback).card := by
  let g := withWord sc a.initial r.words
  obtain ⟨seen,bare⟩ := explore_stop b m r v ok a.initial
  have hit (f : TableRow) (same : visible sc (trace sc f) = visible sc (trace sc g)) :
      ∃ j, tagAt sc f j ∈ ReleaseCensus.unionTags b m valid a bits fallback := by
    apply mandatory b m valid bits fallback a width reg f
    rw [same.trans seen]
    exact bad
  rcases ReleaseCoverageCount.full_or_large sc g _ hit with shown | large
  · obtain ⟨_,_,row⟩ := shown
    have eq : visible sc (trace sc g) = v := seen
    rw [eq,bare] at row
    cases row
  · exact large

/-- A wire failure alone suffices for the entire bound in transfer.
This form does not inspect any boundary predicate or extra callback. -/
theorem transfer_floor (a : Assignment) (reg : registered sel = true)
    (r : Search) (v : Seen Request) (ok : explore b m r = some v)
    (bad : ReleaseCoverageCount.acceptsBody b m bits fallback (bodyAt b m v) ≠ true) :
    let z := LocalPrices.transferTags sel prog a bits fallback
    2^192 ≤ z.card ∧ 2^177 ≤ ReceiptCoverage.tagUnits z.card ∧
      ∀ paid : Finset Code, 2^192 - paid.card ≤ (ReleaseDebits.missing z paid).card := by
  let g := withWord sc a.initial r.words
  obtain ⟨seen,bare⟩ := explore_stop b m r v ok a.initial
  have eq : visible sc (trace sc g) = v := seen
  apply ReleaseCoverageCount.probe_transfer sel prog a bits fallback g
  · refine ⟨(ReleaseDebits.registered_iff sel).mp reg,?_⟩
    intro pass
    apply bad
    rw [← eq]
    exact (ReleaseCoverageCount.wire_at b m bits fallback _).mp pass
  · rw [eq]
    exact bare

/-- A command path is inspected at the actual publication point.
The only possible nonempty exports are successful, converged loop
products of a reached .prove command with the original App ID. -/
theorem issued_body (v : Seen Request) (x : B) (yes : bodyAt b m v = some x) :
    ∃ pre child y endpoint,
      FixedExecution.Reached (driver b.app m) pre ∧ .prove ∈ m.code pre ∧
      m.prove pre (FixedExecution.request b.app m.fsv (.loop 0 none child)) =
        some (y,some endpoint) ∧
      y.machines = 1 ∧ y.delegations = 1 ∧ y.body = x := by
  obtain ⟨pre,path,_,eq,src⟩ := ReleaseCoverageCount.reached_body b m v
  obtain ⟨r,rs,fs,_,_,_,_,child,task,body,ma,de⟩ := src x (eq.symm.trans yes)
  have mem : r ∈ (FixedExecution.pipeline b.app m pre).frames := by
    rw [fs]
    exact List.mem_cons_self ..
  obtain ⟨p,_,_,reach,cmd,got⟩ := GuestPublication.issued path mem
  rw [task] at got
  exact ⟨p,child,r.product,r.endpoint,reach,cmd,got,ma,de,body⟩

/-- Structural alternatives on the command source or loop backend.
The second clause only inspects the result of a single backend call.
Neither alternative quantifies over oracle tables or terminal outputs. -/
def Source (xs : List B) : Prop :=
  (∀ pre, FixedExecution.Op.prove ∉ m.code pre) ∨
  (∀ pre child y endpoint,
    m.prove pre (FixedExecution.request b.app m.fsv (.loop 0 none child)) =
      some (y,some endpoint) → y.machines = 1 → y.delegations = 1 → y.body ∈ xs)

theorem in_catalog (xs : List B) (src : Source b m xs) (v : Seen Request) :
    bodyAt b m v ∈ none :: xs.map some := by
  cases eq : bodyAt b m v with
  | none => exact List.mem_cons_self ..
  | some x =>
    obtain ⟨pre,child,y,endpoint,_,cmd,got,ma,de,body⟩ := issued_body b m v x eq
    rcases src with off | bounded
    · exact (off pre cmd).elim
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨y.body,bounded pre child y endpoint got ma de,congrArg some body⟩)

/-- Registration is checked first. A missing index discharges exactly
the two gated channels. The raw extra channel remains independent. -/
def testExports (xs : List B) : Bool :=
  !registered sel || (none :: xs.map some).all fun x =>
    ReleaseCoverageCount.acceptsBody b m bits fallback x && fields valid (output b m x)

/-- Projection.admitted is a Prop in the pin. Its evidence is needed
only at the roots of the finitely many indexed exports. -/
def Roots (xs : List B) : Prop :=
  registered sel = true → ∀ x ∈ none :: xs.map some, admission (output b m x)

private theorem tags_empty (s : Scenario Request K) (pick : Pick) (event : Event)
    (off : ∀ f : TableRow, ¬ event (trace s f)) :
    LocalPrices.tags s pick event = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  have mem : code u ∈ (LocalPrices.tags s pick event).image code :=
    Finset.mem_image.mpr ⟨u,hu,rfl⟩
  obtain ⟨f,yes,_⟩ := (ReleaseCoverageCount.mem_codes s pick event _).mp mem
  exact off f yes

theorem clean_channels (a : Assignment) (xs : List B)
    (src : registered sel = true → Source b m xs) (roots : Roots b m xs)
    (ok : testExports b m valid bits fallback xs = true) :
    LocalPrices.boundaryTags sel prog valid a bits fallback = ∅ ∧
    LocalPrices.transferTags sel prog a bits fallback = ∅ := by
  have safe (reg : registered sel = true) (h : History) :
      LocalPrices.wireOK sel prog bits fallback h ∧
        LocalPrices.anchored sel prog valid bits fallback h := by
    have mem := in_catalog b m xs (src reg) (visible sc h)
    have check := ok
    rw [testExports,reg] at check
    have all : (none :: xs.map some).all (fun x =>
        ReleaseCoverageCount.acceptsBody b m bits fallback x && fields valid (output b m x)) =
        true := check
    have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)
    exact (accepted_iff b m valid bits fallback h).mp ⟨row.1,roots reg _ mem,row.2⟩
  constructor
  · apply tags_empty sc a.boundaryPick (LocalPrices.boundaryCheck sel prog valid bits fallback)
    intro f bad
    exact bad.2.2.2 (safe ((ReleaseDebits.registered_iff sel).mpr bad.2.1) _).2
  · apply tags_empty sc a.transferPick (LocalPrices.transportCheck sel prog bits fallback)
    intro f bad
    exact bad.2 (safe ((ReleaseDebits.registered_iff sel).mpr bad.1) _).1

end Exports


/-! ## Symbolic count for finite predicates on the raw active name

The list below is part of a possible definition of the worker callback.
It is not a sample of runs or a user-supplied residual cardinality. The
theorems require binding the actual callback, and for the upper estimate
the actual selector, to that code. The disabled case is checked by its
definition even if the command path never opens a job. -/

def mark (mem : Bool) (j : Request) (x : Reply Draw) : Code :=
  if mem then (ReleaseDebits.address j,true,x.2.1,NativeSampler.words x.2.2.2)
  else (ReleaseDebits.address j,false,x.1.1,x.1.2.1)

def codes (mem : Bool) (j : Request) (xs : List (Answer space)) : Finset Code :=
  (xs.map fun x => mark mem j x.val).toFinset

def watch (mem : Bool) (j : Request) (xs : List (Answer space)) (h : History) : Bool :=
  h.any fun u => decide (ReleaseDebits.address u.1 = ReleaseDebits.address j ∧
    mark mem j u.2 ∈ codes mem j xs)

inductive Rule where
  | disabled
  | listed (j : Request) (xs : List (Answer space))

def Rule.bound (m : Engine B K A) (a : Assignment) : Rule → Prop
  | .disabled => m.extra = fun _ => false
  | .listed j xs =>
    m.extra = watch (ReleaseCensus.memoryMode m j) j xs ∧ a.extraPick = fun _ => j

def Rule.price (m : Engine B K A) : Rule → Nat
  | .disabled => 0
  | .listed j xs => (codes (ReleaseCensus.memoryMode m j) j xs).card

section Flags
variable (b : Bound U) (m : Engine B K A) (a : Assignment)
local notation "sel" => selection b
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped sel prog
local notation "extraSet" => LocalPrices.extraTags sel prog a

theorem watch_iff (g : TableRow) (mem : Bool) (j : Request) (xs : List (Answer space)) :
    watch mem j xs (trace sc g) = true ↔
      j ∈ (trace sc g).map Prod.fst ∧ mark mem j (g j).val ∈ codes mem j xs := by
  have recorded : Procedure.records (fun i => (g i).val) (trace sc g) :=
    Procedure.recorded (ask sc) (fun i => (g i).val) (sc).fuel [] (by simp [Procedure.records])
  rw [watch,List.any_eq_true]
  constructor
  · rintro ⟨⟨k,x⟩,row,yes⟩
    have hit : ReleaseDebits.address k = ReleaseDebits.address j ∧
        mark mem j x ∈ codes mem j xs := of_decide_eq_true yes
    have eq : k = j := ReleaseDebits.address_inj hit.1
    subst k
    have same : (g j).val = x := recorded _ row
    refine ⟨List.mem_map.mpr ⟨(j,x),row,rfl⟩,?_⟩
    rw [same]
    exact hit.2
  · rintro ⟨seen,hit⟩
    obtain ⟨⟨k,x⟩,row,eq⟩ := List.mem_map.mp seen
    change k = j at eq
    subst k
    have same : (g j).val = x := recorded _ row
    refine ⟨(j,x),row,decide_eq_true ?_⟩
    exact ⟨rfl,show mark mem j x ∈ codes mem j xs from same ▸ hit⟩

theorem listed_subset (j : Request) (xs : List (Answer space))
    (src : Rule.bound m a (.listed j xs)) :
    (extraSet).image code ⊆ codes (ReleaseCensus.memoryMode m j) j xs := by
  intro u hu
  obtain ⟨g,yes,eq⟩ := (ReleaseCoverageCount.mem_codes sc a.extraPick
    (fun h => (prog).extra h = true) u).mp hu
  change m.extra (trace sc g) = true at yes
  rw [src.1] at yes
  rw [src.2] at eq
  rw [← eq]
  change code (tagAt sc g j) ∈ _
  rw [← ReleaseCensus.cell_eq b m]
  exact ((watch_iff b m g _ j xs).mp yes).2

theorem extra_bound (rule : Rule) (src : Rule.bound m a rule) :
    (extraSet).card ≤ Rule.price m rule := by
  cases rule with
  | disabled =>
    have off : m.extra = fun _ => false := src
    have z : extraSet = ∅ := by
      apply tags_empty sc a.extraPick (fun h => (prog).extra h = true)
      intro f yes
      change m.extra (trace sc f) = true at yes
      rw [off] at yes
      exact Bool.false_ne_true yes
    rw [z,Finset.card_empty]
    exact Nat.zero_le _
  | listed j xs =>
    have upper := Finset.card_le_card (listed_subset b m a j xs src)
    rw [Finset.card_image_of_injective _ ReleaseDebits.code_inj] at upper
    exact upper

/-- Each projected name costs at most once, irrespective of the number
of attempts and duplicates. A first read makes every listed name possible.
The arbitrary non-active coordinates do not constrain this construction. -/
theorem listed_exact (j : Request) (xs : List (Answer space)) (r : Read)
    (first : FixedExecution.askNext (driver b.app m) [] = some (j,r))
    (src : Rule.bound m a (.listed j xs)) :
    (extraSet).image code = codes (ReleaseCensus.memoryMode m j) j xs := by
  ext u
  constructor
  · exact fun hu => listed_subset b m a j xs src hu
  intro hu
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  let g : TableRow := fun _ => x
  have here := first_read b m j r first g
  rw [ReleaseCensus.readHere,decide_eq_true_eq,ReleaseCensus.address_seen] at here
  apply (ReleaseCoverageCount.mem_codes sc a.extraPick (fun h => (prog).extra h = true) u).mpr
  refine ⟨g,?_,?_⟩
  · change m.extra (trace sc g) = true
    rw [src.1,watch_iff]
    exact ⟨here,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,mem,rfl⟩)⟩
  · rw [src.2]
    change code (tagAt sc g j) = u
    rw [← ReleaseCensus.cell_eq b m]
    exact eq

/-- A single declared raw match costs exactly one name even if the
first read is a probe. Its hidden lane is not supplied by the probe. -/
theorem singleton_price (j : Request) (x : Answer space) (r : Read)
    (first : FixedExecution.askNext (driver b.app m) [] = some (j,r))
    (src : Rule.bound m a (.listed j [x])) :
    ReleaseCoverageCount.count sc a.extraPick (fun h => (prog).extra h = true) = 1 ∧
    ReceiptCoverage.tagUnits (extraSet).card = 1 := by
  have size : (extraSet).card = 1 := by
    rw [← Finset.card_image_of_injective (extraSet) ReleaseDebits.code_inj,
      listed_exact b m a j [x] r first src]
    simp [codes]
  rw [ReleaseCoverageCount.count_eq sc a.extraPick (fun h => (prog).extra h = true) a.initial]
  change (extraSet).card = 1 ∧ _
  rw [size]
  decide

end Flags

/-! ## The selected transfer key when the selector sees the caller view -/

abbrev VisiblePick := Seen Request → Request

/-- A selector may read the entire visible history. If its key has
only probes (or no occurrence), changing that one cell leaves the chosen
key fixed, even when unrelated full reads are present. -/
theorem selected_floor (s : Scenario Request K) (p : Pick) (q : VisiblePick)
    (bind : p = fun h => q (visible s h)) (event : Event)
    (g : TableRow) (yes : event (trace s g))
    (stable : ∀ h k, visible s h = visible s k → event k → event h)
    (no : let j := q (visible s (trace s g))
          (j,ReleaseCoverageCount.answer s g j .full) ∉ visible s (trace s g)) :
    2^192 ≤ (LocalPrices.tags s p event).card := by
  let j := q (visible s (trace s g))
  apply ReleaseCoverageCount.probe_size s j (g j)
  intro x same
  let f : TableRow := fun k => if k = j then x else g k
  have atJ : f j = x := ite_eq_left (rfl : j = j)
  have eq : visible s (trace s f) = visible s (trace s g) := by
    rw [ReleaseCoverageCount.played,ReleaseCoverageCount.played]
    apply ReleaseCoverageCount.same_play
    intro k d mem
    by_cases e : k = j
    · subst k
      cases d with
      | probe =>
        unfold ReleaseCoverageCount.answer
        rw [atJ]
        exact same
      | full =>
        rw [← ReleaseCoverageCount.played s g] at mem
        exact (no mem).elim
    · have other : f k = g k := ite_eq_right e
      unfold ReleaseCoverageCount.answer
      rw [other]
  have sel : p (trace s f) = j := by
    rw [bind]
    change q (visible s (trace s f)) = j
    rw [eq]
  have paid := ReleaseCoverageCount.chosen s p event f (stable _ _ eq yes)
  rw [sel] at paid
  change atKey s j (f j) ∈ LocalPrices.tags s p event at paid
  rw [atJ] at paid
  exact paid

/-- Test the physical key, not equality of a word or the existence
of some full read elsewhere in the journal. -/
def hasFull (v : Seen Request) (j : Request) : Bool :=
  (v.filterMap ReleaseDebits.readCode).any fun u => decide (u.1 = ReleaseDebits.address j)

theorem hasFull_of_row (s : Scenario Request K) (g : TableRow) (j : Request)
    (mem : (j,ReleaseCoverageCount.answer s g j .full) ∈ visible s (trace s g)) :
    hasFull (visible s (trace s g)) j = true := by
  have row : ReleaseDebits.readCode (j,ReleaseCoverageCount.answer s g j .full) =
      some (code (tagAt s g j)) := by
    cases e : mode s j <;> simp only [ReleaseCoverageCount.answer,WorkView.reveal,
      ReleaseDebits.readCode,tagAt,e] <;> rfl
  rw [hasFull,List.any_eq_true]
  refine ⟨code (tagAt s g j),List.mem_filterMap.mpr ⟨_,mem,row⟩,decide_eq_true ?_⟩
  change ReleaseDebits.address (tagAt s g j).1 = _
  exact congrArg ReleaseDebits.address (ReleaseCoverageCount.key_eq s j (g j))

section Selected
variable (b : Bound U) (m : Engine B K A) (rs : BudgetProjection.Journal)
  (bits : Nat) (fallback : Adapter.Reader)
local notation "sel" => selection b
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped sel prog

private theorem neg_flag (z : Bool) : (!z) = true ↔ z = false := by cases z <;> decide

def selectedVeto (q : VisiblePick) : Bool :=
  ReleaseDebits.confirm sel prog rs && (registered sel &&
    (!ReleaseDebits.wire sel prog rs bits fallback &&
      !hasFull (Chronology.seen rs) (q (Chronology.seen rs))))

theorem selected_large (a : Assignment) (q : VisiblePick)
    (bind : a.transferPick = fun h => q (ReleaseCensus.view b m h))
    (hit : selectedVeto b m rs bits fallback q = true) :
    2^192 ≤ (LocalPrices.transferTags sel prog a bits fallback).card := by
  simp only [selectedVeto,Bool.and_eq_true,neg_flag] at hit
  obtain ⟨confirm,reg,fail,miss⟩ := hit
  let pad : Request → Raw := fun j => (fun _ => j.1,j.1,j.1)
  let g := FixedInputs.fixedVector sel prog 0 pad
  have seen : visible sc (trace sc g) = Chronology.seen rs :=
    (ReleaseDebits.confirmed_jobs sel prog rs confirm 0 pad).1
  have pick : a.transferPick = fun h => q (visible sc h) := by
    rw [bind]
    funext h
    rw [ReleaseCensus.view_eq]
  apply selected_floor sc a.transferPick q pick
    (LocalPrices.transportCheck sel prog bits fallback) g
  · refine ⟨(ReleaseDebits.registered_iff sel).mp reg,fun yes => ?_⟩
    have good := (ReleaseDebits.wire_iff sel prog rs bits fallback _ seen).mpr yes
    exact Bool.false_ne_true (fail.symm.trans good)
  · intro h k eq bad
    refine ⟨bad.1,fun yes => bad.2 ?_⟩
    unfold LocalPrices.wireOK at yes ⊢
    rw [← ReleaseCoverageCount.same_output sel prog eq]
    exact yes
  · intro j mem
    have full := hasFull_of_row sc g j mem
    unfold j at full
    rw [seen] at full
    exact Bool.false_ne_true (miss.symm.trans full)

end Selected


/-! ## Original-population price and exclusions -/

structure Plan (B : Type) where
  bodies : List B
  rule : Rule

section Population
variable (d : Inputs C T U B K A D) (cs : Finset C)
  (a : C → Assignment) (valid : Digest → Prop) (plan : C → Plan B)
local notation "bb" => d.boundAt
local notation "mm" => d.engineAt

/-- Only the choices field enters Target or actual. Use the already
supplied initial row for the unused field of the existing interface.
There is no test of its completeness, weight or terminal output. -/
def study : Study C := ⟨a,fun c => ReleaseCensus.single (a c).initial⟩

def linked : Prop :=
  ∀ c ∈ cs, Rule.bound (mm c) (a c) (plan c).rule ∧
    (registered (selection (bb c)) = true → Source (bb c) (mm c) (plan c).bodies) ∧
    Roots (bb c) (mm c) (plan c).bodies

def exportCheck : Bool :=
  decide ((cs.filter fun c =>
    testExports (bb c) (mm c) valid d.bits d.fallback (plan c).bodies = false).card = 0)

def prices (c : C) : ReleaseDebits.Counts :=
  ⟨Rule.price (mm c) (plan c).rule,0,0⟩

theorem price_upper (link : linked d cs a plan) (ok : exportCheck d cs valid plan = true) :
    ReleaseCoverageCount.debit d.family valid cs a d.bits d.fallback ≤
      ReleaseCensus.cost cs (prices d plan) := by
  have exactCost := ReleaseCensus.cost_eq d (study a) valid cs
  change ReleaseCensus.cost cs (ReleaseCensus.actual d (study a) valid) =
    ReleaseCoverageCount.debit d.family valid cs a d.bits d.fallback at exactCost
  rw [← exactCost]
  rw [exportCheck,decide_eq_true_eq,Finset.card_eq_zero,Finset.filter_eq_empty_iff] at ok
  apply ReleaseCensus.cost_mono
  intro c hc
  let b := bb c
  let m := mm c
  let i := selection b
  let p := OuterSource.program b m
  have yes : testExports b m valid d.bits d.fallback (plan c).bodies = true := by
    by_contra no
    exact ok hc (Bool.eq_false_iff.mpr no)
  obtain ⟨src,handlers,adm⟩ := link c hc
  obtain ⟨y,z⟩ := clean_channels b m valid d.bits d.fallback (a c)
    (plan c).bodies handlers adm yes
  change (LocalPrices.extraTags i p (a c)).card ≤ Rule.price m (plan c).rule ∧
    (LocalPrices.boundaryTags i p valid (a c) d.bits d.fallback).card ≤ 0 ∧
    (LocalPrices.transferTags i p (a c) d.bits d.fallback).card ≤ 0
  rw [y,z,Finset.card_empty]
  exact ⟨extra_bound b m (a c) (plan c).rule src,le_rfl,le_rfl⟩

/-- A successful probe-only stop permits this test even when the
independent report is absent. A timeout is inconclusive. -/
def obstruction (r : Search) (c : C) : Bool :=
  let b := bb c
  let m := mm c
  match explore b m r with
  | none => false
  | some v =>
    let x := bodyAt b m v
    registered (selection b) &&
      !(ReleaseCoverageCount.acceptsBody b m d.bits d.fallback x && fields valid (output b m x))

variable [DecidableEq U]

def certify : Bool :=
  decide (32 ≤ d.bits) && (exportCheck d cs valid plan &&
    ReleaseCensus.within cs.card (ReleaseCensus.faults d cs).card
      (ReleaseCensus.cost cs (prices d plan)))

theorem certify_sound (link : linked d cs a plan) (ok : certify d cs valid plan = true) :
    cs.Nonempty ∧ Target d (study a) cs valid := by
  rw [certify,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,ReleaseCensus.within_iff] at ok
  obtain ⟨width,checked,live,paid⟩ := ok
  exact ⟨Finset.card_pos.mp live,(ReleaseCensus.target_eq d (study a) cs valid width).mpr
    (ReceiptCoverage.countsFit_mono le_rfl (price_upper d cs a valid plan link checked) paid)⟩

/-- Same archive, independent reports, review positions, selections and
denominator as the registered theorem. No assumption on the debit. -/
theorem receipt (link : linked d cs a plan) (ok : certify d cs valid plan = true) :
    0 < cs.card ∧
      (cs.filter fun c => Ledger.NativeReceiptBudget.wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation (bb c).guest (d.result c))).card * 2^140 ≤
        cs.card := by
  obtain ⟨live,paid⟩ := certify_sound d cs a valid plan link ok
  exact ReleaseCoverageCount.receipt d.labels d.jobs d.build d.obs d.slot d.bits
    d.fallback d.raw d.result d.commands cs valid a live paid

private theorem under_cap (width : 32 ≤ d.bits) (paid : Target d (study a) cs valid)
    (c : C) (hc : c ∈ cs) :
    let i := selection (bb c)
    let p := OuterSource.program (bb c) (mm c)
    let x := LocalPrices.extraTags i p (a c)
    let y := LocalPrices.boundaryTags i p valid (a c) d.bits d.fallback
    let z := LocalPrices.transferTags i p (a c) d.bits d.fallback
    (x ∪ y ∪ z).card < 2^192 ∧ z.card < 2^192 := by
  intro i p x y z
  have cap : x.card + y.card + z.card ≤ MeasuredBudget.publicRoom * 32768 :=
    (ReleaseCoverageCount.affordable d.family valid cs a d.bits d.fallback _
      ((ReleaseCensus.target_eq d (study a) cs valid width).mp paid) c hc).1
  have small := Nat.lt_of_le_of_lt cap
    (show MeasuredBudget.publicRoom * 32768 < 2^192 by decide +kernel)
  exact ⟨Nat.lt_of_le_of_lt ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le x y) (le_refl z.card))) small,
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small⟩

theorem probe_required (width : 32 ≤ d.bits) (paid : Target d (study a) cs valid)
    (c : C) (hc : c ∈ cs) (reg : registered (selection (bb c)) = true)
    (r : Search) (v : Seen Request) (ok : explore (bb c) (mm c) r = some v) :
    accepted (bb c) (mm c) valid d.bits d.fallback (bodyAt (bb c) (mm c) v) := by
  by_contra bad
  exact Nat.not_le_of_gt (under_cap d cs a valid width paid c hc).1
    (probe_floor (bb c) (mm c) valid d.bits d.fallback (a c) width reg r v ok bad)

theorem excludes (width : 32 ≤ d.bits) (c : C) (hc : c ∈ cs) (r : Search)
    (hit : obstruction d valid r c = true) : ¬ Target d (study a) cs valid := by
  intro paid
  simp only [obstruction] at hit
  cases e : explore (bb c) (mm c) r with
  | none => rw [e] at hit; cases hit
  | some v =>
    rw [e] at hit
    obtain ⟨reg,fail⟩ := Bool.and_eq_true_iff.mp hit
    have good := probe_required d cs a valid width paid c hc reg r v e
    have yes := Bool.and_eq_true_iff.mpr (And.intro good.1 good.2.2)
    rw [yes] at fail
    exact Bool.false_ne_true fail

theorem selected_excludes (width : 32 ≤ d.bits) (c : C) (hc : c ∈ cs) (q : VisiblePick)
    (bind : (a c).transferPick = fun h => q (ReleaseCensus.view (bb c) (mm c) h))
    (hit : selectedVeto (bb c) (mm c) (d.obs c).journal d.bits d.fallback q = true) :
    ¬ Target d (study a) cs valid := by
  intro paid
  exact Nat.not_le_of_gt (under_cap d cs a valid width paid c hc).2
    (selected_large (bb c) (mm c) _ d.bits d.fallback (a c) q bind hit)

/-- A single probe-only refusal fixes the export on *all* noncandidate
stops of that worker. Those stops can include unrelated full reads.
Under affordability, any surviving transfer or boundary charge must
be from a candidate. The extra flag is deliberately unrestricted. -/
theorem candidate_only (width : 32 ≤ d.bits) (paid : Target d (study a) cs valid)
    (c : C) (hc : c ∈ cs) (r : Search) (v : Seen Request)
    (ok : explore (bb c) (mm c) r = some v)
    (stop : FixedInputs.status (selection (bb c)) (OuterSource.program (bb c) (mm c)) v ≠
      .candidate) (h : History) :
    let i := selection (bb c)
    let p := OuterSource.program (bb c) (mm c)
    let s := FixedInputs.stopped i p
    LocalPrices.transportCheck i p d.bits d.fallback h ∨
      LocalPrices.boundaryCheck i p valid d.bits d.fallback h →
      FixedInputs.status i p (visible s h) = .candidate := by
  intro i p s bad
  by_contra off
  have reg : registered i = true := (ReleaseDebits.registered_iff i).mpr
    (bad.elim (fun t => t.1) (fun t => t.2.1))
  have active := probe_required d cs a valid width paid c hc reg r v ok
  have eq : bodyAt (bb c) (mm c) v = bodyAt (bb c) (mm c) (visible s h) :=
    ((ReleaseCoverageCount.none_iff (bb c) (mm c) v).mpr stop).trans
      ((ReleaseCoverageCount.none_iff (bb c) (mm c) (visible s h)).mpr off).symm
  rw [eq] at active
  have checks := (accepted_iff (bb c) (mm c) valid d.bits d.fallback h).mp active
  exact bad.elim (fun t => t.2 checks.1) (fun t => t.2.2.2 checks.2)

end Population


/-! ## Active search and the full-read branch of the pinned dispatcher -/

section Active

open NC4.Sidecar (Word)

/-- On any implementation of the same loop backend the final body
range follows from the singleton input and the actual machine count.
It does not depend on the code, publication callback or work schedule. -/
def lastBodies (id : BitVec 64) : List Word := if id = 41 then [15] else []

private theorem backend_range (pre : FixedExecution.Past) (call : FixedExecution.Call)
    (y : FixedExecution.Product Word) (endpoint : Digest)
    (result : FixedExecution.Control.engine.prove pre call = some (y,some endpoint))
    (ma : y.machines = 1) : y.body ∈ lastBodies call.id := by
  obtain ⟨id,img,machine,nd⟩ := call
  cases nd with
  | nil => cases result
  | cons x xs =>
    cases xs with
    | cons => cases result
    | nil =>
      change (if id = 41 then some
        ((⟨x+1,if x = 14 then 1 else 2,1,fun _ => x⟩ : FixedExecution.Product Word),
         some ((fun _ => x) : Digest)) else none) = some (y,some endpoint) at result
      split at result
      · rename_i key
        have eq := (Prod.mk.inj (Option.some.inj result)).1
        subst y
        change (if x = 14 then 1 else 2) = (1 : Nat) at ma
        split at ma
        · rename_i h
          subst x
          change (14 : Word) + 1 ∈ lastBodies id
          rw [lastBodies,ite_eq_left key]
          exact List.mem_singleton.mpr (by decide)
        · contradiction
      · cases result

theorem from_backend (b : Bound U) (m : Engine Word K A)
    (same : m.prove = FixedExecution.Control.engine.prove) :
    Source b m (lastBodies b.app.id) := by
  right
  intro pre child y endpoint got ma _
  rw [same] at got
  exact backend_range pre _ y endpoint got ma

theorem controller_source (b : Bound U) :
    Source b FixedExecution.Control.engine (lastBodies b.app.id) :=
  from_backend b _ rfl

def rootKey : Request := (FixedInputs.Retry.first,Worker.encode 0)
def retryKey : Request := (FixedInputs.Retry.other,Worker.encode 0)

def missSearch : Search :=
  ⟨fun _ => ⟨2^29,by unfold NativeSampler.limit; decide⟩,2⟩

def missed : Seen Request := [(retryKey,.word (2^29)),(rootKey,.word (2^29))]

local notation "ctl" => FixedExecution.Control.engine
local notation "td" => FixedExecution.Control.test

/-- Closed reductions are limited to concrete driver transitions.
No oracle table or guest run is evaluated. -/
private theorem start0 : FixedExecution.askNext td [] = some (rootKey,.probe) := by
  decide +kernel

private theorem check0 : FixedExecution.askNext td [(rootKey,.word 382661363)] =
    some (rootKey,.probe) := by decide +kernel

private theorem draw0 : FixedExecution.askNext td FixedInputs.Retry.probes =
    some (rootKey,.full) := by decide +kernel

private theorem miss0 :
    FixedExecution.askNext td [(rootKey,.word (2^29))] = some (retryKey,.probe) ∧
    FixedExecution.askNext td missed = none ∧
    (FixedExecution.atView td missed).state.phase.exit = .rejected ∧
    ReleaseDebits.cpu (issued (FixedExecution.bill td) missed) = 872806981569085440 := by
  decide +kernel

/-! ## What can influence the pinned worker

This section uses the Control and Retry definitions at PR #34,
41ea51f40e3505fc4486d860fb40a7aec4a5c8bc.

The App can affect publication. The only prefixes where the
physical selector offers a stage are boot and a first search with no
reply. Both reach the proving phase before any product is requested.
We compare policies, calls and lists of reservations. We do not identify
the App-dependent journal states on publication paths. -/

section Frontiers

private theorem boot_state (app : App U) :
    FixedExecution.pipeline app ctl [] = (⟨.proving .app,[]⟩ : FixedExecution.State Word) := by
  rfl

private theorem reentry_state (app : App U) (x : Sequence.Finished Request)
    (hx : x.replies.isEmpty = true) :
    FixedExecution.pipeline app ctl [x] = (⟨.proving .app,[]⟩ : FixedExecution.State Word) := by
  have cmd : (ctl).code [x] = [.reenter 77 [123]] := by
    change FixedExecution.Control.code [x] = _
    rw [FixedExecution.Control.code,ite_eq_left hx]
  rw [FixedExecution.pipeline,cmd,boot_state app]
  rfl

private theorem rejection_state (app : App U) (x y : Sequence.Finished Request)
    (hx : x.replies.isEmpty = true) (hy : y.replies.isEmpty = true) :
    FixedExecution.journal (driver app ctl) [y,x] = (⟨.closed .rejected,[]⟩ : FixedExecution.State Word) := by
  have cmd : (ctl).code [y,x] = [.fail .rejected] := by
    change FixedExecution.Control.code [y,x] = _
    rw [FixedExecution.Control.code,ite_eq_left hy]
  rw [FixedExecution.pipeline_eq,FixedExecution.pipeline,cmd,reentry_state app x hx]
  rfl

/-- The work callback is constant in the issue or replay argument.
Factoring out the phase avoids evaluating either backend argument. -/
private theorem phase_gate (app : App U) (pre : FixedExecution.Past) :
    FixedExecution.choose (driver app ctl) pre =
      if (FixedExecution.journal (driver app ctl) pre).phase.active then
        FixedInputs.Retry.select pre else none := by
  unfold FixedExecution.choose
  cases (FixedExecution.journal (driver app ctl) pre).phase <;> rfl

/-- This equality is dependent on the actual past keys. In particular,
a reply at the first search stops selection even if the App fails. -/
theorem control_selector (app : App U) :
    FixedExecution.choose (driver app ctl) = FixedInputs.Retry.select := by
  funext pre
  rw [phase_gate]
  cases pre with
  | nil =>
    have live : (FixedExecution.journal (driver app ctl) []).phase.active = true := by
      rw [FixedExecution.pipeline_eq,boot_state]
      rfl
    exact ite_eq_left live
  | cons x xs =>
    cases xs with
    | nil =>
      cases hx : x.replies.isEmpty with
      | true =>
        have live : (FixedExecution.journal (driver app ctl) [x]).phase.active = true := by
          rw [FixedExecution.pipeline_eq,reentry_state app x hx]
          rfl
        exact ite_eq_left live
      | false =>
        have off : FixedInputs.Retry.select [x] = none := by
          rw [FixedInputs.Retry.select,ite_eq_right (Bool.eq_false_iff.mp hx)]
        split
        · rfl
        · exact off.symm
    | cons y ys => split <;> rfl

theorem control_policy (app : App U) :
    FixedExecution.nextStage (driver app ctl) = FixedInputs.policy FixedInputs.Retry.program :=
  congrArg (fun f : FixedInputs.Issuing.Selector FixedInputs.Retry.catalog =>
    Sequence.Physical.policy FixedInputs.Retry.catalog (FixedInputs.Issuing.erase f))
    (control_selector app)

/-- A common stage policy and count suffice for the entire quota check.
The plan is compared as a function so that issued starts at every older
prefix agree as well. No equality of final states is required. -/
private theorem same_schedule (d e : FixedExecution.Driver B K A)
    (stages : FixedExecution.nextStage d = FixedExecution.nextStage e) (count : d.count = e.count) :
    FixedExecution.bill d = FixedExecution.bill e ∧
    FixedExecution.askNext d = FixedExecution.askNext e := by
  have shared : Sequence.chain (FixedExecution.nextStage d) d.count [] =
      Sequence.chain (FixedExecution.nextStage e) e.count [] := by rw [stages,count]
  have starts : FixedExecution.bill d = FixedExecution.bill e := by
    funext h
    exact (FixedExecution.refine_chain d d.count [] h).2.1.trans
      ((congrArg (fun s : Sequence.Segment Request => s.plan h) shared).trans
        (FixedExecution.refine_chain e e.count [] h).2.1.symm)
  have reads (h : Seen Request) : (FixedExecution.atView d h).read = (FixedExecution.atView e h).read :=
    (FixedExecution.refine_chain d d.count [] h).1.trans
      ((congrArg (fun s : Sequence.Segment Request => s.call h) shared).trans
        (FixedExecution.refine_chain e e.count [] h).1.symm)
  refine ⟨starts,?_⟩
  funext h
  simp only [FixedExecution.askNext,starts,reads]

theorem control_schedule (app : App U) :
    FixedExecution.bill (driver app ctl) = FixedExecution.bill td ∧
    FixedExecution.askNext (driver app ctl) = FixedExecution.askNext td :=
  same_schedule (driver app ctl) td
    ((control_policy app).trans (control_policy FixedExecution.Control.job).symm) rfl

theorem control_issued (app : App U) (h : Seen Request) :
    issued (FixedExecution.bill (driver app ctl)) h = issued (FixedExecution.bill td) h :=
  congrArg (fun p : Seen Request → List Start => issued p h) (control_schedule app).1

theorem control_next (app : App U) (h : Seen Request) :
    FixedExecution.askNext (driver app ctl) h = FixedExecution.askNext td h :=
  congrFun (control_schedule app).2 h

private theorem execute_same (d e : FixedExecution.Driver B K A)
    (same : FixedExecution.askNext d = FixedExecution.askNext e)
    (answer : Request → Read → Visible) (n : Nat) (h : Seen Request) :
    FixedExecution.execute d answer n h = FixedExecution.execute e answer n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [FixedExecution.execute,FixedExecution.execute,same]
    cases FixedExecution.askNext e h with
    | none => rfl
    | some q => exact ih _

/-- Every raw table gives the same sequence of requests and answers
with this controller, including a retry that later succeeds. -/
theorem control_log (app : App U) (t : Table 0) :
    FixedExecution.Control.playApp app t = FixedExecution.Control.log t :=
  execute_same (driver app ctl) td (control_schedule app).2
    (WorkView.atHash id (fun _ => false) (NativeSampler.DrawLayout.Paired.tableHash t))
    ((ctl).count * 2^64) []

/-- The table is unchanged on both sides. This transfers the entire
issued list for each run, without transferring an App-specific output. -/
theorem control_raw (b : Bound U) (t : Table 0) :
    let d := driver b.app ctl
    let v := DecisionTransfer.tablePlay 0 (FixedExecution.stopped b d) t
    v = FixedExecution.Control.log t ∧
      issued (FixedExecution.bill d) v =
        issued (FixedExecution.bill td) (FixedExecution.Control.log t) := by
  have path := (FixedExecution.Control.actual b t).trans (control_log b.app t)
  exact ⟨path,(congrArg (issued (FixedExecution.bill (driver b.app ctl))) path).trans
    (control_issued b.app (FixedExecution.Control.log t))⟩

/-- Numbers of visible answers and issued starts, in that order. -/
def controlCounts (app : App U) (t : Table 0) : Nat × Nat :=
  let v := FixedExecution.Control.playApp app t
  (v.length,(issued (FixedExecution.bill (driver app ctl)) v).length)

private theorem counts_from_result (app : App U) (t : Table 0)
    (r : FixedInputs.Exit × Nat × Nat × Option Nat)
    (fact : FixedExecution.Control.result t = r) :
    controlCounts app t = (r.2.1,r.2.2.1) := by
  rw [← fact]
  simp only [controlCounts,control_log app,control_issued app,FixedExecution.Control.result]

/-- Project just the counts from the pinned success, retry-success and
two-miss controls. A different App need not verify or publish. -/
theorem control_counts (app : App U) :
    controlCounts app FixedInputs.Retry.pass = (3,1) ∧
    controlCounts app FixedInputs.Retry.retryWin = (4,2) ∧
    controlCounts app FixedInputs.Retry.fail = (2,2) := by
  have rows := FixedExecution.Control.branches
  exact ⟨counts_from_result app FixedInputs.Retry.pass (.candidate,3,1,some 15) rows.1,
    counts_from_result app FixedInputs.Retry.retryWin (.candidate,4,2,some 15) rows.2.1,
    counts_from_result app FixedInputs.Retry.fail (.rejected,2,2,none) rows.2.2.1⟩

private theorem cut_single (s : Sequence.Segment Request) (x : Request × Visible)
    (live : s.call [] ≠ none) : Sequence.cut s [x] = .left [x] := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr live)
  simp only [Sequence.cut,hq]

/-- Two one-answer stages. The earlier close is a right cut and the
last one is a terminal left cut. The second start is not discarded. -/
private theorem two_closes (d : FixedExecution.Driver B K A) (a z : Sequence.Stage Request)
    (x y : Request × Visible)
    (first : FixedExecution.nextStage d [] = some a)
    (second : FixedExecution.nextStage d [a.close [x]] = some z)
    (ia : a.part.call [] ≠ none) (iz : z.part.call [] ≠ none)
    (sa : a.part.call [x] = none) (sz : z.part.call [y] = none) :
    (FixedExecution.inspect d 2 [] [y,x]).state = FixedExecution.journal d [z.close [y],a.close [x]] := by
  have crossing : Sequence.cut a.part [y,x] = .right [x] [y] := by
    rw [Sequence.cut,cut_single a.part x ia]
    simp only [sa]
  have lastCut := cut_single z.part y iz
  simp only [FixedExecution.inspect,first,crossing,second,lastCut,sz]

/-- A physical search forgets the prior key index when it is lowered.
The actual seed, width, deterministic flag and schedule come from search. -/
private def retry_stage (u : NativeSampler.DrawLayout.Digest) : Sequence.Stage Request :=
  Sequence.Physical.part FixedInputs.Retry.catalog
    (FixedInputs.Retry.search (keys := []) u).choice

private theorem retry_live (u : NativeSampler.DrawLayout.Digest) :
    (retry_stage u).part.call [] ≠ none :=
  (FixedInputs.Retry.search (keys := []) u).first

private theorem retry_bare (u : NativeSampler.DrawLayout.Digest) (j : Request) (w : Nat) :
    ((retry_stage u).close [(j,.word w)]).replies.isEmpty = true := by
  rfl

private theorem retry_after (x : Sequence.Finished Request) (hx : x.replies.isEmpty = true) :
    FixedInputs.policy FixedInputs.Retry.program [x] =
      some (retry_stage FixedInputs.Retry.other) := by
  change Sequence.Physical.policy FixedInputs.Retry.catalog
    (FixedInputs.Issuing.erase FixedInputs.Retry.select) [x] = _
  rw [Sequence.Physical.policy,FixedInputs.Issuing.erase,FixedInputs.Retry.select,ite_eq_left hx]
  rfl

private theorem first_spent :
    (retry_stage FixedInputs.Retry.first).part.call [(rootKey,.word (2^29))] = none := by
  decide +kernel

private theorem second_spent :
    (retry_stage FixedInputs.Retry.other).part.call [(retryKey,.word (2^29))] = none := by
  decide +kernel

/-- At the two actual miss boundaries the first reentry emits no
dispatch and the second close rejects. This also determines the frames,
without a premise on the App ID, tape or result of the backend. -/
theorem control_rejected (app : App U) :
    (FixedExecution.atView (driver app ctl) missed).state = (⟨.closed .rejected,[]⟩ : FixedExecution.State Word) := by
  let a := retry_stage FixedInputs.Retry.first
  let z := retry_stage FixedInputs.Retry.other
  let x : Request × Visible := (rootKey,.word (2^29))
  let y : Request × Visible := (retryKey,.word (2^29))
  have first : FixedExecution.nextStage (driver app ctl) [] = some a :=
    (congrFun (control_policy app) []).trans rfl
  have second : FixedExecution.nextStage (driver app ctl) [a.close [x]] = some z :=
    (congrFun (control_policy app) [a.close [x]]).trans
      (retry_after (a.close [x]) (retry_bare FixedInputs.Retry.first rootKey (2^29)))
  have path := two_closes (driver app ctl) a z x y first second
    (retry_live FixedInputs.Retry.first) (retry_live FixedInputs.Retry.other)
    first_spent second_spent
  exact path.trans (rejection_state app (a.close [x]) (z.close [y])
    (retry_bare FixedInputs.Retry.first rootKey (2^29))
    (retry_bare FixedInputs.Retry.other retryKey (2^29)))

end Frontiers

private theorem scan_pair (ask : Caller Request) (w : WordsAt) (j k : Request)
    (first : ask [] = some (j,.probe))
    (retry : ask [(j,.word (w j).val)] = some (k,.probe))
    (stop : ask [(k,.word (w k).val),(j,.word (w j).val)] = none) :
    scan ask w 2 [] = some [(k,.word (w k).val),(j,.word (w j).val)] := by
  rw [scan,first]
  change scan ask w 1 [(j,.word (w j).val)] = _
  rw [scan,retry]
  change scan ask w 0 [(k,.word (w k).val),(j,.word (w j).val)] = _
  rw [scan]
  exact (congrArg (fun z : Option (Request × Read) =>
    if z.isNone then some [(k,Visible.word (w k).val),(j,Visible.word (w j).val)] else none)
      stop).trans rfl

/-- Reject by length at an arbitrary replay point. The proof uses the
existing short-export theorem, so it never normalizes a concrete wire,
a receipt or the reader on a large literal. -/
theorem tiny_refusal (b : Bound U) (m : Engine B K A) (v : Seen Request)
    (bits : Nat) (fallback : Adapter.Reader) (width : 32 ≤ bits)
    (tiny : ReleaseCoverageCount.Tiny (OuterSource.program b m)) :
    ReleaseCoverageCount.acceptsBody b m bits fallback (bodyAt b m v) ≠ true := by
  have short := ReleaseCoverageCount.tiny_wire (selection b) (OuterSource.program b m) tiny v
  rw [ReleaseCoverageCount.finish_wire b m v] at short
  intro yes
  rw [ReleaseCoverageCount.acceptsBody,decide_eq_true_eq] at yes
  exact ReleaseCoverageCount.short_output fallback width _ short _ yes

private theorem blocked_fields (r x y : Bool) (reg : r = true) (fail : x ≠ true) :
    (r && !(x && y)) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨reg,(neg_flag _).mpr ?_⟩
  exact Bool.eq_false_iff.mpr (fun both => fail (Bool.and_eq_true_iff.mp both).1)

/-- This transport is proved before choosing a controller, input,
search word or depth. A timeout supplies no such witness. -/
theorem tiny_obstruction (d : Inputs C T U B K A D) (valid : Digest → Prop)
    (c : C) (m : Engine B K A) (r : Search) (v : Seen Request)
    (eq : d.engineAt c = m) (width : 32 ≤ d.bits)
    (reg : registered (selection (d.boundAt c)) = true)
    (run : explore (d.boundAt c) m r = some v)
    (tiny : ReleaseCoverageCount.Tiny (OuterSource.program (d.boundAt c) m)) :
    obstruction d valid r c = true := by
  have fail := tiny_refusal (d.boundAt c) m v d.bits d.fallback width tiny
  simp only [obstruction,eq,run]
  exact blocked_fields _ _ _ reg fail

variable (b : Bound U)
local notation "sel" => selection b
local notation "prog" => OuterSource.program b ctl
local notation "sc" => FixedInputs.stopped sel prog
local notation "drv" => driver b.app ctl

theorem start_active : FixedExecution.askNext drv [] = some (rootKey,.probe) :=
  (control_next b.app []).trans start0

theorem active_all (g : TableRow) :
    ReleaseCensus.readHere (fun _ => rootKey) (trace sc g) = true ∧
    trace sc g ≠ [] := by
  have here := first_read b ctl rootKey .probe (start_active b) g
  refine ⟨here,fun nil => ?_⟩
  rw [ReleaseCensus.readHere,decide_eq_true_eq,ReleaseCensus.address_seen,nil] at here
  cases here

/-- The rejected two-start path is an actual terminal path for
every bound App, before the dependency backend has any dispatch. -/
theorem active_miss :
    explore b ctl missSearch = some missed ∧
    FixedInputs.status sel prog missed = .rejected ∧
    ReleaseDebits.cpu (issued (FixedExecution.bill drv) missed) = 872806981569085440 := by
  have retry : FixedExecution.askNext drv [(rootKey,.word (2^29))] =
      some (retryKey,.probe) :=
    (control_next b.app [(rootKey,.word (2^29))]).trans miss0.1
  have stop : FixedExecution.askNext drv missed = none :=
    (control_next b.app missed).trans miss0.2.1
  have out : (FixedExecution.atView drv missed).state.phase.exit = .rejected :=
    congrArg (fun s : FixedExecution.State Word => s.phase.exit) (control_rejected b.app)
  have price := (congrArg ReleaseDebits.cpu (control_issued b.app missed)).trans miss0.2.2.2
  refine ⟨?_,(FixedExecution.handoff b drv missed).2.1.trans out,price⟩
  change scan (FixedExecution.askNext drv) missSearch.words 2 [] = some missed
  exact scan_pair (FixedExecution.askNext drv) missSearch.words rootKey retryKey
    (start_active b) retry stop

/-- The historical secondary work word initiates two probes of the
same key and then a full read on this driver. Both raw lookup lanes
and the entire memory part still vary over their original domains. -/
theorem active_full (f : TableRow) (atRoot : (f rootKey).val.1.1 = 382661363) :
    (rootKey,ReleaseCoverageCount.answer sc f rootKey .full) ∈ visible sc (trace sc f) ∧
    code (tagAt sc f rootKey) ∈
      (visible sc (trace sc f)).filterMap ReleaseDebits.readCode := by
  let read := ReleaseCoverageCount.answer sc f
  have probe : read rootKey .probe = .word 382661363 :=
    congrArg Visible.word atRoot
  have start : (sc).next [] = some (rootKey,.probe) :=
    (congrFun (ReleaseCensus.next_eq b ctl).symm []).trans (start_active b)
  have check : (sc).next [(rootKey,.word 382661363)] = some (rootKey,.probe) :=
    (congrFun (ReleaseCensus.next_eq b ctl).symm [(rootKey,.word 382661363)]).trans
      ((control_next b.app [(rootKey,.word 382661363)]).trans check0)
  have draw : (sc).next FixedInputs.Retry.probes = some (rootKey,.full) :=
    (congrFun (ReleaseCensus.next_eq b ctl).symm FixedInputs.Retry.probes).trans
      ((control_next b.app FixedInputs.Retry.probes).trans draw0)
  have step {h : Seen Request} {dep : Read} {n : Nat} (eq : (sc).next h = some (rootKey,dep)) :
      play (sc).next read (n+1) h = play (sc).next read n ((rootKey,read rootKey dep) :: h) := by
    rw [play,eq]
  have mem : (rootKey,read rootKey .full) ∈ visible sc (trace sc f) := by
    rw [ReleaseCoverageCount.played]
    change (rootKey,read rootKey .full) ∈ play (sc).next read (2 * 2^64) []
    rw [show (2 * 2^64 : Nat) = (2 * 2^64 - 3) + 1 + 1 + 1 by decide,step start,probe,
      step check,probe]
    change _ ∈ play (sc).next read _ FixedInputs.Retry.probes
    rw [step draw]
    exact ReleaseCoverageCount.retained _ _ _ _ _ (List.mem_cons_self ..)
  refine ⟨mem,List.mem_filterMap.mpr ⟨_,mem,?_⟩⟩
  rfl

/-- A full visible name does not imply that a single tag covers this
branch. First restrict just the one word. Every other request, every
inactive coordinate and the second lookup lane remain unrestricted.
The bound even allows a selector that inspects those coordinates. -/
theorem word_floor (s : Scenario Request K) (j : Request) (g : TableRow)
    (z : Finset (Tag Request))
    (force : ∀ f : TableRow, ReleaseCoverageCount.answer s f j .probe =
        ReleaseCoverageCount.answer s g j .probe → ∃ k, tagAt s f k ∈ z) :
    2^192 ≤ z.card := by
  let P := fun k (x : Answer space) => k = j →
    WorkView.reveal (mode s j) .probe x.val = ReleaseCoverageCount.answer s g j .probe
  obtain ⟨k,key⟩ := ReleaseCoverageCount.one_key s P z
    (fun f hf => force f (hf j rfl))
  by_cases h : k = j
  · subst k
    exact ReleaseCoverageCount.probe_size s j (g j) z (fun x eq => key x (fun _ => eq))
  · exact ReleaseCoverageCount.probe_size s k (g k) z (fun x _ => key x (fun eq => (h eq).elim))

def drawn (v : Seen Request) : Prop :=
  ∃ pair : NativeSampler.LookupWork.Pair, (rootKey,.lookup (382661363,pair)) ∈ v

/-- Count transfer names on the full-read branch alone. This does not
use failed histories to populate that branch and does not delete them
from the price or the population. -/
theorem full_branch (a : Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (width : 32 ≤ bits) (reg : registered sel = true) :
    let event := fun h => LocalPrices.transportCheck sel prog bits fallback h ∧
      drawn (visible sc h)
    let z := LocalPrices.tags sc a.transferPick event
    z ⊆ LocalPrices.transferTags sel prog a bits fallback ∧
      2^192 ≤ z.card ∧ 2^177 ≤ ReceiptCoverage.tagUnits z.card := by
  intro event z
  have sub : z ⊆ LocalPrices.transferTags sel prog a bits fallback := by
    intro x hx
    have mem : code x ∈ z.image code := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    obtain ⟨g,yes,eq⟩ := (ReleaseCoverageCount.mem_codes sc a.transferPick event _).mp mem
    have same : tagAt sc g (a.transferPick (trace sc g)) = x := ReleaseDebits.code_inj eq
    rw [← same]
    exact ReleaseCoverageCount.chosen sc a.transferPick
      (LocalPrices.transportCheck sel prog bits fallback) g yes.1
  let w : WordsAt := fun _ => ⟨382661363,by unfold NativeSampler.limit; decide⟩
  let g := withWord sc a.initial w
  have size : 2^192 ≤ z.card := by
    apply word_floor sc rootKey g z
    intro f agree
    have seen : ReleaseCoverageCount.answer sc f rootKey .probe = .word 382661363 :=
      agree.trans (word_at sc a.initial w rootKey)
    change Visible.word (f rootKey).val.1.1 = .word 382661363 at seen
    have word : (f rootKey).val.1.1 = 382661363 := Visible.word.inj seen
    have draw : drawn (visible sc (trace sc f)) := by
      refine ⟨(f rootKey).val.1.2,?_⟩
      have mem := (active_full b f word).1
      change (rootKey,Visible.lookup ((f rootKey).val.1.1,(f rootKey).val.1.2)) ∈ _ at mem
      rw [word] at mem
      exact mem
    have bad := (ReleaseCoverageCount.tiny_event sel prog fallback width
      (ReleaseCoverageCount.Pinned.control_tiny b.app) (trace sc f)).mpr reg
    exact ⟨_,ReleaseCoverageCount.chosen sc a.transferPick event f ⟨bad,draw⟩⟩
  have units := (ReceiptCoverage.tagUnits_iff z.card (ReceiptCoverage.tagUnits z.card)).mp le_rfl
  exact ⟨sub,size,by omega⟩

/-- For the first-key selector this lower bound is sharp. The raw
second lane and the memory component may vary freely. Deduction for
an independently supplied invoice uses just the actual intersection. -/
theorem full_exact (a : Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (width : 32 ≤ bits) (reg : registered sel = true)
    (pick : a.transferPick = fun _ => rootKey) :
    let event := fun h => LocalPrices.transportCheck sel prog bits fallback h ∧
      drawn (visible sc h)
    let z := LocalPrices.tags sc a.transferPick event
    ReleaseCoverageCount.count sc a.transferPick event = 2^192 ∧
      ReceiptCoverage.tagUnits z.card = 2^177 ∧
      ∀ paid : Finset Code, (ReleaseDebits.missing z paid).card =
        2^192 - (z.image code ∩ paid).card := by
  intro event z
  let put : LocalPrices.LookupLane → Code :=
    fun l => (ReleaseDebits.address rootKey,false,382661363,l.val)
  have sub : z.image code ⊆ Finset.univ.image put := by
    intro u hu
    obtain ⟨g,yes,eq⟩ := (ReleaseCoverageCount.mem_codes sc a.transferPick event u).mp hu
    obtain ⟨pair,row⟩ := yes.2
    have hit := ReleaseDebits.visible_name sc g rootKey (.lookup (382661363,pair))
      (ReleaseDebits.address rootKey,false,382661363,pair.1) row rfl
    let l := (lookupCell (g rootKey)).2.2
    have lane : l.val = pair.1 := congrArg (fun x : Code => x.2.2.2) hit
    rw [pick] at eq
    change code (tagAt sc g rootKey) = u at eq
    refine Finset.mem_image.mpr ⟨l,Finset.mem_univ _,?_⟩
    change (ReleaseDebits.address rootKey,false,382661363,l.val) = u
    rw [lane]
    exact hit.symm.trans eq
  have lower : 2^192 ≤ z.card := (full_branch b a bits fallback width reg).2.1
  have upper := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ ReleaseDebits.code_inj,Finset.card_univ,
    ReleaseCoverageCount.lookup_size] at upper
  have size := le_antisymm upper lower
  refine ⟨(ReleaseCoverageCount.count_eq sc a.transferPick event a.initial).trans size,?_,?_⟩
  · rw [size]
    decide +kernel
  · intro paid
    have split := Finset.card_sdiff_add_card_inter (z.image code) paid
    rw [Finset.card_image_of_injective _ ReleaseDebits.code_inj,size] at split
    unfold ReleaseDebits.missing
    omega

theorem miss_branch (a : Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (width : 32 ≤ bits) (reg : registered sel = true) :
    let z := LocalPrices.transferTags sel prog a bits fallback
    2^192 ≤ z.card ∧ 2^177 ≤ ReceiptCoverage.tagUnits z.card ∧
      ∀ paid : Finset Code, 2^192 - paid.card ≤ (ReleaseDebits.missing z paid).card := by
  exact transfer_floor b ctl bits fallback a reg missSearch missed (active_miss b).1
    (tiny_refusal b ctl missed bits fallback width (ReleaseCoverageCount.Pinned.control_tiny b.app))

end Active


/-! ## A complete symbolic price when a loop dispatch cannot publish

This includes active and interrupted work. Only the structural absence
of an eligible loop product is used on indexed coins. The flag may be a
finite match at the first request. No root is assumed admitted here.
-/

def AtStart (b : Bound U) (m : Engine B K A) : Rule → Prop
  | .disabled => True
  | .listed j _ => ∃ r, FixedExecution.askNext (driver b.app m) [] = some (j,r)

theorem rule_lower (b : Bound U) (m : Engine B K A) (a : Assignment) (rule : Rule)
    (src : Rule.bound m a rule) (first : AtStart b m rule) :
    Rule.price m rule ≤ (LocalPrices.extraTags (selection b) (OuterSource.program b m) a).card := by
  cases rule with
  | disabled => exact Nat.zero_le _
  | listed j xs =>
    obtain ⟨r,eq⟩ := first
    have size := congrArg Finset.card (listed_exact b m a j xs r eq src)
    rw [Finset.card_image_of_injective _ ReleaseDebits.code_inj] at size
    exact size.ge

section Exact
variable (d : Inputs C T U B K A D) (cs : Finset C)
  (a : C → Assignment) (valid : Digest → Prop) (rules : C → Rule)
local notation "bb" => d.boundAt
local notation "mm" => d.engineAt
local notation "emptyRange" => (fun c => (Plan.mk [] (rules c) : Plan B))

def NoLoop : Prop :=
  ∀ c ∈ cs, Rule.bound (mm c) (a c) (rules c) ∧ AtStart (bb c) (mm c) (rules c) ∧
    (registered (selection (bb c)) = true → Source (bb c) (mm c) [])

variable [DecidableEq U]

theorem only_export (width : 32 ≤ d.bits) (paid : Target d (study a) cs valid)
    (c : C) (hc : c ∈ cs) (reg : registered (selection (bb c)) = true)
    (src : Source (bb c) (mm c) []) :
    accepted (bb c) (mm c) valid d.bits d.fallback none := by
  let b := bb c
  let m := mm c
  let s := FixedInputs.stopped (selection b) (OuterSource.program b m)
  let z := ReleaseCensus.unionTags b m valid (a c) d.bits d.fallback
  by_contra bad
  have lower : 2^192 ≤ z.card := by
    apply word_floor s ((a c).extraPick []) (a c).initial z
    intro f _
    apply mandatory b m valid d.bits d.fallback (a c) width reg f
    have mem := in_catalog b m [] src (visible s (trace s f))
    have eq : bodyAt b m (visible s (trace s f)) = none := List.mem_singleton.mp mem
    change ¬ accepted b m valid d.bits d.fallback (bodyAt b m (visible s (trace s f)))
    rw [eq]
    exact bad
  exact Nat.not_le_of_gt (under_cap d cs a valid width paid c hc).1 lower

/-- An exact reduction with just one remaining semantic test per
indexed coin: the admitted root of the actual none export. In particular
there is no positive case obtained by silently forgetting that root. -/
theorem exact_none (width : 32 ≤ d.bits) (src : NoLoop d cs a rules) :
    (0 < cs.card ∧ Target d (study a) cs valid) ↔
      certify d cs valid emptyRange = true ∧
      ∀ c ∈ cs, registered (selection (bb c)) = true →
        admission (output (bb c) (mm c) none) := by
  constructor
  · rintro ⟨live,paid⟩
    have all (c : C) (hc : c ∈ cs) (reg : registered (selection (bb c)) = true) :=
      only_export d cs a valid width paid c hc reg ((src c hc).2.2 reg)
    refine ⟨?_,fun c hc reg => (all c hc reg).2.1⟩
    rw [certify,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,ReleaseCensus.within_iff]
    refine ⟨width,?_,live,?_⟩
    · rw [exportCheck,decide_eq_true_eq,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro c hc bad
      have yes : testExports (bb c) (mm c) valid d.bits d.fallback [] = true := by
        rw [testExports,Bool.or_eq_true]
        cases reg : registered (selection (bb c)) with
        | false => exact Or.inl rfl
        | true =>
          have clean := all c hc reg
          right
          apply List.all_eq_true.mpr
          intro x hx
          have eq : x = none := List.mem_singleton.mp hx
          subst x
          exact Bool.and_eq_true_iff.mpr ⟨clean.1,clean.2.2⟩
      exact Bool.false_ne_true (bad.symm.trans yes)
    · have low : ReleaseCensus.cost cs (prices d emptyRange) ≤
          ReleaseCoverageCount.debit d.family valid cs a d.bits d.fallback := by
        refine le_trans ?_ (ReleaseCensus.cost_eq d (study a) valid cs).le
        apply ReleaseCensus.cost_mono
        intro c hc
        exact ⟨rule_lower (bb c) (mm c) (a c) (rules c) (src c hc).1 (src c hc).2.1,
          Nat.zero_le _,Nat.zero_le _⟩
      exact ReceiptCoverage.countsFit_mono le_rfl low
        ((ReleaseCensus.target_eq d (study a) cs valid width).mp paid)
  · rintro ⟨ok,adm⟩
    have link : linked d cs a emptyRange := by
      intro c hc
      refine ⟨(src c hc).1,(src c hc).2.2,?_⟩
      intro reg x hx
      have eq : x = none := List.mem_singleton.mp hx
      subst x
      exact adm c hc reg
    obtain ⟨live,paid⟩ := certify_sound d cs a valid emptyRange link ok
    exact ⟨Finset.card_pos.mpr live,paid⟩

end Exact

section Mixed
open NC4.Sidecar (Word)
variable (d : Inputs C T U Word Unit Unit D) (cs : Finset C)
  (a : C → Assignment) (valid : Digest → Prop)
local notation "ctl" => FixedExecution.Control.engine

/-- Only one member of the population needs this binding. Other coins
may have entirely different code. No report is required from the one
that fails and no disjointness of the two branch images is asserted. -/
theorem active_obstruction (c : C) (eq : d.engineAt c = ctl)
    (width : 32 ≤ d.bits) (reg : registered (selection (d.boundAt c)) = true) :
    obstruction d valid missSearch c = true := by
  exact tiny_obstruction d valid c ctl missSearch missed eq width reg
    (active_miss (d.boundAt c)).1
    (ReleaseCoverageCount.Pinned.control_tiny (d.boundAt c).app)

variable [DecidableEq U]

theorem mixed_exclusion (width : 32 ≤ d.bits) (c : C) (hc : c ∈ cs)
    (eq : d.engineAt c = ctl) (reg : registered (selection (d.boundAt c)) = true) :
    ¬ Target d (study a) cs valid :=
  excludes d cs a valid width c hc missSearch (active_obstruction d valid c eq width reg)

/-- Instantiation of the symbolic decision at the pinned active control.
The pre-existing decision keeps every positive flag at every position.
No assumption of an empty review or an unindexed population is needed. -/
theorem active_decision (choices : C → Assignment)
    (binding : ReleaseCensus.UsesControl d cs) (width : 32 ≤ d.bits) :
    ReleaseCensus.controlTest d cs = true ↔
      certify d cs valid (fun _ => (⟨[],.disabled⟩ : Plan Word)) = true ∧
      ∀ c ∈ cs, registered (selection (d.boundAt c)) ≠ true := by
  have src (off : ∀ c ∈ cs, registered (selection (d.boundAt c)) ≠ true) :
      NoLoop d cs choices (fun _ => .disabled) := by
    intro c hc
    have flag : (d.engineAt c).extra = fun _ => false := by
      rw [binding c hc]
      rfl
    exact ⟨flag,True.intro,fun reg => (off c hc reg).elim⟩
  constructor
  · intro ok
    obtain ⟨_,live,paid⟩ :=
      (ReleaseCensus.control_exact d cs (study choices) valid binding).mp ok
    have off (c : C) (hc : c ∈ cs) (reg : registered (selection (d.boundAt c)) = true) : False :=
      mixed_exclusion d cs choices valid width c hc (binding c hc) reg paid
    have done := (exact_none d cs choices valid (fun _ => .disabled) width (src off)).mp ⟨live,paid⟩
    exact ⟨done.1,off⟩
  · rintro ⟨ok,off⟩
    have yes := (exact_none d cs choices valid (fun _ => .disabled) width (src off)).mpr
      ⟨ok,fun c hc reg => (off c hc reg).elim⟩
    exact (ReleaseCensus.control_exact d cs (study choices) valid binding).mpr ⟨width,yes⟩

end Mixed

#print axioms WordsAt
#print axioms scan
#print axioms scan_sound
#print axioms withWord
#print axioms word_at
#print axioms Search
#print axioms explore
#print axioms explore_stop
#print axioms first_read
#print axioms output
#print axioms output_eq
#print axioms sameReceipt
#print axioms sameReceipt_iff
#print axioms lanes
#print axioms lanes_iff
#print axioms binds
#print axioms binds_iff
#print axioms fields
#print axioms admission
#print axioms accepted
#print axioms fields_iff
#print axioms accepted_iff
#print axioms mandatory
#print axioms probe_floor
#print axioms transfer_floor
#print axioms issued_body
#print axioms Source
#print axioms in_catalog
#print axioms testExports
#print axioms Roots
#print axioms tags_empty
#print axioms clean_channels
#print axioms mark
#print axioms codes
#print axioms watch
#print axioms Rule
#print axioms Rule.bound
#print axioms Rule.price
#print axioms watch_iff
#print axioms listed_subset
#print axioms extra_bound
#print axioms listed_exact
#print axioms singleton_price
#print axioms VisiblePick
#print axioms selected_floor
#print axioms hasFull
#print axioms hasFull_of_row
#print axioms neg_flag
#print axioms selectedVeto
#print axioms selected_large
#print axioms Plan
#print axioms study
#print axioms linked
#print axioms exportCheck
#print axioms prices
#print axioms price_upper
#print axioms obstruction
#print axioms certify
#print axioms certify_sound
#print axioms receipt
#print axioms under_cap
#print axioms probe_required
#print axioms excludes
#print axioms selected_excludes
#print axioms candidate_only
#print axioms lastBodies
#print axioms backend_range
#print axioms from_backend
#print axioms controller_source
#print axioms rootKey
#print axioms retryKey
#print axioms missSearch
#print axioms missed
#print axioms start0
#print axioms check0
#print axioms draw0
#print axioms miss0
#print axioms boot_state
#print axioms reentry_state
#print axioms rejection_state
#print axioms phase_gate
#print axioms control_selector
#print axioms control_policy
#print axioms same_schedule
#print axioms control_schedule
#print axioms control_issued
#print axioms control_next
#print axioms execute_same
#print axioms control_log
#print axioms control_raw
#print axioms controlCounts
#print axioms counts_from_result
#print axioms control_counts
#print axioms cut_single
#print axioms two_closes
#print axioms retry_stage
#print axioms retry_live
#print axioms retry_bare
#print axioms retry_after
#print axioms first_spent
#print axioms second_spent
#print axioms control_rejected
#print axioms scan_pair
#print axioms tiny_refusal
#print axioms blocked_fields
#print axioms tiny_obstruction
#print axioms start_active
#print axioms active_all
#print axioms active_miss
#print axioms active_full
#print axioms word_floor
#print axioms drawn
#print axioms full_branch
#print axioms full_exact
#print axioms miss_branch
#print axioms AtStart
#print axioms rule_lower
#print axioms NoLoop
#print axioms only_export
#print axioms exact_none
#print axioms active_obstruction
#print axioms mixed_exclusion
#print axioms active_decision

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseSymbolic
