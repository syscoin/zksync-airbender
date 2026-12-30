import NativeWorkFirstAgreement
import NativeWorkFirstCoverage
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseFoldResidual
import NativeWorkAppMasks
import NativeWorkAppWitness
import NativeWorkAppCommitment
import NativeWorkAppReplay
import NativeWorkAdmission
import NativeWorkDispatch
import NativeWorkSlots
import NativeWorkMatches
import NativeWorkReservation
import NativeWorkIntegrated
import NativeWorkFixedExecution
import NativeWorkSourceReadback
import NativeWorkSubmissionBinding
import NativeWorkReleaseCensus
import NativeWorkDispatchRecord

/-!
FF09 v33, 41ea51f40e3505fc4486d860fb40a7aec4a5c8bc, with the checked
FirstAgreement supplement. A registration is external input fixed before
the joint draw. The forward construction takes no result, work journal,
receipt, selected attempt, memory winner or sampled oracle. The later
checks compare against that registration. They cannot establish when
it was fixed.

The application uses one standaloneKey sequence at family position six.
Its eleven column files describe one argument to the retained sender.
Each command, queue position and alternative has its own ordinal.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstAdmission

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open GuestPublication (Command)
open Integrated (quota)
open SubmissionBinding (positions)
open DenseFirstCoverage (Fields Recipe Programs Route Stamp Attempt declared entries
  execute assigned unassigned actual compareAt)
open DenseFirstJoint (Population chance sample)
open DenseFirstChronology (clearing)
open DenseFirstAgreement (missedSources residual)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseDispatch.concrete DenseWhir.replay DenseWhir.registered
attribute [local irreducible] GuestPublication.replay FixedExecution.driver
attribute [local irreducible] DenseMix.run DenseJournal.search DenseDepot.build
attribute [local irreducible] DenseSerialFFT.columns DenseLaunch.gkr Fintype.card

variable {U B K A D C T : Type} {m : Nat}

/-! ## The pre-work part of a CPU dispatch -/

/-- Only counts and queue keys. No commitment values or winners. -/
structure Layout where
  bins : CPU.Slots
  cached : CPU.Slots
  replay : CPU.Slots
  deriving DecidableEq

def layoutOf (d : CPU.Dispatch D) : Layout :=
  ⟨d.caps.bins,d.cached,d.replay⟩

def Layout.queue (l : Layout) := l.cached ++ l.replay

def Layout.starts (l : Layout) :=
  CPU.Start.memory (CPU.indices l.bins).length ::
    l.queue.map (fun _ => CPU.Start.lookup)

def starts (ls : List Layout) := ls.flatMap Layout.starts

def admitted (ls : List Layout) := CPU.check quota (starts ls)

theorem dispatch_starts (d : CPU.Dispatch D) :
    (layoutOf d).starts = d.starts := by
  unfold CPU.Dispatch.starts
  rw [CPU.cap_count]
  all_goals rfl

theorem pipeline (ds : List (CPU.Dispatch D)) :
    starts (ds.map layoutOf) = CPU.pipeline ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (layoutOf d).starts ++ starts (ds.map layoutOf) =
      d.starts ++ CPU.pipeline ds
    rw [dispatch_starts,ih]

theorem lookup_sum (xs : CPU.Slots) :
    ((xs.map (fun _ => CPU.Start.lookup)).map CPU.Start.lookupCount).sum = xs.length ∧
    ((xs.map (fun _ => CPU.Start.lookup)).map CPU.Start.size).sum = 0 ∧
    ((xs.map (fun _ => CPU.Start.lookup)).map CPU.Start.memoryCount).sum = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,CPU.Start.lookupCount,CPU.Start.size,
      CPU.Start.memoryCount,ih.1,ih.2.1,ih.2.2,List.length_cons]
    all_goals simp [Nat.add_comm]

theorem counts (ls : List Layout) :
    ((starts ls).map CPU.Start.lookupCount).sum = (ls.map (fun l => l.queue.length)).sum ∧
    ((starts ls).map CPU.Start.size).sum =
      (ls.map (fun l => (CPU.indices l.bins).length)).sum ∧
    ((starts ls).map CPU.Start.memoryCount).sum = ls.length := by
  induction ls with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons l ls ih =>
    obtain ⟨x,y,z⟩ := lookup_sum l.queue
    have cons : starts (l :: ls) = l.starts ++ starts ls := rfl
    simp only [cons,Layout.starts,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,CPU.Start.lookupCount,CPU.Start.size,CPU.Start.memoryCount,
      ih.1,ih.2.1,ih.2.2,x,y,z,List.length_cons]
    omega

theorem admitted_iff (ls : List Layout) :
    admitted ls = true ↔
      (ls.map (fun l => l.queue.length)).sum ≤ 54 ∧
      (ls.map (fun l => (CPU.indices l.bins).length)).sum ≤ 54 ∧ ls.length ≤ 5 := by
  obtain ⟨x,y,z⟩ := counts ls
  rw [admitted,CPU.check_spec,CPU.Quota.fits,x,y,z]

theorem reverse_admitted (ls : List Layout) : admitted ls.reverse = admitted ls := by
  apply Bool.eq_iff_iff.mpr
  simp only [admitted_iff,List.map_reverse,List.sum_reverse,List.length_reverse]

def firstQueue (ls : List Layout) := (ls.head?.map Layout.queue).getD []

theorem first_bound {ls : List Layout} (ok : admitted ls = true) :
    (firstQueue ls).length ≤ 54 := by
  cases ls with
  | nil => exact Nat.zero_le _
  | cons l ls =>
    have n := ((admitted_iff _).mp ok).1
    rw [List.map_cons,List.sum_cons] at n
    exact Nat.le_trans (Nat.le_add_right _ _) n

/-- The reservation predicate imposes no such bound on the jobs field
of an interrupted claimant. This works for every proposed job count. -/
def interrupted (n : Nat) : CPU.Reservation.Attempt Unit :=
  ⟨true,true,n,[],none⟩

theorem interruption (n : Nat) :
    CPU.Reservation.replay quota false [interrupted n] = true ∧
    CPU.Reservation.jobs [interrupted n] = n ∧
    CPU.Reservation.returned [interrupted n] = [] := by
  simp [CPU.Reservation.replay,CPU.Reservation.valid,CPU.Reservation.jobs,
    CPU.Reservation.returned,interrupted]

/-! ## Opening files and owner layout -/

def standaloneKey : CPU.Matches.Key := (.inits_and_teardowns,0)

def family (i : Cells.Slot) : CPU.Matches.Key := ((App.layout i).kind,0)

def familyKeys := List.ofFn family

theorem layout_keys :
    familyKeys.length = 11 ∧ family 6 = standaloneKey ∧
    (∀ i : Cells.Slot, family i = standaloneKey ↔ i = 6) ∧ familyKeys.Nodup := by
  decide +kernel

/-- These are the predeclared files for a single possible invocation.
The external challenge words must be nominated independently. A memory
draw supplied later can check them but cannot add them to this list. -/
structure Opening where
  owner : Words
  witness : Words
  columns : List Masks.Job
  external : Words
  scheduler : Nat

def Opening.jobs (a : Opening) (n : a.columns.length = 11) : Masks.Jobs :=
  fun i => a.columns[i.val]'(by rw [n]; exact i.isLt)

def Opening.fields (a : Opening) (n : a.columns.length = 11) : Fields :=
  ⟨a.jobs n,App.parse a.owner,a.external,a.scheduler,none⟩

def Opening.good (a : Opening) (n : a.columns.length = 11) : Bool :=
  let v := App.parse a.owner
  decide (App.decode a.owner = some v) && Witness.check a.owner a.witness &&
    Masks.TopOK v.tops && Masks.distinct v.tops &&
    (List.finRange 11).all (fun i => (a.jobs n i).check a.witness v.tops i)

def Opening.read (a : Opening) : Option Recipe :=
  if n : a.columns.length = 11 then
    if a.good n then DenseFirstCoverage.prepare (a.fields n) else none
  else none

theorem opening_iff (a : Opening) (r : Recipe) :
    a.read = some r ↔ ∃ n : a.columns.length = 11, a.good n = true ∧ a.fields n = r.fields := by
  unfold Opening.read
  by_cases n : a.columns.length = 11
  · rw [dite_eq_left n]
    constructor
    · split
      · rename_i ok
        exact fun h => ⟨n,ok,(DenseFirstCoverage.prepare_fields ..).mp h⟩
      · intro h
        contradiction
    · rintro ⟨_,ok,eq⟩
      rw [ite_eq_left ok]
      exact (DenseFirstCoverage.prepare_fields ..).mpr eq
  · rw [dite_eq_right n]
    constructor
    · intro h
      contradiction
    · rintro ⟨len,_⟩
      exact False.elim (n len)

theorem good_iff (a : Opening) (n : a.columns.length = 11) :
    a.good n = true ↔
      App.decode a.owner = some (App.parse a.owner) ∧ Witness.check a.owner a.witness = true ∧
      Masks.TopOK (App.parse a.owner).tops = true ∧
      Masks.distinct (App.parse a.owner).tops = true ∧
      Masks.Checked (a.jobs n) a.witness (App.parse a.owner).tops := by
  simp only [Opening.good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨v,w⟩,top⟩,dist⟩,all⟩
    exact ⟨v,w,top,dist,fun i => all i (List.mem_finRange _)⟩
  · rintro ⟨v,w,top,dist,all⟩
    exact ⟨⟨⟨⟨v,w⟩,top⟩,dist⟩,fun i _ => all i⟩

theorem opening_data {a : Opening} {r : Recipe} (read : a.read = some r) :
    a.columns.length = 11 ∧ a.owner = App.image r.fields.base ∧
    a.witness = Witness.packed (Witness.flat a.witness) ++ a.owner ∧
    r.fields.base = Witness.natural (Witness.flat a.witness) r.fields.base.tops ∧
    Masks.TopOK r.fields.base.tops = true ∧ Masks.distinct r.fields.base.tops = true ∧
    r.fields.extra = a.external ∧ r.fields.scheduler = a.scheduler ∧ r.fields.sender = none ∧
    ∀ i : Cells.Slot, a.columns[i.val]? = some (r.fields.jobs i) ∧
      (r.fields.jobs i).check a.witness r.fields.base.tops i = true ∧
      (r.fields.jobs i).header =
        Masks.header a.witness r.fields.base.tops i (r.fields.jobs i).used := by
  obtain ⟨n,ok,eq⟩ := (opening_iff a r).mp read
  obtain ⟨dec,w,top,dist,all⟩ := (good_iff a n).mp ok
  rw [← eq]
  refine ⟨n,(App.canonical_owner dec).2.2.2.1,(Witness.exact_file w).2.1,
    Witness.slots w dec,top,dist,rfl,rfl,rfl,?_⟩
  intro i
  exact ⟨List.getElem?_eq_getElem (by rw [n]; exact i.isLt),all i,(Masks.metadata (all i)).2.2.1⟩

/-! ## Independent source enumeration -/

abbrev Sheet := List (Option Opening)

def readCell (x : Option Opening) : Option Recipe := x.bind Opening.read

def recipes (xs : Sheet) := xs.filterMap readCell

def emptyCells (xs : Sheet) := xs.filter Option.isNone

def malformed (xs : Sheet) :=
  xs.filter fun x => x.isSome && (readCell x).isNone

theorem cells_count (xs : Sheet) :
    (recipes xs).length + (emptyCells xs).length + (malformed xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold recipes emptyCells malformed at ih ⊢
    rw [List.filterMap_cons]
    cases x with
    | none =>
      simp [readCell] at ih ⊢
      omega
    | some a =>
      cases h : a.read <;> simp [readCell,h] at ih ⊢ <;> omega

theorem read_mem (xs : Sheet) (r : Recipe) :
    r ∈ recipes xs ↔ ∃ (k : Nat) (a : Opening), xs[k]? = some (some a) ∧ a.read = some r := by
  constructor
  · intro mem
    obtain ⟨x,h,rd⟩ := List.mem_filterMap.mp mem
    cases x with
    | none =>
      change (none : Option Recipe) = some r at rd
      contradiction
    | some a =>
      obtain ⟨k,lt,atK⟩ := List.mem_iff_getElem.mp h
      exact ⟨k,a,by rw [List.getElem?_eq_getElem lt,atK],rd⟩
  · rintro ⟨k,a,atK,rd⟩
    exact List.mem_filterMap.mpr ⟨some a,List.mem_of_getElem? atK,rd⟩

/-- Chronological dispatch order, application first. Every occurrence of
the application standaloneKey key gets the full independently nominated
sheet. A repeated queue key or repeated nomination is charged again.
Later stages have different layouts and do not inherit this owner. -/
structure Book where
  work : List Layout
  choices : Sheet

abbrev Registry := List (Option Book)

def vacant : Book := ⟨[],[]⟩

def bookAt (reg : Registry) (j : Nat) : Book :=
  ((reg[j]?).join).getD vacant

theorem book_at {reg : Registry} {j : Nat} {b : Book}
    (atB : reg[j]? = some (some b)) : bookAt reg j = b := by
  rw [bookAt,atB]
  all_goals rfl

def Book.queue (b : Book) := firstQueue b.work

def expandKeys (keys : CPU.Slots) (xs : Sheet) : List Recipe :=
  keys.flatMap fun k => if k = standaloneKey then recipes xs else []

def Book.menu (b : Book) := expandKeys b.queue b.choices

def Book.mass (b : Book) := b.queue.count standaloneKey * (recipes b.choices).length

theorem expand_count (keys : CPU.Slots) (xs : Sheet) :
    (expandKeys keys xs).length = keys.count standaloneKey * (recipes xs).length := by
  induction keys with
  | nil => simp [expandKeys]
  | cons k ks ih =>
    unfold expandKeys at ih ⊢
    by_cases eq : k = standaloneKey
    · subst k
      have cs : (standaloneKey :: ks).count standaloneKey = ks.count standaloneKey + 1 := by
        simp
      rw [cs,Nat.add_mul,one_mul]
      rw [List.flatMap_cons,ite_eq_left (show standaloneKey = standaloneKey from rfl),
        List.length_append,ih]
      all_goals exact Nat.add_comm _ _
    · simp [ih,eq]

theorem menu_count (b : Book) : b.menu.length = b.mass :=
  expand_count b.queue b.choices

theorem menu_mem (b : Book) (r : Recipe) :
    r ∈ b.menu ↔ ∃ (i k : Nat) (a : Opening), b.queue[i]? = some standaloneKey ∧
      b.choices[k]? = some (some a) ∧ a.read = some r := by
  constructor
  · intro h
    obtain ⟨key,hk,got⟩ := List.mem_flatMap.mp h
    split at got
    · rename_i eq
      subst key
      obtain ⟨i,lt,atI⟩ := List.mem_iff_getElem.mp hk
      obtain ⟨k,a,atK,rd⟩ := (read_mem b.choices r).mp got
      exact ⟨i,k,a,by rw [List.getElem?_eq_getElem lt,atI],atK,rd⟩
    · contradiction
  · rintro ⟨i,k,a,atI,atK,rd⟩
    refine List.mem_flatMap.mpr ⟨standaloneKey,List.mem_of_getElem? atI,?_⟩
    rw [ite_eq_left rfl]
    exact (read_mem b.choices r).mpr ⟨k,a,atK,rd⟩

theorem vacant_menu : vacant.menu = [] := rfl

theorem actual_book {reg : Registry} {j : Nat} {r : Recipe}
    (mem : r ∈ (bookAt reg j).menu) :
    ∃ b, reg[j]? = some (some b) ∧ r ∈ b.menu := by
  unfold bookAt at mem
  cases atJ : reg[j]? with
  | none =>
    rw [atJ] at mem
    change r ∈ ([] : List Recipe) at mem
    cases mem
  | some x =>
    cases x with
    | none =>
      rw [atJ] at mem
      change r ∈ ([] : List Recipe) at mem
      cases mem
    | some b =>
      rw [atJ] at mem
      exact ⟨b,rfl,mem⟩

def atSlot (reg : Registry) (j : Nat) : List Route :=
  (bookAt reg j).menu.map fun r => ⟨j,.app,r.fields⟩

def plan (qs : List (Command U)) (scope : Nat) (reg : Registry) : DenseFirstCoverage.Plan U :=
  ⟨qs,(positions qs scope).flatMap (atSlot reg)⟩

/-- Count directly on the two pre-registered tables, before interpreting
any command. All original slots remain addressable. -/
def volume (qs : List (Command U)) (scope : Nat) (reg : Registry) :=
  ((positions qs scope).map fun j => (bookAt reg j).mass).sum

def fits (qs : List (Command U)) (scope : Nat) (reg : Registry) :=
  decide (volume qs scope reg ≤ 4095)

variable {qs : List (Command U)} {scope j : Nat} {reg : Registry}

theorem resolved_at {q : Command U} (atQ : qs[j]? = some q) (reg : Registry) :
    (atSlot reg j).filterMap (DenseFirstCoverage.resolve qs) =
      (bookAt reg j).menu.map (fun r => (DenseFirstCoverage.expected j q .app,r)) := by
  unfold atSlot
  generalize (bookAt reg j).menu = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hit : DenseFirstCoverage.resolve qs ⟨j,.app,r.fields⟩ =
        some (DenseFirstCoverage.expected j q .app,r) :=
      (DenseFirstCoverage.resolve_iff ..).mpr ⟨q,atQ,rfl,rfl⟩
    rw [List.map_cons,List.filterMap_cons,hit]
    simp only [ih,List.map_cons]

theorem entry_count (qs : List (Command U)) (scope : Nat) (reg : Registry) :
    (entries (plan qs scope reg)).length = volume qs scope reg := by
  have aux (js : List Nat) (inRange : ∀ j ∈ js, ∃ q, qs[j]? = some q) :
      ((js.flatMap (atSlot reg)).filterMap (DenseFirstCoverage.resolve qs)).length =
        (js.map fun j => (bookAt reg j).mass).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      obtain ⟨q,atQ⟩ := inRange j (List.mem_cons_self ..)
      have rest := ih (fun i hi => inRange i (List.mem_cons_of_mem j hi))
      rw [List.flatMap_cons,List.filterMap_append,List.length_append,resolved_at atQ reg,
        List.length_map,menu_count,rest,List.map_cons,List.sum_cons]
  apply aux (positions qs scope)
  intro j mem
  obtain ⟨q,atQ,_⟩ := (SubmissionBinding.positions_iff ..).mp mem
  exact ⟨q,atQ⟩

theorem declared_count (g : Programs) (qs : List (Command U)) (scope : Nat) (reg : Registry) :
    (declared g (plan qs scope reg)).length = volume qs scope reg := by
  unfold declared
  rw [List.length_map,entry_count]

theorem fits_iff (qs : List (Command U)) (scope : Nat) (reg : Registry) :
    fits qs scope reg = true ↔ (entries (plan qs scope reg)).length ≤ 4095 := by
  rw [fits,decide_eq_true_eq,entry_count]

theorem single_volume (idx : SubmissionBinding.index qs scope = some j) (reg : Registry) :
    volume qs scope reg = (bookAt reg j).mass := by
  rw [volume,(SubmissionBinding.index_iff ..).mp idx]
  simp

theorem queue_length (ks : CPU.Slots) : ks.count standaloneKey ≤ ks.length := by
  induction ks with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons,List.length_cons]
    split <;> omega

/-- Raw alternatives have no implicit component price. The ordinary
admission check bounds the queue factor, independently of their number. -/
theorem queue_bound (b : Book) (ok : admitted b.work = true) :
    b.mass ≤ 54 * (recipes b.choices).length := by
  exact Nat.mul_le_mul_right _ ((queue_length b.queue).trans (first_bound ok))

/-- A typed single candidate can be missing or malformed. In either
case there is no recipe, and the original cell is still in the sheet. -/
def single (ls : List Layout) (a : Option Opening) : Book := ⟨ls,[a]⟩

theorem single_bound (ls : List Layout) (a : Option Opening) (ok : admitted ls = true) :
    (single ls a).mass ≤ 54 := by
  have bound := queue_bound (single ls a) ok
  have count := cells_count [a]
  rw [List.length_singleton] at count
  change (single ls a).mass ≤ 54 * (recipes [a]).length at bound
  omega

/-- Both the committed bins and the two queue parts must account for
the actual eleven families. Slot order may differ. -/
def proper (ls : List Layout) : Bool :=
  match ls with
  | [] => false
  | l :: _ => CPU.slotsOK familyKeys (CPU.indices l.bins) &&
      CPU.slotsOK familyKeys l.queue

theorem proper_queue {ls : List Layout} (ok : proper ls = true) :
    (firstQueue ls).count standaloneKey = 1 := by
  cases ls with
  | nil => contradiction
  | cons l ls =>
    have perm := ((CPU.slots_spec ..).mp (Bool.and_eq_true_iff.mp ok).2).2
    have n : familyKeys.count standaloneKey = 1 := by decide +kernel
    exact (perm.count_eq standaloneKey).symm.trans n

theorem proper_mass (b : Book) (ok : proper b.work = true) :
    b.mass = (recipes b.choices).length := by
  unfold Book.mass Book.queue
  rw [proper_queue ok,one_mul]

theorem one_source (ls : List Layout) (a : Option Opening) (ok : proper ls = true) :
    (single ls a).mass ≤ 1 := by
  rw [proper_mass _ ok]
  change (recipes [a]).length ≤ 1
  have count := cells_count [a]
  rw [List.length_singleton] at count
  omega

/-- Identical registrations still occupy different alternative ordinals.
For any decodable input, the CPU checks on the very same schedule do
not bound the multiplicity of externally nominated routes. -/
theorem repeat_mass {a : Opening} {r : Recipe} (rd : a.read = some r)
    {ls : List Layout} (ok : proper ls = true) (n : Nat) :
    (Book.mk ls (List.replicate n (some a))).mass = n := by
  rw [proper_mass _ ok]
  change (recipes (List.replicate n (some a))).length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold recipes at ih ⊢
    have one : readCell (some a) = some r := rd
    rw [List.replicate_succ,List.filterMap_cons,one]
    simp only [List.length_cons,ih]

/-! ## Raw membership and explicit misses -/

def Recorded (qs : List (Command U)) (scope : Nat) (reg : Registry) (s : Stamp) (d : Fields) :=
  ∃ (j : Nat) (q : Command U) (b : Book) (i k : Nat) (a : Opening) (r : Recipe),
    qs[j]? = some q ∧ q.scope = scope ∧ reg[j]? = some (some b) ∧
    b.queue[i]? = some standaloneKey ∧ b.choices[k]? = some (some a) ∧ a.read = some r ∧
    s = DenseFirstCoverage.expected j q .app ∧ r.fields = d

theorem check_iff (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (s : Stamp) (r : Recipe) :
    DenseFirstCoverage.check (plan qs scope reg) s r.fields = true ↔
      Recorded qs scope reg s r.fields := by
  rw [DenseFirstCoverage.check_iff]
  constructor
  · rintro ⟨z,h,q,atQ,stamp,eq⟩
    change z ∈ (positions qs scope).flatMap (atSlot reg) at h
    obtain ⟨j,pos,slot⟩ := List.mem_flatMap.mp h
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp slot
    obtain ⟨b,atB,menu⟩ := actual_book mem
    obtain ⟨i,k,a,atI,atK,rd⟩ := (menu_mem b t).mp menu
    obtain ⟨q',atQ',sc⟩ := (SubmissionBinding.positions_iff ..).mp pos
    change qs[j]? = some q at atQ
    have same := Option.some.inj (atQ'.symm.trans atQ)
    subst q'
    exact ⟨j,q,b,i,k,a,t,atQ,sc,atB,atI,atK,rd,stamp,eq⟩
  · rintro ⟨j,q,b,i,k,a,t,atQ,sc,atB,atI,atK,rd,stamp,eq⟩
    have pos := (SubmissionBinding.positions_iff qs scope j).mpr ⟨q,atQ,sc⟩
    have mem : t ∈ (bookAt reg j).menu := by
      rw [book_at atB]
      exact (menu_mem b t).mpr ⟨i,k,a,atI,atK,rd⟩
    refine ⟨⟨j,.app,t.fields⟩,?_,q,atQ,stamp,eq⟩
    exact List.mem_flatMap.mpr ⟨j,pos,List.mem_map.mpr ⟨t,mem,rfl⟩⟩

def CoveredRow (qs : List (Command U)) (scope : Nat) (reg : Registry) (a : Attempt A) :=
  ∃ s r, a.stamp = some s ∧ a.work = some (.coded r) ∧ Recorded qs scope reg s r.fields

theorem row_iff (qs : List (Command U)) (scope : Nat) (reg : Registry) (a : Attempt A) :
    assigned (plan qs scope reg) a = true ↔ CoveredRow qs scope reg a := by
  rw [DenseFirstCoverage.assigned_iff]
  constructor
  · rintro ⟨s,r,st,w,raw⟩
    exact ⟨s,r,st,w,(check_iff ..).mp ((DenseFirstCoverage.check_iff ..).mpr raw)⟩
  · rintro ⟨s,r,st,w,raw⟩
    exact ⟨s,r,st,w,(DenseFirstCoverage.check_iff ..).mp ((check_iff ..).mpr raw)⟩

theorem missed_row (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (xs : List (Attempt A)) (a : Attempt A) :
    a ∈ unassigned (plan qs scope reg) xs ↔
      a ∈ xs ∧ ¬ CoveredRow qs scope reg a := by
  rw [DenseFirstCoverage.mem_unassigned,← row_iff]
  cases assigned (plan qs scope reg) a <;> simp

/-- Exactly the pre-existing attempt list is split, regardless of its
focus, the presence of a receipt, or any exit status in the payload. -/
theorem history_count (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (xs : List (Attempt A)) :
    (unassigned (plan qs scope reg) xs).length +
      (xs.filter (assigned (plan qs scope reg))).length = xs.length :=
  DenseFirstCoverage.ledger_size _ _

theorem absent_queue {b : Book} (absent : standaloneKey ∉ b.queue) : b.menu = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r h
  obtain ⟨_,_,_,atI,_⟩ := (menu_mem b r).mp h
  exact absent (List.mem_of_getElem? atI)

/-! ## Independent admission and readback -/

section Readback

open WorkStops.CPU
open CPU.Reservation (Output)
open CPU.Matches (Capture)

def recordedLayouts (t : Output D) : List Layout :=
  t.runs.map (fun c => layoutOf c.dispatch)

/-- The comparison includes empty bins, both queue parts, repeats
and the order of stages. It ignores answers and commitment payloads. -/
def queuesMatch (b : Book) (t : Output D) : Bool :=
  decide (b.work = recordedLayouts t)

theorem ticket_admitted {xs : List (Reservation.Attempt D)} {used : Bool} {t : Output D}
    (paid : Reservation.replay quota used xs = true) (hit : t ∈ Reservation.returned xs) :
    admitted (recordedLayouts t) = true ∧ Reservation.jobs xs ≤ 54 ∧ t.final.1 ≤ 5 := by
  obtain ⟨_,_,_,jobs,_,matched,ok⟩ := Reservation.sole_output paid hit
  have lim := (Reservation.quota paid hit quota).mp ok
  refine ⟨?_,jobs.le.trans lim.1,lim.2.2⟩
  rw [Reservation.chronological paid hit] at ok
  have checked := (CPU.check_perm quota (CPU.Matches.projection matched)).mp ok
  rw [← reverse_admitted,admitted,recordedLayouts]
  have eq : (t.runs.map fun c => layoutOf c.dispatch).reverse =
      (t.runs.map Capture.dispatch).reverse.map layoutOf := by
    rw [List.map_reverse,List.map_map]
    all_goals rfl
  rw [eq,pipeline]
  exact checked

theorem admitted_match {xs : List (Reservation.Attempt D)} {used : Bool} {t : Output D}
    {b : Book} (paid : Reservation.replay quota used xs = true)
    (hit : t ∈ Reservation.returned xs) (test : queuesMatch b t = true) :
    admitted b.work = true := by
  rw [show b.work = recordedLayouts t from of_decide_eq_true test]
  exact (ticket_admitted paid hit).1

theorem scope_bound {log : SourceReadback.Log} {xs : List (Reservation.Attempt D)}
    {used : Bool} (link : SourceReadback.aligned log qs scope xs = true)
    (paid : Reservation.replay quota used xs = true) :
    (positions qs scope).length ≤ (if used then 0 else 1) := by
  rw [SourceReadback.multiplicity link]
  exact ((Reservation.replay_spec ..).mp paid).2

theorem spent_scope {log : SourceReadback.Log} {xs : List (Reservation.Attempt D)}
    (link : SourceReadback.aligned log qs scope xs = true)
    (paid : Reservation.replay quota true xs = true) (reg : Registry) :
    entries (plan qs scope reg) = [] := by
  rw [← List.length_eq_zero_iff,entry_count,volume,SourceReadback.spent link paid]
  rfl

/-- Recover queue membership from a check of the layout against the
eleven concrete family keys, without having to know the lookup winner. -/
theorem exists_index {ls : List Layout} (ok : proper ls = true) :
    ∃ i : Nat, (firstQueue ls)[i]? = some standaloneKey := by
  have mem : standaloneKey ∈ firstQueue ls := by
    cases ls with
    | nil => contradiction
    | cons l ls =>
      have p := ((CPU.slots_spec ..).mp (Bool.and_eq_true_iff.mp ok).2).2
      have inside : standaloneKey ∈ familyKeys := by decide +kernel
      exact p.mem_iff.mp inside
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,by rw [List.getElem?_eq_getElem lt,eq]⟩

/-- A returned scope only checks the preselection. Even this theorem
does not infer preselection from the existence of a return. -/
theorem returned_bound {log : SourceReadback.Log} {xs : List (Reservation.Attempt D)}
    {used : Bool} {t : Output D} {ls : List Layout} {a : Option Opening}
    (link : SourceReadback.aligned log qs scope xs = true)
    (paid : Reservation.replay quota used xs = true) (hit : t ∈ Reservation.returned xs)
    (idx : SubmissionBinding.index qs scope = some j)
    (atJ : reg[j]? = some (some (single ls a)))
    (test : queuesMatch (single ls a) t = true) :
    (positions qs scope).length = 1 ∧ (entries (plan qs scope reg)).length ≤ 54 := by
  have count := (SourceReadback.multiplicity link).trans (Reservation.sole_output paid hit).2.1
  rw [entry_count,single_volume idx,book_at atJ]
  exact ⟨count,single_bound ls a (admitted_match paid hit test)⟩

end Readback

section Matched

open WorkStops.CPU
open NativeChain (Layer)

/-- The reverse chain still constrains every original dispatch.
There is no permutation or deduplication of the command archive. -/
theorem linked_slot {ds : List (CPU.Dispatch D)} {ls : List Layer}
    (chain : List.Forall₂ CPU.Dispatch.Linked ds ls)
    {d : CPU.Dispatch D} (mem : d ∈ ds) :
    (layoutOf d).queue.Nodup ∧ (layoutOf d).queue.Perm (CPU.indices d.caps.bins) := by
  induction chain with
  | nil => cases mem
  | cons link _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst d
      obtain ⟨_,p,nd,caps,_⟩ := link
      exact ⟨p.nodup_iff.mpr nd,p.trans caps⟩
    · exact ih tail

theorem captured_slot {xs : List (Reservation.Attempt D)} {used : Bool}
    {t : Reservation.Output D} {c : CPU.Matches.Capture D}
    (paid : Reservation.replay quota used xs = true) (hit : t ∈ Reservation.returned xs)
    (mem : c ∈ t.runs) :
    (layoutOf c.dispatch).queue.Nodup ∧
      (layoutOf c.dispatch).queue.Perm (CPU.indices c.dispatch.caps.bins) := by
  have matchesRun := (Reservation.sole_output paid hit).2.2.2.2.2.1
  have jobs := ((CPU.run_spec ..).mp (Bool.and_eq_true_iff.mp matchesRun).2).1
  exact linked_slot (d := c.dispatch) (CPU.chain_coverage jobs).1
    (List.mem_reverse.mpr (List.mem_map.mpr ⟨c,mem,rfl⟩))

/-- With a returned ticket, the eleven owner bins suffice. The
recorded cached and replayed rows must then give the same permutation. -/
theorem captured_proper {xs : List (Reservation.Attempt D)} {used : Bool}
    {t : Reservation.Output D} {c : CPU.Matches.Capture D} {cs : List (CPU.Matches.Capture D)}
    (paid : Reservation.replay quota used xs = true) (hit : t ∈ Reservation.returned xs)
    (head : t.runs = c :: cs)
    (bins : CPU.slotsOK familyKeys (CPU.indices c.dispatch.caps.bins) = true) :
    proper (recordedLayouts t) = true := by
  have mem : c ∈ t.runs := by rw [head]; exact List.mem_cons_self ..
  have perm := (captured_slot paid hit mem).2
  obtain ⟨nd,p⟩ := (CPU.slots_spec ..).mp bins
  rw [recordedLayouts,head,List.map_cons,proper,Bool.and_eq_true]
  exact ⟨bins,(CPU.slots_spec ..).mpr ⟨nd,p.trans perm.symm⟩⟩

/-- This inequality needs no owner-layout assumption. A ticket can
even lack the application standaloneKey key. -/
theorem matched_count {xs : List (Reservation.Attempt D)} {used : Bool}
    {t : Reservation.Output D} {b : Book}
    (paid : Reservation.replay quota used xs = true) (hit : t ∈ Reservation.returned xs)
    (test : queuesMatch b t = true) : b.queue.count standaloneKey ≤ 1 := by
  have nd : b.queue.Nodup := by
    rw [Book.queue,show b.work = recordedLayouts t from of_decide_eq_true test,recordedLayouts]
    cases eq : t.runs with
    | nil => exact List.nodup_nil
    | cons c cs =>
      have mem : c ∈ t.runs := by rw [eq]; exact List.mem_cons_self ..
      exact (captured_slot paid hit mem).1
  by_cases mem : standaloneKey ∈ b.queue
  · exact (List.nodup_iff_count_eq_one.mp nd standaloneKey mem).le
  · have zero (xs : CPU.Slots) (no : standaloneKey ∉ xs) : xs.count standaloneKey = 0 := by
      induction xs with
      | nil => rfl
      | cons k xs ih =>
        have ne : k ≠ standaloneKey := by
          rintro rfl
          exact no (List.mem_cons_self ..)
        have tail : standaloneKey ∉ xs := fun h => no (List.mem_cons_of_mem k h)
        simp [ne,ih tail]
    exact (zero _ mem).le.trans (Nat.zero_le _)

theorem matched_mass {xs : List (Reservation.Attempt D)} {used : Bool}
    {t : Reservation.Output D} {b : Book}
    (paid : Reservation.replay quota used xs = true) (hit : t ∈ Reservation.returned xs)
    (test : queuesMatch b t = true) : b.mass ≤ b.choices.length := by
  have le := Nat.mul_le_mul_right (recipes b.choices).length (matched_count paid hit test)
  rw [one_mul] at le
  have cells := cells_count b.choices
  unfold Book.mass
  omega

end Matched

/-! ## One optional file set per request in a fixed dispatch table

The two queue parts carry their own ordinal positions. The second
projection is a preselected alternative for that job, including a
vacant slot. It is never filled from a submission. Only the first
program has the application owner. Later programs are still metered.
-/

abbrev JobSlot := CPU.Matches.Key × Option Opening

structure Stage where
  bins : CPU.Slots
  cached : List JobSlot
  replay : List JobSlot

def Stage.layout (s : Stage) : Layout :=
  ⟨s.bins,s.cached.map Prod.fst,s.replay.map Prod.fst⟩

def eligible (js : List JobSlot) : Sheet :=
  js.filterMap fun x => if x.1 = standaloneKey then some x.2 else none

def jobBook (ss : List Stage) : Book :=
  ⟨ss.map Stage.layout,match ss with
   | [] => []
   | s :: _ => eligible (s.cached ++ s.replay)⟩

abbrev JobTable := List (Option (List Stage))

def register (table : JobTable) : Registry := table.map (Option.map jobBook)

theorem registered_at {table : JobTable} {ss : List Stage} {i : Nat}
    (hit : table[i]? = some (some ss)) : (register table)[i]? = some (some (jobBook ss)) := by
  rw [register,List.getElem?_map,hit]
  all_goals rfl

theorem eligible_count (js : List JobSlot) :
    (eligible js).length = (js.map Prod.fst).count standaloneKey := by
  induction js with
  | nil => rfl
  | cons x xs ih =>
    unfold eligible at ih ⊢
    by_cases eq : x.1 = standaloneKey
    · simp [eq,ih]
    · simp [eq,ih]

theorem job_count (ss : List Stage) :
    (jobBook ss).choices.length = (jobBook ss).queue.count standaloneKey := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    change (eligible (s.cached ++ s.replay)).length =
      (s.cached.map Prod.fst ++ s.replay.map Prod.fst).count standaloneKey
    rw [eligible_count,List.map_append]

/-- Every eligible opening on this table actually occurs at an
original queued coordinate. Ineligible or absent cells cannot supply it. -/
theorem job_cell (s : Stage) (ss : List Stage) (a : Option Opening) :
    a ∈ (jobBook (s :: ss)).choices ↔
      ∃ i : Nat, (s.cached ++ s.replay)[i]? = some (standaloneKey,a) := by
  change a ∈ eligible (s.cached ++ s.replay) ↔ _
  constructor
  · intro mem
    obtain ⟨⟨k,z⟩,atK,h⟩ := List.mem_filterMap.mp mem
    change (if k = standaloneKey then some z else none) = some a at h
    split at h
    · rename_i eq
      subst k
      have ze := Option.some.inj h
      subst z
      exact List.mem_iff_getElem?.mp atK
    · contradiction
  · rintro ⟨i,h⟩
    exact List.mem_filterMap.mpr ⟨(standaloneKey,a),List.mem_of_getElem? h,by simp⟩

/-- A conservative cross product even for duplicate queued requests.
No successful run or uniqueness test is used. Both factors are
bounded by the lookup reservation on this particular typed table. -/
theorem job_bound (ss : List Stage) (paid : admitted (jobBook ss).work = true) :
    (jobBook ss).mass ≤ 2916 := by
  have le : (jobBook ss).queue.count standaloneKey ≤ 54 := by
    have len : (jobBook ss).queue.length ≤ 54 := first_bound paid
    exact le_trans (queue_length _) len
  have count := cells_count (jobBook ss).choices
  rw [job_count] at count
  have ok : (recipes (jobBook ss).choices).length ≤ 54 := by omega
  exact (queue_bound (jobBook ss) paid).trans (Nat.mul_le_mul_left 54 ok)

theorem proper_job (ss : List Stage) (ok : proper (jobBook ss).work = true) :
    (jobBook ss).choices.length = 1 ∧ (jobBook ss).mass ≤ 1 := by
  have n := (job_count ss).trans (proper_queue ok)
  have c := cells_count (jobBook ss).choices
  rw [proper_mass _ ok]
  exact ⟨n,by omega⟩

theorem live_job (s : Stage) (ss : List Stage) {a : Opening} {r : Recipe}
    (ok : proper (jobBook (s :: ss)).work = true)
    {i : Nat} (atI : (s.cached ++ s.replay)[i]? = some (standaloneKey,some a))
    (rd : a.read = some r) : (jobBook (s :: ss)).mass = 1 := by
  have cell := (job_cell s ss (some a)).mpr ⟨i,atI⟩
  have mem : r ∈ recipes (jobBook (s :: ss)).choices :=
    List.mem_filterMap.mpr ⟨some a,cell,rd⟩
  obtain ⟨_,lt,_⟩ := List.mem_iff_getElem.mp mem
  have le := (proper_job (s :: ss) ok).2
  rw [proper_mass _ ok] at le ⊢
  omega

/-- Allocate by the original queue ordinal. Missing file cells are
vacant. A file past the end has no queued job and cannot issue a route. -/
def attachFiles : CPU.Slots → Sheet → List JobSlot
  | [], _ => []
  | k :: ks, fs => (k,fs.head?.getD none) :: attachFiles ks fs.tail

theorem attached_keys (ks : CPU.Slots) (fs : Sheet) :
    (attachFiles ks fs).map Prod.fst = ks := by
  induction ks generalizing fs with
  | nil => rfl
  | cons k ks ih => rw [attachFiles,List.map_cons,ih]

theorem attached_position {ks : CPU.Slots} {key : CPU.Matches.Key} {i : Nat}
    (atI : ks[i]? = some key) (fs : Sheet) :
    (attachFiles ks fs)[i]? = some (key,(fs[i]?).join) := by
  induction ks generalizing i fs with
  | nil => simp at atI
  | cons k ks ih =>
    cases i with
    | zero =>
      have eq : k = key := Option.some.inj atI
      subst k
      cases fs <;> rfl
    | succ i =>
      have rest : ks[i]? = some key := by simpa using atI
      cases fs with
      | nil => simpa [attachFiles] using ih rest []
      | cons a fs => simpa [attachFiles] using ih rest fs

/-- A raw pre-work order can use Unit as its cap payload. Only the
bin lengths and the two dispatch lists are read. The sheet for each
queue is indexed separately and can include failed or empty slots. -/
structure Order (D : Type) where
  dispatch : CPU.Dispatch D
  cached : Sheet
  replay : Sheet

def Order.stage (o : Order D) : Stage :=
  ⟨o.dispatch.caps.bins,attachFiles o.dispatch.cached o.cached,
    attachFiles o.dispatch.replay o.replay⟩

def Order.orphans (o : Order D) :=
  (o.cached.drop o.dispatch.cached.length,o.replay.drop o.dispatch.replay.length)

theorem stage_layout (o : Order D) : o.stage.layout = layoutOf o.dispatch := by
  simp only [Order.stage,Stage.layout,attached_keys,layoutOf]

theorem orders_admitted (os : List (Order D)) :
    admitted (jobBook (os.map Order.stage)).work =
      CPU.check quota (CPU.pipeline (os.map Order.dispatch)) := by
  have eq : (jobBook (os.map Order.stage)).work = (os.map Order.dispatch).map layoutOf := by
    change (os.map Order.stage).map Stage.layout = _
    simp only [List.map_map,Function.comp_def,stage_layout]
  rw [eq,admitted,pipeline]

abbrev Archive (D : Type) := List (Option (List (Order D)))

def issue (input : Archive D) : JobTable :=
  input.map (Option.map (List.map Order.stage))

theorem issue_at {input : Archive D} {os : List (Order D)}
    (atJ : input[j]? = some (some os)) :
    (issue input)[j]? = some (some (os.map Order.stage)) := by
  rw [issue,List.getElem?_map,atJ]
  all_goals rfl

/-- This test can be run without an observation. No totality of
the file archive is required for the price of the declared subset. -/
def preflight (qs : List (Command U)) (scope : Nat) (table : JobTable) :=
  decide ((positions qs scope).length ≤ 1) &&
    (positions qs scope).all (fun i => admitted (bookAt (register table) i).work)

theorem job_at (table : JobTable) (j : Nat) :
    bookAt (register table) j = jobBook (((table[j]?).join).getD []) := by
  rw [bookAt,register,List.getElem?_map]
  cases table[j]? with
  | none => rfl
  | some x => cases x <;> rfl

theorem preflight_bound {table : JobTable} (ok : preflight qs scope table = true) :
    (entries (plan qs scope (register table))).length ≤ 2916 := by
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨small,paid⟩ := ok
  rw [entry_count,volume]
  cases eq : positions qs scope with
  | nil => exact Nat.zero_le _
  | cons j js =>
    rw [eq,List.length_cons] at small
    have nil : js = [] := List.length_eq_zero_iff.mp (by omega)
    subst js
    have one := paid j (by rw [eq]; exact List.mem_cons_self ..)
    rw [job_at] at one
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,job_at]
    exact job_bound _ one

theorem reservation_preflight {log : SourceReadback.Log} {table : JobTable}
    {xs : List (CPU.Reservation.Attempt D)} {used : Bool}
    (link : SourceReadback.aligned log qs scope xs = true)
    (paid : CPU.Reservation.replay quota used xs = true)
    (queues : (positions qs scope).all
      (fun i => admitted (bookAt (register table) i).work) = true) :
    preflight qs scope table = true := by
  have le := scope_bound link paid
  have few : (positions qs scope).length ≤ 1 := le.trans (by split <;> decide)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true few,queues⟩

/-! ## Independent file comparison at the observed draw -/

noncomputable section

section Submission

open DenseFoldResidual (Submission)

/-- Reconstruct a retained invocation from the submitted comparison
files and a scheduler code. This does not modify the registration. -/
def report (d : Submission) (code : Nat) : Fields :=
  ⟨d.jobs,d.view,d.e,code,none⟩

@[instance_reducible] private def stripeEqual : DecidableEq Masks.Stripe := by
  intro a b
  cases a with
  | fill x =>
    cases b with
    | fill y => exact decidable_of_iff (x = y) (by rw [Masks.Stripe.fill.injEq])
    | literal _ => exact isFalse (by intro e; cases e)
  | literal x =>
    cases b with
    | fill _ => exact isFalse (by intro e; cases e)
    | literal y => exact decidable_of_iff (x = y) (by rw [Masks.Stripe.literal.injEq])

attribute [local instance] stripeEqual

@[instance_reducible] private def jobEqual : DecidableEq Masks.Job := by
  rintro ⟨h,n,c⟩ ⟨h',n',c'⟩
  exact decidable_of_iff (h = h' ∧ n = n' ∧ c = c') (by rw [Masks.Job.mk.injEq])

attribute [local instance] jobEqual

def observedRun (a : Opening) (d : Submission) (code : Nat) : Bool :=
  match App.readRun d.sm d.em with
  | none => false
  | some run =>
    decide (a.owner = d.owner ∧ a.scheduler = code ∧
      a.external = Statement.challenges (Statement.workSeed (App.seed d.view) run.lo run.hi) ∧
      a.columns = List.ofFn d.jobs)

theorem columns_eq (a : Opening) (n : a.columns.length = 11) :
    a.columns = List.ofFn (a.jobs n) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,n]
  · intro i hi hj
    rw [List.getElem_ofFn]
    all_goals rfl

/-- Every registered submission provides a well-sized comparison
argument, even if no predeclaration covers it. -/
theorem prepared_report {d : Submission} (ok : d.ok = true) (code : Nat) :
    ∃ r, DenseFirstCoverage.prepare (report d code) = some r := by
  obtain ⟨_,_,_,c⟩ := DenseFoldResidual.registered ok
  obtain ⟨_,_,draw⟩ := c.memory
  have top : d.view.tops.length = 8 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp c.top).1
  have width := (App.tower_words draw).1
  exact ⟨⟨report d code,top,width⟩,(DenseFirstCoverage.prepare_fields ..).mpr rfl⟩

/-- The argument comparison uses the memory event recorded for this
submission and the full eleven job files. It supplies no link between
a generated proof and a separately submitted proof. -/
theorem observed_iff {a : Opening} {r : Recipe} {d : Submission}
    (rd : a.read = some r) (ok : d.ok = true) (code : Nat) :
    observedRun a d code = true ↔ r.fields = report d code := by
  obtain ⟨n,good,fields⟩ := (opening_iff a r).mp rd
  have dec := ((good_iff a n).mp good).1
  obtain ⟨_,_,_,c⟩ := DenseFoldResidual.registered ok
  obtain ⟨run,found,draw⟩ := c.memory
  simp only [App.checkedDraw,decide_eq_true_eq] at draw
  simp only [observedRun,found,decide_eq_true_eq,← draw.2.2.2.2.2,← fields]
  constructor
  · rintro ⟨owner,sched,ext,cols⟩
    have jobs : a.jobs n = d.jobs :=
      List.ofFn_injective ((columns_eq a n).symm.trans cols)
    simp only [Opening.fields,report,jobs,owner,sched,ext,DenseFoldResidual.Submission.view]
  · intro eq
    have base : App.parse a.owner = d.view := congrArg Fields.base eq
    have jobs : a.jobs n = d.jobs := congrArg Fields.jobs eq
    refine ⟨?_,congrArg Fields.scheduler eq,congrArg Fields.extra eq,?_⟩
    · exact (App.canonical_owner dec).2.2.2.1.trans
        ((congrArg App.image base).trans (App.canonical_owner c.decoded).2.2.2.1.symm)
    · exact (columns_eq a n).trans (congrArg List.ofFn jobs)

/-- Exact file-level coverage, including arbitrary order and
multiplicity in the predeclared registry. -/
theorem observed_recorded {d : Submission} (ok : d.ok = true) (code : Nat)
    (qs : List (Command U)) (scope : Nat) (reg : Registry) (s : Stamp) :
    Recorded qs scope reg s (report d code) ↔
      ∃ (j : Nat) (q : Command U) (b : Book) (i k : Nat) (a : Opening) (r : Recipe),
        qs[j]? = some q ∧ q.scope = scope ∧ reg[j]? = some (some b) ∧
        b.queue[i]? = some standaloneKey ∧ b.choices[k]? = some (some a) ∧ a.read = some r ∧
        s = DenseFirstCoverage.expected j q .app ∧ observedRun a d code = true := by
  constructor
  · rintro ⟨j,q,b,i,k,a,r,atQ,sc,atB,atI,atK,rd,st,eq⟩
    exact ⟨j,q,b,i,k,a,r,atQ,sc,atB,atI,atK,rd,st,(observed_iff rd ok code).mpr eq⟩
  · rintro ⟨j,q,b,i,k,a,r,atQ,sc,atB,atI,atK,rd,st,obs⟩
    exact ⟨j,q,b,i,k,a,r,atQ,sc,atB,atI,atK,rd,st,(observed_iff rd ok code).mp obs⟩

#print axioms stripeEqual
#print axioms jobEqual
end Submission

/-! ## Original joint population

The command archive, pre-work registry and policy interpreters are
parameters outside the history. The same count works for every history,
including an adaptively selected row or no selection at all.
-/

open DenseFirstCoverage (History anyClear anyMiss anyOther)
open DenseFirstJoint (units)

theorem misses (g : Programs) (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (h : History m A) (x : Population m) :
    missedSources (declared g (plan qs scope reg)) (DenseFirstCoverage.pick g h) x ↔
      ∃ j a i r, (h x).focus = some j ∧ (h x).rows[j]? = some a ∧
        (a ∈ (h x).rows ∧ ¬ CoveredRow qs scope reg a) ∧
        a.work = some i ∧ a.receipt = some r ∧
        DenseKeptTransfer.clears r.session (actual g i).jobs ∧
        compareAt (declared g (plan qs scope reg)) m (DenseDomain.oracle (sample x))
          (actual g i) = false := by
  rw [DenseFirstAgreement.missed_eq,DenseFirstCoverage.unresolved_ledger]
  simp only [missed_row]

/-- Available even if the independent table is oversized. -/
theorem withLedger (g : Programs) (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (h : History m A) (space : 192 ≤ m+10) :
    let as := declared g (plan qs scope reg)
    let sel := DenseFirstCoverage.pick g h
    chance (clearing sel) ≤ chance (missedSources as sel) + chance (residual as sel) +
      DenseFirstCoverage.cost as :=
  DenseFirstAgreement.withLedger g (plan qs scope reg) h space

/-- Two bounds on the same experiment. The second ranges over every
row, including all nonselected attempts and overlapping occurrences.
These are alternate bounds, not additive charges. -/
def Charge (g : Programs) (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (h : History m A) : Prop :=
  let p := plan qs scope reg
  let as := declared g p
  let sel := DenseFirstCoverage.pick g h
  let debit := (DenseFirstJoint.units (volume qs scope reg) : ℚ) / 2^209
  (chance (clearing sel) ≤ chance (missedSources as sel) + chance (residual as sel) + debit) ∧
    chance (anyClear g h) ≤ chance (anyMiss g p h) +
      chance (fun x => ¬ anyMiss g p h x ∧ anyOther g p h x) + debit

theorem units209 (g : Programs) (qs : List (Command U)) (scope : Nat) (reg : Registry)
    (h : History m A) (space : 192 ≤ m+10) (small : fits qs scope reg = true) :
    Charge g qs scope reg h := by
  have le := (fits_iff ..).mp small
  have len : (declared g (plan qs scope reg)).length ≤ 4095 := by
    rw [declared_count,← entry_count]
    exact le
  dsimp only [Charge]
  rw [← declared_count g qs scope reg]
  refine ⟨DenseFirstAgreement.units209 g (plan qs scope reg) h space le,?_⟩
  exact (DenseFirstCoverage.all_attempts g (plan qs scope reg) h space).trans
    (add_le_add_right (DenseFirstJoint.rounds_up _ len) _)

/-- An independently selected command with a typed job table.
No release, readback, assignment, successful call or receipt premise. -/
theorem job_units {table : JobTable} {ss : List Stage}
    (idx : SubmissionBinding.index qs scope = some j)
    (atJ : table[j]? = some (some ss)) (paid : admitted (jobBook ss).work = true)
    (g : Programs) (h : History m A) (space : 192 ≤ m+10) :
    (entries (plan qs scope (register table))).length ≤ 2916 ∧
      Charge g qs scope (register table) h := by
  have le : (entries (plan qs scope (register table))).length ≤ 2916 := by
    rw [entry_count,single_volume idx,book_at (registered_at atJ)]
    exact job_bound ss paid
  exact ⟨le,units209 g qs scope _ h space ((fits_iff ..).mpr (le.trans (by decide)))⟩

/-- The exact count is zero for an absent command scope. Its history
and both exception ledgers are still present. -/
theorem empty_units (no : positions qs scope = []) (reg : Registry)
    (g : Programs) (h : History m A) (space : 192 ≤ m+10) :
    (entries (plan qs scope reg)).length = 0 ∧ Charge g qs scope reg h := by
  have zero : (entries (plan qs scope reg)).length = 0 := by
    rw [entry_count,volume,no]
    all_goals rfl
  exact ⟨zero,units209 g qs scope reg h space ((fits_iff ..).mpr (by omega))⟩

/-- One explicit test for a longer independent sheet. In the proper
application layout this is exactly a count of decodable nominations.
No comparison with the size of the space of possible inputs. -/
theorem sheet_test {b : Book} (idx : SubmissionBinding.index qs scope = some j)
    (atJ : reg[j]? = some (some b)) (ok : proper b.work = true) :
    fits qs scope reg = true ↔ (recipes b.choices).length ≤ 4095 := by
  rw [fits,decide_eq_true_eq,single_volume idx,book_at atJ,proper_mass b ok]

/-- The deployment label is held fixed upstream of the experiment.
The constructor does not call labels, obs, build, result or decisions. -/
def forSelection (d : ReleaseCensus.Inputs C T U B K A D) (label : T) (table : JobTable) :=
  plan d.commands (d.jobs label).app.scope (register table)

theorem selection_units {P : Type} (d : ReleaseCensus.Inputs C T U B K A D)
    (label : T) (table : JobTable) {ss : List Stage}
    (idx : SubmissionBinding.index d.commands (d.jobs label).app.scope = some j)
    (atJ : table[j]? = some (some ss))
    (paid : admitted (jobBook ss).work = true)
    (g : Programs) (h : History m P) (space : 192 ≤ m+10) :
    (entries (forSelection d label table)).length ≤ 2916 ∧
      Charge g d.commands (d.jobs label).app.scope (register table) h :=
  job_units idx atJ paid g h space

/-! ## Release readback

The following implications audit a pre-existing job table. The ticket
is never an input to jobBook, register, plan or forSelection. -/

section Release

variable {bits : Nat} {bad : Adapter.Reader} {log : SourceReadback.Log}
  {b : FixedExecution.Bound U} {eng : FixedExecution.Engine B K A}
  {ev : BudgetProjection.Evidence D} {src : SubmissionBinding.Source}
  {v : SubmissionBinding.Row U D} {table : JobTable} {ss : List Stage}
  {snaps : List DispatchRecord.Snapshot}

def orderAt (qs : List (Command U)) (scope : Nat) (table : JobTable) :=
  (SubmissionBinding.index qs scope).bind fun k => (table[k]?).join

theorem order_iff (qs : List (Command U)) (scope : Nat) (table : JobTable) (ss : List Stage) :
    orderAt qs scope table = some ss ↔
      ∃ j : Nat, SubmissionBinding.index qs scope = some j ∧ table[j]? = some (some ss) := by
  unfold orderAt
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j,idx,h⟩
    refine ⟨j,idx,?_⟩
    cases eq : table[j]? with
    | none => rw [eq] at h; contradiction
    | some x =>
      rw [eq] at h
      exact congrArg some (show x = some ss from h)
  · rintro ⟨j,idx,h⟩
    exact ⟨j,idx,by rw [h]; all_goals rfl⟩

/-- Even without checking for eleven bins, the matched ticket forces
at most one slot. An empty or malformed job file set remains possible.
The independent bound concerns the whole history, not the ticket event. -/
theorem release_units {P : Type}
    (p : SourceReadback.Certificate bits bad log qs b eng ev src v)
    (ord : orderAt qs b.app.scope table = some ss)
    (sync : queuesMatch (jobBook ss) v.ticket = true)
    (g : Programs) (h : History m P) (space : 192 ≤ m+10) :
    admitted (jobBook ss).work = true ∧
      (entries (plan qs b.app.scope (register table))).length ≤ 1 ∧
      Charge g qs b.app.scope (register table) h := by
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu p.source
  obtain ⟨j,idx,atJ⟩ := (order_iff ..).mp ord
  have ok := admitted_match paid hit sync
  have le := (matched_mass paid hit sync).trans
    ((job_count ss).le.trans (matched_count paid hit sync))
  refine ⟨ok,?_,(job_units idx atJ ok g h space).2⟩
  rw [entry_count,single_volume idx,book_at (registered_at atJ)]
  exact le

/-- Obtain the stamp from the actual first recorded frame and
snapshot, the command assignment and the fixed caller transition. -/
theorem certified_stamp [DecidableEq U]
    (p : SourceReadback.Certificate bits bad log qs b eng ev src v)
    (snap : DispatchRecord.check b eng (Chronology.seen ev.journal) v.observed.frames snaps = true) :
    ∃ j frame z, SubmissionBinding.index qs b.app.scope = some j ∧
      qs[j]? = some v.command.cmd ∧ v.observed.frames[0]? = some frame ∧
      snaps[0]? = some z ∧ DenseFirstCoverage.observed j b.app.scope 0 frame z =
        some (DenseFirstCoverage.expected j v.command.cmd .app) := by
  have creds := SourceReadback.credentials p
  obtain ⟨j,idx,atQ,stamp⟩ :=
    DenseFirstCoverage.application eng.fsv p.cmd creds.1 p.source.batch creds.2.1
  obtain ⟨x,tail,_,_,_,rows,old,edge,_⟩ :=
    FixedExecution.candidate b eng (Chronology.seen ev.journal) (SourceReadback.request p).1
  have verified : DispatchRecord.checkRows b.app eng.fsv
      (FixedExecution.atView (FixedExecution.driver b.app eng)
        (Chronology.seen ev.journal)).state.frames.reverse v.observed.frames snaps = true := snap
  rw [rows] at verified
  obtain ⟨row,first,app⟩ := DispatchRecord.first (r := x) (rs := tail) (.cons old edge)
  obtain ⟨frame,z,atF,atS,seen⟩ := DenseFirstCoverage.snapshot j verified first
  rw [app,stamp] at seen
  exact ⟨j,frame,z,idx,atQ,atF,atS,seen⟩

/-- Read the same job at its actual queue position. The application
ordinal and the registration ordinal are independent coordinates. -/
theorem job_registered {s : Stage} {i : Nat} {q : Command U} {a : Opening} {r : Recipe}
    (atQ : qs[j]? = some q) (sc : q.scope = scope)
    (atJ : table[j]? = some (some (s :: ss)))
    (atI : (s.cached ++ s.replay)[i]? = some (standaloneKey,some a))
    (rd : a.read = some r) :
    DenseFirstCoverage.check (plan qs scope (register table))
      (DenseFirstCoverage.expected j q .app) r.fields = true := by
  have key : (jobBook (s :: ss)).queue[i]? = some standaloneKey := by
    change (s.cached.map Prod.fst ++ s.replay.map Prod.fst)[i]? = some standaloneKey
    rw [← List.map_append,List.getElem?_map,atI]
    all_goals rfl
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp ((job_cell s ss (some a)).mpr ⟨i,atI⟩)
  exact (check_iff ..).mpr
    ⟨j,q,jobBook (s :: ss),i,k,a,r,atQ,sc,registered_at atJ,key,atK,rd,rfl,rfl⟩

/-- Directly test all eleven cap sequences when the CPU capture
represents each cap as its raw words in witness order. Other payload
representations need an independent decoder before this comparison. -/
def capAt (caps : CPU.Caps Word) (i : Cells.Slot) (ws : Words) : Prop :=
  if i = 6 then caps.standalone = [Witness.flat ws i]
  else if i.val < 6 then ((App.layout i).kind,[Witness.flat ws i]) ∈ caps.machine
  else ((App.layout i).kind,[Witness.flat ws i]) ∈ caps.delegation

local instance capDecision (caps : CPU.Caps Word) (i : Cells.Slot) (ws : Words) :
    Decidable (capAt caps i ws) := by
  unfold capAt
  split
  · infer_instance
  · split <;> infer_instance

def capCheck (c : CPU.Matches.Capture Word) (a : Opening) : Bool :=
  CPU.slotsOK familyKeys (CPU.indices c.dispatch.caps.bins) &&
    (List.finRange 11).all (fun i => decide (capAt c.dispatch.caps i a.witness))

theorem cap_spec (c : CPU.Matches.Capture Word) (a : Opening) :
    capCheck c a = true ↔ CPU.slotsOK familyKeys (CPU.indices c.dispatch.caps.bins) = true ∧
      ∀ i, capAt c.dispatch.caps i a.witness := by
  simp only [capCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,fun i => h.2 i (List.mem_finRange _)⟩,
    fun h => ⟨h.1,fun i _ => h.2 i⟩⟩

open DenseFoldResidual (Submission)

def sameMemory (c : CPU.Matches.Capture Word) (d : Submission) :=
  decide ((App.readRun d.sm d.em).map App.Run.winner = some c.memory)

/-- File agreement includes the actual memory winner, both nonce
limbs, the serialized owner, every job header and the standaloneKey cap.
It does not assert that this ticket generated the submitted proof. -/
theorem same_inputs {c : CPU.Matches.Capture Word} {d : Submission} {a : Opening}
    {r : Recipe} (rd : a.read = some r) (caps : capCheck c a = true)
    (ok : d.ok = true) (memory : sameMemory c d = true)
    (obs : observedRun a d a.scheduler = true) :
    c.dispatch.caps.standalone = [d.view.init] ∧
    a.owner = d.owner ∧ a.external = d.e ∧
    (∀ i : Cells.Slot, capAt c.dispatch.caps i a.witness ∧
      a.columns[i.val]? = some (d.jobs i) ∧
      (d.jobs i).header = Masks.header a.witness d.view.tops i (d.jobs i).used) ∧
    ∃ run, App.readRun d.sm d.em = some run ∧ run.winner = c.memory ∧
      App.checkedDraw (App.seed d.view) run d.sm d.em d.e = true ∧
      a.external = Statement.challenges (Statement.workSeed (App.seed d.view) run.lo run.hi) := by
  have eq := (observed_iff rd ok a.scheduler).mp obs
  obtain ⟨_,_,_,checked⟩ := DenseFoldResidual.registered ok
  obtain ⟨run,found,draw⟩ := checked.memory
  have winner : run.winner = c.memory := by
    simpa only [sameMemory,found,Option.map_some,decide_eq_true_eq,Option.some.injEq] using memory
  have data := opening_data rd
  rw [eq] at data
  obtain ⟨_,owner,_,natural,_,_,ext,_,_,jobs⟩ := data
  have all := ((cap_spec c a).mp caps).2
  have one : c.dispatch.caps.standalone = [Witness.flat a.witness 6] := by
    have h := all 6
    rw [capAt,ite_eq_left (show (6 : Cells.Slot) = 6 from rfl)] at h
    exact h
  have init : d.view.init = Witness.flat a.witness 6 := congrArg App.View.init natural
  have words : a.external = d.e := ext.symm
  refine ⟨one.trans (congrArg (fun w => [w]) init.symm),
    owner.trans (App.canonical_owner checked.decoded).2.2.2.1.symm,words,
    fun i => ⟨all i,(jobs i).1,(jobs i).2.2⟩,run,found,winner,draw,?_⟩
  simp only [App.checkedDraw,decide_eq_true_eq] at draw
  exact words.trans draw.2.2.2.2.2

/-- One occupied standaloneKey request in the checked owner layout.
The 4095 premise is discharged by the exact expanded entry count.
No successful proof comparison or history restriction is needed. -/
theorem proper_release {P : Type} {e : BudgetProjection.Evidence Word}
    {v₀ : SubmissionBinding.Row U Word}
    {s : Stage} {i : Nat} {a : Opening} {r : Recipe}
    {c : CPU.Matches.Capture Word} {cs : List (CPU.Matches.Capture Word)}
    (p : SourceReadback.Certificate bits bad log qs b eng e src v₀)
    (ord : orderAt qs b.app.scope table = some (s :: ss))
    (sync : queuesMatch (jobBook (s :: ss)) v₀.ticket = true)
    (head : v₀.ticket.runs = c :: cs)
    (caps : capCheck c a = true)
    (atI : (s.cached ++ s.replay)[i]? = some (standaloneKey,some a))
    (rd : a.read = some r) (g : Programs) (h : History m P) (space : 192 ≤ m+10) :
    (entries (plan qs b.app.scope (register table))).length = 1 ∧
      DenseFirstJoint.units (volume qs b.app.scope (register table)) = 95551489 ∧
      Charge g qs b.app.scope (register table) h := by
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu p.source
  obtain ⟨j,idx,atJ⟩ := (order_iff ..).mp ord
  have properTable : proper (jobBook (s :: ss)).work = true := by
    rw [show (jobBook (s :: ss)).work = recordedLayouts v₀.ticket from of_decide_eq_true sync]
    exact captured_proper paid hit head ((cap_spec ..).mp caps).1
  have one : volume qs b.app.scope (register table) = 1 := by
    rw [single_volume idx,book_at (registered_at atJ)]
    exact live_job s ss properTable atI rd
  refine ⟨(entry_count ..).trans one,?_,(release_units p ord sync g h space).2.2⟩
  rw [one]
  all_goals decide +kernel

/-- Relate a raw preselected opening to the command and comparison
submission without assuming source membership. Neither an observation
nor the stamp is used to modify the independent table. -/
theorem release_source [DecidableEq U] {s : Stage} {i : Nat} {a : Opening} {r : Recipe}
    {d : Submission}
    (p : SourceReadback.Certificate bits bad log qs b eng ev src v)
    (snap : DispatchRecord.check b eng (Chronology.seen ev.journal) v.observed.frames snaps = true)
    (ord : orderAt qs b.app.scope table = some (s :: ss))
    (atI : (s.cached ++ s.replay)[i]? = some (standaloneKey,some a))
    (rd : a.read = some r) (ok : d.ok = true)
    (obs : observedRun a d a.scheduler = true) (g : Programs) :
    ∃ j frame z, qs[j]? = some v.command.cmd ∧ v.observed.frames[0]? = some frame ∧
      snaps[0]? = some z ∧ DenseFirstCoverage.observed j b.app.scope 0 frame z =
        some (DenseFirstCoverage.expected j v.command.cmd .app) ∧
      DenseFirstCoverage.prepare (report d a.scheduler) = some r ∧
      DenseFirstCoverage.check (plan qs b.app.scope (register table))
        (DenseFirstCoverage.expected j v.command.cmd .app) (report d a.scheduler) = true ∧
      execute g r ∈ declared g (plan qs b.app.scope (register table)) := by
  obtain ⟨j,idx,atJ⟩ := (order_iff ..).mp ord
  obtain ⟨k,frame,z,ix,atQ,atF,atS,st⟩ := certified_stamp p snap
  have jk := Option.some.inj (idx.symm.trans ix)
  subst k
  have test := job_registered atQ (SubmissionBinding.command_scope p.cmd) atJ atI rd
  have eq := (observed_iff rd ok a.scheduler).mp obs
  exact ⟨j,frame,z,atQ,atF,atS,st,(DenseFirstCoverage.prepare_fields ..).mpr eq.symm,
    by rw [← eq]; exact test, DenseFirstCoverage.checked_mem g _ _ r test⟩

#print axioms capDecision
end Release

/-! ## Pricing from the pre-work archive alone -/

/-- The input is the immutable release command table, a fixed job
label and a pre-answer order archive. The space hypothesis is exactly
the existing FirstAgreement hypothesis. No successful read is needed. -/
theorem archive_units {P : Type} (d : ReleaseCensus.Inputs C T U B K A D)
    (label : T) (input : Archive Unit) {os : List (Order Unit)}
    (idx : SubmissionBinding.index d.commands (d.jobs label).app.scope = some j)
    (atJ : input[j]? = some (some os))
    (paid : CPU.check quota (CPU.pipeline (os.map Order.dispatch)) = true)
    (g : Programs) (h : History m P) (space : 192 ≤ m+10) :
    (entries (forSelection d label (issue input))).length ≤ 2916 ∧
      Charge g d.commands (d.jobs label).app.scope (register (issue input)) h :=
  selection_units d label (issue input) idx (issue_at atJ)
    ((orders_admitted os).trans paid) g h space

theorem preflight_units {table : JobTable} (ok : preflight qs scope table = true)
    (g : Programs) (h : History m A) (space : 192 ≤ m+10) :
    Charge g qs scope (register table) h :=
  units209 g qs scope _ h space ((fits_iff ..).mpr ((preflight_bound ok).trans (by decide)))

/-- Only the table shape is needed for this sharp count. It holds
before a memory winner, fifth delivery, or ticket exists. -/
theorem proper_units {table : JobTable} {ss : List Stage}
    (ord : orderAt qs scope table = some ss) (ok : proper (jobBook ss).work = true)
    (g : Programs) (h : History m A) (space : 192 ≤ m+10) :
    (entries (plan qs scope (register table))).length ≤ 1 ∧
      Charge g qs scope (register table) h := by
  obtain ⟨j,idx,atJ⟩ := (order_iff ..).mp ord
  have bound : (entries (plan qs scope (register table))).length ≤ 1 := by
    rw [entry_count,single_volume idx,book_at (registered_at atJ)]
    exact (proper_job ss ok).2
  exact ⟨bound,units209 g qs scope _ h space ((fits_iff ..).mpr (bound.trans (by decide)))⟩

/-- With no decodable route, all clearings stay on the missed-source
ledger. In particular a zero-size registration provides no coverage. -/
theorem empty_misses (zero : volume qs scope reg = 0)
    (g : Programs) (h : History m A) :
    missedSources (declared g (plan qs scope reg)) (DenseFirstCoverage.pick g h) =
      clearing (DenseFirstCoverage.pick g h) := by
  have empty := List.length_eq_zero_iff.mp ((declared_count g qs scope reg).trans zero)
  rw [DenseFirstAgreement.missed_eq,empty]
  funext x
  apply propext
  constructor
  · rintro ⟨a,r,sel,clear,_⟩
    exact ⟨a,r,sel,clear⟩
  · rintro ⟨a,r,sel,clear⟩
    refine ⟨a,r,sel,clear,?_⟩
    rintro ⟨_,mem,_⟩
    cases mem

theorem missing_order {table : JobTable}
    (idx : SubmissionBinding.index qs scope = some j)
    (absent : orderAt qs scope table = none) :
    volume qs scope (register table) = 0 := by
  rw [orderAt,idx,Option.bind_some] at absent
  rw [single_volume idx,job_at,absent]
  all_goals rfl

/-- Even an adaptively supplied selector can use this one declaration
for the receipt test when the posting actually returns on that table.
Other runs and their physical traces remain in the history. -/
theorem retained_selector {s : Stage} {ss : List Stage} {table : JobTable}
    {i : Nat} {q : Command U} {a : Opening} {r : Recipe} {d : DenseFoldResidual.Submission}
    (atQ : qs[j]? = some q) (sc : q.scope = scope)
    (atJ : table[j]? = some (some (s :: ss)))
    (atI : (s.cached ++ s.replay)[i]? = some (standaloneKey,some a))
    (rd : a.read = some r) (ok : d.ok = true) (obs : observedRun a d a.scheduler = true)
    (g : Programs) (x : Population m) {z : DenseBatchPosting.Receipt}
    (ret : DenseBatchPosting.Returns
      (DenseBatchPosting.config d.jobs d.view d.e false (DenseDomain.oracle (sample x)))
      (DenseDomain.oracle (sample x)) z)
    (space : 192 ≤ m+10) (sel : DenseBatchPosting.Selector) :
    ∃ (top : d.view.tops.length = 8) (width : d.e.length = 42),
      compareAt (declared g (plan qs scope (register table))) m (DenseDomain.oracle (sample x))
        ⟨d.jobs,d.view,d.e,sel,DenseFirstCoverage.retained d.jobs d.view d.e,top,width⟩ = true := by
  have eq := (observed_iff rd ok a.scheduler).mp obs
  have test := job_registered atQ sc atJ atI rd
  rw [eq] at test
  have top := r.top
  have width := r.width
  rw [eq] at top width
  refine ⟨top,width,(DenseFirstCoverage.compareAt_iff ..).mpr ?_⟩
  exact DenseFirstCoverage.retained_cover g (plan qs scope (register table))
    (DenseFirstCoverage.expected j q .app) (jobs := d.jobs) (v := d.view) (e := d.e)
    (code := a.scheduler) top width test ret space sel

/-- The single relevant cell is either vacant or fails the raw
opening reader. All other jobs, receipts, and failed paths stay in
place. A valid declaration at another scope cannot be borrowed. -/
theorem unread_slot {s : Stage} {ss : List Stage} {table : JobTable}
    {i : Nat} {a : Option Opening}
    (ord : orderAt qs scope table = some (s :: ss))
    (ok : proper (jobBook (s :: ss)).work = true)
    (atI : (s.cached ++ s.replay)[i]? = some (standaloneKey,a))
    (empty : readCell a = none) (g : Programs) (h : History m A) :
    volume qs scope (register table) = 0 ∧
      missedSources (declared g (plan qs scope (register table))) (DenseFirstCoverage.pick g h) =
        clearing (DenseFirstCoverage.pick g h) := by
  obtain ⟨j,idx,atJ⟩ := (order_iff ..).mp ord
  have cell := (job_cell s ss a).mpr ⟨i,atI⟩
  have n := (proper_job (s :: ss) ok).1
  have one (xs : Sheet) (len : xs.length = 1) (mem : a ∈ xs) : xs = [a] := by
    cases xs with
    | nil => cases mem
    | cons x xs =>
      rw [List.length_cons] at len
      have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      rw [List.mem_singleton] at mem
      rw [mem]
  have zero : volume qs scope (register table) = 0 := by
    rw [single_volume idx,book_at (registered_at atJ),proper_mass _ ok,one _ n cell]
    simp [recipes,empty]
  exact ⟨zero,empty_misses zero g h⟩

/-- The owner and the admitted keys cannot supply the external input.
Every 42-word nomination passes the same shape checks on a readable
file. There is no claim that it is a possible or actual memory draw. -/
theorem external_choices {a : Opening} {r : Recipe} (rd : a.read = some r)
    (ws : Words) (size : ws.length = 42) (code : Nat) (g : Programs) :
    ∃ t, ({a with external := ws, scheduler := code} : Opening).read = some t ∧
      (execute g t).jobs = r.fields.jobs ∧ (execute g t).base = r.fields.base ∧
      (execute g t).extra = ws ∧ t.fields.scheduler = code := by
  obtain ⟨n,good,fields⟩ := (opening_iff a r).mp rd
  have top := r.top
  rw [← fields] at top
  let alt : Opening := {a with external := ws, scheduler := code}
  let t : Recipe := ⟨alt.fields n,top,size⟩
  refine ⟨t,(opening_iff alt t).mpr ⟨n,good,rfl⟩,?_⟩
  rw [← fields]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ## Kernel dependency checks -/

#print axioms Layout
#print axioms layoutOf
#print axioms Layout.queue
#print axioms Layout.starts
#print axioms starts
#print axioms admitted
#print axioms dispatch_starts
#print axioms pipeline
#print axioms lookup_sum
#print axioms counts
#print axioms admitted_iff
#print axioms reverse_admitted
#print axioms firstQueue
#print axioms first_bound
#print axioms interrupted
#print axioms interruption
#print axioms standaloneKey
#print axioms family
#print axioms familyKeys
#print axioms layout_keys
#print axioms Opening
#print axioms Opening.jobs
#print axioms Opening.fields
#print axioms Opening.good
#print axioms Opening.read
#print axioms opening_iff
#print axioms good_iff
#print axioms opening_data
#print axioms Sheet
#print axioms readCell
#print axioms recipes
#print axioms emptyCells
#print axioms malformed
#print axioms cells_count
#print axioms read_mem
#print axioms Book
#print axioms Registry
#print axioms vacant
#print axioms bookAt
#print axioms book_at
#print axioms Book.queue
#print axioms expandKeys
#print axioms Book.menu
#print axioms Book.mass
#print axioms expand_count
#print axioms menu_count
#print axioms menu_mem
#print axioms vacant_menu
#print axioms actual_book
#print axioms atSlot
#print axioms plan
#print axioms volume
#print axioms fits
#print axioms resolved_at
#print axioms entry_count
#print axioms declared_count
#print axioms fits_iff
#print axioms single_volume
#print axioms queue_length
#print axioms queue_bound
#print axioms single
#print axioms single_bound
#print axioms proper
#print axioms proper_queue
#print axioms proper_mass
#print axioms one_source
#print axioms repeat_mass
#print axioms Recorded
#print axioms check_iff
#print axioms CoveredRow
#print axioms row_iff
#print axioms missed_row
#print axioms history_count
#print axioms absent_queue
#print axioms recordedLayouts
#print axioms queuesMatch
#print axioms ticket_admitted
#print axioms admitted_match
#print axioms scope_bound
#print axioms spent_scope
#print axioms exists_index
#print axioms returned_bound
#print axioms linked_slot
#print axioms captured_slot
#print axioms captured_proper
#print axioms matched_count
#print axioms matched_mass
#print axioms JobSlot
#print axioms Stage
#print axioms Stage.layout
#print axioms eligible
#print axioms jobBook
#print axioms JobTable
#print axioms register
#print axioms registered_at
#print axioms eligible_count
#print axioms job_count
#print axioms job_cell
#print axioms job_bound
#print axioms proper_job
#print axioms live_job
#print axioms attachFiles
#print axioms attached_keys
#print axioms attached_position
#print axioms Order
#print axioms Order.stage
#print axioms Order.orphans
#print axioms stage_layout
#print axioms orders_admitted
#print axioms Archive
#print axioms issue
#print axioms issue_at
#print axioms preflight
#print axioms job_at
#print axioms preflight_bound
#print axioms reservation_preflight
#print axioms report
#print axioms observedRun
#print axioms columns_eq
#print axioms prepared_report
#print axioms observed_iff
#print axioms observed_recorded
#print axioms misses
#print axioms withLedger
#print axioms Charge
#print axioms units209
#print axioms job_units
#print axioms empty_units
#print axioms sheet_test
#print axioms forSelection
#print axioms selection_units
#print axioms orderAt
#print axioms order_iff
#print axioms release_units
#print axioms certified_stamp
#print axioms job_registered
#print axioms capAt
#print axioms capCheck
#print axioms cap_spec
#print axioms sameMemory
#print axioms same_inputs
#print axioms proper_release
#print axioms release_source
#print axioms archive_units
#print axioms preflight_units
#print axioms proper_units
#print axioms empty_misses
#print axioms missing_order
#print axioms retained_selector
#print axioms unread_slot
#print axioms external_choices

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstAdmission
