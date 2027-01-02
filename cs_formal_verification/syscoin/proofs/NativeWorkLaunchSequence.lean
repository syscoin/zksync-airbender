import NativeWorkCompleteLaunch
import NativeWorkJointBound

/-!
Sequential CPU launches over one fixed request, action and trace map.
Each segment sees a fresh local history. Its continuation sees the whole
completed visible prefix, including failures. The cursor stack retains
each launch occurrence. The table and the quota are shared throughout.

A segment may finish without issuing. Its starts precede the next
issuing batch or remain in the terminal batch. The latter case needs
its own quota check and is not silently fed to an empty-tail theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open QueryOracle NativeAttempts FreshTrials NativeWorkSchedule
open NativeMemoryTrials (space)
open Blocks (Log)
open Blocks.Concrete (Scenario Plan visible ask gated mode)
open Blocks.WorkView (Caller Seen Read Visible reveal project)
open Worker (Config Binding)
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type} {s t : Scenario J K} {width : Nat}
  {g f : J → Answer space} {h : Log J} {cs ds zs : List (Cursor J)}
  {ss us : List Start} {ks : List J} {j : J}

/-- Changing the caller cannot change a physical request, a test or its trace. -/
structure Same (s t : Scenario J K) : Prop where
  req : s.req = t.req
  test : s.test = t.test
  trace : s.trace = t.trace

private theorem Same.bound (eq : Same s t) {d : Header J} {i : Nat}
    (ok : d.bound s i) : d.bound t i := by
  unfold Header.bound at *
  cases e : d.slot <;> rw [e] at ok <;> simp only [← eq.test,← eq.trace] <;> exact ok

private theorem Same.step (eq : Same s t) {d e : Cursor J}
    (go : Step s g d j e) : Step t g d j e := by
  cases go with
  | probe live bind phys =>
    apply Step.probe _ (eq.bound bind)
    · rw [← eq.req]; exact phys
    · rw [← eq.test]; exact live
  | recheck old => exact .recheck old

theorem transport (eq : Same s t) (run : Batch s width g cs ss ks ds) :
    Batch t width g cs ss ks ds := by
  induction run with
  | idle => exact .idle
  | openJob shape _ ih => exact .openJob shape ih
  | use step => exact .use (eq.step step)
  | verify shape bind => exact .verify shape (eq.bound bind)

/-- Keep older launches below a new segment, even for an identical seed. -/
theorem frame (run : Batch s width g cs ss ks ds) (old : List (Cursor J)) :
    Batch s width g (cs ++ old) ss ks (ds ++ old) := by
  induction run with
  | idle => exact .idle
  | openJob shape _ ih => exact .openJob shape ih
  | @use pre post d e k step =>
    simp only [List.append_assoc,List.cons_append]
    exact .use (post := post ++ old) step
  | verify shape bind => exact .verify shape bind

theorem prepend (first : Batch s width g cs ss [] ds)
    (rest : Batch s width g ds us ks zs) : Batch s width g cs (ss ++ us) ks zs := by
  generalize v : ([] : List J) = calls at first
  induction first with
  | idle => exact rest
  | openJob shape _ ih => exact .openJob shape (ih rest v)
  | use | verify => contradiction

/-- A recheck needs one concrete prior issuance. Equal keys do not merge
cursors. The witness chooses an occurrence inside this very stack. -/
def Has (cs : List (Cursor J)) (k : J) : Prop :=
  ∃ d ∈ cs, ∃ i ∈ candidates d.counts, d.header.key i = k

def Covers (cs : List (Cursor J)) (keys : List J) := ∀ k ∈ keys, Has cs k

theorem recheck (known : Has cs j) (s : Scenario J K) (width : Nat) (g : J → Answer space) :
    ∃ ds, Batch s width g cs [] [j] ds := by
  obtain ⟨d,mem,i,issued,rfl⟩ := known
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp mem
  exact ⟨_,.use (pre := pre) (post := post)
    (.recheck (c := d) ((issued_iff _ _).mpr issued))⟩

private theorem known_keys {p : Plan J} (run : Prefix s width g p h cs) :
    Covers cs (h.map Prod.fst) := by
  obtain ⟨ok,perm,_⟩ := prefix_exact _ _ _ _ run
  intro k mem
  obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp (perm.mem_iff.mp mem)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  refine ⟨d,hd,i,?_,rfl⟩
  rcases List.mem_append.mp hi with fresh | again
  · exact fresh
  · exact (ok d hd).repeats _ again

private theorem keep_keys {xs : List J} (run : Batch s width g cs ss [] ds)
    (known : Covers cs xs) : Covers ds xs := by
  generalize v : ([] : List J) = calls at run
  induction run with
  | idle => exact known
  | openJob shape _ ih =>
    refine ih ?_ v
    intro i hi
    obtain ⟨d,mem,off⟩ := known i hi
    exact ⟨d,List.mem_cons_of_mem _ mem,off⟩
  | use | verify => contradiction

structure Segment (J : Type) where
  call : Caller J
  plan : Plan J
  last : Plan J

def Segment.game (a : Segment J) (s : Scenario J K) (fuel : Nat) : Scenario J K :=
  {s with next := a.call, fuel := fuel}

noncomputable def Segment.view (a : Segment J) (s : Scenario J K) := project (mode s) a.call

def Reads (g : J → Answer space) (h : Log J) := ∀ p ∈ h, (g p.1).val = p.2

private theorem reads {p : Plan J} (run : Prefix s width g p h cs) : Reads g h := by
  induction run with
  | nil => intro p hp; contradiction
  | reply _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · rfl
    · exact ih _ old

/-- A segment acts on an arbitrary older stack. The context names
earlier keys eligible for rechecks. It carries no unread answers. -/
structure Safe (s : Scenario J K) (width : Nat) (ctx : List J) (fuel : Nat)
    (a : Segment J) where
  holds : Log J → List (Cursor J) → Prop
  init : ∀ cs, holds [] cs
  stop : ∀ {g h cs}, Reads g h → holds h cs → a.call (a.view s h) = none →
    h.length ≤ fuel ∧ ∃ ds, Batch s width g cs (a.last (a.view s h)) [] ds
  progress : ∀ {g h cs j r}, Reads g h → holds h cs →
    Covers cs (h.map Prod.fst ++ ctx) → a.call (a.view s h) = some (j,r) →
    h.length < fuel ∧ ∃ ds, Batch s width g cs (a.plan (a.view s h)) [j] ds ∧
      ∀ x : Answer space, (j ∈ Adaptive.keys h → x = g j) → holds ((j,x.val) :: h) ds


variable {a : Segment J} {ctx : List J} {m n : Nat}

/-- Older replies determine all the earlier cursor steps. No table is
stored between stages, even when a key occurs in both. -/
private theorem extend {p : Plan J} {x : Answer space}
    (run : Prefix s width g p h cs) (read : ask s h = some j)
    (step : Batch s width g cs (p (visible s h)) [j] ds)
    (after : Reads f ((j,x.val) :: h)) :
    Prefix s width f p ((j,x.val) :: h) ds := by
  have agree : ∀ i ∈ h.map Prod.fst, f i = g i := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact Subtype.ext ((after z (List.mem_cons_of_mem _ hz)).trans (reads run z hz).symm)
  have perm := (prefix_exact _ _ _ _ run).2.1
  have eq : f j = x := Subtype.ext (after (j,x.val) List.mem_cons_self)
  rw [← eq]
  exact .reply (prefix_agreement run agree) read
    (batch_agreement step (fun i hi => agree i (perm.mem_iff.mpr hi)))

private theorem ask_eq {r : Read} (eq : s.next (visible s h) = some (j,r)) :
    ask s h = some j := by
  change (s.next (visible s h)).map Prod.fst = _
  rw [eq]; rfl

private theorem ask_none (eq : s.next (visible s h) = none) : ask s h = none := by
  change (s.next (visible s h)).map Prod.fst = _
  rw [eq]; rfl

def launch (c : Config J) (sched : Worker.Events.Schedule) : Segment J :=
  ⟨Worker.Events.next c sched,Worker.Events.plan c sched,
    fun v => if v.isEmpty then [c.header.charge] else []⟩

theorem launch_fuel (c : Config J) (sched : Worker.Events.Schedule) (s : Scenario J K) :
    (Worker.Events.job c sched s).fuel ≤ 2^64 :=
  Worker.Events.fuel_bound c sched s

/-- Reuse the delayed-event invariant with its genuine zero-issue tail.
The old stack is framed below this occurrence, never reset or deduplicated. -/
def launchSafe (c : Config J) (sched : Worker.Events.Schedule)
    (binding : Binding c s width) (ctx : List J) :
    Safe s width ctx (2^64) (launch c sched) := by
  let t := Worker.Events.job c sched s
  let inv := Worker.Events.invariant c sched binding
  have same : Same t s := ⟨rfl,rfl,rfl⟩
  refine {
    holds := fun h cs => ∃ xs old, cs = xs ++ old ∧ h.length ≤ t.fuel ∧
      inv.holds h xs ∧ ∀ g, Reads g h → Prefix t width g (Worker.Events.plan c sched) h xs
    init := fun old => ⟨[],old,rfl,Nat.zero_le _,inv.init,fun _ _ => .nil⟩
    stop := ?_
    progress := ?_ }
  · intro g h cs log ok stop
    obtain ⟨xs,old,rfl,le,live,run⟩ := ok
    obtain ⟨ys,endBatch⟩ := inv.stop (run g log) live (ask_none stop)
    refine ⟨le.trans (launch_fuel c sched s),ys ++ old,?_⟩
    have bill : (launch c sched).last ((launch c sched).view s h) = Worker.Events.tail c h := by
      cases h <;> rfl
    rw [bill]
    exact frame (transport same endBatch) old
  · intro g h cs j r log ok _ read
    obtain ⟨xs,old,rfl,_,live,run⟩ := ok
    have call : ask t h = some j := ask_eq read
    obtain ⟨lt,ys,step,keep⟩ := inv.progress (run g log) live call
    refine ⟨lt.trans_le (launch_fuel c sched s),ys ++ old,frame (transport same step) old,?_⟩
    intro x actual
    exact ⟨ys,old,rfl,lt,keep x actual,fun _ after => extend (run g log) call step after⟩

def endHere : Segment J := ⟨fun _ => none,fun _ => [],fun _ => []⟩

def endSafe (s : Scenario J K) (width : Nat) (ctx : List J) (n : Nat) :
    Safe s width ctx n endHere where
  holds h _ := h = []
  init _ := rfl
  stop := by
    intro g h cs _ eq _
    subst h
    exact ⟨Nat.zero_le _,_,.idle⟩
  progress := by intro g h cs j r _ _ _ read; contradiction

/-- One additional call. A previously issued key is rechecked on its
own cursor. An unmatched verification opens a billed singleton. -/
def single (k : J) (r : Read) (charges : List Start) : Segment J :=
  ⟨fun v => if v.isEmpty then some (k,r) else none,
   fun v => if v.isEmpty then charges else [],fun _ => []⟩

private def singleSafe (s : Scenario J K) (width : Nat) (ctx : List J)
    (k : J) (r : Read) (charges : List Start)
    (run : ∀ g cs, Covers cs ctx → ∃ ds, Batch s width g cs charges [k] ds) :
    Safe s width ctx (2^64) (single k r charges) where
  holds h _ := h.length ≤ 1
  init _ := Nat.zero_le _
  stop := by
    intro g h cs _ le _
    exact ⟨le.trans (by decide),_,.idle⟩
  progress := by
    intro g h cs j depth _ _ known read
    cases h with
    | cons => contradiction
    | nil =>
      change some (k,r) = some (j,depth) at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      obtain ⟨ds,step⟩ := run g cs known
      exact ⟨by change 0 < 2^64; decide,ds,step,fun _ _ => le_rfl⟩

def reuseSafe (s : Scenario J K) (width : Nat) (r : Read) (old : j ∈ ctx) :
    Safe s width ctx (2^64) (single j r []) :=
  singleSafe _ _ _ _ _ _ (fun g _ known => recheck (known j old) s width g)

def verifySafe (ctx : List J) (d : Header J) (r : Read)
    (shape : d.shape width 1) (bound : d.bound s 0) :
    Safe s width ctx (2^64) (single (d.key 0) r [d.charge]) :=
  singleSafe _ _ _ _ _ _ (fun _ _ _ => ⟨_,.verify shape bound⟩)


/-- A cut stays on the left until the first reply of the next segment.
The right segment is selected using the completed left view, before
reading that first reply. -/
inductive Cut (J : Type) where
  | left (u : Seen J)
  | right (u v : Seen J)

def cut (a : Segment J) : Seen J → Cut J
  | [] => .left []
  | x :: h =>
    match cut a h with
    | .left u =>
      match a.call u with
      | some _ => .left (x :: u)
      | none => .right u [x]
    | .right u v => .right u (x :: v)

structure Point (J : Type) where
  read : Option (J × Read)
  starts : List Start
  trailing : List Start

def dispatch (a : Segment J) (b : Seen J → Segment J) : Cut J → Point J
  | .left u =>
    match a.call u with
    | some p => ⟨some p,a.plan u,[]⟩
    | none => ⟨(b u).call [],a.last u ++ (b u).plan [],a.last u ++ (b u).last []⟩
  | .right u v => ⟨(b u).call v,(b u).plan v,(b u).last v⟩

def link (a : Segment J) (b : Seen J → Segment J) : Segment J :=
  ⟨fun h => (dispatch a b (cut a h)).read,
   fun h => (dispatch a b (cut a h)).starts,
   fun h => (dispatch a b (cut a h)).trailing⟩

private theorem view_cons {r : Read} (step : a.call (a.view s h) = some (j,r))
    (x : Answer space) :
    a.view s ((j,x.val) :: h) = (j,reveal (mode s j) r x.val) :: a.view s h := by
  change (j,reveal (mode s j) (((a.call (a.view s h)).map Prod.snd).getD .probe) x.val) ::
    a.view s h = _
  rw [step]; rfl

private theorem view_keys (a : Segment J) (s : Scenario J K) (h : Log J) :
    (a.view s h).map Prod.fst = h.map Prod.fst :=
  (Blocks.WorkView.shape (mode s) a.call h).1

variable {b : Seen J → Segment J}

private def Linked (A : Safe s width ctx m a)
    (B : ∀ v, Safe s width (v.map Prod.fst ++ ctx) n (b v))
    (h : Log J) (cs : List (Cursor J)) : Prop :=
  (cut a ((link a b).view s h) = .left (a.view s h) ∧ A.holds h cs) ∨
  ∃ u v : Log J, h = v ++ u ∧ u.length ≤ m ∧
    cut a ((link a b).view s h) =
      .right (a.view s u) ((b (a.view s u)).view s v) ∧ (B (a.view s u)).holds v cs

private theorem local_reads {u v : Log J} (log : Reads g (v ++ u)) : Reads g v :=
  fun p hp => log p (List.mem_append_left _ hp)

private theorem linked_stop (A : Safe s width ctx m a)
    (B : ∀ v, Safe s width (v.map Prod.fst ++ ctx) n (b v))
    (log : Reads g h) (ok : Linked A B h cs)
    (stop : (link a b).call ((link a b).view s h) = none) :
    h.length ≤ m+n ∧ ∃ ds, Batch s width g cs ((link a b).last ((link a b).view s h)) [] ds := by
  change (dispatch a b (cut a _)).read = none at stop
  change _ ∧ ∃ ds, Batch s width g cs (dispatch a b (cut a _)).trailing [] ds
  rcases ok with ⟨eq,ready⟩ | ⟨u,v,rfl,short,eq,ready⟩
  · rw [eq,dispatch] at stop ⊢
    cases call : a.call (a.view s h) with
    | some k => rw [call] at stop; contradiction
    | none =>
      rw [call] at stop
      obtain ⟨len,ys,last⟩ := A.stop log ready call
      obtain ⟨_,zs,done⟩ := (B (a.view s h)).stop (g := g) (h := [])
        (by intro p hp; contradiction) ((B _).init ys) stop
      exact ⟨by omega,zs,prepend last done⟩
  · rw [eq,dispatch] at stop ⊢
    obtain ⟨len,ys,done⟩ := (B _).stop (local_reads log) ready stop
    exact ⟨by rw [List.length_append]; omega,ys,done⟩

open scoped Classical in
private theorem key_in_left {u v : Log J} (mem : j ∈ Adaptive.keys v) :
    j ∈ Adaptive.keys (v ++ u) := by
  rw [Adaptive.keys,List.mem_toFinset] at mem ⊢
  rw [List.map_append]
  exact List.mem_append_left _ mem

/-- Composition adds fuel bounds. The left tail and the first right
plan form a single chronological batch. Each continuation receives
all earlier keys, including those already available to the left. -/
def linkSafe (A : Safe s width ctx m a)
    (B : ∀ v, Safe s width (v.map Prod.fst ++ ctx) n (b v)) :
    Safe s width ctx (m+n) (link a b) where
  holds := Linked A B
  init := fun old => .inl ⟨rfl,A.init old⟩
  stop := fun log ok halt => linked_stop A B log ok halt
  progress := by
    intro g h cs j r log ok keys read
    have cmd := read
    change (dispatch a b (cut a _)).read = some (j,r) at cmd
    change _ ∧ ∃ ds, Batch s width g cs (dispatch a b (cut a _)).starts [j] ds ∧ _
    rcases ok with ⟨eq,ready⟩ | ⟨u,v,rfl,short,eq,ready⟩
    · rw [eq,dispatch] at cmd ⊢
      cases call : a.call (a.view s h) with
      | some p =>
        rw [call] at cmd
        cases Option.some.inj cmd
        obtain ⟨lt,ys,step,keep⟩ := A.progress log ready keys call
        refine ⟨by omega,ys,step,fun x old => .inl ⟨?_,keep x old⟩⟩
        rw [view_cons read,cut,eq,view_cons call]
        simp only [call]
      | none =>
        rw [call] at cmd
        obtain ⟨le,ys,last⟩ := A.stop log ready call
        let u := a.view s h
        have old : Covers ys (([] : Log J).map Prod.fst ++ (u.map Prod.fst ++ ctx)) := by
          rw [List.map_nil,List.nil_append,show u.map Prod.fst = _ from view_keys a s h]
          exact keep_keys last keys
        have first : (b u).call ((b u).view s []) = some (j,r) := cmd
        obtain ⟨lt,zs,step,keep⟩ := (B u).progress (g := g) (h := [])
          (by intro p hp; contradiction) ((B u).init ys) old first
        refine ⟨by rw [List.length_nil] at lt; omega,zs,prepend last step,?_⟩
        intro x _
        refine .inr ⟨h,[(j,x.val)],rfl,le,?_,keep x (by simp [Adaptive.keys])⟩
        rw [view_cons read,cut,eq]
        simp only [call]
        unfold u at first
        rw [view_cons first]
        rfl
    · rw [eq,dispatch] at cmd ⊢
      have all : Covers cs (v.map Prod.fst ++ ((a.view s u).map Prod.fst ++ ctx)) := by
        rw [view_keys,← List.append_assoc,← List.map_append]
        exact keys
      have right : (b (a.view s u)).call ((b (a.view s u)).view s v) = some (j,r) := cmd
      obtain ⟨lt,ys,step,keep⟩ := (B _).progress (local_reads log) ready all right
      refine ⟨by rw [List.length_append]; omega,ys,step,?_⟩
      intro x old
      refine .inr ⟨u,(j,x.val) :: v,rfl,short,?_,keep x (fun hit => old (key_in_left hit))⟩
      rw [view_cons read,cut,eq,view_cons right]


/-! Lift a sequence to the native caller. Restricting it by a gate
preserves all previously read depths, including full challenge reads. -/

private theorem view_eq {p : Plan J} (same : Same s t)
    (sub : ∀ v k, t.next v = some k → a.call v = some k)
    (run : Prefix t width g p h cs) : visible t h = a.view s h := by
  induction run with
  | nil => rfl
  | @reply h xs ys i _ read _ ih =>
    change (t.next (visible t h)).map Prod.fst = some i at read
    have hit : t.next (visible t h) = a.call (a.view s h) := by
      cases eq : t.next (visible t h) with
      | none => rw [eq] at read; contradiction
      | some k => exact (ih ▸ sub _ k eq).symm
    have modes : mode t = mode s := by rw [mode,mode,same.test]
    change (i,reveal (mode t i) (((t.next (visible t h)).map Prod.snd).getD .probe)
      (g i).val) :: visible t h = (i,reveal (mode s i)
        (((a.call (a.view s h)).map Prod.snd).getD .probe) (g i).val) :: a.view s h
    rw [hit,ih,modes]

private def restrict (A : Safe s width [] m a) (t : Scenario J K)
    (same : Same s t) (fuel : t.fuel = m)
    (sub : ∀ v k, t.next v = some k → a.call v = some k)
    (last : Log J → List Start)
    (terminal : ∀ h, t.next (a.view s h) = none →
      last h = [] ∨ (a.call (a.view s h) = none ∧ last h = a.last (a.view s h))) :
    Adaptive.Invariant t width a.plan last where
  holds := A.holds
  init := A.init []
  stop := by
    intro g h cs run ok stop
    have eq := view_eq same sub run
    change (t.next (visible t h)).map Prod.fst = none at stop
    rw [eq,Option.map_eq_none_iff] at stop
    rcases terminal h stop with no | ⟨halt,charged⟩
    · rw [no]; exact ⟨_,.idle⟩
    obtain ⟨_,ds,step⟩ := A.stop (reads run) ok halt
    rw [charged]
    exact ⟨ds,transport same step⟩
  progress := by
    intro g h cs j run ok askNow
    change (t.next (visible t h)).map Prod.fst = some j at askNow
    cases eq : t.next (visible t h) with
    | none => rw [eq] at askNow; contradiction
    | some x =>
      obtain ⟨i,r⟩ := x
      rw [eq] at askNow
      cases Option.some.inj askNow
      have view := view_eq same sub run
      have call := sub _ _ eq
      rw [view] at call
      obtain ⟨lt,ds,step,keep⟩ := A.progress (reads run) ok
        (by rw [List.append_nil]; exact known_keys run) call
      rw [fuel,view]
      exact ⟨lt,ds,transport same step,keep⟩

def Segment.Closed (a : Segment J) := ∀ v, a.call v = none → a.last v = []

noncomputable def invariant (A : Safe s width [] m a) :
    Adaptive.Invariant (a.game s m) width a.plan (fun h => a.last (a.view s h)) :=
  restrict A (a.game s m) ⟨rfl,rfl,rfl⟩ rfl (fun _ _ x => x) _ (fun _ stop => .inr ⟨stop,rfl⟩)

noncomputable def closedInvariant (A : Safe s width [] m a) (clean : a.Closed) :
    Adaptive.Invariant (a.game s m) width a.plan (fun _ => []) := by
  let inv := invariant A
  refine ⟨inv.holds,inv.init,?_,inv.progress⟩
  intro g h cs run ok halt
  have stop : a.call (a.view s h) = none := by
    change (a.call (a.view s h)).map Prod.fst = none at halt
    exact Option.map_eq_none_iff.mp halt
  simpa only [clean _ stop] using inv.stop run ok halt

def limitTail (b : Quota) (a : Segment J) (v : Seen J) :=
  match a.call v with
  | some _ => []
  | none =>
    if check b (a.last v ++ Blocks.Concrete.issued a.plan v) then a.last v else []

private theorem gate_sub (b : Quota) (a : Segment J) (s : Scenario J K) (m : Nat)
    (v : Seen J) (k : J × Read) (yes : (gated b a.plan (a.game s m)).next v = some k) :
    a.call v = some k := by
  simp only [gated,Segment.game] at yes
  split at yes
  · exact yes
  · contradiction

/-- The gate admits a whole pre-reply batch or none of it. Apply the
same rule once more to a genuine terminal batch with no next read.
The ungated invariant always retains the entire attempted inventory. -/
noncomputable def gatedInvariant (A : Safe s width [] m a) (b : Quota) :
    Adaptive.Invariant (gated b a.plan (a.game s m)) width a.plan
      (fun h => limitTail b a (a.view s h)) := by
  refine restrict A (gated b a.plan (a.game s m)) ⟨rfl,rfl,rfl⟩ rfl (gate_sub b a s m) _ ?_
  intro h _
  unfold limitTail
  split
  · exact .inl rfl
  · rename_i stop
    split
    · exact .inr ⟨stop,rfl⟩
    · exact .inl rfl

noncomputable def gatedClosed (A : Safe s width [] m a) (b : Quota) (clean : a.Closed) :
    Adaptive.Invariant (gated b a.plan (a.game s m)) width a.plan (fun _ => []) := by
  let inv := gatedInvariant A b
  refine ⟨inv.holds,inv.init,?_,inv.progress⟩
  intro g h cs run ok halt
  have nil : limitTail b a (a.view s h) = [] := by
    unfold limitTail
    split
    · rfl
    · next stop => simp [clean _ stop]
  simpa only [nil] using inv.stop run ok halt

theorem all_tables (A : Safe s width [] m a) (g : J → Answer space) :
    let t := a.game s m
    Execution s.test s.trace s.req (ask t) g m width
      (a.last (visible t (trace t g)) ++ Blocks.Concrete.issued a.plan (visible t (trace t g))) :=
  ((invariant A).tree g).execution g

theorem histories (A : Safe s width [] m a) (b : Quota) :
    let t := gated b a.plan (a.game s m)
    Histories t.test t.trace t.req (ask t) t.fuel width b.lookups b.components b.programs := by
  intro t g
  let tree := (gatedInvariant A b).tree g
  apply checked_history _ _ _ _ (tree.execution g)
  obtain ⟨_,cs,_,run,_⟩ := tree.stopped g
  have view : visible t (trace t g) = a.view s (trace t g) :=
    view_eq ⟨rfl,rfl,rfl⟩ (gate_sub b a s m) run
  have paid : check b (Blocks.Concrete.issued a.plan (visible t (trace t g))) = true :=
    Blocks.Concrete.every_table b a.plan (a.game s m) g
  rw [view] at paid
  change check b (limitTail b a (a.view s (trace t g)) ++
    Blocks.Concrete.issued a.plan (visible t (trace t g))) = true
  rw [view]
  unfold limitTail
  split
  · exact paid
  · split
    · assumption
    · exact paid


/-! Bounded policies. A continuation receives one entry per occurrence,
newest first, even when a launch produced no reply. For a search only the
journal exposes completed words. Neither pending probe answers nor an
undelivered verification digest are arguments to the policy. -/

inductive Stage (J : Type) where
  | search (c : Config J) (sched : Worker.Events.Schedule)
  | reuse (key : J) (depth : Read)
  | singleton (d : Header J) (depth : Read)

def Stage.part : Stage J → Segment J
  | .search c sched => launch c sched
  | .reuse k r => single k r []
  | .singleton d r => single (d.key 0) r [d.charge]

def Stage.Bound (s : Scenario J K) (width : Nat) (ctx : List J) : Stage J → Prop
  | .search c _ => Binding c s width
  | .reuse k _ => k ∈ ctx
  | .singleton d _ => d.shape width 1 ∧ d.bound s 0

def Stage.safe (d : Stage J) (ok : d.Bound s width ctx) :
    Safe s width ctx (2^64) d.part := by
  cases d with
  | search c sched => exact launchSafe c sched ok ctx
  | reuse _ r => exact reuseSafe s width r ok
  | singleton d r => exact verifySafe ctx d r ok.1 ok.2

structure Finished (J : Type) where
  stage : Stage J
  keys : List J
  journal : List Worker.Events.Event
  replies : Seen J

def Stage.close (d : Stage J) (v : Seen J) : Finished J :=
  ⟨d,v.map Prod.fst,
    match d with
    | .search c sched => Worker.Events.journal c sched v
    | _ => [],
    match d with
    | .search _ _ => v.filter (fun p => match p.2 with | .word _ => false | _ => true)
    | _ => v⟩

abbrev Policy (J : Type) := List (Finished J) → Option (Stage J)

def pastKeys (pre : List (Finished J)) := pre.flatMap Finished.keys

/-- Local interface for a pipeline selector, independent of table values
except for the public observations it takes as input. On a malformed
history the selector can always stop. -/
def Bound (s : Scenario J K) (width : Nat) (choose : Policy J) :=
  ∀ pre d, choose pre = some d → d.Bound s width (pastKeys pre)

def chain (choose : Policy J) : Nat → List (Finished J) → Segment J
  | 0,_ => endHere
  | n+1,pre =>
    match choose pre with
    | none => endHere
    | some d => link d.part (fun v => chain choose n (d.close v :: pre))

variable {choose : Policy J}

def chainSafe (ok : Bound s width choose) (count : Nat) (pre : List (Finished J)) :
    Safe s width (pastKeys pre) (count * 2^64) (chain choose count pre) := by
  induction count generalizing pre with
  | zero => exact endSafe _ _ _ _
  | succ n ih =>
    rw [chain,Nat.succ_mul,Nat.add_comm]
    cases eq : choose pre with
    | none => exact endSafe _ _ _ _
    | some d =>
      exact linkSafe (d.safe (ok pre d eq)) (fun v => ih (d.close v :: pre))

/-- No restriction on zero-issue launches except at the very end.
A zero-issue start is carried into the next batch, if there is one. -/
def Joined (choose : Policy J) : Nat → List (Finished J) → Prop
  | 0,_ => True
  | n+1,pre =>
    match choose pre with
    | none => True
    | some d =>
      (d.part.call [] = none → (chain choose n (d.close [] :: pre)).call [] ≠ none) ∧
      ∀ v, Joined choose n (d.close v :: pre)

theorem link_closed (right : ∀ v, (b v).Closed)
    (flush : ∀ u, a.call u = none → (b u).call [] = none → a.last u = []) :
    (link a b).Closed := by
  intro v halt
  change (dispatch a b (cut a v)).read = none at halt
  change (dispatch a b (cut a v)).trailing = []
  cases pos : cut a v with
  | right u w =>
    rw [pos] at halt
    exact right u w halt
  | left u =>
    rw [pos,dispatch] at halt
    rw [dispatch]
    cases stop : a.call u with
    | some k => rw [stop] at halt
    | none =>
      rw [stop] at halt
      change a.last u ++ (b u).last [] = []
      rw [flush u stop halt,right u [] halt]; rfl

theorem closed (count : Nat) (pre : List (Finished J)) (join : Joined choose count pre) :
    (chain choose count pre).Closed := by
  induction count generalizing pre with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [chain]
    rw [Joined] at join
    cases eq : choose pre with
    | none => exact fun _ _ => rfl
    | some d =>
      rw [eq] at join
      apply link_closed (fun v => ih (d.close v :: pre) (join.2 v))
      intro u stop halt
      cases u with
      | nil => exact False.elim (join.1 stop halt)
      | cons => cases d <;> rfl


open Blocks.Concrete (complete authentic fixed full_play issued)
open Blocks.Concrete.Integrated (quota)
open Blocks.Concrete.GuestInput (Data fixedInput)

/-- The selector and bound are fixed before sampling a table. Only
next and fuel are replaced. In particular, finish remains the supplied
pipeline mapping on the whole newest-first view. -/
def scenario (s : Scenario J K) (choose : Policy J) (count : Nat) :=
  (chain choose count []).game s (count * 2^64)

def plan (choose : Policy J) (count : Nat) := (chain choose count []).plan

theorem requests (s : Scenario J K) (choose : Policy J) (count : Nat)
    (inj : Function.Injective s.req) :
    Function.Injective (scenario s choose count).req := inj

noncomputable def localInvariant (ok : Bound s width choose) (count : Nat) :
    let t := scenario s choose count
    Adaptive.Invariant t width (plan choose count)
      (fun h => (chain choose count []).last (visible t h)) :=
  invariant (chainSafe ok count [])

theorem execution (ok : Bound s width choose) (count : Nat) (g : J → Answer space) :
    let t := scenario s choose count
    let v := visible t (trace t g)
    Execution t.test t.trace t.req (ask t) g t.fuel width
      ((chain choose count []).last v ++ issued (plan choose count) v) :=
  all_tables (chainSafe ok count []) g

/-- One gate for all launches, with the existing 54 / 54 / 5 quota.
No terminal cleanliness premise is required for these histories. -/
theorem quota_histories (ok : Bound s workers choose) (count : Nat) :
    let t := gated quota (plan choose count) (scenario s choose count)
    Histories t.test t.trace t.req (ask t) t.fuel workers 54 54 5 :=
  histories (chainSafe ok count []) quota

theorem Bound.fixed (ok : Bound s width choose) (input : Data) :
    Bound (fixedInput s input) width choose := by
  intro pre d hit
  have valid := ok pre d hit
  have same : Same s (fixedInput s input) := ⟨rfl,rfl,rfl⟩
  cases d with
  | reuse => exact valid
  | singleton d _ => exact ⟨valid.1,same.bound valid.2⟩
  | search c sched =>
    change Binding c s width at valid
    refine ⟨valid.shape,valid.positive,fun i hi => ?_,fun par => ?_⟩
    · exact ⟨same.bound (valid.candidate i hi).1,(valid.candidate i hi).2⟩
    · exact ⟨same.bound (valid.exhaustion par).1,(valid.exhaustion par).2⟩

/-- Direct input to JointBound.prepare, including the fixed guest and the
global gate. Joined is a local condition on zero-issue continuations. -/
noncomputable def releaseInvariant (ok : Bound s workers choose) (count : Nat)
    (join : Joined choose count []) (input : Data) :
    Adaptive.Invariant
      (gated quota (plan choose count) (fixedInput (scenario s choose count) input))
      workers (plan choose count) (fun _ => []) :=
  gatedClosed (chainSafe (ok.fixed input) count []) quota (closed count [] join)

noncomputable def full [Fintype J] (ok : Bound s workers choose) (count : Nat)
    (join : Joined choose count []) (input : Data) (g : J → Answer space) :
    Blocks.Concrete.TreeReceipt.Full
      (gated quota (plan choose count) (fixedInput (scenario s choose count) input))
      (plan choose count) g :=
  (releaseInvariant ok count join input).tree g


/-! Fixed side. Glue local native reads in execution order. Charges are
concatenated in chronological order even though replies are newest first.
The observed branch is independent of the all-table proof above. -/

def chronological (p : Plan J) : Seen J → List Start
  | [] => []
  | _ :: v => chronological p v ++ p v

def inventory (a : Segment J) (v : Seen J) := chronological a.plan v ++ a.last v

theorem chronological_perm (p : Plan J) (v : Seen J) :
    (chronological p v).Perm (issued p v) := by
  induction v with
  | nil => exact .nil
  | cons x v ih => exact (ih.append_right (p v)).trans List.perm_append_comm

private theorem left_auth (b : Seen J → Segment J) (n : Nat) {u : Seen J}
    (ok : authentic (a.game s m) u) :
    authentic ((link a b).game s (m+n)) u ∧ cut a u = .left u ∧
      chronological (link a b).plan u = chronological a.plan u := by
  induction u with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨k,y⟩ := x
    obtain ⟨prev,r,step,native⟩ := ok
    obtain ⟨valid,pos,paid⟩ := ih prev
    change a.call u = some (k,r) at step
    refine ⟨⟨valid,r,?_,native⟩,?_,?_⟩
    · change (dispatch a b (cut a u)).read = _
      rw [pos,dispatch,step]
    · simp only [cut,pos,step]
    · rw [chronological,chronological,paid]
      change _ ++ (dispatch a b (cut a u)).starts = _
      rw [pos,dispatch,step]

private def Position (a : Segment J) (u v : Seen J) :=
  cut a (v ++ u) = match v with | [] => .left u | _ :: _ => .right u v

private theorem right_step {u v : Seen J} (stop : a.call u = none)
    (pos : Position a u v) (b : Seen J → Segment J) :
    (link a b).call (v ++ u) = (b u).call v ∧
    (link a b).plan (v ++ u) = (if v.isEmpty then a.last u else []) ++ (b u).plan v ∧
    (link a b).last (v ++ u) = (if v.isEmpty then a.last u else []) ++ (b u).last v := by
  unfold link
  unfold Position at pos
  simp only [pos]
  cases v <;> simp [dispatch,stop]

private theorem right_auth {u v : Seen J} (first : complete (a.game s m) u)
    (next : authentic ((b u).game s n) v) :
    authentic ((link a b).game s (m+n)) (v ++ u) ∧ Position a u v ∧
      chronological (link a b).plan (v ++ u) ++ (if v.isEmpty then a.last u else []) =
        inventory a u ++ chronological (b u).plan v := by
  have stop : a.call u = none := first.2.2
  induction v with
  | nil =>
    obtain ⟨valid,pos,paid⟩ := left_auth b n first.1
    refine ⟨valid,pos,?_⟩
    simp only [List.nil_append,paid,List.isEmpty_nil,ite_true,inventory,chronological,
      List.append_nil]
  | cons x v ih =>
    obtain ⟨k,y⟩ := x
    obtain ⟨prev,r,step,native⟩ := next
    obtain ⟨valid,pos,paid⟩ := ih prev
    have info := right_step stop pos b
    refine ⟨⟨valid,r,info.1.trans step,native⟩,?_,?_⟩
    · unfold Position at pos ⊢
      rw [List.cons_append,cut,pos]
      cases v <;> simp [stop]
    · rw [List.cons_append,chronological,chronological,info.2.1]
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.append_nil]
      rw [← List.append_assoc,paid,List.append_assoc]

/-- The continuation is chosen on the actual completed left prefix.
There is no per-stage reset of the global hash, test or start count. -/
theorem append_complete {u v : Seen J} (first : complete (a.game s m) u)
    (next : complete ((b u).game s n) v) :
    complete ((link a b).game s (m+n)) (v ++ u) ∧
      inventory (link a b) (v ++ u) = inventory a u ++ inventory (b u) v := by
  obtain ⟨valid,pos,paid⟩ := right_auth first next.1
  have step := right_step (a := a) first.2.2 pos b
  refine ⟨⟨valid,?_,step.1.trans next.2.2⟩,?_⟩
  · rw [List.length_append,Nat.add_comm]
    exact Nat.add_le_add first.2.1 next.2.1
  · rw [inventory,step.2.2,← List.append_assoc,paid,List.append_assoc]; rfl

/-- Accept the first projection of Worker.RecordedRun.recorded directly.
The fuel enlargement cannot change the call after a genuine stop. -/
theorem recorded_job {c : Config J} {sched : Worker.Events.Schedule} {v : Seen J}
    (ok : complete (Worker.Events.job c sched s) v) :
    complete ((launch c sched).game s (2^64)) v := by
  refine ⟨?_,ok.2.1.trans (launch_fuel c sched s),ok.2.2⟩
  have h := ok.1
  clear ok
  induction v with
  | nil => trivial
  | cons p v ih =>
    obtain ⟨k,y⟩ := p
    obtain ⟨prev,r,step,native⟩ := h
    exact ⟨ih prev,r,step,native⟩

theorem recorded_read {r : Read} {x : Visible}
    (native : Blocks.Concrete.NativeRead (s.req j) (mode s j) r x) (charges : List Start) :
    complete ((single j r charges).game s (2^64)) [(j,x)] :=
  ⟨⟨trivial,r,rfl,native⟩,by change 1 ≤ 2^64; decide,rfl⟩


/-- Per-occurrence observations. Each job supplies only its own complete
native view, with no assumption about the concatenated caller. Empty
views still contribute their inventory. The counter includes rechecks. -/
inductive Recorded (s : Scenario J K) (choose : Policy J) :
    Nat → List (Finished J) → Seen J → List Start → Prop where
  | done (pre) : Recorded s choose 0 pre [] []
  | halt {n pre} (stop : choose pre = none) : Recorded s choose (n+1) pre [] []
  | step {d n pre u v starts} (pick : choose pre = some d)
      (here : complete (d.part.game s (2^64)) u)
      (rest : Recorded s choose n (d.close u :: pre) v starts) :
      Recorded s choose (n+1) pre (v ++ u) (inventory d.part u ++ starts)

theorem Recorded.compose {pre : List (Finished J)} {v : Seen J}
    (rec : Recorded s choose n pre v ss) :
    let a := chain choose n pre
    complete (a.game s (n * 2^64)) v ∧ inventory a v = ss := by
  induction rec with
  | done => exact ⟨⟨trivial,Nat.zero_le _,rfl⟩,rfl⟩
  | halt stop =>
    rw [chain,stop]
    exact ⟨⟨trivial,Nat.zero_le _,rfl⟩,rfl⟩
  | @step d k pre u v starts pick here _ ih =>
    obtain ⟨valid,paid⟩ := ih
    have glue := append_complete (b := fun t => chain choose k (d.close t :: pre)) here valid
    rw [chain,pick,Nat.succ_mul,Nat.add_comm]
    exact ⟨glue.1,glue.2.trans (congrArg (inventory d.part u ++ ·) paid)⟩

/-- A return in the protected directory. The quota follows from replay of
that one scope, including the post-run check. This theorem does not turn a
return into all-table coverage. Even a nonempty terminal batch is paid. -/
theorem reserved {α : Type} {used : Bool} {attempts : List (Reservation.Attempt α)}
    {r : Reservation.Output α} {v : Seen J}
    (scope : Reservation.replay quota used attempts = true)
    (hit : r ∈ Reservation.returned attempts)
    (rec : Recorded s choose n [] v (Reservation.launches attempts)) :
    let t := scenario s choose n
    let p := plan choose n
    used = false ∧ (Reservation.claims attempts).length = 1 ∧
      check quota ((chain choose n []).last v ++ issued p v) = true ∧
      complete t v ∧ complete (gated quota p t) v ∧
      v = fixed t ∧ v = fixed (gated quota p t) := by
  intro t p
  obtain ⟨fresh,one,_,_,_,_,paid⟩ := Reservation.sole_output scope hit
  obtain ⟨ok,exactStarts⟩ := rec.compose
  rw [← exactStarts,inventory] at paid
  have both := (check_perm quota ((chronological_perm p v).append_right
    ((chain choose n []).last v) |>.trans List.perm_append_comm)).mp paid
  have before : check quota (issued p v) = true := by
    rw [check_spec,Quota.fits] at both ⊢
    simp only [List.map_append,List.sum_append] at both
    exact ⟨(Nat.le_add_left _ _).trans both.1,(Nat.le_add_left _ _).trans both.2.1,
      (Nat.le_add_left _ _).trans both.2.2⟩
  have gate := Blocks.Concrete.gated_complete quota p t v ok before
  exact ⟨fresh,one,both,ok,gate,full_play t v ok,full_play _ v gate⟩


/-! A concrete request space for adaptive seeds. This optional constructor
uses one layout per seed, with nonce-indexed data. If two launches share
a seed the selector may change scheduling, but it cannot redefine the
work, trace or answer of an already named request. -/

namespace Physical
open Blocks (Request)
open Worker (Key encode)
open Syscoin.BabyBear6.E39610A6 (L)

inductive Work (α : Type) where
  | lookup (k : Kind) (tuples : Key → List (L × NativeSampler.LookupWork.Tuple k))
      (fits : ∀ j, (tuples j).length ≤ (lookupLayout k).fractions)
  | memory (caps : Caps α) (leading : Nat)
      (tables : Key → Emission.Table (Emission.inventory caps.bins leading))
      (small : caps.count ≤ 2^13 + 8)

variable {α : Type}

def Work.slot : Work α → Slot
  | .lookup k .. => .lookup k
  | .memory .. => .memory

def Work.size : Work α → Nat
  | .lookup .. => 0
  | .memory caps .. => caps.count

noncomputable def Work.rows (fallback : NativeSampler.Memory.Trace) (i : Key) :
    Work α → NativeSampler.Memory.Trace
  | .lookup .. => fallback
  | .memory caps _ tables small =>
    Emission.Rows.trace (tables i) (by rw [← cap_count]; exact small)

noncomputable def Work.test (t : NativeSampler.Memory.Trace) (i : Key) :
    Work α → Action space
  | .lookup k tuples fits => .lookup k (tuples i) (fits i)
  | .memory .. => NativeMemoryTrials.action t

variable (base : Scenario Request K) (book : Seed → Work α)

noncomputable def model : Scenario Request K :=
  let rows := fun p : Request => (book p.1).rows (base.trace p) p.2
  {base with req := id, trace := rows, test := fun p => (book p.1).test (rows p) p.2}

theorem injective : Function.Injective (model base book).req := fun _ _ eq => eq

def header (seed : Seed) (key : Nat → Key) : Header Request :=
  ⟨(book seed).slot,(book seed).size,fun i => (seed,key i)⟩

theorem bound (seed : Seed) (key : Nat → Key) (i : Nat) :
    (header book seed key).bound (model base book) i := by
  simp only [Header.bound,header,model]
  cases book seed with
  | lookup => rfl
  | memory caps leading tables small =>
    exact ⟨rfl,Emission.geometry caps leading (tables (key i)) rfl
      (Emission.Rows.decodes _ (by rw [← cap_count]; exact small))⟩

def config (seed : Seed) (width : Fin workers) (det : Bool) : Config Request :=
  ⟨header book seed encode,seed,width.val+1,det,fun _ => 0⟩

theorem binding (seed : Seed) (w : Fin workers) (det : Bool) :
    Binding (config book seed w det) (model base book) workers := by
  refine ⟨?_,?_,fun i hi => ⟨bound base book seed encode i,rfl,?_⟩,
    fun _ => ⟨bound base book seed (fun _ => encode Worker.sentinel) 0,rfl,rfl⟩⟩
  · simp only [Header.shape,Worker.Config.size,config,header]
    split
    · next h => simp [h,Worker.serial]
    · next h => simp only [h,Worker.serial,Bool.false_eq_true,ite_false]; exact w.isLt
  · unfold Worker.Config.size
    split <;> exact Nat.zero_lt_succ _
  · unfold limit at hi
    exact Nat.mod_eq_of_lt (by omega : i < 2^64)

/-- The work selector can act on the preceding journals and challenges.
For a free recheck it gives a position in the earlier request list. -/
inductive Choice (keys : List Request) where
  | search (seed : Seed) (width : Fin workers) (det : Bool) (sched : Worker.Events.Schedule)
  | reuse (prior : Fin keys.length) (depth : Read)
  | check (request : Request) (depth : Read)

abbrev Select := (pre : List (Finished Request)) → Option (Choice (pastKeys pre))

def part {keys : List Request} : Choice keys → Stage Request
  | .search seed w det sched => .search (config book seed w det) sched
  | .reuse i r => .reuse (keys.get i) r
  | .check p r => .singleton (header book p.1 (fun _ => p.2)) r

def policy (select : Select) : Policy Request :=
  fun pre => (select pre).map (part book)

theorem valid (select : Select) : Bound (model base book) workers (policy book select) := by
  intro pre d chosen
  obtain ⟨choice,_,rfl⟩ := Option.map_eq_some_iff.mp chosen
  cases choice with
  | search seed w det => exact binding base book seed w det
  | reuse i => exact List.get_mem _ i
  | check p r =>
    refine ⟨?_,bound base book p.1 (fun _ => p.2) 0⟩
    simp only [Header.shape,header]
    split
    · trivial
    · exact Nat.succ_le_succ (Nat.zero_le 191)

theorem histories (select : Select) (count : Nat) :
    let choose := policy book select
    let t := gated quota (plan choose count) (scenario (model base book) choose count)
    Histories t.test t.trace t.req (ask t) t.fuel workers 54 54 5 :=
  quota_histories (valid base book select) count

noncomputable def prepareInput (select : Select) (count : Nat)
    (join : Joined (policy book select) count []) (input : Data) :
    let choose := policy book select
    let game := scenario (model base book) choose count
    Adaptive.Invariant (gated quota (plan choose count) (fixedInput game input))
      workers (plan choose count) (fun _ => []) :=
  releaseInvariant (valid base book select) count join input

end Physical


/-! Synthetic caller checks only. A dropped start, a serial job with its
own verify and full read, then another job selected by the first challenge
word. The second job can repeat the first request. Extra verifier reads
follow without minting another search occurrence. -/
namespace Example
open Physical
open Blocks (Request)
open Worker (encode)
open Worker.Events (turns)

private def seed (x : Nat) : Seed :=
  fun _ => ⟨x % 2^32,by rw [NativeSampler.limit]; exact Nat.mod_lt _ (by decide)⟩

private def catalog (_ : Seed) : Work Unit :=
  .lookup .unified_reduced_machine (fun _ => []) (fun _ => Nat.zero_le _)

private def after (x : Finished Request) : Seed :=
  match x.replies with
  | (_, .lookup (_,a :: _,_)) :: _ => seed a
  | _ => seed 0

private def more (pre : List (Finished Request)) : Option (Choice (pastKeys pre)) :=
  if h : 0 < (pastKeys pre).length then
    some (.reuse ⟨0,h⟩ (if pre.length = 5 then .full else .probe))
  else none

def select : Select
  | [] => some (.search (seed 0) ⟨0,by decide⟩ false (turns []))
  | [_] => some (.search (seed 0) ⟨0,by decide⟩ false
    (turns [.run 0,.run 0,.join,.join,.join]))
  | [x,_] => some (.search (after x) ⟨0,by decide⟩ false (turns [.run 0,.run 0]))
  | x :: y :: z :: tail => more (x :: y :: z :: tail)

private theorem suffix (n : Nat) (x y z : Finished Request) (rest : List (Finished Request)) :
    Joined (policy catalog select) n (x :: y :: z :: rest) := by
  induction n generalizing x y z rest with
  | zero => trivial
  | succ n ih =>
    rw [Joined]
    by_cases pos : 0 < (pastKeys (x :: y :: z :: rest)).length
    · simp only [policy,select,more,dite_eq_left pos,Option.map_some]
      refine ⟨fun h => ?_,fun v => ih _ _ _ _⟩
      exact (Option.some_ne_none _ h).elim
    · simp only [policy,select,more,dite_eq_right pos,Option.map_none]

private theorem first (s : Seed) (ts : List Worker.Events.Turn) :
    (launch (config catalog s ⟨0,by decide⟩ false) (turns (.run 0 :: ts))).call [] ≠ none := by
  change Worker.Events.next _ _ [] ≠ none
  rw [Worker.Events.next,Worker.Events.boundary,Worker.Events.settle]
  have quiet : Worker.Events.quiet (config catalog s ⟨0,by decide⟩ false) (turns (.run 0 :: ts))
      (Worker.Events.initial (config catalog s ⟨0,by decide⟩ false)) = none := rfl
  rw [quiet]
  exact Option.some_ne_none _

theorem joined : Joined (policy catalog select) 6 [] := by
  rw [Joined]
  refine ⟨fun _ => ?_,fun u => ?_⟩
  · apply Option.isSome_iff_ne_none.mp
    decide +kernel
  · rw [Joined]
    refine ⟨fun h => ?_,fun v => ?_⟩
    · exact (first (seed 0) [.run 0,.join,.join,.join] h).elim
    · rw [Joined]
      refine ⟨fun h => ?_,fun w => suffix _ _ _ _ _⟩
      exact (first _ [.run 0] h).elim

noncomputable def exampleTree (base : Scenario Request K) (input : Data)
    (g : Request → Answer space) :
    let p := policy catalog select
    Blocks.Concrete.TreeReceipt.Full
      (gated quota (plan p 6) (fixedInput (scenario (model base catalog) p 6) input))
      (plan p 6) g :=
  (prepareInput base catalog select 6 joined input).tree g

private def request (x : Nat) : Request := (seed x,encode 0)

private def one : Seen Request := [(request 0,.word 0)]
private def two := (request 0,Visible.word 0) :: one
private def draw (x : Nat) : Seen Request :=
  (request 0,.lookup (0,[x,0,0,0,0,0],[0,0,0,0,0,0])) :: two
private def again (n : Nat) := List.replicate n (request 0,Visible.word 0) ++ draw 0
private def demo := chain (policy catalog select) 6 []

private def peek (v : Seen Request) :=
  (demo.call v).map (fun p =>
    ((p.1.1 0).val,p.1.2.val,match p.2 with | .probe => false | .full => true))

theorem calls_test :
    demo.plan [] = [.lookup,.lookup] ∧
    peek [] = some (0,0,false) ∧ peek one = some (0,0,false) ∧
    peek two = some (0,0,true) ∧ peek (draw 17) = some (17,0,false) ∧
    peek (draw 0) = some (0,0,false) ∧ peek (again 1) = some (0,0,false) ∧
    peek (again 2) = some (0,0,false) ∧ peek (again 3) = some (0,0,true) ∧
    peek ((request 0,Visible.lookup (0,List.replicate 6 0,List.replicate 6 0)) :: again 3) = none := by
  decide +kernel

theorem quota_test :
    let v := (request 0,Visible.lookup (0,List.replicate 6 0,List.replicate 6 0)) :: again 3
    inventory demo v = [.lookup,.lookup,.lookup] ∧
    check quota (inventory demo v ++ List.replicate 51 .lookup) = true ∧
    check quota (inventory demo v ++ List.replicate 52 .lookup) = false ∧
    (chain (policy catalog select) 1 []).last [] = [.lookup] := by
  decide +kernel

end Example


/-! The chronological record interface of ReleaseCertificate.Capture.
Each start chunk is compared at its actual prefix. A simultaneous list
of equal charges, without that timing information, would not suffice. -/
open Blocks.Concrete
open Blocks.Concrete.Chronology (Record)

private theorem suffix_auth (u : Seen J) {v : Seen J} (ok : authentic s (u ++ v)) :
    authentic s v := by
  induction u with
  | nil => exact ok
  | cons x u ih => exact ih ok.1

private theorem scanning [DecidableEq J] (p : Plan J) (rs : List (Record J)) (v : Seen J)
    (ok : authentic s (Chronology.seen rs ++ v)) (stop : s.next (Chronology.seen rs ++ v) = none)
    (paid : ∀ (pre : List (Record J)) (r : Record J) post, rs = pre ++ r :: post →
      r.starts.filterMap Matches.charge = p (Chronology.seen pre ++ v)) :
    Chronology.scan s p v rs = true := by
  induction rs generalizing v with
  | nil => exact Option.isNone_iff_eq_none.mpr stop
  | cons r rs ih =>
    have expand (xs : List (Record J)) :
        Chronology.seen (r :: xs) ++ v = Chronology.seen xs ++ r.read.pair :: v := by
      simp only [Chronology.seen,HashRead.history,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append]
    rw [expand] at ok stop
    obtain ⟨_,dep,read,native⟩ := suffix_auth (Chronology.seen rs) ok
    change s.next v = some (r.read.key,dep) at read
    have depth : Worker.Events.depth r.read.reading.view = dep := by
      rw [Blocks.Concrete.native_read native]
      cases dep <;> cases mode s r.read.key <;> rfl
    have kind (y : HashRead.Reading) : Worker.Events.depth y.view = y.depth := by
      cases y <;> rfl
    rw [kind] at depth
    rw [← depth] at read
    refine (Chronology.step s p).mpr ⟨⟨read,paid [] r rs rfl⟩,ih _ ok stop ?_⟩
    intro pre x post eq
    rw [← expand]
    exact paid (r :: pre) x post (by rw [eq,List.cons_append])

/-- For the fixed receipt, supply hash-read and timing evidence at each
record. The completed stage views determine the entire next-call scan,
including order, read depth, termination and fuel. -/
theorem Recorded.audit [DecidableEq J] {rs : List (Record J)}
    (rec : Recorded s choose n [] (Chronology.seen rs) ss)
    (entries : ∀ r ∈ rs, HashRead.Matches s r.read)
    (paid : ∀ (pre : List (Record J)) (r : Record J) post, rs = pre ++ r :: post →
      r.starts.filterMap Matches.charge = plan choose n (Chronology.seen pre)) :
    ReadCheck.audit (scenario s choose n) (plan choose n) rs = true := by
  have ok : complete (scenario s choose n) (Chronology.seen rs) := rec.compose.1
  refine (ReadCheck.audit_iff _ _ _).mpr ⟨?_,?_,?_⟩
  · apply scanning
    · rw [List.append_nil]; exact ok.1
    · rw [List.append_nil]; exact ok.2.2
    · simpa only [List.append_nil] using paid
  · intro r mem
    have e := entries r mem
    exact ⟨e.args,e.words,e.request,e.slot⟩
  · simpa only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map] using ok.2.1


/-- The stack is in reverse launch order even within a single batch.
An in-place update never changes a cursor's position or charge. -/
theorem batch_order (run : Batch s width g cs ss ks ds) :
    ds.reverse.map Cursor.start = cs.reverse.map Cursor.start ++ ss := by
  induction run with
  | idle => rw [List.append_nil]
  | openJob _ _ ih =>
    rw [ih,List.reverse_cons,List.map_append,List.append_assoc]
    rfl
  | @use pre post d e k step =>
    have same : e.start = d.start := by cases step <;> rfl
    simp only [List.map_reverse,List.map_append,List.map_cons,same,List.append_nil]
  | verify =>
    rw [List.reverse_cons,List.map_append]
    rfl

theorem prefix_order {p : Plan J} (run : Prefix s width g p h cs) :
    cs.reverse.map Cursor.start = chronological p (visible s h) := by
  induction run with
  | nil => rfl
  | reply _ _ step ih =>
    rw [batch_order step,ih]
    rfl

/-- Indexing the reversed final stack gives a separate cursor at each
chronological position, including identical or never-probed starts.
The key projection keeps multiplicity but does not serialize workers. -/
theorem occurrences (ok : Bound s width choose) (count : Nat) (g : J → Answer space) :
    let t := scenario s choose count
    let h := trace t g
    ∃ ds : List (Cursor J), Sound t width g ds ∧
      (h.map Prod.fst).Perm (ds.flatMap Cursor.keys) ∧
      ds.reverse.map Cursor.start = inventory (chain choose count []) (visible t h) := by
  intro t h
  obtain ⟨_,xs,ys,run,tail⟩ := ((localInvariant ok count).tree g).stopped g
  obtain ⟨live,keys,_⟩ := prefix_exact _ _ _ _ run
  obtain ⟨valid,add,_⟩ := batch_exact _ _ _ tail live
  refine ⟨ys,valid,keys.trans add,?_⟩
  rw [batch_order tail,prefix_order run]
  rfl

#print axioms Same
#print axioms transport
#print axioms frame
#print axioms prepend
#print axioms Has
#print axioms Covers
#print axioms recheck
#print axioms Segment
#print axioms Segment.game
#print axioms Segment.view
#print axioms Reads
#print axioms Safe
#print axioms launch
#print axioms launch_fuel
#print axioms launchSafe
#print axioms endHere
#print axioms endSafe
#print axioms single
#print axioms reuseSafe
#print axioms verifySafe
#print axioms Cut
#print axioms cut
#print axioms Point
#print axioms dispatch
#print axioms link
#print axioms linkSafe
#print axioms Segment.Closed
#print axioms invariant
#print axioms closedInvariant
#print axioms limitTail
#print axioms gatedInvariant
#print axioms gatedClosed
#print axioms all_tables
#print axioms histories
#print axioms Stage
#print axioms Stage.part
#print axioms Stage.Bound
#print axioms Stage.safe
#print axioms Finished
#print axioms Stage.close
#print axioms Policy
#print axioms pastKeys
#print axioms Bound
#print axioms chain
#print axioms chainSafe
#print axioms Joined
#print axioms link_closed
#print axioms closed
#print axioms scenario
#print axioms plan
#print axioms requests
#print axioms localInvariant
#print axioms execution
#print axioms quota_histories
#print axioms Bound.fixed
#print axioms releaseInvariant
#print axioms full
#print axioms chronological
#print axioms inventory
#print axioms chronological_perm
#print axioms append_complete
#print axioms recorded_job
#print axioms recorded_read
#print axioms Recorded
#print axioms Recorded.compose
#print axioms reserved
#print axioms Physical.Work
#print axioms Physical.Work.slot
#print axioms Physical.Work.size
#print axioms Physical.Work.rows
#print axioms Physical.Work.test
#print axioms Physical.model
#print axioms Physical.injective
#print axioms Physical.header
#print axioms Physical.bound
#print axioms Physical.config
#print axioms Physical.binding
#print axioms Physical.Choice
#print axioms Physical.Select
#print axioms Physical.part
#print axioms Physical.policy
#print axioms Physical.valid
#print axioms Physical.histories
#print axioms Physical.prepareInput
#print axioms Example.select
#print axioms Example.joined
#print axioms Example.exampleTree
#print axioms Example.calls_test
#print axioms Example.quota_test
#print axioms Recorded.audit
#print axioms batch_order
#print axioms prefix_order
#print axioms occurrences
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
