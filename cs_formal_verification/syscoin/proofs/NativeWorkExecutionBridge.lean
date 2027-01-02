import NativeWorkGate
import NativeWorkIndex
import NativeWorkReservation
import NativeWorkEmission

/-!
SYSCOIN. A refinement of the full-round CPU lookup/memory projection.
One cursor per start, including restarts and jobs with no report. The
event evidence is stronger than the published JSON. It includes in-flight
worker prefixes, actual key and trace bindings, and every verification.
WHIR stays in its separate local estimate.

The durable CLI marker excludes other entries in its protected scope.
The inventory check runs after proving and verification. Neither supplies
the per-table steps of the ideal caller, whose plan precedes each reply.
-/
set_option autoImplicit false
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
open QueryOracle NativeAttempts FreshTrials NativeWorkSchedule
open NativeMemoryTrials (Draw space)
open Blocks (Log Request)
open Blocks.Concrete (Scenario Plan visible ask)
attribute [local irreducible] draws hits space NativeSampler.limit

/-! Reconstruct the worker paths at any cut, including inside a block. -/

def lane (p w n : Nat) := (List.range n).map (nonce p w)

def paths (p w : Nat) : List Nat → List (List Nat)
  | [] => []
  | n :: ns => lane p w n :: paths p (w+1) ns

private theorem lengths (p w : Nat) (ns : List Nat) :
    (paths p w ns).map List.length = ns := by
  induction ns generalizing w with
  | nil => rfl
  | cons n ns ih => simp [paths,lane,ih]

private theorem flatten_paths (ns : List Nat) :
    (paths ns.length 0 ns).flatten = candidates ns := by
  unfold candidates
  generalize ns.length = p
  generalize (0 : Nat) = w
  induction ns generalizing w with
  | nil => rfl
  | cons n ns ih =>
    rw [paths,List.flatten_cons,ih]
    rfl

private theorem at_worker (p w : Nat) (a b : List Nat) (n : Nat) :
    paths p w (a ++ n :: b) = paths p w a ++
      lane p (w+a.length) n :: paths p (w+a.length+1) b := by
  induction a generalizing w with
  | nil => rfl
  | cons x a ih =>
    rw [List.cons_append,paths,ih,paths,List.cons_append,List.length_cons,
      show w + (a.length + 1) = w + 1 + a.length by omega]

private theorem increment (p w n : Nat) :
    lane p w (n+1) = lane p w n ++ [nonce p w n] := by
  rw [lane,lane,List.range_succ,List.map_append,List.map_singleton]

/-- Extending a single worker adds precisely its *next* scheduled nonce.
The other workers keep their indices and their partial blocks. -/
theorem advance (a b : List Nat) (n : Nat) :
    let p := (a ++ n :: b).length
    (nonce p a.length n :: candidates (a ++ n :: b)).Perm
      (candidates (a ++ (n+1) :: b)) := by
  intro p
  rw [← flatten_paths,← flatten_paths,
    show (a ++ (n+1) :: b).length = p by simp [p],
    at_worker,at_worker,Nat.zero_add,increment]
  simp only [List.flatten_append,List.flatten_cons,List.append_assoc,
    List.singleton_append]
  exact ((List.perm_middle.symm).trans (List.Perm.append_left _
    List.perm_middle.symm))

def Exits (wins : Nat → Bool) (ns : List Nat) : Prop :=
  ∀ xs ∈ paths ns.length 0 ns, scan (fun _ => false) wins xs = xs

private theorem scan_snoc {wins : Nat → Bool} {xs : List Nat} (x : Nat)
    (miss : ∀ y ∈ xs, wins y = false) :
    scan (fun _ => false) wins (xs ++ [x]) = xs ++ [x] := by
  induction xs with
  | nil => simp [scan]
  | cons y ys ih =>
    have no := miss y (List.mem_cons_self ..)
    simp [scan,no,ih (fun z h => miss z (List.mem_cons_of_mem _ h))]

private theorem extend {wins : Nat → Bool} {a b : List Nat} {n : Nat}
    (ok : Exits wins (a ++ n :: b))
    (live : lastPass wins (lane (a ++ n :: b).length a.length n) = none) :
    Exits wins (a ++ (n+1) :: b) := by
  unfold Exits at *
  rw [show (a ++ (n+1) :: b).length = (a ++ n :: b).length by simp]
  rw [at_worker,Nat.zero_add] at ok ⊢
  intro xs h
  rcases List.mem_append.mp h with left | right
  · exact ok xs (List.mem_append_left _ left)
  rcases List.mem_cons.mp right with rfl | tail
  · have old := ok _ (List.mem_append_right _ (List.mem_cons_self ..))
    have empty := scan_report (fun _ => false) wins (lane (a ++ n :: b).length a.length n)
    rw [old,live,Option.toList_none] at empty
    rw [increment]
    apply scan_snoc
    intro v hv
    apply Bool.eq_false_iff.mpr
    intro pass
    have inside := (List.mem_filter (p := wins)).mpr ⟨hv,pass⟩
    rw [empty] at inside
    contradiction
  exact ok xs (List.mem_append_right _ (List.mem_cons_of_mem _ tail))

private theorem recorded {wins : Nat → Bool} {ns : List Nat} (h : Exits wins ns) :
    Recorded wins ns (reports wins (paths ns.length 0 ns)) :=
  ⟨_,lengths _ _ _,flatten_paths _,rfl,fun xs hx => ⟨_,_,(h xs hx).symm⟩⟩

/-! Event vocabulary. No worker report, winner, or job identifier is needed
to select a cursor. A split of the list selects a particular occurrence. -/

variable {J K : Type}

structure Header (J : Type) where
  slot : Slot
  components : Nat
  key : Nat → J

def Header.charge (d : Header J) : Start :=
  match d.slot with
  | .lookup _ => .lookup
  | .memory => .memory d.components

def Header.shape (d : Header J) (width p : Nat) : Prop :=
  match d.slot with
  | .lookup _ => p = 1
  | .memory => p ≤ width

/-- The same test and request functions are used throughout the stream.
Geometry is required on the actual candidate even when the probe fails. -/
def Header.bound (d : Header J) (s : Scenario J K) (v : Nat) : Prop :=
  match d.slot with
  | .lookup k => (s.test (d.key v)).slot = some (.lookup k)
  | .memory => s.test (d.key v) = NativeMemoryTrials.action (s.trace (d.key v)) ∧
      Geometry (s.trace (d.key v)) d.components

abbrev Seed := NativeSampler.DrawLayout.Digest

/-- A missing seed denotes a separately charged verification. Its logical
nonce is zero and its physical nonce is supplied by the request itself. -/
structure Cursor (J : Type) where
  header : Header J
  seed : Option Seed
  counts : List Nat
  checks : List Nat

def Cursor.start (c : Cursor J) := c.header.charge
def Cursor.keys (c : Cursor J) := (requests c.counts c.checks).map c.header.key
def Cursor.fresh (d : Header J) (seed : Seed) (p : Nat) : Cursor J :=
  ⟨d,some seed,List.replicate p 0,[]⟩

variable (s : Scenario J K) (width : Nat) (f : J → Answer space)

def Cursor.wins (c : Cursor J) := okAt s.test f ∘ c.header.key

def Cursor.found (c : Cursor J) :=
  reports (c.wins s f) (paths c.counts.length 0 c.counts)

structure Valid (c : Cursor J) : Prop where
  shape : c.header.shape width c.counts.length
  exits : Exits (c.wins s f) c.counts
  repeats : ∀ i ∈ c.checks, i ∈ candidates c.counts
  tested : ∀ i ∈ candidates c.counts, c.header.bound s i
  physical : match c.seed with
    | none => c.counts = [1]
    | some seed => ∀ i ∈ candidates c.counts,
        (s.req (c.header.key i)).1 = seed ∧ (s.req (c.header.key i)).2.val = i

def launch (c : Cursor J) (ok : Valid s width f c) : Launch J :=
  ⟨⟨c.counts,c.checks,c.header.key,c.header.slot,ok.repeats⟩,
    c.found s f,c.header.components⟩

/-- Passing worker occurrences include losing passes. This equality uses
the whole worker vector, independently of publication or a finalizer. -/
theorem passes_exact {c : Cursor J} (ok : Valid s width f c) :
    (c.found s f).filterMap id = (candidates c.counts).filter (c.wins s f) :=
  (recorded_exact (recorded ok.exits)).2

private theorem realize {c : Cursor J} (ok : Valid s width f c) :
    (launch s width f c ok).Realizes s.test s.trace f width := by
  refine ⟨recorded ok.exits,?_⟩
  have sh := ok.shape
  have bind := ok.tested
  unfold Header.shape at sh
  unfold Header.bound at bind
  simp only [launch]
  cases e : c.header.slot <;> rw [e] at sh bind <;> exact ⟨sh,bind⟩

private theorem encode {c : Cursor J} (ok : Valid s width f c) :
    (launch s width f c ok).Encoded s.req := by
  have enc := ok.physical
  cases e : c.seed with
  | none =>
    rw [e] at enc
    exact singleton_encoded _ _ enc
  | some seed =>
    rw [e] at enc
    refine ⟨seed,0,.inl rfl,?_⟩
    simpa only [launch,Nat.zero_add] using enc

private theorem empty_paths (p w n : Nat) :
    paths p w (List.replicate n 0) = List.replicate n [] := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,paths,ih,List.replicate_succ]; rfl

private theorem empty_candidates (p : Nat) : candidates (List.replicate p 0) = [] := by
  rw [← List.length_eq_zero_iff,length_candidates,List.sum_replicate]
  simp

private theorem fresh_valid {d : Header J} {p : Nat} (seed : Seed)
    (shape : d.shape width p) : Valid s width f (.fresh d seed p) := by
  constructor
  · simpa only [Cursor.fresh,List.length_replicate] using shape
  · intro xs mem
    rw [Cursor.fresh,empty_paths] at mem
    rw [(List.mem_replicate.mp mem).2]
    rfl
  · simp [Cursor.fresh]
  · simp [Cursor.fresh,empty_candidates]
  · simp [Cursor.fresh,empty_candidates]

private theorem single_valid {d : Header J}
    (shape : d.shape width 1) (bind : d.bound s 0) :
    Valid s width f ⟨d,none,[1],[]⟩ := by
  constructor
  · exact shape
  · intro xs mem
    simp only [List.length_cons,List.length_nil,paths,List.mem_singleton] at mem
    rw [mem,increment]
    exact scan_snoc _ (by simp [lane])
  · simp
  · intro i hi
    change i ∈ candidates [1] at hi
    rw [serial,List.mem_range] at hi
    rw [show i = 0 by omega]
    exact bind
  · rfl

/-- One call on an existing occurrence. A worker at local offset n may
advance only if its earlier probes failed. Finalization and other rechecks
read an already issued logical nonce of this very cursor. No success of
the check is required. The same key also fixes the request and the test. -/
inductive Step : Cursor J → J → Cursor J → Prop where
  | probe {d : Header J} {seed : Seed} {a b checks : List Nat} {n : Nat}
      (live : lastPass (okAt s.test f ∘ d.key) (lane (a ++ n :: b).length a.length n) = none)
      (bind : d.bound s (nonce (a ++ n :: b).length a.length n))
      (physical : let i := nonce (a ++ n :: b).length a.length n
        (s.req (d.key i)).1 = seed ∧ (s.req (d.key i)).2.val = i) :
      Step ⟨d,some seed,a ++ n :: b,checks⟩ (d.key (nonce (a ++ n :: b).length a.length n))
        ⟨d,some seed,a ++ (n+1) :: b,checks⟩
  | recheck {c : Cursor J} {i : Nat} (seen : NativeWorkSchedule.issued c.counts i = true) :
      Step c (c.header.key i) { c with checks := i :: c.checks }

private theorem step_valid {c c' : Cursor J} {j : J} (go : Step s f c j c')
    (ok : Valid s width f c) : Valid s width f c' := by
  cases go with
  | @probe d seed a b checks n live bind enc =>
    have add := advance a b n
    constructor
    · simpa only [List.length_append,List.length_cons] using ok.shape
    · exact extend ok.exits live
    · intro v h
      exact add.mem_iff.mp (List.mem_cons_of_mem _ (ok.repeats v h))
    · intro v hv
      rcases List.mem_cons.mp (add.mem_iff.mpr hv) with rfl | old
      · exact bind
      · exact ok.tested _ old
    · intro v hv
      rcases List.mem_cons.mp (add.mem_iff.mpr hv) with rfl | old
      · exact enc
      · exact ok.physical _ old
  | @recheck c i seen =>
    refine ⟨ok.shape,ok.exits,?_,ok.tested,ok.physical⟩
    intro v h
    rcases List.mem_cons.mp h with rfl | old
    · exact (issued_iff _ _).mp seen
    · exact ok.repeats _ old

private theorem step_keys {c c' : Cursor J} {j : J} (go : Step s f c j c') :
    (j :: c.keys).Perm c'.keys ∧ c'.start = c.start := by
  cases go with
  | @probe d seed a b checks n _ _ _ =>
    exact ⟨((advance a b n).append_right checks).map d.key,rfl⟩
  | @recheck c i _ =>
    exact ⟨(List.perm_middle.symm).map c.header.key,rfl⟩

/-- A batch contains any new starts followed by zero or one call. A
start needs no future report or even a first probe. The list split in
`use` permits arbitrary interleaving. `verify` includes an unmatched
finalization at any physical nonce as an additional billed launch. -/
inductive Batch : List (Cursor J) → List Start → List J → List (Cursor J) → Prop where
  | idle {xs : List (Cursor J)} : Batch xs [] [] xs
  | openJob {xs ys : List (Cursor J)} {ss : List Start} {ks : List J}
      {d : Header J} {seed : Seed} {p : Nat} (shape : d.shape width p)
      (rest : Batch (Cursor.fresh d seed p :: xs) ss ks ys) :
      Batch xs (d.charge :: ss) ks ys
  | use {pre post : List (Cursor J)} {c c' : Cursor J} {j : J} (go : Step s f c j c') :
      Batch (pre ++ c :: post) [] [j] (pre ++ c' :: post)
  | verify {xs : List (Cursor J)} {d : Header J} (shape : d.shape width 1)
      (bind : d.bound s 0) :
      Batch xs [d.charge] [d.key 0] (⟨d,none,[1],[]⟩ :: xs)

def Sound (xs : List (Cursor J)) : Prop := ∀ c ∈ xs, Valid s width f c

/-- Local conservation laws, including the no-reply case. Appending a
fresh job changes the starts even if it never contributes a key. -/
theorem batch_exact {xs ys : List (Cursor J)} {ss : List Start} {ks : List J}
    (run : Batch s width f xs ss ks ys) (ok : Sound s width f xs) :
    Sound s width f ys ∧ (ks ++ xs.flatMap Cursor.keys).Perm (ys.flatMap Cursor.keys) ∧
      (ys.map Cursor.start).Perm (ss ++ xs.map Cursor.start) := by
  induction run with
  | idle => exact ⟨ok,.refl _,.refl _⟩
  | @openJob xs ys ss ks d seed p sh _ ih =>
    have base : Sound s width f (Cursor.fresh d seed p :: xs) := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | old
      · exact fresh_valid s width f seed sh
      · exact ok _ old
    obtain ⟨valid,keys,starts⟩ := ih base
    have nil : (Cursor.fresh d seed p).keys = [] := by
      simp [Cursor.keys,Cursor.fresh,requests,empty_candidates]
    rw [List.flatMap_cons,nil,List.nil_append] at keys
    exact ⟨valid,keys,starts.trans List.perm_middle⟩
  | @use pre post c c' j go =>
    obtain ⟨keys,same⟩ := step_keys s f go
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with left | right
      · exact ok _ (List.mem_append_left _ left)
      rcases List.mem_cons.mp right with rfl | tail
      · exact step_valid s width f go (ok _ (List.mem_append_right _ (List.mem_cons_self ..)))
      exact ok _ (List.mem_append_right _ (List.mem_cons_of_mem _ tail))
    · simp only [List.flatMap_append,List.flatMap_cons,List.singleton_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left _ (keys.append_right _))
    · simp only [List.map_append,List.map_cons,same,List.nil_append]
      exact .refl _
  | @verify xs d sh bind =>
    refine ⟨?_,?_,.refl _⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | old
      · exact single_valid s width f sh bind
      · exact ok _ old
    · simp [Cursor.keys,requests,serial]

variable (plan : Plan J)

/-- Histories are newest first. Each reply consumes exactly one call.
The launch list for that call is read from the *earlier* visible history.
A denied plan causes no transition. No plan is inferred from the winner. -/
inductive Prefix : Log J → List (Cursor J) → Prop where
  | nil : Prefix [] []
  | reply {h : Log J} {xs ys : List (Cursor J)} {j : J}
      (prev : Prefix h xs) (read : ask s h = some j)
      (batch : Batch s width f xs (plan (visible s h)) [j] ys) :
      Prefix ((j,(f j).val) :: h) ys

/-- Full multiplicities at every boundary, before converting to launches.
Keys can repeat within and across jobs. Repeated starts are never merged. -/
theorem prefix_exact {h : Log J} {xs : List (Cursor J)}
    (run : Prefix s width f plan h xs) :
    Sound s width f xs ∧ (h.map Prod.fst).Perm (xs.flatMap Cursor.keys) ∧
      (xs.map Cursor.start).Perm (Blocks.Concrete.issued plan (visible s h)) := by
  induction run with
  | nil => exact ⟨by simp [Sound],.nil,.nil⟩
  | @reply h xs ys j _ _ batch ih =>
    obtain ⟨ok,keys,starts⟩ := ih
    obtain ⟨valid,delta,added⟩ := batch_exact s width f batch ok
    exact ⟨valid,(keys.cons j).trans delta,added.trans (List.Perm.append_left
      (plan (visible s h)) starts)⟩

private theorem convert {xs : List (Cursor J)} (ok : Sound s width f xs) :
    ∃ ls : List (Launch J),
      ls.flatMap (fun l => l.job.keys) = xs.flatMap Cursor.keys ∧
      ls.map Launch.start = xs.map Cursor.start ∧
      (∀ l ∈ ls, l.Realizes s.test s.trace f width) ∧ (∀ l ∈ ls, l.Encoded s.req) := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons c cs ih =>
    have good := ok c (List.mem_cons_self ..)
    obtain ⟨ls,keys,starts,valid,encoded⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem c hz))
    refine ⟨launch s width f c good :: ls,?_,?_,?_,?_⟩
    · rw [List.flatMap_cons,List.flatMap_cons,keys]
      rfl
    · rw [List.map_cons,List.map_cons,starts]
      rfl
    · exact List.forall_mem_cons.mpr ⟨realize s width f good,valid⟩
    · exact List.forall_mem_cons.mpr ⟨encode s width f good,encoded⟩

private theorem replay_prefix {h : Log J} {xs : List (Cursor J)}
    (run : Prefix s width f plan h xs) (n : Nat) :
    Audit.calls (ask s) (h.length + n) f =
      Procedure.terminal (ask s) (fun i => (f i).val) n h := by
  induction run generalizing n with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | @reply h xs ys j _ read _ ih =>
    rw [List.length_cons,show h.length + 1 + n = h.length + (n+1) by omega,
      ih (n+1),Procedure.terminal,read]

theorem replay_stop {h : Log J} {xs : List (Cursor J)}
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel)
    (halt : ask s h = none) : Audit.calls (ask s) s.fuel f = h := by
  have e := replay_prefix s width f plan run (s.fuel - h.length)
  rw [Nat.add_sub_of_le short] at e
  apply e.trans
  cases s.fuel - h.length with
  | zero => rfl
  | succ => rw [Procedure.terminal,halt]

/-- Require a real stop even at the fuel limit. Include any
final starts after the last reply in the supplied inventory. Such starts
are not part of Concrete.issued and must not be silently dropped. -/
theorem execution {h : Log J} {xs ys : List (Cursor J)} {tail : List Start}
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel)
    (halt : ask s h = none) (last : Batch s width f xs tail [] ys) :
    Execution s.test s.trace s.req (ask s) f s.fuel width
      (tail ++ Blocks.Concrete.issued plan (visible s h)) := by
  obtain ⟨ok,keys,starts⟩ := prefix_exact s width f plan run
  obtain ⟨good,more,allStarts⟩ := batch_exact s width f last ok
  obtain ⟨ls,orders,charges,realized,encoded⟩ := convert s width f good
  refine ⟨ls,?_⟩
  rw [replay_stop s width f plan run short halt,orders,charges]
  exact ⟨halt,keys.trans more,realized,encoded,
    allStarts.trans (List.Perm.append_left tail starts)⟩

/-- A local simulation obligation for a fixed table. The auxiliary invariant
may keep the correspondence between runtime occurrences and model cursors.
Only reachable states satisfying it need a successor. A live call requires
fuel, even if there is no new launch. No total start bound is an input. -/
def Simulates : Prop :=
  ∃ inv : Log J → List (Cursor J) → Prop, inv [] [] ∧
    ∀ h xs j, Prefix s width f plan h xs → inv h xs → ask s h = some j →
      h.length < s.fuel ∧ ∃ ys, Batch s width f xs (plan (visible s h)) [j] ys ∧
        inv ((j,(f j).val) :: h) ys

/-- Local steps force a genuine stop by the scenario's fuel. -/
theorem stopped (sim : Simulates s width f plan) :
    ∃ h xs, Prefix s width f plan h xs ∧ h.length ≤ s.fuel ∧ ask s h = none := by
  obtain ⟨inv,init,next⟩ := sim
  have go (n : Nat) (h : Log J) (xs : List (Cursor J)) (run : Prefix s width f plan h xs)
      (hit : inv h xs) (fuel : h.length + n = s.fuel) :
      ∃ k ys, Prefix s width f plan k ys ∧ k.length ≤ s.fuel ∧ ask s k = none := by
    induction n generalizing h xs with
    | zero =>
      cases read : ask s h with
      | none => exact ⟨h,xs,run,by omega,read⟩
      | some j =>
        have lt := (next h xs j run hit read).1
        omega
    | succ n ih =>
      cases read : ask s h with
      | none => exact ⟨h,xs,run,by omega,read⟩
      | some j =>
        obtain ⟨_,ys,batch,keep⟩ := next h xs j run hit read
        exact ih _ ys (.reply run read batch) keep (by rw [List.length_cons]; omega)
  exact go s.fuel [] [] .nil init (Nat.zero_add _)

/-- No billed trailing starts in this projection. Starts with no probes
can be put in any batch at their actual pre-reply boundary. A real capture
with a nonempty final batch instead uses execution with that batch. -/
theorem issued_execution (sim : Simulates s width f plan) :
    Execution s.test s.trace s.req (ask s) f s.fuel width
      (Blocks.Concrete.issued plan (visible s (Audit.calls (ask s) s.fuel f))) := by
  obtain ⟨h,xs,run,short,halt⟩ := stopped s width f plan sim
  rw [replay_stop s width f plan run short halt]
  exact execution s width f plan run short halt .idle

/-- For Soundness Composition. Supply the local simulation on every
stopped comparison table, including rejections. The existing gate proves
the quota. This supplies precisely the history field of Concrete.Paid. -/
theorem gated_histories (b : Quota)
    (all : ∀ g, Simulates (Blocks.Concrete.gated b plan s) width g plan) :
    let t := Blocks.Concrete.gated b plan s
    Histories t.test t.trace t.req (ask t) t.fuel width b.lookups b.components b.programs :=
  Blocks.Concrete.gated_histories b plan s width
    (fun g => issued_execution _ width g plan (all g))

/-! The returning branch. A split of the chronological launch stream at
each reply records where the plan got its charges. This is separate from
the cursor steps. WHIR events stay in the capture but have no such charge.
The Rust checker also needs complete reports, a paired finalization and
earlier reports for other rechecks. Prefix only needs prior issuance. -/

open Blocks.WorkView (Seen)

/-- The order of the chunks is chronological, while Seen is newest first.
There is no assumption here about the permutation of the entire run. -/
inductive Aligned : Seen J → List Matches.Event → Prop where
  | nil : Aligned [] []
  | step {h : Seen J} {p : J × Blocks.WorkView.Visible} {es chunk : List Matches.Event}
      (prev : Aligned h es) (charged : chunk.filterMap Matches.charge = plan h) :
      Aligned (p :: h) (es ++ chunk)

theorem aligned_starts {h : Seen J} {es : List Matches.Event} (ok : Aligned plan h es) :
    (Blocks.Concrete.issued plan h).Perm (es.filterMap Matches.charge) := by
  induction ok with
  | nil => exact .nil
  | step _ charged ih =>
    rw [Blocks.Concrete.issued,List.filterMap_append,charged]
    exact List.perm_append_comm.trans (ih.append_right _)

/-- One returned scope only. Reservation.sole_output uses the post-run
check on the returned inventory. An interrupted owner cannot supply hit.
The input events are the full projected scope, split at the last reply. -/
theorem returned_history {α : Type} {b : Quota} {used : Bool}
    {attempts : List (Reservation.Attempt α)} {r : Reservation.Output α}
    {h : Log J} {xs ys : List (Cursor J)} {es tail : List Matches.Event}
    (scope : Reservation.replay b used attempts = true) (hit : r ∈ Reservation.returned attempts)
    (events : Reservation.observed attempts = es ++ tail)
    (align : Aligned plan (visible s h) es)
    (run : Prefix s width f plan h xs) (short : h.length ≤ s.fuel)
    (halt : ask s h = none) (last : Batch s width f xs (tail.filterMap Matches.charge) [] ys) :
    History s.test s.trace f s.req (ask s) s.fuel width b.lookups b.components b.programs := by
  have paid := (Reservation.sole_output scope hit).2.2.2.2.2.2
  rw [Reservation.launches,events,List.filterMap_append] at paid
  have perm := (aligned_starts plan align).append_right (tail.filterMap Matches.charge)
  apply checked_history _ _ _ _ (execution s width f plan run short halt last)
  exact (check_perm b (List.perm_append_comm.trans perm)).mpr paid

/-! Use the emitted table for the actual candidate, including failed
probes. The cap count belongs to the launch. No publication, matching
winner, successful test or receipt is needed for any of these steps. -/

section Memory
variable {α : Type} {d : Header J}

/-- Discharge the memory case of the per-key binding from the two exact
multiset projections for this key and the launch's cap inventory. -/
theorem Header.memory_bound (slot : d.slot = .memory) (i : Nat)
    (caps : Caps α) (leading : Nat) (count : caps.count = d.components)
    (table : Emission.Table (Emission.inventory caps.bins leading))
    (decoded : table.Decodes (s.trace (d.key i)))
    (action : s.test (d.key i) = NativeMemoryTrials.action (s.trace (d.key i))) :
    d.bound s i := by
  rw [Header.bound,slot]
  exact ⟨action,Emission.geometry caps leading table count decoded⟩

/-- Only earlier probes of this worker must have failed. The newly
issued candidate can fail, pass and lose, or be the last call at a cut. -/
theorem Step.memory_probe {seed : Seed} {a b checks : List Nat} {n : Nat}
    (slot : d.slot = .memory)
    (live : lastPass (okAt s.test f ∘ d.key) (lane (a ++ n :: b).length a.length n) = none)
    (caps : Caps α) (leading : Nat) (count : caps.count = d.components)
    (table : Emission.Table (Emission.inventory caps.bins leading))
    (decoded : table.Decodes (s.trace (d.key (nonce (a ++ n :: b).length a.length n))))
    (action : let j := d.key (nonce (a ++ n :: b).length a.length n)
      s.test j = NativeMemoryTrials.action (s.trace j))
    (physical : let i := nonce (a ++ n :: b).length a.length n
      (s.req (d.key i)).1 = seed ∧ (s.req (d.key i)).2.val = i) :
    Step s f ⟨d,some seed,a ++ n :: b,checks⟩ (d.key (nonce (a ++ n :: b).length a.length n))
      ⟨d,some seed,a ++ (n+1) :: b,checks⟩ :=
  .probe live (Header.memory_bound s slot _ caps leading count table decoded action) physical

/-- A standalone verification uses logical index zero. Its physical
nonce remains unrestricted. It consumes one memory start and one call. -/
theorem Batch.memory_verify {xs : List (Cursor J)}
    (slot : d.slot = .memory) (room : 1 ≤ width)
    (caps : Caps α) (leading : Nat) (count : caps.count = d.components)
    (table : Emission.Table (Emission.inventory caps.bins leading))
    (decoded : table.Decodes (s.trace (d.key 0)))
    (action : s.test (d.key 0) = NativeMemoryTrials.action (s.trace (d.key 0))) :
    Batch s width f xs [.memory caps.count] [d.key 0] (⟨d,none,[1],[]⟩ :: xs) := by
  have charge : d.charge = .memory caps.count := by rw [Header.charge,slot,count]
  rw [← charge]
  exact .verify (by rw [Header.shape,slot]; exact room)
    (Header.memory_bound s slot 0 caps leading count table decoded action)

end Memory

/-- Rechecks reuse the binding proved at the original probe or singleton.
The inverse schedule identifies an issued index of this occurrence.
A repeated verification still makes a new call, even on a failed key. -/
theorem Prefix.recheck {h : Log J} {xs : List (Cursor J)} {c : Cursor J} {i : Nat}
    (run : Prefix s width f plan h xs) (mem : c ∈ xs)
    (seen : NativeWorkSchedule.issued c.counts i = true) :
    c.header.bound s i ∧ Step s f c (c.header.key i) { c with checks := i :: c.checks } := by
  have ok := (prefix_exact s width f plan run).1 c mem
  exact ⟨ok.tested i ((issued_iff _ _).mp seen),.recheck seen⟩

#print axioms advance
#print axioms passes_exact
#print axioms batch_exact
#print axioms prefix_exact
#print axioms replay_stop
#print axioms execution
#print axioms stopped
#print axioms issued_execution
#print axioms gated_histories
#print axioms aligned_starts
#print axioms returned_history
#print axioms Header.memory_bound
#print axioms Step.memory_probe
#print axioms Batch.memory_verify
#print axioms Prefix.recheck
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
end
