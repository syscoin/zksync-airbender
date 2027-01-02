import NativeWorkReservation

/-!
Check WHIR starts in one CPU program. Each slot retains its own order
and multiplicities while different workers may interleave. The width
stream must record the real bit operand at each reported WHIR start.
The schedule must come from the same generated verifier as the capture.
These are correspondence assumptions. The check does not establish
randomness of draws or soundness of the WHIR protocol.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Widths
open NativeChain

abbrev Key := Matches.Key
abbrev Entry := Key × Nat
abbrev Schedule := Kind → List Nat

/-- In the FF09 table the OOD width belongs to the next committed
oracle. Its check runs before the current round's query check. -/
structure Round where
  folds : Nat
  foldBits : Nat
  queryBits : Nat
  oodBits : Nat

def rounds : List Round → List Nat
  | [] => []
  | r :: rs =>
    let ood := (rs.head?.map Round.oodBits).getD 0
    (if r.foldBits = 0 then [] else List.replicate r.folds r.foldBits) ++
    (if ood = 0 then [] else [ood]) ++ [r.queryBits] ++ rounds rs

def widths (batch : Nat) (rs : List Round) := batch :: rounds rs

def plan (expected : Schedule) (s : Key) := (expected s.1).map (Prod.mk s)

def forSlot (s : Key) (es : List Entry) := es.filter fun e => e.1 == s

/-- The first test excludes extra slots even when the required list is
empty. Equality of lists checks repeated widths at their actual indices. -/
def widthsOK (expected : Schedule) (keys : Slots) (es : List Entry) : Bool :=
  es.all (fun e => keys.contains e.1) &&
    keys.all (fun s => decide (forSlot s es = plan expected s))

variable {expected : Schedule} {keys : Slots} {es : List Entry} {s : Key}

theorem widths_spec (expected : Schedule) (keys : Slots) (es : List Entry) :
    widthsOK expected keys es = true ↔
      (∀ e ∈ es, e.1 ∈ keys) ∧ (∀ s ∈ keys, forSlot s es = plan expected s) := by
  simp only [widthsOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq]

theorem position (ok : widthsOK expected keys es = true) (need : s ∈ keys) (i : Nat) :
    ((forSlot s es).map Prod.snd)[i]? = (expected s.1)[i]? := by
  rw [((widths_spec _ _ _).mp ok).2 s need,plan,List.map_map]
  change ((expected s.1).map id)[i]? = _
  rw [List.map_id]

theorem multiplicity (ok : widthsOK expected keys es = true) (need : s ∈ keys) (w : Nat) :
    es.count (s,w) = (expected s.1).count w := by
  have h : (forSlot s es).count (s,w) = es.count (s,w) :=
    List.count_filter (p := fun e : Entry => e.1 == s) (by simp)
  rw [← h,((widths_spec _ _ _).mp ok).2 s need,plan]
  generalize expected s.1 = ws
  induction ws with
  | nil => rfl
  | cons x xs ih => simp [List.count_cons,ih]

/-- Grouping by distinct lookup keys loses no starts. The grouped list
is used for totals only. Per-slot order follows separately from position. -/
theorem grouped (ok : widthsOK expected keys es = true) (distinct : keys.Nodup) :
    es.Perm (keys.flatMap (plan expected)) := by
  induction keys generalizing es with
  | nil =>
    cases es
    · exact .nil
    · simp [widthsOK] at ok
  | cons s keys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨covered,ordered⟩ := (widths_spec _ _ _).mp ok
    have part := (List.filter_append_perm (fun e : Entry => e.1 == s) es).symm
    have first := ordered s List.mem_cons_self
    unfold forSlot at first
    rw [first] at part
    rw [List.flatMap_cons]
    refine part.trans (List.Perm.append_left _ (ih ?_ rest))
    apply (widths_spec _ _ _).mpr
    constructor
    · intro e he
      obtain ⟨mem,no⟩ := List.mem_filter.mp he
      exact (List.mem_cons.mp (covered e mem)).resolve_left (by simpa using no)
    · intro t ht
      have ne : t ≠ s := by rintro rfl; contradiction
      rw [← ordered t (List.mem_cons_of_mem s ht),forSlot,forSlot,List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases h : e.1 = t <;> simp [h,ne]

theorem total (ok : widthsOK expected keys es = true) (distinct : keys.Nodup) :
    es.length = (keys.map fun k => (expected k.1).length).sum := by
  simpa [plan,List.length_flatMap] using (grouped ok distinct).length_eq

def whir : Matches.Event → Option Key
  | .whir k => some k
  | _ => none

variable {α : Type} {r : Matches.Capture α}

/-- Tie the auxiliary width stream to exactly the same starts as
the memory, lookup and winner checks, in chronological order. -/
def captureOK (expected : Schedule) (r : Matches.Capture α) (es : List Entry) : Bool :=
  Matches.stageOK r && decide (es.map Prod.fst = r.events.filterMap whir) &&
    widthsOK expected (Matches.results r) es

theorem consumed_before {seen : Slots} {left : List Matches.Winner}
    {pre post : List Matches.Event}
    (ok : Matches.consume seen left (pre ++ .whir s :: post) = true) :
    s ∈ seen ∨ ∃ n, Matches.Event.lookup s n ∈ pre := by
  induction pre generalizing seen left with
  | nil => exact .inl (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1)
  | cons e pre ih =>
    cases e with
    | memory => contradiction
    | whir k =>
      rcases ih (Bool.and_eq_true_iff.mp ok).2 with mem | ⟨n,h⟩
      · exact .inl mem
      · exact .inr ⟨n,List.mem_cons_of_mem _ h⟩
    | lookup k n =>
      rcases ih (Bool.and_eq_true_iff.mp ok).2 with mem | ⟨m,h⟩
      · rcases List.mem_cons.mp mem with eq | old
        · exact .inr ⟨n,by rw [eq]; exact List.mem_cons_self⟩
        · exact .inl old
      · exact .inr ⟨m,List.mem_cons_of_mem _ h⟩

theorem after_lookup (ok : captureOK expected r es = true)
    {pre post : List Matches.Event} (split : r.events = pre ++ .whir s :: post) :
    ∃ n, Matches.Event.lookup s n ∈ pre := by
  have stage := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rw [Matches.stageOK,split] at stage
  cases pre with
  | nil => contradiction
  | cons e pre =>
    cases e with
    | memory n u =>
      have h := consumed_before (s := s) (pre := pre) (post := post)
        (seen := []) (left := r.lookups) (Bool.and_eq_true_iff.mp stage).2
      obtain ⟨m,hit⟩ := h.resolve_left (by simp)
      exact ⟨m,List.mem_cons_of_mem _ hit⟩
    | _ => contradiction

theorem program {l : Layer} (ok : captureOK expected r es = true)
    (jobs : dispatchOK r.dispatch (Matches.results r) l = true) :
    es.Perm ((indices l.bins).flatMap (plan expected)) ∧
      (r.events.filterMap whir).length =
        ((indices l.bins).map fun k => (expected k.1).length).sum ∧
      ∀ s ∈ indices l.bins, forSlot s es = plan expected s := by
  obtain ⟨both,checked⟩ := Bool.and_eq_true_iff.mp ok
  have aligned := of_decide_eq_true (Bool.and_eq_true_iff.mp both).2
  obtain ⟨_,distinct,_,same⟩ := (dispatch_spec _ _ _).mp jobs
  have p := (grouped checked distinct).trans (same.flatMap_right (plan expected))
  refine ⟨p,?_,fun s hs => ((widths_spec _ _ _).mp checked).2 s (same.mem_iff.mpr hs)⟩
  rw [← aligned,List.length_map,p.length_eq,List.length_flatMap]
  simp [plan]

/-- Generated from the same schedules as the Rust width arrays. -/
def ff09 : Schedule
  | .add_sub_lui_auipc_mop => widths 11 [⟨1,7,21,0⟩,⟨5,19,18,11⟩,⟨5,19,17,10⟩,⟨5,19,17,8⟩,⟨4,19,17,7⟩,⟨3,19,17,5⟩]
  | .bigint_with_extended_control => widths 10 [⟨0,0,20,0⟩,⟨6,17,18,9⟩,⟨5,17,17,8⟩,⟨5,17,17,6⟩,⟨5,17,17,5⟩]
  | .blake2_g_function => widths 10 [⟨0,0,20,0⟩,⟨6,17,18,9⟩,⟨5,17,17,8⟩,⟨5,17,17,6⟩,⟨5,17,17,5⟩]
  | .blake2_with_extended_control => widths 10 [⟨0,0,19,0⟩,⟨4,17,17,9⟩,⟨4,15,18,7⟩,⟨4,15,17,6⟩,⟨4,14,17,4⟩,⟨4,13,18,3⟩]
  | .inits_and_teardowns => widths 11 [⟨1,7,21,0⟩,⟨5,19,18,11⟩,⟨5,19,17,10⟩,⟨5,19,17,8⟩,⟨4,19,17,7⟩,⟨3,19,17,5⟩]
  | .jump_branch_slt => widths 11 [⟨1,7,21,0⟩,⟨5,19,18,11⟩,⟨5,19,17,10⟩,⟨5,19,17,8⟩,⟨4,19,17,7⟩,⟨3,19,17,5⟩]
  | .keccak_chi5 => widths 10 [⟨0,0,20,0⟩,⟨6,17,18,9⟩,⟨5,17,17,8⟩,⟨5,17,17,6⟩,⟨5,17,17,5⟩]
  | .keccak_column_parity => widths 10 [⟨0,0,20,0⟩,⟨6,17,18,9⟩,⟨5,17,17,8⟩,⟨5,17,17,6⟩,⟨5,17,17,5⟩]
  | .keccak_special5 => widths 10 [⟨0,0,20,0⟩,⟨6,17,18,9⟩,⟨5,17,17,8⟩,⟨5,17,17,6⟩,⟨5,17,17,5⟩]
  | .keccak_theta_rho => widths 10 [⟨0,0,20,0⟩,⟨6,17,18,9⟩,⟨5,17,17,8⟩,⟨5,17,17,6⟩,⟨5,17,17,5⟩]
  | .mem_subword_only => widths 11 [⟨1,7,21,0⟩,⟨5,19,18,11⟩,⟨5,19,17,10⟩,⟨5,19,17,8⟩,⟨4,19,17,7⟩,⟨3,19,17,5⟩]
  | .mem_word_only => widths 11 [⟨1,7,21,0⟩,⟨5,19,18,11⟩,⟨5,19,17,10⟩,⟨5,19,17,8⟩,⟨4,19,17,7⟩,⟨3,19,17,5⟩]
  | .sha256_group4 => widths 2 [⟨1,0,18,0⟩,⟨4,17,15,8⟩,⟨4,16,15,5⟩,⟨4,14,15,2⟩,⟨4,13,15,0⟩]
  | .shift_binop => widths 11 [⟨1,7,21,0⟩,⟨5,19,18,11⟩,⟨5,19,17,10⟩,⟨5,19,17,8⟩,⟨4,19,17,7⟩,⟨3,19,17,5⟩]
  | .unified_reduced_machine => widths 10 [⟨1,6,19,0⟩,⟨4,18,18,10⟩,⟨4,18,17,9⟩,⟨4,17,17,7⟩,⟨4,16,18,6⟩,⟨4,15,17,4⟩]
  | .unsigned_mul_div => widths 9 [⟨1,5,20,0⟩,⟨5,17,18,9⟩,⟨5,18,17,8⟩,⟨5,18,17,7⟩,⟨4,18,17,5⟩]

/-- The two terminal proof slots consume this many WHIR starts even if
their searches interleave or some passes coincide. -/
theorem terminal :
    (ff09 .unified_reduced_machine).length = 33 ∧
    (ff09 .blake2_with_extended_control).length = 32 ∧
    (ff09 .sha256_group4).length = 25 := by
  decide +kernel

theorem ff09_total {l : Layer} (ok : captureOK ff09 r es = true)
    (jobs : dispatchOK r.dispatch (Matches.results r) l = true) :
    let ks := indices l.bins
    (r.events.filterMap whir).length = (ks.map fun k => (ff09 k.1).length).sum ∧
      (r.events.filterMap whir).length ≤ ks.length * 35 := by
  have count := (program ok jobs).2.1
  refine ⟨count, ?_⟩
  rw [count]
  generalize indices l.bins = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have cap : (ff09 k.1).length ≤ 35 := by cases k.1 <;> decide +kernel
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Traverse the layers outermost first, reversing program order only.
Starts within each program stay in the original chronological order. -/
theorem ff09_chain {rs : List (Matches.Capture α)} {logs : List (List Entry)} {ls : List Layer}
    (logged : List.Forall₂ (fun r es => captureOK ff09 r es = true) rs logs)
    (jobs : chainOK (rs.map Matches.Capture.dispatch) (rs.map Matches.results) ls = true) :
    ((rs.reverse.flatMap Matches.Capture.events).filterMap whir).length ≤
      (components ls).length * 35 := by
  induction logged generalizing ls with
  | nil => simp
  | cons ok _ ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp jobs
      have here := (ff09_total ok one).2
      rw [index_count] at here
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.filterMap_append,
        List.length_append,components,List.flatMap_cons,List.length_append,Nat.add_mul,Nat.add_comm]
      exact Nat.add_le_add here (ih more)

/-- A counted return bounds the complete reservation history. Pair the
per-program width logs by occurrence, including repeated program images. -/
theorem ff09_scope {used : Bool} {xs : List (Reservation.Attempt α)}
    {out : Reservation.Output α} {logs : List (List Entry)}
    (ok : Reservation.replay ⟨54,54,5⟩ used xs = true)
    (hit : out ∈ Reservation.returned xs)
    (logged : List.Forall₂ (fun r es => captureOK ff09 r es = true) out.runs.reverse logs.reverse) :
    ((Reservation.observed xs).filterMap whir).length ≤ 1890 := by
  obtain ⟨_,_,_,_,events,matched,paid⟩ := Reservation.sole_output ok hit
  obtain ⟨jobs,_,same⟩ := (run_spec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp matched).2
  have cap : out.final.2 ≤ 54 := ((Reservation.quota ok hit _).mp paid).2.1
  rw [same] at cap
  rw [← List.map_reverse,← List.map_reverse] at jobs
  have bound := ff09_chain logged jobs
  rw [List.reverse_reverse] at bound
  rw [events]
  exact bound.trans (Nat.mul_le_mul_right 35 cap)

/-- The FF09 20/2x row has both a zero base fold width and a zero
last OOD width. Neither is represented by an extra start. -/
theorem sha256_group4 :
    widths 2 [⟨1,0,18,0⟩,⟨4,17,15,8⟩,⟨4,16,15,5⟩,⟨4,14,15,2⟩,⟨4,13,15,0⟩] =
      [2,8,18,17,17,17,17,5,15,16,16,16,16,2,15,14,14,14,14,15,13,13,13,13,15] := by
  decide +kernel

theorem interleaved :
    let a : Key := (.unified_reduced_machine,0)
    let b : Key := (.unified_reduced_machine,1)
    let check := widthsOK (fun _ => [6,6,10]) [a,b]
    let first : List Entry := [(a,6),(b,6),(b,6),(a,6),(b,10)]
    check (first ++ [(a,10)]) = true ∧
    check first = false ∧
    check (first ++ [(a,10),(a,10)]) = false ∧
    check (first ++ [(a,11)]) = false ∧
    check (first ++ [(b,10)]) = false ∧
    check [(a,6),(b,6),(b,6),(a,10),(b,10),(a,6)] = false ∧
    check (first ++ [(a,10),((.unified_reduced_machine,2),6)]) = false := by
  decide +kernel

#print axioms widths_spec
#print axioms position
#print axioms multiplicity
#print axioms grouped
#print axioms total
#print axioms consumed_before
#print axioms after_lookup
#print axioms program
#print axioms terminal
#print axioms ff09_total
#print axioms ff09_chain
#print axioms ff09_scope
#print axioms sha256_group4
#print axioms interleaved

end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Widths
