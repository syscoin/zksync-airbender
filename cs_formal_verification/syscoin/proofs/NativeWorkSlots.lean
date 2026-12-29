import NativeWorkDispatch

/-!
Check per-program component slots in the counted CPU model. A key is
a circuit family and a zero-based sequence index within that family.
Check duplicate occurrences before comparing key sets. Indices may be
reused in another program, including another execution of the same image.

The inputs must capture the actual queue, responses and decoded layers
in the same program order. The checks below establish key coverage.
Binding each response's proof bytes and the source of these lists to
the implementation remains external.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU
open NativeChain

deriving instance DecidableEq for Ledger.Kind

abbrev Slots := List (Kind × Nat)

/-- Compare both key sets without silently dropping repeated keys. -/
def slotsOK (expected jobs : Slots) : Bool :=
  decide (expected.Nodup ∧ jobs.Nodup) &&
    expected.all jobs.contains && jobs.all expected.contains

theorem slots_spec (expected jobs : Slots) :
    slotsOK expected jobs = true ↔ expected.Nodup ∧ expected.Perm jobs := by
  simp only [slotsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨h,k⟩,f⟩,g⟩
    refine ⟨h,List.perm_of_nodup_nodup_toFinset_eq h k ?_⟩
    ext x
    simp only [List.mem_toFinset]
    exact ⟨f x,g x⟩
  · rintro ⟨h,p⟩
    exact ⟨⟨⟨h,h.perm p⟩,fun _ => p.mem_iff.mp⟩,fun _ => p.mem_iff.mpr⟩

variable {α : Type}

/-- Compare the joined responses separately to both request sources
taken together, the cap sequences and the decoded component bins. -/
def dispatchOK (d : Dispatch α) (results : Slots) (l : Layer) : Bool :=
  slotsOK results (d.cached ++ d.replay) &&
    slotsOK results (indices d.caps.bins) && slotsOK results (indices l.bins)

theorem dispatch_spec (d : Dispatch α) (results : Slots) (l : Layer) :
    dispatchOK d results l = true ↔
      (d.cached ++ d.replay).Perm results ∧ results.Nodup ∧
      results.Perm (indices d.caps.bins) ∧ results.Perm (indices l.bins) := by
  simp only [dispatchOK,Bool.and_eq_true,slots_spec]
  constructor
  · rintro ⟨⟨⟨h,p⟩,_,q⟩,_,r⟩
    exact ⟨p.symm,h,q,r⟩
  · rintro ⟨p,h,q,r⟩
    exact ⟨⟨⟨h,p.symm⟩,h,q⟩,h,r⟩

theorem dispatch_linked (d : Dispatch α) (l : Layer) :
    d.Linked l ↔ ∃ results, dispatchOK d results l = true := by
  simp only [Dispatch.Linked,dispatch_spec]

/-- A required key has one request across the cache and replay paths,
one completed result and one committed component sequence. -/
theorem exactly_once {d : Dispatch α} {results : Slots} {l : Layer}
    (ok : dispatchOK d results l = true) {key : Kind × Nat} (need : key ∈ indices l.bins) :
    (d.cached ++ d.replay).count key = 1 ∧ results.count key = 1 ∧
      (indices d.caps.bins).count key = 1 := by
  obtain ⟨p,h,q,r⟩ := (dispatch_spec _ _ _).mp ok
  have one := List.nodup_iff_count_eq_one.mp h key (r.mem_iff.mpr need)
  exact ⟨(p.count_eq key).trans one,one,(q.count_eq key).symm.trans one⟩

/-- Match by occurrence, rejecting any missing or additional programs. -/
def chainOK : List (Dispatch α) → List Slots → List Layer → Bool
  | [], [], [] => true
  | d :: ds, xs :: results, l :: ls => dispatchOK d xs l && chainOK ds results ls
  | _, _, _ => false

theorem chain_coverage {ds : List (Dispatch α)} {results : List Slots} {ls : List Layer}
    (ok : chainOK ds results ls = true) :
    List.Forall₂ Dispatch.Linked ds ls ∧ results.length = ls.length ∧
      results.flatten.length = (components ls).length := by
  induction ds generalizing results ls with
  | nil =>
    cases results <;> cases ls <;> try contradiction
    exact ⟨.nil,rfl,rfl⟩
  | cons d ds ih =>
    cases results <;> cases ls <;> try contradiction
    rename_i xs results l ls
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨links,programs,slots⟩ := ih rest
    have count := ((dispatch_spec d xs l).mp first).2.2.2.length_eq.trans (index_count l.bins)
    refine ⟨.cons ((dispatch_linked d l).mpr ⟨xs,first⟩) links,congrArg Nat.succ programs,?_⟩
    change (xs ++ results.flatten).length = (expand l.bins ++ components ls).length
    rw [List.length_append,List.length_append,count,slots]

theorem chain_spec (ds : List (Dispatch α)) (ls : List Layer) :
    List.Forall₂ Dispatch.Linked ds ls ↔ ∃ results, chainOK ds results ls = true := by
  constructor
  · intro linked
    induction linked with
    | nil => exact ⟨[],rfl⟩
    | cons h _ ih =>
      obtain ⟨xs,first⟩ := (dispatch_linked _ _).mp h
      obtain ⟨results,rest⟩ := ih
      exact ⟨xs :: results,by rw [chainOK,first,rest]; rfl⟩
  · rintro ⟨_,ok⟩
    exact (chain_coverage ok).1

abbrev Totals := Nat × Nat

def incoming (t : Totals) : Option Totals := if t.1 = 0 then none else some t

/-- Process the oldest launch first by evaluating the tail. Only the
first launch lacks an inherited pair, even for a zero-component layer. -/
def readTotals : List Slots → List (Option Totals) → Option Totals
  | [], [] => some (0,0)
  | xs :: results, p :: ps =>
    match readTotals results ps with
    | none => none
    | some t => if p = incoming t then some (t.1 + 1,t.2 + xs.length) else none
  | _, _ => none

def totals (ls : List Layer) : Totals := (ls.length,(components ls).length)

def inherited : List Layer → List (Option Totals)
  | [] => []
  | _ :: ls => incoming (totals ls) :: inherited ls

/-- Every inherited pair is determined by the earlier layer bins, even
if two adjacent layers use the same program and the same component keys. -/
theorem totals_spec {ds : List (Dispatch α)} {results : List Slots} {ls : List Layer}
    (ok : chainOK ds results ls = true) (ps : List (Option Totals)) :
    readTotals results ps = if ps = inherited ls then some (totals ls) else none := by
  induction ds generalizing results ls ps with
  | nil =>
    cases results <;> cases ls <;> try contradiction
    cases ps <;> rfl
  | cons d ds ih =>
    cases results <;> cases ls <;> try contradiction
    rename_i xs results l ls
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have count := ((dispatch_spec d xs l).mp first).2.2.2.length_eq.trans (index_count l.bins)
    have step : totals (l :: ls) = ((totals ls).1 + 1,(totals ls).2 + xs.length) := by
      simp [totals,components,count,Nat.add_comm]
    cases ps with
    | nil => simp [readTotals,inherited]
    | cons p ps =>
      rw [readTotals,ih rest]
      by_cases h : ps = inherited ls <;> simp [h,inherited,step]

/-- The dispatch, response and inherited-pair lists arrive in CPU order
starting at App. The accepted layer list starts at the outermost proof. -/
def runOK (ds : List (Dispatch α)) (results : List Slots) (ps : List (Option Totals))
    (ls : List Layer) (final : Totals) : Bool :=
  chainOK ds.reverse results.reverse ls &&
    decide (readTotals results.reverse ps.reverse = some final)

theorem run_spec (ds : List (Dispatch α)) (results : List Slots) (ps : List (Option Totals))
    (ls : List Layer) (final : Totals) :
    runOK ds results ps ls final = true ↔
      chainOK ds.reverse results.reverse ls = true ∧
      ps = (inherited ls).reverse ∧ final = totals ls := by
  rw [runOK,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun ok => ?_
  rw [totals_spec ok]
  constructor
  · split
    · rename_i h
      intro same
      exact ⟨by rw [← h,List.reverse_reverse],(Option.some.inj same).symm⟩
    · intro h; contradiction
  · rintro ⟨rfl,rfl⟩
    rw [List.reverse_reverse,ite_eq_left rfl]

theorem accepted_run {c : Checks} {s : Stage} {ls : List Layer} {out : Receipt}
    {seen : List Image} {n : Nat} {ds : List (Dispatch α)} {results : List Slots}
    {ps : List (Option Totals)} {final : Totals}
    (a : Accepted c s ls out seen) (decoded : NC1.decode out.wire = some (s.state,n))
    (ok : runOK ds results ps ls final = true) :
    List.Forall₂ Dispatch.Linked ds.reverse ls ∧ ps = (inherited ls).reverse ∧
      final = (stageCount s,n) ∧ results.length = stageCount s ∧ results.flatten.length = n := by
  rw [a.decoded,Option.some.injEq,Prod.mk.injEq] at decoded
  obtain ⟨passed,reads,last⟩ := (run_spec _ _ _ _ _).mp ok
  obtain ⟨links,len,num⟩ := chain_coverage passed
  rw [List.length_reverse] at len
  refine ⟨links,reads,by rw [last,totals,stages a,decoded.2],len.trans (stages a),?_⟩
  simpa only [List.length_flatten,List.map_reverse,List.sum_reverse] using num.trans decoded.2

/-- With a complete dispatch capture, a 54-component five-program
receipt has exactly 54 joined component jobs and no quota for retries. -/
theorem fixture_slots {c : Checks} {ls : List Layer} {out : Receipt} {seen : List Image}
    {ds : List (Dispatch α)} {results : List Slots} {ps : List (Option Totals)}
    {actual other : List Start} (a : Accepted c (.loop 1) ls out seen)
    (decoded : NC1.decode out.wire = some ((Stage.loop 1).state,54))
    (ok : runOK ds results ps ls (5,54) = true)
    (partitioned : actual.Perm (pipeline ds.reverse ++ other)) :
    results.length = 5 ∧ results.flatten.length = 54 ∧
      (check ⟨54,54,5⟩ actual = true ↔ other = []) := by
  obtain ⟨links,_,_,len,num⟩ := accepted_run a decoded ok
  exact ⟨len,num,fixture_exact a decoded links partitioned⟩

theorem slot_examples :
    let a : Kind × Nat := (.unified_reduced_machine,0)
    let b : Kind × Nat := (.unified_reduced_machine,1)
    let c : Kind × Nat := (.inits_and_teardowns,0)
    slotsOK [a,b,c] [c,b,a] = true ∧ slotsOK [a,b] [a,a] = false ∧
    slotsOK [a,a] [a,a] = false ∧ slotsOK [a,b] [a,c] = false ∧
    readTotals [[a],[b,c],[a]] [some (2,3),some (1,1),none] = some (3,4) ∧
    readTotals [[a],[b,c],[a]] [some (2,3),some (1,2),none] = none ∧
    readTotals [[a]] [some (0,0)] = none := by decide +kernel

#print axioms slots_spec
#print axioms dispatch_spec
#print axioms dispatch_linked
#print axioms exactly_once
#print axioms chain_coverage
#print axioms chain_spec
#print axioms totals_spec
#print axioms run_spec
#print axioms accepted_run
#print axioms fixture_slots
#print axioms slot_examples
end Ledger.NativeAdaptiveOracle.WorkStops.CPU
