import NativeBlakeScan
import NativeWhirCoverage

/-! SYSCOIN. The retained and expanded readers expose the same groups,
ordered by tree but weighted by the pre-sort draw. A repeated leaf
position supplies all 194 fields again. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace RetainedEpilogue.Unified.Delegation
open NC4.Sidecar (Word Words Event Walk stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open Whir (Opening Triple Pending Query successor)
variable {t : Cache} {p : Initial} {s : Begin} {a b : Pending} {es : List Event}
    {o : Gkr.Output} {qs : List Query} {xs : List Opening} {r : Whir.Result}

theorem ordered_keys (ws : Words) :
    (ordered ws).Pairwise fun a b => a.tree < b.tree ∨ (a.tree = b.tree ∧ a.q ≤ b.q) := by
  have h : (ordered ws).Pairwise fun a b => Whir.first a b = true := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [Whir.first,decide_eq_true_eq]; omega
    · intro a b
      simp only [Bool.or_eq_true,Whir.first,decide_eq_true_eq]; omega
  simpa only [Whir.first,decide_eq_true_eq] using h

theorem complete_draws (x : Input) :
    let s := beginRound Blake.hashes o x
    s.gamma.length = 194 ∧ s.weights.size = 164 ∧
    (∀ q ∈ s.queries, q.q < s.weights.size ∧ q.tree < 2^25 ∧
      q.raw < 2^25 ∧ recover q.tree = q.raw) := by
  let s := beginRound Blake.hashes o x
  have size : s.weights.size = 164 := by
    change ((Whir.powers s.delta 166).drop 2).toArray.size = 164
    rw [List.size_toArray,List.length_drop,Whir.power_count]
  refine ⟨Whir.power_count _ _,size,?_⟩
  intro q mem
  obtain ⟨index,_,raw,_,tree,inverse⟩ := query_data Blake.hashes (x.querySeed Blake.hashes o) q mem
  refine ⟨?_,tree,?_,inverse⟩
  · rw [size]; exact index
  · rw [raw]
    exact Nat.mod_lt _ (by decide +kernel)

inductive History (t : Cache) (p : Initial) (s : Begin) :
    List Query → Pending → List Opening → Pending → Prop
  | done (a : Pending) : History t p s [] a [] a
  | step {q : Query} {qs : List Query} {a b : Pending} {x : Triple} {f : List Event}
      {xs : List Opening}
      (read : Walk t (openThree p q.tree (successor qs) a.prev a.paths) f x)
      (tail : History t p s qs (Delegation.step s a q x) xs b) :
      History t p s (q::qs) a (⟨q,a,successor qs,x,f⟩::xs) b

theorem scan_iff :
    Walk t (scan p s qs a) es b ↔
    ∃ xs, History t p s qs a xs b ∧ es = xs.flatMap Opening.events := by
  constructor
  · intro w
    induction qs generalizing a es with
    | nil => rw [scan] at w; cases w; exact ⟨[],.done _,rfl⟩
    | cons q qs ih =>
      rw [scan] at w
      obtain ⟨x,_,_,rfl,first,tail⟩ := splitBind w
      obtain ⟨_,h,rfl⟩ := ih tail
      exact ⟨_,.step first h,rfl⟩
  · rintro ⟨_,h,rfl⟩
    induction h with
    | done => exact .done _
    | step read _ ih => rw [scan]; exact Whir.bind_join read ih

theorem History.order (h : History t p s qs a xs b) :
    xs.map Opening.query = qs ∧ xs.length = qs.length ∧
    (xs.map Opening.width).sum = 194 * qs.length ∧
    ∀ x ∈ xs, Walk t (openThree p x.query.tree x.next x.state.prev x.state.paths) x.events x.proof := by
  induction h with
  | done => exact ⟨rfl,rfl,rfl,by simp⟩
  | @step q qs a b x f xs read _ ih =>
    have wd : x.words.length = 194 := (interleave read).2.2.2.1
    refine ⟨by simp only [List.map_cons,ih.1],by simp only [List.length_cons,ih.2.1],?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,Opening.width,wd,ih.2.2.1,List.length_cons]; omega
    · intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl|mem
      · exact read
      · exact ih.2.2.2 _ mem

theorem opened (w : Walk t (initial p o) es r) :
    ∃ x groups acc, let st := beginRound Blake.hashes o x
      PreambleRead Blake.hashes o x ∧
      History t p st st.queries (startScan st) groups acc ∧
      es = x.words.map Event.explicit ++ groups.flatMap Opening.events ∧
      groups.map Opening.query = st.queries ∧ groups.length = 164 ∧
      (groups.map Opening.width).sum = 31816 ∧
      ((groups.map Opening.query).map Query.q).Perm (List.range 164) ∧
      r = finish st acc ∧
      ∀ enc suffix, run t enc (initial p o) (stream enc es ++ suffix) =
        some ⟨r,es,suffix⟩ := by
  obtain ⟨x,rest,acc,sh,_,ev,all,fin,count,_⟩ := initial_read w
  obtain ⟨gs,hist,eq⟩ := scan_iff.mp all
  obtain ⟨ord,n,width,_⟩ := hist.order
  rw [count] at n width
  refine ⟨x,gs,acc,sh,hist,ev.trans (by rw [eq]),ord,n,width,?_,fin,run_complete w⟩
  rw [ord]
  exact query_positions _

#print axioms ordered_keys
#print axioms complete_draws
#print axioms scan_iff
#print axioms History.order
#print axioms opened
end RetainedEpilogue.Unified.Delegation
