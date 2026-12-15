import NC4Coeff

/-!
SYSCOIN. Ordered replay of coefficient words for the concrete BabyBear tower.
The request, commitment and state advance callbacks are shared, deterministic
and may inspect the complete preceding state. No future blocks are passed to
the plan. Each theorem concerns the coefficient projection of that state machine.
-/
set_option autoImplicit false
namespace NC4.Raw
open Sidecar Replay Syscoin.BabyBear6.E39610A6
open scoped Classical
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

variable {S R : Type} {m : Machine L S} {s : S} {t : Setup.Cache}
variable {ev : List Event} {r : R}

def execute (m : Machine L S) : Nat → S → (Trace L S → Plan R) → Plan R
  | 0, _, finish => finish []
  | n+1, s, finish =>
    oneBlock (m.request s) fun b =>
      let pair := m.tick s b
      execute m n pair.2 fun later => finish ((b,pair)::later)

def record (m : Machine L S) (s : S) : List (Block L) → List Event
  | [] => []
  | b::bs => steps (m.request s) b ++ record m (m.tick s b).2 bs

def full (bs : List (Block L)) : Words := bs.flatMap fun b => packets b.full

theorem trace_walk {bs : List (Block L)} {finish : Trace L S → Plan R}
    (ok : valid m s bs) (after : Walk t (finish (trace m s bs)) ev r) :
    Walk t (execute m bs.length s finish) (record m s bs ++ ev) r := by
  induction bs generalizing s finish with
  | nil => exact after
  | cons b bs ih =>
    obtain ⟨first,later⟩ := ok
    rw [List.length_cons,execute,record,List.append_assoc]
    exact one_then first (ih (finish := fun path => finish ((b,m.tick s b)::path)) later after)

theorem trace_cases {n : Nat} {finish : Trace L S → Plan R}
    (walk : Walk t (execute m n s finish) ev r) :
    ∃ bs tail, bs.length = n ∧ valid m s bs ∧ ev = record m s bs ++ tail ∧
      Walk t (finish (trace m s bs)) tail r := by
  induction n generalizing s ev finish with
  | zero => exact ⟨[],ev,rfl,trivial,rfl,walk⟩
  | succ n ih =>
    rw [execute] at walk
    obtain ⟨b,rest,first,eq,left⟩ := one_cases walk
    obtain ⟨bs,tail,count,ok,reversed,last⟩ := ih left
    refine ⟨b::bs,tail,by rw [List.length_cons,count],⟨first,ok⟩,?_,last⟩
    rw [record,List.append_assoc,← reversed,eq]

theorem trace_words {bs : List (Block L)} (ok : valid m s bs) :
    ∃ wire, encode m s bs = some wire ∧
      (record m s bs).flatMap Event.all = full bs ∧
      (record m s bs).flatMap Event.kept = packets wire := by
  induction bs generalizing s with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨first,later⟩ := ok
    obtain ⟨chunk,e,all,kept⟩ := one_words first
    obtain ⟨tail,en,whole,wire⟩ := ih later
    refine ⟨chunk ++ tail,?_,?_,?_⟩
    · simp [encode,e,en]
    · rw [record,List.flatMap_append,all,whole]
      unfold full
      rw [List.flatMap_cons]
    · rw [record,List.flatMap_append,kept,wire]
      exact List.flatMap_append.symm

def result (m : Machine L S) (s : S) (bs : List (Block L)) : Receipt (Trace L S) :=
  ⟨trace m s bs,record m s bs,[]⟩

def program (m : Machine L S) (s : S) (n : Nat) :=
  execute m n s Plan.done

/-- Connect coefficient-level replay to actual 32-bit word replay and exact
    suffix preservation. There are no intervening non-coefficient reads in
    this projection. Full replay compares every omitted word in order. -/
theorem words_ordered {bs : List (Block L)} (ok : valid m s bs) (t : Setup.Cache) :
    ∃ wire, encode m s bs = some wire ∧
      (∀ rest, decode m s bs.length (wire ++ rest) = some (trace m s bs,rest)) ∧
      ∀ suffix : Words,
        run t true (program m s bs.length) (full bs ++ suffix) =
          some ⟨trace m s bs,record m s bs,suffix⟩ ∧
        run t false (program m s bs.length) (packets wire ++ suffix) =
          some ⟨trace m s bs,record m s bs,suffix⟩ := by
  obtain ⟨wire,e,all,cut⟩ := trace_words ok
  obtain ⟨other,h,read⟩ := ordered ok
  have same := Option.some.inj (h.symm.trans e)
  subst other
  refine ⟨wire,e,read,?_⟩
  intro suffix
  have visit : Walk t (program m s bs.length) (record m s bs) (trace m s bs) := by
    have w := trace_walk (t := t) (finish := Plan.done) ok (Walk.done (trace m s bs))
    rw [List.append_nil] at w
    exact w
  rw [←all,←cut]
  exact ⟨run_complete visit true suffix,run_complete visit false suffix⟩


theorem projections {bs : List (Block L)} {wire : List L} (e : encode m s bs = some wire) :
    (result m s bs).full = full bs ∧ (result m s bs).retained = packets wire := by
  obtain ⟨wire',out,all,kept⟩ := trace_words (encode_valid e)
  have same := Option.some.inj (out.symm.trans e)
  subst wire'
  exact ⟨all,kept⟩

/-- Characterize every successful coefficient replay in either mode. Word
    exhaustion and the expanded-size limit refer to the full projection. -/
theorem accepted_iff (t : Setup.Cache) (enc : Bool) (m : Machine L S) (s : S) (n : Nat)
    (input : Words) (answer : Receipt (Trace L S)) :
    replay t enc (program m s n) input = some answer ↔
      ∃ bs wire, bs.length = n ∧ encode m s bs = some wire ∧
        (full bs).length ≤ maxWords ∧ input = (if enc then full bs else packets wire) ∧
        answer = result m s bs := by
  rw [accepted]
  constructor
  · cases answer with
    | mk states es rem =>
      rintro ⟨w,src,empty,lim⟩
      obtain ⟨bs,tail,count,ok,events,last⟩ := trace_cases w
      cases last
      rw [List.append_nil] at events
      change rem = [] at empty
      subst rem
      change es = record m s bs at events
      subst es
      obtain ⟨wire,out,_⟩ := ordered ok
      obtain ⟨raw,cut⟩ := projections out
      refine ⟨bs,wire,count,out,?_,?_,rfl⟩
      · rw [← raw]
        exact lim
      · rw [← raw,← cut]
        exact src
  · rintro ⟨bs,wire,rfl,out,lim,rfl,rfl⟩
    obtain ⟨raw,cut⟩ := projections out
    have w := trace_walk (t := t) (finish := Plan.done) (encode_valid out)
      (Walk.done (trace m s bs))
    rw [List.append_nil] at w
    refine ⟨w,?_,rfl,?_⟩
    · rw [Receipt.source,raw,cut]
    · rwa [raw]

theorem word_replay (t : Setup.Cache) {bs : List (Block L)} (ok : valid m s bs)
    (size : (full bs).length ≤ maxWords) :
    ∃ wire, encode m s bs = some wire ∧
      replay t true (program m s bs.length) (full bs) = some (result m s bs) ∧
      replay t false (program m s bs.length) (packets wire) = some (result m s bs) := by
  obtain ⟨wire,e,_⟩ := ordered ok
  exact ⟨wire,e,(accepted_iff ..).mpr ⟨bs,wire,rfl,e,size,rfl,rfl⟩,
    (accepted_iff ..).mpr ⟨bs,wire,rfl,e,size,rfl,rfl⟩⟩

#print axioms trace_walk
#print axioms trace_cases
#print axioms trace_words
#print axioms words_ordered
#print axioms projections
#print axioms accepted_iff
#print axioms word_replay
end
end NC4.Raw
