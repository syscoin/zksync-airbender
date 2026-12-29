import NativeWorkIntegrationChecks

/-!
Check a chronological stream once, before projecting to the newest-first
caller history. One record carries every launch since the preceding
reply. The checks compare to the plan before the reply. The caller still
supplies faithful entries, including discarded and repeated reads, the
source bindings and a complete reservation scope.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.Chronology
open WorkStops.CPU WorkView

deriving instance DecidableEq for WorkView.Read

variable {J K α : Type}

structure Record (J : Type) where
  read : HashRead.Entry J
  starts : List Matches.Event

def seen (rs : List (Record J)) := HashRead.history (rs.map Record.read)

def events (rs : List (Record J)) := rs.flatMap Record.starts

variable [DecidableEq J] (s : Scenario J K) (plan : Plan J)

/-- A reply cannot authorize its own starts. WHIR stays in the
chronological stream even though its charge belongs to a separate sum. -/
def scan : Seen J → List (Record J) → Bool
  | h,[] => (s.next h).isNone
  | h,r :: rs => decide (s.next h = some (r.read.key,r.read.reading.depth)) &&
      decide (r.starts.filterMap Matches.charge = plan h) &&
      scan (r.read.pair :: h) rs

theorem step {h : Seen J} {r : Record J} {rs : List (Record J)} :
    scan s plan h (r :: rs) = true ↔
      (s.next h = some (r.read.key,r.read.reading.depth) ∧
       r.starts.filterMap Matches.charge = plan h) ∧ scan s plan (r.read.pair :: h) rs = true := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq]

theorem ordered {rs : List (Record J)} (ok : scan s plan [] rs = true) :
    HashRead.Ordered s (rs.map Record.read) := by
  have go (xs : List (Record J)) (h : Seen J) (yes : scan s plan h xs = true)
      (pre : List (HashRead.Entry J)) (e : HashRead.Entry J) (post : List (HashRead.Entry J))
      (eq : xs.map Record.read = pre ++ e :: post) :
      s.next (HashRead.history pre ++ h) = some (e.key,e.reading.depth) := by
    induction xs generalizing pre h with
    | nil => simp at eq
    | cons r xs ih =>
      obtain ⟨⟨call,_⟩,rest⟩ := (step s plan).mp yes
      cases pre with
      | nil =>
        have pair := (List.cons.inj eq).1
        subst e
        exact call
      | cons a pre =>
        obtain ⟨eq,tail⟩ := List.cons.inj eq
        subst a
        simpa only [HashRead.history,List.map_cons,List.reverse_cons,List.append_assoc,
          List.singleton_append] using ih _ rest _ tail
  intro pre e post eq
  simpa only [List.append_nil] using go _ _ ok pre e post eq

theorem aligned {rs : List (Record J)} (ok : scan s plan [] rs = true) :
    Bridge.Aligned plan (seen rs) (events rs) ∧ s.next (seen rs) = none := by
  have go (xs : List (Record J)) (h : Seen J) (es : List Matches.Event)
      (prev : Bridge.Aligned plan h es) (yes : scan s plan h xs = true) :
      Bridge.Aligned plan (seen xs ++ h) (es ++ events xs) ∧ s.next (seen xs ++ h) = none := by
    induction xs generalizing h es with
    | nil =>
      simp only [scan,Option.isNone_iff_eq_none] at yes
      simpa only [seen,events,HashRead.history,List.map_nil,List.reverse_nil,List.flatMap_nil,
        List.nil_append,List.append_nil] using And.intro prev yes
    | cons r xs ih =>
      obtain ⟨⟨_,start⟩,rest⟩ := (step s plan).mp yes
      simpa only [seen,events,HashRead.history,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.flatMap_cons] using ih _ _ (.step prev start) rest
  simpa only [List.append_nil,List.nil_append] using go _ _ _ .nil ok

/-- Both conclusions use precisely the same history. The equality
against the reservation log also rules out an unaccounted suffix. -/
theorem checked {b : Quota} {used : Bool} {xs : List (Reservation.Attempt α)}
    {ticket : Reservation.Output α} {rs : List (Record J)}
    (ok : scan s plan [] rs = true) (valid : ∀ r ∈ rs, HashRead.Matches s r.read)
    (fuel : rs.length ≤ s.fuel) (all : events rs = Reservation.observed xs)
    (replay : Reservation.replay b used xs = true) (hit : ticket ∈ Reservation.returned xs) :
    HashRead.Evidence s (seen rs) ∧ (seen rs).length ≤ s.fuel ∧ s.next (seen rs) = none ∧
    (∃ lookups sizes, (issued plan (seen rs)).Perm (grouped lookups sizes) ∧
      outputCheck b lookups sizes = true) ∧ fixed (gated b plan s) = fixed s := by
  obtain ⟨agree,halt⟩ := aligned s plan ok
  rw [all] at agree
  have ev : HashRead.Evidence s (seen rs) := by
    refine ⟨_,rfl,?_,ordered s plan ok⟩
    intro e he
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp he
    exact valid r mem
  have le : (seen rs).length ≤ s.fuel := by
    simpa only [seen,HashRead.history,List.length_reverse,List.length_map] using fuel
  exact ⟨ev,le,halt,IntegrationChecks.reserved_replay replay hit agree ev le halt⟩

#print axioms step
#print axioms ordered
#print axioms aligned
#print axioms checked
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.Chronology
