import NativeWorkAppDenseMixCut

/-!
A row's recorded position counts earlier worker observations only.
Consecutive ordinary rows at the same position retain their order.
Reject a position behind the current cursor or past the end, instead
of sorting or silently dropping a row.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawOrder
open NC4.Sidecar (Words)
open CPU.Bridge.Sequence.Observed (Observation)
open DenseMixTrace (nonwork)
open DenseDispatch (concrete)
open DensePrior (Log)

abbrev Advances := List (Nat × Words)

def stamp : Nat → List DenseMixTrace.Row → Advances
  | _, [] => []
  | t, .regular k :: rs => (t,k) :: stamp t rs
  | t, .worker _ :: rs => stamp (t+1) rs

def restore : Nat → Nat → List Observation → Advances → Option (List DenseMixTrace.Row)
  | 0, _, [], [] => some []
  | 0, _, _, _ => none
  | _+1, _, [], [] => none
  | n+1, t, o::os, [] => (restore n (t+1) os []).map (DenseMixTrace.Row.worker o :: ·)
  | n+1, t, os, (p,k)::ds =>
    if p = t then (restore n t os ds).map (DenseMixTrace.Row.regular k :: ·)
    else if t < p then
      match os with
      | [] => none
      | o::tail => (restore n (t+1) tail ((p,k)::ds)).map (DenseMixTrace.Row.worker o :: ·)
    else none

variable {n t : Nat} {xs ys : List DenseMixTrace.Row} {os : List Observation} {ds : Advances}

theorem lower (t : Nat) (xs : List DenseMixTrace.Row) {p : Nat} {k : Words} (h : (p,k) ∈ stamp t xs) :
    t ≤ p := by
  induction xs generalizing t with
  | nil => simp [stamp] at h
  | cons r rs ih =>
    cases r with
    | regular a =>
      rcases List.mem_cons.mp h with eq | later
      · exact (congrArg Prod.fst eq).symm.le
      · exact ih _ later
    | worker o => exact Nat.le_of_succ_le (ih (t+1) h)

theorem width (t : Nat) (xs : List DenseMixTrace.Row) :
    (xs.flatMap DenseMixTrace.events).length + (stamp t xs).length = xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | regular k =>
      simp only [List.flatMap_cons,DenseMixTrace.events,List.nil_append,stamp,List.length_cons]
      exact congrArg Nat.succ (ih t)
    | worker o =>
      simp only [List.flatMap_cons,DenseMixTrace.events,List.cons_append,List.nil_append,stamp,List.length_cons]
      rw [Nat.succ_add,ih]

theorem roundtrip (t : Nat) (xs : List DenseMixTrace.Row) :
    restore xs.length t (xs.flatMap DenseMixTrace.events) (stamp t xs) = some xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | regular k =>
      simp only [List.length_cons,List.flatMap_cons,DenseMixTrace.events,List.nil_append,stamp]
      have next := ih t
      cases he : rs.flatMap DenseMixTrace.events <;> rw [he] at next <;> simp [restore,next]
    | worker o =>
      simp only [List.length_cons,List.flatMap_cons,DenseMixTrace.events,List.cons_append,List.nil_append,stamp]
      have next := ih (t+1)
      cases he : stamp (t+1) rs with
      | nil => rw [he] at next; simp [restore,next]
      | cons a ds =>
        obtain ⟨p,k⟩ := a
        have lt : t < p := lower (t+1) rs (by rw [he]; exact List.mem_cons_self)
        rw [he] at next
        simp [restore,lt,ne_of_gt lt,next]

theorem accepted (h : restore n t os ds = some xs) :
    xs.flatMap DenseMixTrace.events = os ∧ stamp t xs = ds ∧ xs.length = n := by
  induction n generalizing t os ds xs with
  | zero =>
    cases os <;> cases ds <;> simp [restore] at h
    subst xs
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    cases ds with
    | nil =>
      cases os with
      | nil => simp [restore] at h
      | cons o os =>
        rw [restore,Option.map_eq_some_iff] at h
        obtain ⟨rs,run,rfl⟩ := h
        obtain ⟨ev,other,len⟩ := ih run
        simp [DenseMixTrace.events,stamp,ev,other,len]
    | cons a ds =>
      obtain ⟨p,k⟩ := a
      by_cases eq : p = t
      · subst p
        cases os <;> simp only [restore,↓reduceIte,Option.map_eq_some_iff] at h <;>
          obtain ⟨rs,run,rfl⟩ := h <;> obtain ⟨ev,other,len⟩ := ih run <;>
          simp [DenseMixTrace.events,stamp,ev,other,len]
      · cases os with
        | nil => simp [restore,eq] at h
        | cons o os =>
          by_cases lt : t < p
          · simp only [restore,eq,lt,↓reduceIte,Option.map_eq_some_iff] at h
            obtain ⟨rs,run,rfl⟩ := h
            obtain ⟨ev,other,len⟩ := ih run
            simp [DenseMixTrace.events,stamp,ev,other,len]
          · simp [restore,eq,lt] at h

def decode (os : List Observation) (ds : Advances) :=
  restore (os.length + ds.length) 0 os ds

theorem corresponds (os : List Observation) (ds : Advances) (xs : List DenseMixTrace.Row) :
    decode os ds = some xs ↔ xs.flatMap DenseMixTrace.events = os ∧ stamp 0 xs = ds := by
  constructor
  · intro h
    obtain ⟨ev,other,_⟩ := accepted h
    exact ⟨ev,other⟩
  · rintro ⟨rfl,rfl⟩
    rw [decode,width,roundtrip]

theorem unique (ev : xs.flatMap DenseMixTrace.events = ys.flatMap DenseMixTrace.events)
    (key : stamp 0 xs = stamp 0 ys) : xs = ys := by
  exact Option.some.inj (((corresponds _ _ xs).mpr ⟨ev,key⟩).symm.trans
    ((corresponds _ _ ys).mpr ⟨rfl,rfl⟩))

open DenseMixTrace (posted)
open DenseWorkers (Job)
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseMix.boot DenseMixTrace.posted
variable {js : List Job} {j : Job}

/-- At the end of a worker record the boundary is strict. An advance
at exactly the final offset follows that worker record. -/
def before (n : Nat) (ds : Advances) : Advances :=
  ds.filter (fun a => decide (a.1 < n))

theorem appended (t : Nat) (xs ys : List DenseMixTrace.Row) :
    DenseDrawOrder.stamp t (xs ++ ys) = DenseDrawOrder.stamp t xs ++
      DenseDrawOrder.stamp (t + (xs.flatMap DenseMixTrace.events).length) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons row rs ih =>
    cases row with
    | regular k =>
      change (t,k) :: DenseDrawOrder.stamp t (rs ++ ys) =
        (t,k) :: (DenseDrawOrder.stamp t rs ++ DenseDrawOrder.stamp
          (t + (rs.flatMap DenseMixTrace.events).length) ys)
      rw [ih]
    | worker o =>
      change DenseDrawOrder.stamp (t+1) (rs ++ ys) = DenseDrawOrder.stamp (t+1) rs ++
        DenseDrawOrder.stamp (t + ((rs.flatMap DenseMixTrace.events).length + 1)) ys
      rw [ih, Nat.add_assoc, Nat.add_comm 1]

theorem prior (t : Nat) (last : DenseMixTrace.ends xs)
    {a : Nat × Words} (ha : a ∈ stamp t xs) : a.1 < t + (xs.flatMap DenseMixTrace.events).length := by
  induction xs generalizing t with
  | nil => simp [stamp] at ha
  | cons row rs ih =>
    obtain ⟨ne,tail⟩ := last
    cases row with
    | regular k =>
      rcases List.mem_cons.mp ha with eq | later
      · subst a
        have h := List.length_pos_of_ne_nil ne
        change t < t + _
        exact Nat.lt_add_of_pos_right h
      · simpa only [List.flatMap_cons,DenseMixTrace.events,List.nil_append] using ih t tail later
    | worker o =>
      have bound := ih (t+1) tail ha
      simp only [List.flatMap_cons,DenseMixTrace.events,List.cons_append,List.nil_append,
        List.length_cons]
      omega

theorem cut (last : DenseMixTrace.ends xs) (ys : List DenseMixTrace.Row) :
    before (xs.flatMap DenseMixTrace.events).length (stamp 0 (xs ++ ys)) = stamp 0 xs := by
  rw [before,appended,Nat.zero_add,List.filter_append]
  have left : (stamp 0 xs).filter (fun a => decide (a.1 < (xs.flatMap DenseMixTrace.events).length)) =
      stamp 0 xs := by
    apply List.filter_eq_self.mpr
    intro a mem
    exact decide_eq_true (by simpa only [Nat.zero_add] using prior 0 last mem)
  have right : (stamp (xs.flatMap DenseMixTrace.events).length ys).filter
      (fun a => decide (a.1 < (xs.flatMap DenseMixTrace.events).length)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨p,k⟩ mem
    have le : (xs.flatMap DenseMixTrace.events).length ≤ p := DenseDrawOrder.lower _ _ mem
    simpa using le
  rw [left,right,List.append_nil]


def charges (ds : Advances) : Log :=
  ds.map fun a => .full a.2 (concrete a.2)

theorem ledger (t : Nat) (xs : List DenseMixTrace.Row) : charges (stamp t xs) = xs.flatMap nonwork := by
  induction xs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | regular k =>
      rw [stamp,charges,List.map_cons,List.flatMap_cons,nonwork,List.cons_append,List.nil_append]
      exact congrArg (List.cons (.full k (concrete k))) (ih t)
    | worker o =>
      rw [stamp,List.flatMap_cons,nonwork,List.nil_append]
      exact ih (t+1)

theorem decode_slice (full : DenseDrawOrder.decode os ds = some (xs ++ ys))
    (last : DenseMixTrace.ends xs) :
    DenseDrawOrder.decode (xs.flatMap DenseMixTrace.events) (before (xs.flatMap DenseMixTrace.events).length ds) = some xs ∧
    charges (before (xs.flatMap DenseMixTrace.events).length ds) = xs.flatMap nonwork := by
  obtain ⟨_,rfl⟩ := (DenseDrawOrder.corresponds ..).mp full
  rw [cut last,ledger]
  exact ⟨(DenseDrawOrder.corresponds ..).mpr ⟨rfl,rfl⟩,rfl⟩

theorem joined {m n : Nat} {p : DenseMix.Policy m}
    (full : DenseDrawOrder.decode os ds = some (xs ++ ys))
    (fifth : DenseMixCut.Fifth js xs j) (ok : posted p js xs DenseMix.boot)
    (cap : xs.length ≤ n) :
    let y := DenseMix.run p n DenseMix.boot concrete
    y.value.records = xs.flatMap DenseMixTrace.events ∧
      y.value.other = charges (before y.value.records.length ds) ∧
      y.log = xs.flatMap (DenseMixTrace.bill js) := by
  obtain ⟨_,_,records,other,cost⟩ := DenseMixCut.align fifth ok cap
  refine ⟨records,?_,cost⟩
  rw [records,other,(decode_slice full fifth.last).2]

#print axioms lower
#print axioms width
#print axioms roundtrip
#print axioms accepted
#print axioms corresponds
#print axioms unique
#print axioms appended
#print axioms prior
#print axioms cut
#print axioms ledger
#print axioms decode_slice
#print axioms joined

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawOrder
