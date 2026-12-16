import NativeRouteIndex

/-! SYSCOIN. Positive reference-count updates for Sysgeth e0c5eb3a,
core/rawdb/accessors_chain.go. The live multiset counts every occurrence
in the 50,001-block window. Genesis has no journal. A separate, longer
retention window supports historical reads and tail rewinds. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V33.NativeRoute.History

open V33.Guest (Buf)

abbrev Row := List Buf
abbrev Journal := Nat → Row

/-- Count entries in [lo,hi). The list count includes duplicate entries. -/
def tally (j : Journal) (e : Buf) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally j e lo n + if lo ≤ n then (j n).count e else 0

def total (j : Journal) (h : Nat) (e : Buf) : Nat :=
  tally j e (start h) (h+1)

theorem tally_eq {j j' : Journal} {e : Buf} {lo hi : Nat}
    (eq : ∀ h, lo ≤ h → h < hi → j h = j' h) :
    tally j e lo hi = tally j' e lo hi := by
  induction hi with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun h l u => eq h l (by omega))]
    by_cases h : lo ≤ n
    · rw [eq n h (by omega)]
    · simp [h]

theorem tally_pos {j : Journal} {e : Buf} {lo hi : Nat} :
    0 < tally j e lo hi ↔ ∃ h, lo ≤ h ∧ h < hi ∧ e ∈ j h := by
  induction hi with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    constructor
    · intro pos
      by_cases old : 0 < tally j e lo n
      · obtain ⟨h,l,u,mem⟩ := ih.mp old
        exact ⟨h,l,by omega,mem⟩
      · split at pos
        · exact ⟨n,by assumption,by omega,List.count_pos_iff.mp (by omega)⟩
        · omega
    · rintro ⟨h,l,u,mem⟩
      by_cases top : h = n
      · subst h
        rw [ite_eq_left l]
        have := List.count_pos_iff.mpr mem
        omega
      · have := ih.mpr ⟨h,l,by omega,mem⟩
        omega

theorem lower_step (j : Journal) (e : Buf) (lo hi : Nat) :
    tally j e lo hi = tally j e (lo+1) hi +
      (if lo < hi then (j lo).count e else 0) := by
  induction hi with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally,ih]
    rcases Nat.lt_trichotomy lo n with h|h|h
    · rw [ite_eq_left h,ite_eq_left (by omega : lo ≤ n),ite_eq_left (by omega : lo+1 ≤ n),
        ite_eq_left (by omega : lo < n+1)]
      omega
    · subst n
      simp [show ¬lo+1 ≤ lo by omega]
    · rw [ite_eq_right (by omega : ¬lo < n),ite_eq_right (by omega : ¬lo ≤ n),
        ite_eq_right (by omega : ¬lo+1 ≤ n),ite_eq_right (by omega : ¬lo < n+1)]

/-- This is the row removed on connect and restored on disconnect. -/
def edge (j : Journal) (n : Nat) (e : Buf) : Nat :=
  if 50001 < n then (j (n-50001)).count e else 0

theorem split_lower (j : Journal) (e : Buf) (m : Nat) (gen : j 0 = []) :
    total j m e = tally j e (start (m+1)) (m+1) + edge j (m+1) e := by
  unfold total edge
  by_cases full : 50001 ≤ m
  · have succ : start (m+1) = start m + 1 := by unfold start; split <;> omega
    have old : m+1-50001 = start m := by unfold start; split <;> omega
    rw [ite_eq_left (by omega : 50001 < m+1),succ,old,lower_step j e (start m) (m+1)]
    rw [ite_eq_left (by unfold start; split <;> omega : start m < m+1)]
  · rw [ite_eq_right (by omega : ¬50001 < m+1)]
    by_cases boundary : m+1 = 50001
    · have sm : start m = 0 := by unfold start; simp [full]
      have sn : start (m+1) = 1 := by rw [boundary]; decide
      rw [sm,sn,lower_step j e 0 (m+1),gen]
      simp
    · have same : start (m+1) = start m := by unfold start; split <;> omega
      simp [same]

/-- Post-append pruning removes the row n−100002 only above that height.
The history floor can already exceed the retired height after migration. -/
def retire (j : Journal) (n h : Nat) : Row :=
  if 100002 < n ∧ h = n-100002 then [] else j h

def nextFloor (floor n : Nat) : Nat :=
  if 100002 < n ∧ floor ≤ n-100002 then n-100002+1 else floor

def write (j : Journal) (n : Nat) (row : Row) (h : Nat) : Row :=
  if h = n then row else retire j n h

def erase (j : Journal) (n h : Nat) : Row := if h = n then [] else j h

theorem retained (j : Journal) (n h : Nat) (row : Row)
    (lo : start n ≤ h) (lt : h < n) : write j n row h = j h := by
  rw [write, ite_eq_right (by omega : h ≠ n),retire]
  unfold start at lo
  split at lo <;> rw [ite_eq_right (by omega)]

theorem add_count (j : Journal) (m : Nat) (row : Row) (e : Buf) (gen : j 0 = []) :
    edge j (m+1) e ≤ total j m e ∧
    total j m e - edge j (m+1) e + row.count e =
      total (write j (m+1) row) (m+1) e := by
  rw [split_lower j e m gen]
  constructor
  · omega
  · have hi : start (m+1) ≤ m+1 := by unfold start; split <;> omega
    have same := tally_eq (e:=e) (fun h lo lt => retained j (m+1) h row lo lt)
    conv => rhs; rw [total,tally,ite_eq_left hi,same]
    simp [write]

theorem remove_count (j : Journal) (m : Nat) (e : Buf) (gen : j 0 = []) :
    (j (m+1)).count e ≤ total j (m+1) e ∧
    total j (m+1) e - (j (m+1)).count e + edge j (m+1) e =
      total (erase j (m+1)) m e := by
  have hi : start (m+1) ≤ m+1 := by unfold start; split <;> omega
  have same : total (erase j (m+1)) m e = total j m e := by
    apply tally_eq
    intro h _ lt
    exact ite_eq_right (by omega : h ≠ m+1)
  rw [same,split_lower j e m gen,total,tally,ite_eq_left hi]
  omega

#print axioms tally_pos
#print axioms split_lower
#print axioms add_count
#print axioms remove_count

end V33.NativeRoute.History
