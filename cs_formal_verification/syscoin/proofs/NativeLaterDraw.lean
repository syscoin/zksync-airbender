import NativeLaterFold

/-! SYSCOIN. The internal and final query schedule comes from committed
data. The first work-digest word never supplies query bits. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace RetainedEpilogue.Unified.Whir.Later
open NC4.Sidecar (Word Words)
open RetainedEpilogue.Unified.Ext (Elem)

def bitsAt (p : Phase) (ws : Words) (j : Nat) :=
  let start := j * p.width
  let i := start / 32
  let lo := (ws[i]?.getD 0).toNat
  let hi := (ws[i+1]?.getD 0).toNat
  ((lo + hi*2^32) / 2^(start%32)) % 2^p.width

def draws (p : Phase) (s : Seed) :=
  Gkr.draw Blake.hashes s (p.draws/8)

def drawWords (p : Phase) (s : Seed) := (draws p s).1.drop 1

theorem available {p : Phase} (h : p.room) (s : Seed) :
    (drawWords p s).length = p.draws-1 := by
  rw [drawWords,List.length_drop,draws,drawn]
  simp only [Phase.room,decide_eq_true_eq] at h
  omega

theorem covered {p : Phase} (h : p.room) (s : Seed) {j : Nat} (hj : j < p.n) :
    let start := j*p.width
    let n := (drawWords p s).length
    start+ p.width ≤ 32*n ∧
    (start+ p.width-1)/32 < n ∧
    (start/32 < n ∧ (32 < start%32+p.width → start/32+1 < n)) := by
  dsimp only
  rw [available h]
  have le := Nat.mul_le_mul_right p.width hj
  rw [Nat.succ_mul] at le
  simp only [Phase.room,decide_eq_true_eq] at h
  omega

def reverseBits : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (x%2)*2^n + reverseBits n (x/2)

theorem reversed_lt (n x : Nat) : reverseBits n x < 2^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [reverseBits,Nat.pow_succ]
    have bound := ih (x/2)
    have splits : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases splits with h|h <;> rw [h] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

def treeIndex (p : Phase) (raw : Nat) :=
  reverseBits p.cosetLog (raw % 2^p.cosetLog) * 2^(p.width-p.cosetLog) + raw / 2^p.cosetLog

theorem address {p : Phase} (h : p.room) (ws : Words) (j : Nat) :
    let x := bitsAt p ws j
    x < 2^p.width ∧ treeIndex p x < 2^p.width ∧ (treeIndex p x >>> p.depth) < 16 := by
  simp only [Phase.room,decide_eq_true_eq] at h
  have h0 : p.cosetLog ≤ p.width := by omega
  have h1 : p.depth + 4 = p.width := by omega
  let x := bitsAt p ws j
  have raw : x < 2^p.width := Nat.mod_lt _ (Nat.two_pow_pos _)
  have low : x / 2^p.cosetLog < 2^(p.width-p.cosetLog) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.pow_sub_mul_pow _ h0]
    exact raw
  have hi := reversed_lt p.cosetLog (x % 2^p.cosetLog)
  have t : treeIndex p x < 2^p.width := by
    rw [treeIndex]
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left low _)
    rw [← Nat.succ_mul]
    have m := Nat.mul_le_mul_right (2^(p.width-p.cosetLog)) hi
    rw [Nat.mul_comm (2^p.cosetLog),Nat.pow_sub_mul_pow _ h0] at m
    exact m
  refine ⟨raw,t,?_⟩
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have factor : 16 * 2^p.depth = 2^p.width := by
    rw [show 16 = 2^4 by rfl,← Nat.pow_add,Nat.add_comm,h1]
  rw [factor]
  exact t

def readQuery (p : Phase) (ws : Words) (j : Nat) :=
  let x := bitsAt p ws j
  Query.mk j x (treeIndex p x)

def ordered (p : Phase) (s : Seed) :=
  ((List.range p.n).map (readQuery p (drawWords p s))).mergeSort first

theorem sorted (p : Phase) (s : Seed) :
    (ordered p s).Pairwise fun a b => a.tree < b.tree ∨ (a.tree = b.tree ∧ a.q ≤ b.q) := by
  have h : (ordered p s).Pairwise fun a b => first a b = true := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [first,decide_eq_true_eq]; omega
    · intro a b
      simp only [Bool.or_eq_true,first,decide_eq_true_eq]; omega
  simpa only [first,decide_eq_true_eq] using h

theorem indices (p : Phase) (s : Seed) :
    ((ordered p s).map Query.q).Perm (List.range p.n) := by
  have h := (List.mergeSort_perm ((List.range p.n).map (readQuery p (drawWords p s))) first).map Query.q
  rw [List.map_map] at h
  change List.Perm _ ((List.range p.n).map id) at h
  rw [List.map_id] at h
  exact h

theorem length (p : Phase) (s : Seed) : (ordered p s).length = p.n := by
  rw [ordered,List.length_mergeSort,List.length_map,List.length_range]

def generator (p : Phase) := powBase cfg.generator (2^(27-p.domain))
def basePoint (p : Phase) (q : Query) := ofNat (powBase (generator p) (16*q.raw))

def rootOK (p : Phase) :=
  powBase (generator p) (2^p.domain) == 1 &&
  powBase (generator p) (2^(p.domain-1)) == prime-1

theorem roots : unified.phases.all rootOK = true ∧ blake.phases.all rootOK = true := by
  decide +kernel

#print axioms covered
#print axioms address
#print axioms sorted
#print axioms indices
#print axioms roots
end RetainedEpilogue.Unified.Whir.Later
