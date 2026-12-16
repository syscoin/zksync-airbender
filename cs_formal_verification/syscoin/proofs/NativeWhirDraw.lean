import NativeWhirProfile

/-! SYSCOIN. The first query draw starts with the proved nonce digest and
discards its first word. A new digest is used for delinearization. The
stable index order is specified by the tree-index/original-position pair. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words)
open RetainedEpilogue.Unified.Ext (Elem)

def drawWords (h : Hashes) (seed : Seed) :=
  Gkr.draw h seed (cfg.drawWords / dims.digest)

theorem drawn (h : Hashes) (s : Seed) (n : Nat) :
    (Gkr.draw h s n).1.length = 8*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Gkr.draw]
    split
    · subst n; simp
    · rw [List.length_append,List.length_ofFn,ih]; omega

theorem words_available (h : Hashes) (s : Seed) :
    ((drawWords h s).1.drop 1).length = 159 := by
  rw [drawWords,List.length_drop,drawn]
  rfl

def startBit (j : Nat) := j * cfg.width
def offset (j : Nat) := startBit j / 32
def bitsAt (ws : Words) (j : Nat) : Nat :=
  let i := offset j
  let lo := (ws[i]?.getD 0).toNat
  let hi := (ws[i+1]?.getD 0).toNat
  ((lo + hi*2^32) / 2^(startBit j % 32)) % 2^cfg.width

/-- All 201 bit extractions have *both* backing limbs. The high word is
present even where the field does not straddle a boundary. -/
theorem draw_exact (h : Hashes) (s : Seed) (j : Nat) (hj : j < cfg.count) :
    let ws := (drawWords h s).1.drop 1
    ∃ lo hi, ws[offset j]? = some lo ∧ ws[offset j+1]? = some hi ∧
      lo.toNat + hi.toNat*2^32 < 2^64 ∧
      bitsAt ws j =
        (lo.toNat + hi.toNat*2^32) / 2^(startBit j % 32) % 2^25 := by
  let ws := (drawWords h s).1.drop 1
  have len : ws.length = 159 := words_available _ _
  change j < 201 at hj
  have h0 : offset j < ws.length := by
    change (j*25)/32 < ws.length
    omega
  have h1 : offset j + 1 < ws.length := by
    change (j*25)/32 + 1 < ws.length
    omega
  change ∃ lo hi, ws[offset j]? = some lo ∧ ws[offset j+1]? = some hi ∧ _
  refine ⟨ws[offset j],ws[offset j+1],List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,?_,?_⟩
  · have lo := ws[offset j].isLt
    have hi := ws[offset j+1].isLt
    omega
  · change bitsAt ws j = _
    rw [bitsAt,List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1]
    rfl

def reverseTwo (n : Nat) := (n%2)*2 + n/2
def treeIndex (raw : Nat) :=
  reverseTwo (raw % cfg.cosets) * cfg.subtree + raw / cfg.cosets

def recover (tree : Nat) :=
  4*(tree%cfg.subtree) + reverseTwo (tree/cfg.subtree)

theorem address (ws : Words) (j : Nat) :
    let raw := bitsAt ws j
    raw < 2^25 ∧ treeIndex raw < 2^25 ∧ recover (treeIndex raw) = raw := by
  have bound : bitsAt ws j < 2^25 := Nat.mod_lt _ (by decide +kernel)
  dsimp only
  refine ⟨bound,?_⟩
  generalize bitsAt ws j = n at *
  change reverseTwo (n%4) * 8388608 + n/4 < 2^25 ∧
    4 * ((reverseTwo (n%4)*8388608+n/4)%8388608) +
    reverseTwo ((reverseTwo (n%4)*8388608+n/4)/8388608) = n
  have branches : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases branches with h|h|h|h <;> rw [h] <;> unfold reverseTwo <;> omega

structure Query where
  q : Nat
  raw : Nat
  tree : Nat
  deriving DecidableEq

def readQuery (ws : Words) (i : Nat) :=
  let raw := bitsAt ws i
  Query.mk i raw (treeIndex raw)

def first (a b : Query) := decide (a.tree < b.tree ∨ (a.tree = b.tree ∧ a.q ≤ b.q))

def ordered (ws : Words) : List Query :=
  ((List.range cfg.count).map (readQuery ws)).mergeSort first

theorem length (ws : Words) : (ordered ws).length = 201 := by
  rw [ordered,List.length_mergeSort,List.length_map,List.length_range]
  rfl

theorem sorted (ws : Words) :
    (ordered ws).Pairwise fun a b => a.tree < b.tree ∨ (a.tree = b.tree ∧ a.q ≤ b.q) := by
  have h : (ordered ws).Pairwise fun a b => first a b = true := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [first,decide_eq_true_eq]; omega
    · intro a b
      simp only [Bool.or_eq_true,first,decide_eq_true_eq]; omega
  simpa only [first,decide_eq_true_eq] using h

theorem indices (ws : Words) :
    ((ordered ws).map Query.q).Perm (List.range 201) := by
  have h := (List.mergeSort_perm ((List.range cfg.count).map (readQuery ws)) first).map Query.q
  rw [List.map_map] at h
  change List.Perm _ ((List.range cfg.count).map id) at h
  rw [List.map_id] at h
  exact h

theorem within (ws : Words) (q : Query) (mem : q ∈ ordered ws) :
    q.q < 201 ∧ q.raw = bitsAt ws q.q ∧ q.tree = treeIndex q.raw ∧
    q.raw < 2^25 ∧ q.tree < 2^25 ∧ recover q.tree = q.raw := by
  rw [ordered,List.mem_mergeSort,List.mem_map] at mem
  obtain ⟨j,hj,rfl⟩ := mem
  exact ⟨List.mem_range.mp hj,rfl,rfl,address ws j⟩

#print axioms draw_exact
#print axioms address
#print axioms sorted
#print axioms indices
#print axioms within
end RetainedEpilogue.Unified.Whir
