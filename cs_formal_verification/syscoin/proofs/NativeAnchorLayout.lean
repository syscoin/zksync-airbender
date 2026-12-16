import NativeAnchorArray

/-! SYSCOIN. Address arithmetic for the two release sidecars. A digest
occupies 32 bytes, or 64 bytes of archived hexadecimal. Named components
index the concrete tables used by the executable release reader. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
namespace V33.Pinned.Anchors
open NC4.Sidecar (Word Words Byte Digest)
open NC4.Sidecar.Setup
open NC4.Sidecar.Path
open RetainedEpilogue.Unified

inductive Component where
  | machine
  | delegation
  deriving DecidableEq, Repr

def text : Component → ByteArray
  | .machine => machineBytes
  | .delegation => blakeBytes

def heap : Component → Nodes
  | .machine => fastTables.unified
  | .delegation => fastTables.blake

def raw (c : Component) := load (text c)

theorem complete (c : Component) : Filled (raw c) Whir.parent (WIDTH-16) (heap c) := by
  cases c <;> rw [heap,fast_eq] <;> exact table_full _ _

theorem parent_entry (c : Component) (i : Nat) (lo : 16 ≤ i) (hi : i < WIDTH) :
    (heap c) i = Whir.parent ((heap c) (2*i)) ((heap c) (2*i+1)) ∧
    i < 2*i ∧ 2*i < 2*WIDTH ∧ i < 2*i+1 ∧ 2*i+1 < 2*WIDTH :=
  ⟨(complete c).upper i lo hi, children lo hi⟩

def position (r : Fin WIDTH) (j : Fin 8) (k : Fin 4) : Nat := 32*r.val + 4*j.val + k.val

theorem offsets (r : Fin WIDTH) (j : Fin 8) (k : Fin 4) :
    let p := position r j k
    wordPos (WIDTH+r.val) j = 8*r.val+j.val ∧
    8*r.val+j.val < WIDTH*8 ∧
    p = wordPos (WIDTH+r.val) j * 4 + k.val ∧
    p < WIDTH*32 ∧ 2*p < 2*WIDTH*32 ∧ 2*p+1 < 2*WIDTH*32 ∧
    p/32 = r.val ∧ (p%32)/4 = j.val ∧ p%4 = k.val := by
  dsimp only [position,wordPos]
  omega

theorem covered (p : Nat) (ok : p < WIDTH*32) :
    ∃ r j k, position r j k = p := by
  refine ⟨⟨p/32, by omega⟩,⟨(p%32)/4, by omega⟩,⟨p%4, by omega⟩,?_⟩
  dsimp only [position]; omega

theorem byte_at (c : Component) (r : Fin WIDTH) (j : Fin 8) (k : Fin 4) :
    ((heap c (WIDTH+r.val)) j).extractLsb' (8*k.val) 8 =
      raw c (position r j k) := by
  rw [(complete c).base _ (by omega) (by omega),leaf_byte,(offsets r j k).2.2.1]

theorem little_word (c : Component) (r : Fin WIDTH) (j : Fin 8) :
    let i := 32*r.val+4*j.val
    heap c (WIDTH+r.val) j =
      raw c (i+3) ++ raw c (i+2) ++ raw c (i+1) ++ raw c i := by
  rw [(complete c).base _ (by omega) (by omega)]
  unfold leaf
  rw [show wordPos (WIDTH+r.val) j * 4 = 32*r.val+4*j.val by
    dsimp only [wordPos]; omega]

theorem decoded (c : Component) (r : Fin WIDTH) (j : Fin 8) (k : Fin 4)
    (sized : (text c).size = 2*WIDTH*32) :
    let p := position r j k
    ∃ a b : UInt8, (text c)[2*p]? = some a ∧ (text c)[2*p+1]? = some b ∧
      ((heap c (WIDTH+r.val)) j).extractLsb' (8*k.val) 8 = combine a.toNat b.toNat := by
  intro p
  have i : 2*p < (text c).size := by rw [sized]; exact (offsets r j k).2.2.2.2.1
  have i' : 2*p+1 < (text c).size := by rw [sized]; exact (offsets r j k).2.2.2.2.2.1
  refine ⟨(text c)[2*p], (text c)[2*p+1], getElem?_pos (text c) (2*p) i, getElem?_pos (text c) (2*p+1) i', ?_⟩
  rw [byte_at]
  change load (text c) p = _
  rw [load, getElem?_pos (text c) (2*p) i, getElem?_pos (text c) (2*p+1) i']
  rfl

theorem cap_slot (c : Component) (r : Fin 16) (j : Fin 8) :
    r.val*8+j.val < 128 ∧
    (cap (heap c))[r.val*8+j.val]? = some (heap c (16+r.val) j) :=
  ⟨by omega,flat_index _ _ _ r.isLt j⟩

#print axioms complete
#print axioms parent_entry
#print axioms offsets
#print axioms covered
#print axioms byte_at
#print axioms little_word
#print axioms decoded
#print axioms cap_slot
end V33.Pinned.Anchors
