import NativeReceipt

/-!
SYSCOIN. Output contract for the pinned v33 5757 → 57 release profile.
This module defines the statement independently of any accepting verifier.
The hash operation is explicit. The layout arguments require no hash axioms.
-/
set_option autoImplicit false
set_option maxRecDepth 3072
set_option maxHeartbeats 700000

namespace V33.Guest

open NC4.Sparse NativeChain NativeChain.Boundary
abbrev Buf := List Byte

/-- Fixed width, most significant byte first, as in Rust to_be_bytes. -/
def be : Nat → Nat → Buf
  | 0, _ => []
  | n + 1, x => be n (x / 256) ++ [BitVec.ofNat 8 x]

def number (b : Buf) : Nat := b.foldl (fun a d => 256 * a + d.toNat) 0

@[simp] theorem be_size (n x : Nat) : (be n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [be, ih]

theorem number_be (n x : Nat) (fits : x < 256^n) : number (be n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at fits
    have eq : x = 0 := by omega
    subst x
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    have h : x / 256 < 256^n := by omega
    rw [be,number,List.foldl_append]
    change 256 * number (be n (x / 256)) + (BitVec.ofNat 8 x).toNat = x
    rw [ih _ h, BitVec.toNat_ofNat]
    omega

theorem be_inj {n : Nat} {x y : BitVec (8 * n)}
    (h : be n x.toNat = be n y.toNat) : x = y := by
  have fits (z : BitVec (8 * n)) : z.toNat < 256^n := by
    have hz := z.isLt
    rwa [Nat.pow_mul] at hz
  have e := congrArg number h
  rw [number_be _ _ (fits x), number_be _ _ (fits y)] at e
  exact BitVec.toNat_inj.mp e

/-- As in the proving bootloader's [u8;32] → [u32;8] conversion on RV32LE. -/
def regs (h : Hash) : Digest := fun i => quad
  (h ⟨4*i.val, by omega⟩) (h ⟨4*i.val+1, by omega⟩)
  (h ⟨4*i.val+2, by omega⟩) (h ⟨4*i.val+3, by omega⟩)

theorem regs_bytes (h : Hash) : bytesOf (List.ofFn (regs h)) = List.ofFn h := by
  simp only [List.ofFn_succ, List.ofFn_zero, bytesOf, List.flatMap_cons,
    List.flatMap_nil, regs, le_quad, List.cons_append, List.nil_append]
  rfl

theorem regs_inj {x y : Hash} (h : regs x = regs y) : x = y := by
  apply ofFn_eq
  rw [← regs_bytes, h, regs_bytes]

/-- Maps the entire 64 bytes in order, with no right shift of the public input. -/
theorem abi_input (id statement : Hash) :
    payload (regs id) (regs statement) = List.ofFn id ++ List.ofFn statement := by
  unfold Boundary.payload bytesOf
  rw [List.flatMap_append]
  rw [← regs_bytes id, ← regs_bytes statement]
  rfl

/-- The fields committed under the fixed release config. The state and DA
values are commitments. The indexed block-number hints are outside this ABI. -/
structure Batch where
  prior : Hash
  next : Hash
  firstTime : BitVec 64
  lastTime : BitVec 64
  da : Hash
  countL1 : BitVec 256
  countL2 : BitVec 256
  priority : Hash
  logs : Hash
  upgrade : Hash
  interop : Hash

/-- Chain ID, FRI flag, gas limit and full-pubdata mode. -/
def config : Buf := be 32 5757 ++ be 32 0 ++ be 32 (2^24) ++ be 32 0

/-- Timestamps occupy 8 bytes each. Scheme 5 and settlement chain ID 57
are 32-byte words. The upgrade field is the expected system upgrade hash. -/
def out (b : Batch) : Buf :=
  be 8 b.firstTime.toNat ++ be 8 b.lastTime.toNat ++ be 32 5 ++
  List.ofFn b.da ++ be 32 b.countL1.toNat ++ be 32 b.countL2.toNat ++
  List.ofFn b.priority ++ List.ofFn b.logs ++ List.ofFn b.upgrade ++
  List.ofFn b.interop ++ be 32 57

def preimage (k : Keccak) (b : Batch) : Buf :=
  List.ofFn b.prior ++ List.ofFn b.next ++ List.ofFn (k config) ++ List.ofFn (k (out b))

def claim (k : Keccak) (b : Batch) : Hash := k (preimage k b)

theorem widths (k : Keccak) (b : Batch) :
    config.length = 128 ∧ (out b).length = 304 ∧ (preimage k b).length = 128 := by
  simp [config, out, preimage]

theorem public_eq (k : Keccak) (a b : Batch)
    (h : preimage k a = preimage k b) :
    a.prior = b.prior ∧ a.next = b.next ∧ k (out a) = k (out b) := by
  unfold preimage at h
  obtain ⟨h, eo⟩ := List.append_inj h (by simp)
  obtain ⟨h, _⟩ := List.append_inj h (by simp)
  obtain ⟨p, n⟩ := List.append_inj h (by simp)
  exact ⟨ofFn_eq p, ofFn_eq n, ofFn_eq eo⟩

theorem encoded_eq (a b : Batch) (p : a.prior = b.prior)
    (n : a.next = b.next) (h : out a = out b) : a = b := by
  unfold out at h
  obtain ⟨h, _⟩ := List.append_inj h (by simp)
  obtain ⟨h, interop⟩ := List.append_inj h (by simp)
  obtain ⟨h, upgrade⟩ := List.append_inj h (by simp)
  obtain ⟨h, logs⟩ := List.append_inj h (by simp)
  obtain ⟨h, priority⟩ := List.append_inj h (by simp)
  obtain ⟨h, l2⟩ := List.append_inj h (by simp)
  obtain ⟨h, l1⟩ := List.append_inj h (by simp)
  obtain ⟨h, da⟩ := List.append_inj h (by simp)
  obtain ⟨h, _⟩ := List.append_inj h (by simp)
  obtain ⟨ft, lt⟩ := List.append_inj h (by simp)
  have e₁ := be_inj (x := a.firstTime) (y := b.firstTime) (n := 8) ft
  have e₂ := be_inj (x := a.lastTime) (y := b.lastTime) (n := 8) lt
  have e₃ := be_inj (x := a.countL1) (y := b.countL1) (n := 32) l1
  have e₄ := be_inj (x := a.countL2) (y := b.countL2) (n := 32) l2
  have e₅ := ofFn_eq da
  have e₆ := ofFn_eq priority
  have e₇ := ofFn_eq logs
  have e₈ := ofFn_eq upgrade
  have e₉ := ofFn_eq interop
  cases a
  cases b
  dsimp only at *
  congr

def Clash (k : Keccak) (a b : Buf) : Prop := a ≠ b ∧ k a = k b

theorem binding (k : Keccak) (a b : Batch)
    (h : regs (claim k a) = regs (claim k b)) :
    a = b ∨ Clash k (preimage k a) (preimage k b) ∨ Clash k (out a) (out b) := by
  by_cases e : preimage k a = preimage k b
  · obtain ⟨p,n,v⟩ := public_eq k a b e
    by_cases f : out a = out b
    · exact .inl (encoded_eq a b p n f)
    · exact .inr (.inr ⟨f,v⟩)
  · exact .inr (.inl ⟨e,regs_inj h⟩)

/-- Value model of the v33 adapter, specialized to a single full-width batch.
The index is the caller-selected block's lookup. Its provenance is separate. -/
def adapter (k : Keccak) (index : Hash → Hash) (identity : Hash)
    (inputs : List Hash) (proof : List Hash) : Prop :=
  match inputs, proof with
  | [x], [] =>
    let key := k (List.ofFn identity ++ List.ofFn x)
    key ≠ (fun _ => 0) ∧ index key = key
  | _, _ => False

theorem adapter_found (k : Keccak) (ix : Hash → Hash) (id : Hash) (b : Batch) :
    adapter k ix id [claim k b] [] ↔ found k ix (regs id) (regs (claim k b)) := by
  unfold found
  rw [abi_input]
  rfl

theorem adapter_shape {k : Keccak} {ix : Hash → Hash} {id : Hash} {xs proof : List Hash}
    (ok : adapter k ix id xs proof) :
    ∃ x, xs = [x] ∧ proof = [] ∧ found k ix (regs id) (regs x) := by
  unfold adapter at ok
  split at ok
  · rename_i x
    refine ⟨x,rfl,rfl,?_⟩
    unfold found
    rw [abi_input]
    exact ok
  · contradiction

#print axioms be_size
#print axioms number_be
#print axioms be_inj
#print axioms regs_bytes
#print axioms regs_inj
#print axioms abi_input
#print axioms widths
#print axioms public_eq
#print axioms encoded_eq
#print axioms binding
#print axioms adapter_found
#print axioms adapter_shape
end V33.Guest
