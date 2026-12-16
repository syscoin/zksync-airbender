import NativeFinalizedSelectors

/-! SYSCOIN. The Alloy call is two canonical ABI dynamic arrays. The
method selector is outside the offset base. The decoder recognizes the
exact encoding used by the caller, without asserting how a Solidity
compiler handles noncanonical calldata. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf be be_size number number_be)
open NativeChain.Boundary (Hash)

abbrev Scalar := BitVec 256
abbrev Scalars := List Scalar
def word (n : Nat) := be 32 n
def scalar (x : Scalar) := word x.toNat
def body (xs : Scalars) := xs.flatMap scalar
def dynamic (xs : Scalars) := word xs.length ++ body xs
def proofOffset (xs : Scalars) := 64 + (dynamic xs).length

def encode (xs proof : Scalars) :=
  verifyId ++ (word 64 ++ (word (proofOffset xs) ++ (dynamic xs ++ dynamic proof)))

def fits (xs proof : Scalars) : Prop :=
  xs.length < 256^32 ∧ proof.length < 256^32 ∧ proofOffset xs < 256^32

private def grab (w : Nat) (bs : Buf) : Option (Nat × Buf) :=
  if w ≤ bs.length then some (number (bs.take w),bs.drop w) else none

def pop (bs : Buf) := grab 32 bs

def readMany : Nat → Buf → Option (Scalars × Buf)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (x, rest) ← pop bs
    let (xs, tail) ← readMany n rest
    return (BitVec.ofNat 256 x :: xs, tail)

def readArray (bs : Buf) : Option (Scalars × Buf) := do
  let (n,rest) ← pop bs
  readMany n rest

def decode (bs : Buf) : Option (Scalars × Scalars) := do
  if bs.take 4 ≠ verifyId then none else
  let (a,head) ← pop (bs.drop 4)
  let (b,rest) ← pop head
  let (xs,more) ← readArray rest
  let (ys,tail) ← readArray more
  if a = 64 ∧ b = proofOffset xs ∧ tail = [] then some (xs,ys) else none

@[simp] theorem word_length (n : Nat) : (word n).length = 32 := be_size _ _

theorem sizes (xs : Scalars) :
    (body xs).length = xs.length*32 ∧ (dynamic xs).length = 32+xs.length*32 ∧
    proofOffset xs = 96+xs.length*32 := by
  have len : (body xs).length = xs.length*32 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (scalar x ++ body xs).length = _
      rw [List.length_append,scalar,word_length,ih,List.length_cons];omega
  have size : (dynamic xs).length = 32 + xs.length*32 := by
    rw [dynamic,List.length_append,word_length,len]
  exact ⟨len,size,by rw [proofOffset,size];omega⟩

private theorem grab_iff {bs tail : Buf} {n w : Nat} :
    grab w bs = some (n,tail) ↔ n < 256^w ∧ bs = be w n ++ tail := by
  constructor
  · intro ok
    unfold grab at ok
    split at ok
    · rename_i size
      have len : (bs.take w).length = w := by rw [List.length_take,Nat.min_eq_left size]
      have h := bytes_number (bs.take w)
      rw [len] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨h.2, by rw [h.1,List.take_append_drop]⟩
    · contradiction
  · rintro ⟨fit,rfl⟩
    rw [grab,ite_eq_left (by rw [List.length_append,be_size];omega),
      List.take_left' (be_size w n),List.drop_left' (be_size w n),number_be w n fit]

theorem pop_iff {bs tail : Buf} {n : Nat} :
    pop bs = some (n,tail) ↔ n < 256^32 ∧ bs = word n ++ tail := grab_iff

attribute [local irreducible] word pop

theorem many_iff {n : Nat} {bs tail : Buf} {xs : Scalars} :
    readMany n bs = some (xs,tail) ↔ xs.length = n ∧ bs = body xs ++ tail := by
  induction n generalizing bs xs with
  | zero =>
    rw [readMany]
    cases xs <;> simp [body]
  | succ n ih =>
    constructor
    · intro ok
      rw [readMany] at ok
      simp only [Bind.bind,Option.bind_eq_some_iff, pure] at ok
      obtain ⟨⟨x,rest⟩,wordOk,⟨ys,last⟩,listOk,final⟩ := ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj final)
      obtain ⟨fit,rfl⟩ := pop_iff.mp wordOk
      obtain ⟨len,rfl⟩ := ih.mp listOk
      have fit' : x < 2^256 := fit
      simp only [List.length_cons,len,body,List.flatMap_cons,scalar,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt fit',List.append_assoc,and_self]
    · rintro ⟨len,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have lx : xs.length = n := Nat.succ.inj len
        change readMany (n+1) ((scalar x ++ body xs) ++ tail) = _
        rw [List.append_assoc,readMany]
        have read : pop (scalar x ++ (body xs ++ tail)) =
            some (x.toNat,body xs ++ tail) := pop_iff.mpr ⟨x.isLt,rfl⟩
        rw [read]
        have rem : readMany n (body xs ++ tail) = some (xs,tail) := ih.mpr ⟨lx,rfl⟩
        simp [Bind.bind,rem]

theorem array_iff {bs tail : Buf} {xs : Scalars} :
    readArray bs = some (xs,tail) ↔
    xs.length < 256^32 ∧ bs = dynamic xs ++ tail := by
  unfold readArray
  simp only [Bind.bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨n,rest⟩,a,b⟩
    obtain ⟨fit,rfl⟩ := pop_iff.mp a
    obtain ⟨rfl,rfl⟩ := many_iff.mp b
    exact ⟨fit,by rw [dynamic,List.append_assoc]⟩
  · rintro ⟨fit,rfl⟩
    rw [dynamic,List.append_assoc]
    exact ⟨(xs.length,body xs ++ tail),pop_iff.mpr ⟨fit,rfl⟩,many_iff.mpr ⟨rfl,rfl⟩⟩

theorem decode_iff {bs : Buf} {xs ys : Scalars} :
    decode bs = some (xs,ys) ↔ fits xs ys ∧ bs = encode xs ys := by
  have four : verifyId.length = 4 := rfl
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    · contradiction
    rename_i good
    have methodEq := Decidable.byContradiction good
    simp only [Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,head⟩,ra,⟨b,rest⟩,rb,⟨us,more⟩,ru,⟨vs,tail⟩,rv,done⟩ := ok
    split at done
    · rename_i guards
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
      obtain ⟨rfl,rfl,rfl⟩ := guards
      obtain ⟨_,headEq⟩ := pop_iff.mp ra
      obtain ⟨hb,rfl⟩ := pop_iff.mp rb
      obtain ⟨hu,rfl⟩ := array_iff.mp ru
      obtain ⟨hv,rfl⟩ := array_iff.mp rv
      refine ⟨⟨hu,hv,hb⟩,?_⟩
      simp only [List.append_nil] at headEq
      rw [encode,← headEq,← methodEq,List.take_append_drop]
    · contradiction
  · rintro ⟨⟨hu,hv,hb⟩,rfl⟩
    let a := dynamic xs ++ dynamic ys
    have ra : pop (word 64 ++ (word (proofOffset xs) ++ a)) =
        some (64,word (proofOffset xs) ++ a) := pop_iff.mpr ⟨by decide,rfl⟩
    have rb : pop (word (proofOffset xs) ++ a) =
        some (proofOffset xs,a) := pop_iff.mpr ⟨hb,rfl⟩
    have ru : readArray a = some (xs,dynamic ys) := array_iff.mpr ⟨hu,rfl⟩
    have rv : readArray (dynamic ys) = some (ys,[]) := array_iff.mpr ⟨hv,by rw [List.append_nil]⟩
    rw [decode,encode,List.take_left' four,List.drop_left' four,ite_eq_right (by simp)]
    simp only [a] at ra rb ru
    simp only [Bind.bind,ra,rb,ru,rv,Option.bind_some,ite_eq_left,and_self]

def direct (statement : Hash) := encode [uint statement] []

theorem direct_shape (s : Hash) :
    direct s = verifyId ++ (word 64 ++ (word 128 ++ (word 1 ++ (List.ofFn s ++ word 0)))) ∧
    (direct s).length = 164 ∧ decode (direct s) = some ([uint s],[]) := by
  have off : proofOffset [uint s] = 128 := by rw [(sizes _).2.2];rfl
  have byte : scalar (uint s) = List.ofFn s := by unfold scalar word; exact uint_bytes s
  refine ⟨?_,?_,decode_iff.mpr ⟨⟨by rw [List.length_singleton];decide,by decide,by rw [off];decide⟩,rfl⟩⟩
  · simp only [direct,encode,off,dynamic,body,List.flatMap_cons,List.flatMap_nil,
      List.length_nil,List.length_cons,List.append_nil,List.append_assoc,byte]
  · have four : verifyId.length = 4 := rfl
    rw [direct,encode,List.length_append,four,List.length_append,word_length,List.length_append,
      word_length,List.length_append,(sizes _).2.1,(sizes _).2.1]
    rfl

#print axioms sizes
#print axioms pop_iff
#print axioms many_iff
#print axioms array_iff
#print axioms decode_iff
#print axioms direct_shape
end V33.NativeRoute.Finalized
